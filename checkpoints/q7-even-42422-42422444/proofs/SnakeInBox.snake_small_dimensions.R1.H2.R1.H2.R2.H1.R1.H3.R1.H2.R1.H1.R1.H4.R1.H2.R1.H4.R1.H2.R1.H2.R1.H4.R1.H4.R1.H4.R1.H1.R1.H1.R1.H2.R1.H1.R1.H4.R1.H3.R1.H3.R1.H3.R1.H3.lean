import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1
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
private def s29986 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 837764092583575559) (lf 57349) (lf 57349)) (node (lf 90673421238059478307651620) (lf 1117018059967332392) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 65426780905495) (lf 1130496975696117792) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153058410315186360) (lf 101165807829024) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1433745) (lf 1053947873035026443) (lf 1433745) (lf 1433745)) (node (lf 1531963) (lf 1026926274868150326) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 1130534361910591562) (lf 1826911) (lf 1826911)) (node (lf 3490077) (lf 972878685722574886) (lf 3490077) (lf 3490077))) (node (node (lf 120409073901723) (lf 117653515862044) (lf 120409073901723) (lf 120409073901723)) (node (lf 125907571876035) (lf 8043681241621995257920) (lf 125907571876035) (lf 125907571876035)) (node (lf 108203214782563847118798886) (lf 909828288926007304) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391829) (lf 1044946176573243466) (lf 3391829) (lf 3391829))) (node (node (lf 11611185315) (lf 1117012562409111580) (lf 11611185315) (lf 11611185315)) (node (lf 12175328513094792527882) (lf 8634103164865969160278) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7449927759) (lf 8781559983183671934988) (lf 7449927759) (lf 7449927759)) (lf 3506559))) (node (node (node (lf 1597603) (lf 1035922479140667403) (lf 1597603) (lf 1597603)) (node (lf 7449468971) (lf 8043618180232095678508) (lf 7449468971) (lf 7449468971)) (node (lf 9076798002144061472918) (lf 1130525563267301412) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 210014640652382) (lf 828753601907441700) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 5435957261) (lf 1053952273296474184) (lf 5435957261) (lf 5435957261)) (node (lf 4094124061) (lf 136347495596086) (lf 4094124061) (lf 4094124061)) (node (lf 6376104025) (lf 7453160220494521352200) (lf 6376104025) (lf 6376104025)) (node (lf 3457321) (lf 1044926379995037734) (lf 3457321) (lf 3457321))) (node (node (lf 6375612447) (lf 1116987273641295900) (lf 6375612447) (lf 6375612447)) (node (lf 127007486189767) (lf 8412697187890150195264) (lf 127007486189767) (lf 127007486189767)) (node (lf 9076870068535266164902) (lf 8191237149027105013768) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490145) (lf 118760007204944) (lf 3490145) (lf 3490145))) (node (node (lf 1035923583015338118) (lf 1116987273641295912) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14765605060) (lf 1130488177992351752) (lf 14765605060) (lf 14765605060)) (node (lf 17181769904) (lf 972878684648833046) (lf 17181769904) (lf 17181769904)) (lf 105562444922908))) (node (node (node (lf 40134925950981) (lf 125351036895243) (lf 40134925950981) (lf 40134925950981)) (node (lf 35737416605737) (lf 8486403088396713525292) (lf 35737416605737) (lf 35737416605737)) (node (lf 16711885001) (lf 138000118448170) (lf 16711885001) (lf 16711885001)) (node (lf 3449251) (lf 891813892295540772) (lf 3449251) (lf 3449251))) (node (node (lf 1237015) (lf 981902375839809622) (lf 1237015) (lf 1237015)) (node (lf 1441187618913386528) (lf 8043645209526441345082) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 15504023779) (lf 6125057697579801018376) (lf 15504023779) (lf 15504023779)) (node (lf 3309873) (lf 909820588586516522) (lf 3309873) (lf 3309873))) (node (node (lf 35736342749213) (lf 1026922976333217820) (lf 35736342749213) (lf 35736342749213)) (node (lf 57729796874311) (lf 8043744296414825070664) (lf 57729796874311) (lf 57729796874311)) (node (lf 16712016103) (lf 8781623031379431981064) (lf 16712016103) (lf 16712016103)) (node (lf 3342701) (lf 8781623065464292442182) (lf 3342701) (lf 3342701))) (node (node (lf 1400875) (lf 1116994970222805032) (lf 1400875) (lf 1400875)) (node (lf 7449862223) (lf 747674511809495052) (lf 7449862223) (lf 7449862223)) (node (lf 2056371) (lf 828755800259641370) (lf 2056371) (lf 2056371)) (lf 136347495137291))) (node (node (node (lf 1155085) (lf 1116994970222805003) (lf 1155085) (lf 1155085)) (node (lf 1532083) (lf 8634058105779951190060) (lf 1532083) (lf 1532083)) (node (lf 122610245066907) (lf 138003608961118) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211535) (lf 8781559996377811468324) (lf 3211535) (lf 3211535))) (node (node (lf 1777801) (lf 1053967666459263076) (lf 1777801) (lf 1777801)) (node (lf 14161584323) (lf 1116994970223018042) (lf 14161584323) (lf 14161584323)) (node (lf 107598678058756990325784612) (lf 8191102041038283653128) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3547567) (lf 127556101013608) (lf 3547567) (lf 3547567))) (node (node (lf 11476967587) (lf 1035937872303685660) (lf 11476967587) (lf 11476967587)) (node (lf 128106595147973) (lf 1053959967663112276) (lf 128106595147973) (lf 128106595147973)) (node (lf 13355938164705535279146) (lf 7453232280287582666764) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3506553)) (node (node (lf 129205167022243) (lf 117653516222504) (lf 129205167022243) (lf 129205167022243)) (node (lf 14698602707) (lf 137998776270870) (lf 14698602707) (lf 14698602707)) (node (lf 7986798679) (lf 8191264180520473935898) (lf 7986798679) (lf 7986798679)) (lf 117656804573224)))) (node (node (node (node (lf 548869) (lf 900814492534374444) (lf 548869) (lf 548869)) (node (lf 97318390292621) (lf 837764092583657516) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311441748167) (lf 1130512368859136032) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056427) (lf 104464342712352) (lf 2056427) (lf 2056427))) (node (node (lf 1695883) (lf 1116998268757737483) (lf 1695883) (lf 1695883)) (node (lf 11584825526706189451290) (lf 109956800512054) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 778319) (lf 1130531064717836382) (lf 778319) (lf 778319)) (node (lf 3244321) (lf 909831589474156582) (lf 3244321) (lf 3244321))) (node (node (lf 981886983952621706) (lf 128649974317084) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1630279) (lf 9150485886046581620800) (lf 1630279) (lf 1630279)) (node (lf 135805726957799) (lf 1044936277747367944) (lf 135805726957799) (lf 135805726957799)) (node (lf 3539285) (lf 127555697705040) (lf 3539285) (lf 3539285))) (node (node (lf 125355869642914) (lf 1053968763756265500) (lf 125355869642914) (lf 125355869642914)) (node (lf 14698537163) (lf 9150639020528540401750) (lf 14698537163) (lf 14698537163)) (node (lf 16040943823) (lf 855771900197208086) (lf 16040943823) (lf 16040943823)) (lf 9060024348))) (node (node (node (lf 4630585349) (lf 102263909990454) (lf 4630585349) (lf 4630585349)) (node (lf 12819243183) (lf 9150422824656682041388) (lf 12819243183) (lf 12819243183)) (node (lf 48934106603593) (lf 101166210785318) (lf 48934106603593) (lf 48934106603593)) (node (lf 2105593) (lf 8191102056431446442020) (lf 2105593) (lf 2105593))) (node (node (lf 3288604689) (lf 119852807913483) (lf 3288604689) (lf 3288604689)) (node (lf 106115691405487) (lf 1026940568519524406) (lf 106115691405487) (lf 106115691405487)) (node (lf 6376005665) (lf 855768600722751496) (lf 6376005665) (lf 6376005665)) (node (lf 3260715) (lf 7453277332776530870314) (lf 3260715) (lf 3260715))) (node (node (lf 10805829787) (lf 5637586972) (lf 10805829787) (lf 10805829787)) (node (lf 127008023109831) (lf 8486529200181396406336) (lf 127008023109831) (lf 127008023109831)) (node (lf 57731273498697) (lf 7969885227341442498568) (lf 57731273498697) (lf 57731273498697)) (node (lf 3424613) (lf 1044953873557291096) (lf 3424613) (lf 3424613))) (node (node (lf 26940786663461) (lf 5637586984) (lf 26940786663461) (lf 26940786663461)) (node (lf 120959836651660) (lf 1130496974085505032) (lf 120959836651660) (lf 120959836651660)) (node (lf 974931) (lf 999903580947988502) (lf 974931) (lf 974931)) (lf 117656804573212))) (node (node (node (lf 9740205152083120300038) (lf 136348502523958) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11215841098488869093392) (lf 981879282807242796) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232909905995) (lf 138001461411888) (lf 52232909905995) (lf 52232909905995)) (node (lf 3178761) (lf 1071957877390688292) (lf 3178761) (lf 3178761))) (node (node (lf 14429708439) (lf 1035945571368353878) (lf 14429708439) (lf 14429708439)) (node (lf 106115288670369) (lf 9150449853951027707962) (lf 106115288670369) (lf 106115288670369)) (node (lf 15772475619) (lf 7453223270889304653832) (lf 15772475619) (lf 15772475619)) (node (lf 3522871) (lf 1044936280431722544) (lf 3522871) (lf 3522871))) (node (node (lf 4362346513) (lf 900825483422728220) (lf 4362346513) (lf 4362346513)) (node (lf 57729259986953) (lf 9150548940839411433544) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241481) (lf 6272586616372495335436) (lf 15638241481) (lf 15638241481)) (node (lf 3482023) (lf 1044957166320730192) (lf 3482023) (lf 3482023))) (node (node (lf 90067113590792198824411146) (lf 981890277923356712) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972615) (lf 138001058463756) (lf 14966972615) (lf 14966972615)) (node (lf 1126035161941164210) (lf 7453277323980437848090) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 94567328481320))) (node (node (node (lf 9887652997286160605194) (lf 105562445086784) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1515685) (lf 9150620983040286703660) (lf 1515685) (lf 1515685)) (node (lf 9224371956933029675162) (lf 138002266832970) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326223) (lf 828755801064947750) (lf 3326223) (lf 3326223))) (node (node (lf 14564139145) (lf 1053968763756265483) (lf 14564139145) (lf 14564139145)) (node (lf 15235342531) (lf 8412697184591615311930) (lf 15235342531) (lf 15235342531)) (node (lf 128108474179749) (lf 855777396815904776) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227975) (lf 107764488208452) (lf 3227975) (lf 3227975))) (node (node (lf 12013854883) (lf 119852807913500) (lf 12013854883) (lf 12013854883)) (node (lf 128106595147913) (lf 1117012562409111636) (lf 128106595147913) (lf 128106595147913)) (node (lf 1126030764498763978) (lf 8560054939110678544396) (lf 1126030764498763978) (lf 1126030764498763978)) (lf 3375485)) (node (node (lf 8633913990596238000266) (lf 128649974677544) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 51132995625029) (lf 1130491477735243802) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130775) (lf 6493992592248802672672) (lf 16712130775) (lf 16712130775)) (lf 125351036780551)))) (node (node (node (node (lf 286739) (lf 94563637493771) (lf 286739) (lf 286739)) (node (lf 96768634470540) (lf 981879282806997036) (lf 96768634470540) (lf 96768634470540)) (node (lf 135804250415303) (lf 1130534359092019232) (lf 135804250415303) (lf 135804250415303)) (node (lf 893021) (lf 909815091028377632) (lf 893021) (lf 893021))) (node (node (lf 1433759) (lf 963880280480464968) (lf 1433759) (lf 1433759)) (node (lf 102816351084699) (lf 1035937872303685686) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245099727) (lf 7453115184498247565320) (lf 122610245099727) (lf 122610245099727)) (node (lf 3227941) (lf 7969885243834116915238) (lf 3227941) (lf 3227941))) (node (node (lf 10478164982626875817996) (lf 864785690750451740) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 56630687883331) (lf 1035933474257272896) (lf 56630687883331) (lf 56630687883331)) (node (lf 135805324288167) (lf 104462732099592) (lf 135805324288167) (lf 135805324288167)) (node (lf 3391835) (lf 1044957171689521246) (lf 3391835) (lf 3391835))) (node (node (lf 56628003282983) (lf 837764092583575592) (lf 56628003282983) (lf 56628003282983)) (node (lf 15772377291) (lf 8634112174264247173210) (lf 15772377291) (lf 15772377291)) (node (lf 1076488969238724782) (lf 7453223278585886048278) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3624108039))) (node (node (node (lf 188423) (lf 109960491499574) (lf 188423) (lf 188423)) (node (lf 16040452267) (lf 8043645201829859950636) (lf 16040452267) (lf 16040452267)) (node (lf 66526426882121) (lf 137999850012710) (lf 66526426882121) (lf 66526426882121)) (node (lf 3187075) (lf 855777398694952996) (lf 3187075) (lf 3187075))) (node (node (lf 10805715085) (lf 125353654517844) (lf 10805715085) (lf 10805715085)) (node (lf 105565935583390) (lf 1035953265466703926) (lf 105565935583390) (lf 105565935583390)) (node (lf 1585318752055656480) (lf 6051252706886319079432) (lf 1585318752055656480) (lf 1585318752055656480)) (node (lf 3391789) (lf 972878685991010346) (lf 3391789) (lf 3391789))) (node (node (lf 10671579287) (lf 126450682740764) (lf 10671579287) (lf 10671579287)) (node (lf 8486466157489772093574) (lf 9150620994035402981440) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 57731273269289) (lf 7969903241739952013320) (lf 57731273269289) (lf 57731273269289)) (node (lf 3424615) (lf 8560181070686570725444) (lf 3424615) (lf 3424615))) (node (node (lf 57727649128487) (lf 128649974431784) (lf 57727649128487) (lf 57727649128487)) (node (lf 5436465223) (lf 1130512367248523272) (lf 5436465223) (lf 5436465223)) (node (lf 679987) (lf 972859988790345750) (lf 679987) (lf 679987)) (lf 125353386082332))) (node (node (node (lf 106507) (lf 102260219002891) (lf 106507) (lf 106507)) (node (lf 12953460909) (lf 1116987273641623596) (lf 12953460909) (lf 12953460909)) (node (lf 12765570287955625001034) (lf 1130522265537675312) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3293449) (lf 7453376408669798318116) (lf 3293449) (lf 3293449))) (node (node (lf 1515671) (lf 1026940571136852058) (lf 1515671) (lf 1515671)) (node (lf 1153027620231053472) (lf 8412616119798322495546) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15772442787) (lf 8781388844198808289288) (lf 15772442787) (lf 15772442787)) (node (lf 3506491) (lf 7453376415266868084784) (lf 3506491) (lf 3506491))) (node (node (lf 105563922088080) (lf 1026926274868150300) (lf 105563922088080) (lf 105563922088080)) (node (lf 57730333745221) (lf 8486529204579442917448) (lf 57730333745221) (lf 57730333745221)) (node (lf 1925227) (lf 6125039685380314759180) (lf 1925227) (lf 1925227)) (lf 3506547)) (node (node (lf 90068884532267569981440010) (lf 1116998268757737512) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436416017) (lf 1130525561656688652) (lf 5436416017) (lf 5436416017)) (node (lf 2023543) (lf 999900282681540634) (lf 2023543) (lf 2023543)) (lf 102258474024971))) (node (node (node (lf 253963) (lf 981890281211904064) (lf 253963) (lf 253963)) (node (lf 1396180759362289702) (lf 102260219002934) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1810525) (lf 138004280098920) (lf 1810525) (lf 1810525)) (node (lf 3277079) (lf 7453277330577507614758) (lf 3277079) (lf 3277079))) (node (node (lf 32437539397651) (lf 1117019160754192486) (lf 32437539397651) (lf 32437539397651)) (node (lf 1613893) (lf 8486529196882861523002) (lf 1613893) (lf 1613893)) (node (lf 127558718357668) (lf 7305703361494888349704) (lf 127558718357668) (lf 127558718357668)) (node (lf 3162443) (lf 108863999836230) (lf 3162443) (lf 3162443))) (node (node (lf 8338730055520019054755) (lf 136347495596060) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1044953874296258756) (lf 1053968763756265556) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7315742821) (lf 909828289194442764) (lf 7315742821) (lf 7315742821)) (lf 3473789)) (node (node (lf 26941055131661) (lf 1035945568885194792) (lf 26941055131661) (lf 26941055131661)) (node (lf 12544308438262711230532) (lf 1130496975293464602) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 13872496543863466164312) (lf 828753601639006240) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 126452897726504)))) (node (node (node (node (lf 1335431) (lf 981879286095626284) (lf 1335431) (lf 1335431)) (node (lf 3288719403) (lf 1116987273641377836) (lf 3288719403) (lf 3288719403)) (node (lf 9076798002144061571270) (lf 138001461313572) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2105595) (lf 8560262115688654241824) (lf 2105595) (lf 2105595))) (node (node (lf 1187857) (lf 1026930675532202056) (lf 1187857) (lf 1187857)) (node (lf 1126002723126591642) (lf 119852807913526) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 122610177982622) (lf 6493929528659879837704) (lf 122610177982622) (lf 122610177982622)) (node (lf 3260711) (lf 8191264187117543702566) (lf 3260711) (lf 3260711))) (node (node (lf 10478164998020239958028) (lf 981879282806915100) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 98531217821735768159698950) (lf 8412679173491640680512) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870068535266394310) (lf 1071961174046523400) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3318163) (lf 972886383914582086) (lf 3318163) (lf 3318163))) (node (node (lf 88859811084653856798556166) (lf 963864884028997672) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8634058124478159274122) (lf 9150639028225121796196) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 17181819112) (lf 7453250300183650320406) (lf 17181819112) (lf 17181819112)) (lf 102263641554972))) (node (node (node (lf 1237127) (lf 117653515976715) (lf 1237127) (lf 1237127)) (node (lf 8781505959783715651750) (lf 9150449846254446313516) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8120901705) (lf 138001461362730) (lf 8120901705) (lf 8120901705)) (node (lf 3252619) (lf 7305703376888051138596) (lf 3252619) (lf 3252619))) (node (node (lf 11879587985) (lf 136348502523988) (lf 11879587985) (lf 11879587985)) (node (lf 1581121) (lf 1117021358502264886) (lf 1581121) (lf 1581121)) (node (lf 6913040483) (lf 7305631303900850290696) (lf 6913040483) (lf 6913040483)) (node (lf 3178801) (lf 1071961176328224810) (lf 3178801) (lf 3178801))) (node (node (lf 14966579351) (lf 900822184887795740) (lf 14966579351) (lf 14966579351)) (node (lf 48933166964805) (lf 1026930672914825288) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500509225) (lf 999873890375827464) (lf 66527500509225) (lf 66527500509225)) (node (lf 3441003) (lf 972886377069412422) (lf 3441003) (lf 3441003))) (node (node (lf 57727112224777) (lf 981886979388424232) (lf 57727112224777) (lf 57727112224777)) (node (lf 6375989323) (lf 1130534357481406472) (lf 6375989323) (lf 6375989323)) (node (lf 2023635) (lf 855774099488931866) (lf 2023635) (lf 2023635)) (lf 126453166161948))) (node (node (node (lf 1155211) (lf 1026922978950807610) (lf 1155211) (lf 1155211)) (node (lf 1466419) (lf 8634040091381441675308) (lf 1466419) (lf 1466419)) (node (lf 122610379350171) (lf 16845881528) (lf 122610379350171) (lf 122610379350171)) (node (lf 3244301) (lf 8781541981979301953572) (lf 3244301) (lf 3244301))) (node (node (lf 1319049) (lf 1117012563684425818) (lf 1319049) (lf 1319049)) (node (lf 5033730115) (lf 963872580610719802) (lf 5033730115) (lf 5033730115)) (node (lf 59930162520133) (lf 855775197792616456) (lf 59930162520133) (lf 59930162520133)) (node (lf 3408193) (lf 111063426596938) (lf 3408193) (lf 3408193))) (node (node (lf 2886000675) (lf 109956800512028) (lf 2886000675) (lf 2886000675)) (node (lf 48933703852041) (lf 9150620998433449492552) (lf 48933703852041) (lf 48933703852041)) (node (lf 59930564976683) (lf 7969732107153134878732) (lf 59930564976683) (lf 59930564976683)) (lf 3408249)) (node (node (lf 129204227498147) (lf 1026930672914726952) (lf 129204227498147) (lf 129204227498147)) (node (lf 6107603027) (lf 138001058545686) (lf 6107603027) (lf 6107603027)) (node (lf 8121147447) (lf 7453367395972985421850) (lf 8121147447) (lf 8121147447)) (lf 109960223064104))) (node (node (node (lf 81605370723245044590002182) (lf 1035933476472012864) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1581241) (lf 900825483422728246) (lf 1581241) (lf 1581241)) (node (lf 761941) (lf 1130525565549002822) (lf 761941) (lf 761941)) (node (lf 3244315) (lf 882806693175001126) (lf 3244315) (lf 3244315))) (node (node (lf 50031738707987) (lf 102258474024988) (lf 50031738707987) (lf 50031738707987)) (node (lf 55531042021381) (lf 9150620990736868098106) (lf 55531042021381) (lf 55531042021381)) (node (lf 61029942616103) (lf 8781442887394336833544) (lf 61029942616103) (lf 61029942616103)) (node (lf 3178833) (lf 1071965575314260038) (lf 3178833) (lf 3178833))) (node (node (lf 55528357404677) (lf 1117010363385823260) (lf 55528357404677) (lf 55528357404677)) (node (lf 1044953874296258696) (lf 8486484176279750525014) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1957999) (lf 7453367388276404027404) (lf 1957999) (lf 1957999)) (lf 3383707)) (node (node (lf 59926403964941) (lf 1053962166686400552) (lf 59926403964941) (lf 59926403964941)) (node (lf 48934106488855) (lf 1130512368456482842) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303956300009) (lf 7453277327278972731424) (lf 141303956300009) (lf 141303956300009)) (lf 136348502523944))))) (node (node (node (node (node (lf 90117) (lf 837764092583575563) (lf 90117) (lf 90117)) (node (lf 90673421238057828838834188) (lf 1053968763756265512) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 103367511432038939215151174) (lf 1130500274231050272) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153058410315055288) (lf 972878685319921696) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1695889) (lf 1053947875249963072) (lf 1695889) (lf 1695889)) (node (lf 1414163272303001642) (lf 1035933474257109046) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 6376087639) (lf 138003608223824) (lf 6376087639) (lf 6376087639)) (node (lf 3522845) (lf 999900283486847014) (lf 3522845) (lf 3522845))) (node (node (lf 102265185853578) (lf 119852807553052) (lf 102265185853578) (lf 102265185853578)) (node (lf 15369543875) (lf 8412616123096857378880) (lf 15369543875) (lf 15369543875)) (node (lf 108203214755541699262988326) (lf 101164197216264) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3424597) (lf 1071967774337515594) (lf 3424597) (lf 3424597))) (node (node (lf 125905692565667) (lf 1035953265466703900) (lf 125905692565667) (lf 125905692565667)) (node (lf 12175328519692063694858) (lf 9150611998930776129622) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 7449927727) (lf 855768601662275606) (lf 7449927727) (lf 7449927727)) (lf 3539327))) (node (node (node (lf 106663500660870) (lf 1035922481624170540) (lf 106663500660870) (lf 106663500660870)) (node (lf 7449468967) (lf 8412553061706957799468) (lf 7449468967) (lf 7449468967)) (node (lf 9076798001593970114710) (lf 1130531060825522212) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 25636552814) (lf 7305658340891777351716) (lf 25636552814) (lf 25636552814))) (node (node (lf 2214731785) (lf 1117002667811340360) (lf 2214731785) (lf 2214731785)) (node (lf 4362575917) (lf 981902372551442486) (lf 4362575917) (lf 4362575917)) (node (lf 6376103969) (lf 8781325793804024987656) (lf 6376103969) (lf 6376103969)) (node (lf 3162411) (lf 8781695105466144456742) (lf 3162411) (lf 3162411))) (node (node (lf 2080595991) (lf 102258474139676) (lf 2080595991) (lf 2080595991)) (node (lf 127008023060679) (lf 8486484164185122619456) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076870067985174806694) (lf 8560172030501967134728) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3514795) (lf 122058542137424) (lf 3514795) (lf 3514795))) (node (node (lf 126455045701766) (lf 102258474139688) (lf 126455045701766) (lf 126455045701766)) (node (lf 120959836651660) (lf 1130491476527284232) (lf 120959836651660) (lf 120959836651660)) (node (lf 974965) (lf 999900282413105174) (lf 974965) (lf 974965)) (lf 109960223064092))) (node (node (node (lf 9740061023700435124228) (lf 125353654517814) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 26941055115281) (lf 8633977040986658373676) (lf 26941055115281) (lf 26941055115281)) (node (lf 136354006221000) (lf 1130525563669954602) (lf 136354006221000) (lf 136354006221000)) (node (lf 3514795) (lf 909828290805055524) (lf 3514795) (lf 3514795))) (node (node (lf 10256632915856606773254) (lf 1026938371845161046) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115691389105) (lf 8412580091001303466042) (lf 106115691389105) (lf 106115691389105)) (node (lf 15772459235) (lf 6493992579054663139336) (lf 15772459235) (lf 15772459235)) (node (lf 3359031) (lf 7969903260431649685546) (lf 3359031) (lf 3359031))) (node (node (lf 2214846493) (lf 1035930175722176540) (lf 2214846493) (lf 2214846493)) (node (lf 44535120453641) (lf 8412679177889687191624) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257865) (lf 8560289124092278980616) (lf 15638257865) (lf 15638257865)) (node (lf 3244399) (lf 8560289158177139441734) (lf 3244399) (lf 3244399))) (node (node (lf 58827831877675) (lf 900825483422728232) (lf 58827831877675) (lf 58827831877675)) (node (lf 13893198023) (lf 1130494775330652172) (lf 13893198023) (lf 13893198023)) (node (lf 1859795) (lf 855777398023864346) (lf 1859795) (lf 1859795)) (lf 136348770959388))) (node (node (node (lf 80999653353768227677749252) (lf 1116994971498381370) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1466531) (lf 9150566939844758159404) (lf 1466531) (lf 1466531)) (node (lf 122610245001371) (lf 138004682702958) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244303) (lf 972867685371740196) (lf 3244303) (lf 3244303))) (node (node (lf 1777849) (lf 1117018060974129252) (lf 1777849) (lf 1777849)) (node (lf 15235326147) (lf 8412679170193105797178) (lf 15235326147) (lf 15235326147)) (node (lf 107598678076771388835266596) (lf 8560036922513145774088) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195205) (lf 130854635896942) (lf 3195205) (lf 3195205))) (node (node (lf 12013838499) (lf 1053952271081603100) (lf 12013838499) (lf 12013838499)) (node (lf 110514274869385) (lf 1117010363385823316) (lf 110514274869385) (lf 110514274869385)) (node (lf 13355929156955920744490) (lf 7969741114352389636108) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3539321)) (node (node (lf 6862972516324592599178) (lf 119852807913512) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14430134467) (lf 1130525562327777302) (lf 14430134467) (lf 14430134467)) (node (lf 7986798647) (lf 8560199061995336056858) (lf 7986798647) (lf 7986798647)) (lf 117657073008680)))) (node (node (node (node (lf 286727) (lf 900814488306286603) (lf 286727) (lf 286727)) (node (lf 95119232770189) (lf 864785690750533676) (lf 95119232770189) (lf 95119232770189)) (node (lf 122610110881991) (lf 1130514567882424352) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056411) (lf 972881983854805024) (lf 2056411) (lf 2056411))) (node (node (lf 1302663) (lf 1116998270033264704) (lf 1302663) (lf 1302663)) (node (lf 105015911276715) (lf 963880277192015926) (lf 105015911276715) (lf 105015911276715)) (node (lf 778271) (lf 1130534363252768862) (lf 778271) (lf 778271)) (node (lf 3277089) (lf 972881984257458214) (lf 3277089) (lf 3277089))) (node (node (lf 18143888236557) (lf 136347495235612) (lf 18143888236557) (lf 18143888236557)) (node (lf 56630151028807) (lf 963875879145603136) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407277777095) (lf 1071957875511640072) (lf 131407277777095) (lf 131407277777095)) (node (lf 3359063) (lf 130854232637520) (lf 3359063) (lf 3359063))) (node (node (lf 1368103) (lf 1117019159478976540) (lf 1368103) (lf 1368103)) (node (lf 15772278987) (lf 8486529214475047567450) (lf 15772278987) (lf 15772278987)) (node (lf 16040943791) (lf 7305631311597431685142) (lf 16040943791) (lf 16040943791)) (lf 9328459804))) (node (node (node (lf 2483134469) (lf 105557411676171) (lf 2483134469) (lf 2483134469)) (node (lf 16040468655) (lf 7379562415175108132908) (lf 16040468655) (lf 16040468655)) (node (lf 66526426882133) (lf 138001058676774) (lf 66526426882133) (lf 66526426882133)) (node (lf 17249018049) (lf 8560036937906308562980) (lf 17249018049) (lf 17249018049))) (node (node (lf 5436088337) (lf 119856096297044) (lf 5436088337) (lf 5436088337)) (node (lf 106115691405471) (lf 1035947767908483126) (lf 106115691405471) (lf 106115691405471)) (node (lf 6241853473) (lf 7305604282303086018568) (lf 6241853473) (lf 6241853473)) (node (lf 3309867) (lf 7969786166841337839658) (lf 3309867) (lf 3309867))) (node (node (lf 10805829783) (lf 117653515976732) (lf 10805829783) (lf 10805829783)) (node (lf 7896134315035445444742) (lf 8634103152771341254720) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 57731273498665) (lf 8191246156226359771144) (lf 57731273498665) (lf 57731273498665)) (node (lf 3457381) (lf 1071975471321563224) (lf 3457381) (lf 3457381))) (node (node (lf 22542605918217) (lf 119852807667752) (lf 22542605918217) (lf 22542605918217)) (node (lf 14765555852) (lf 1130500272620437512) (lf 14765555852) (lf 14765555852)) (node (lf 974899) (lf 891795194960723990) (lf 974899) (lf 974899)) (lf 117657073008668))) (node (node (node (lf 13490069641) (lf 136347495350283) (lf 13490069641) (lf 13490069641)) (node (lf 11215908654132681310224) (lf 1026915279752036396) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 52232909905947) (lf 1130512369932877872) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211529) (lf 909831589339938852) (lf 3211529) (lf 3211529))) (node (node (lf 117658348609670) (lf 1117010364392734806) (lf 117658348609670) (lf 117658348609670)) (node (lf 869299194036617376) (lf 900822185693216826) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15504007363) (lf 7969732104954111623176) (lf 15504007363) (lf 15504007363)) (node (lf 3359035) (lf 1071957878195994672) (lf 3359035) (lf 3359035))) (node (node (lf 10625612834976808796176) (lf 105558753935388) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 48933703852101) (lf 8412697192288196706376) (lf 48933703852101) (lf 48933703852101)) (node (lf 136904835899593) (lf 828747003226963980) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359091) (lf 8560289168072744091736) (lf 3359091) (lf 3359091))) (node (node (lf 90068884478223274941366282) (lf 1026926274868150312) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714439) (lf 138001461116940) (lf 16040714439) (lf 16040714439)) (node (lf 991349) (lf 104465953931290) (lf 991349) (lf 991349)) (lf 9060139048))) (node (node (node (lf 11611021453) (lf 963875882433953856) (lf 11611021453) (lf 11611021453)) (node (lf 12349489316) (lf 9150638997438796218412) (lf 12349489316) (lf 12349489316)) (node (lf 9224371956933029609626) (lf 16845881424) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162391) (lf 7453250308979743342630) (lf 3162391) (lf 3162391))) (node (node (lf 972878685320429704) (lf 1053968765970890854) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 14161633475) (lf 8486484160886587736122) (lf 14161633475) (lf 14161633475)) (node (lf 127558718603460) (lf 7453250292487068925960) (lf 127558718603460) (lf 127558718603460)) (node (lf 3260743) (lf 972885284000301124) (lf 3260743) (lf 3260743))) (node (node (lf 15235080355) (lf 125351037141020) (lf 15235080355) (lf 15235080355)) (node (lf 128107668906181) (lf 1035953265466703956) (lf 128107668906181) (lf 128107668906181)) (node (lf 1126030764498763946) (lf 7453277316283856453644) (lf 1126030764498763946) (lf 1126030764498763946)) (lf 3391869)) (node (node (lf 8633913991695749628042) (lf 136347495596072) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102762974726248130400632900) (lf 1130493676758532122) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577781975) (lf 828752502127362080) (lf 16577781975) (lf 16577781975)) (lf 125353386082344)))) (node (node (node (node (lf 548883) (lf 94567328809004) (lf 548883) (lf 548883)) (node (lf 95119165653132) (lf 1026915279751790636) (lf 95119165653132) (lf 95119165653132)) (node (lf 119311441649815) (lf 1130496975964553252) (lf 119311441649815) (lf 119311441649815)) (node (lf 892989) (lf 8560199065293870940192) (lf 892989) (lf 892989))) (node (node (lf 1695903) (lf 963880280748900424) (lf 1695903) (lf 1695903)) (node (lf 1126004372998078634) (lf 1053952271081603126) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 122610245099679) (lf 8781280757807751200776) (lf 122610245099679) (lf 122610245099679)) (node (lf 3162407) (lf 8560181054193896308774) (lf 3162407) (lf 3162407))) (node (node (lf 10478164998020239958042) (lf 900814488306286620) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 98530627489893313900199942) (lf 1053947873035190336) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143526599) (lf 972881982244192264) (lf 131407143526599) (lf 131407143526599)) (node (lf 3440987) (lf 1071978769453793374) (lf 3440987) (lf 3440987))) (node (node (lf 56628540153895) (lf 864785690750451752) (lf 56628540153895) (lf 56628540153895)) (node (lf 129206509461699) (lf 9150621008329054142554) (lf 129206509461699) (lf 129206509461699)) (node (lf 17248936169) (lf 828753600967917590) (lf 17248936169) (lf 17248936169)) (lf 9060139036))) (node (node (node (lf 319495) (lf 9060384822) (lf 319495) (lf 319495)) (node (lf 12819226791) (lf 8412580083304722071596) (lf 12819226791) (lf 12819226791)) (node (lf 5973385289) (lf 1130525563401519142) (lf 5973385289) (lf 5973385289)) (node (lf 3195139) (lf 7453250307880231714852) (lf 3195139) (lf 3195139))) (node (node (lf 11879456909) (lf 126452897726548) (lf 11879456909) (lf 11879456909)) (node (lf 864796144299262110) (lf 1053967664244621366) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1585318751787155488) (lf 6125039683181291503624) (lf 1585318751787155488) (lf 1585318751787155488)) (node (lf 3440941) (lf 999900283755282474) (lf 3440941) (lf 3440941))) (node (node (lf 12819095707) (lf 128649974431772) (lf 12819095707) (lf 12819095707)) (node (lf 8486466157489704943750) (lf 9150639008433912496192) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500738633) (lf 8191264170624869285896) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457383) (lf 972885277557784644) (lf 3457383) (lf 3457383))) (node (node (lf 57727112241161) (lf 136347495350312) (lf 57727112241161) (lf 57727112241161)) (node (lf 6376005711) (lf 1130514566271811592) (lf 6376005711) (lf 6376005711)) (node (lf 13651122103079349665842) (lf 855771900465643546) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 125353654517788))) (node (node (node (lf 221195) (lf 102263910203450) (lf 221195) (lf 221195)) (node (lf 11879686289) (lf 8043744281021662281772) (lf 11879686289) (lf 11879686289)) (node (lf 12765570287955625000986) (lf 1130525564072607792) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3326217) (lf 891802891542118436) (lf 3326217) (lf 3326217))) (node (node (lf 1777815) (lf 1035947767908483083) (lf 1777815) (lf 1777815)) (node (lf 1153027619828400288) (lf 8486403096093294919738) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1876069) (lf 6272640657369000624136) (lf 1876069) (lf 1876069)) (node (lf 3522875) (lf 909823887121399856) (lf 3522875) (lf 3522875))) (node (node (lf 1335331) (lf 1035933474257109020) (lf 1335331) (lf 1335331)) (node (lf 48933166948361) (lf 8634103157169387765832) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030211084331) (lf 7453205258689818394636) (lf 61030211084331) (lf 61030211084331)) (lf 3539315)) (node (node (lf 102816082665643) (lf 109956800512040) (lf 102816082665643) (lf 102816082665643)) (node (lf 1513254010252492816) (lf 1130491477466808342) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 991351) (lf 909831588668850202) (lf 991351) (lf 991351)) (lf 102263909990440))) (node (node (node (lf 385035) (lf 1026926277217255488) (lf 385035) (lf 385035)) (node (lf 1396180759362289686) (lf 981886979388424246) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 761947) (lf 138004682752110) (lf 761947) (lf 761947)) (node (lf 3293463) (lf 7969786164642314584102) (lf 3293463) (lf 3293463))) (node (node (lf 50029725442067) (lf 1117021359777448042) (lf 50029725442067) (lf 50029725442067)) (node (lf 55531042021443) (lf 8634103149472806371386) (lf 55531042021443) (lf 55531042021443)) (node (lf 1892455) (lf 7453277314084833198088) (lf 1892455) (lf 1892455)) (node (lf 3195211) (lf 972886383511928902) (lf 3195211) (lf 3195211))) (node (node (lf 1351717) (lf 1026938369496236060) (lf 1351717) (lf 1351717)) (node (lf 972888033719779464) (lf 1117019159478976596) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7315742765) (lf 972878683977744396) (lf 7315742765) (lf 7315742765)) (lf 3506557)) (node (node (lf 59926672416811) (lf 1053959967663112232) (lf 59926672416811) (lf 59926672416811)) (node (lf 1761367) (lf 1130500273828397082) (lf 1761367) (lf 1761367)) (node (lf 1693419988264583272) (lf 7453232291282698944544) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 126453166161960)))) (node (node (node (node (lf 1597575) (lf 1026915279751708683) (lf 1597575) (lf 1597575)) (node (lf 3288719399) (lf 7084387488397454164012) (lf 3288719399) (lf 3288719399)) (node (lf 8191327264458147414166) (lf 1130511269615927332) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056413) (lf 8560289137286418513952) (lf 2056413) (lf 2056413))) (node (node (lf 1140957193) (lf 1035937874518523976) (lf 1140957193) (lf 1140957193)) (node (lf 9224227823600260169882) (lf 125351037141046) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122610177917086) (lf 828744803935240200) (lf 122610177917086) (lf 122610177917086)) (node (lf 3309863) (lf 8560199068592405823526) (lf 3309863) (lf 3309863))) (node (node (lf 1302559) (lf 1026915279751708700) (lf 1302559) (lf 1302559)) (node (lf 118210990497987) (lf 8486466149786613104704) (lf 118210990497987) (lf 118210990497987)) (node (lf 9076870068535266394278) (lf 7305793433487435923464) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375457) (lf 1044943977952641094) (lf 3375457) (lf 3375457))) (node (node (lf 88859811120682653817520134) (lf 981879282806915112) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14832722117) (lf 9150639029324633423974) (lf 14832722117) (lf 14832722117)) (node (lf 140753462165680) (lf 7453277321781414592534) (lf 140753462165680) (lf 140753462165680)) (lf 102258473926667))) (node (node (node (lf 1368199) (lf 117657073008694) (lf 1368199) (lf 1368199)) (node (lf 1450033) (lf 900814489111822380) (lf 1450033) (lf 1450033)) (node (lf 136903762043081) (lf 1130511270018580522) (lf 136903762043081) (lf 136903762043081)) (node (lf 3260675) (lf 7453277329477995986980) (lf 3260675) (lf 3260675))) (node (node (lf 792721505079361672) (lf 136347495596043) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 175926223011888) (lf 7379562422871689527354) (lf 175926223011888) (lf 175926223011888)) (node (lf 7181475939) (lf 7453205256490795139080) (lf 7181475939) (lf 7181475939)) (node (lf 3211569) (lf 7453376411968333201450) (lf 3211569) (lf 3211569))) (node (node (lf 14966841503) (lf 102260219002908) (lf 14966841503) (lf 14966841503)) (node (lf 57729259987013) (lf 1035937872303784008) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257893) (lf 1044909887320621064) (lf 15638257893) (lf 15638257893)) (node (lf 3457387) (lf 1044943972181082182) (lf 3457387) (lf 3457387))) (node (node (lf 57727649128457) (lf 1026922976333217832) (lf 57727649128457) (lf 57727649128457)) (node (lf 7449731147) (lf 1130485979237498892) (lf 7449731147) (lf 7449731147)) (node (lf 2023603) (lf 7453223280784909303834) (lf 2023603) (lf 2023603)) (lf 128651921014812))) (node (node (node (lf 1269899) (lf 1035930175722176523) (lf 1269899) (lf 1269899)) (node (lf 3959873587) (lf 9150548925446248644652) (lf 3959873587) (lf 3959873587)) (node (lf 121510733439179) (lf 138001998348358) (lf 121510733439179) (lf 121510733439179)) (node (lf 3293453) (lf 909817290051633188) (lf 3293453) (lf 3293453))) (node (node (lf 1515681) (lf 1035953267681312868) (lf 1515681) (lf 1515681)) (node (lf 5033746499) (lf 1026922976333430842) (lf 5033746499) (lf 5033746499)) (node (lf 59930430971973) (lf 7305658325498614562824) (lf 59930430971973) (lf 59930430971973)) (node (lf 3440961) (lf 12752191568) (lf 3440961) (lf 3440961))) (node (node (lf 3422904355) (lf 963880277192015900) (lf 3422904355) (lf 3422904355)) (node (lf 57729796874249) (lf 9150639012831959007304) (lf 57729796874249) (lf 57729796874249)) (node (lf 61030076604459) (lf 6494001588452941152268) (lf 61030076604459) (lf 61030076604459)) (lf 3424633)) (node (node (lf 129205167038635) (lf 1035937872303685672) (lf 129205167038635) (lf 129205167038635)) (node (lf 5704933443) (lf 138001461198870) (lf 5704933443) (lf 5704933443)) (node (lf 974951) (lf 7453376403172240179226) (lf 974951) (lf 974951)) (lf 109960491499560))) (node (node (node (lf 1187979) (lf 1035933474257109003) (lf 1187979) (lf 1187979)) (node (lf 16711688377) (lf 105558753935414) (lf 16711688377) (lf 16711688377)) (node (lf 761885) (lf 1130531063107223622) (lf 761885) (lf 761885)) (node (lf 3277083) (lf 891813892429758502) (lf 3277083) (lf 3277083))) (node (node (lf 85231410240267290920763402) (lf 105557411561500) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11953868501719538221060) (lf 9150639005135377612858) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 57731273252903) (lf 104465953783816) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244369) (lf 111063023091786) (lf 3244369) (lf 3244369))) (node (node (lf 10773096719422698307588) (lf 1026940568519524380) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1044953874296242312) (lf 8634058128869695373398) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7449960551) (lf 7453376395475658784780) (lf 7449960551) (lf 7449960551)) (lf 3408255)) (node (node (lf 26941055082509) (lf 1117012562409111592) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232641470487) (lf 1130514567479771162) (lf 52232641470487) (lf 52232641470487)) (node (lf 136905775456473) (lf 104465953980448) (lf 136905775456473) (lf 136905775456473)) (lf 136348770959400))))) (node (node (node (node (node (lf 155653) (lf 837764098019508268) (lf 155653) (lf 155653)) (node (lf 90673421238059478307602444) (lf 1117019159478976552) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 103367511432038939215151126) (lf 138001058627616) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1121531562716496056) (lf 1044936279357980704) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1302667) (lf 1116998268757737479) (lf 1302667) (lf 1302667)) (node (lf 1414163272303001626) (lf 1053947873035026486) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 778331) (lf 138004279394384) (lf 778331) (lf 778331)) (node (lf 3178785) (lf 1044936279760633894) (lf 3178785) (lf 3178785))) (node (node (lf 119857371897994) (lf 125351036780572) (lf 119857371897994) (lf 119857371897994)) (node (lf 15369576645) (lf 8486403099391829803072) (lf 15369576645) (lf 15369576645)) (node (lf 131407277777123) (lf 972878683709308936) (lf 131407277777123) (lf 131407277777123)) (node (lf 3473749) (lf 118759604551760) (lf 3473749) (lf 3473749))) (node (node (lf 15369281699) (lf 1053967664244621340) (lf 15369281699) (lf 15369281699)) (node (lf 99740291233317385788735498) (lf 8634112172065223917654) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13503516619794991923246) (lf 7453178242589612261398) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 109960223064075))) (node (node (node (lf 872488965) (lf 1053936880133685292) (lf 872488965) (lf 872488965)) (node (lf 11879702699) (lf 8486340038001930223660) (lf 11879702699) (lf 11879702699)) (node (lf 1777753) (lf 1130534359360454692) (lf 1777753) (lf 1777753)) (node (lf 25636552798) (lf 7453232293481722200100) (lf 25636552798) (lf 25636552798))) (node (node (lf 3288473609) (lf 117656804573268) (lf 3288473609) (lf 3288473609)) (node (lf 4362575901) (lf 1035945568885194806) (lf 4362575901) (lf 4362575901)) (node (lf 6376071249) (lf 6125012661583527231496) (lf 6376071249) (lf 6376071249)) (node (lf 3195179) (lf 828759099868315690) (lf 3195179) (lf 3195179))) (node (node (lf 6375596059) (lf 105557411676188) (lf 6375596059) (lf 6375596059)) (node (lf 127007486173379) (lf 8634058116775067467840) (lf 127007486173379) (lf 127007486173379)) (node (lf 1908841) (lf 7453376393276635529224) (lf 1908841) (lf 1908841)) (node (lf 3375461) (lf 127556100358224) (lf 3375461) (lf 3375461))) (node (node (lf 126455515504774) (lf 105557411676200) (lf 126455515504774) (lf 126455515504774)) (node (lf 13557596300) (lf 1130493675550572552) (lf 13557596300) (lf 13557596300)) (node (lf 958515) (lf 1044936278686892054) (lf 958515) (lf 958515)) (lf 9060384796))) (node (node (node (lf 9740205138888510980100) (lf 126453166161974) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 35737416572945) (lf 9150485875051465343020) (lf 35737416572945) (lf 35737416572945)) (node (lf 1794139) (lf 1130531061228175402) (lf 1794139) (lf 1794139)) (node (lf 3547567) (lf 101166076264484) (lf 3547567) (lf 3547567))) (node (node (lf 10256777031044682629126) (lf 1035945571099918422) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 106115691323553) (lf 8486367067296275890234) (lf 106115691323553) (lf 106115691323553)) (node (lf 15369789635) (lf 828752500516749320) (lf 15369789635) (lf 15369789635)) (node (lf 3408183) (lf 909828291610361904) (lf 3408183) (lf 3408183))) (node (node (lf 35736342732817) (lf 1053944574500093980) (lf 35736342732817) (lf 35736342732817)) (node (lf 57730333745223) (lf 8486466154184659615816) (lf 57730333745223) (lf 57730333745223)) (node (lf 136904835915977) (lf 8781695088973470040072) (lf 136904835915977) (lf 136904835915977)) (node (lf 3285391) (lf 1044953867785797712) (lf 3285391) (lf 3285391))) (node (node (lf 58827831894059) (lf 105558753935400) (lf 58827831894059) (lf 58827831894059)) (node (lf 14966972619) (lf 1130496974353940492) (lf 14966972619) (lf 14966972619)) (node (lf 1859763) (lf 7453250302382673575962) (lf 1859763) (lf 1859763)) (lf 94567060045864))) (node (node (node (lf 9887580933094851559428) (lf 900825487650652224) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12550824099) (lf 8634103141776224976940) (lf 12550824099) (lf 12550824099)) (node (lf 120410684874907) (lf 138001864179780) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260687) (lf 1071946878650286116) (lf 3260687) (lf 3260687))) (node (node (lf 12416458889) (lf 1117018061242564708) (lf 12416458889) (lf 12416458889)) (node (lf 13624729795) (lf 8486466146488078221370) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076773038304034852) (lf 8781397851398063046664) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3162439) (lf 891820490707484740) (lf 3162439) (lf 3162439))) (node (node (lf 15235063971) (lf 1117002666804314140) (lf 15235063971) (lf 15235063971)) (node (lf 128107668906183) (lf 1026940568519524436) (lf 128107668906183) (lf 128107668906183)) (node (lf 131407411962027) (lf 7453250294686092181516) (lf 131407411962027) (lf 131407411962027)) (lf 3187075)) (node (node (lf 8633859947400709554314) (lf 125351037141032) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14698569923) (lf 1130531059885998102) (lf 14698569923) (lf 14698569923)) (node (lf 7986667575) (lf 8781559990880253329434) (lf 7986667575) (lf 7986667575)) (lf 119852807553035)))) (node (node (node (node (lf 155659) (lf 900814492802809900) (lf 155659) (lf 155659)) (node (lf 97318390243469) (lf 900814488306368556) (lf 97318390243469) (lf 97318390243469)) (node (lf 135804653084887) (lf 137999447359520) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056379) (lf 999903581619077152) (lf 2056379) (lf 2056379))) (node (node (lf 1433735) (lf 109960223162440) (lf 1433735) (lf 1433735)) (node (lf 105015911276699) (lf 981894675969933366) (lf 105015911276699) (lf 105015911276699)) (node (lf 6376087639) (lf 828739306377019400) (lf 6376087639) (lf 6376087639)) (node (lf 3391779) (lf 7453367402570055188518) (lf 3391779) (lf 3391779))) (node (node (lf 33537319477275) (lf 94561624227868) (lf 33537319477275) (lf 33537319477275)) (node (lf 56630687899719) (lf 981890277923520576) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407277777063) (lf 891817188951375880) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490135) (lf 999917876880851032) (lf 3490135) (lf 3490135))) (node (node (lf 30239321546787) (lf 1117021358502264860) (lf 30239321546787) (lf 30239321546787)) (node (lf 14698504387) (lf 8634103167064992415834) (lf 14698504387) (lf 14698504387)) (node (lf 16040911055) (lf 7453205264187376533526) (lf 16040911055) (lf 16040911055)) (lf 94567060045852))) (node (node (node (lf 1105927) (lf 105562444922934) (lf 1105927) (lf 1105927)) (node (lf 11745452199) (lf 864785692092792876) (lf 11745452199) (lf 11745452199)) (node (lf 5973401673) (lf 138001461329958) (lf 5973401673) (lf 5973401673)) (node (lf 2105537) (lf 8781397866791225835556) (lf 2105537) (lf 2105537))) (node (node (lf 5436219409) (lf 125353386082388) (lf 5436219409) (lf 5436219409)) (node (lf 864796144299262110) (lf 1053962166686400566) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 5973352481) (lf 7453178234893030866952) (lf 5973352481) (lf 5973352481)) (node (lf 3326251) (lf 909828291207708714) (lf 3326251) (lf 3326251))) (node (node (lf 12819112095) (lf 119852807667740) (lf 12819112095) (lf 12819112095)) (node (lf 8486430125394151096454) (lf 9150611986836148224064) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500755017) (lf 8560181037701221892104) (lf 66527500755017) (lf 66527500755017)) (node (lf 3506533) (lf 891820483728162884) (lf 3506533) (lf 3506533))) (node (node (lf 57727112241189) (lf 125351036895272) (lf 57727112241189) (lf 57727112241189)) (node (lf 1695823) (lf 138001058430984) (lf 1695823) (lf 1695823)) (node (lf 811091) (lf 7969885235038023893014) (lf 811091) (lf 811091)) (lf 119852807454731))) (node (node (node (lf 109960827576454) (lf 136348770959414) (lf 109960827576454) (lf 109960827576454)) (node (lf 11879702701) (lf 1035922479140995116) (lf 11879702701) (lf 11879702701)) (node (lf 52232909840411) (lf 1130514568956166192) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227913) (lf 972881984123240484) (lf 3227913) (lf 3227913))) (node (node (lf 1319063) (lf 1117010364661170262) (lf 1319063) (lf 1319063)) (node (lf 1153027620231119024) (lf 7896107285733515526202) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15504007331) (lf 8191093033839028895752) (lf 15504007331) (lf 15504007331)) (node (lf 3391803) (lf 909831590145245232) (lf 3391803) (lf 3391803))) (node (node (lf 12953329823) (lf 963875879145439260) (lf 12953329823) (lf 12953329823)) (node (lf 57729796874309) (lf 8486484168583169130568) (lf 57729796874309) (lf 57729796874309)) (node (lf 16712016073) (lf 855768600991186956) (lf 16712016073) (lf 16712016073)) (lf 3391859)) (node (node (lf 90068884532267570048622602) (lf 1035933474257109032) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040845519) (lf 1130512367516958732) (lf 16040845519) (lf 16040845519)) (node (lf 958565) (lf 891813891624452122) (lf 958565) (lf 958565)) (lf 3624206347))) (node (node (node (lf 94567664820362) (lf 981890277923356679) (lf 94567664820362) (lf 94567664820362)) (node (lf 30239992635415) (lf 864793387331960886) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224362949183415074970) (lf 138003206357080) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211543) (lf 828759099599880230) (lf 3211543) (lf 3211543))) (node (node (lf 1269787) (lf 1117019160485757030) (lf 1269787) (lf 1269787)) (node (lf 15235375299) (lf 8634058113476532584506) (lf 15235375299) (lf 15235375299)) (node (lf 127558718603428) (lf 828759097586614280) (lf 127558718603428) (lf 127558718603428)) (node (lf 3293511) (lf 1044942878038360132) (lf 3293511) (lf 3293511))) (node (node (lf 12013887651) (lf 126450682986524) (lf 12013887651) (lf 12013887651)) (node (lf 119310502109321) (lf 1053967664244621396) (lf 119310502109321) (lf 119310502109321)) (node (lf 1126030764498567338) (lf 7969786150348663422988) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3416479)) (node (node (lf 1417261) (lf 981902372551442472) (lf 1417261) (lf 1417261)) (node (lf 12544308438262711230546) (lf 1130494776270176282) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 136356019618006) (lf 7453223284083444187168) (lf 136356019618006) (lf 136356019618006)) (lf 125351036780555)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963864887317676076) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 96768634421388) (lf 1035922479140749356) (lf 96768634421388) (lf 96768634421388)) (node (lf 135804653068487) (lf 1130500274499485732) (lf 135804653068487) (lf 135804653068487)) (node (lf 761917) (lf 8781559994178788212768) (lf 761917) (lf 761917))) (node (node (lf 1695919) (lf 981894679258415176) (lf 1695919) (lf 1695919)) (node (lf 1126004372998078618) (lf 1117002666804314166) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 122610177982670) (lf 6051207670890045292552) (lf 122610177982670) (lf 122610177982670)) (node (lf 3211559) (lf 909818389563260966) (lf 3211559) (lf 3211559))) (node (node (lf 85837127663781805736280076) (lf 94563637493788) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 98531217785703672605851654) (lf 1116998268757901376) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805726941383) (lf 999903580008464392) (lf 135805726941383) (lf 135805726941383)) (node (lf 3490139) (lf 909835989131280454) (lf 3490139) (lf 3490139))) (node (node (lf 56628540203047) (lf 900814488306286632) (lf 56628540203047) (lf 56628540203047)) (node (lf 129207314800843) (lf 9150639022727563657306) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040927409) (lf 7453232285785140805654) (lf 16040927409) (lf 16040927409)) (lf 3624108043))) (node (node (node (lf 581639) (lf 9328820278) (lf 581639) (lf 581639)) (node (lf 16040452263) (lf 8486367059599694495788) (lf 16040452263) (lf 16040452263)) (node (lf 8120901717) (lf 1130500274902138922) (lf 8120901717) (lf 8120901717)) (node (lf 3219847) (lf 7969759141945038684196) (lf 3219847) (lf 3219847))) (node (node (lf 10805715081) (lf 126450682986507) (lf 10805715081) (lf 10805715081)) (node (lf 105565935485086) (lf 1117018059967332406) (lf 105565935485086) (lf 105565935485086)) (node (lf 1585317652275527712) (lf 6493974564656153624584) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 3457325) (lf 1044936280029069354) (lf 3457325) (lf 3457325))) (node (node (lf 14966579355) (lf 136347495350300) (lf 14966579355) (lf 14966579355)) (node (lf 1646665) (lf 963880277192114248) (lf 1646665) (lf 1646665)) (node (lf 66527500738601) (lf 8781559980984648679432) (lf 66527500738601) (lf 66527500738601)) (node (lf 3359083) (lf 1044942872669454404) (lf 3359083) (lf 3359083))) (node (node (lf 26940786647049) (lf 900822184887795752) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449747535) (lf 137997836746760) (lf 7449747535) (lf 7449747535)) (node (lf 2056439) (lf 7453205266386399789082) (lf 2056439) (lf 2056439)) (lf 126452897726492))) (node (node (node (lf 352267) (lf 963872584167505978) (lf 352267) (lf 352267)) (node (lf 12953460881) (lf 8412679162496524402732) (lf 12953460881) (lf 12953460881)) (node (lf 12765570287955624935450) (lf 1130531061630828592) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3178765) (lf 7969885242734605287460) (lf 3178765) (lf 3178765))) (node (node (lf 10805764233) (lf 1053962168901124186) (lf 10805764233) (lf 10805764233)) (node (lf 1597507) (lf 8633977048683239768122) (lf 1597507) (lf 1597507)) (node (lf 59930430972003) (lf 6494001586253917896712) (lf 59930430972003) (lf 59930430972003)) (node (lf 3350935) (lf 107764891713604) (lf 3350935) (lf 3350935))) (node (node (lf 2617548835) (lf 1053947873035026460) (lf 2617548835) (lf 2617548835)) (node (lf 57729259970569) (lf 9150611991234194735176) (lf 57729259970569) (lf 57729259970569)) (node (lf 59930565173323) (lf 828752500785184780) (lf 59930565173323) (lf 59930565173323)) (lf 3252619)) (node (node (lf 129204361732267) (lf 963880277192015912) (lf 129204361732267) (lf 129204361732267)) (node (lf 1728595) (lf 1130493676490096662) (lf 1728595) (lf 1728595)) (node (lf 8121147495) (lf 972881983452151834) (lf 8121147495) (lf 8121147495)) (lf 105557411561483))) (node (node (node (lf 647179) (lf 1026926274868150283) (lf 647179) (lf 647179)) (node (lf 11437512780695877238806) (lf 1035930175722176566) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6241869909) (lf 1130514570432561222) (lf 6241869909) (lf 6241869909)) (node (lf 3162395) (lf 8560081975002093977638) (lf 3162395) (lf 3162395))) (node (node (lf 50031738724379) (lf 94560953106460) (lf 50031738724379) (lf 50031738724379)) (node (lf 55531042054213) (lf 9150611983537613340730) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273482311) (lf 7969786148149640167432) (lf 57731273482311) (lf 57731273482311)) (node (lf 3244363) (lf 999907981276201030) (lf 3244363) (lf 3244363))) (node (node (lf 55528357404707) (lf 1035945568885194780) (lf 55528357404707) (lf 55528357404707)) (node (lf 1044945627757707400) (lf 1117021358502264916) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7315693613) (lf 1044936278015803404) (lf 7315693613) (lf 7315693613)) (lf 3539325)) (node (node (lf 24741897609229) (lf 1117010363385823272) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232775721031) (lf 138001058578458) (lf 52232775721031) (lf 52232775721031)) (node (lf 1693419988264583256) (lf 747685504442744864) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 128652189450280)))) (node (node (node (node (lf 1335435) (lf 1026915282369413164) (lf 1335435) (lf 1335435)) (node (lf 7449485359) (lf 7379535393577343860780) (lf 7449485359) (lf 7449485359)) (node (lf 9076798002144061571222) (lf 1130512369127571492) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2105565) (lf 6272640672762163413028) (lf 2105565) (lf 2105565))) (node (node (lf 2214731789) (lf 1035937872303685643) (lf 2214731789) (lf 2214731789)) (node (lf 4362575931) (lf 126450682986550) (lf 4362575931) (lf 4362575931)) (node (lf 122609909481630) (lf 855766401699463176) (lf 122609909481630) (lf 122609909481630)) (node (lf 3375401) (lf 8781559997477323096102) (lf 3375401) (lf 3375401))) (node (node (lf 2214846491) (lf 1035922479140667420) (lf 2214846491) (lf 2214846491)) (node (lf 127007083520195) (lf 8634040102376557953088) (lf 127007083520195) (lf 127007083520195)) (node (lf 8781695141208057757862) (lf 882780299124572168) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3408225) (lf 111063425744970) (lf 3408225) (lf 3408225))) (node (node (lf 88859811120685952352403462) (lf 1026915279751708712) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13624713357) (lf 1130480481410842632) (lf 13624713357) (lf 13624713357)) (node (lf 15973810352) (lf 909828289865531414) (lf 15973810352) (lf 15973810352)) (lf 102263909990428))) (node (node (node (lf 1630343) (lf 119856096297014) (lf 1630343) (lf 1630343)) (node (lf 26941189365801) (lf 7896107278036934131756) (lf 26941189365801) (lf 26941189365801)) (node (lf 14564384969) (lf 1130512369530224682) (lf 14564384969) (lf 14564384969)) (node (lf 3318163) (lf 7969786163542802956324) (lf 3318163) (lf 3318163))) (node (node (lf 1812127763) (lf 136348770959444) (lf 1812127763) (lf 1812127763)) (node (lf 175926223011872) (lf 864793388674187322) (lf 175926223011872) (lf 175926223011872)) (node (lf 7181492323) (lf 7969714090555602108424) (lf 7181492323) (lf 7181492323)) (node (lf 3244337) (lf 7969885246033140170794) (lf 3244337) (lf 3244337))) (node (node (lf 8191210140627843104918) (lf 963872580610506780) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 40136939708425) (lf 1053952271081701448) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835916005) (lf 8191327221019652587528) (lf 136904835916005) (lf 136904835916005)) (node (lf 3539307) (lf 8191327255104513048646) (lf 3539307) (lf 3539307))) (node (node (lf 10920940892388331929636) (lf 1035930175722176552) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 6375989319) (lf 1130491476795719692) (lf 6375989319) (lf 6375989319)) (node (lf 2056419) (lf 828753601236353050) (lf 2056419) (lf 2056419)) (lf 128652189450268))) (node (node (node (lf 1400971) (lf 1035930178205564986) (lf 1400971) (lf 1400971)) (node (lf 3691405347) (lf 8412697176895033917484) (lf 3691405347) (lf 3691405347)) (node (lf 121510733439131) (lf 138002266783818) (lf 121510733439131) (lf 121510733439131)) (node (lf 3326221) (lf 7969903257133114802212) (lf 3326221) (lf 3326221))) (node (node (lf 1777825) (lf 1035953265466703883) (lf 1777825) (lf 1777825)) (node (lf 13356277955) (lf 1035930175722389562) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076773038304280644) (lf 7453232278088559411208) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3506497) (lf 118760007991384) (lf 3506497) (lf 3506497))) (node (node (lf 87650737709102135901454371) (lf 981894675969933340) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 57730333745161) (lf 1026938369496236116) (lf 57730333745161) (lf 57730333745161)) (node (lf 13355938164705535475786) (lf 828753600296828940) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3449251)) (node (node (lf 102816082649251) (lf 1053952271081603112) (lf 102816082649251) (lf 102816082649251)) (node (lf 5704933395) (lf 1130512368188047382) (lf 5704933395) (lf 5704933395)) (node (lf 974935) (lf 7969885237237047148570) (lf 974935) (lf 974935)) (lf 9060384808))) (node (node (node (lf 1187975) (lf 1035933476740448320) (lf 1187975) (lf 1187975)) (node (lf 2039993) (lf 963875879145439286) (lf 2039993) (lf 2039993)) (node (lf 6241820701) (lf 1130534361642156102) (lf 6241820701) (lf 6241820701)) (node (lf 3375389) (lf 909828290939273254) (lf 3375389) (lf 3375389))) (node (node (lf 85232590831888008332066826) (lf 109955994943516) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11953940559313576148996) (lf 900825484228100160) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 65428391780423) (lf 882806691161735176) (lf 65428391780423) (lf 65428391780423)) (node (lf 3342673) (lf 972888582535184458) (lf 3342673) (lf 3342673))) (node (node (lf 88255274378863047984037892) (lf 1035947767908483100) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663051) (lf 9150566962934502342742) (lf 1663051) (lf 1663051)) (node (lf 61030076833871) (lf 909804095912099852) (lf 61030076833871) (lf 61030076833871)) (lf 3441023)) (node (node (lf 59926672416781) (lf 1035953265466703912) (lf 59926672416781) (lf 59926672416781)) (node (lf 47834326425623) (lf 1130534358689366042) (lf 47834326425623) (lf 47834326425623)) (node (lf 136904835801273) (lf 891813892027105312) (lf 136904835801273) (lf 136904835801273)) (lf 94561624227847))))) (node (node (node (node (node (lf 286725) (lf 864785690750451723) (lf 286725) (lf 286725)) (node (lf 97318390292645) (lf 1117021358502264872) (lf 97318390292645) (lf 97318390292645)) (node (lf 103367511405016791359471638) (lf 138001461280800) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1153058409375531192) (lf 909831589071503392) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1433739) (lf 1116998269764829248) (lf 1433739) (lf 1433739)) (node (lf 1414163272302936090) (lf 1116998268757737526) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 778327) (lf 138004682096720) (lf 778327) (lf 778327)) (node (lf 3211553) (lf 1071957877524906022) (lf 3211553) (lf 3211553))) (node (node (lf 119859250946186) (lf 126450682626076) (lf 119859250946186) (lf 119859250946186)) (node (lf 125357748953282) (lf 8633977051981774651456) (lf 125357748953282) (lf 125357748953282)) (node (lf 128108608643271) (lf 999900281473581064) (lf 128108608643271) (lf 128108608643271)) (node (lf 3490133) (lf 122058139484240) (lf 3490133) (lf 3490133))) (node (node (lf 15369347237) (lf 1117018059967332380) (lf 15369347237) (lf 15369347237)) (node (lf 13893198019) (lf 9150621006130030886998) (lf 13893198019) (lf 13893198019)) (node (lf 16040943847) (lf 828750302432985110) (lf 16040943847) (lf 16040943847)) (lf 126452897726475))) (node (node (node (lf 2483101701) (lf 1116987274916986924) (lf 2483101701) (lf 2483101701)) (node (lf 11879702695) (lf 8633913990591875072044) (lf 11879702695) (lf 11879702695)) (node (lf 5973401685) (lf 1130496976098770982) (lf 5973401685) (lf 5973401685)) (node (lf 25636487262) (lf 7969741127546529169444) (lf 25636487262) (lf 25636487262))) (node (node (lf 5435957257) (lf 117657073008724) (lf 5435957257) (lf 5435957257)) (node (lf 4094009373) (lf 1117010363385823286) (lf 4094009373) (lf 4094009373)) (node (lf 6376071201) (lf 828747002958528520) (lf 6376071201) (lf 6376071201)) (node (lf 3244331) (lf 855780697632538666) (lf 3244331) (lf 3244331))) (node (node (lf 6375596055) (lf 109955995058204) (lf 6375596055) (lf 6375596055)) (node (lf 127008023044291) (lf 9150566950839874437184) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500755045) (lf 891787498379329544) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391845) (lf 999917877283504216) (lf 3391845) (lf 3391845))) (node (node (lf 1035923583015338118) (lf 109955995058216) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14765605004) (lf 1130494775062216712) (lf 14765605004) (lf 14765605004)) (node (lf 974947) (lf 909831588400414742) (lf 974947) (lf 974947)) (lf 9328820252))) (node (node (node (lf 79791760605864921497911300) (lf 128652189450294) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 91880723694654925561987088) (lf 963864884029325356) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 51133398212635) (lf 1130534359763107882) (lf 51133398212635) (lf 51133398212635)) (node (lf 3383707) (lf 1044936279626416164) (lf 3383707) (lf 3383707))) (node (node (lf 10256777044239291965446) (lf 1035945568885194763) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 141300197744817) (lf 8633941019886220738618) (lf 141300197744817) (lf 141300197744817)) (node (lf 15369789603) (lf 7305649318299359805448) (lf 15369789603) (lf 15369789603)) (node (lf 3424567) (lf 972878686393663536) (lf 3424567) (lf 3424567))) (node (node (lf 4362346525) (lf 1116994970222805020) (lf 4362346525) (lf 4362346525)) (node (lf 48933166964745) (lf 8634040106774604464200) (lf 48933166964745) (lf 48933166964745)) (node (lf 16712016101) (lf 828744804203675660) (lf 16712016101) (lf 16712016101)) (node (lf 3342703) (lf 1071975465952673872) (lf 3342703) (lf 3342703))) (node (node (lf 58827831861283) (lf 963875879145439272) (lf 58827831861283) (lf 58827831861283)) (node (lf 16040714443) (lf 1130500272888872972) (lf 16040714443) (lf 16040714443)) (node (lf 1728691) (lf 8191120065332397817882) (lf 1728691) (lf 1728691)) (lf 94560953106443))) (node (node (node (lf 9887652990688889487364) (lf 900825483422728203) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1466533) (lf 9150611975841031946284) (lf 1466533) (lf 1466533)) (node (lf 9224371956933029675210) (lf 138001998397510) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293455) (lf 8781695104366632828964) (lf 3293455) (lf 3293455))) (node (node (lf 14564139169) (lf 1053968765702455398) (lf 14564139169) (lf 14564139169)) (node (lf 14161600707) (lf 9150548933142830039098) (lf 14161600707) (lf 14161600707)) (node (lf 128108474425509) (lf 828755799051681800) (lf 128108474425509) (lf 128108474425509)) (node (lf 3211591) (lf 909834889216999492) (lf 3211591) (lf 3211591))) (node (node (lf 11476983971) (lf 117653516222492) (lf 11476983971) (lf 11476983971)) (node (lf 119310502125705) (lf 1035947767908483156) (lf 119310502125705) (lf 119310502125705)) (node (lf 131407411765419) (lf 7969759128750899150860) (lf 131407411765419) (lf 131407411765419)) (lf 3219847)) (node (node (lf 8633913991695816810634) (lf 126450682986536) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 119861130453186) (lf 1130534358420930582) (lf 119861130453186) (lf 119861130453186)) (node (lf 16712130791) (lf 6125057710773940551712) (lf 16712130791) (lf 16712130791)) (lf 119856096297000)))) (node (node (node (node (lf 286731) (lf 94567060373548) (lf 286731) (lf 286731)) (node (lf 96768634470564) (lf 94563637575724) (lf 96768634470564) (lf 96768634470564)) (node (lf 122610110881943) (lf 1130525562998865952) (lf 122610110881943) (lf 122610110881943)) (node (lf 958573) (lf 7969885240535582031904) (lf 958573) (lf 958573))) (node (node (lf 1695879) (lf 109960491597896) (lf 1695879) (lf 1695879)) (node (lf 105015911211163) (lf 1026930672914726966) (lf 105015911211163) (lf 105015911211163)) (node (lf 6376087583) (lf 855760904141242376) (lf 6376087583) (lf 6376087583)) (node (lf 3195173) (lf 7453376409769309945894) (lf 3195173) (lf 3195173))) (node (node (lf 51129505521691) (lf 837764092583575580) (lf 51129505521691) (lf 51129505521691)) (node (lf 47834057990211) (lf 1026926274868314176) (lf 47834057990211) (lf 47834057990211)) (node (lf 135805324288199) (lf 909831587460890632) (lf 135805324288199) (lf 135805324288199)) (node (lf 3359067) (lf 1044953873154637912) (lf 3359067) (lf 3359067))) (node (node (lf 30239724216359) (lf 94561624227880) (lf 30239724216359) (lf 30239724216359)) (node (lf 15772246211) (lf 9150612001129799385178) (lf 15772246211) (lf 15772246211)) (node (lf 16040911023) (lf 828752501456273430) (lf 16040911023) (lf 16040911023)) (lf 94567328481308))) (node (node (node (lf 73735) (lf 109960223064118) (lf 73735) (lf 73735)) (node (lf 12819226795) (lf 7896071249239915102252) (lf 12819226795) (lf 12819226795)) (node (lf 8120901719) (lf 1130514568285077542) (lf 8120901719) (lf 8120901719)) (node (lf 3162371) (lf 828755800930730020) (lf 3162371) (lf 3162371))) (node (node (lf 9731940489) (lf 125351037141003) (lf 9731940489) (lf 9731940489)) (node (lf 105565935583406) (lf 1117012562409111606) (lf 105565935583406) (lf 105565935583406)) (node (lf 1585318752055656528) (lf 8781343808202534502408) (lf 1585318752055656528) (lf 1585318752055656528)) (node (lf 3375405) (lf 101166478917674) (lf 3375405) (lf 3375405))) (node (node (lf 14966595743) (lf 125351036895260) (lf 14966595743) (lf 14966595743)) (node (lf 8486466154191170060422) (lf 8634112159970596012096) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500754985) (lf 909801896888844296) (lf 66527500754985) (lf 66527500754985)) (node (lf 3359079) (lf 7969885260326791331908) (lf 3359079) (lf 3359079))) (node (node (lf 26940786663433) (lf 126450682740776) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436465227) (lf 138001461084168) (lf 5436465227) (lf 5436465227)) (node (lf 811059) (lf 8191264178321450680342) (lf 811059) (lf 811059)) (lf 119856096296988))) (node (node (node (lf 1138699) (lf 864793392365174842) (lf 1138699) (lf 1138699)) (node (lf 12953460911) (lf 1053936877918912556) (lf 12953460911) (lf 12953460911)) (node (lf 50033349713947) (lf 138000521101360) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260681) (lf 7305793448880598712356) (lf 3260681) (lf 3260681))) (node (node (lf 1237129) (lf 1026940568519524363) (lf 1237129) (lf 1237129)) (node (lf 1153027620231119008) (lf 8043681238323460374586) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15772442819) (lf 8560027915313891016712) (lf 15772442819) (lf 15772442819)) (node (lf 3473723) (lf 972881984928546864) (lf 3473723) (lf 3473723))) (node (node (lf 12953329809) (lf 981890277923356700) (lf 12953329809) (lf 12953329809)) (node (lf 44535120437257) (lf 9150566955237920948296) (lf 44535120437257) (lf 44535120437257)) (node (lf 1117020816129425608) (lf 7453178237092054122508) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3424627)) (node (node (lf 90068884532266470469812234) (lf 1053947873035026472) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5436465225) (lf 1130514566540247052) (lf 5436465225) (lf 5436465225)) (node (lf 958549) (lf 909828290133966874) (lf 958549) (lf 958549)) (lf 9328574504))) (node (node (node (lf 647185) (lf 981890277923356683) (lf 647185) (lf 647185)) (node (lf 1396146124410372118) (lf 900822184887795766) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 9224371956382669815962) (lf 138003609010270) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227927) (lf 7305703377987562766374) (lf 3227927) (lf 3227927))) (node (node (lf 32437673631771) (lf 1117019159478976523) (lf 32437673631771) (lf 32437673631771)) (node (lf 8338874188302428700867) (lf 9150566947541339553850) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 125909249589412) (lf 855780695350837256) (lf 125909249589412) (lf 125909249589412)) (node (lf 3342663) (lf 909835988728627270) (lf 3342663) (lf 3342663))) (node (node (lf 15235113123) (lf 128649974677532) (lf 15235113123) (lf 15235113123)) (node (lf 128106595131529) (lf 1117018059967332436) (lf 128106595131529) (lf 128106595131529)) (node (lf 1126029114627145898) (lf 104465953816588) (lf 1126029114627145898) (lf 1126029114627145898)) (lf 3441021)) (node (node (lf 26941055131685) (lf 1026938369496236072) (lf 26941055131685) (lf 26941055131685)) (node (lf 12544308438262509879364) (lf 765696606900404250) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2039929) (lf 6494001599448057430048) (lf 2039929) (lf 2039929)) (lf 125353654517800)))) (node (node (node (node (lf 1138823) (lf 981879282806915083) (lf 1138823) (lf 1138823)) (node (lf 1433647) (lf 1053936877918666796) (lf 1433647) (lf 1433647)) (node (lf 122609976533143) (lf 138001058660388) (lf 122609976533143) (lf 122609976533143)) (node (lf 1711431637323710524) (lf 1044923081460154400) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 7600842271574581133446) (lf 1026930675263766600) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1126004372998013082) (lf 117653516222518) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1004422578034032798) (lf 6124994647185017716744) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3227943) (lf 7969903258232626429990) (lf 3227943) (lf 3227943))) (node (node (lf 10478164998020038606860) (lf 963864884028997660) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 98531217821735768226848774) (lf 8043744292016778559552) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407143297191) (lf 1044939576282251272) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539291) (lf 108864402489414) (lf 3539291) (lf 3539291))) (node (node (lf 88858040197222780681601030) (lf 94563637493800) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129207314768067) (lf 9150621013826612281444) (lf 129207314768067) (lf 129207314768067)) (node (lf 17248886961) (lf 828755799991205910) (lf 17248886961) (lf 17248886961)) (lf 9328574492))) (node (node (node (lf 1122439) (lf 117656804573238) (lf 1122439) (lf 1122439)) (node (lf 16040583343) (lf 8633941012189639344172) (lf 16040583343) (lf 16040583343)) (node (lf 66526426865737) (lf 138001058709546) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227907) (lf 828759099465662500) (lf 3227907) (lf 3227907))) (node (node (lf 11879456905) (lf 128652189450324) (lf 11879456905) (lf 11879456905)) (node (lf 105015844126878) (lf 1117019159478976566) (lf 105015844126878) (lf 105015844126878)) (node (lf 1859683) (lf 828750301493461000) (lf 1859683) (lf 1859683)) (node (lf 3522861) (lf 909831589742592042) (lf 3522861) (lf 3522861))) (node (node (lf 12819095703) (lf 864793387331960860) (lf 12819095703) (lf 12819095703)) (node (lf 44535120453701) (lf 981894675970031688) (lf 44535120453701) (lf 44535120453701)) (node (lf 57731139051561) (lf 972852292208951304) (lf 57731139051561) (lf 57731139051561)) (node (lf 3391851) (lf 8560262135479863541828) (lf 3391851) (lf 3391851))) (node (node (lf 57727649128485) (lf 102260219002920) (lf 57727649128485) (lf 57727649128485)) (node (lf 5302214727) (lf 1130525561388253192) (lf 5302214727) (lf 5302214727)) (node (lf 2023651) (lf 828752501724708890) (lf 2023651) (lf 2023651)) (lf 126450682527755))) (node (node (node (lf 614411) (lf 1026922976333217803) (lf 614411) (lf 614411)) (node (lf 864788446912544912) (lf 8486466138791496826924) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12765561280206010400794) (lf 1130534360165761072) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3195149) (lf 8560181053094384680996) (lf 3195149) (lf 3195149))) (node (node (lf 12416376969) (lf 1117012562409111563) (lf 12416376969) (lf 12416376969)) (node (lf 4765294659) (lf 9150485882748046737466) (lf 4765294659) (lf 4765294659)) (node (lf 57731139264581) (lf 828753600028393480) (lf 57731139264581) (lf 57731139264581)) (node (lf 3375425) (lf 108864403341382) (lf 3375425) (lf 3375425))) (node (node (lf 2885984291) (lf 1116998268757737500) (lf 2885984291) (lf 2885984291)) (node (lf 57730333810761) (lf 8634112164368642523208) (lf 57730333810761) (lf 57730333810761)) (node (lf 59930565173291) (lf 7453223273088327909388) (lf 59930565173291) (lf 59930565173291)) (lf 3375481)) (node (node (lf 102815948431523) (lf 981894675969933352) (lf 102815948431523) (lf 102815948431523)) (node (lf 5839167571) (lf 1130496975025029142) (lf 5839167571) (lf 5839167571)) (node (lf 8121147479) (lf 999903581216423962) (lf 8121147479) (lf 8121147479)) (lf 105562444922920))) (node (node (node (lf 647215) (lf 1026926277485690944) (lf 647215) (lf 647215)) (node (lf 1396180759362191382) (lf 1116994970222805046) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 6241869853) (lf 138001997496390) (lf 6241869853) (lf 6241869853)) (node (lf 3195163) (lf 104465954029606) (lf 3195163) (lf 3195163))) (node (node (lf 50031738740763) (lf 3624206364) (lf 50031738740763) (lf 50031738740763)) (node (lf 46734143692805) (lf 8634112156672061128762) (lf 46734143692805) (lf 46734143692805)) (node (lf 61029942616135) (lf 8560081958509419560968) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342667) (lf 1044943977549987910) (lf 3342667) (lf 3342667))) (node (node (lf 55528357437477) (lf 1053959967663112220) (lf 55528357437477) (lf 55528357437477)) (node (lf 8560262138234951729288) (lf 8412697199984778100822) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1639370194860933164) (lf 972881982512627724) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3359103)) (node (node (lf 59926403964965) (lf 1026940568519524392) (lf 59926403964965) (lf 59926403964965)) (node (lf 52232775720983) (lf 138001461231642) (lf 52232775720983) (lf 52232775720983)) (node (lf 1693419988130267224) (lf 7453250305681208459296) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 136347495235591)))) (node (node (node (node (lf 1597579) (lf 1035922481355735084) (lf 1597579) (lf 1597579)) (node (lf 3154468903) (lf 837764094328520748) (lf 3154468903) (lf 3154468903)) (node (lf 9076770979996205891734) (lf 1130514568150859812) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17181917404) (lf 6494001601647080685604) (lf 17181917404) (lf 17181917404))) (node (node (lf 3288473613) (lf 1035937874786959432) (lf 3288473613) (lf 3288473613)) (node (lf 4094124077) (lf 128649974677558) (lf 4094124077) (lf 4094124077)) (node (lf 1004422578034032798) (lf 7305586267904576503816) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3424553) (lf 972868784883367974) (lf 3424553) (lf 3424553))) (node (node (lf 2214846487) (lf 1053936877918584860) (lf 2214846487) (lf 2214846487)) (node (lf 118211393167559) (lf 9150548936441364922432) (lf 118211393167559) (lf 118211393167559)) (node (lf 9076843046387410583718) (lf 7969876220142187741192) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3440993) (lf 972888582937837642) (lf 3440993) (lf 3440993))) (node (node (lf 95668720124038) (lf 1035922479140667432) (lf 95668720124038) (lf 95668720124038)) (node (lf 14832672909) (lf 1130485978969063432) (lf 14832672909) (lf 14832672909)) (node (lf 17181819056) (lf 101165136740374) (lf 17181819056) (lf 17181819056)) (lf 105557411463179))) (node (node (node (lf 1122313) (lf 125351036895239) (lf 1122313) (lf 1122313)) (node (lf 35737416622121) (lf 8412616112101741101100) (lf 35737416622121) (lf 35737416622121)) (node (lf 16711885015) (lf 1130514568553513002) (lf 16711885015) (lf 16711885015)) (node (lf 3350935) (lf 8560081973902582349860) (lf 3350935) (lf 3350935))) (node (node (lf 5570256915) (lf 981902375571374166) (lf 5570256915) (lf 5570256915)) (node (lf 1441187618913386528) (lf 7896071256936496496698) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6913024035) (lf 8781370829800298774536) (lf 6913024035) (lf 6913024035)) (node (lf 3260721) (lf 8781541985277836836906) (lf 3260721) (lf 3260721))) (node (node (lf 1318945) (lf 981886979388424220) (lf 1318945) (lf 1318945)) (node (lf 48933703852103) (lf 1117002666804412488) (lf 48933703852103) (lf 48933703852103)) (node (lf 128108608659657) (lf 8560262102494514708488) (lf 128108608659657) (lf 128108608659657)) (node (lf 3195245) (lf 8560262136579375169606) (lf 3195245) (lf 3195245))) (node (node (lf 10920940888539839889416) (lf 1053944574500093992) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 7449731143) (lf 1130493675819008012) (lf 7449731143) (lf 7449731143)) (node (lf 2056403) (lf 7453232287984164061210) (lf 2056403) (lf 2056403)) (lf 136348502523932))) (node (node (node (lf 1663115) (lf 1053944576715079738) (lf 1663115) (lf 1663115)) (node (lf 3691405331) (lf 8486484153190006341676) (lf 3691405331) (lf 3691405331)) (node (lf 122610245066955) (lf 16845832272) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162383) (lf 8560199067492894195748) (lf 3162383) (lf 3162383))) (node (node (lf 1515657) (lf 1035953267949748324) (lf 1515657) (lf 1515657)) (node (lf 13624713411) (lf 1053944574500307002) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076773038304280612) (lf 7969741112153366380552) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522881) (lf 122058542874718) (lf 3522881) (lf 3522881))) (node (node (lf 11208532131) (lf 1026930672914726940) (lf 11208532131) (lf 11208532131)) (node (lf 119310502125765) (lf 1035945568885194836) (lf 119310502125765) (lf 119310502125765)) (node (lf 13355938164705535475754) (lf 855775198061051916) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3473785)) (node (node (lf 129205167055019) (lf 1117002666804314152) (lf 129205167055019) (lf 129205167055019)) (node (lf 6107619411) (lf 1130514567211335702) (lf 6107619411) (lf 6107619411)) (node (lf 974903) (lf 909811792493494298) (lf 974903) (lf 974903)) (lf 5637472267))) (node (node (node (lf 1302673) (lf 1053947874981527616) (lf 1302673) (lf 1302673)) (node (lf 16711688377) (lf 981890277923356726) (lf 16711688377) (lf 16711688377)) (node (lf 1810651) (lf 1130525565817438282) (lf 1810651) (lf 1810651)) (node (lf 3391773) (lf 101166210482214) (lf 3391773) (lf 3391773))) (node (node (lf 85232590957989897410068490) (lf 5637472284) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13490495683) (lf 7896107289032050409536) (lf 13490495683) (lf 13490495683)) (node (lf 61029808136231) (lf 891813890416492552) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375445) (lf 999910180299456586) (lf 3375445) (lf 3375445))) (node (node (lf 10773348921001831055364) (lf 1053962166686400540) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12175256455500754599946) (lf 8486529212276024311894) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449960495) (lf 8560199054298754662412) (lf 7449960495) (lf 7449960495)) (lf 3473791)) (node (node (lf 90671650296583557193433100) (lf 1053967664244621352) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 52232641372183) (lf 1130494776672829472) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153058410315186392) (lf 909828290536620064) (lf 1153058410315186392) (lf 1153058410315186392)) (lf 94567328563244))))))
set_option maxRecDepth 524288 in
private def p29986 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3132377c6d50ddd433e02c86090c1a08240f35053a0a601e2866c66100f1432e1158598a153017485450c9a1560b02863c0b304ad4316304860d00ba081c0f4506fa0de052a861d06d0cb1430605e80c2a17f11cc1ef848308a53da601d8f68a17b08a415950bb80aa07220ded09b037a1a843af509b8b96426a7e8c2a304820b0234fcfd10d3d42e614e82baa153182430690a8a16f1dec366c76d0d9942d601780a3023e052c06190390d1142ce3a286a88cbb1bf436a865ca1631aac38c865aa15f2fac106c0b3041a095a856c0590166083403650ab8eb61b6a854c167045a07aa853c5f3214b185c3ac876d0ed51a863a486a0a1470344850c0cd059d190e32187069ed3089c7b4509f9f6212c284ec7570ef21ddc2428fe8a137174c2f9509984f209aa84bc77b0e231db43885095890a2e527f6d0390d4d1b2e84286cb0ef23fb23adc75d0eb5424e3338078a0231c3439187808e031db43805009a12640248088bf4a127421c5fb5091873231a2847c1eb18713f7e15d8fdf0d9542362ee84870c49422e63483bb18e5422684182d2821304c4084508780b6182c3068106a10b096c1425083816240c2840c0af206141fe03f808500d941f630682b6a0f7046c600811d02122fc283cc0330cca1a6403c8581033941de0e5807920361a92351c7650d4540263069008a0eb182c3048c3f1f4e30f2318c033043a01e432f86310d72183415790738572092a838c7550d2d41be344906d8eaa1932835c7790d9541a616f83aaa0cf024c15b50658c1618247d38c768d771a9435d8248a0c7183409682b6a0c330bc27f8c748caf1d9c32b4ffb9ff609227b9c5b30c2e3dcc3a5505fa0b6189282ec5cb1fd2416e30b8f730eed191e32387770c49401626f85b3200a1c9234ac0550066056482381cb0d2a41663b386a4a0af00cc8235055823a042c03c806520a7197c3b28654a0a30eec1df8c748c7f1bbc03c863f0cd1413e3318078a09b01e418a866320971d54374504982a607aa823c1590331411616d83ff0631410e305860907760efc6268fa7189541062ad82db089a0e12005c05503e2027c005503f9f4e31e281ec043000a030a81dc6190b3d1aee3b386baa0731d5433750378cde1d54331463d8c7a1b02005c21d0c1618241238ffd0d72002c01880350c622f5c5ee86a31f4e072c81ac55b17bd40ce029805517e140c602c806ca05f1d943354635806218d2816c031004e028c815c0431ff301e47fc8648a05308cc0cfc03b033d306e60d8ba5067a3072813c4f30631409630682c3055d402e15c82ae8d27402c34950238246030a810c7650d25407e3b38676a03b05840f546e58eca1b9280dc7670cc14066096860d04520b14159501785720eb480ac14b00f23fe43425013856e08a4169463980fe095a31ac0bd00f2198433186350c7219dc33780fd09060312808c1330211403e33887450d31403606180430cd6402e3b28648a01309e41574c63a00e09e463150078c1a0aba802c7790e953ffe306860900ba3ffa7c5c05f1f15400e3bd87378eda1cda800c69b00f218f43334fff845e079a7fec2471ff701e435c8ff98eca197a7fbc60b0c120ef41dc8ff598fa3e9c6404ff38c1a022c04682b69fe3183403f8081056d3fbe01d82331ed3057c0cf46c98ba6188c7b28f4c82131834305805b02110ac62e98f68855f0ac404882ae8c8b1914364416b82d205ac2e446438c861d827f6c6d705793fae2ea852d1e993fa62e986249f933f2436546418eb6190436d82ba9fcf08ec15d45e18bc20c342014fe58e42190c7f1c6dd05793f1e3148fc69fc33e440114fdf8c8e1b5a7eec4b10b9e0f5c38f870307d93f6e0b081889fb3177c3124fd7857a09cc7eac6d70d871de43614fd38a9a16627e8c6410db517d62e585f49f9f11fc30f4fcd8bd210fc7e5c62b04f6180a3a7c74f0b651c0e3ae87028da31c5439186d08e1f1de43874fc98ef21d5a7e3c5410bfd3f1605c82569f8715342ff4fc18c821b1c1394fbf88063ef637f870b8ef21c2a7ddc255049e025a7dcc16f046207927dbc22f03c53ed611681e49f6711fc1c883a09f631d6c3ae871e9f5f177c1384fad8b9e10a41eb83ea9f57058c0b082989f530a5414c805d02c208bc0f24fa780be0f0c17283989f4b3e9469b83411a513e967cf8d3b068a349a7d1c6930eca1ae214cc60d05313e8603f80830935105e20b84969f3f0d5c19f8d2c80030024002800107620cfc1fc8313018a3e763758f9b8e8a19c27ccc32d0a1f141c28785c89f2f09841354f958112023c0114f938c2e1ca43ae876e9f23058c0b285c89f1f00f41e1832a9f1b017c3048bb71f170f141cc4f898bd212527c3c3cd012d3e162db85c308393e0e31586069f03179c3024f7f80fa022c0a84f7d812205427bdc037016e013224cc03706de0132210c1810045106e21085b90835125624c809309293de61f185c71eea09aa7bbc61705761dac3b686d89eeb06140114f738ef21da27b8c5cb0be6137c7b7c7590e4f1db43934f6d8c2e1ad43a487709ed711cc2294f698be63d9e3118f658eae3d8e3bc87769ec3170c2dc851f0a3208d40cf4f5f8b9614e421c85f69ebb172c2ec85f49eb7096c7acc29d05053d5e0b3822d034d3d5623984831ea70f7c2284f51885e10e457f4f4f832606f27a6c5cb0be1) (ReplayFast.packedGroup 6 0x2fdc029901d02360244017860b0c12088c1e0824b18921af40cc869b0e32199c37680790d7e026c6348bcb089a433c8708b248d7b182c30484ff18ce1ae67d38c69089a2722125c223005e029403c865f0eca1ae4125400ba1ba2fdc029901d023601fc0488085005e182430682c91892029410d869718e60f047fe81ed03ce30e4005806d80da2f2a34bc21b01260244304859109e606647d1824a8c6302440cb874d048e19ac0cd90631792401c318821b043e300c600867384a23ffa318d0dd17d2014c08d80930122021401786090c1a30141618c03014a18c4608859109e6092c35e87550d2e066482386728c63300c1e08630979306bc6029025180519ae0cb90dd01221d343358bf720c62fa23a6c12f0276301a335c0530572066c0cb80910c1a091c33581af035606cc15786c1823601fc048802f203a312460c8c7104ae4314106859520d207b461c8bcb18e6087c04d83c120ed19ae0488197048e0ae40cd8093010a186c30586090c1a401c335901d00a6046c0498091011600bc305860918d6029c1d980790cbe198433187650ece1d5432486f30d2e0664279859118e613fc6338fa718d211341bf82d500120cb419a80468d7f024c042860b0c123e9c1cc8c6705aa0ffc1de83188d331db43a685b28cd7086c10f8c49187207ac867802107320e9a123cc6f20c6303a0cec1ed0391066e0cb809117fe418c61641979ff204ec0ce8197186612a461841978276028c86e811b01260214017860b0c12065c0cd82470cd61a2434587550e8a18dc326866f0d2e199435f8699008606bc0c7818d17e6314c02980bd00f200541dc82d521a11a66051811b005e000c00280c50d3206bc0c78c5300f20ffc1d983b920ca313234cc3f30146024c048808b005e012419a8699182a314c10f904707fe13cc1988c4a8d33028c5f5466b833604ec05186990cd61d9435c8bc90d822fae10d824a979304ec0d786c198a612a462746998c321834157813f03360b4c09d8699035e314c25380e318a11a6608d80a30296091c30c860d055e04fc0cd82d3027643740178bc900a602f434c80c50d7a1b0424387550e32314c32686670436012403c83cf19052f261348bea848f18340cd80a321ba046c0488085005e18240d58c170c9219343b287550cd61a2435e814b0d322fcc10d824703da07bc0f38bf08d3304ec08d80bd021603142438c5317a2086c12381ed20fd066e09d902518c212a462f4197a1ba046c0cb869917e62fd4161819a8d33046c0cb80a3005e014c05e90c1216a19ac338810b0eca1d140cd86490cca1a6460b8c5705862f2260bc02f0356009c0214bc9979242b460b4ff9833a3fe46164679817a014c33c80fa9ff343745fb80530146046c03f8085005e31146359043004a009c0148bcb1832319403690ad03da0e746248c69035e086c1d78ffc833b028c86e811b005e183415c82af033a2fdc0298c4518d6410c012802700522f2c60c8c65215a0e746248c69035e086c1d78ff90091410e86e8bf7017a04fc060813d0146046c017860b008a19243b2866b178d407604880850c1218340a98159211d311609f80c121ba04f4635834306b23114633840b18d9311619a809301160d0c1a78c6718ca0b741954c13895a31aa33cc60b0cf21d543378bc7818a15f61f98494833b0ae430682af1859066e804811b032e304c051802f00a6430433586710eca1d1432486650d32066c5e38c57004a06ac0214197814606bc10d8196833700bc08d90c10ce21d1434c866b0eca192432a8c130146024c04886090afa06740cb80430446001c013901d0336308e2798590833b028c03f8091005e06ac0d9825703da410c0ce8223203a165462290c51845410e0298091010a18243068153000e07ac5e2810b00c50676029811b0d32024c0488609033a13cc2c89079203b311c8628c248afb00bc08d90c10ce21d1435486990cca014c051809300fe02443048159043e01e40ce84f304ae16440f681cb203a15f409d8c729827028c08d807f012200bc8578053218219ac33887650e8a192433286990d52438c0d781ab0366315c8678257041a07b46098c2302b2087c2ca81cb00f206742be8c2498af046c04980910c1230540ac821f00f2067482184f30b22315a871c0a30236024c048802f0c12065c021821b043e088c0038027182a066c86784f30b22311a857c0a321ba046c04890af032e086c10f8bf3219e2fc2857d0dd012206bc0d590af17e5409e10c8c489917024c0488609076e0eec63c8c8b0a2f145c2c84c1b81260214017803f0c16182460f8fa70732307416a82df07fe306c18941a78126024404580850c1618246348fa70732319c01082d507fe409c0d350e18ab630e2824c517201a30740dc8c7aa07b13cc0d0500d81260244304850d0b2119ce8248c00832f00bc33987190d36065c0088007201919ce01786510ce640f27fbc3c11fed437e6058fa71811437609481350266436e6038c6f21b312a46355069a18a30e40498091010a186c3058609041a1654639855b18d241a41cc50d7857207b412b50d587720ecc1de906518d1407610f815900aa1824332869900f20674279857d0b223fdc645501ba07219e261ac01500f2406c31946ab8e321aaa60ac6090c1a305461a805d2039434e1158590a18b058486250d18732)) (q (ReplayFast.packedGroup 6 0x2fcc16a833507e60caa360cbc9075e321a338d0750776311a0cec1a70d2e437400590a92066024c048802f0c121644806851718f6302461e8c7706b6042c0ce8bcd0d4e42b43aa904917ad073609e813b001642a40e68c3b027a04ec0e680f5034e1a5c86e800b215240cc08d802f0c16182403c865f0cc21d943b386490d4a1af40ce8fa70e9a03d409c813b0d2e437400590a92066042c3388c730d82437400590a9206600bc0e88007188a0112338cbbb215a2f520cecc0902162f34856907f033a30720e6c1a70016024c048851718cd04f60d390dd001642a4819811b005e183433886ed17a204f45f08c63044201e432f87650d0a07345ee8c21181d2f760e6800b2152069c33890dd17a204f45f08c6304421bb4819811b0c1618242268bdd1f4e18d45ef4bdd834e437400590a92066046c31a8bdc839b437400590a92066069c376811b005e19c45e8813d17c2318c11080790cc21d9c352860b0c1203d45f181cd18f12f8e07a90dd001642a48198697034e1bb408d802f0ce22f4409e8be118c6088403c86630eaa19bc37486610ece1a943058609089a2f8c7d38c0b17be042c5e790ad20fe07b45fa4be381e6046c5ee848d17e52f8634b800b21ba04f481281a70126024428b8c5a97af19340244bd1834e04dc33c46ed81260244305860917a23fdc63c8c8b0dd92f4628b8c79076631da0e6cc0f1f4e042c63f8bd10ab641fc0f681cc9793182c3048ff48e33069c00580930122145c63c8c09095231da33cc60b0c12319c6378fa7089a31a2338d075089a310a0d3d0090e32002c854860b0c1218345f481a70ce22bb433c813b187231cc5f286c18ab631a233cc60b17d2069c304860d0ce22bb460d8bc90e320c2486e800b215240cc08d802f0b7a16d409e8c0118c601e42bd8be315d6305428c8543017a2b3c1a18be08ce32fa40d38c1b023600bc3608671027619e45ed467197d2306c5e4871921ba002c8549033023600bc09e8c6317ee01e41108671017a2f5a5fbc6c117d23092360cbe918362f2438c80f30d8204ec3388bf697d3306c38c8309001642a430585b50c1216fc09f812d025e2fa461c8c7317ca2f6c21183ff18d2156c2268b7a834f069c60d8bc90e32437400590a92066046c0178c4b17c601e46268c018612182c2da86090b7e108c09e8c0118c52f8e60d869721ba002c8549033023619843b3867701fa02f45f18bda9897069c60d8bc90e32437400590a92066046c01780f9189601e43388c4d827630ee61c822118e519c600590a921ba046c0498085005e182c304813d18c608845eb8c4307fe11345f98c3f0ce20e643a282d505be1bac189833d1875312e08d860b0cc61d543378c25090204ec0cdc19b0afa2fca612c65f0eca1a1460d869721ba046c306813d204a3014610d00b0295306e5e4871921ba002c8549033023600bc0608137033630e4639822100f219843b386f317ca41046344be5a1ba002c85490331792046c017871918e630e411080790126024404580850c1618241cc8be505be31920d3c7190612437400590a9206600bc30585b50c1216fc07a80f1182a04fc095812d025e2fa45ed8423187231cc1ff822116f6156c0d34c158d8204ec38c86c118c604dc184800b2152182c2da86090b7e108c5fb8c0184422f5c62183ff0afe2dea5fbc6c1026e1a5c0059025179243748549033023600bc03c86630eaa19bc5ec8bf307fe3182360cbc90e321a5c86e800b215240cc08d802f187231cc6038221021601e45e58661215a41fc3b38c1903da18cc35286c097eb437400590a9206607240e68157184a30842ad8c1a97ab2f5c5dd8bd520fe06760ab819c97e700bc06243858ab60e125f2c6630eaa1ba416a8021005e0cf481e831497931c641df8bc798c631ca38cc719077a0ec4641813b18d51c6634b90dd0e322fdc8128bf48e33024c30480910b2213cc005900d02361c646388c85026e04ec1a18be51792322238cc0930c1202442c884f3023600bc1a48bc717d22fcc603812b17b602f438c4bf38d2e40940968c0497d31d34637812d181d2f1e1a480930c1202442c884f3023600bc3058be9090204ec0cd80bd17e60c5437587450ce22f1a5f9c00920852fa634b8be918de2fae8128c6097d30d24049860901221644279811b21b204dc5f48bc9817a2f225f4c13f0d2e437409e8be3a04a2f625e9d06d0df52f26017871987fe03147ce83168a2f182428b41978776182c304819707820efc09786308ddb3e9c63f41a78236435403c86630eaa1ba40d346c1801642a461c90dd2066024c042802f0c1618240138157002a072c16a855b21211a5e30c86970b3d1afe8288c7d076e32020cdc19b18dd1af600586b9a15230e234bc00b0c321a5a34dc65f00f11a5e80685a08cd731542858c4a848f1654638400b801604ac09b824721b5199e6398223185918c681f8c7e8707156c1c142c98146301a005c00b048e2f8c0488bdb20c62f4c2548be0849740040cc4247801604ec0cdc13917b5065e305860907760efc86f400b8336065c86e80910e9a091c3188c0717ee014c00581af035606cc62c8c4905921b02005d0dd0c622fdc0cb8c070336407406080910e9a091c335802f18b2002c1258c730cce312405286968ccf024c30480910b22182c2de85b50b2a1ae428f424ba1ba) (ReplayFast.packedGroup 6 0x182c24d80f300a60f241e683c518ce2f1c63484ff05b619dc28b42478dce1d9c37941e780ba089404b400981e6014c017860b0c12091c004863118de30b46338125007a3e9c63481e70cce01e432f86610cc61d943b387550c921bcc337837f05aa004c34b833506b20cac63683f3082603145ed41e7801608ac2ca81e718e230e41ad821f0d7918c6305860907660ebc31846bd805e0e1233cc02f00f2197c3b28649008e001c12541e78c12183402e81e70707094c04b4009848e03cc029802f0c1618240448095075a31bc63381251f4e0f2c6348667178e01e432f86610eca1d9c32a86f306fe002433c8383187119e6304860d0d7a079c33c8bca8d2f18243058fa7005e186c00480470356306485683a68cf307b4033424780a600bc18483b10686091c376866718de049403c86630eaa1ba4243830906260c5c16a82db03924184640424786860ec4029802f18de30b40928247178e199c27f80790cc61d543748487062d091e1d880f300a60f1c63482db0cee145c27d82468cef1b9c338c7670de60dfa27ec02f09f903ce34b80f28c9b182c24d463f80f240dc06245f1801618340d3457d80161be437644fd808a002418943998c3218243a641c98c16182407bc05f073103ce079860b0392002c24d40f3839218641e6859f0016025430681c9079219e40e483cd0c32167c00580950c1a03cc63582b30586317a079c1c9079a18642cf81c9078a03cc634902518b903ce07b864d03920f345e380f304420d0c1e483ad012a023c2408053005e1864304860d05b6156c56a857d15ee13dc27e85990a92153457981a115f617340a98fe903a21ddc35387790eaa1d5c37485f1085e0c4a2bec60d0c120d0c56a85bd0b6a150c28c40f783920f1404a800b0c1a18fc1d6805303920f345e380f3044200bc07b80790cc61d5437483430c160b6c2be464d839203cc1e2809500161834326867118d20acc1618c5c8ce307241e685b5079216f42918bc7012a002c304860d0ab62bdc27f86708c9b07241e68bc701e608841e283ad012a014c005802f0c1a03dc03c86630eaa1ba433b84ff0a2e18fe15b8c6881e707241e686190b3e03cc854864d187103ce0e483cd178e0f141d680950112014c005802f177e2f0c07986bd1872309c80c82230d8241ec31f40f3979603cc80c811d17792f0e30d8061074d2efe304860d187e31a40f38251056503ce0e483cd178e0f141d68bc51786088c0794bbb8076089c04b46ed8b7a16d430486ec8e9b08d43a6466b805e13cc12581af036619aa3a6c5910a1a168238cc77b0c411bb611585910b2a147a2bec57d062503ce02e8053005e01e40e4800b0c12183411290c50d7a079c0f581ed02a603cc37686f98c160f2424d46ed8cbe1d9432a80530cd22f32079c053005e01e433087670c66197c3b286550dda009c37c8c2f17860b6c07946f9805e13fc0d5824a8ddb19843b386330cbe1d9432a8053005e307c5df82db004a03ce07980628d8313fc28b8c408d7f186430482310b22142c2d046bd844a433a0e4c1c9090a31bc5f5903a81e703cc00a46a5a04a317a34bc0a3014a029c6358c4f2032303233ccc6705660b0c62d467780161834338cc2d05660b0c6154669804a019a0e6d06d0d4d072624281cd0391145e1d7802f05b60d0c18a41c9890a07221c2c079070a197a0cbc19700f10e163b282c98df20f4a0e6c23718dd0726005860d056e31ba0d3c237056d0676306805d0c1208c40f580210c160f1c1cc41978cc641b402340118a2e31da005c011025a002c07cc0a718d5004600580a50146300c008902518090046164800ba012069c86e800b215240cc08d8093012200bc0088197025a04bc07c86ed00f219843b386f318ce145c0e44197832e073409d81a70c1618240ce83851f4e422a1c2cc7d0d7e0ed4832419d833a065c04880930016069c0e6813b01f204e400890dd215240cc08d802f0c16182403c865f0cc21d943b386490de631cc6338fa717b6301c6348c45070a0024022419d833a07320cbc0910126002c0e68517032d073600590a9039a1c640488093034e03e463182210d2e19368128c36839b1c640058697034e1bb400890dd215240cc08d802f00f20734812813718c6437400590a92066046c01780790cc21d9c37980110c16182432686691f4e19c400980bd070a2f7a338c6690c9a18243058fa721ba002c8549033023600bc03c86630eaa19bc33087670de6197c3b2864900222f645f983f30ce20e1462e46718126022c01782d500120cac19a80448cd3069c62d464d801642a461b41cd8cc21d9c37990330393182c304819b987231cc6338fa7070631a209ec66900f100460d38011025a04bc33c4011834e002c04980910c16182409e813b01f200440cb8fa70a2e422a0cbc13b034e319a07cc6b90442319c28b8c728023065c09e81390276069c86e800b215240cc08d8093012200bc305860900f219843b386770d4a319c7d38517033a03e407d8011017a074481a8be681f304f433187550cde04ec240811b0c1603e40cd419d82761af20cbc13d027203d40e68077033a07240cb8c108393002c85481a70ce201dc07980f50d2e4374819811b0126022c017810b0d820ed41dd906517be2f3c63a90ad20fe307c0f6802702ae072435387550c6e19343378015008a))) (q (q (ReplayFast.packedGroup 6 0x14c07e40ff80a603fa18ac0350629018e02880628703015c1c04313806a0c4a18cc035063106660198198818b00c406240c78062031a061c03101850dfe02b837e80cb0144032406980a201a21f8c5cf07e10fbe2e783ee87db173c1f641d180aa07422f9c5cb0be517de2e585f687d7173c1f544e58b9a139226ec5cd09b9137e2e684de8e631d743a747298eba1cc2363c75d0d8d1c8e3ae87288de31db43a9415d8eda0572358c76d0d6119fe3b6867e8c6f1d5431b46918eaa1a4234dc7650d3518be3b2862e8dc31d9437846df8dc21b7a369c6e10da51ade37086b68d071b8434147218e461c8238ac7230e291c36391870c8e0f1c8c38346818e461a0239ac7490e751cce3a487328e571d24395468d8ef21a32397c7790e691b563bc872e8aef1b542bb47458daa1d1a37ec6d50df91a2e3a2868a8c771d9c31d46338ece18ca371c7670dc51a3e3b3868e8c2f1dd430b47698ee6185a3a9c76b0c2d1d463b486168e971dc430b47418ede185a2d9c7530b651cfe3a885b28d1b1d2c2d945778e8215da31dc73f0aed0576346815c802b18ec00a46378c6e0052319c633002918be31780148d7f028c01786be975b02f40189022975701747dc4ba980ba3ed25d3c05d1f6d2e963148fc28ad718242b541a38076068a0d0c03b0341069601d81a483d701740f541e380ba078a0f2c05d03c907a602e81e8852b183414a44698c1611a22b7c6090add11ae305846a88db182c23644678c16119a196c03d0659032e01c80ca8adb18242b645698c1215a214dc60d05350a5e306829685271834149410580b60412081c05b0205041e02d810688df182c237432f807a0cba198c03d06610cae01e832a809b0df40264ba38bce3f1a5d0c2e51f1d2e7e01d8f56973b00245dc4b9180122eda5bdc00917692bde0048bb295e700245d8477780122eaa3a6c00917511be60048ba68def00245d246f380122e8a376c009173d1ba60048b9c8dcf00245d046c181a23b6235fd06f00851af61348d568d73133c01146b584d238ca352c7490d691a5e21d867b8bd217fa33bc4a91d3119be33780df1db119d6057867383da40c2338c0e51db119be7448ecd1ba63adc6878ed9014a056402981af043619bc35d81ca8cdf07bc335c2691c9519960f690828cc709a471246619da20cce01e83328a2f126c24e83e108d9104e859867a832f1874166406d9d8a06bc680404d882e183415786730cc201b420b90250452183415b860b0c122ab4318813b1fe63fc480c804d13f2145c0cb8b910326104c61841978b7a16d428d81970a4501b603690088cc3105c81286311fe63fc402686610a2f105c114860d056e024c30d85170dd919863378c6280db105c114860d056e04ec812806c8cbf1b5437b464d8eca19d220bcc590012105c0048baf01d231b46098c068c6300245d645f182be06222bec3af0776321a28bc3630741113e064841e882f03945d7439984621642158c0370099069e22784471ee501e633280788337027482a419786d2013207cd05300cd03ce0048ba301562ed2036c44d18c1004611982b680130024804400b8dca1922004c009014a029c627800b0012028c2be400b81f20026004903b0be231ac305860900160ec41da83af179217c40088fa718d100461d88c668017002430c859f001618340d38011001201b4079839880db0044005860b01e601b4091867718ce105c5ed406d8022065c079800900a600bc3048c67185a1afc0d7821b187205643358591010e02047fd81ed03e201b2079c3cb18cd004600486190b3e00441a1800901e6182c30c86090af2066c11b85910b42150c29d85410a4a2d2c5a785cd0561066e00480110732002c305819b093619da0cdc3430012014c017819b204e01e432f87650c92065c61681af0091066e0cb819b043630b20cdc01100a600bc3048079187206741188c230a2d065e0048c488023002430c859f012a002c30683cd03360254005860d056e0d0c0048053005e004435c80090c32167c04a800b0c1a0f340cb819b856e19da0cbc0950016183415b809501120d0c0048053005e1824306819b187207ac0b08c2d1892306410d81af004e065a0cdc3430012014c0178011a04e0e12004c00b0012089c0cd83ad0c6219840088ff70c99198631883ad077a1936305849b1905066e0cd86a5033631aa2dfc0790ce219820cdc009044e002c30682b70336002c30585bf093631ba2dfc19b0012089c01d800b0c3612a460380b9012e0c5e02c805f074d066e00482270016183415b8317033619dc1e48c6683370c5c00490a90c9a30ec0798053005e182c30480790cc21d9c379819a862f00240798053001600bc1a18317024619dc5ed83c518d20b6c1bf86f50eaa1ba434b4317801242a43268c3b01e6014c0178079062e19843b386f318de0f1463482db06fd0c5e1a1864d001203cc029800b005e01e433187550dd22f1c34b84810612182c2da86090b7e108c5ed83ff16f615ec18b4697844e00ec0d284f301960fcc18b4677824a31ba326c009044e00ec2c681a48a2f198c3aa86e90a2e31a2004c00b0c1a002411482b68c630eb41d8864d0c6119be2ad8c368ccf172c158457d801608a430682b305864064602441397fe12a4619400998d6002420983ad07620ed41d7857d1791104e61680090016) (ReplayFast.packedGroup 6 0x37c0728229043e056401990310ef207b409d81cb0d4e40e45f28d9c97c3087c02a8033012e0eb45f48be097e7039401b821f02b2015401980bd082637fc1408beb02763bfc163863497d7025c80b82ac97d30ae480a4be5817a031477f83f701c23bf2072c11d0246363206ac0d501c92f8610f815900aa00cc5ead0930d562f52072c12d045203946ce821f02b200cc09187791ae12f2612b9059177b07b40e54779806e015402c9081012e07b41d690768cef037c6e740e98ce2343c76c8e0701d23c7c2568f1c858f0ecc77d41cf8246369a036c0011b7e39ac3bc8cdd00da35840e782c704423a7404d802517e619da163cdbf1cd61de466e806d1ac2073c04d80251762389474a82c70ecf2fcc0224677808a165474d835b1d290b1e1a78bbd1d19073e08587671be501b63bc8cdd1b7e014c7358001016601b45e48df3023a028c74482c7045200bc0ab81b91cfa3a6c161825703da165474e8e9504420ed483b406d800202cc02c877919ba36fc7358bc91be6073c744822900da009c163d0ad1c4903ee1da869a80db028c08e802f00a61afc02182b90c9241b4817864d00da365405e874901f603f424182811d3204ec156406d807204dc04b83ad209e088474e806d0cee3a520e7c0a3016600bc02990ad1c4a055c0139031008607b4324864b0d461a3c0e7817d1d120a0407a80f10c5e0abc61782c70c3e11fc1cf89e305e63a325e4c0011d122f16162812d0d7b08a415a46bb8556025a348c13b00d919d6264856e8ce70b5c18943118b12025a000c3111d8a0c440008eac8cdf1dc4183406d846e3e1a031c4c30add00061888dcf00c6056410d800103e2072c355865b013e01b4085806880030c446e783111ae201b403183110cde000468081af0d2202a47218673010201fc77d8be51e0219d4021804900520d0c7738bc51ddd19d6054821b179119ce0d78672800302bc036811d00c60c4435d867503620ac40678d9d1e0203841b48efd1df60004777467580da018c05486750ee91aee18886bd00da018c18886750d751dae78183b51df51af60678d9c8d7700cc0548055023a086c0ac81cb20b243341d686a7207202f4062863707e60c3c16a8eef06561aec1b481b11e010c4618886bd1ce237247548d6b043e036c6fc810b013a1dac5d8c1f517612ebe012809b175d1af6188866f00c6086c5f480a90d7a37146a7815903e2072c353906d01be2faa35ecbe10d7a3594012810b035e02a40218bf38c96195c03246bd8436056435e802517e51af60d786910d792f865fa8ceb1d8203a45f04bf597ea037c0688ca097eb056410d80df017a04740548c9103e2042c0e5841305021aa25f9c0a9021607c45d74beb995a06bc012804297d301b4330c0db1bed018e0318e6a8623037c1888e711b923aa467980db1bf23b4c051811d0cc203446cd46618cc206ac3b54bc589d22f12330c0bd00a61984013876b84d238ea330c21f02b200cc0218649205e408434d862f018a415c1d683b105aa0fcc3304015818a3e6c00a466189e61982188c0df0ed639ac6e28ceb0436014c0d780a501a2366409180bd01b637dc35a803302aa305c013875d0c92192c31983ad205e408416a80c503320fcc18884f306663aea5efc07f05652f3e83587508ed7018c06f876b035206bc5e7476b8ed6026403f808100c608643378bdf0d22038c5f48bc900920d641348e5c97d31a445f3c2691cb52f9604c807f010208641ad8049179319245e486508ed7018c06f876b035e34bc03684ad01c634c23b5c76b00c619ce33980a90ee92f8e76080e501d237dc5f0c4ad1d851aee05486ba97bf018c03680df01522f3c0ac81ef0d752ed61d683b307620ed46998d251a6a04ec01e8bb49797031480d80fc8d530474354868b18412f2631e907317b501b6031876b035e2f2c06d80d900d92ece13082988ed7018c0ac8219179202943b58bb31aa607c40e586ab0cb619a25eec043004a35c25edc1590d462f560e8828105592ece3b58bc9014a018c0ac821901b635c40f8802517651dae5ea8bc91bfe1a443b5441381f6104c0e84bd597922f540314bd987962f5e16e832c97ab02940ac821901b6420c06e81ed03961a9c83680491dfa0d6477d4bd1814a0d643b74bcf84d233225e6c6df0c2d2f265e48bcb9976037c6ff4bc981b2036c6804bc585ba0d841834bc39f26138a5dac237012d1dd60ac86bb84321aec0e540638ece37cc5da877519ba06d40314bbf89d20c1a031c6631cf9001e031800703952ed63b38df30ef233745da8e7c8b6709c432285b2976b2ed40f78662977b0cd41ad83431d363a3c5dcc4e9176f0b741834bb5843202a43318157004e2ece0e581cd00851de63b38778976300ac0ab8baf80c642c40e547799be61dd673e80e91d2e12b474a47738c2e1b7c15e477185c60b842e4476f876a0f4a3b6c23705691a4610c802703de055c0e586a70d2205ea3b5c2691bd919c63388d0e8ecf036c73e4635824a18d207cc05101f1092e019824a8ecb00f47cc475d823e40b23aac3b920891d4e2928fa48e9f18347d44749823e2fca334c0510cd11a5610f86948e8f0d647cf473b8c163e32023c02f008d010e0178042808b00bc0224049805e0122270c5cd09c1138e2e684e281f7014c07d406780a2019a0e7c055039d072e02a81ca81fb)) (q (ReplayFast.packedGroup 6 0xbd446e854709d616dc2ff4c0d890a302e23984b0981315c43494c078c12187a602c5790c45300e2a484ea980311fc2e984c30722119c2b48579090218825ffc74b0e6a158a5e2cbc517ef11e445a4bf583b60a625f9c48108d12f9e3bd862497ab130c2b44bc5916a10d438f8bc5116a10d45f38be311a6015c02a84af09022f543ac867f0e021cdc1f685ad17d2184c2b188e917d711fc1c8846697d3014c02881170f6d2f565ea88b497cf2f8c46983d507c20fb44638701090e1c742574bdf898e008a5e2cbc5116911562428454978b2f7c5e24be58e0e1d842fa4be380a6015c22b83d90e262f8638183ec97bf12a45eec43517b7174c2fa8bd78ba6191e323875697ab10d45e4c5d30be92f1621a85d3178a1d642fa4bc580a6014433f81110f6d2ef6316861e8e3f1c7438f870117731d6c1f685a90be92ed626384c500451a2e23d868a97631cbc3a84baf8b72119a1c1c24d0705115e23a84568f7342ac15e478b8eb63d723bcc27905a51dae0ed856a8ecf11c430f46c18d06185a35cc4c309d91ad68528f4c8d570a9c41086a983b61a8e13082928d2b05840f2469380ae0154335468b80a60144344c2a5022b051c08a46878e2619c63ad85f48cd712ec2b1445787b2115a330c05707761a6a32dc0590162025a317c47f08d9144e16e835f06551186289812308c1144e6c181271bad12660818dd688c304946d443ad805202940dd8355008d0c3e264856885cf00a419e8315058f002c022420d89220f8423341d188c204120e6cf8302a1066e05b849882f704a408140078cae4164003411b82761272074c4d10d71039628985150b9101e617482e70b9101b63498198800301b403c800101ca029c0518bc51c2103960368079014e3c7203cc06d000201e40728d0101b632ec0558d2e81cb037c04c80e501d103ee1fb80c481d337fc0558efa81cb04b4163407980da19c470380ab1e3901b6036800100f203a40728ead01f606ac35a40fb9b8a03ec6b280250086192c32b80650216198207dc2c3045202cc1068e3302aa009c60b864b0d1e40c40f6817a81d301e46758be31d59039603c8eb681ab18b4167407980da00cc000805502b2087c06a80e9045201e40728d4f004a046c0d581b31b76378c6e782c3033636d46ef866b008a192435181d105022fac2ca8d851bca047c07d419b9a9e009405c825703da19ac0e581cd0089046e01280430c92373c0ac821f0d46072c0f68229058618e45ed40e580f2373c114821f058608346dd8c1701ca192408d8bda81cb08a410f80550066305c324869b17b6039409d8de080f301e408d811d033637fc05c82c7858a05420cdc079023608a416182b480f3087c0ac805500660b1c18781ab03660eb46b88e431e02009403c8083017237fc77d810b0c5e2ebc77381ed09d20624010819b076a0ec47818eef0a16052e1b0832c80f308a402a865b212601e4355868b039607b412b82b9058a37fc085814a8cb716543b543ad8cb601fc34a83ad0d0e009408586890ecd1a56161822900aa2f52344c3cf17cd1a1e05c8e131c220ed42ca8e148cb70b0c114805504ae07b40e590590d56433432d8669075b35fc2ca8d7d076a3602187c2c7075a0c3a33bc3b30d350c3e1878bdd0c96195c6b88dff06d300941b443ad858e0c3c114821f058a04b45ed864917b90c3e0ac821f061e072c0f681d1050208a41618bdf04ad0b1e10f82c70c92056435181cb03da0c2e0599030858f08a460b830b058e0b0c1d6430b982e010c024800506160eb68568e4286170cd40598229043e056402a80330586083412b81ed01a2072c34a8d910d4e41642799039219a03141d6830b07e60cc472842c78166087c0ac8055006606cc10682571cbe07b42ca81cb1cb60b1c73040e981d2374a335cddf066a0d0c1a78ddb17723762317c025069e1d9a074c0d500da03a40d58e4b04d23b62209c5970c3d0da60858064861f087c02a80330d4e41648369071219a010c0249057075a00a40128335061613cc6bc8bd71af503a603680d50d8203a20e7cfd5057503a66d381cf1db202f4335821f02b201540198027182e192481790210d3618bc0629057075a0b541f9830f09e60ccc78a40d580da000407480d50cee32b2072c3b31bbd035606a807f016e02cc05c8c911976042c1b4811d0452087c0ac80bd08260a0415982c31a01035606a80e506d332840688d00858f41641da90cc81cb340405e81230452087c0ac82c301ca324406d8cbb0216104c14086a9058d039616181230452087c0ac8055006603945e490cc858f2ef412b40e580b22ed469740d581aa033c06c80df0ef2039409d8d9d1ef637fc1638efd094e3bfa163c21f00aa0d9c77f8eef077a18d2072c0d9043e039406f877917620b1c01b878b1b3a03847218dff043e056405e8413050242f415c814b1dfa1ef405e82b1003a087c0ac86890d0e40e482c8bad018a072c0c983f903da1ee4777818909920da41b184ea8f170394114821f02b201540198097075a433482c81d105022f92342c4c309d50b1e0728229043e056402a80330f162fcc5f08d8d027636bc163869b219a1a1482c8be897c3039401b8be117e636323bcc10b1bfd035606a80cf0ef12fae09b822905860ab25f4c14b21ae072a3bcc77901be35c25f2c21f00aa00cc5f58dfe8ef3) (ReplayFast.packedGroup 6 0x155638383ea83f315540fc87970f4e11e421a825b053e172c02f805d0f421ef403187b30aea1e2a0fcc1f9106a07e423d8555053e172c3e785750c2e1bc436987591eba10bc4538831115603d4842483180be016c1f08c7f08dd204e12d87a08f9f176423d829f0b96017c02e87cf0de21d642fa881318ea018c458481384b611ec3d047cf80be01742b988b100c622da0fcc47b0aaa0a7c2e5827918ce017c02e843503f21f3c2ec85f50eb21d5c3788f630ae615d44708c050ad91f3e63b8bb883f3017c02e8063086a11ec14f85cb00b2016c3e7881310623d743ac86f10ae618b430f88d51b8207e46a5483180be0174031884703863ad429c852f106221142608c1a90270a7c2e58525102631dc40cc6f10eb217da409c087003a067c02f805d00c60a7c2e5805b1eba1d6437885730c5a14ec30f88eb11aa064c6de47cf88f610d414f85cb10261bc43ac8f5d0f9d204e02f805d00c615cc3fa455584f215543ff478f887a10722aac8130f1e11f4150825b0bb2172c02f805d086a17d43ac86f110321a6425b856f104a15542ab8eac9033017c02d83d507b218bc40c4d398e3e12c2648c05900ba3242699cf5d086a214a697c05f00ba15cc2ba885f00c62162679ccf30fde149c3f94cf38a5e14d446f4ceb9a9a07d46dc48d588fe2352664c6710e81322e044808500be016c63e849d08d50a260e1828898d312ec26f4c67810e021415b841691ab23543de4bb988f22ee23c5c78b0e812ee62e584350ed21d043838bb8907b0f641f64499907a021c0428499056e021406580d118d6319c3e1483d893231a404280cb010e0ab441e80d11915141628285c899172fbc3e182a104b6017c02d8c8b0da60a1407a88d907c218ba645c05b0f06322c46c80f51b95322e02f805b07c211bc2408fd897df10fc5e7c62918d920f604280cb00f6213421f80d118da187463e8151191620f2144c05d00b60a245f78bce8d9f1cd43674cbb8e961cac26e4cad8e6a157a648c18704252ec65d8855e98e7416c3114c6580b2017412882108f430a7c62d44998f4212640428087056e318a46ac0f511a9318e30e90a28f4312646348087010a0ab43d08797105a0a8423885cb00b2016c63186f10db20af409f80d118ca372a631c05900ba31dc3ff8211042608ec15d86db0eb6061c42187cf0a6a31cc2fb47a1893211c42e58c690182016402e825b0bb2318c3d0829d04e61b1436386cd0de21b6c7ad82bb047607cc108878e98c7021404382ad00f601640a880d118c5322e02d8797105a03d40a38db28933034c24c4c878bb2321a644cfc10ef9321e13985f5190b19143b14c839ef60b4a24cc085010e0adc24c4c818e0e1d847ae4c7780be01742b9857518ee211a63fc48120b9126604280cd01a2032c24c8c688f5f1214229449998fa016402d849911561ebc6ea8e0b021635da63ec05f00b631ee1f0846c8933126407a87a7086a3b7224cc05f082e0224042805b1baa36cc2538517093131e60128045218619a263bc063108522ae21a88aa98eb10d445b4c71853a31c2639c435106931c62ec825b1fad31be32183ec98d331a43ce4c6d8bd2180a634c0d118d218b463647318e621df2636c085010e0adc6364be197c21d02608cc1107d51ad62e586b498db03448508c6898d717a421f862b0c0531a60428087055a319e066805918c7318c632cd6f021637ea631c05b1b9531461138c5098c3169c2d6840298bf15cc62ec57b0de21dec6234c5b8ae6070c3a8906b0505316630c8c5782da05bc2e44c558b9205bc14c4c538e221c742584c5182be06820a5c2dd02950eee1dd82db09fe0c62627c0bd0c7d313623f8692989706ec7424c49894e12b469c4c478bb6188a622c12d012d310e05c812f012d3106775834f1e0930fe1e58330987b08941038c3b82c2078a61cc5eb0996146a61bcf6f0be5105615182bc85d30f8c20a82e90b9109de01c8276986712ec27142c7858e0c4a618d09708a509de01e841a84df09bc2d58276985f11341bf4c2d8452095a5e9cbd307a5309e02e822f012d30962b58fa6984718cc325463f806218fa610c1310195307e20583c90661234e1e188d2974f0a3c5d346478c8e3d7260ec1931ced2fde49d82a515792fa630a84271fb92f1639588ef8972137a474c3d7084e0fb246ec725118f3d8c846489d8c2a1ede1eb87b690f712e4802485b8962208639087808f6f109c84683ed0e7b1c0c3be46978c521802349c3e108d104460288053178a23bc3db8bf70d261cf43418697054a0a9c43d88210c5609ec088813f0f0f094416946938d2e184c34946978d2e1a0446346978f022f14477885b113a2374314889d178a23bc34b878691bb2f142a688ee918f2fdc5f4485b978a23bc21f8787a11a231a355c67f0e391a4e3db8bc511de0a9415382a10d5621ec410885b11d209ec130869304d6061c46e46ab8f6e2f144778787009e0a9415382a110f6208442d827b0d5609840ed826b05560a640c08023020a133c1cb856e98370c142754c0f845e0ad25f1c29d050d234e172832c916b151c2ff489d916a22745e288ef181e11e42198be311a6182c60a4c198c52301a60ac6290c3d304e2e284ee98231c1c3b44c0f80a6015c60784571821303e6078c1188fe234a607c7130e0610cc238861d178a23bc1ec83eb05e2)))) (q (q (q (ReplayFast.packedGroup 6 0x15a20bec3bb069e0d6c1ac80e7079e0f4419a83f3007a006c07180db1e7e3cbc7078307007200f46d6803b1d22006426984e91caa06ac0138c1702aa1924325902f0d1e1d240be800d017a07b43ae8ddd1e32087c5d38ebc87771c141dd87f1887210cc45c43bb81ce00dc01e80e31a51039e1a18341006e039c6848341068600dc19f80e31a7d039e1a1808f0116236c31680e7093a22ca073c3d1079e0cfc1a188db0c5a164c2cb8335192a1fc407383410776207a073c445007600e401b802d19be335c6708c9719ca3354231821d19ba015c16d837f0cbe04f408f80e719650eee1f98445007200dc4598463118a21e465183bb194123166a083bb1a6122ce046808b056a361243cc4450e0a006c183853b1166047c46284ff10f2051c3da48c5806e00b467c8d350436015c2dfc2db0b7d22ce01b88b309fe342c0738cbe916723b445988c50bed0eee16d83bb1187091c1bf481f866e0d0c01b8d208fe30cd41e883cf067e0d0c19b88db0c3a18b42c98597192a0d044618705011e022c01b8d3d093a145c69083f3007600e401b801b060e0e741c8853b09d2085440f87f1192e32946728cd500a6048c10e8c4e8fe300dc3f884ff19f2324c657821b00a2326240fc8e7116623b443c881f0b9e11e42fb82a30ae6429269ecd3d0d26110a64ac08f011600dc24d8c951a79348667e8037066e0d0c19f80e31a3d2f1616d837e91b70d0c46d8bc49933048c62748db806e236c64ac0e31a0d236e461808f0116236a5e2c33f1186023c0458d9111b73f3c24d48c58ec21c8440748c3811e022c01b860b09362e42456cda719fd20566118044901f11e425847058e0a3264047808d011609f415a843f093a3b7a382c27b0c5632646bf87050c02179c64a8d43101e360401d8da31d05203e220889a8e0b151c2a0870489cb15d42724705993210fc22084250e0a225c46d88c31b5e22b2382cc9901ba10fc31584410a4a1094407888d1122226c23c878707ae0fb43ec88090e0a15d40bb8bc4901f326406e843f1afe18ac220801b060e149401e80370032205445988a5061a1e1c3ee8189101e05dc727834f198d20563158c99084a11e417a83f10e0a1bfc395870b0f0e231425c84dd0aea20541eb85e0918b231440f8575193210941eb85e105ea35fc047808b006e13744608c6111ce0d0c7d984971a4136be23c83d70bc23ef44744da988e6417a6d3c343069e3b926d1c4fb1e21350e01e80371a863d0c1ad8d2a9a870d0c1a08d429b2300f401b8d3d06863cf264ccd911931367660b8649032a1a6a6cac3d707d5326664c827d1e19326601e80391932364420d87e1084e1f7264ccda304f618ac30185e718da36746ca84271931368e01c803704fa3dfc0754d9d8076364474142e785ae0b9a6cdce23036a39ba6ccc4270866224267ac1a9035633d23b6c08b007a3ce427f8f210eda3d1a64cc8b3032620ca64ac08f011617a424e47f1807a00e401b8c9f192a328c64c84ff03521fc26bfc27d1afe00dc6c88d071afe364401c803d083600ec7868ef51b463a0c1a383f911222e942f38d95918a20dc0c987e09b23023c045803d0072127424d85e907c2107a6c6c60b1f9d361601b8d149aff10fc6bf808b011e12742fe8f069aff09f4045808f087e12740468d7f056a3b7a6bfc4251afe1f3a6c0c03d1de935fe2e886250f021c842578d7d88f211ec3d24d7b9fb235e615d8d778dbe1e0a67bc1a919ed35c610382569ad706bc0d58e369acb061c609cc1304d53586260851e8c9f00f401b8cff0356390227ec64f0dd60d0c27e4d5782463f5a196cf950659354e1e5832c9a9f020c04085909a9b00ac110815703ea18dc35381ca9a9705ac0cf4d3387c60bb617685c899d701f403d8c7f85be008a63bc47f0712083263ac0af05611ab60e586ad0e8a1612635c7b90bed319e38186da98371d2c39a855c97731d6439384dc91ab183430f48c185ea22de25d84dc8f6f11e43db48b187220ea2144c4c10511217e239848508a121561808022840b15d415181770482081233ac05f00ba19d2429c57b0a01211e7348e7d0ab63a1a414c1931d0920162f387cf8c5618023cecc6503f101b6036804683f307e43e788630b9620a44028d2f1a66211c3ac86f1054e1e72423c47910a520ee2e5843908f633223e7c1f9100a20a413c801d0c5620ec3e786010a8221742a3885903121f4c0bb81931c411f3e04480870bd2179c3ff83a31f12215442e848710be16442bd8f128747017c02e85b70add0a2629f84ea83f307e41d188bd08f2209c3e78087010a017c02c805d003a016c1d3847f11b21f0c07a828911e6018c4728189056e1fec0bb8ceb1c6120c623c85cf10251eae27685c504d513960bb84e4874720c413c83a318d61eaa1d1c8b1106209e41d18c6b0112021402d88c1092e211a1d1c2790c563f341d148b180be016c24088b108fe11aa458c83104f2121463588c09157173c62f483187e609e40448087010a20c424b82b7090e3b7a423c0f51ba120ee0438835803a067a418c3f30c5609e41d1c7ff0c02180c23f805f00b220c41b583a29063017c02c801f0a8e0c1c1d447ff8112021402f805b0b72127423747cf83f221343ff88351f9a20ec63b829f0f7b11e43d9c5cf0ed21c1c474479787ae0fb2144c25b053e15cc144478b8e7e) (ReplayFast.packedGroup 6 0x3a5e29385f29d2b109c5c14e8f8bd61462746c29302660412744c4bb0ae239c67c984de983712ec2b88c1a9cdf179c2914e6b8a7214b44fe4e638bd6148a730c0f512bd397e04982b49cbb12c47d88f4c9cb7121c5bb4e558ba619c239cc7390e4622da728c02d1145219601688649c9f15ec5c54e4b8b861462722c3e30045390686485f48cd715c43354e3b8bbe188a71cc5d90be5385625e85d50d32385271bc7070e5938ce1e3823103d6008407b46878ba610d43438e0e997332e43be4e31860a0a22712c2f109dd38563ac85f29a6734cc07b4e1385e20fba708c53d0982179c28c4b35885e10e459a4e0f87b2217a3a9c3eb08060cdc25747478ea61d1a703c9510a6a23ea700c48517ad37fe7b18fd89bf3123476f4385815a0e12620cc411a0937de387871a9be70f1c6c84ded886a0fc25e6c0cb01d50afe5e682be901f4234410880e9bcb0bd47d64de38a9a16826efc433084e2d1a633cc670cd1377639a877f0c45376e0a38dd98f723d726ebc549060a0dd26eac2511b21374e378875921353746219843516a9373e2978bd69b9308c42ce47a3805a1e8a6e2c02d11192fe62e68bf88227051c0894db9885a2d826c2c2310b351aae0a384b50d56044a6a6c167045a07aa619c433086a109c5a44bfd825205425fdd085216e188a5fcc57109762ffa5f8c5d31991104e67c841297db01446a646478bbe191a5dcc527177113f605384fc905314bc41444078bae101a347c02b0d1d0fd61a483f4918315c446048b188fe22c25d5c12f0939115623984548eab00d43aa48e9875e36123c3c62d0f0d1ffe2f487fe8e7715c46194011826e0042334c47911d116d604d86688013002439d419d80a61824305805717f63e9c5fc805517e242a45f6819d17fa16f42da8db883a304d40e845658aca2eaa6dfc4690b8e0a626ddc3cd0462025a6dcc4ff0a4604426dac3c90816144a6d8c15f033d36be21e841a9b5b14ac0bb857511dd089e11381a49b57057c0d14da38b8a147a6cfc261052936761e6813b09352fde5fb829d0542252a6cdc29d05422532203c42b07ae101a462c343189d1d4e4628752992f0a64103874e8e8f231469d87471a7d231664b88c481f304d408140a181420ed407c4d99899a008a6c8c62d0b3d361616c837e9b030a6415b4d538a16354a5d4c167175105fe6cd81af02fd35fe3148d4384fa18026a0c4cf071e15a269ec1db041d2ee62ea84b9177217ca69ac435085e2292698c47507b20faa694c6211eca17d2690c463020933e6046808b20fa105a67bc44506fd338e2408bd6997f0af465ec6db19731d6c84d4caf8e421b72650c12707fe0312627cc4f069e0d5479d4c4f9e5a0d6c79848e788fe0e9a1ddc223043e3afa0bfc1ab1c7100b61dd802d007a00dc0bf88e719fd1db62c9861e87eb0d043b643bb87ea0d3c1dd468f83f6019a1fac68f005a0fd401e80e31dc91a3e1a183bb805a00f40bf868e805b00b40bfc0e307e9039e0e18f5a8187028c061402d806e0fd40738335007600e4016817f077a313c6818d9f1cfe0d2409383ff1e120eec06e8e451c02009c0d580a300861924372902f018e1d2400680131b3a0c62627c0e702fe00dc1fa8343189d05fe1fa803d1de2037401b803d19fe05fc6fe4c4f81ba12a465b4c498bae17d2061c0bd01850fd6073848104ee00f462780db07ea31246508caf1e71328619a803d007236641ac8dab07ee22921fac48101b609dc19a8ca11b320fd44524ca1890209dc01d803919420d0c74f8db104d20ffc73181ab0fc132be2548e0e994b0ffc0d787e0989f00f46278ca5068e0d0c7824ca59de6328e1ac8ef0992f0d1c64b4ca1806e32f42548d369893120401e8037197231246944c9786860d247a24c9582b2092a649c21f20ad2f5e5eb909a989f00f401b8cff1a0a0cfc681404d809a2bda41ec475107905fe00d8335060e134c051803d00760d0c1ad8ef71cf60eec0bf4ba79c020d0c6fe48e799fa0cdc68148db86863cca46acd291e5e0d3c79c48c5918a0d641ad8f3e918b3ce41ae8f3a8187042c06146438c863d323f8c6eb20963e6c827800d01891db619d8d1c82ab12ec2b884de81cf055407346bf898213b2290c5c30b6e107a259ccf719c505f63df8147110d039e0738705006e05f43f88d3682fb00dc07380e31a0505560be80e30a4214940be80e7118a0d1c46d85f70ec21d8c39086df096612bc30a847b04d200ec46a815489bb12e426e4155814600ec01c8db11d3e398c08f802702aa010c35f86490572408415d803b1d3e086c3b6819891b723141a3817d01ce1c1401d82690ff2235673181ab1d3d231638287f101ce2352290c17d01ce148446280e306ba235601e8f38918b00f479d48b38c5a2352290c34702fa038c1a480e71e89147629085b70a3905f60be80dd01ce3c1401e80e7068e3bc2347cef10c9f0cf4774417d81ce0cd401d801b02fa0cf41a48e7f1c023ba478480a3060e0eec2698e45004e1a3a1ddc01b177d05f601e8ef081cf0cd401e803b006e006c1e880e702fa33fc73d835b1b4e3bdc18384d309d205fe3278e41004e305c0aa817e8187014401280650cb2195483690390d36010c0c780c282fb05f4047808b07760d64071849d1b2121e61cf861e8d1f05540d58c1702ff192c347817e903f174c310475d8722)) (q (ReplayFast.packedGroup 6 0x448618184eaa23f14748678ba0a04b433c8125117812a445a88ec225045615aa88dc22503c544660c98b228c73024431c51178106095a88ac16103d143de21a90f6a22344446cf5113887243f2888c12d181d443e1518c32a1bf18947ec90de9d8f341476381af1d01383603f8e0c88971b3434c844b0509443611981a0a21708dc2c85109884a106c21648198b962062806ca7f201a3f62883c29d0579441614e9084a2070a7c84250bd871a0e825d3cba7196d3e8e85e8fa316d144060168ced0fb143fe3db89d2a1fb2a2421a8a94a1f7277c21989eaa06710d481950f9890e2b9a6b5c2dd21e133b66768cc51ad6388287bc439159543d61a0835b19fd43ce21a8a3aa1e3098c0114bf18b962fc2874ca450866294209cc13901d538562e58e1499db43a467650ef805a1f627b3c5d31ecd34a62e98d289bf73b6c2568dfaa1db121c5be50eb95f615ec57c50e9836a06a466b50e7853a3762764cd091d9206bc74250e5890a26aa871c4810d7543860c382149e973d2c5504b35966a2c242198b14966b10d459a50df8bb62ada676ce6d1ad633b286ec485164d1df6363877ca183174c86050d7a1ae39b40d98ceca1b7096c86cc1931f5d435e0d881bb19ad32e60c384ee8d7732e440f42a985521aea86ad0d5086e10ac5a350d5967a10c45b050d385ea3e4a868c3d908ea1c4a867c5eb0a35392634a86a29c87020403f82b49c5f38bc724855b1c85432e16e832ea19312ec2ae50c587b20f5c58b47138e261d42860c5dd0bbe2a9a618cd770c4518862ee848d07be30c431050bd87b20f7c5b14fb585463ed285bc435216b10bc5ae50b38c5a3eec16950b18bd617246ccc4cb1b3142be5d4851ca15317647c3501180420622202d011080942962d88452a0f315c40bb90789f0f12ec2b88f869cab423472a877ca14710bc21a8a46a08f0a8c8234c698ae231a2839c54320e53e1e29a8f86a1430ad411b82330a39424e5c784851fb22ad2848c6b10db1423e1f184cb1f85422e2ba857114d541fe23c84850f5e425c7ec507d8e1e40d283dc53513511ce639c9062a0f314d46344f6f8aea15c45274c699e9a3dbc63450758e020fb2839c3230a3941be2ee83df091a30c431250038a9a09fa42dc85b0c492e9683190030c4d10ee2f4843b174941a617883a8a0cb10ec3025043890a11cc8214fb188f23ec2806c485201937766ee90638976157a62ac60d18aa3fda830cb390f6e2d0a82dc5dd1e093e4e7c988b6a0af10cc17a8d30995b1d2c25d8cac8a03064c2804e37878a125a1f7c3ef1c6e22da2aac4330aa93a262e68e889a9708d46a545658c1a159282ac08309393d9e7b385f49c2711d41ec8e1309dd414e1f1831b05dd41467b18c049dd71dec7754caf995e3f427c1c37d07412f762428bdc8e271c3c22947038e261c0c6984eeb8bba121c775427f888209fc7c14c0f8532303c14a50498bb62d12823c2411af541160af851e8e331bc438c50438de21dec3134fad8bae190c7d650378bd640da820c235033d18de0ab86370d4e42ea81fc161203540f61918e8ea07712046d750378646147a81ac3d91ed51ebe1ec87aea06740cc296852f13a540ce59d853913cd40b62ec85d515393d2e2198a949867090415d4b3588722bf2216cc33166a10b26f6c4791bd938667a28e1909523d2a813d0210525006600c817103ba025a812c32b0a3910b65b1842d167d33262e58cc89e47016c02e82969c1b020c24b4e099c123c8c2568e0c9c13129c2528e08a047382c79084a91e4d40861328022a03b131c0b8501b844a07922b2c2930aca172280bc27f0c0d40562bd8c46a01b121c58b4d799af2188a805c51f0a3640261e5832a9f0311047c050078db20b02802c47b08e625fa089c47b022540064c28575123d1aae23d86aa9cb7121472d4fff897a2e5a7fec4851fb13fe6239847b13013fde14c8295045e07927aaca311eaa28ba7fac53313853fce23989029fe311cc4a7434586ae0d441a28f2c9fc717141494fdda13e17d27ebcf6f1e993f3e23d89569f8f130429d84ea9f8717ac2e44fc18ae215cc48d4f6d8ae23db2340c6811fc53ee61e3859c89573ee4250c4ab09423ef615e8d771fb13ee67ae8dd90eae128c6ff4fb7890a1df47f44fb584823dda761c57b1d86400c6234fb188e62a627d4c47308f625a2725ce4b083130de2b88c37116d3e962ba86f08aab0bd42aa88b68e5b0bd446085558aaa1cb27d1c3d716f93e7e1518dd89ee7067c2914eeb9dd6188226bc4d71ee53e7621982f507d53e660cf851e9f1f1c8c36d4f8d87b230427c3c1771ee13db62b98a329eaf0f1c2cc4f47820a0ad414b4f438a9a3cf622086069d533aa43964f1f890e188278ec6d50ead3c562b9883a97bf2f7c2764f13a1961682783cd791c751d4e86985a08e1b1c8438687070bba1d4a782c48720bd1d4e1eb84870ea519ee21f867a916b17a431488b4901f121c4074f0388ca1722608c5cf18213c06059859c8233018408c4eff8a86168277ec53311813bd62a185989dd715e42cc4e978baa3a5a773c5790b3d3b9611d859c9dbf15e471d42ed85d60bb2769c6290a8e1662768c61d1b7d3b360b98e9a9d8712f42bd855c9d833db41014ebf805a20ba75ec1470ee53aee11d820e9d531c1c1f84e9d8a86147274dc4c10a7613b274cc3c70b3d) (ReplayFast.packedGroup 6 0x1a2125c7f310c5069e00391b70112021c29281a70b2218a42cd41a7810e13042f3851f1b621afa0d0c0df01b203846fd8edc800f001c0d088e5195623c42e6884d0112021c042801700f6017c02e805b0a4a20d43fd851d0af23aac47985df0ae212ec1258d81119a0a6c44588631c760a7412d80df0ef63b6476b8e771b961c9c0d681a7062a138a125c5bb1b45068603d85250c520ac4220827d0c0d02763f982b2800f0a5c13f8bb309f6001c04e88eb0fe6021c04282b70ea9027602f805d0ad9001e42285df010e00740d080350112021402f8059009e017402d85790b22154446180010b8a0edc6c088cd053621f442e8e3b053a30c46478ca919d21e0c085811d013a087c0ac86df219a001c619824a9767021c00e81a10112021402e805b1766164446185c51b0233625d9c087003a068402f8cdd00ba2ecc67284f70ada23aa461c05f00ba15ba3aac087011201742a8859111861d525d9ccd30ab63392461cce90ab634623aac05f1a1d0a5e043808500ba016c14b87550b7636023aac297010e021402e805b0eaa17146c04755810e00742928f98862b0b6c1db833b11860c5214bc27f052e13cc02f805b1a1e32a43aa8c9d0dd6345214bc05d00b60a5c24c475580be022420b808500b6145a375c123017a0ffc3758754919b3c8c3ce47f380ba016c5d9427f84fe233429285e71afd09fe29287f31a4a34ac2958529010e02143ed8d0d04fe0ad2695c087003a1fbc0d08cdb0326210a692c8e5195714ac3fd48cd95e60224042805f00b6233428bc51711bf11fc24d48cd80b632ac02f8d2b1a4a121c46c88cd07c211ba3f9c089010a149447887f304fa18142f4849d1192121c69547f38fe6237c29b8441113d47162dd826a927711ec23c893aa3870f9489651c188f6252a7ebcfd7116d4676299919ca37f082411482990266025a8dec47912e146ee23d847912d53fc623d8ff0a373008c0eb9026a36f017402f8062986330c488351a3a3463e5a8dac2a708f61bc28d9c48117d5002e005916c997712e465d42c7814e0b1a7c9c5711f2546c62ec87b8a35f34d44654dd19ba22dba8d6cdd1167146ae2c7859aa3530ca420d51a78bbe0a8463951a5899215aa8d1c1db03c20622280c5e30a0146868bb82270b353f9e7f3820e9d770a747ad82bb03823aea22fc29d1eed05a61198fef033e05a413542eb85d6117c07b512d8c5e03e42335029853e44b273ac52302d705ac8144e6583ae0a6272cc1731ee138fe131826a9c57061c35f422b879a08aa667c5d9190b14bc6678c852135356609a8d58999f064c8aa44b39c5612cc6674e2b9c5606bc0d58e3e9c5738ac0da8e74993f00bc0188035193d394e7328e59076a394a732c3b1077e39928cfc485103d10161eb85dd211a121c2138404a33b3bf421b8fd69f7f36541eb8fbea337096c1414f038c1a3c0c14c4eab89923aaa8ccc587061d465e76b84fb1ced465604d8046a32708c40f54fdf9fbe3d6a8c8ce3b1aee10528c7c5cf08fa1bc241ac835012d463613482d2a31706ec0245189817a03128c3cc5703c54616099828f02053496695844d1a49460e2228104a303421c373517f85b60edc18a5023804a01126a4c05500a63522704ce09204508b60b3822d033d45f65b58435172d0f0e1e182e5066509d6018803304e945ee2938502a2f30e443175177846a06928bac47d1991302e2418c0aa2e71d5c6245171875e0f4a832c5e920c939562178e549e7b09f43148f3c8997132c193851e8e631cc43125151854a0af28a6c5c70b76107285dce990b1215a282cc7330efd1cd615086f089bf12ec395873522a2137a168c2510c5a0b4208ac25b08f60a8408a867d20d60a12368c6d108a532b62e68cac991310ac8a68bc88cbf177c6448fd880d30b6c1db803500ae048c09e90cd0cbe416432b837f217603d4034516f82d6068a8b6c3b705b60c4a8b5c4c30ad545a6264876a8dd71bac7cd80c4a2cf35dc8835165890e21aa8b1c03d007220dc6d7882ea2c30df42b4515f805a2242201c3d70805457619e8f34917f121c24288bea13f10e484f8fea9fbb11e421a8fdc9847308c023515b87ae45666378f4ca2af0ffc002515584b609c28a9c5710e4e1cdc4779151a0c605cc0e0820ea29f00f401b8dd6a29b1d648a5c7011b2945262bc8666a28f0fcc69a84271171044e152811289fb0ec427e50c98ae24322831c57120c53ea623c8fa89c67159c7194de38c52378a45bc571116d1a3e04f868e818700c40614d57823a355a31ac0530c691fc601887f0858f0d3c0148044800b13f41a18f9b0e92004c00282c69933014c64c4fa58b9a3e928a2c323087a0de28a1c5cd0de14506265832aa27f074c14b47b98f7217ca115c22b188544f60a3847b09611d4e3a98598a277016402f83a8a273016c02f846ca22716347474f8d88ea3e3280cd019082d3d2e8898f4aa26f131c0c184eca1db1214876513587c60bba899c213042a13bc12684c7098607aa898c213042a09340f547038e06383a897c4351b8944b60e182009aeb391c6ba81f51d6944ae18689f49d57161c2b54e358b5618926b6c487163d359e6a7859c98ff017c63f4d5982760a520f7c1ef1d5635b40fa8e3c83df35640f781fb1acd35666ac81f11c6944a623c84b4a24f1204349512580f6021c12b5123898a))) (q (q (ReplayFast.packedGroup 6 0x24de49b8911053a243a49bc2a3053e24da666c2a7054228a2661c03d1ad5330603c832a99730eac23f80f7074932d62a486b8996315242764cad877a0ffc18c4c2f877230ba367c55f0d9e0a0a1ccc39922160a4a655cbb5197104a60948104995301e41974c9d87ca3dd264ac4b11bee1142629c473090a314c2294c8f8ade0e7410941e98042078c0f482311a8131e621a86b498b713444224c5798ae316c65a81ab1bdd316e0da81a91965315e6f48cb1035e379a627c2a1199131160ed8212983715c46564c199c9e2e3228cc5191d46399c0d58d448a33146467281b91c592f0671481b319992ece31682510b410c462c5831092bb161c77a88eb8c3a0eaa470c3231ac1236e152829d127d234623e895c914f121c5bc48a1826a38da44fc2510599142610f8508913302a47fd48958386096c14f828290fb440c0768bf317b521762bc8ee5057521661518fa4909f076c2b7484d89a20784422c3910add210e81880811f66079241ac47b237920b630e83a0846f08dc622480d8152203233bc0ab0ced20961d28fa708fe0eaa411c0a322ad207621784351615116622c8104902708946b840478686011a406c21d209d1ffe26184ee8faf0b743eb45bf824a11342df47f581ee11fc2344673866e19ca3f7c29d1fbd000e0d98223000507ae62b81ea8fcf04dc06543cb875e0b641c0401f846e354c1e5801f012d1f8e5ad843316e9012e02580ba8fb700dc05b80968d5b1dc40114047814e011a33cc2210d590bae1e282ea8a13015464a400389f2000c33c406d8a4a1672001c003001e01b2282c5090a091f5e1b08d528fa71f4c46d8d1e8fa70cdc19e8d368f9310d458747c3886a283a3c7ce971e3a1e3a3d3c411081217223c7c4b922f51d56516843514711cf619091128cf3088c0d986788dd710d44e946b7970e14d44f8465d8cba0f4a34bcb9f18a2084a331c1011b3d0c4e00983128bff17fc7238e85035634222ffc5ff036606b466245ff9c4206e466b459b853204cc1494559a1ae3b2228cc1ad03663342259c4b31bce06cc65844b3837206b4659449f88f211ec47f445f8bb630c2223c49b1916025a0d3c4b308be069c22384b308be069c661445f896606dc0dc81ad19a9111e0d88cc0862b162c2cd42978c52182430f82970bfe11fc7c442c3854a0a7449c42bf8bba4122159c2a3054a244a14dc73d1a610a5e043847f1831092e1a183371a4502261a68f38810f10fc24a408580420c1a003c45f0342021404382a3000e0afc2e587f31a5e1f4c12084731eed021e3f9884e810b068422f8007049646dc15f8281010a220c2398296810b068422f800704960a6c8db82bf0b96021429c824108e60c5414f85730c2e1adc8148ecd0111021614f828109a6021c042805f00ba016c161857303860acc75b8dc3088e113482e445f8496117c00385390536092c0448c91093d0226044889e8a2f1fcc0fc43158112228214dc0070a5e092c29680890fb50a5e42785cb102620b2125c24b000e145c29a81a10fad092e15f80070a2e14cc23985270496146429a85cb00ba0a5c14d87c91d560a8c3fa875120d61cbc3f983150fa5146602e85710aea20947558822862b017c02c81c320c63d6c2bc88451dea18741d3424b8496016402e821104760c5428b80070a6a017414b8eab0fea15c43f987d3053a172c7bb4517857e001c2e5805d052e3aac47081a110ee210c2ec83150fe6216412d829d18b6207404f823b1eee0aec7ef8d7b0aae112c36c449f9c62203215fc007057e127a27dc435085e229a24fc49f11a2022444a85390fcd127e00385350fcd12661eb842b07d9117e64887c886673d747e48f5a8497001c632824a862b11ec23c87a685871fd48db87ee8537001c44c85350fb50a5e6798006849721dc29a87d68113017c02c83050749001e0038089010a017c02d824b0c12145c0448087010a007c02e801d00b60a5c46185c50b6e132419683330f1e12646c0829a852f017c02e85c30add092e14b824b057f11fc645424b91e6022404288d9093622f424285cf00be016c3e1824b0fe6218c07a82a11bc21564868424b8f86017402d8dc701ea092a14bc0070112007c00e8525052e0cb419982ad84fa419214bc0070112007c29285e7055a0cac21f8296855b11042f38525052f09f4302427f8b9a306a0e3c5bb0b8a146204fc05900ba084200bc5250692313a003c007013e09f400b8085011201ec04388350342017c02d8525037618a430085e907461ffc065849f0b22071c0d98e831b2639f46de8e7b1d0e13dc37541c7810a022424f8087056a1f9c6fc87e28377179c34b41a7836606ec0dc8e1e813b021c042809c813f092c3fd81a711e6001c0dc81bb0366021c00e819f013d071623d82a1028e0afa0d3c05d236e23942958eab11e1027e3e18007013e07140e381a700ba09a470e41c780be198a0e2c2691c45069e2ac8007013e01641a481a71ab62f046af82c3111622f423e845e834f070c077c09b18f1027e017805f00b2013c02e805b1cfa35746de8e7b1cd2026c01280ef01e20edc16d81c5038e30d2003c09f034e324400341a7810e01ec12b81a18fe61e7204fc09f0fe6021c042879d0559027e00391b700be016402e805b0342069c4798f230932218c6868ca919d2323c6878cef193a07140e181c7013e) (ReplayFast.packedGroup 6 0x10c43fc43b007a00ec01c80371efe1ea46c38dfd1be232dc1528ca51c81202621a8479007a00e46d784811a711e1613b843b003604fc0a387a9086300e401b843d01d509de21a847918920f5c6374043906e3f7200dc86b0876006c7bf8e51005a1e1401e803b007200dc6e2912f08f21c7c3d18147227a361c6fe8df1196e12d41de812705ae00a441780a70085023623e8c88803700b401c80370036225c04680eb005a20bc09f886b1ca2176421d87a3054a2024720843104ee12047d34809847600b43ec887f0482061c404408d9b8a21ac728802d105e176421285f50eb21c046f6401b89a60234045801b060e0ad476a48738fc21e243ee847d093110c6439843708622292439c89108562232435c08d011621ac43982b5110e1504016803b113630743ec488790e63afa43fc03b006e4402439c54d10d721ac832808b00fa00dc2208df890d7023404582b5007a00ec01686291dc218042f39197113521963ae85c317d506d60da8cde8877219421d88871caa21cc435443b887645943824873887a219421d88870ba6023c045803d007200dc7c0837304ee1484292854905e2120424d88730d7630dc2bc875d10fd352e0f08298906f175c2ec8836918b0a7c15089208a5314a44628b970a6e2d62462c5310a562d52294c9df140214a4502424b849634ec8ae8f3a838f17142dd85c10b8e147c6a581c6845f0a7c150891283d708bc0f5424b918a092c6964a0994120a9c4914da5898e057c27648239e223bdc1de8ef71c0a3c246d288231a113b162ad8ec49e1f10b47874e1b890a2e3a3f8ce1b095a3d223bec77d1fb10cee24287f081130cec044517b9e6e3cfc19b8f44a2af2e0c3db8b6ea0df03d4837504d8b9a173c5b743bf85ae00d41df904c87bf0f7c58651138c161724881c3e50045437e15287728397056410f81ca9b67020c03f840d0939362e08e81231b15362626881d90ad5360e6c18123023e36ca6c1cd83023a3622853c5cb214d36ee02e8dba851b04cc1468102a1af065c169814f046d3d967ae8f651c75434e869890b0a4e241a869c52b0a6a262a868c8d30ad9385e8688e17094a3862868c4a71c3142fe1f0841c870b16dc2b5412b876a0e1206ac1370256035431c41078206041c045847f1cd643c2855c2ff1959086602a8219209d091e5e2824722d93e762a48f9d226e2152852c1db22d51b06089847b0d81422e2dd85c50a3541de81883a6a093422c5338573173140ee0ec8170a057330429150298af21d72811c5db090a1892679ccf30579073e0e790da9f2717347c94f6b8d9a1c4414285b11ed5403e2c38ef49feb10d441e4fdf816a0ac27eac5d50a5e17ca7e9c9610a5e23f2668c48519a13f2638b87150da61e0471a4fa7805a3ef44174f9d976a13aa7ccc1d50ad93e2e2b88d709f133e2c7c44f8f83823aaa7c5c5350a722c0a7c4cff513951b4623e80f507b21b448424f81807a0de44324cd181ea11dc6684f3988f63af271ace351c3d1e3e2ea878e9e5b051c8a84f1f828e441a78ecf63188d3b9623c91c09db3154c0e54c31828e30c26afcd5f179120864108fd89d9b12045ed4ec98b76107a0f5c5bb0b82171c0f54c93a10a0a0c0c7900f1925214e2ed88528e1b10a4386473d8a861cf275bc4791f393a8e2ee8f1e84970d041254e6b871a470a733c5732051393e052918a8d1311ec3444c4b835e312a5e2c3b7178919ce1d886729c97082c7ed4e478136408a71bc251041d38b60129194899717ac2654d4980a23522714c0371fc1006613280188f17173c3c54e239fd2437a6eec5711bb92e962b88ba48aab11e42aa43ef8ae20fba355c2a50d55030e08f80c29c3f0a741424cad88fe42f239cc5710e711ebe23a87ae968318a47e948a18a6639aa3f8c48716811bbe5d083a6832b118c450418f82464622021c3ff0066010c6568193032a40aa021c6ef0fe2194c0c780429c3b05341654459826a11626fdc4631f15235611885670d291f4e46a87d3068e0cfc19c8d1c91ab23546fd83530696349a6fdcf2d06b2346a456c8ad1de134563158d149bf307345e64df7890e356a6f7c487211a2086410913c9bd314dc2f2830d0972064c2814de78c5a09542a485a09bc3120472e46bf8bce38446b086bf046a36c26e9d0bf021a302a2a2c54510091c3623c870c9ab7051c6ad4dcb9b5a3e3c7e84dc78b9e2f826bbc5dd217235dc3124dc38bd6368e1918e4a9ae3172c6e94d6b897214023a0c2a70e81357e85591069ab73f646bb9150913f15147c043198c5a227a063c09b004a010c324902f0dca01440178127077a32841ff902b0026031c0ca83189a8b15c42ba8a3690a712f44294d2f860a300a695c05520ed343e0f081708e7f09f439f8bef14791cfe5068f97143a096c3148a3b1a1e0f5c2f2826b0b8216ec3018601084a151c2a08a3f148212e439f870707da34962388c149a3308b43518299046604cc15a4d1584f609ac2dd86029a1f173c51d4cf39faa09c2677c0c1061240ea34cc25b0d3130161f08bea8b5f16bc13843d387620f4a407c427101d12de25b85a7180a15aa674c8450b8645e2636c43f18d933962178c4899bb03a42b74cd98c5a301a002c3b1000922c62b890d29087130c42287ff11620584105884299ab14348bb4cd3860a13c2668cfe90ef61b3438890a50509)) (q (ReplayFast.packedGroup 6 0x15e46ea86cd045e244c842919b03863e9407681c112c633a4218413f87b204fa45fc123151e29bc3168f4b1b1a22fa091c2c302462f8487b842d166a46b41f98be9028e304621a895897d3096c2ec82bd197e31c467986d90a4e14d43668c9297c343f4091c2c317c217642fa87590eae1d8c36686c30dbe3d9c608825b210a466c643827504e2048c0ac821f17d2309c78f8634984f17642fa87590b9625247728afd189e3e940218ed91fda063a608c2c31576376c49c4be997921d8c36f8bdb1ece0f043ac8b3912be2c0c8c78dd90576154c0f981451a552f86537892714f2051c6af48bf97921d5c7b18759151a22fc8cf8bdf0af2375450644df8ae2137a5efc29f1f4918d612d8f5d0c8e18d47b24bb98ef61b348424bb5890a36a2521c4851f79276e116911e91db33a459e450984b6174c7b28f5d1bb21d643ab87630c8e048436686c30dbe0f048cd8271217202a428446359bb21d643b183c1190e1b3436f908523360aec11080a90c69238e2bc848110c90dd62bc837491bf39845a544318862237c4ac4897912e256246fc47d08ee2cda3b2c0790ec92346082874e919714bc5a848c78386418a45fc4731519136e2ba8cc885870b0c26d8aba917302047be48a5991a339c0fa8cc49147351c6c781f51b2d226e2e185c72055225e4b2842b12b5006e00d8dba9123006c889488d8036440a443c01b21ad21fe00d8fe090e7006c7ce486b8036337242ac01b1939212600d8caa906f006c722483380363662417c01b21610c4600d8310803f006c00f46ad80361ab211bc01b046d205600d91be9013006c8dc47f980362ed2223c01b088d1fae00d90268457006c11547e1803631fa154c01b05511f7600d90f08fb3006c85947cb803640823e2c01b17bd1efe00d885483cf006c0f347bb8036310a3dac01b184d0e0e00d83828cb7006c32d469180361a423d8c01b1f75108600d84208f53006c7ba47a580363de204bc01b012d008e00d80228f47006c7b046718bae10ac33846b5856625241538a2a89b70a74150894889ab040c23540438bae0f5c12d86b50086135426d878a8d6b175c1eb86b51e9a1d64380869909b236523c6c3d508cd1e2660885a919911e1687b8ad68e0b0df48cc45e38aea15c4521443188ea23421bac1c10ad50436241883d17d21bfc086907c827f1a6426c8d3081d314d429389da807b006c1c884c30ade07847d98303004500ee00d917907220a3c66e403983b63f8c4274037803603a2016c0290146205200dc01b005a3f3438288bf08fe1e32016c5e3006e149401c802d0fc210bc2eb8f4d0eb21c044394039803609e401687dd0bc600dc292802d007a00e421a84790f4600ec2188daf027e378201bc02d0ff20dd401b803d0f0a1d1c3d24375805a109401d843d1afa1f743f083d7229e006c01687890b960dd43f582510f8a0a9c2ba8be08f4b00b43ec4375806e00f401d837506f214942f1802d003600e43ee843508f209e407587a5027e36bc24087a31cb90dd601d837506d61e6400d4375884a178c01d803d006e0dd421e87a58a4a00b43ee87e10bae3d343ac87010cd11e8e2ec87ca8f3318b42d045e3805a1fe226bc61d05a5023e2e38ec8807743bc016c03b1ca200ec016914719ca37143ac847901170f5c83a402d8076457c01d802d105e44bc7ae87570d861d643808dc508f20fb41ea85b11d9a1764016803d0072108c2f5889b032609c201dc03b087a10943c6808b0f322f6a045c03b0bc61edc45c403b8076135c01e80391b5e1e34047808b11bd1e6623f88be8077006c13c8037007203ac00d803b006e3b1c3c9c2c51db91e363c6862d00351e3667c861e89bb32dc68384a91a05135e8a391ae89670f5c3c5443b8a56137213bc57b1bb901f630e859e8037006c016807d04ee09f44514277805a01f441787a309ae371203ec07d04d2006a0bec5d9214d01f621d82770f4a0a9403e817d1172176401d80370fba3dfc0a38c5704760b0436d875b096617ca320c8c70ead178e220843d119513963208f5c89af10ec1528413886a376a13bc43b007a00dc0be841304ee23b42a18379228a109426b427780fa104c13b843b084a139415285e289cb1ea43da441380fa1394209880904ee178e21d84251bb509de01e803706e60bc413b441389ca05f403e801b005a10ec01e803b006e375c47187f90326178c1bc83731efe09a40a38dcb1966315c0778413073e35422f1c0e3003513960be87bf007a00dc6eb87b1097201f440485e308763a5c29387590ec61c9c36f879306e60bc43c48c3709ca138464287bb0f1a05cc3cc81db1fcd1e4e01e80371bae1ec474b87571ec610f43c94809803610ec01e80370c260a9413e8dd70f7e1ec45dc82f101c60dca3d4c03d0076150c28e85791ec91e4e84687a88e3f1d8c36f8f2c89af1efc6f788ca84ef10d46408dec82fb09f400d407d906605f400d84270cd21c1c3b08c4900f905f621d802d22c612043828849106611e421a871f227a1e4a03ec27d1091010e26b8c108037010c21d817d0036229469a85d719ca1d8439087a5028e09dc89e401b8036022c03e8151086105f6021886b1171010e435843b0086006c3df8f7f02fa0a9421882bd18ce232a3c2c03d006e0de213bc03d1efe37f401c8d8707fe21fa021c435003609dc3c28809106e) (q (ReplayFast.packedGroup 6 0x1ab674d81851f8e001c2f58e450ece0abc20b86ac8aff001c1fd8e9b030a3f1c17884790afe098437587678c1a3f1c2f586ac8aff0fec23c8fc705e215fc375c5d317ca1e246ca89990ae627ca2bfc3fb1d36061400384c10bd63914375889121ca2f6a265c2a7054a264a215c3fb1d36001c2e585250c5a15fc265842b151235f43b385990b1a09e43c284308ecf28ec59e8acb222a1d9a265cdc907f510ae31683fb1d36001c292842b0b3216342c786950f0a1a8a215c57f0c5a17bc2e585250fd210ac265889721aa16645458a3d159a11f42bc8573234d132e29283fb1d3618b40c28899000e132c01147e98a4a18b45aa85988aff0fec2928e2b07f6263c45984710afe14e43168e9b1f8e172c29288ff0fd227a44cb82a713c215cc3788eea931f15fc29c83fb1d36149488a862d0b9635f44d489e9132e26dc3b3c1c304b61d343b387a0917f02441558e488aff14e421b857f0c5a0fec74d8fc70bde14946be81851132358431684430e8e14542cc48999ed246ac0cf457f8a4a2ecc1fd8e9b1f8e15fc3f4c60d0bd6001c0c28e450d5915fe1fd862d1f8e0bc42bf86eb800e0fec2f58e9b1f8e0bc426081851c8a22447d486eb0fb326fc484815913f11bae2ec86eb0e8233242b988f502b2266a3a0c2a1053e23d2375c99111f226e42b982a71f1915fe4d8898f134615cc14f8f8d1b1a26aa1fdc3fb18ae0fec2bf86eb1caa2d0a375c3fb0afe14e472a89ee8aff1f642e9857f0dd62ce451f8b530ae6257c15391748dd714e42bf83fb0ba627944f785f50e1a1d82338c1c3066518d64a0863512a115fe1fd85330a6a178c2e985cb132a274c67c88fd08fa19c43a045098e0a33221fdc6eb07f61f642848a8f1aa22c0c2bf82a512bd15fe45f8dd88a1314e41fd87d903da354428487e90fda27fc7c48f6517b615fc44c82a5120922667ae87630dbe3d941e08dd90576048444c47d98a6614d46a88f8913a6269c4ee8f5d0ae21d6441e88fc8a1326b429c8a8e87f70fec37585250a123fbc2f580071ece15e428dc8330a351e1613c82ab0552053c3ec45098ba617ac00385250a120abc7c48e430c1a09847cb80df106620bc3c283e1189e05c40ee851b04ae15e40d38f670c46310c702877a989f0abc1168233053204cc7a345099c8a42621fdc3fb09e6313c7c485091fb61a8a702c9d913a623f42f1883c8a1317bc2844c4f800e1494316827908620b347b48e048a1303c429c8c43189e397414e85089c0b1634194851c886318b470282cc87f717ac27980070a4a20cc72290991ca218343518d9f1f2e20bc11680df07c2041428d86390af2069c72e8e3b1eca1dec621843107f6276272ec9a70a6626b2728cf890bde03c449b85390a66310c6278509135939160038525038e0c9c3ee4e05859e05343d84dfd81ba038c1674df9830e13c26f7c06b074d35862608d6105ba402a6cccd2f060a13146cc4de18ae63322649c4351925375e5ab8573148137262928e2a844b07941128dc89b9728c4153894e9b8b001c29287bf1b771fe42754da9885e2b626ccc3a51972445c7dc4d67a06242b46b34d97800e14946cb4901991224026cbc0230ff244824acc9590a7223fa6c3ccb91eae0e926becf7b0f3135462928bb282a3020c04981509a8f0a8c152891a9a7303b46264d35800e14941c185a0919710d4465917c93cf149c29a843513cd3126594852f139524de49b8c4905420a9c50d4d298bde149c29a90d3028e2732465c52f13c922864f7852f16fd1ade2f785270d6d03a645080e91142232c4ec4cf9947a2d1c4ea90791685313e62789b499bb18b400385250f6246ac04b4cd180fe415265bc5870b3124f6152893c9967452c3bd4cab81be0de2652c58d0b31327621a8c930a6a42d2649c42f13c132164e385351631320624e813508d931fe47c8535128131c623f8c6f911a119a633c51d0a360f248a04c579886315c29a8b4308562ce262bc9d50856274a627c5331375312615289368dd717bc62191ad0a6a1baa621c5390a6610dc4f24c398b1a0c8428e4c278276025a608c24121712fa623b906e97c311f423a897a96ab15e47b34b379caa2c62476c487085e34a246fce5512e522fe0a3895e907b0a948c74785906e3f0a1f1c3e3105d1c1623c847b12b11a9e4b082a714810fee4ca893911f90e161309098845f0aa43f5415985423ff424280f51ed61dea091c0f116aa2a5456b8123167e096c0ac8b4f031718b46c641598b9a177c7fe848507b21dec3988711097212ec7078b590e0a2d6a091c0f115ae2a545aa8b0912ca051c14e85cd1e72356c3658571090e12140768b5b16922d3c1f0917881e322fc0788c110f0a46b4216847b04b610942ec85cb086a08bc59b81230d8a1d643bd827304e2426c74b8fd90c4603040c5852502b22cea117c2a119a1056624085791f0a46a461c902482470a843668735210a466c2b880ed038223b2078c8bf0bb2048c5e487590eae1b347b186c3045e20f412d864705423d9c6438271090242148cd80c101e20e1423d81590782049c2ec85cb189e2f7c2b881cb0cf21a9c25c90390d320fec06243858d9a0a848cd81c1210a15e459c88df231e42342a98b4316a60f84755838521a2108a41ec12317921d64380862d1596363441e8ace92730a9c7d2422f97921d644af89391ece) (ReplayFast.packedGroup 6 0xa94151890c945f28bc4a687c58ae646d2294d08d12e903c62f780f081d303a42944005814600123b3d1230f8914fe29f8766989f11fc7354c498b9641320f5c28b03d5308e0178c22988711cc64a4c3988f231e2601c3cd023504ae10e812a902b016440a4019803a006235fc53d0d7d19de090867697cb3c8c0114bbb88fe44b25b6cb6d21d115562b885549093324442448099e4620223f5cf230fd52db621c90f2885f10d42178966957f2afc153829f12892d86150890c957f289c150891e927b366c49e8abe96a724941538a0a94db29b41508924957f366c55f4b3b962619a458e497792de12644bb4b39945a0a9c4a54af195e228dc153895495e30a8c152891e95672a7456382a112a9226e2dc889a953b0a9414e894492a318544a843e98b9612ec61b83e90d192a5e3058c7d07c220ba525c47b12dd289623d890c87bf0f7c58549a380da05f23a0c74111f20a9c4c8495184220a94480494194960a9c4b548ed91da25041528ac292032c6424c8b0e91db0a741508950903f120469c473d88f62502382c57b1ec91ade2de861e823317d47208759047619fc08c8214889f1f9c07543fb828e0af2129c435085e2a5a108c96b093225ca0d8cdfb0361067e351859b056902de21a842f16c101b605b83fb000e1494036808100fe020c1298d351766167430e82b500d6085410883ab02c2464c17f880880db02dc1fd806d0e0a067c465852517661c144a185d30126025415a86b70bea08ec3b186df2172268c3518d9f041204141c488e6833f0fec05b852500da2ecc3828093012a0ad461c822d033e1a8c266873d089d1c1600388728d6f14942e985f50eae3d8c3ac87110b42167430e8579078e23b47b286b70e0a083440f48a18202069423585c71ab10696080846c80db02dc1fd800710e606940368e550d6d01b60d280b71aa20fec227806d0af232747b3406d80da09846a880070a4a0e0c2cd81d710263e5c07180df00460c741bc444f993a1494227823b1ece15e42ce444f9caa113c6428d9b054a31fa227cc9d17b6174c2fa87630dbe0aec2438c848363356460741a5816e0fec00388730a4a0fec05b8d51089e001c46581a50706025c0d8826103a60a4c885859c83632f243b186df1286268c6af8f1f053a34a431a8900834b10f40038091034a06c413088a10b360c6c3d1c1d7004506c65e487630dbe250c4d182af1d16357c85c81b11449113e21e80070a4a0c8c3d1844f012e163c4198e8e8f47071c3d18181195609aa450c0c91ab236ba025c14f04aa012a35bc6b7114128964a18d29028e2412453c485114d279e2e28263137b1efc60149a3934626ec29389bc934714d42978af08a13351c284895092873124293853513991eae3d5891d054228923d5c2a7053e250a05bc9a30f5602dc1fd852513cd132e26588fb054623d2509ca13123a0a8c4a94a13854a0a9c51a49a38f5602dc1fd85250fd2284c54e8c491a8e268a54ec5270a6a34a44d7899f1f3e273251fc435153923467cb826111a1279e46587e99b32359c66947ab8fd202dc1fd8525119609e43d548cb93ce17bc46547ab8f5606146e241038266040a51dd0ad0749285e06a82cf0276108a09bc13b026e106a227c5eb0646113a255c47908f624a224fc615095502de1fd8e31093e02da509c6150a4a3b942728a12893f127c29a91ba942711e438249ef8c5a36347d440b787f638c405b49a9854a0a8c72a89168acb17ac19183e118aa040485082930aca42ba4d1c4e513262fc2272cf5d0eae3d8c272823b1dbe16724c9c993142615c450b49938ae615d455948e184c2264c7cb40b791c2172c05b898f1202381c4d185e317e1268e1518d470a6a23d24c9c695052502de47080b713460fec29289930ee616742bc84351ecd264e292899317e241742bc8425193a12046e140b791c202dc4d1c2a7054a132c29a8a32816f18e488b823b07f602dc64e8bf117921d8c36f82bb132b35147b68b2a9327172c2e98c72816f001c2928323228a02dc3ed8bbb0b1e14724c7cfc12001240647b8535125d226604881e51131238613c852507f618b477a858d0b4209547898007012e15e448080d51ed223847b34959a08a1e8a480c0070a4a09ac0e3831d0fb923862928425193a17ac19185210a3d226615586a2903f226429a8aa9103e383c22687ae9133439440f47739ede292c2b98b6c8ecf17ac4704705a0f62a6a353c1471fa10fee1fd88990ece1a9c2ea852f0e0a26547e9877320660a9c6f046a78e0a2a446eb86a71676176421a8cc88ecf0fec3b38899800e14940748897830e44dc27684c500451d9e296853907f61d9c4cf8789854e241a3b3c7890bb20fec3b347898a5a14e41fd89ae8ee70fec4ee852f16ad1d9e29685391406267c78a89068dd72cbc2b98a348d5b03b408b45e38ea23d8c7ec84a70ee50fd62f18a3f0ae62d4a00bc01707ea346c1a68d268aff43d468183491de114261538a32885710e46ed43fb87f61494715842b07f617bc28486ad085914261fd842b0a121ab44ac85d30bea1d5c3b18f630dbe15fc35a8539099515fe2bf853915fa30cc51d457fa11a2782284c42b07f617bc356842d07f610ac3568fc705e2142430a86b50a72132c480450987f610ac35685d31f8e0bc42bf85f50a721d6438285090e02365451e8573168d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6922b2c06d0be61d8c36f8bf7214e15c44b58f1f15b514a68dd893b0d320552203c5d902fa236c1ec843522b10f0e036821104ea17642f987630dbe0f0c20385711e5a09842944407878617640368c390bb217cc3ac883d04c2101c294c43517ba31cc4bd842f88fe2a5a203c5d90be61d6441e82610fe618343ab86c31ec630dc8ce82f105f20bcc80a86150e02176421a8ff520ea06941ea882f12f90f0e2ec806d0be61d8c36f83c30ae23cb44b543c38bb217cc3ab8f630ebe1ccc3ac872707860a9423d817c878725ac0aa81730a523e5c7ec8ffd0bd603440718481217e25a213ac06d0bb209d41e18ee5126e17cc85387590ae61b3450d825b0ae6286c333855305050f0e2038275042201b42ec83c31dca09842f785f30eb21c04388842f214e15cc3aa894d0e9e03b42b2847f0f5e28c22b2c7f317ba28c4280c7670f5213a485e442f8bb217cc3ab8f6312010f0e51685730785101e13a89950bb201b4772840704ea08442ec82611dca265403683c30be6429c21787570a120f647b1919d1b9631e435a85430ac910be2f990a70eb210bc83a43c39dca2ce4853427580da09d43208849060a061c2ec85ef1dca2cd47a687590e0211d474d83c288eb252c1f843c3957a27146678b1086f711f423a427584223b942ec806d0b9617cc3ac875f0eae1b3438087331ec621a413a87c906f6184c1e18ac30cce154c8cd43c384c22f744e58b2108fe0fb454b85ad0a022ca21bdc5d90be61d5c7b187590e02172c37883c311d909d62ec85f30eae1b0c7b187590b9630dc8ce82f105f20bcc21a8ee50ae21bc40d2907507b221c413a894f0e6a2b0213ac60d04c2351483a883707b220bc63f41a58e4e05540b9873718ee0f8423f8d8d18fa069462782c3087a0e841be87dd0cd609ac0e080df041e165c1bd41a588fe1c9c0aa81730e6e07b414090750b620f7413a863706fa0ea423381a500d6111c1c181d3041d21a64348b0f0ae21bc45fb860d04c2405458883e3105e008c1f08d44920324dc63c860d0fe6098443bc5eb1f8e3a6c3b887a88a5325b442988fe8a0315ec28044fb81da303a217c43516710f0e130860d10ee0fb41ea882f202a2ca2108c3c30422176403685f30ec61b7c21785292146443c649442fa16e24042ec90b7097615c47b8817309f617bc21685f30ec61b7c3ac86cd1d7610bc152883d02fa36a47d48fe703ae42ac0114901a14642a464945298bde21cc21644998e3e17ca108c3c30a5211e4108806d093217642f987571ec61d642e5893d0f8a259a294c06d0786084424c85d91202429c2b985291222245a4a6c7f307e21fe4712493da11a291a480c9a9078512662ec85f30ec61b7c3af87330eb21c0436681871d76190449d89010932061c74d870515c924060c38ad910e63a6c56589b719562b72320c18719221d9c42483030046075c6a2820f0b2e3632108c2110c81043e08789148c8301b432086150c2246ec23c8c850e7b23fc85489148c83176403685f30eae3d8c3208d47129a429a320c5d90be61d642b8885902fa0a9462b808b122d084603682110c8217642f987630dbe1d6436691bb127631a434cc1731d7519062ec806d0be61d5c7b18641211a2b8c39e8972866717642e583328c8317642f987590ae205f45fb808b127908462ec806d0be61d8c36f87f3042218548dd8fa91fae31a417881731fce075c656802284231764036821102e631a448085291bb625ca294c5d90c8108462ec806d0be61d643808f9701be038c29490a70ae208440a381188a5317642f987571ec61d6438082a512a23f5c1788967233a022c4ad837b0e0a150c29445578b8a098c277830300450cce19985570d3124062ec85f30eae3d8c152890092cf42344b346379812432433582210c6d19c633885731f82288c39ec14721cd19c60be86710e7925362b9908d14a919c62e586711e72246a488c14718d5240684689728c8319042f947e99a02342c2ad8ce68dd731d40cd821488eb11d44a74407926e429a1efd0c507bd0f0e1e18f510bb201b42e58f4d0eb21d7c3ab87610e661c2c3f48ee5120228bc4a690a70ae624445168a2b011a101c1788fc70dd5253659c870d0d6924062ec83c300da3d447a687e90ebe1ccc48081871d362c6c42989c692970bc442449018fd2061c2ec83c300da3d447a687591dca1d7c39987011d36126457e8b11195627123f4c06d0bb20f0c7a88f4d0eb21c9c3f48aff16323bf458547e980da0f0c2ec8f510c823d321e1c3c310e6152471887e890e7324443943c38bb201b42e585f30eb23b941e186f10ae22cda1e1c5d91dca20742f987590e4e240458c8b0b127a22dc0aa826105e205cc83a826b07864312480c5d9103a3b944a585f30eb21c044808ee5103a17642f987610e421d643888727116e055404582f102e62fdc6e98f97161a0f0e07180df08fe0dec1d083730a860f0a3c7c1930f1d252e2f98759129a022c4a54d4584ca075c69ace8d053134a618187dc8ecf448c3d487669a4f15246694d1b8bd6150c6d14cf9860632b2664c7dd04d5214e0c98852995712f40c9830d0a05327611391770b3d32567f7822d0d45321623d881898ff40545914c79a02a284a639c7051305101e1eb85d9080d315e15282a31229101e25e8e15061a140c136840692470a9414e892298ab) (ReplayFast.packedGroup 6 0x18dc2a3854104a2165428090ad058a06243218fdb019a233421886a3004205ec1978d490fa639dc10f83a5078a118404d445d8a8e09e4316845d0c6e031c16586430f2613fc763824a89ff09e462040c79f9616ec13c862d0c6e151c2a081ed04a21e1c18c814d029e03341df80950932392c6ea8c3f0036031c66f8d6309fe03ba063cd051ae636847798ec7018e3c3227fccdf1d220d0c74f4499893236021dfcc65046e375204dcee31ade3b5c67d8ed5013613fc1df421f843e088c75c445d84f218b42fd85470ce203741338dfd0312190c8c6802102ca42b434c860d116622fc3a788d108ba172234cc275197119c613c80dd0f0d193e4c68b7515f61b445ca4643a0220c1a31bcf691fde0b320cbcf691fde065a31acf371a7e0d3c7a2457f85ba1d1a2b2c0dd1e1d0b2e227850105950fbe1ec83ee840f081c81f452980f23e54660450181d603545e6449f8fc20b7c0c2830689333634082442f9fbe320a209c88f0f6e224a125d0ff13a9005e00b824a880f170c2dc895882330464203835b069a33f2203cd09069e3bb21e1c57f07850ace45682b30c9e340a1fdcf0b1df6156c75743e987d2340c19f8cfe87d30d1c65143c39a123c241a18ef686671b5437f42f985ea3aa446042f38a4639d47b485c704d50ace6d3833719f909d604a906684e7173445842118bca3c120e5ca9f13d2064c5b841b19f9a06c45a38427167906c66ef8db8834b2d1c3db8b3c82fb0f5c44e8dc682333c2468183551dd1022e5f08b6508ee25aa021c04301162a144998a9f086a051c152806d18d5022e02184ab011502fe64881871aca34a4135408b808601b42f7808b017e039c08c8f4b1c6228fc2ea90a70ae61f0a08cc04300da022c05f80e70bee20643b185730dbe282c1fd890c817f17bc0c386411092043c17883051e9617dc3ac870107e229ec494814702323a6c816408b8116010c036817d1f1602fa0bec08b008601b42fb88190ec615c436f8a8107f624ba045c04300da039c045843502f9022e2fb87590e4e05f43ab8f630e6e07b4045810f050206941528791125e41d445b815507b20f741ed82f105f224b431b847f1f05069613087f30c1a41d41ea882f202a2a0a045c5f70eb205f40d282a5011624aa0d2c08b14f905f653d82a51251043e4918a6c81cf31545a940bf886a2a6a021c0bf027e010c05f8af101ce043c0d285d900da17cc3b186df039605f421a81b1028e3f4487389be83970fec48f41a584c2176403685f30ec61b7c3ac87010cfe05f421a894d0e9e03b40d289a30362051c34481fd058106c62ec806d0be61d8c36f910f1211069603682b3123d05f64b78a4f0d4e27a2087c0e7017e25540878ac7139e05f40d281591649069605f888301ce010c51b806d0bb22c4c21a8f4d0eb21b34563847f10aa21f20bece9b199e2cba087c8830bb201b42f987590e022c4c21a894d021e2f74592410f88fe1402073c5d9021e01b42f987630dbe010c05f80e7130a29940a38fd113fd039e57885d900da17cc3ac80e7228604fe23c8a4a81cf176403685f30ec61b7c796898e808702fc2ec806d0086061c320884905e20c1407385f30eb21d8c36687010dbe3aec4a28adf15aa11f421b83f081cf01b44aa8b13160e11f421b864308e9010e0f680bf021e04fc0738a9d0bb201b42f987570d861d6436685cb130a25bc4a2843508f2096c8828f5b22aa010c1398d57017a072c7f680c4827f043c05f80e71212176403685f30eae1b0c3ac870112de11e421a82610bb225dc7fa83ed12fe16c423f827103262a5c4c4410f817e176403685cb12aa2cac23d810f02fa2b1c58984351872010c7a68b1d0eb21d5c3668f63027e2c9423f83e1210a03b45f98624827f1c0409f417d817e043c4aa85d900da17cc3ac867f0e022c4c21a826108f62cac59d8ff51bda0fb459282f105ea0f5423f8c77160e0e841d590ab0362018435687f4821f255423d85d900da2acc4e785f30eb21d5c38086c3162610d458982610c1a220c59d83ed07aa16c41388193105e2cba073c5d900da126205fc5d904ea01b42f987630dbe08441f981a5021e24dc073817d236217642f987570d861d6421a8c39028e02fc487417d87f62452073c5d90be61d64366857301ce24ec0be40bf8d9a4414873811d017d043e0d2810f0bb209d403685f30ec61b7c3ac87010d9a0bcc43981871d7643dc49d8474817f1b342ec825b220a0ccc13980bf07b22f2a179c5d90be61d8c36f875f0e661d6436681871d763a6c56e8853136d069608785d904ea01b42f987571ec608440d282f308f2240403685d9214e15cc2f987630dbe3cb421a826117ba1c1448c842f12390bce2ec806d18ae127c8538573122a0ace0a391b0834b1904087c2750422176403681a5056624dc08790a70ae21dcc21a8670821f17642f987590d9a1d5c8dd893b04b6441407383e9021e46c2159c06d0566184c3b984131f810ace17982b31a8e46ec0be42b38bb217cc3ac883d0e4e30dc0aa919d05e205cc7cb80df01c630e415182b311ea0dcc18483230f1e284a179cc5702fa46ec23d873c834b0f0c036821104ea17642f987630dbe1d6436687270a5215940d286130ae246c40a384350c6906962ec85f30eb21c9c36687630dbe14a43ab86c302fa101c4768c37233a10d417882f905e6)) (q (ReplayFast.packedGroup 6 0x363413581c92299031e06382510c5a005c18580d511a60e94034832481ab094418580c7002e234c28b827904d6330c1d240c784f2094428b801700020ca43d880d50bd60c2c0e68267018e06240a681f501d507360008327065217ac1288517049e3e5c13585c71986461c7558cb8802f09e4000862d1b1a005c16982cd06ae07263168d9d0b3d0686274854e802f06841798bbd08e20d542db82790c5a3634128800104aa09d4856824f002e061401187671b2e0c0c2ca91351a820df41c381cd0f6210c406a813b22120acc1d181c9058a15cc16a435584f218b46c681a105e60944000825504ea42b400b80c784ce1e9406340178c5a153c8088fdb0c86166400b83a502460f1c117427580023e5c13585c70b760e4c1ae82cf142e09d424d41cd91c2073463b82a885e700042f582790c5a2ef4179826b0c6e0eec0b283550a3e16542c6888685e700042f585c70726071c2e2862d05a60b3c2ca82f28777099c125435d86ba108a1d1c9b5134e23f40ac89d687270374066841e86bb034c20c4357819a037420d43558bd620cc29142d585aa2b5c54a8831167d0b5676182d48213047408f86e702121bb21a8c57f060d0c965ec859885ab1eac40c42cb8a0e1e9a0fac1650f4d072e0fa81cb06ba0d441ab8d1c858b2d5c5498b5b199e2b52155c74f117e0412131c60904970f8c01141f5839607d41a9834b1a7507d669183591e6907be2d087d70b3d072e0e581ef069a0d3c69f41ef9a6e0d547a241e78b0e46644ed8eaa839b09847fb88990209069626384ee832f2e8461f8bd482d708b466a916a82bf07d466b4133a15a422204dc2ab1c39018e3ff87e100c5000609f8279039a05ac0e680010136053c0a68bb302660c4400e91b70311026e0e682790c5a00043c382d3059e026c09985890b0e0cc40cb815f00be127c3c28685002e048a0cbc05d0f0a30f20afc56f00c613440c4413383de01743b38fda813718b413c82cf05a609540e682670002301c14b87cf032e026c2db83a30b3216240d283110f0a04cc61e856f093e005c125815f19d20cea0afcf1102be341a0e6c2790002073484c8f9704c61e7401181e7029e05341888d4083cf18b43c382d30b2a446c0f741cd839a09e431682cb029e05340f382cd058a153c8db84e7062215ac85d87b4858b161c6c841e784a216540f7805d02c23f6c0f382c500450b2e13c862d0f0e0b4c167859503de01740b08c3d1fb6008c3c282c587262f520e6c279058a42647cb8d150b8a098c06e81cd0f0e165488d856a858b151c13c862d058a053c0a680dd0c0616dc1d183110ad6468c61e8d90858b151c13c81cd0f0e165411bcfdb03dd07d673d83431cfd06960d28c3e83df15ac2b6805f006d073613d862b05a5072e79b8f3306b6347a0dac27b238a1f3a0d7c1b519ea332c0d78e3c836b39cc0da8e26839328345228a41199e28720d8c741043e267445889968003000409fc2790c5a10ba000c00104f204fc0b5c26b0b7635fc0d8814f04f209ac1318f970f3a008c2e284ed0b7635fc2e085c70aca03a40e38325086205ac11b908a83631e1c22182ca827f000413c862d027e05340a780dd039a10b45d981b1059a093c47088cd03921d9c32180e90c6a048a0e4c62d04f20b344668ca50f6106c6000813f058a1e6209fc2790f0e04fc16541a59742402428a804d00f104fe069862d04f20b3c8c682550002110c4028c51027e092c2098599187e1a4441184dd02bf06cc73d8df11b263a0c73f83ff000904fe3168279000220141e180c3987e1662000c2790c5a10bc29282790c5a000409f826b0b8e17042dd80c305a60b342168443029e05ac0f58ec71c6e40c40f789a1133223d44cb85d708f6456a09fc00104f2030c221842d0c5a0b3409f8ec702be01a4620824a82bf18b413c82d3029e0b340c383bf0a9e16346ea413f82be443429d850d1baa0622061c25104f2030c06980cd0595031e7c885c910fe13140c440c3800209e406182c501ba10b476e40c3800209e422180ea81371f9c631406989d2190a000c2790c5a150404d826b1f2e34542e385c10b76098c3ce842501ba37f4069916f00461e1c16981eb051a09542ca9031177a11c409f80c7034a327c16a82b305e20b7c627800100d2072c1f886ff0e1606c45d380c31936339c6858c8d194e331405e8bec818706ac0618d8e836327cc50189f907ae120c2f040699c4237c47438d5d1b26335c7348e7b1b7a028c0fa8157044201a2063c13f018e1cfc12581b1114622940d58deb018736dc72980c31aa906c67108d5d03ea39a209fc2750661031e64f82b305be211c7178ba707f602ac3f48c170686192477c8dcd1dde0eec6c586608137151c13c862d013606c409f82d3018e072210fc7d91361072606e85f11d8e27a43db89f2818f026c0d88671018d04fe128809b027e06c42a385410312190c010832f03922d1c59e83f502f907262a382510312008400e862d0fa617ec6fe8a3b043e183413a81c8843f2ef443f845b07cd026e2a382790c5a117404d82d3059a053c10f81890c86420c00e8d91046e0f1c1d242ef85de06bc3f442ef9d4a3b14765421f8c5a09e416684251f9616ec169814f029a16dc2dc85470a8214946328421077e025474c8499038237542bc8c3f05de0bc439c83e920c1026e21282790c5a) (ReplayFast.packedGroup 6 0x322c01c42e18e8e0b8218cc279063111c623d8d7085c311c484d87571ec61d6436685cd09a618b4000818b05561e4c17085f10e6a24e42b889931ffa2982170d09b0eae3d8c3af87330eb21b342e985cd08ee0b8427f8abf0a2a214c8cf87910f550aae0c58261055642623c9c18b08e2426c3ab8f630eb21b342e987930be22f7c48c8ffd121917c680285f1112a3ec23c9c945121e3e1c47c47918af23bd223bd09b0eb21b342e982e108ee3e946b88571144d0b865108aed1f0e0b823c7c8450e7e0764446447188e21d1e8a48dd488e3426c3ad8fb72136062c238862d0002403c3c782a70542134c3a3478f8eb21c9c84e8919120636b44be4789a33e06a442f40398722213c01c85c300751e1e1c887858b862eea3aac47b1fe517c6239847b123111c6304909b0eb218b45de800108e23e9480785f118ca09443c28dd48be3426c3ac870103161d0439384d30eaa265c52687050be11d565ee87548f0b1624273475589a6297c4cd8ccf0e8f2884382c7050add1d065078ff514211cfe3ae8beb0af2438a1bad09b0eb21b34333837523351cf63c48630896f076c25b472592623ff44be43218b1a0c8474e470584f2468a30fc2f50c3d1b9e4a182a5120d0aae13082aa8dab468c2b746d191de3c7439246cb8a862eca34cc2650d311b060a38cbe8d6f15e436987831c7500f68db803c8d5b14ac6b5469989a2343a02dc26100b50d562a18354818f133c063402d805e00b2338c2a50d8119a603d8c708943185425041078fe61e1202dc05b020d19862408e168c9f02cc40a46439baa15e426f46359dce467a318c99d0a4e267a2f8cdad141e333c50f45d780b6017c2354423886e3eb21aec7e118dd0c9e40e90a3192630441ae41a98af245820bfc17f0352331a125c24b0046171c1938422864b1adc276422383b6323a050c22301410a1e1b5844282d70a1c64885570bae010c14387ff06061ae42618c9102d640ec011422f83ba08ba170c9ab13f2266c44a89b8850f1784143826121323e5c130860d0bde010c26187ff0d7205ac06880e31a1e1f840118bd50ee20b8416e85050bda106c192876c850f0a1c2ebc001060a09e4609428780861ffc18282f1098624dc2eb909b0eb21d5c3b186cd0e023d8c36f82870be218c431a843714f229bc6088a0c8c6b426c3b186df0c621d643808043098634c433385790eba29fc5088c1114e518c653d8a0f182229c22f8c9370086130c3ff82f1060a175c84d87590d9a1c043ab8f63050e17c431884370cce15e42b5875d0382466c7098ace8c6324dc02184c30be2426c3b186df0eb21c043668d310cce15e42b5875d0382466c510910f158117c684d87630dbe1d6436680430cce15e42b581c123362af46198a1e850f174c02186230af215ac3ae81c10c62466c14385f111ed18c64db89b51372187e21b8d308be303d44d545e1a36e145c02145d78a4a1ae403645d58a4a079a0dccbc1037206b467044f18a9213c22e4c2411d4d17160ec8c8e8b8303641bc41a982fe336c0d48cf08b770a9479c459985460804848910e8aff0bfc41283728adf098469a456d83be025a2b2c5430b391576570842715cd104e2098b9886af20641ab90a68a2b282414f8b608a1b064c5754507849a167a280ca51084e296a0e5c177039513fe4c889bf0f8a23e2273c279110d13761288001030e1524870839f09e1127e25d84bd13f9068e0d18dab1c7d11862308aa089333a545b74461884e2a9a22ec1470d95116e5c4842716e910660c2841888a3068c0b58da4885f261c0a38b2c883f324c4fa842713d510663fc89bc88272e6c2958a0687870f0c4ab82a115910fee0ed8d3487eb2dd423e898c87d311ec4c342f3905a44ec17943e78b9a2f0a1f1cb830cd22dba1e3ca6b1f26299a1e1c2a5053a251a129c253103a1fbc1ae4047804e011a1dfc3110ad50e8e1d188c28777008c1cb886a8747170c89c439388a23d4c1ec8b5c85df44141778f5a86bb10d46d443578baa176451f43558b0e132481e42ef838203b467442559666263417786c083eb07d412a8a3886a32d6c2bd8b588697173465d407d80fa0e8212ac1f504a90d1604881e50b35018e261817100c50ce614e86f10c2e1b643698eba86530bc47d943259ab21164607430b91a62f642b442ef96660a944c642d385de0b4a179c2ed00450bbe14f82a315910b5604a8e5e85a728a414e8a38858b2dd42bd8b7283d3133c0f480c684eb46b421c8dd084ab0a94490408981120d1412a8f35067e3cc2044d17b01123ccc1a08f2e84ab0d2c19c8f3a849f345c79283431e35087e41381c310c507d615382a312ad07be7908d1306863c620e6c1591601072e2e68e7083930e6c30f41b1890e2e2209fca6b054e263206ad0c91ffe1572063c38f0add007e18d8376800304fc000401786a2072a000c2790c6200047e68279002e18b406381ef05a60b3409680d511a606c43cc801f0b3d06c605883a482d32314666894681ab031c06a87f3013e07e206ac00104f2031c31682d301ba033406a82671b1a04a4166812d02d2005c0f78fc7065217ac5de847103923e1420e824b07aa06040b08fab029e221c755812319ba30940d88ec71e9610e40e682ef108d073655f90950c9d06c66248741043e06c42b981cd087220620e6c9eb0aaa280206ac62d059a))) (q (q (ReplayFast.packedGroup 6 0x14bc2f98acd0cce1d8c2bc86df221e28f4852800316851d1e3a385790b0e1dd45a4878780da199a3a3c00113aa2bfc3a38a3d054609043ba800115fe2d2402184c905761b6c3ad85d521351d1e000874700862d243bac5e70a8235fa3a3c4c9234a0c3c1168ba1223e39bc5a4800115fe149484d87590d9a2a2c02191a522d207047ad8acc8e8b121c6bb474199f639dc0d98ee08e5b270c6ad88fc8e4b028c02443b7806a015c1db904e8dcf1bf419b431d828e28ca0e3c31d038d1ade0b08fdb1a5e152426182248ceb2f744f2432997262abc0c989fa862b05840f18c3d062a445212bc39123322adc49a847b0d6e28641538257007a0ca455a4257926a11ec1c89199156e1b9c55a867504ae1352373c9350d6e2864153847b0722466455b8329897215d4327832907cd1ade49a818b0e7a2a1c5538147101e2a82129c3d704a5095e1f08aa1154e109c19482568d5b46d48034689898634ba33ac5790af612dc55c464f82ee26ca302c52b0972140a285c7590eae1c447b1878887a717a430243bd8a1630fa19bc33707a50c4e81786e507fe0ef41898ca08c8700a402282c7014637d230fcd0d067e34422ccc2410b310a4e1ad83411a1908a61498229033d18061a281051fed1726892805d0ff6222c41385c9043f087c47945f18a86147a2c8c53d0c0114ce4f58a05134222ac503452788fa3efa27dcb9f221a0a4a26dc4c7030613ba26ac47f072244b2267c579096f130c3ae44718e1a1e021fdc48516950e3e1c58a0713d6277c2b884bb05ea0f9a1c5c9d1054a242a1bac485015203d47e4432788820002170c47f09a90b3e1eb84290e59095e6598ea284a7173443d41e786223752048c091012616420e5c52501d2048626481e6821f0e3c17f84cf20a503c680982ce818f15d40e540a981ea1eba001c0a905c2010c003853301e2031c02184c90b0e14942ea859d223a08ec3ae8355092a3aac116851d038246641c58d41000e187c31c8fc5218e095c15781050fb6257404c80cb1b060d7c1298f2b1d16344c79383c1000503c629a85270a4a0b8426989430dce26bc46584e481530b840218121015219d4063c5871a82362401140a98152184c2e985f30eae3d8c1708043024203c4193810f018e12dc72c410f821e3ff446d40a98ba617cc3b186df0eae1b0c7b187590d9a0b84021812103da03c4193837505760af41fd85d30086154423880a909f61b047fe893e86eb174c2f987630dbe1d5c7b185f106ea1c9478f8a7486eb17cc3ab8f630d82408c496432785c2136c2f8832706e917c602183fb84c20fea26dca7f20462a0a238c6c10e490dd6562895302b22c8a193c2e1204627246678ac0824303c4170804302420dd42c38eab06aa150c6a0822d0ba61674845861f0be630f413582af0ec61b7c07183271e510dd607882e10086174c2f9875f0e660dd407384cb142624dc35687f30ade07842bc8d4100450dd62e985f30ec61b7c3ab86c31ec61d6436680f105c2010c2a8837508e23f6471d82bb057a15e42f880a91a82187c26d848514bd136e27d84da8c3f1fcc321856e89f73d6c8aa90db0ee9136e8118a2088e303c41ba85d30be61d6438086b70e810dd62e985f30eae3d8c3ac82e11fe23e9451a90231461048607882e1008611c42c384c923323aac6a081e706fa070411684db02420a8c152909b213a2462090c2e10086132433a84f305c2010c2a8909b0eb21d5c3b087631ec61c8436f84fb05760dd47ec8e3b043a0af41e081210b0a02a43a285f10c3e190e0f080228c3f2004401813c8be32164120875489f73ec47d285f089b70b8426d8e011b95136e1708ff100861324304909b1ae21d643ab87610aea1b343888f630e4217c45188f5523361e247318a1b07aa0984287447181e20b842e985f30eb21d5c39387011ec611c426d82a314260a94811891889b703c426d85ef0ba617cc3ac87270e0211c43b186df0eae3d8c269854f10ba38ea26dc5d30be61d6439387010ec21c8423882e10d6e17c2238c5d305c2136c3c7847089b728c4515861f145903c6170804308fe0e441d1919901e21d1c170804321561f7423f8391074e01842e985f30eae3d8c83b807f0e6a174c2f987590cfe1c9c1708043072211fc073864f0d6e243426d84fb0d1103c61708043072246642e985f30eae3d8c23f83a30f1a00e439e80f10e6a043a078c5d30be61d5c7b182e100861cd4627832f09a603c42f7854f0ba617cc3ab8f6305c2010c3c386430f261b04498479385c20abc1868f1a8f0f29f4751878720511e3e2658dad14251e363c682e10086174c2f987571ec61cd2238c57508e236b4582883b12a511c623888fa8f1b0b8402183912332174c2f987590e021c9c23f80e70c9e1adc50a890d141a28940a38a0f213e3adc240878c8d6f174c2f987630dbe1d6439385750d6e36b47e8814712611ade23888f68c9f2a0c5058dad13490b5617786b70eb9031e0ed8d3d188a031c02c87cb0fd60b5432747478f1e2f5c2e191b28e7b0e4423f8c8b07c231dc63d8beb026a0e9c035844706223e6239ace3b11c63f62321c6c1125518c60ed819e8be324345068a0b142210e4242913c89b7338c26a42e185c201b400085350a4e1494269862d03162ecc8078fa90ba6232c318873d09b514563ee909889ff0944321447788fe) (ReplayFast.packedGroup 6 0x192432981ed03f607c437086fd1c4239a45e886951d0e15442b383cb1cf90d3603d80830256020419b8df10f7639b41108cd7015e3a040ab8e7f1c8e03bc32981ed03f607c437e8e211cd22f447ed86951d0e13a42b3834d075e39f219bc0af1d020bae2568e7e844302bc74082eb1cfd02be07080af1aba39fc1bf8e7b076204ac0ab808300fe020403d8cd700ca37c43dd8e6d069a0d6419b8e79044239f45d5849b07e6111412343379be2020c73f8099066e1bec8258bab07e619ca1acce6d1c42011c861868e84430b7c1b58bbe80cb357466b80251cfe0d641c086590dea3834222809900fe01945e28220815f0dfc73d812b02ae39fc05780b319ae39b401a8e79075a011c7278e8506d601ac03443ad9cfe0dfc73d83b102ae02645e9438187e6103c0028d92824b0e7473e4035815e335c73d8157013200a41c080450c92194c83686fd1cfe1b9433983f3016237c40598e6d076200d40ab8099185645c473e81951b7a014c08e880d043239dc74381251cd10e060578cd71cf602cc7368e7f01323a141d686e70ca50dfe095840b19a204ae73f808300fe02046158e83076612a42528df11d0202d432d80b919ae3574736812b1cf60d341b2837f077a0cc444d850e86ff0d9420884090ec90d360ab8e7f01322f4c1a6412b9d060dfc73e807f0102020c73f84a91be2196c6ae8051016a335c01780b91cda055c1c081ed03f607c47108e6911aa3a1c245812a870301fc04080831cfe12a46f8865b1aba02d466b83b302ae026432e85b486ff39fc2548df1017239b403f80810106196c6ae80b519ae0ecc0ab82db070216d432c865520961b848b6848306fd0e0673f8157013202040f681fb03e2388473486950aa20e04164c6e105910d660ab8746808f335c67680471c410d366258e2c82af39fc0ab8e8106b2335c175c0b5059712b46f84221821239f20abce7f02ae0884742835b069a335c73c80b51b6a37c415bc4a91d0508860ab80831856088473c814b05ba144c165807f010201ec3e582b71ced08861108e831cfe0d3c66b80b5095237c2110ce7f02ae36d473c81eb869e038466b415781c2057a092c56703d60bac2828d4e8213042c6908dbc81e703bc34781ed03e2388446a8e688143034c6c9404d9b4a410201ece31000100ce13d8545000100c601991bb000600c441a403393de12ac7d48ee5006220d402184c305aa00f449d40319f52182c692402b87aa11b47d140098b7a0024008c18709d9002630d8011001213a410583aa8013183430480111a9a421c0ce860b0b7a07b4277830506061bac8c086f70df200cc01882150dd201340158e3300122dec5ce8125014100c630686091a9a1be4019805d073a01ac104841715ee2dec3bb83af015a086c7738b9d1aa61a4457985bf172100462de860d03da061c10984ef041e0e740cd9019082e01343a68af70dee03cc08480110b2a055c2be8bc70dda156c11080311a55042608486f2899f152c000415b89ba056c57c8641099d13765cb85cd172e056c57c84cf09ba2cc44c588f10aaa15c45cd8039172612146ad8ab68aab137459885bb1315133e5348283172e1374502898b02b62be459887891736130c01e81471a5e2e4c7e88b59090a1b74390913d08662dca141c4dd1662262c2e685750d5907de1ec855482b7262c26e8b3103ee056c53441f78cf2281426e8b31053a30440bb86d90dae2e5c3668f6316e6463c0fb857317c60a0c5cd80f50b562e4c26786228cf31374598829d131619e45348a050482304436c86b11cce2e6c36b8f6308f61adc8468bdf17262e1c38c8b968cf3262c26e8b3102b73c7c36b8f6302b61204711415b89ba2cc40f6815b01da0a7478f86d90d6e2e4c0a382bf189a2e1a0adcf1f0dae3d8c36c86cd1c3e2f8c2d285ab02b616ec61886250aa6122433c46b7890a03d47b544df812e041489f44dd8d6e0c6435b879315f218b4128859f09ba162408344dd8d6e094426e862d0b3e15e45d98525172e2adc5cd84df0efe062c7fe8b9289bb1e4c57c82610d6e061c84c43258c5a00040c384dd0a920c923c9c98b03162e4c0ac8ab68f1f177c5da46b784f200044c58ab703162e4c0ac8af904c23e5c35b8d348e3311fc1c883e1007a44b20d4c4851c1e06a438c429b85363ff23c6c4c31a5e0002356ca0504820a8c0a386ac8f1329a4598857313161e2436c883d16e51e265028a69221e2cc230fc37d18850d1e1a3861e81b7036c135477d84c2067a114c26104511d1e8368e46868f0d641a38f1685e7008c3b882f28da3239c7d045918002010a1e9c43f07a50cae2f385908447130c11187fe84e3177c3be8270846b130429e85e7201636c404a82350656384215fd167211909de0c3816a806f00043c782af0f1e27543a38b450f1a2d0c29587890002224c1308f9702e609dc2cd82bf168e00dc72183be857f15ec2b886d084ef1e345a187890e8e0afc5a281c1234609dc5a3478f8f1227543a38b451516064c0d18e768f1b1e2400089d50e8e2d143c6818703462a2c7cb8193055e39da3c6c00115fe27543a38b45147a0a8c1208a8b039e2b34130878d1a3227540008aff147a09043c48747168a2a2c7218193185a39b23c6c74704c21e247cb818509f627545a28c1d15151e260008aff0e8e0afc4ea8b45151609f45a48043199e)) (q (ReplayFast.packedGroup 6 0x39e40098335004a39ec1fc802d06de335c03284fd088a3e6c0c78dbd08c600a2016cd93000a3a0401280131cfe12b42e08df0804b004c73f801d1cf2001474084ad1be200b40138e83079200941f98baa805b0cd403b806f076a0ec41d780351d0e39ec73e8e6d06c20d8c742855919ae393c32586510cae18f407982490cca3572014c2471cf900960138e83025e007473c8e7f0026009416e836106c60f247428cd7000e029c04b8217193236f40bd8bfd045e008a013c0051d02129473f401d800a3a0473f801d094a3a0a00ec01d1be20364002801d1be203346c98e7f19ae0b1c324902f0dc20cdc6de818f07e601ea00ece7f051a001673f8013087a037407080d31be2335c6c980051cf60d7c1b28e791d0a0b1c32486e109523a0c013801d1b79009e1e48195026a39f40f18496803b0b1c32480071cf6047c01780ab004a014c00e86770d363a0c1da802c803b009410b8e7709523a0c1e48c26800b03746f880d31b26047c0708cd7005e39fc0558013087a0cd41d8800507fe3a0c00e836b1d0a001c0148dbd00a600fc32c80451cda009c1b48d5c808b0094406802d9d0e1a4473b402781c2335c06e8df101a6364c08f8e7f0156004c21e800507fe3a0c00e836b005236f40298335017a3a1417883fd080211042128c29005a1c9432486e5205e2eb48568e21004e049401882db22fe308c27a825d0f161a348b989ea807f00fc66b40299d0a335c0098335032a04d473e8029007f41b472380491aba1564016d0ad0bfd00a600380250df60edc10b8097079a1dbc743401d81a6364c06e8df11cfe038466b800507fe3a0c1d880ab002610f46148e7900520b1c16b82e70c92192c817801d1b7a11640ca83a0803b00141fe8401005e014c05e8bad0c66097425f85b28027011c0508047003a39e4057804701a6364c009843f006e007473c83f3005a0b5c01f402d808e0fcc0708cd7003a39e401480a3008a192c37186490dc2109401882fb07ae0fb437f870b005a39ec5d08e7d00ce36f402d808706760ee467b40879cf60fcc2128c2b1d06100c60f81d10ba203942878c6680cf1b848178bad185e1794201402d808e038466b801d1cf200a405180450c921b8400983131d06021c222847f178a322c73e8195071a36f40118053017a054c0164013808e109400e8e79088603741f980e101a637c466b8d93014600a4058804500261924817818f00ce00040018b090d562592058c047003a39e4057c1eb1cfd004e01480a307e60114324864b205e1b8c3a4801305f9019e05882b6808f3a04023801d1cf2019c66b8353015e09d40128001166a048c130800312ca051c6f88bfd222102be057801d008e019c73c8e8119ae0d4c0188025000235948188b3516da357473b809d185a1fe47368fc709d609040fe852506ae277a057c01d1cf23a040338cd706a600046b286b4808f007473c8025008e2f3c73f82b100f712542228cd7058e192437088e91cfa0f145d581390939011e7418bcf1d02007473c8047094e37c2023c0d9019a335c6c9835307ee00da00ec07b008e3a0400e8e7b1cfe0cfc01b83f91b260334165407b808e03746f880d31b26038466b80a30886007473d8e7f02be0ec400283ff1d0601ec18382df010e39f422282c9178901ee22185471da60a5c31483cd06561d4a023c04701c2335c03d8e7e814303746f8407b808e0fcc00e8e7b00f637c400280a080f70374023c3f3003a39ec740806719ae02bc7cd8e7f095a37c4012807b008d02be27e8e7e803b00740578bb6803b0b745db801d00ba001c8db832d1cd23a1429e8001017e1fcc021821e815f0b743ee87a904d5026615880ea80f700045fe4067804a0ac2032c4fd00ca3e6c6f8818f025236f2023cdbd019a063c6c9403f9cf60b645d08e7c80170fe40058e46806b0ed41d98e8704563a0a012c0351d0600946f884a91cfd0096057826700fe0204041865b1aba02d466b8025017239b40ab809919da388471681fb0c96195c033403582ae04ac0778df1019600fc73c816319ae190c324864d021636f401a8e0d088a03f473b80bd008d00d60958e0d0212357407780af007e39e40b1803502ae335c32186490dc239fc03d844511d239f417287dc821700fc73c815701de058c66b86430c921b8473f807f05d60412084c03f1cf2055c077816319ae190c32486e11be239fc03f810b021236f473e810503c71114474403f807e335c0b1c16301c23a020b1c0ef0441032e08f8e77008f1f9c6c9403f81de00fc065804701d501961fc8004808f03bc6f880cb1b26047c01f802f015e39fc04c8db51cf60ec403280b31cda011c83682191cd205b40b180570fc239f20b1c03f01de37c46da8e7b00ca02cc736802f0196364c08f8e7f0762011c836812b1cee20346018e86808f00fc0578e7f04ce011a065c12b00fe032a077c07b010602043dd8e6d00fe196c6ae80b519ae055c723864b0cae02bc04080ef0d1e07b40f88e211cd2058c13081e2866f04a4175c44508c623a473e428d895a3a02095c3f3015e39fc73b812b1d02102c2078e7b1b26038466b84fd1f36063c1468dbc825739dc110814f1c8502c620583811cf502be0578e8102563574058822185d637c2095c34d1cf201ec041812b01020cdc6f887bb1cda088466b80af1d02055c73f8e4701de) (ReplayFast.packedGroup 6 0x19a4233802107aa16e42e183e10fd60a1c0b381610a4601a4697804303ea01ac0ad4069806210b40d780690ba617cc3ac87011e4e0fac24389e080d3056c4fa830d13bd017e02c80131b1a11fc00c90770106239c84088a10b2e149400e83090c5a18a4240805f093a1fac5f283e103c2059c0b08c59081a01a2035cc4920921d4465d8f63202a2e62034c04305e201ac182806916da3d2c59a8347208e277a034c1af03de02c202cc0131b1a11fc00c90770c5a390a00ccd8d0b26165c292801d05e2004c3168629072201a405c801909d2312401880b6803311fc645835d071a1f2c1ce83890722149417880db1f2e02ec07180431a3201640808019098e01aa02cc30908fe322c1ae8f9701a2106c1c687cb1a320e44021838905e236fc3fa816f0b72148c0ad806b060a442402c81af225501ae0188c49015500766c6801d0b2e149401882f1002611fc645862d0c5201a405e80bf06ba09940658389073a02bc3498a9701da04040a5806b09d2312405bc043015502be065839d071202f405f801d00d236342c98597002618b4314847f015e0d8437740af850e322c1ae852505e202dc23480ed020202bc035c26501b602ec04b80431a3207740fa901d02fe3124824806b0ce2242a05bc2650b72170c2328f030e9e2ea4291817f083e010c05b8f40819711fc6c68c8b017a0d7413280bf003a01a42cb80130c5a18a4305846720ee16e41f08083050e034c72180ca815f05cc27480ae819700843f58ba902c2032a069c3611981032e0bf841f1e3102f600e80691b1a165c009847f191618b4314805f0046213405e405f9b1a11fc009862d017241dc66880810b2618a40108cf905ba0bfc171854f00be3dca05ec47f0172182c83b808319a20f840188c8b0f96008c417814b017a1fac5d4816102fe132c0218532817b11fc7219076817311fc645839107120e346fd80e501a501a6009836f00d2035a00ecd8d0062004c23f8c8b0c5a18a400e9081074e0e441c680dd0ece3124183836d06c6032c05c806d03ea41243a8874b0e161cac05e80d781be3e5a065c47f1b1a322c0099081074e0e443b383890c5a032c20d8fdb01ae3e5a06ec47f1916039406e401d84c2004c6c686290c5a007406e847f00620bc43058a9701e6008489182e905fe1dc427d8c49031203a42068e571d263cfc69681ab04ea2db426580030aea32ec14140f388fe322c011884d08fe363464580130c5a007406e80e5152e31dc1cc907701df3c0436840e589260e441c68dfb0f96303a06ec47f1916334481888e707220e241c68dfb01a7046c3e58294803b004c6c6847f191618b405f801d17523b44080835d00421fac11982b4808f098468c401d817e11fc6c6862d014e011c63b801d0197098454b83990452167200ec0bf08fe0f84233837d18ee09846c68629189200c4009862d038208940b08a97004a010c1cc81f52092056c209801d093e2ffa05fc47f19160e440518865114207843348310808f363431480a7189200c417880130c5a02e403681f520921d443a587690de21c2c39587070db202f41f1804700da00a40db81b9057635b2014c02913a102f68248c4900620bc40b980471402299c7da8b2c808f1cec2718047171206c463040b99b1a0bc4009862d0c5200940b980af989200c405580bd015e02e420f84cb103102f685185f70eb21c9c05e8509123628cc18e8c6a817b0554270891f14b2293c2d384870a4d02e605780311f6a35c440e85d315e23f5c28440af931e1dcc2b98575011a2e02055c1f520920f1c0358fb5005100961308f9701b6038c01240a788fe322c3b340a388fe0e8c62d83ba80d72ccc5968fcf1f25017e2f585e90a9d006e0f2901b1b09004e6c6801b00be11fc64588e700d6228405180af015607440098383041e182c60a8261014e061c3518a970d221674855854e816f056c2bd8a0681632f5c4ef40af812a006c316877c8037017c23f8c8b11ce02ac05188a10c5a01ac23b860b182a075c0e982910412082c00d8023012e167467c8cad215608342928771085a110c018854f0dd614440d7804313be280450389f5059e27aa055c62f0b8e3994446405f8712028c02f80ab070604ec33140ab871a028c231805f01563eac01140ab8f46083a051c47f0bae028c23f846b08ce171c1f288b310124614055824d033d02ae23f846b08ce0f942eb80a681470e241c680a302020e0c053c80900460a3c0c0820e814709841c687a30531007e12b8aae800f334c0c280070f7e007c3d440a1849e0a4c78b83491a210276238908c810f052489480ad058101ee1ec850a80ef223439f406f83260012033d1b7013a1722032c3d517d5016e409822880b300dc3db8b3e8093150c1bc4047816e116a022c1a3000900fe26781b4806b0d7c35f4027897a15ec013402d854609046bc40299e72242a013c5730386096c367401d8af61462003c01d19621fe400e84f106da32c41b1852102d60ab402e8059000e084c41380d71ae9009633087f11c3100761568025236e0072012c02506021ea2012c2ad1b761a1400ec1870fe61e7415785e10b91004e6408494801715040dd40059cfe001474084ad1be2033400e8e79000a3a0400983351b26009402c805f000e357473e8e8506de0d8466b800b1cf500966c98e7f000a3a040138e83003a)))) (q (q (q (ReplayFast.packedGroup 6 0x3e5c07e86a2822f150c0a541118c523d0a07dc54d1e7901de0c9807584fa0112039c279008901c613d80330089015e2ef8bfa80ab3c8c26f40538d960002028c2a3018d013e15380c6807312242c086ba803711ec0a1848b0961003e00683eb07ba0f6c61a400d80a21f34028804f00721dec3ac86d900ee045c00d8f5d1c763f642bc800d00a642943e384a70829003601c8759022e3d7436280770aa2003c006807500e201cc2c28743207241c40cc80fb04dd014e08b80390eb23a5c3f64051822e006c01c875900a217642f985390a6a3d7403b8fd502221324027877b0db238ec88785790ed615ac405881b045a14fc8514051822e00e43ac815519ca20e2027c04f0036045c01c877b1fd21d6436c8bc9094e441a027c03900361b64796879a80731b3403b804f00a2015402b88510072014a02bc1530035014e02a871100a6015c22a88a880ab014402a805700a61c4422b81170272000c467413980ee013c01c83910f0a21140ec888d09a901560288277022d0146388807700a6015c09c84c3027605cc0a4845700a2205c25b88450462004c61d405180ae014c388845702e61b34358801b00a2015415181ff0482055a0a4c6b10036014402a8811054607fc12087de82731ac400d80510272052440882050fbd052609c87110d9a1ac400d805300ae014422b8149040a055e00d805300aa1f940098be30fa1052602b80530e22115c366801b00aa205c5f18013100504e638886cd0036014c02b8055115e115c467801317c6215a03bc11700360ae4021401b822e006c0a4807700da04e471c884080ef045c0018149003601dc08b909b0a4a052c0888fd50fd9052e3168cb68293052400d81171faa04447e383050295055608b8fd50222426c0a5835500d905260a4811700ae1f9434387de8297045c2e981170be63f54292806d024204420a4c18b00ed006e03b801b03161d64388811700a6015c00188cf08ae22ba00dc11702d6061413b800100a201543168de70a9240c4344806d003635a209dc16b022d01de3cf87d5022e013c0298057027221d40b58277030a05cc40382a708f604ec2b98881098634bc4338f5f0a721d64388845500ee21ba09dc1170b96014402a8ec08273000c08bc13b022e1eb40a58794822f04ec09c8117054a21bc0a5882a822f11ec09d813900a6015c028815510de115438b8683022d04ee0a4813b08fe30520aac1470d021a2a0a4c13911121f04345867d0e1e05540a488d682ab1f0409c88890d1619f48358155002621820aac1391112054e029805517c5052e029805708aa425c7fe414980a6015c22a413ba10e067209cc13900ae014c0c5810b11ae22ec22b87150f023f6442541398316042c24288d682170c9c085412f92ca2a546ad8b088233156408c80b6825727440a3890a825327442dd890a818f12e429580c6824b08b4113820e821709ec085411f89d219ba085c62b0c0e1534000410988521e5a00ec01d02b503f661e91a3040d03ce0c3826a81571a7c7a7403b8ae600ea01acfc7006a02aa077c9a5028e23da016c5df0059013666a804c81cb230c1df40dd9922178206bc5eb0495035630e84e681a70a8422e40cb89860b52013c29f004d02fe398877b09b2452a05ec5df10b502de05e80bf016e274c06580d2816f151c05b40d38002270c47e80b7016615c44ee86291b1a275c36a83751369032e13e80b6817f02dc13e89d311fa02fc05b83d3101e00da05fc001028e270a05ec001138623f405b814708f602f44d3872d21be121c2e68037116a02ca05ec8fd0002270c05e8037090e356c4d340bd887e02de00080b68177000c05940b793be174c4e188fd028e274c21a8fdd1abe12144da801313ad002630c8008816702cc54780b715a2004c4af83fb1ab502e613086290c62162c28340b78502048c3ba800116062a3c314829d13b22d4486d81cf0c8a08ec3c18ee7188d02ce0008b0281630a943dc40af8a760482055c5411d36448c11a40a782e606fa037c06f02b5028e13c800480d7068c03740698c560c9c80b405f89760f9a02cc57b10a6416471d403b83861662012c5731ae100862db8d42803b0d44584845f15ad00662ed8d78802f13142774013802e004c6c6847f191620b41c8838d004600643d481a4803318a4316804303ea20b41be82610062312482486f10db20eac818808100fe1df460781c101da00645fc82548033299c596842f0829005e02c80190026363423f8c8b0c52182c00e83912332028c05f81e11fb62e7c446803b22f241dc4738be50522420405982ff05e6069c6d9801713be000c4ec401d80b2006400e8d8d00620bc4009862d0c52017c01085c3099a0594034837d017201ac036802480d3004c23f907708ce353c077402180b2017c010830700320074178806880d731240fa904902b61d44035872f015501a61328d8d0c5231241848031002618b423f804303ea41243a8872f00d20df405c80a702b601ac055c41309ee0352053cd190086147428f85790b1e16e40cf8469038203b42b0825480d309940098d8d0c5a11fc473907701660204041859d033e0e640b390370a3e33445d7405f80321f84130847f1b1a004c3169077044a02040cf4059814e006602c8d8d0032239c009847f20ee42042c985970a4a0074184803105e218b4314805f017e) (ReplayFast.packedGroup 6 0x237a062c5d9000603fc29780c5120903fe00185d9008617cc5eb87570ec63d8c36f8f2d090a1cd44bd40c5854a054c0a38fbd22a21b6436d86d70cfe1b1c7b1862309f233cc137915504be0fdc0938485018a19b480f80ff0225054e1528dda827b17bc4c182a5028e45f46ec412f832601ca07dc2610532166c009810481df000401389d081cf08b48d240c3a16e126205dc261053203b483f40b7889e367a059c5cf090a039a00ec0b30eea0072059c0310176000458280c30166173405b80ef148203ec05d8a91003a15c45ab860901723054569847f12c205645a640fb817616ec4b040ef8b9a15d47da40c38022007205dc00101f602ec3bd901481771cdc05d80c3003a004405984b901de184c16180b70a5604bc2bd855f22a60704114412f92c60a9458340ef803a004405985cd017600c427986f10ae203ba091c52b00b103ee00e84f3017603be05b8077152502ee05d80c3003a18a400080b91b1a252453c81cd1575039e1ec873081770ae405b80c309e6007431480b90176064c5378d8d124e2a341ba8a888187007400880c3006213cc00e80b3016e014403b8a0c81870004279801d016e01dc53c40bb80ea007600e8591018602ec00e40db8ada0392061c01d0002030c53c80b7004214ec5828ccf1576004c58080cb97ba0052061c01d016e09dc010852521361d8c36f80c2804309dc00081210041030e88780ee803b000400e8b4f090a04ba01bc485208d007600e8a45000202dc5848a95048200b488785790db21b340098ad702461fbc44a81c122d62d6a004c009112d00760098123006e004c004832512ca2c240a38e2b003900de0c58b0900262b5c39e8037211a1dec36682ef152902b61328d4a815700541bd83df07d5007e00f8ab8807702ac2e78e9b02e6130429d82b91c56448c05689eb14a222f4823802d00761f74243857915c22d8c68c90ce81573f1c74d82f10a76061406180310155030e71584c11c62448c0568573104e29145b68a510fba0a6c04e8a6314b617ac44840ad91e61d9a055c0ab0a7638ac2dd892081570ae415186170dbe443c014402782b626cc0558009134202b44fd80131382009c0658a06815b0ae4095838b148502ae3fd889702b6268415c812b121626cc7968d5b23221b5c242857b1ec627ec39a8a0680d30904055910e8043004426980430ba605ac261868508a20c2c061806901b617d43b186df221e174c2fa87630dbe1d7c3508173015a03bc0508e93004206fa050c5f50ec61b7c3b087210086154407d80e7142a243400d80390322028207dc19314261b0448e40ef9e5a244a06dcb6d206632f48874069816e10e426580c30ba601a42bc859d09ca08ec0778e408187010c34282f1018602dc47d89cd08f610e42968feb0eb2005438084231a62271c38c89c881870044021868505e2030c53c8b051faa333c3ac8abb0e02004c5808015166a34c2061c53921361d6438880430986036c06185790eba15a4591837d1c1e005206dc53921361d64380843901b6010c34282f1124a11ec00a8c891a6229f438c8a7e81b705ac021845104d220a2061cb050a72199a056c52f0a722902050c43908f6051c41d84b51fa239042bb80ad0ffa04f2034c0b700d226bc29684390d9101a621c8f64806b090400c402186863a82008c0110a8e01a2008c035002218a42a3867b004203ec0618f7b234218e435e80a1016e09f43a040358a8e18a42d04021806a2e8a008c629001200840048010814b049c0ab405782b615ec87582c5172a02a44c64009830e1904004402f82de04aa004c02f0012084c0b6805701c603ca02bc009005e069429d8057042a066c109816d03821a5c11d85490a8e0c9413b80db07860abc0528e0b1c9a344c74581ab025502960ad85db166a3d2c6bc87ef21d5015e02b82150b2e301a02bc39b042a16545ea4009805e002410a9131226616542cb81c917a900be01780090ffe0e7c1ce876d17a900be2a48c75001200bc2cb887902cd00be29d802f173e083a017c547064a010c1e1853b02b60abc2a4852503da00bc212844301c633b44d989d11216281c4e088210af6056402b84811a7227ea017c043005e3d2c87d80590fc500be68981af1d9e3a2c790802f016e26cc4e8890b043602941e788210916054a0b7c15b03262a1c0a3893482cf13bc26284db1922008a0b1c43908662da20afc15f16fe058c464818704ee155c0ad827d01e5057e0b1815f1636059c2b88b85154a000c0ad816f01721e0c57289750dbe3c7a0b7c7351ffa2de20b3c15f163617342dd897482c7295c4ba89f1154a057c58d81471fa21b5c7b186d904820a8c5af8d7b0b9e229c3e287351709057e085815b16be10d45e4815f16fe05ac0c28001119217b40b18b85098601ec5bc89e71121058e0ad8b5f086a2f243ac815f16fe09dc52b85cb0f8a25d20afc00302b500564e28163161a12140af8b15002a373c588416382be2c5400a8b1100262af44e28ccf14f5057e00a8b11138a01dc53d40158eea00545878b150a76010c7188120802b000c58a400d801a00520abc00d0c7d04f6006813c82ab00348664153801a3fea092cdab0249052e2108cc88293261c0ac8af481ef062c07b414381fa0b3205fc25b0b9a177c1eb8487211a109c05f821082770abc721805a827337a41998de481fb)) (q (ReplayFast.packedGroup 6 0x1f4c1b9801c80af29f402a80570eea057a02bc9c7032613cc03a8055963e010c01080031632130c0018d2f1631014e0a7814d05520152028c47f00310086029859100a214940104053a1361d5c7b1805101ba1644261800100ae0064029807b0029014e028859101ba426c3ab8f6300ae0064261801d00a610e43b0872100f6121489e88fe80af05ac42a8c0080a7426c3b186df00a209dc0b585910ba617bc00081730986134c00e80af004206844218019221e10e484d87570d863d8c05081bd048a08fc029807b141d014e7ec8e3b1f5e0f04246848f04de097c0ab40518006000402185ef003a072c0218551018a24bc41f8a81153626b423e82a5213610dc5f887630dbe01440a2814117b63d9c15d910f0782087431d815480a303142e9892f01622a02026c48100ca0062022c01909861ae48db9123108a0584011403f809a039a019c2b30039006e17a801c8033006c13e801b008a227c00d80452006006c00c8a7f139201dc5914019803601140198de3168208ec2bc80191e0e2aaa00cc0330031006e00d8ff900a22c9c01f8b8f0b9a27ec022803300a6298c2ba8177018e1d2c0ad86a500ae07042b78aef03863aac5ca4057840208ec3168efe80a7006c0288b27007e2e3c02280530ae22e5408b832900e5014e00d8ff900662da402987b316f9014e00d88d9006600fc5c78ff9008a014459385cd0de209e40a5877b021e2e540298aef0c1a0984847901502b5014e00d88d9006600fc5c789811ff201140288b270b9a09e40a5810f155e1d443878281234e014c02b4051803627ec01f8b8f0b9a26040228033028e16ec2b88b9516d2203c15e8b7d0db61b5c1aa86c70e523d8c0ad85db155e0ca4711860519de09ba022c01d0036011401f8b8f00022c9c4c08b690866051c0524045803a0114219827d00a1011613e804500a3002c4f18a9900ee2d9a022c27d003a01143148c6d013a27b2022c27d00a224b4005808d0089014600e805104fa000423e8071011602943148c6d162e04e40058b22814b11f417a91510db21c041f8408b80e211f400e80510a6e09f4000803f006629fc1398aad0daa18a45398c6d220e2a8c38686dc80e3007402882f504fa00040a3862918da02ac37f8f6300024032028c001007e00cc4bd8b210116051c0008b21155209f400e8fbd22a2120436c870102120fb45bb83d50bd210fc20e80cd1c0500fe01f80419922002201fc01b0022298c4c089fb007200740008aaf164e00b4823910f1bee051c1e086d90db61b74363872116d2058c2e791290f8a0f445ca80af02b60ca486c858304de097c05240398a92349c6978e31060a448c2618d6711d6361a00dc0390006006c0208aa9007e2ba2020c16b01ba1064028401b8006010401c85cb1372266c4d589f704b61d543d089f9098634bc00d405180361642020c2770072000c5548ae913ee00fe062825b199e000472a8b8b16ee0c8c5b284350c8e321c24080c11b5d00e600185cb006600e4036803f12f62e3484d87590f8a297402080530d822c82020c03f007230643c3403f81fe00e60288001007e006e000801d00660084057852500362724481842b1355006e13b909b0ec61b7c00d892d14fe1a9c508401b82d605cc13b803300e2006c120842b1231006e019816b02e601c484d87610e421d7c35087590e0209dc4a78a3110da3fc4591823d048635c421c80390036064c0f981bf0082005405c83eb001e16b42d8815c8173426c3ab86c30ebe1ccc2e9833d0b5e140a038d09b0ec61b7c0de82bb223101463448705007f03145544033807e00cc03882a501722c8438280b9007e27dc5c68071054a2c845548051171e01b402c8b8b00020a9c3658a5c817301c415282a700a200cc0018a63164e000405c8f97192a001436583288173000c0288071054a09e4593407180a200fc079897a80a31dd4028810b12fa0a945914051821601c4019803f0c2a032c4a7897b00a214ac48c892d00b202e44bf40cb821601c4019803f054a049c590852b14fe016405c8b2480e3272415289028067236c06582a113722b040908aef00e200cc2868a728243032c150803f00062ba2065c8db007e253c4bd80cb01e7000c4c040cb920601c4019892d011b064c4be403f811a236c0658277030e03cc150894f007e2602079cac1007e2bba065c0cb12320a8451040cb853e0a9c49f408d811a03cc48c812112fe0a8c3c6894e811b03cc15382a514620004508812714c605ac64a813d01960a2429f8a4905e20234529413d9336028e0c980a2824f0a9c1528a310bde00cc09e80ca81e704841308277030e03cc111897f172a0a9413d8b248243049c0908153054a00441928b2682a704840a941278242049c065813d02a700444c0413d854e0a94531899b146201c40c98a10824f049c15382a514c600cc5184127923226041518033129d04862a880ff84c205ac13b81850c01032e52f82a712f900962a8806d053e0092062c0c50006032c59b40ad89a2078413280ad108a3a32065c0c50006010c2ec80cb165213241aa85870eba1754590909d0be5032e06280031396333c561801301962c82062c0c5008603fc0938d5b0086031407f81271e5a176436b90510a4a000c09e812109021b6c3ad8f5d084a370c36b8f6300061cd472d41278006260c26485d506aa) (ReplayFast.packedGroup 6 0x414058857501aa03ec006801902b204e4085c05d0d51042600080fb01be01bc0008105003a003400c801520ae37fc37f40418002003400c812b003a004c037853703ee04ba009c00101be01042b980d4801b000408285df002a004c0b481390c4a00345dc40fb8902052c2438c0500ad037e000812b003a01040b380d501be02c4082815f0bbe00542e7918f0c2e1da43bd86d30e1a015c31284810296313400980ed210a04e206fc147048201b46bd910f09461b6437885cf00850356090814701b90036000801d0866037c0068105054a44f40a38fe4801b10cc01885df1fb2208442d877b0f02051404d811d0e021c341f680d50b620f741ed82f704e2197c0c6800c81bf10cc018806d0162049c7ec90470ef6048438080d508ea0bd403740d5886600c41f840c5815604e46ad80c081131494178834a80fb0dc4044801c804f009c04d405d81f601740ed81d700fa082410380130032052401e806b1f2e037c320802301c601bc624857f0ae2007406980c505ea0fba062c06f00d614dc094407d80d6031400e81db007a0174004806f0b9a15c4094805d001201bc0e081db007a004c00c8485174a15e429b81f701aa18943bd87270e6e22dc33582f106fa01f206ac5df01fd034e00a85bb008503160ed828b038221cc0098019007a01bc06285250b3a15e42428ba4818b004c01e860d018a056c2a185a10b3a18742bc858d0e722e946ee82f102c6174469983a0818b15ec2ed8ddd038203ea035c00104a218b4035803d018a034c06a812d0ef10356035803d018a034c0a682d081a731940f340c580d600f466c8c6504a218b42cf808301a901ae192806f0c5a09442d085250d96167c27f877f00d6024c6f983cd018a0064811815a818b004c170406b8d960944316859f0aa2442c18c403d822e04240358019007a043c6ad816f007a043c6ad84810026313406280ed01a501ae085806b0b9e00f408785bb022d01ae3098445029e00f40878117028e042401e8fbd021d000e001806a80df000c03740ef800603ba00fc003003d00ee001803a805f000c017418b800614020c2c00308c1009e001802682ff000c87c412b800604aa094c0030251019e00180668053000c014415b8006056a015c003005505ee001864e82df000c0d8416d80060e3a0b5c0030ab905a600183c282cf000c0fa4163800643b20afc0031f9d057600182c482af000c824415580060b4a0a9c00302d1053e00190948297000c86e414980063fe20a2c003110905060018b62827f000c553413d80062b9a09cc003159104be0018b14824f000c48541218006248208bc0031319043e0018b328217000c5ba410980062ae2082c003150d03fe0018aa081e7000c3fb40e78006294206ec0031471032e0018826818b000c57d40c3800628a2060c00314ed02ee0018ae08173000c50c40b18006255a055c003128d02960018a5a8143000c4fa409d8006268204dc00313a101ee00189b280e3000c4bc406d800624d2029c00313d5010e0018970807b000c4c68003007a2bec0c5801902b22ae201ec0031572000c5ba8003070a00f40c5801911e602ec10382790136014a01ec003131a0004535804315f60a7c5ba83f50b9e00f4824806d1572177c10891a720be2e242bc8481087a346a036c003007a01bc1fa898d140e29ac027815a807b000c13c8a07007a01ac55c4043800623cc55c8043140e000c130860d04f2426403588bf0e9e20bc1f081048087000c5ba800317122ae41eb8427000604fc1fa88f3000209e4503806b1b8e20cc6979048802f0c0c00b402588324042010c0130da9000e0508021004a000c021852f00d9010e0108003008601b65588b6b014a0312021c0032136010c4978a9b0e3e2f7403a807080870084012812f0189008604e8003008617bc01080c317921d64388806d16aa0c3a036c03106fa0e4400c8e5b0725008602183550041010e050804300f601b40018031015625046b840ab80da00c40018d71014a1422021c07b0ee6010c052c18b17ba006203dc04304a218b4036909b0eae3d8c31a8d8d00310096012827700f600960018025002619d400c40258006029448280a504ee008401888f911ea00943448908814b000c05280a11375029600180a5086a02845e487590ec61c4436f80a91e3e00640c589ca814b000c4f280a1804209dc01c409d9c620082046c4810117301400c407b8072008203bc32f17424662039c467003101c600180c5150101be03780710032052455a407180e2062c596406f80e22cb4472860d22ae01cc1f08ab504c209e45009099192a20bc037406b80d6056a039d15700e22cb430688e5156a098413c8a01213234d464a8161000a008c0c9807680e3261c0388e1b1ab62ad2038c01305722bd40388b83085e0afa038caf500e6299c15c807080e72bd44c38f1f0db201cc41e8b6e80e70ae457a89871e3e1b5c7b186d90d9a0a9423f873d173201ec2d580730c4a207c5f1407b9eb20a142a980ed224e189a03bd08f02b501d60c5801880e72e6459683e9053a261c78f8c310db2154c62486f080e32cb45008241189201c40e2898680e32cb4500910f0dae3d8c36c86cd04821d145c181ed2092424c1f0917917d603b42408e3480a700040a582ff020a09845fa8f970532325c10583ab074a135c1c3805280cb))) (q (q (ReplayFast.packedGroup 6 0xae013801700de15d40158b6d01860084052800100e100ae0358059015601ac02c80bb004e057c060801700de006c14d81390ae200f401c808d1041009e00b806f0aea00ac01380a50ae200f40c580710c5a02e4807809d02b63274051407180de15d4090848701ba208405c402b804e01ac02c802b015600e602c813d0bba04e4308816b02fe051c42d402b804e005c03786110c2600ac0368071017e010a015c06b004e005c037802b007200546fb80fe807315c4308861317d202fc00f402b80d6430400b806f0ae200f4307814100ae04fc1ba825b00a2051402e919900c2056c08a84b901da00ac0a784810e61009e00b806f0ae200f401c806b00b20abc1aa815b0bb6049401380510116047418b807702560e0c2c581d50471009e01384850189009e0ad802704b603fc097806c804f005c03784b90ae200f40488027016603fa048c0b300a501de0a2808b1bde03e201cc01700de15c401e835502b6176c25c85750042030c01bc0b9013a009e12d860f0c26064c86d82710d8a1204225808a802f005c01c8001008200240108077015e018c0138037027202c40ac8104806f024488786d9006e1c4407f806d01520302048c0e701860dd4090407780820024309803d0ae6030c06e809d017203542ef825b007600d60968cf2802f005c01e8573006a00fe020800901ce029406a880e80730c1401c85491bf100d603580390001005e3448443085a005c01f86890aa2000402380af004e056c0cb80351d22064c01780b9027e007c0828caf181500d634480010986184c0b180a500aa04fc01a90470af212140a28568807f1a24221842d002e07a403b8001015e00fc01382af02b63a2c78c819302c604fa00bd1b70122005a031c10f00c5005e0c380170045024626184db03061712039c0ed022e008a00ec07302fa0074681407380e6342202ec051074d0166320810b012201746cf80ed007a02b402c806f0ae2173406886710f6e015a02cc0ad00ba367c076806f007a15c479185cd021e19c404d82610c1a20bc0ad80e900b20412056c0ad021e049c02e8261007a01bc791860d105e056c091806c815b010c3db80708123011c08080ed0122042c01e80d701b6038c0588485002a0f640869035015a1c543c0901502b641cc59a800d18a5038e152907f0085036e03682a50209035e320806f0b9a04040768031021600f42b8805d0d46070425d8bff01ae121438940d78b52112482f40d1808619c400a409180ba367c076810b230604c404881350af2042c01e805d1e46190403780310c1a1a8c0e081d71836035c31080ad80ae0a940384019821e006204bc4bb007901a60908f2d01b9011602881450741008613087f3012e008475581e104c5008604b80210f1a02b404b8021008a059c06881730072056c07780db00d2003459a8105181a12146ff871a80d3038c034803501fe3d2c2bc83d9090a051c30f8bd481c701b403480b081a3130c0228261196a3e5c3ff80d101c60c2c20d8d592306303a056c097004201143f98121090a013e027815701b9013e00084190709008604b8021021201bc0ad8031009e049c0638120809f025c0108c4900de056c056804f0bb609e406e80d5057a1b6436b867f1ec6044c811862501da01440a28481029d013e13090990aea00c40278128815b02b40c441579ab602e2084c27902cd025e01e82610fe600c430682ab02ce025c847887700de31240ab84bb0212011c0b68023099a05c40e08bb10af2433c2928f930036034a0b6c2ab008e18343f98261012e423c2f583230be213340114109807a18343f98261012e21dc03784bb02ae423c2f582ab02ce00c40b9814b1d120bc4292816f021e38a40848323087a0dda084c16d021105be130874f02de0d148c140978556059c3f9815b0332025c2a4841919a5025e0b3815b033203bc06d8167033200f42bd8059012d066601e80311892055c62e405f80be00f20a8c08302a20262078c62d01e105be1328fab02c2166c8c1414b80620f9a009c473090a0a740098f6b0b522f9a097c15906ea0412096c19302b5045e08b812d0295040602e8d9e81f30474095844681d3056c037852b00d6026a06dc15b01d205bc077407383223c22031c14500a2052c07c8072808b01142a491b700c6020406d812d0002008c0f0877c81b701145ea860900a21db204bc01102ce02e401a810480c709840318589025e2f52031c4c3007e46dc03180970202036a04bc10f053205840ef8023012e04b46ac814880c7043c8db87ff0d32018c3f081df012e040408e8148804f004401341958ea21c3c0d48e0f0bb60df48cc815a803b0d0400e4191868600720c7c34f003906361ad801c82fb0d2400e416f8a6200720b6c5370039058e186801c82bf10cc00e401988d200620a7c46b0031052e2368018829311bc00c414587220062097c395003104060808018825b0e5c00c412b8922006208ec4930031045e1f28018821f0f8400c410d884e043201fc03f08a101066488040821300c40b640a788f205f2033c4a10bc501063f9806680273f24229400d800204ac00e815f001a00f4009806f0a6e010425382f900290036000815f020a02c4095801d021201bc057815b005e14c407d800d00322cd400a8159027237fc34e86ff0e3634c44a684af069e029a084c1090002) (ReplayFast.packedGroup 5 0x6240b28fdb004207e40a9843d01e2039406c801306460c7c218910b0f623642009c06f00620024000800d00920de4032808902b5003e13c8009801e01640048c49002604e401881690156003475e4013801e0164004801302d2312400680310ea21c3c624800d01a602a43c7806c8027003c0048c4900de003406985cf001e00c40068013002a1bc43a8877b20d6005c7bb823b013e1544028801f067244140c08072802f041407d8fd8802b005400740138b9e003c018800d007a004c178801b002a1bc43a8877b20d6005c0828051211a42147ec805501da120400c40179eee08ec02883a106fa09fc76185790aca056a009c03d0b9e003c018800d002a1bc402f8f930d8a1b64009401580b205a2009c129035a06dc85c81050bbe4552007c167001a00c400780e70b9e1bc436c8068801f059c006800f00a6173c014400f802a003c018800d1f6a173c62480ff005a00ec0ae400f806200540b3800d001e039c02980130b461694624868901be02bc01a80fe8027014c0068fb4801f00c40b3800d0b9e00bc018800d02ce173c3a8870f02b6176c00780cb013a005c03784c3002600fc0d48062802f176c2e7874b0e56009c21d400f82b6176c018800d02ce173c37886d9002a005c037800f004f0bc45da8044801f00c40b380c70972005400683e702ea05e407985db0b9e1da438386f10ef61c7436c807b0c4a38ec03384890916160c043800e802f1a2407780df1fa100560b3800d01ba00542e7802700de00c43b48715002e3f1c0ad85db18be00f426181a90089005e2e781670ea241ac3b487070de21b1404d82f1060a057c0828d95002e008402a40278136005406e8167001a05dc0138139006e00f425d802b03860184018814b018e00e460d801b02b618743c84039807a2fe402f837d20d100de00a85cf013603740b3800d0062031c0ad802fa33213240ca8144804f059c013402b8976037404d8177002a003401381390386080c35986af0e461cbc6d6873b0ac6231c0ad82f100360df42bc882d1de9009e00a800d00421ef402b401782aa04e406e90db112a466c0ad8f8f0079004e0108121014a121c027400980820022006c03700d600ac00b806f0ae200f40068015008603fc0ac8d5b1bee12040458140801b00dc035802b004e005c03785710036057c01e86110026041407d800d0179004e01e802f003e01b407a8012805f1844309802f0e121e0c69883eb009a3f62017c25b0dbe191436991071f5e466c7c7802e806f00ac013801700de15c401e85750c22039c5b6801b007246640ad84b90bb601c425980a50bb600da038c25b017100e61be87030289)) (q (ReplayFast.packedGroup 4 0x262004c26104d6000409d80fc800f0e642cf400584fa000e006800f000e00140018053083e0052001c009000201ac28b826b13ce01bc12c80072182000c0098514800700340ad80030a5603fc09f80b902f6094a009c543038d0016004800100d6145c01287a9001e004c003800d000a014c00ac0a7014100160078007000a005c00a813e802f0024316863700d6145c0008003064210c200ac009001e31243168005028600c4035800d02a6416a002c0090c5a18dc0028c4900de001c860800100d6005407380a5017210141eb8487000609b43988543196e025a00ac06f000e00540ad80031b5a237409f4015800e0024316863700020c8408d8543000a3124009806b0a2e0094018800d020e040c18a81531d5600f407b80150386416c09e40159d62370475a8eb31d5a11340d9814919ce0d9c2034013801200040358517004a18b431b8007006206140c5841f00061ea42a18321189210c4083831502d63aac12d87a10079001e004806b0042000421e80130a921e7400340138012000421e806b004207e400990990a2a0c6c04780c9019a03c2009c009000201ac3168133004207e40a9843d0026024c0a680c9086203ac09b836300ea002403590111892003400a82370af2410a00ac00901ee0e92009c009000201ac31681330096) (q (ReplayFast.packedGroup 3 0x172006c00304fa0024003800d003a3bda006c00304fa001c006801d000609f40048cfe801b000c13e800902fa06347784009800609f4001800707a6000c130826b000e000402387f30012179c19890cb01060ac402d81188013183403c8ca92012146a003c00304c2183400080070bfa17ec135843f00123304294809502c2067a004c003000e17f407082610c1a09ac2fd811f0065001e001800704fa003a003c0030022000c130827d04d600043f9860d001a067c0b08e4b0046001c301811f05da18741d440078006098413e8001001a067c8d180090bce17e40a88006801f2f3c06780cd184202da006c0811172) (ReplayFast.packedGroup 2 0x609f400181110006002c002800119f6002400390cb001a3b52003c005001e33ea000c001000e0aba007ced703223b6a006c18f1db500265f78002800b0014158800317de334407080b50002001c1578e08800f00043f98261000e00240068c750562038403f876700fa303c8c1808519d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29986 : (runProg 6 (evenMask 217) (s29986,get4 s29986 0) p29986).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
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
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h31 h48 h63 h64 h74 h76 h84 h90 h91 h94 h102 h104 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u73 := (R u90 (R u76 (R u74 Z469 74) 76) 90)
  have u78 := (R u90 (R u76 (R u74 Z478 74) 76) 90)
  have u66 := (R u90 (R u76 (R u74 Z480 74) 76) 90)
  have u106 := (R u90 (R u76 (R u74 Z482 74) 76) 90)
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u112 := (R u48 Z2454 48)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s29986 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4197,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1098,(R Z5181 u84 84),Z1098,Z1098⟩,⟨Z2209,Z6304,Z2209,Z2209⟩,⟨(R Z3119 u122 122),(R (R Z7448 u28 28) u104 104),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u71 Z321 71),Z4455,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1447,(R Z5437 u91 91),Z1447,Z1447⟩,⟨Z2401,Z6672,Z2401,Z2401⟩,⟨Z3456,(R Z7593 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z641,(R (R Z4912 u78 78) u84 84),Z641,Z641⟩,⟨Z1741,Z5590,Z1741,Z1741⟩,⟨Z2635,(R Z6842 u28 28),Z2635,Z2635⟩,⟨Z3708,(R Z7757 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R u90 Z895 90),(R Z5034 u78 78),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R Z1894 u38 38),Z5803,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2842 63),Z7026,(R u63 Z2842 63),(R u63 Z2842 63)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4235,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1145 7),Z5227,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2240,Z6392,Z2240,Z2240⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7491 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z4500,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u62 Z1510 62),(R (R Z5471 u91 91) u106 106),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u48 Z2455 48),Z6758,(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3512,(R Z7625 u104 104),Z3512,Z3512⟩⟩,⟨⟨(R u7 Z714 7),(R Z4935 u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1797,Z5626,Z1797,Z1797⟩,⟨Z2664,Z6860,Z2664,Z2664⟩,⟨Z3762,(R (R Z7787 u31 31) u104 104),Z3762,Z3762⟩⟩,⟨⟨(R Z966 u84 84),(R Z5071 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z5968,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R u120 (R (R Z2930 u104 104) u118 118) 120),(R Z7253 u28 28),(R u120 (R (R Z2930 u104 104) u118 118) 120),(R u120 (R (R Z2930 u104 104) u118 118) 120)⟩,(R Z4072 u78 78)⟩⟩,⟨⟨⟨Z157,(R Z4347 u91 91),Z157,Z157⟩,⟨Z1193,Z5253,Z1193,Z1193⟩,⟨(R u76 Z2288 76),(R Z6476 u104 104),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3333,(R Z7524 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z493,Z4592,Z493,Z493⟩,⟨(R (R Z1632 u28 28) u64 64),Z5513,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u121 Z2535 121),Z6793,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3550,(R Z7673 u104 104),Z3550,Z3550⟩⟩,⟨⟨Z761,(R Z4973 u78 78),Z761,Z761⟩,⟨Z1824,Z5672,Z1824,Z1824⟩,⟨(R u120 Z2697 120),Z6880,(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3817,Z7829,Z3817,Z3817⟩⟩,⟨⟨Z1023,(R Z5113 u84 84),Z1023,Z1023⟩,⟨(R u7 Z1997 7),Z6049,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2960 121),(R Z7333 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4115 u78 78)⟩⟩,⟨⟨⟨Z247,Z4415,Z247,Z247⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5288,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2334,(R Z6560 u28 28),Z2334,Z2334⟩,⟨Z3384,Z7556,Z3384,Z3384⟩⟩,⟨⟨(R u76 (R u74 Z587 74) 76),Z4680,(R u76 (R u74 Z587 74) 76),(R u76 (R u74 Z587 74) 76)⟩,⟨(R u65 Z1694 65),(R Z5549 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2584,Z6815,Z2584,Z2584⟩,⟨Z3620,(R (R Z7739 u28 28) u31 31),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z843 65),(R Z4997 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1847,(R Z5757 u106 106),Z1847,Z1847⟩,⟨(R Z2743 u61 61),Z6965,(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3863⟩,⟨⟨Z1067,(R (R Z5148 u84 84) u106 106),Z1067,Z1067⟩,⟨(R u121 Z2121 121),(R Z6216 u104 104),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3032 57),Z7385,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4154 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4206,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1105,(R Z5208 u91 91),Z1105,Z1105⟩,⟨Z2217,Z6324,Z2217,Z2217⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R Z7456 u31 31) u104 104),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4463,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1472 u61 61),(R (R Z5444 u91 91) u106 106),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u63 (R u48 Z2409 48) 63),Z6704,(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,⟨Z3471,(R Z7599 u31 31),Z3471,Z3471⟩⟩,⟨⟨(R Z651 u73 73),(R (R Z4917 u78 78) u84 84),(R Z651 u73 73),(R Z651 u73 73)⟩,⟨Z1765,Z5596,Z1765,Z1765⟩,⟨Z2644,(R Z6846 u28 28),Z2644,Z2644⟩,⟨Z3715,(R (R Z7761 u28 28) u104 104),Z3715,Z3715⟩⟩,⟨⟨(R (R Z913 u66 66) u84 84),(R Z5047 u78 78),(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨(R u102 Z1899 102),Z5812,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u120 Z2854 120),(R Z7193 u31 31),(R u120 Z2854 120),(R u120 Z2854 120)⟩,(R (R Z4050 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4316 u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1163 71),Z5233,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2244,(R Z6409 u28 28),Z2244,Z2244⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7498,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4559 u106 106),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1581,(R Z5482 u91 91),Z1581,Z1581⟩,⟨(R u48 Z2463 48),(R Z6770 u31 31),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3522,Z7637,Z3522,Z3522⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4956 u78 78) u91 91) u106 106),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1808,Z5638,Z1808,Z1808⟩,⟨Z2669,Z6865,Z2669,Z2669⟩,⟨Z3778,(R Z7792 u31 31),Z3778,Z3778⟩⟩,⟨⟨Z971,(R (R (R Z5092 u84 84) u91 91) u106 106),Z971,Z971⟩,⟨(R (R u102 Z1975 102) u118 118),Z5984,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u57 Z2940 57),(R Z7262 u31 31),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4086 u78 78)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4362 u91 91),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1205 u56 56),(R Z5269 u106 106),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2306,(R Z6500 u31 31),Z2306,Z2306⟩,⟨Z3351,(R Z7530 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u76 Z526 76),Z4604,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1649,Z5519,Z1649,Z1649⟩,⟨(R u121 Z2544 121),Z6800,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3579,(R Z7695 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u48 Z778 48),(R Z4979 u78 78),(R u48 Z778 48),(R u48 Z778 48)⟩,⟨Z1828,Z5678,Z1828,Z1828⟩,⟨(R u120 Z2704 120),Z6920,(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3830,(R Z7846 u104 104),Z3830,Z3830⟩⟩,⟨⟨Z1044,(R Z5119 u84 84),Z1044,Z1044⟩,⟨(R u71 Z2021 71),(R Z6064 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u121 Z2964 121) u122 122),Z7347,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R Z271 u38 38),(R Z4432 u106 106),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u90 (R u74 Z1328 74) 90),Z5305,(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨Z2344,(R Z6580 u31 31),Z2344,Z2344⟩,⟨Z3390,(R Z7568 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u76 Z592 76),Z4695,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u65 Z1701 65),Z5560,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2602,(R Z6820 u31 31),Z2602,Z2602⟩,⟨Z3645,(R (R Z7743 u28 28) u104 104),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5013 u78 78) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1854,(R Z5766 u106 106),Z1854,Z1854⟩,⟨(R Z2766 u118 118),Z6980,(R Z2766 u118 118),(R Z2766 u118 118)⟩,Z3873⟩,⟨⟨Z1074,(R (R Z5153 u84 84) u106 106),Z1074,Z1074⟩,⟨Z2141,Z6236,Z2141,Z2141⟩,⟨(R u121 Z3047 121),Z7400,(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4165 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4215 u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5214 u91 91),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2223,Z6348,Z2223,Z2223⟩,⟨(R u62 Z3191 62),(R Z7474 u104 104),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z330 71),Z4478,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1490,(R Z5449 u91 91),Z1490,Z1490⟩,⟨Z2438,Z6725,Z2438,Z2438⟩,⟨Z3491,Z7614,Z3491,Z3491⟩⟩,⟨⟨(R Z674 u10 10),(R Z4924 u78 78),(R Z674 u10 10),(R Z674 u10 10)⟩,⟨Z1779,(R Z5612 u106 106),Z1779,Z1779⟩,⟨Z2648,(R (R Z6851 u31 31) u104 104),Z2648,Z2648⟩,⟨Z3735,(R Z7766 u28 28),Z3735,Z3735⟩⟩,⟨⟨Z924,(R Z5059 u84 84),Z924,Z924⟩,⟨(R u102 Z1905 102),Z5828,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2877 u127 127),Z7209,(R Z2877 u127 127),(R Z2877 u127 127)⟩,(R (R Z4061 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4324 u91 91),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1171 71),Z5239,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2250,(R Z6432 u104 104),Z2250,Z2250⟩,⟨Z3318,(R Z7503 u31 31),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z362 71),(R Z4568 u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z5494 u91 91),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R (R u48 Z2477 48) u64 64),Z6779,(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,⟨Z3528,(R Z7648 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4961 u78 78) u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1816,Z5645,Z1816,Z1816⟩,⟨Z2676,Z6870,Z2676,Z2676⟩,⟨Z3787,Z7801,Z3787,Z3787⟩⟩,⟨⟨Z977,(R (R Z5098 u84 84) u91 91),Z977,Z977⟩,⟨(R u7 Z1984 7),Z6004,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2947 57),(R Z7283 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4098 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4383 u106 106),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u120 Z1223 120),(R Z5275 u106 106),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2316 u61 61),Z6520,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3357,Z7546,Z3357,Z3357⟩⟩,⟨⟨(R u76 (R u74 Z575 74) 76),Z4628,(R u76 (R u74 Z575 74) 76),(R u76 (R u74 Z575 74) 76)⟩,⟨(R Z1656 u94 94),Z5526,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u121 Z2551 121),Z6805,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3595,Z7712,Z3595,Z3595⟩⟩,⟨⟨(R (R Z808 u78 78) u112 112),(R Z4985 u78 78),(R (R Z808 u78 78) u112 112),(R (R Z808 u78 78) u112 112)⟩,⟨Z1832,Z5693,Z1832,Z1832⟩,⟨Z2719,Z6933,Z2719,Z2719⟩,Z3840⟩,⟨⟨Z1049,(R Z5125 u84 84),Z1049,Z1049⟩,⟨(R u48 Z2048 48),Z6092,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3018,(R Z7359 u28 28),Z3018,Z3018⟩,(R Z4135 u84 84)⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4440,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R Z5421 u91 91) u106 106),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2348,(R Z6596 u31 31),Z2348,Z2348⟩,⟨Z3427,Z7582,Z3427,Z3427⟩⟩,⟨⟨Z605,Z4704,Z605,Z605⟩,⟨Z1712,Z5572,Z1712,Z1712⟩,⟨(R (R Z2612 u118 118) u122 122),Z6832,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,⟨Z3661,(R (R Z7749 u28 28) u104 104),Z3661,Z3661⟩⟩,⟨⟨Z859,(R (R Z5019 u78 78) u106 106),Z859,Z859⟩,⟨(R Z1865 u104 104),(R Z5779 u106 106),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u62 Z2777 62),(R Z6995 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3877⟩,⟨⟨Z1079,(R Z5160 u84 84),Z1079,Z1079⟩,⟨(R Z2162 u10 10),Z6248,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R Z3092 u64 64),(R Z7413 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩,(R Z4170 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4224,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1132 7),(R Z5220 u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2236,(R Z6368 u31 31),Z2236,Z2236⟩,⟨(R u126 Z3195 126),Z7484,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z334,Z4492,Z334,Z334⟩,⟨(R Z1498 u94 94),(R (R Z5465 u91 91) u106 106),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2450 u112 112) u127 127),Z6753,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3503,Z7620,Z3503,Z3503⟩⟩,⟨⟨(R Z678 u10 10),(R Z4929 u78 78),(R Z678 u10 10),(R Z678 u10 10)⟩,⟨Z1791,Z5619,Z1791,Z1791⟩,⟨Z2660,(R Z6855 u31 31),Z2660,Z2660⟩,⟨Z3756,(R Z7778 u31 31),Z3756,Z3756⟩⟩,⟨⟨Z940,(R Z5064 u84 84),Z940,Z940⟩,⟨Z1923,Z5858,Z1923,Z1923⟩,⟨(R u120 (R (R Z2925 u104 104) u118 118) 120),Z7232,(R u120 (R (R Z2925 u104 104) u118 118) 120),(R u120 (R (R Z2925 u104 104) u118 118) 120)⟩,(R Z4066 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4335 u91 91),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1177,Z5245,Z1177,Z1177⟩,⟨(R u48 Z2259 48),(R Z6460 u31 31),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3322,Z7515,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z368 71),(R Z4582 u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1606,(R Z5504 u91 91),Z1606,Z1606⟩,⟨(R u57 Z2509 57),Z6786,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3545,(R Z7659 u31 31),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z749 71),(R Z4967 u78 78),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1820,(R Z5666 u106 106),Z1820,Z1820⟩,⟨Z2686,(R Z6875 u104 104),Z2686,Z2686⟩,⟨Z3805,(R Z7823 u104 104),Z3805,Z3805⟩⟩,⟨⟨Z986,(R Z5107 u84 84),Z986,Z986⟩,⟨(R u7 Z1992 7),Z6028,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2956 121),(R Z7311 u31 31),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4104 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4400,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1235,Z5281,Z1235,Z1235⟩,⟨Z2325,(R (R Z6536 u28 28) u31 31),Z2325,Z2325⟩,⟨Z3375,Z7551,Z3375,Z3375⟩⟩,⟨⟨(R u76 (R u74 Z583 74) 76),Z4644,(R u76 (R u74 Z583 74) 76),(R u76 (R u74 Z583 74) 76)⟩,⟨(R u1 Z1666 1),(R Z5542 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2566,(R Z6809 u31 31),Z2566,Z2566⟩,⟨Z3615,(R (R Z7735 u28 28) u31 31),Z3615,Z3615⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4992 u78 78) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1836,Z5700,Z1836,Z1836⟩,⟨Z2729,Z6955,Z2729,Z2729⟩,Z3859⟩,⟨⟨Z1056,(R Z5132 u84 84),Z1056,Z1056⟩,⟨(R u57 Z2089 57),(R Z6196 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3022 57),Z7371,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4450,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5431 u91 91),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u62 (R u48 Z2360 48) 62),Z6644,(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,⟨Z3445,(R Z7589 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z618,(R (R Z4907 u78 78) u84 84),Z618,Z618⟩,⟨Z1732,Z5579,Z1732,Z1732⟩,⟨Z2620,Z6838,Z2620,Z2620⟩,⟨Z3689,(R Z7753 u28 28),Z3689,Z3689⟩⟩,⟨⟨Z883,(R Z5027 u78 78),Z883,Z883⟩,⟨(R Z1869 u104 104),Z5791,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2825,Z7010,Z2825,Z2825⟩,Z3881⟩,⟨⟨Z1086,(R Z5168 u84 84),Z1086,Z1086⟩,⟨Z2198,Z6268,Z2198,Z2198⟩,⟨Z3102,Z7438,Z3102,Z3102⟩,(R Z4182 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4199,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1101,(R Z5183 u84 84),Z1101,Z1101⟩,⟨Z2210,Z6308,Z2210,Z2210⟩,⟨(R Z3120 u122 122),(R Z7449 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u71 Z322 71),Z4456,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z5438 u91 91),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u48 Z2402 48),(R Z6680 u104 104),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3458,(R Z7594 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R (R Z646 u73 73) u78 78),(R (R Z4913 u78 78) u84 84),(R (R Z646 u73 73) u78 78),(R (R Z646 u73 73) u78 78)⟩,⟨(R u102 Z1744 102),Z5592,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2637,(R (R Z6843 u28 28) u104 104),Z2637,Z2637⟩,⟨Z3710,(R Z7758 u28 28),Z3710,Z3710⟩⟩,⟨⟨Z897,(R Z5042 u78 78),Z897,Z897⟩,⟨(R Z1895 u38 38),Z5805,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u63 Z2843 63),(R Z7179 u31 31),(R u63 Z2843 63),(R u63 Z2843 63)⟩,Z3886⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z4236,(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨(R u7 Z1148 7),Z5229,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2241,Z6396,Z2241,Z2241⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z7494,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),Z4506,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u62 Z1515 62),(R Z5473 u91 91),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u48 Z2458 48),Z6763,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3517,Z7632,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4952 u78 78) u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1799,Z5627,Z1799,Z1799⟩,⟨Z2665,Z6861,Z2665,Z2665⟩,⟨Z3763,(R (R Z7788 u31 31) u104 104),Z3763,Z3763⟩⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R (R Z5088 u84 84) u91 91),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R (R u102 Z1972 102) u104 104),Z5972,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u57 Z2933 57),(R Z7254 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R Z4074 u78 78)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4348 u91 91),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1194,Z5254,Z1194,Z1194⟩,⟨(R (R Z2289 u106 106) u112 112),Z6484,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3337,(R Z7525 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R Z514 u12 12),Z4598,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1637,Z5515,Z1637,Z1637⟩,⟨(R u121 Z2538 121),Z6795,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3572,Z7674,Z3572,Z3572⟩⟩,⟨⟨(R u48 Z762 48),(R Z4974 u78 78),(R u48 Z762 48),(R u48 Z762 48)⟩,⟨Z1825,Z5674,Z1825,Z1825⟩,⟨(R u120 Z2698 120),Z6881,(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3821,Z7830,Z3821,Z3821⟩⟩,⟨⟨Z1032,(R Z5115 u84 84),Z1032,Z1032⟩,⟨(R u71 Z2016 71),Z6052,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2961 121),(R Z7334 u31 31),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4116 u78 78)⟩⟩,⟨⟨⟨Z268,Z4416,Z268,Z268⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5290,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2336,(R Z6568 u28 28),Z2336,Z2336⟩,⟨Z3385,(R Z7557 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u76 (R u74 Z588 74) 76),Z4686,(R u76 (R u74 Z588 74) 76),(R u76 (R u74 Z588 74) 76)⟩,⟨(R u65 Z1695 65),Z5553,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2585,Z6816,Z2585,Z2585⟩,⟨Z3633,(R (R Z7740 u28 28) u31 31),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z845 65),(R Z4998 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1848,(R Z5759 u106 106),Z1848,Z1848⟩,⟨(R Z2744 u61 61),Z6967,(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3864⟩,⟨⟨Z1070,(R (R Z5149 u84 84) u106 106),Z1070,Z1070⟩,⟨(R u121 Z2123 121),Z6224,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3033 57),Z7386,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4156 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4207,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1108,(R Z5209 u91 91),Z1108,Z1108⟩,⟨Z2220,Z6328,Z2220,Z2220⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7457 u31 31),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4464,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1484,(R Z5445 u91 91),Z1484,Z1484⟩,⟨(R u63 (R u48 Z2411 48) 63),Z6708,(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,⟨Z3472,(R Z7601 u31 31),Z3472,Z3472⟩⟩,⟨⟨Z654,(R (R Z4919 u78 78) u84 84),Z654,Z654⟩,⟨Z1771,(R Z5608 u106 106),Z1771,Z1771⟩,⟨Z2645,(R Z6847 u28 28),Z2645,Z2645⟩,⟨Z3716,(R (R Z7762 u28 28) u104 104),Z3716,Z3716⟩⟩,⟨⟨Z917,(R Z5049 u78 78),Z917,Z917⟩,⟨(R u102 Z1900 102),Z5823,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u120 Z2855 120),Z7195,(R u120 Z2855 120),(R u120 Z2855 120)⟩,(R (R Z4052 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4319 u91 91),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1165 71),Z5235,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2245,(R Z6412 u28 28),Z2245,Z2245⟩,⟨(R u126 Z3303 126),Z7499,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4560 u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1582,(R Z5483 u91 91),Z1582,Z1582⟩,⟨(R u48 Z2467 48),Z6772,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3524,Z7639,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4957 u78 78) u91 91),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1813,Z5639,Z1813,Z1813⟩,⟨Z2670,Z6866,Z2670,Z2670⟩,⟨Z3780,(R Z7793 u31 31),Z3780,Z3780⟩⟩,⟨⟨Z973,(R (R Z5094 u84 84) u91 91),Z973,Z973⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),Z5988,(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R u57 Z2941 57),(R Z7273 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4088 u78 78)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4363 u91 91),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z1207 u56 56),(R Z5271 u106 106),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2308,Z6508,Z2308,Z2308⟩,⟨Z3352,(R Z7533 u31 31),Z3352,Z3352⟩⟩,⟨⟨(R (R Z545 u73 73) u91 91),Z4614,(R (R Z545 u73 73) u91 91),(R (R Z545 u73 73) u91 91)⟩,⟨(R Z1653 u94 94),(R Z5522 u106 106),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u121 Z2547 121),Z6802,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3589,(R Z7696 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4981 u78 78) u106 106),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1829,Z5681,Z1829,Z1829⟩,⟨Z2706,(R Z6922 u28 28),Z2706,Z2706⟩,⟨Z3833,Z7849,Z3833,Z3833⟩⟩,⟨⟨Z1046,(R Z5121 u84 84),Z1046,Z1046⟩,⟨(R u71 Z2022 71),(R Z6068 u31 31),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7353 u28 28) u31 31),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4130 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u102 Z289 102),Z4434,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5308,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2345,(R (R Z6584 u31 31) u104 104),Z2345,Z2345⟩,⟨Z3422,Z7572,Z3422,Z3422⟩⟩,⟨⟨(R u76 Z597 76),Z4696,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u65 Z1703 65),Z5561,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2607 u118 118) u122 122),Z6823,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3647,(R Z7744 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5015 u78 78) u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1858,(R Z5774 u106 106),Z1858,Z1858⟩,⟨(R Z2767 u118 118),Z6986,(R Z2767 u118 118),(R Z2767 u118 118)⟩,Z3874⟩,⟨⟨Z1075,(R (R Z5155 u84 84) u106 106),Z1075,Z1075⟩,⟨Z2157,Z6240,Z2157,Z2157⟩,⟨(R u121 Z3058 121),(R Z7401 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4166 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4216 u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5216 u91 91),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2224,Z6356,Z2224,Z2224⟩,⟨(R u62 Z3192 62),Z7477,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u71 Z331 71),Z4480,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1495 u94 94),(R Z5450 u91 91),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2440,Z6730,Z2440,Z2440⟩,⟨Z3498,Z7616,Z3498,Z3498⟩⟩,⟨⟨(R Z675 u10 10),(R Z4925 u78 78),(R Z675 u10 10),(R Z675 u10 10)⟩,⟨Z1787,(R Z5613 u106 106),Z1787,Z1787⟩,⟨Z2651,(R Z6852 u31 31),Z2651,Z2651⟩,⟨Z3737,(R Z7767 u28 28),Z3737,Z3737⟩⟩,⟨⟨Z926,(R Z5060 u84 84),Z926,Z926⟩,⟨Z1909,Z5830,Z1909,Z1909⟩,⟨(R u120 Z2909 120),(R Z7217 u28 28),(R u120 Z2909 120),(R u120 Z2909 120)⟩,(R (R Z4062 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4330 u91 91) u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1172 71),Z5241,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u48 Z2253 48),Z6440,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3319,Z7506,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z363 71),(R Z4570 u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1603 u127 127),(R Z5495 u91 91),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R u48 Z2479 48) u64 64),Z6780,(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,⟨Z3530,(R Z7649 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4962 u78 78) u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1817,Z5648,Z1817,Z1817⟩,⟨Z2680,Z6871,Z2680,Z2680⟩,⟨Z3789,(R Z7808 u104 104),Z3789,Z3789⟩⟩,⟨⟨Z980,(R (R Z5100 u84 84) u91 91),Z980,Z980⟩,⟨(R u7 Z1986 7),Z6008,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7298 u31 31),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R Z4100 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4384 u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u120 Z1224 120),Z5277,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2318 u61 61),Z6524,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3359,(R Z7547 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u76 (R u74 Z576 74) 76),Z4631,(R u76 (R u74 Z576 74) 76),(R u76 (R u74 Z576 74) 76)⟩,⟨(R Z1658 u94 94),Z5527,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2560,Z6806,Z2560,Z2560⟩,⟨Z3596,(R Z7718 u104 104),Z3596,Z3596⟩⟩,⟨⟨Z811,(R Z4986 u78 78),Z811,Z811⟩,⟨Z1833,Z5694,Z1833,Z1833⟩,⟨Z2723,Z6940,Z2723,Z2723⟩,Z3841⟩,⟨⟨Z1051,(R (R Z5128 u84 84) u106 106),Z1051,Z1051⟩,⟨(R (R Z2053 u38 38) u56 56),Z6176,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7364 u31 31),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R Z4136 u84 84)⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4446,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5423 u91 91),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u62 (R u48 Z2351 48) 62),(R Z6600 u31 31),(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,⟨Z3428,Z7584,Z3428,Z3428⟩⟩,⟨⟨Z606,Z4716,Z606,Z606⟩,⟨Z1720,Z5573,Z1720,Z1720⟩,⟨Z2613,Z6833,Z2613,Z2613⟩,⟨Z3663,(R Z7750 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z864,(R Z5023 u78 78),Z864,Z864⟩,⟨(R Z1866 u104 104),(R Z5781 u106 106),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u62 Z2781 62),(R Z6997 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3878⟩,⟨⟨Z1080,(R Z5161 u84 84),Z1080,Z1080⟩,⟨Z2189,Z6252,Z2189,Z2189⟩,⟨(R (R Z3093 u28 28) u64 64),Z7417,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R Z4172 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4231,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1135 7),Z5222,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2237,Z6372,Z2237,Z2237⟩,⟨(R u126 Z3198 126),Z7486,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4494,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1499,(R (R Z5467 u91 91) u106 106),Z1499,Z1499⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z6754 u28 28),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3505,Z7621,Z3505,Z3505⟩⟩,⟨⟨Z705,(R Z4931 u78 78),Z705,Z705⟩,⟨Z1793,Z5620,Z1793,Z1793⟩,⟨Z2661,Z6856,Z2661,Z2661⟩,⟨Z3758,(R Z7780 u31 31),Z3758,Z3758⟩⟩,⟨⟨Z941,(R Z5065 u84 84),Z941,Z941⟩,⟨(R u102 Z1955 102),Z5864,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u120 (R Z2926 u118 118) 120),Z7242,(R u120 (R Z2926 u118 118) 120),(R u120 (R Z2926 u118 118) 120)⟩,(R Z4067 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4336 u91 91),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1182,(R Z5248 u106 106),Z1182,Z1182⟩,⟨Z2276,Z6464,Z2276,Z2276⟩,⟨Z3323,Z7516,Z3323,Z3323⟩⟩,⟨⟨(R Z386 u104 104),(R Z4583 u106 106),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),Z5509,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R u57 Z2512 57),Z6787,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3546,Z7667,Z3546,Z3546⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4969 u78 78) u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1821,(R Z5667 u106 106),Z1821,Z1821⟩,⟨(R u120 Z2693 120),(R Z6876 u104 104),(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3806,(R Z7825 u104 104),Z3806,Z3806⟩⟩,⟨⟨Z989,(R Z5109 u84 84),Z989,Z989⟩,⟨(R u7 Z1993 7),Z6036,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2957 121),Z7314,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4106 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4403,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1248 57),Z5283,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2326,(R Z6544 u28 28),Z2326,Z2326⟩,⟨Z3378,(R Z7552 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u76 (R u74 Z584 74) 76),Z4674,(R u76 (R u74 Z584 74) 76),(R u76 (R u74 Z584 74) 76)⟩,⟨(R u1 Z1672 1),(R Z5545 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2572,Z6811,Z2572,Z2572⟩,⟨Z3616,(R (R (R Z7736 u28 28) u31 31) u104 104),Z3616,Z3616⟩⟩,⟨⟨(R u1 Z828 1),(R Z4993 u78 78),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1837,Z5703,Z1837,Z1837⟩,⟨Z2735,Z6960,Z2735,Z2735⟩,Z3860⟩,⟨⟨Z1058,(R Z5133 u84 84),Z1058,Z1058⟩,⟨(R u57 Z2091 57),(R Z6200 u31 31),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7377,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R Z4144 u84 84)⟩⟩,⟨⟨⟨(R u71 Z318 71),Z4451,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u90 Z1433 90),(R (R Z5433 u91 91) u106 106),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u62 (R u48 Z2364 48) 62),Z6648,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,⟨Z3446,(R Z7590 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z620,(R (R Z4908 u78 78) u84 84),Z620,Z620⟩,⟨(R Z1734 u38 38),Z5582,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2623,(R (R Z6839 u28 28) u31 31),Z2623,Z2623⟩,⟨Z3691,(R (R Z7754 u28 28) u104 104),Z3691,Z3691⟩⟩,⟨⟨(R Z885 u26 26),(R Z5030 u78 78),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1870 u104 104),Z5792,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u63 Z2836 63),Z7016,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z3882⟩,⟨⟨Z1088,(R Z5170 u84 84),Z1088,Z1088⟩,⟨Z2202,Z6272,Z2202,Z2202⟩,⟨Z3105,(R (R Z7444 u28 28) u31 31),Z3105,Z3105⟩,(R Z4184 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4200,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1102,(R Z5185 u84 84),Z1102,Z1102⟩,⟨Z2212,(R Z6312 u28 28),Z2212,Z2212⟩,⟨(R Z3121 u122 122),(R Z7451 u28 28),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u71 Z324 71),Z4461,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z5439 u91 91),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u63 (R u48 Z2404 48) 63),(R Z6684 u104 104),(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,⟨Z3469,(R Z7595 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R (R Z647 u73 73) u78 78),(R (R Z4915 u78 78) u84 84),(R (R Z647 u73 73) u78 78),(R (R Z647 u73 73) u78 78)⟩,⟨(R u102 Z1750 102),Z5593,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2640,(R Z6844 u28 28),Z2640,Z2640⟩,⟨Z3712,(R (R Z7759 u28 28) u104 104),Z3712,Z3712⟩⟩,⟨⟨(R u90 Z899 90),(R Z5043 u78 78),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1897,Z5807,Z1897,Z1897⟩,⟨(R Z2848 u56 56),Z7182,(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3927⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4240,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1158 71),Z5230,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2242,Z6400,Z2242,Z2242⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),Z7495,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4554 u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u62 Z1516 62),(R Z5476 u91 91),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u48 Z2459 48),Z6766,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3519,(R Z7633 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4953 u78 78) u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1803,Z5628,Z1803,Z1803⟩,⟨Z2666,Z6863,Z2666,Z2666⟩,⟨Z3775,(R (R Z7789 u31 31) u104 104),Z3775,Z3775⟩⟩,⟨⟨(R (R Z968 u84 84) u91 91),(R (R Z5089 u84 84) u91 91),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z5976,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u57 Z2937 57),(R Z7255 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩,(R (R Z4082 u78 78) u106 106)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4352 u91 91),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1199,Z5256,Z1199,Z1199⟩,⟨Z2295,Z6488,Z2295,Z2295⟩,⟨Z3339,(R (R Z7526 u28 28) u104 104),Z3339,Z3339⟩⟩,⟨⟨(R Z515 u12 12),Z4602,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1640,Z5516,Z1640,Z1640⟩,⟨(R u121 Z2541 121),(R Z6796 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3574,(R Z7691 u28 28),Z3574,Z3574⟩⟩,⟨⟨Z772,(R Z4975 u78 78),Z772,Z772⟩,⟨Z1826,Z5675,Z1826,Z1826⟩,⟨Z2700,Z6883,Z2700,Z2700⟩,⟨Z3823,(R Z7844 u104 104),Z3823,Z3823⟩⟩,⟨⟨Z1038,(R (R Z5117 u84 84) u106 106),Z1038,Z1038⟩,⟨(R u71 Z2018 71),Z6056,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2962 121),Z7337,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4122 u84 84)⟩⟩,⟨⟨⟨(R Z269 u38 38),Z4422,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u121 Z1279 121),Z5299,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2339,(R Z6572 u31 31),Z2339,Z2339⟩,⟨Z3386,(R Z7560 u104 104),Z3386,Z3386⟩⟩,⟨⟨(R u76 Z589 76),Z4688,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u65 Z1698 65),Z5554,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2586,Z6817,Z2586,Z2586⟩,⟨Z3642,(R Z7741 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z847 65),(R Z5000 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1852,(R Z5762 u106 106),Z1852,Z1852⟩,⟨Z2758,Z6976,Z2758,Z2758⟩,Z3866⟩,⟨⟨Z1072,(R (R Z5151 u84 84) u106 106),Z1072,Z1072⟩,⟨(R u121 Z2126 121),Z6228,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3034 57),Z7387,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4159 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4208,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1114,(R Z5210 u91 91),Z1114,Z1114⟩,⟨Z2221,(R Z6332 u104 104),Z2221,Z2221⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7458 u31 31),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4474 u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1485,(R Z5446 u91 91),Z1485,Z1485⟩,⟨(R u63 Z2413 63),(R Z6721 u28 28),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3479,Z7606,Z3479,Z3479⟩⟩,⟨⟨Z655,(R (R Z4922 u78 78) u91 91),Z655,Z655⟩,⟨Z1773,(R Z5609 u106 106),Z1773,Z1773⟩,⟨Z2646,(R Z6849 u31 31),Z2646,Z2646⟩,⟨Z3722,(R Z7763 u28 28),Z3722,Z3722⟩⟩,⟨⟨Z919,(R Z5052 u78 78),Z919,Z919⟩,⟨(R u102 Z1902 102),Z5824,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u120 Z2857 120),Z7196,(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R Z4054 u78 78)⟩⟩,⟨⟨⟨Z88,(R Z4320 u91 91),Z88,Z88⟩,⟨(R u71 Z1167 71),(R Z5237 u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u48 Z2247 48),(R Z6416 u31 31),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7500,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4566 u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1600 u91 91),(R Z5484 u91 91),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u48 Z2472 48),Z6773,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3525,(R Z7646 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4958 u78 78) u91 91),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1814,Z5641,Z1814,Z1814⟩,⟨Z2674,Z6867,Z2674,Z2674⟩,⟨Z3782,(R Z7798 u104 104),Z3782,Z3782⟩⟩,⟨⟨Z974,(R (R Z5096 u84 84) u91 91),Z974,Z974⟩,⟨Z1977,(R Z5992 u28 28),Z1977,Z1977⟩,⟨(R u57 Z2945 57),Z7274,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4091 u78 78)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R Z4364 u91 91),(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨(R u120 Z1212 120),(R Z5272 u106 106),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2310,Z6512,Z2310,Z2310⟩,⟨Z3353,(R Z7535 u31 31),Z3353,Z3353⟩⟩,⟨⟨(R u76 (R u74 Z573 74) 76),Z4616,(R u76 (R u74 Z573 74) 76),(R u76 (R u74 Z573 74) 76)⟩,⟨(R Z1654 u94 94),Z5523,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u121 Z2548 121),Z6803,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3591,(R Z7699 u31 31),Z3591,Z3591⟩⟩,⟨⟨(R u76 Z790 76),(R Z4982 u78 78),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1830,Z5682,Z1830,Z1830⟩,⟨(R u120 Z2709 120),(R Z6923 u31 31),(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3835⟩,⟨⟨Z1047,(R Z5122 u84 84),Z1047,Z1047⟩,⟨(R u71 Z2023 71),Z6076,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7355 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4131 u84 84) u91 91)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u78 78),Z4437,(R (R Z294 u66 66) u78 78),(R (R Z294 u66 66) u78 78)⟩,⟨Z1355,(R Z5418 u91 91),Z1355,Z1355⟩,⟨Z2346,(R Z6588 u31 31),Z2346,Z2346⟩,⟨Z3424,(R Z7578 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z599,Z4702,Z599,Z599⟩,⟨(R u65 Z1704 65),Z5562,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z6829 u28 28),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3649,(R Z7746 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5016 u78 78) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1859,(R Z5775 u106 106),Z1859,Z1859⟩,⟨(R Z2769 u118 118),Z6988,(R Z2769 u118 118),(R Z2769 u118 118)⟩,Z3875⟩,⟨⟨Z1076,(R Z5157 u84 84),Z1076,Z1076⟩,⟨(R Z2159 u10 10),Z6244,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R (R Z3069 u91 91) u127 127),Z7405,(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩,(R Z4167 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4218,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5217 u91 91),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2232,Z6360,Z2232,Z2232⟩,⟨(R u62 Z3193 62),Z7478,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u71 Z332 71),Z4484,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1496 u94 94),(R Z5452 u91 91),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2448 u112 112) u127 127),Z6750,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,⟨Z3500,(R Z7618 u104 104),Z3500,Z3500⟩⟩,⟨⟨Z676,(R (R Z4927 u78 78) u106 106),Z676,Z676⟩,⟨Z1788,(R Z5615 u106 106),Z1788,Z1788⟩,⟨Z2656,(R Z6853 u31 31),Z2656,Z2656⟩,⟨Z3739,(R Z7776 u31 31),Z3739,Z3739⟩⟩,⟨⟨Z935,(R Z5061 u84 84),Z935,Z935⟩,⟨Z1911,Z5833,Z1911,Z1911⟩,⟨(R u120 Z2911 120),Z7221,(R u120 Z2911 120),(R u120 Z2911 120)⟩,(R (R Z4063 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4332 u91 91) u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1174 71),Z5242,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u48 Z2254 48),Z6452,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3320,Z7508,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z365 71),(R Z4571 u106 106),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5497 u91 91),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R (R u48 Z2480 48) u64 64),Z6782,(R (R u48 Z2480 48) u64 64),(R (R u48 Z2480 48) u64 64)⟩,⟨Z3531,(R Z7650 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4964 u78 78) u91 91),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1818,(R Z5663 u106 106),Z1818,Z1818⟩,⟨Z2681,Z6873,Z2681,Z2681⟩,⟨Z3801,(R Z7810 u104 104),Z3801,Z3801⟩⟩,⟨⟨Z982,(R Z5103 u84 84),Z982,Z982⟩,⟨(R u7 Z1987 7),(R Z6012 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2954 121),Z7301,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4102 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4388,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u120 Z1228 120),Z5279,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2319 u61 61),Z6528,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3372,Z7548,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z577 76),Z4636,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1659,Z5528,Z1659,Z1659⟩,⟨Z2561,Z6807,Z2561,Z2561⟩,⟨Z3613,(R (R Z7733 u28 28) u31 31),Z3613,Z3613⟩⟩,⟨⟨(R u1 Z814 1),(R Z4987 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1834,Z5696,Z1834,Z1834⟩,⟨Z2725,(R Z6949 u28 28),Z2725,Z2725⟩,Z3854⟩,⟨⟨Z1053,(R Z5129 u84 84),Z1053,Z1053⟩,⟨Z2083,Z6180,Z2083,Z2083⟩,⟨(R u57 Z3020 57),(R Z7366 u31 31),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4139 u84 84)⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4447,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1365 u28 28),(R Z5426 u91 91),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 Z2354 62),Z6632,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3441,Z7586,Z3441,Z3441⟩⟩,⟨⟨Z609,(R (R Z4904 u78 78) u84 84),Z609,Z609⟩,⟨Z1726,Z5575,Z1726,Z1726⟩,⟨Z2616,Z6835,Z2616,Z2616⟩,⟨Z3665,(R Z7751 u28 28),Z3665,Z3665⟩⟩,⟨⟨Z871,(R Z5024 u78 78),Z871,Z871⟩,⟨(R Z1867 u104 104),(R Z5784 u106 106),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u62 Z2790 62),(R Z6999 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3879⟩,⟨⟨Z1082,(R Z5163 u84 84),Z1082,Z1082⟩,⟨Z2194,(R Z6256 u28 28),Z2194,Z2194⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7418 u104 104),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R Z4176 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4232,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1139 7),Z5223,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2238,Z6376,Z2238,Z2238⟩,⟨(R u126 Z3202 126),Z7489,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4495,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u62 Z1504 62),(R (R Z5468 u91 91) u106 106),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R (R Z2452 u112 112) u127 127),(R Z6755 u31 31),(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3508,Z7622,Z3508,Z3508⟩⟩,⟨⟨(R u7 Z707 7),(R Z4932 u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1794,Z5621,Z1794,Z1794⟩,⟨Z2662,(R Z6858 u104 104),Z2662,Z2662⟩,⟨Z3759,(R (R Z7782 u31 31) u104 104),Z3759,Z3759⟩⟩,⟨⟨Z943,(R Z5067 u84 84),Z943,Z943⟩,⟨(R u102 Z1957 102),Z5956,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u120 (R (R Z2927 u104 104) u118 118) 120),(R Z7251 u28 28),(R u120 (R (R Z2927 u104 104) u118 118) 120),(R u120 (R (R Z2927 u104 104) u118 118) 120)⟩,(R Z4068 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4340 u91 91),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1183,Z5249,Z1183,Z1183⟩,⟨(R u76 Z2277 76),Z6468,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3326,Z7518,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z398 1),(R Z4584 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),(R Z5511 u106 106),(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨(R u57 Z2518 57),Z6789,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3547,Z7669,Z3547,Z3547⟩⟩,⟨⟨Z754,(R Z4970 u78 78),Z754,Z754⟩,⟨Z1822,(R Z5668 u106 106),Z1822,Z1822⟩,⟨Z2694,Z6878,Z2694,Z2694⟩,⟨Z3809,Z7827,Z3809,Z3809⟩⟩,⟨⟨(R Z992 u28 28),(R Z5110 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u7 Z1995 7),Z6044,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2958 121),(R Z7322 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4108 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4404,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1250 57),Z5286,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2328,(R Z6548 u28 28),Z2328,Z2328⟩,⟨Z3380,Z7553,Z3380,Z3380⟩⟩,⟨⟨(R u76 (R u74 Z585 74) 76),Z4675,(R u76 (R u74 Z585 74) 76),(R u76 (R u74 Z585 74) 76)⟩,⟨(R u65 Z1689 65),(R Z5546 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2581,Z6812,Z2581,Z2581⟩,⟨Z3618,(R (R Z7737 u28 28) u31 31),Z3618,Z3618⟩⟩,⟨⟨Z833,(R Z4994 u78 78),Z833,Z833⟩,⟨Z1838,(R Z5755 u106 106),Z1838,Z1838⟩,⟨(R Z2740 u61 61),(R Z6961 u28 28),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3861⟩,⟨⟨Z1060,(R Z5134 u84 84),Z1060,Z1060⟩,⟨(R u57 Z2093 57),Z6208,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7379,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R (R Z4150 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4452,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5434 u91 91),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u62 Z2367 62),Z6652,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3451,(R Z7591 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z621,(R (R Z4909 u78 78) u84 84),Z621,Z621⟩,⟨(R Z1735 u38 38),(R Z5588 u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2630,(R Z6840 u28 28),Z2630,Z2630⟩,⟨Z3696,(R Z7755 u28 28),Z3696,Z3696⟩⟩,⟨⟨Z887,(R Z5031 u78 78),Z887,Z887⟩,⟨Z1871,Z5794,Z1871,Z1871⟩,⟨Z2837,(R Z7022 u104 104),Z2837,Z2837⟩,Z3883⟩,⟨⟨Z1092,(R Z5178 u84 84),Z1092,Z1092⟩,⟨Z2204,Z6292,Z2204,Z2204⟩,⟨Z3117,(R Z7446 u28 28),Z3117,Z3117⟩,(R Z4193 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4203,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1103,(R Z5188 u84 84),Z1103,Z1103⟩,⟨Z2213,(R Z6316 u31 31),Z2213,Z2213⟩,⟨(R Z3123 u122 122),(R Z7455 u31 31),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u71 Z325 71),Z4462,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z5441 u91 91),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R u63 (R u48 Z2407 48) 63),(R Z6688 u104 104),(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,⟨Z3470,(R Z7596 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R (R Z650 u73 73) u78 78),(R (R Z4916 u78 78) u84 84),(R (R Z650 u73 73) u78 78),(R (R Z650 u73 73) u78 78)⟩,⟨(R (R Z1762 u66 66) u106 106),Z5594,(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,⟨Z2642,(R Z6845 u28 28),Z2642,Z2642⟩,⟨Z3713,(R (R Z7760 u28 28) u104 104),Z3713,Z3713⟩⟩,⟨⟨(R u90 Z908 90),(R Z5045 u78 78),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u102 Z1898 102),Z5809,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u120 Z2852 120),(R Z7192 u28 28),(R u120 Z2852 120),(R u120 Z2852 120)⟩,Z3955⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4248,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1161 71),Z5231,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u48 Z2243 48),Z6404,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),Z7497,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4556 u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u62 Z1520 62),(R Z5479 u91 91),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u48 Z2461 48),(R Z6769 u28 28),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3521,(R Z7634 u31 31),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4954 u78 78) u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1805,Z5630,Z1805,Z1805⟩,⟨Z2668,(R Z6864 u104 104),Z2668,Z2668⟩,⟨Z3776,(R Z7791 u31 31),Z3776,Z3776⟩⟩,⟨⟨(R Z969 u91 91),(R (R Z5090 u84 84) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z5980,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R u57 Z2939 57),(R Z7259 u31 31),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4084 u78 78) u106 106)⟩⟩,⟨⟨⟨Z164,(R Z4356 u91 91),Z164,Z164⟩,⟨Z1203,(R Z5268 u106 106),Z1203,Z1203⟩,⟨Z2304,Z6492,Z2304,Z2304⟩,⟨Z3341,(R Z7529 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R Z518 u12 12),Z4603,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1641,Z5517,Z1641,Z1641⟩,⟨(R u121 Z2542 121),Z6799,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3575,(R Z7693 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u48 Z774 48),(R Z4977 u78 78),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1827,Z5676,Z1827,Z1827⟩,⟨(R u120 Z2703 120),(R Z6907 u28 28),(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3825,(R Z7845 u104 104),Z3825,Z3825⟩⟩,⟨⟨Z1041,(R Z5118 u84 84),Z1041,Z1041⟩,⟨(R u71 Z2019 71),Z6060,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2963 121),Z7340,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4123 u84 84)⟩⟩,⟨⟨⟨(R Z270 u38 38),Z4423,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u90 (R u74 Z1322 74) 90),Z5301,(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨Z2342,(R Z6576 u31 31),Z2342,Z2342⟩,⟨Z3388,Z7566,Z3388,Z3388⟩⟩,⟨⟨(R u76 Z591 76),Z4694,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u65 Z1700 65),Z5557,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2590,(R Z6819 u28 28),Z2590,Z2590⟩,⟨Z3644,(R Z7742 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5012 u78 78) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1853,(R Z5763 u106 106),Z1853,Z1853⟩,⟨Z2761,Z6978,Z2761,Z2761⟩,Z3868⟩,⟨⟨Z1073,(R (R Z5152 u84 84) u106 106),Z1073,Z1073⟩,⟨(R (R Z2131 u73 73) u106 106),Z6232,(R (R Z2131 u73 73) u106 106),(R (R Z2131 u73 73) u106 106)⟩,⟨(R u121 Z3046 121),Z7398,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4160 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4214 u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5212 u91 91) u106 106),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2222,Z6340,Z2222,Z2222⟩,⟨(R u62 Z3188 62),Z7470,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4476 u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1487,(R Z5448 u91 91),Z1487,Z1487⟩,⟨(R u63 Z2417 63),(R Z6722 u31 31),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3489,Z7612,Z3489,Z3489⟩⟩,⟨⟨Z656,(R Z4923 u78 78),Z656,Z656⟩,⟨Z1776,(R Z5611 u106 106),Z1776,Z1776⟩,⟨Z2647,(R Z6850 u31 31),Z2647,Z2647⟩,⟨Z3733,(R Z7764 u28 28),Z3733,Z3733⟩⟩,⟨⟨Z922,(R (R Z5058 u84 84) u91 91),Z922,Z922⟩,⟨(R u102 Z1903 102),Z5826,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u120 Z2858 120),(R Z7205 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R Z4056 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4322 u91 91),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1169 71),Z5238,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u48 Z2248 48),Z6428,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3317,(R Z7502 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z361 71),(R Z4567 u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z5486 u91 91),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R (R u48 Z2475 48) u64 64),Z6778,(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,⟨Z3527,(R (R Z7647 u28 28) u104 104),Z3527,Z3527⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4960 u78 78) u91 91),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1815,Z5643,Z1815,Z1815⟩,⟨Z2675,(R Z6869 u104 104),Z2675,Z2675⟩,⟨Z3784,Z7799,Z3784,Z3784⟩⟩,⟨⟨Z976,(R (R Z5097 u84 84) u91 91),Z976,Z976⟩,⟨(R u7 Z1981 7),(R Z5996 u31 31),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2946 57),Z7280,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4092 u78 78)⟩⟩,⟨⟨⟨Z194,Z4372,Z194,Z194⟩,⟨(R u120 Z1217 120),(R Z5273 u106 106),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2313,(R Z6516 u104 104),Z2313,Z2313⟩,⟨Z3355,Z7539,Z3355,Z3355⟩⟩,⟨⟨(R u76 (R u74 Z574 74) 76),Z4627,(R u76 (R u74 Z574 74) 76),(R u76 (R u74 Z574 74) 76)⟩,⟨(R Z1655 u94 94),Z5524,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u121 Z2550 121),Z6804,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3594,(R Z7701 u31 31),Z3594,Z3594⟩⟩,⟨⟨(R u76 Z801 76),(R Z4983 u78 78),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1831,Z5685,Z1831,Z1831⟩,⟨(R Z2716 u84 84),Z6926,(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3837⟩,⟨⟨Z1048,(R Z5123 u84 84),Z1048,Z1048⟩,⟨(R u48 Z2035 48),Z6080,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7356 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4132 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4439,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z5419 u91 91),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2347,(R Z6592 u31 31),Z2347,Z2347⟩,⟨Z3425,Z7581,Z3425,Z3425⟩⟩,⟨⟨Z602,Z4703,Z602,Z602⟩,⟨Z1706,Z5564,Z1706,Z1706⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z6830 u31 31),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3651,(R Z7748 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5017 u78 78) u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1860,(R Z5777 u106 106),Z1860,Z1860⟩,⟨(R Z2770 u118 118),(R (R Z6992 u28 28) u31 31),(R Z2770 u118 118),(R Z2770 u118 118)⟩,Z3876⟩,⟨⟨Z1077,(R Z5159 u84 84),Z1077,Z1077⟩,⟨(R Z2161 u10 10),Z6245,(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨Z3071,Z7412,Z3071,Z3071⟩,(R Z4168 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4223,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1129,(R Z5218 u91 91),Z1129,Z1129⟩,⟨Z2233,(R Z6364 u28 28),Z2233,Z2233⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7481 u104 104),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),Z4490,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1497 u94 94),(R (R Z5464 u91 91) u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2449 u112 112),Z6751,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3501,Z7619,Z3501,Z3501⟩⟩,⟨⟨(R Z677 u10 10),(R Z4928 u78 78),(R Z677 u10 10),(R Z677 u10 10)⟩,⟨Z1790,Z5617,Z1790,Z1790⟩,⟨Z2658,(R Z6854 u31 31),Z2658,Z2658⟩,⟨Z3741,(R (R Z7777 u31 31) u104 104),Z3741,Z3741⟩⟩,⟨⟨Z938,(R (R Z5063 u84 84) u106 106),Z938,Z938⟩,⟨Z1914,Z5855,Z1914,Z1914⟩,⟨(R u120 Z2922 120),(R Z7228 u28 28),(R u120 Z2922 120),(R u120 Z2922 120)⟩,(R (R Z4064 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4334 u91 91),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1175 71),Z5243,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2256,(R Z6456 u28 28),Z2256,Z2256⟩,⟨Z3321,(R Z7512 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z366 71),(R Z4576 u106 106),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5501 u91 91),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2507,(R Z6783 u28 28),Z2507,Z2507⟩,⟨Z3534,(R Z7654 u31 31),Z3534,Z3534⟩⟩,⟨⟨(R u71 Z748 71),(R Z4966 u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1819,(R Z5664 u106 106),Z1819,Z1819⟩,⟨Z2682,(R Z6874 u104 104),Z2682,Z2682⟩,⟨Z3803,Z7813,Z3803,Z3803⟩⟩,⟨⟨Z983,(R (R Z5105 u84 84) u106 106),Z983,Z983⟩,⟨(R u7 Z1990 7),Z6020,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2955 121),(R Z7310 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4103 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4399,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1229 u84 84),Z5280,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2320 u61 61),Z6532,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3373,Z7550,Z3373,Z3373⟩⟩,⟨⟨(R u76 Z580 76),Z4643,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u1 Z1663 1),Z5530,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2563,(R Z6808 u28 28),Z2563,Z2563⟩,⟨Z3614,(R (R Z7734 u28 28) u31 31),Z3614,Z3614⟩⟩,⟨⟨(R u1 Z817 1),(R Z4989 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1835,Z5698,Z1835,Z1835⟩,⟨Z2726,Z6953,Z2726,Z2726⟩,Z3858⟩,⟨⟨Z1054,(R Z5130 u84 84),Z1054,Z1054⟩,⟨(R u57 Z2086 57),Z6188,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3021 57),(R Z7367 u31 31),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4140 u84 84)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4448,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5429 u91 91),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u62 Z2358 62),(R Z6636 u104 104),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3443,(R (R Z7588 u28 28) u31 31),Z3443,Z3443⟩⟩,⟨⟨Z615,(R (R (R Z4906 u78 78) u84 84) u91 91),Z615,Z615⟩,⟨Z1727,Z5577,Z1727,Z1727⟩,⟨Z2619,Z6837,Z2619,Z2619⟩,⟨Z3670,(R Z7752 u28 28),Z3670,Z3670⟩⟩,⟨⟨Z877,(R Z5025 u78 78),Z877,Z877⟩,⟨Z1868,Z5790,Z1868,Z1868⟩,⟨(R (R Z2795 u38 38) u56 56),(R Z7005 u31 31),(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩,Z3880⟩,⟨⟨Z1083,(R Z5166 u84 84),Z1083,Z1083⟩,⟨Z2196,(R Z6260 u31 31),Z2196,Z2196⟩,⟨(R (R Z3097 u28 28) u64 64),Z7428,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,(R Z4181 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4234,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1141 7),(R Z5225 u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2239,Z6380,Z2239,Z2239⟩,⟨(R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126),Z7490,(R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126),(R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4496,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u62 Z1509 62),(R (R Z5469 u91 91) u106 106),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2453 u127 127),Z6757,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3510,(R Z7623 u104 104),Z3510,Z3510⟩⟩,⟨⟨(R u7 Z710 7),(R Z4933 u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1796,Z5623,Z1796,Z1796⟩,⟨Z2663,Z6859,Z2663,Z2663⟩,⟨Z3760,(R Z7783 u31 31),Z3760,Z3760⟩⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R Z5068 u84 84),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u102 Z1968 102),Z5964,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),(R (R Z7252 u28 28) u104 104),(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩,(R Z4071 u78 78)⟩⟩,⟨⟨⟨Z141,(R Z4345 u91 91),Z141,Z141⟩,⟨Z1187,Z5252,Z1187,Z1187⟩,⟨(R u76 Z2278 76),Z6472,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3328,Z7520,Z3328,Z3328⟩⟩,⟨⟨(R u1 Z405 1),Z4590,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1630 u31 31) u64 64),Z5512,(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,⟨(R u57 Z2522 57),Z6792,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3548,Z7672,Z3548,Z3548⟩⟩,⟨⟨Z758,(R Z4971 u78 78),Z758,Z758⟩,⟨Z1823,(R Z5670 u106 106),Z1823,Z1823⟩,⟨Z2695,Z6879,Z2695,Z2695⟩,⟨Z3811,Z7828,Z3811,Z3811⟩⟩,⟨⟨(R Z994 u28 28),(R Z5111 u84 84),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u7 Z1996 7),Z6048,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2959 121),Z7326,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4114 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4408,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1251 57),Z5287,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2332,(R (R Z6552 u28 28) u104 104),Z2332,Z2332⟩,⟨Z3382,Z7555,Z3382,Z3382⟩⟩,⟨⟨(R u76 (R u74 Z586 74) 76),Z4676,(R u76 (R u74 Z586 74) 76),(R u76 (R u74 Z586 74) 76)⟩,⟨(R u65 Z1692 65),(R Z5547 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2582,Z6814,Z2582,Z2582⟩,⟨Z3619,(R (R Z7738 u28 28) u31 31),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z840 65),(R Z4996 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1846,(R Z5756 u106 106),Z1846,Z1846⟩,⟨(R Z2741 u61 61),(R Z6962 u31 31),(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3862⟩,⟨⟨Z1064,(R Z5136 u84 84),Z1064,Z1064⟩,⟨(R u57 Z2095 57),Z6212,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7383 u104 104),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R (R Z4151 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4454,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u76 Z1439 76),(R Z5435 u91 91),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6664,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3452,(R (R Z7592 u28 28) u104 104),Z3452,Z3452⟩⟩,⟨⟨Z625,(R (R (R Z4911 u78 78) u84 84) u106 106),Z625,Z625⟩,⟨(R u102 Z1739 102),Z5589,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2632,(R Z6841 u28 28),Z2632,Z2632⟩,⟨Z3707,(R Z7756 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R Z888 u26 26),(R Z5032 u78 78),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z1893 u38 38),Z5802,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2840 63),Z7025,(R u63 Z2840 63),(R u63 Z2840 63)⟩,Z3884⟩,⟨⟨Z1097,(R Z5179 u84 84),Z1097,Z1097⟩,⟨Z2207,Z6300,Z2207,Z2207⟩,⟨(R Z3118 u122 122),(R Z7447 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩,(R Z4196 u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29986 ok29986)
