import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s25661 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 136354878357606) (lf 155653) (lf 155653)) (node (lf 8265006124671624773784) (lf 15973417070) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 57729259970569) (lf 1153054011731837136)) (node (node (lf 918828892453732493) (lf 136353132920908) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 90067113590792198824411146) (lf 882806691430170636) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 16040845519) (lf 3244301)) (node (node (lf 117108257235077) (lf 138001058430984) (lf 117108257235077) (lf 117108257235077)) (lf 16174686381) (lf 123709622493337) (lf 3187075)) (node (node (lf 120409073885339) (lf 1130534358689366042) (lf 120409073885339) (lf 120409073885339)) (lf 12953575611) (lf 9445746397716005126304) (lf 8855473069064303984668))) (node (node (node (lf 872488965) (lf 8043699252721969889338) (lf 872488965) (lf 872488965)) (node (lf 15235113123) (lf 138002266128458) (lf 15235113123) (lf 15235113123)) (lf 50033081294923) (lf 16711876792)) (node (node (lf 1433759) (lf 1117015867520712794) (lf 1433759) (lf 1433759)) (node (lf 97318390292645) (lf 8781370837496880168982) (lf 97318390292645) (lf 97318390292645)) (lf 123709085556937) (lf 3293467)) (node (node (lf 1252017190694215686) (lf 1130500272888872972) (lf 1252017190694215686) (lf 1252017190694215686)) (lf 12550824099) (lf 15101305045) (lf 1144019866924613639)) (node (node (lf 88521223348365) (lf 1130534359092019232) (lf 88521223348365) (lf 88521223348365)) (lf 106115691389089) (lf 61029942616103) (lf 1026940573351362604))) (node (node (node (lf 13221798021) (lf 9371981919621785370682) (lf 13221798021) (lf 13221798021)) (node (lf 125906229502117) (lf 6272568599774962565128) (lf 125906229502117) (lf 125906229502117)) (lf 1679437) (lf 141304358887615)) (node (node (lf 10805715085) (lf 1144046262049292400) (lf 10805715085) (lf 10805715085)) (node (lf 7449468971) (lf 1071957877122252832) (lf 7449468971) (lf 7449468971)) (lf 1794259) (lf 3309867)) (node (node (lf 84122774184073) (lf 1130507970007253012) (lf 84122774184073) (lf 84122774184073)) (lf 104465954128022) (lf 15101321435) (lf 9371783742546483036184)) (node (node (lf 6375858207) (lf 1130517866820010022) (lf 6375858207) (lf 6375858207)) (lf 1663171) (lf 1080994217999302828) (lf 136352328220736))) (node (node (node (lf 352267) (lf 1144019866924957760) (lf 352267) (lf 352267)) (node (lf 11208532105) (lf 8781388844198808289288) (lf 11208532105) (lf 11208532105)) (lf 1695823) (lf 9482770504547611443392)) (node (node (lf 12013707411) (lf 16845668388) (lf 12013707411) (lf 12013707411)) (node (lf 35737416605713) (lf 7969930285327948841008) (lf 35737416605713) (lf 35737416605713)) (lf 14967005335) (lf 3473755)) (node (node (lf 6789122479188201341064) (lf 1130525562327777302) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12953526425) (lf 1585320401457250336) (lf 8043555121041219354652)) (node (node (lf 35736342700049) (lf 1130534359763107882) (lf 35736342700049) (lf 35736342700049)) (lf 125908377182341) (lf 140203907735727) (lf 139652205281406)))) (node (node (node (node (lf 286739) (lf 136355549446256) (lf 286739) (lf 286739)) (node (lf 1335331) (lf 1130517868430622782) (lf 1335331) (lf 1335331)) (lf 12101532535098123517960) (lf 1153054011731607728)) (node (node (lf 253969) (lf 125359359688800) (lf 253969) (lf 253969)) (node (lf 102816082665643) (lf 675621314945531924) (lf 102816082665643) (lf 102816082665643)) (lf 53331750395977) (lf 3244303)) (node (node (lf 117110136348821) (lf 1130522262853320712) (lf 117110136348821) (lf 117110136348821)) (lf 12953460881) (lf 52232909840411) (lf 3383707)) (node (node (lf 981886983818403986) (lf 1130500274231050272) (lf 981886983818403986) (lf 981886983818403986)) (lf 17114325179) (lf 15369789603) (lf 7379535393577343860780))) (node (node (node (lf 1409392645) (lf 981901279482298426) (lf 1409392645) (lf 1409392645)) (node (lf 1315075282931302404) (lf 138002668781648) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 58829979639883) (lf 2056379)) (node (node (lf 1187857) (lf 8855473103149164445786) (lf 1187857) (lf 1187857)) (node (lf 130304007577765) (lf 999900282413105174) (lf 130304007577765) (lf 130304007577765)) (lf 132505178546321) (lf 3178789)) (node (node (lf 1237139) (lf 114358605185036) (lf 1237139) (lf 1237139)) (lf 101167217918116) (lf 14832803997) (lf 1026906487148216344)) (node (node (lf 990878240020267148) (lf 138001058660388) (lf 990878240020267148) (lf 990878240020267148)) (lf 106115288670369) (lf 16040911015) (lf 1035922479409578028))) (node (node (node (lf 1122313) (lf 125358554218560) (lf 1122313) (lf 1122313)) (node (lf 1368103) (lf 675614717875765256) (lf 1368103) (lf 1368103)) (lf 44535388872717) (lf 1153061709118554302)) (node (node (lf 11879456905) (lf 1117024664419172454) (lf 11879456905) (lf 11879456905)) (node (lf 11879702699) (lf 8781587015776552484896) (lf 11879702699) (lf 11879702699)) (lf 119311307530437) (lf 3260721)) (node (node (lf 101715631349911) (lf 1130534358286712852) (lf 101715631349911) (lf 101715631349911)) (lf 12953526453) (lf 15101321375) (lf 9371810764144247308312)) (node (node (lf 14966595743) (lf 1130534359494672422) (lf 14966595743) (lf 14966595743)) (lf 1613893) (lf 62129856929871) (lf 136352865091656))) (node (node (node (lf 80999653353768227677749252) (lf 136353670561864) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12416589989) (lf 936849886690279432) (lf 12416589989) (lf 12416589989)) (lf 6375989323) (lf 3227907)) (node (node (lf 14161207443) (lf 16845881406) (lf 14161207443) (lf 14161207443)) (node (lf 11215908654132681342992) (lf 936856486981271620) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1777753) (lf 3318163)) (node (node (lf 1269787) (lf 1130493676758532122) (lf 1269787) (lf 1269787)) (lf 105015911211163) (lf 123710025179297) (lf 8043618171436002656284)) (node (node (lf 87046201075363972919820304) (lf 111062486171696) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 1646787) (lf 1144046262788145326) (lf 1080983769416859738)))) (node (node (node (node (lf 1204357) (lf 8043645209526441345082) (lf 1204357) (lf 1204357)) (node (lf 11208532131) (lf 1130534361105285182) (lf 11208532131) (lf 11208532131)) (lf 14564335817) (lf 2056371)) (node (node (lf 253959) (lf 16644866260) (lf 253959) (lf 253959)) (node (lf 102266259734699) (lf 7674566191972782178324) (lf 102266259734699) (lf 102266259734699)) (lf 101553310987325458780586000) (lf 3211543)) (node (node (lf 7822230220957885309074) (lf 1130484879725854732) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 8855301943827497320592) (lf 122610245066907) (lf 864776894657298439)) (node (node (lf 18143888236557) (lf 111061412429856) (lf 18143888236557) (lf 18143888236557)) (lf 17114325151) (lf 130307497681093) (lf 9371783753541599313964))) (node (node (node (lf 10000343173) (lf 8855419042361449857082) (lf 10000343173) (lf 10000343173)) (node (lf 125905692565667) (lf 1130534362850115672) (lf 125905692565667) (lf 125905692565667)) (lf 99740291233317385855918090) (lf 2105581)) (node (node (lf 5435957261) (lf 9372026973210245202010) (lf 5435957261) (lf 5435957261)) (node (lf 1062946280693858444) (lf 828752501724708890) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 8855378520966094717072) (lf 3211559)) (node (node (lf 13745439023113) (lf 1130534357749841932) (lf 13745439023113) (lf 13745439023113)) (lf 101167217803412) (lf 69825498701915) (lf 116560313384984)) (node (node (lf 2214846487) (lf 1130525563267301412) (lf 2214846487) (lf 2214846487)) (lf 1153027620231053472) (lf 199018987479114) (lf 1144008871808679980))) (node (node (node (lf 9740205138888510980100) (lf 9371927879724791709760) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1324114368627269638) (lf 828750301493461000) (lf 1324114368627269638) (lf 1324114368627269638)) (lf 130306155323589) (lf 17249067233)) (node (node (lf 14027202705) (lf 1144046255204073578) (lf 14027202705) (lf 14027202705)) (node (lf 11745452199) (lf 828755800930730020) (lf 11745452199) (lf 11745452199)) (lf 990910679573217476) (lf 3522881)) (node (node (lf 88520954912905) (lf 1130494776001740822) (lf 88520954912905) (lf 88520954912905)) (lf 1581241) (lf 17114587343) (lf 9371927857734559154200)) (node (node (lf 12819095703) (lf 1130511270018580522) (lf 12819095703) (lf 12819095703)) (lf 125908377182403) (lf 69826438324303) (lf 136353133527116))) (node (node (node (lf 112710479126669) (lf 136354744303688) (lf 112710479126669) (lf 112710479126669)) (node (lf 101166882275492) (lf 972852293282758664) (lf 101166882275492) (lf 101166882275492)) (lf 1712335) (lf 3318163)) (node (node (lf 99516071190675) (lf 1130484879457419272) (lf 99516071190675) (lf 99516071190675)) (node (lf 11216124835161333678096) (lf 1071971072872398928) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 14564368537) (lf 3457387)) (node (node (lf 85231410240267290920763402) (lf 138001058578458) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 1126002723126591642) (lf 123709890961617) (lf 1026926278626246684)) (node (node (lf 123705863938201) (lf 1130525564072607792) (lf 123705863938201) (lf 123705863938201)) (lf 1695939) (lf 62129856913457) (lf 123157382774880)))) (node (node (node (node (lf 1597587) (lf 9371810782835944980538) (lf 1597587) (lf 1597587)) (node (lf 11476983971) (lf 114362765934666) (lf 11476983971) (lf 11476983971)) (lf 119310502109321) (lf 137454121795762)) (node (node (lf 81605370723245044590002182) (lf 136355549708400) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055131685) (lf 828750302432985110) (lf 26941055131685) (lf 26941055131685)) (lf 123709085573325) (lf 3162395)) (node (node (lf 10256524826167014998022) (lf 1130491476795719692) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12148170899) (lf 15101305051) (lf 981886979388424199)) (node (node (lf 88521223397517) (lf 1130522264463933472) (lf 88521223397517) (lf 88521223397517)) (lf 175926223028272) (lf 125909249589412) (lf 8265060173910305767468))) (node (node (node (lf 11074117765) (lf 136354744188986) (lf 11074117765) (lf 11074117765)) (node (lf 15369347237) (lf 828739306377019400) (lf 15369347237) (lf 15369347237)) (lf 113263389532354) (lf 2089087)) (node (node (lf 3288604689) (lf 136354878750822) (lf 3288604689) (lf 3288604689)) (node (lf 4228259887) (lf 7674638256163890004000) (lf 4228259887) (lf 4228259887)) (lf 1745107) (lf 3162411)) (node (node (lf 48929945346057) (lf 1130494775867523092) (lf 48929945346057) (lf 48929945346057)) (lf 12819259559) (lf 69825364451359) (lf 8264979098121896673304)) (node (node (lf 4228112411) (lf 138001058676774) (lf 4228112411) (lf 4228112411)) (lf 1614019) (lf 16175177901) (lf 136351925567546))) (node (node (node (lf 13490135177) (lf 136354744238144) (lf 13490135177) (lf 13490135177)) (node (lf 1892519) (lf 8781370829800298774536) (lf 1892519) (lf 1892519)) (lf 8707854109071898132676) (lf 17249018049)) (node (node (lf 1812111379) (lf 16845471756) (lf 1812111379) (lf 1812111379)) (node (lf 16040452263) (lf 828759099868315690) (lf 16040452263) (lf 16040452263)) (lf 1777875) (lf 3260747)) (node (node (lf 119307280490633) (lf 1130507970141470742) (lf 119307280490633) (lf 119307280490633)) (lf 16711622809) (lf 53332690018385) (lf 8855473066865280729112)) (node (node (lf 1318945) (lf 1130522265135022122) (lf 1318945) (lf 1318945)) (lf 125907571875973) (lf 140203907735783) (lf 126458065748070))) (node (node (node (lf 112711552966797) (lf 9371927886321861476428) (lf 112711552966797) (lf 112711552966797)) (node (lf 1400875) (lf 828752500785184780) (lf 1400875) (lf 1400875)) (lf 14966972619) (lf 3260681)) (node (node (lf 117110136283283) (lf 1130493675550572552) (lf 117110136283283) (lf 117110136283283)) (node (lf 16174686383) (lf 1071975465952804952) (lf 16174686383) (lf 16174686383)) (lf 16711885001) (lf 3375473)) (node (node (lf 87421711769747) (lf 1130517866014703642) (lf 87421711769747) (lf 87421711769747)) (lf 11732417495893935505438) (lf 123709622460577) (lf 9371927859933582409756)) (node (node (lf 123708011454617) (lf 138002266783818) (lf 123708011454617) (lf 123708011454617)) (lf 57729796874309) (lf 1657386792661942320) (lf 131956697628784))))) (node (node (node (node (node (lf 286725) (lf 131953475846250) (lf 286725) (lf 286725)) (node (lf 8265006124671624773776) (lf 138004682702958) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 48933703852041) (lf 1153054011731837104)) (node (node (lf 918828892453707908) (lf 1117024662674341964) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 90068884478223274941366282) (lf 909828289194442764) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1712209) (lf 3260685)) (node (node (lf 117110136316053) (lf 1130507969201946632) (lf 117110136316053) (lf 117110136316053)) (lf 106114751766673) (lf 136903761928345) (lf 3219847)) (node (node (lf 102815008776339) (lf 1130493677161185312) (lf 102815008776339) (lf 102815008776339)) (lf 12953575599) (lf 9445746396616225063072) (lf 116560313548844))) (node (node (node (lf 1409359877) (lf 8265060181606887161914) (lf 1409359877) (lf 1409359877)) (node (lf 8338730055520019054755) (lf 1130534361910591562) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 58829174317131) (lf 140754200232120)) (node (node (lf 1695903) (lf 9371954915616207143002) (lf 1695903) (lf 1695903)) (node (lf 97318390292621) (lf 828752501456273430) (lf 97318390292621) (lf 97318390292621)) (lf 132506252353741) (lf 3178785)) (node (node (lf 1252017190627065862) (lf 138001058463756) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 12550824083) (lf 15101305037) (lf 1144019866924613643)) (node (node (lf 720662262378037388) (lf 1130494776941264932) (lf 720662262378037388) (lf 720662262378037388)) (lf 106115691323553) (lf 196819561537574) (lf 981879283881033772))) (node (node (node (lf 73735) (lf 1080966172667363386) (lf 73735) (lf 73735)) (node (lf 125905692565637) (lf 828744803935240200) (lf 125905692565637) (lf 125905692565637)) (lf 44535388921925) (lf 141304358756543)) (node (node (lf 11879456909) (lf 139654621593726) (lf 11879456909) (lf 11879456909)) (node (lf 4228243495) (lf 7674755349754201849888) (lf 4228243495) (lf 4228243495)) (lf 1728707) (lf 3178801)) (node (node (lf 101715094462613) (lf 1130514567077117972) (lf 101715094462613) (lf 101715094462613)) (lf 101167016493206) (lf 140202833862875) (lf 8043645190834743672856)) (node (node (lf 10805829787) (lf 1130522264866586662) (lf 10805829787) (lf 10805829787)) (lf 1728707) (lf 1957999) (lf 116561655791688))) (node (node (node (lf 614411) (lf 9372026958916594040896) (lf 614411) (lf 614411)) (node (lf 12416589991) (lf 828755799051681800) (lf 12416589991) (lf 12416589991)) (lf 5436465227) (lf 3187075)) (node (node (lf 14161191059) (lf 16845684774) (lf 14161191059) (lf 14161191059)) (node (lf 62126769446957) (lf 972874283515314224) (lf 62126769446957) (lf 62126769446957)) (lf 1728663) (lf 3244383)) (node (node (lf 7969714099905612644488) (lf 137998776467478) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 16711688377) (lf 123710025212113) (lf 136351522717724)) (node (node (lf 53330676293657) (lf 138001058758704) (lf 53330676293657) (lf 53330676293657)) (lf 7822338331541218279556) (lf 1144046262788341966) (lf 125358956773466)))) (node (node (node (node (lf 548883) (lf 139654621200510) (lf 548883) (lf 548883)) (node (lf 2617548835) (lf 1130522266477199422) (lf 2617548835) (lf 2617548835)) (lf 14027399365) (lf 1153054011597390000)) (node (node (lf 385041) (lf 136354475966560) (lf 385041) (lf 385041)) (node (lf 102815948431523) (lf 6051252713483388846100) (lf 102815948431523) (lf 102815948431523)) (lf 62127843418185) (lf 3260687)) (node (node (lf 117110136283269) (lf 1130525561388253192) (lf 117110136283269) (lf 117110136283269)) (lf 16174817457) (lf 190221820584010) (lf 3408255)) (node (node (lf 981886983952621714) (lf 138001058627616) (lf 981886983952621714) (lf 981886983952621714)) (lf 140200551866543) (lf 15504007363) (lf 7527109346167288709164))) (node (node (node (lf 2483134469) (lf 136353670447162) (lf 2483134469) (lf 2483134469)) (node (lf 11611185315) (lf 1130534362313244752) (lf 11611185315) (lf 11611185315)) (lf 58829979607107) (lf 2105595)) (node (node (lf 1140957193) (lf 9371981937213971415130) (lf 1140957193) (lf 1140957193)) (node (lf 1062946280693907620) (lf 1071957876451164182) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 132506252353681) (lf 3195173)) (node (node (lf 1302679) (lf 1130517865075179532) (lf 1302679) (lf 1302679)) (lf 101167217918100) (lf 14832738461) (lf 1116978479695626264)) (node (node (lf 990879889489035404) (lf 1130507971080994852) (lf 990879889489035404) (lf 990879889489035404)) (lf 869299194036617376) (lf 130857387704486) (lf 8855473077860397006892))) (node (node (node (lf 40133852274697) (lf 8265123235300205346880) (lf 40133852274697) (lf 40133852274697)) (node (lf 1324083581831888902) (lf 8781325793804024987656) (lf 1324083581831888902) (lf 1324083581831888902)) (lf 114912724082885) (lf 1153061709118423230)) (node (node (lf 14026940553) (lf 9372026979807314968678) (lf 14026940553) (lf 14026940553)) (node (lf 11879702695) (lf 972865487422292000) (lf 11879702695) (lf 11879702695)) (lf 121510599237781) (lf 3309873)) (node (node (lf 119307817394327) (lf 1130488178931875862) (lf 119307817394327) (lf 119307817394327)) (lf 1515701) (lf 140202833862815) (lf 1117004867975086104)) (node (node (lf 10671579287) (lf 1130500274902138922) (lf 10671579287) (lf 10671579287)) (lf 125907571876035) (lf 69826572574823) (lf 116561924227148))) (node (node (node (lf 81000833945388945089052676) (lf 981894677043822664) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879620745) (lf 999900281473581064) (lf 11879620745) (lf 11879620745)) (lf 7449731147) (lf 3252619)) (node (node (lf 12013756563) (lf 16845979722) (lf 12013756563) (lf 12013756563)) (node (lf 11216124835161333678124) (lf 107764488405060) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 15101272277) (lf 3408225)) (node (node (lf 50029725442067) (lf 1130494776270176282) (lf 50029725442067) (lf 50029725442067)) (lf 1126004372998078634) (lf 141302345490641) (lf 837755299711893532)) (node (node (lf 87046201075363972919787536) (lf 1130514568956166192) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 1695945) (lf 1144045712428351662) (lf 136354073051226)))) (node (node (node (node (lf 1335429) (lf 8265006138411358617658) (lf 1335429) (lf 1335429)) (node (lf 11476967587) (lf 1130514570298343492) (lf 11476967587) (lf 11476967587)) (lf 14027399305) (lf 1859795)) (node (node (lf 385055) (lf 139653279285374) (lf 385055) (lf 385055)) (node (lf 102266125508770) (lf 720657311219318804) (lf 102266125508770) (lf 102266125508770)) (lf 101553901350691461298487312) (lf 3227927)) (node (node (lf 7822230218758660702340) (lf 1130485979237498892) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1482931) (lf 9224371956933029675210) (lf 837764092583575559)) (node (node (lf 15944730714125) (lf 1130514567882424352) (lf 15944730714125) (lf 15944730714125)) (lf 9371810785588751483038) (lf 125909316706469) (lf 1026926279699988524))) (node (node (node (lf 11074084997) (lf 9371927876426256826426) (lf 11074084997) (lf 11074084997)) (node (lf 125906229436579) (lf 138003608305758) (lf 125906229436579) (lf 125906229436579)) (lf 99740291233317385788735498) (lf 2105565)) (node (node (lf 2214731785) (lf 1117024664016519264) (lf 2214731785) (lf 2214731785)) (node (lf 1433647) (lf 828755800259641370) (lf 1433647) (lf 1433647)) (lf 8855446076609906966672) (lf 3227943)) (node (node (lf 48929945346069) (lf 1130485979774369812) (lf 48929945346069) (lf 48929945346069)) (lf 12819308711) (lf 69825498701903) (lf 136351522684952)) (node (node (lf 4228128799) (lf 1130534359360454692) (lf 4228128799) (lf 4228128799)) (lf 1153027619828400288) (lf 199018785882154) (lf 9372026947921477763116))) (node (node (node (lf 9740205143287027277830) (lf 1026943873228472384) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 10847144907794593103878) (lf 7231844327605877866504) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 114912724033677) (lf 17249067201)) (node (node (lf 7674638256168252833928) (lf 139654620758122) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819226795) (lf 828759099465662500) (lf 12819226795) (lf 12819226795)) (lf 990910679573217428) (lf 3547567)) (node (node (lf 101715631349909) (lf 1130496975025029142) (lf 101715631349909) (lf 101715631349909)) (lf 12953526425) (lf 17114587295) (lf 1026943870544117784)) (node (node (lf 14966579351) (lf 1130514568553513002) (lf 14966579351) (lf 14966579351)) (lf 117111747322053) (lf 110620845065368920025317422) (lf 119860995981402))) (node (node (node (lf 112711552868493) (lf 1117024662405906504) (lf 112711552868493) (lf 112711552868493)) (node (lf 96768164659336) (lf 5903633720499123699724) (lf 96768164659336) (lf 96768164659336)) (lf 14966989007) (lf 3178761)) (node (node (lf 117108257235091) (lf 1130485978969063432) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879702701) (lf 130854232637544) (lf 11879702701) (lf 11879702701)) (lf 15101272265) (lf 3244399)) (node (node (lf 85232590831888008332066826) (lf 1130507970409906202) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 1564735) (lf 123709890961569) (lf 864776897476165660)) (node (node (lf 106113677893777) (lf 138000521297968) (lf 106113677893777) (lf 106113677893777)) (lf 1892547) (lf 62129856716849) (lf 1080987067951743072)))) (node (node (node (node (lf 1597603) (lf 8043681238323460374586) (lf 1597603) (lf 1597603)) (node (lf 12013854883) (lf 1130517869235929162) (lf 12013854883) (lf 12013854883)) (lf 119311039013001) (lf 17181909208)) (node (node (lf 1302673) (lf 139654621462654) (lf 1302673) (lf 1302673)) (node (lf 26941055131661) (lf 7231844335302459260950) (lf 26941055131661) (lf 26941055131661)) (lf 132505178595533) (lf 3195163)) (node (node (lf 10256524826167014998022) (lf 1130493675819008012) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1532083) (lf 14832853205) (lf 102261695397895)) (node (node (lf 121506840682651) (lf 1130525562998865952) (lf 121506840682651) (lf 121506840682651)) (lf 175926223028256) (lf 1062975421309026468) (lf 1117004869317263404))) (node (node (node (lf 13221601413) (lf 1144039662160953402) (lf 13221601413) (lf 13221601413)) (node (lf 12148056197) (lf 5903624711100845686792) (lf 12148056197) (lf 12148056197)) (lf 119860593524939) (lf 69826438225983)) (node (node (lf 5436088337) (lf 16644866154) (lf 5436088337) (lf 5436088337)) (node (lf 7449485359) (lf 792721502327144480) (lf 7449485359) (lf 7449485359)) (lf 14698586323) (lf 3195179)) (node (node (lf 18143619751945) (lf 1130496974890811412) (lf 18143619751945) (lf 18143619751945)) (lf 12819259543) (lf 12913153249393756454942) (lf 837753100688637976)) (node (node (lf 6375596059) (lf 1130507971215212582) (lf 6375596059) (lf 6375596059)) (lf 13624713411) (lf 15906676941) (lf 116561118920768))) (node (node (node (lf 900803498022609028) (lf 1035933474525855808) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 15503515811) (lf 6272631650169745866760) (lf 15503515811) (lf 15503515811)) (lf 8707854109071898132620) (lf 17248952545)) (node (node (lf 1812127763) (lf 16845553686) (lf 1812127763) (lf 1812127763)) (node (lf 16040583343) (lf 936849888971980842) (lf 16040583343) (lf 16040583343)) (lf 1827033) (lf 3293515)) (node (node (lf 119309428007061) (lf 1130514567211335702) (lf 119309428007061) (lf 119309428007061)) (lf 12953526453) (lf 53332690018337) (lf 136349643259928)) (node (node (lf 35736342732825) (lf 1130525563669954602) (lf 35736342732825) (lf 35736342732825)) (lf 125908377247941) (lf 132507192058063) (lf 14228553834))) (node (node (node (lf 774704907479523460) (lf 1117015866581188684) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 58827026571307) (lf 828755799320117260) (lf 58827026571307) (lf 58827026571307)) (lf 16040714443) (lf 3293449)) (node (node (lf 99516339658901) (lf 1130494775062216712) (lf 99516339658901) (lf 99516339658901)) (lf 132504104607919) (lf 14564270233) (lf 3482023)) (node (node (lf 102815008792731) (lf 1130522264061280282) (lf 102815008792731) (lf 102815008792731)) (lf 96114251527134608856825886) (lf 141302345375905) (lf 1026943870812553244)) (node (node (lf 123708011454609) (lf 138002669437008) (lf 123708011454609) (lf 123708011454609)) (lf 44535120437257) (lf 132507191877809) (lf 16644866228))))) (node (node (node (node (node (lf 548869) (lf 16644472938) (lf 548869) (lf 548869)) (node (lf 8265006124671624741008) (lf 1130511271360757822) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 57729796874249) (lf 1085498367919390896)) (node (node (lf 139275) (lf 125358957035610) (lf 139275) (lf 139275)) (node (lf 90068884532267570048622602) (lf 936849886958714892) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 44535523156041) (lf 3162383)) (node (node (lf 99516339626117) (lf 1130514566271811592) (lf 99516339626117) (lf 99516339626117)) (lf 132504104607917) (lf 9150593986187708924056) (lf 3416479)) (node (node (lf 837756402579759250) (lf 1130494776672829472) (lf 837756402579759250) (lf 837756402579759250)) (lf 12953575583) (lf 15504023779) (lf 136351522848812))) (node (node (node (lf 2483101701) (lf 918836585679126586) (lf 2483101701) (lf 2483101701)) (node (lf 1351717) (lf 118761215164496) (lf 1351717) (lf 1351717)) (lf 50032947060803) (lf 2089211)) (node (node (lf 1695919) (lf 136354744451162) (lf 1695919) (lf 1695919)) (node (lf 95119232770189) (lf 828755799991205910) (lf 95119232770189) (lf 95119232770189)) (lf 123709085556881) (lf 3244321)) (node (node (lf 1253527) (lf 1130507969470382092) (lf 1253527) (lf 1253527)) (lf 99517816152213) (lf 15101304989) (lf 119853881704455)) (node (node (lf 990879889489084564) (lf 1130496975964553252) (lf 990879889489084564) (lf 990879889489084564)) (lf 141300197744817) (lf 16040911075) (lf 125355869159468))) (node (node (node (lf 188423) (lf 1144016568390074426) (lf 188423) (lf 188423)) (node (lf 125906229436549) (lf 7453160220494521352200) (lf 125906229436549) (lf 125906229436549)) (lf 44535388921869) (lf 140203773386943)) (node (node (lf 14026940557) (lf 1080990361923174502) (lf 14026940557) (lf 14026940557)) (node (lf 7449468967) (lf 8191291205416773091360) (lf 7449468967) (lf 7449468967)) (lf 1728659) (lf 3211569)) (node (node (lf 119307280507029) (lf 1130517865612050452) (lf 119307280507029) (lf 119307280507029)) (lf 104465954029718) (lf 15101321423) (lf 1026926278357811224)) (node (node (lf 10805829783) (lf 1130525563401519142) (lf 10805829783) (lf 10805829783)) (lf 1859779) (lf 62129856929895) (lf 1008916279774150728))) (node (node (node (lf 1155085) (lf 1117004871196311624) (lf 1155085) (lf 1155085)) (node (lf 11879637129) (lf 882806691161735176) (lf 11879637129) (lf 11879637129)) (lf 6376005711) (lf 3195139)) (node (node (lf 10403111059) (lf 16845717546) (lf 10403111059) (lf 10403111059)) (node (lf 62125695672337) (lf 8781623053369664536624) (lf 62125695672337) (lf 62125695672337)) (lf 1826967) (lf 3277151)) (node (node (lf 7969822190145161576584) (lf 1130534358420930582) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136902151184537) (lf 123710025212065) (lf 7084387479601361141788)) (node (node (lf 87045020344130017658339344) (lf 1130507971886301232) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 8412634141899923931268) (lf 1144046262788341934) (lf 1035947773143072858)))) (node (node (node (node (lf 548899) (lf 7379562422871689527354) (lf 548899) (lf 548899)) (node (lf 2885984291) (lf 1130525565012131902) (lf 2885984291) (lf 2885984291)) (lf 14564270277) (lf 2056419)) (node (node (lf 647185) (lf 15302557802) (lf 647185) (lf 647185)) (node (lf 837765199746654370) (lf 6125039689778361270292) (lf 837765199746654370) (lf 837765199746654370)) (lf 62128917192781) (lf 3293455)) (node (node (lf 6641530511650192507012) (lf 1130534357481406472) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16174686353) (lf 190221619118106) (lf 3473791)) (node (node (lf 1286173) (lf 1130507970812559392) (lf 1286173) (lf 1286173)) (lf 140200551866527) (lf 15504007331) (lf 8043618180232095678508))) (node (node (node (lf 4630814725) (lf 8265123232001670463546) (lf 4630814725) (lf 4630814725)) (node (lf 12148056227) (lf 1130525566756962392) (lf 12148056227) (lf 12148056227)) (lf 99739700883462732043010058) (lf 2056429)) (node (node (lf 2214731789) (lf 1080983764853407834) (lf 2214731789) (lf 2214731789)) (node (lf 1062946280693907596) (lf 972859989864153110) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 8855446076609906966728) (lf 3309861)) (node (node (lf 1253401) (lf 1130525561656688652) (lf 1253401) (lf 1253401)) (lf 828761849185206420) (lf 8265136760400524181660) (lf 6862963498122637312024)) (node (node (lf 1302559) (lf 1130514568150859812) (lf 1302559) (lf 1302559)) (lf 1153027620231119024) (lf 62129454243913) (lf 1080958476085968940))) (node (node (node (lf 9739988966106397196292) (lf 981890278997311552) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10847144907794593103878) (lf 828747002958528520) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 114912724082829) (lf 17249067257)) (node (node (lf 11879587985) (lf 1144050660230021222) (lf 11879587985) (lf 11879587985)) (node (lf 12819243183) (lf 8781623044573571514400) (lf 12819243183) (lf 12819243183)) (lf 119311307415701) (lf 3277119)) (node (node (lf 101715094462601) (lf 1130491477466808342) (lf 101715094462601) (lf 101715094462601)) (lf 12416622745) (lf 14967070927) (lf 125358553890840)) (node (node (lf 12819095707) (lf 138001058709546) (lf 12819095707) (lf 12819095707)) (lf 117111747289283) (lf 69826572574799) (lf 125358017249356))) (node (node (node (lf 81000834017446539126980612) (lf 9371927884122838220872) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416491657) (lf 101164197412872) (lf 12416491657) (lf 12416491657)) (lf 7449862223) (lf 3285391)) (node (node (lf 14161240211) (lf 16846143582) (lf 14161240211) (lf 14161240211)) (node (lf 11216124826914795126800) (lf 936859785516154954) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 14564368585) (lf 3359079)) (node (node (lf 50031738724379) (lf 1130496975293464602) (lf 50031738724379) (lf 50031738724379)) (lf 1126004372998078618) (lf 123710025113761) (lf 7379562406379015110684)) (node (node (lf 123705863954589) (lf 1130517867491098672) (lf 123705863954589) (lf 123705863954589)) (lf 15503843529) (lf 1974385) (lf 125359359426656)))) (node (node (node (node (lf 1597573) (lf 864793390150582330) (lf 1597573) (lf 1597573)) (node (lf 12013838499) (lf 1130525565414785092) (lf 12013838499) (lf 12013838499)) (lf 119311039013061) (lf 1859763)) (node (node (lf 647199) (lf 136354878619750) (lf 647199) (lf 647199)) (node (lf 102266259726498) (lf 936849887495585812) (lf 102266259726498) (lf 102266259726498)) (lf 101553901350691461298454544) (lf 3277079)) (node (node (lf 7822230220957885309060) (lf 1130488178260787212) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12550840499) (lf 9224371956933029675162) (lf 981879282806915079)) (node (node (lf 18143888187405) (lf 114359947362336) (lf 18143888187405) (lf 18143888187405)) (lf 1581121) (lf 129757741859012) (lf 864785693569187884))) (node (node (node (lf 13221568645) (lf 9371954898024021098554) (lf 13221568645) (lf 13221568645)) (node (lf 12148121765) (lf 1130534363252768862) (lf 12148121765) (lf 12148121765)) (lf 113813212455107) (lf 1941725)) (node (node (lf 3288473609) (lf 126459138883686) (lf 3288473609) (lf 3288473609)) (node (lf 3288719403) (lf 999900282681540634) (lf 3288719403) (lf 3288719403)) (lf 8855446076609906933904) (lf 3260711)) (node (node (lf 18143619768329) (lf 1130488178797658132) (lf 18143619768329) (lf 18143619768329)) (lf 12819308695) (lf 69825498701855) (lf 7527109335172172431384)) (node (node (lf 6375612447) (lf 1130496976098770982) (lf 6375612447) (lf 6375612447)) (lf 1597507) (lf 16175177957) (lf 1144050656337707052))) (node (node (node (lf 10268844169) (lf 1117015865775882304) (lf 10268844169) (lf 10268844169)) (node (lf 1368227) (lf 7674566185375712411656) (lf 1368227) (lf 1368227)) (lf 121510062301325) (lf 17249018097)) (node (node (lf 1204243) (lf 1144050660901109872) (lf 1204243) (lf 1204243)) (node (lf 16040452267) (lf 936849888569327652) (lf 16040452267) (lf 16040452267)) (lf 972894631594852500) (lf 3375433)) (node (node (lf 119307817394325) (lf 1130500273559961622) (lf 119307817394325) (lf 119307817394325)) (lf 1515673) (lf 9371954918371161129118) (lf 1117015863091527704)) (node (node (lf 14966841503) (lf 114360618450986) (lf 14966841503) (lf 14966841503)) (lf 125907840344261) (lf 110621361578709332299202606) (lf 123159530864736))) (node (node (node (lf 112710479093893) (lf 125358554316876) (lf 112710479093893) (lf 112710479093893)) (node (lf 101166882275464) (lf 828744804203675660) (lf 101166882275464) (lf 101166882275464)) (lf 16040730831) (lf 3211529)) (node (node (lf 99516339626131) (lf 1130488177992351752) (lf 99516339626131) (lf 99516339626131)) (node (lf 132503030849709) (lf 972891875701358672) (lf 132503030849709) (lf 132503030849709)) (lf 16711950553) (lf 3285391)) (node (node (lf 85232590957989897477251082) (lf 1130511268944838682) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 69823350956091) (lf 123709890896033) (lf 1116998271173656604)) (node (node (lf 123705863938193) (lf 1130534360165761072) (lf 123705863938193) (lf 123705863938193)) (lf 126457663258818) (lf 62129454063665) (lf 136354475704416)))) (node (node (node (node (lf 106663500726404) (lf 900822187169611834) (lf 106663500726404) (lf 106663500726404)) (node (lf 15235080355) (lf 1130522267282505802) (lf 15235080355) (lf 15235080355)) (lf 972891882211803272) (lf 17181909176)) (node (node (lf 1433745) (lf 1008926170412744794) (lf 1433745) (lf 1433745)) (node (lf 24741897609229) (lf 7674566193072293806102) (lf 24741897609229) (lf 24741897609229)) (lf 132505178595529) (lf 3244315)) (node (node (lf 1252017190694215698) (lf 1130494775330652172) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 1466531) (lf 14832853197) (lf 102261695397899)) (node (node (lf 86322065875085) (lf 10738270240) (lf 86322065875085) (lf 86322065875085)) (lf 175926222913568) (lf 129757741613220) (lf 125358554054700))) (node (node (node (lf 11074183301) (lf 1035930175990972474) (lf 11074183301) (lf 11074183301)) (node (lf 15369412773) (lf 7674512142180183867400) (lf 15369412773) (lf 15369412773)) (lf 119860459299010) (lf 210015244632158)) (node (node (lf 5436219409) (lf 139653278580842) (lf 5436219409) (lf 5436219409)) (node (lf 3154468903) (lf 8781442900588476366880) (lf 3154468903) (lf 3154468903)) (lf 14295916739) (lf 3244331)) (node (node (lf 48930482233353) (lf 1130500273425743892) (lf 48930482233353) (lf 48930482233353)) (lf 12819161239) (lf 105785658228184424664121374) (lf 8855274908481676066840)) (node (node (lf 4228112407) (lf 1130511269750145062) (lf 4228112407) (lf 4228112407)) (lf 14161584323) (lf 15906676909) (lf 125357211942976))) (node (node (node (lf 106507) (lf 8855473088855513284672) (lf 106507) (lf 106507)) (node (lf 11879637157) (lf 828752500516749320) (lf 11879637157) (lf 11879637157)) (lf 8707854107422429315212) (lf 17248952513)) (node (node (lf 10134659219) (lf 16845586458) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959783715651750) (lf 1071957877793341482) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14967054487) (lf 3178833)) (node (node (lf 101715631349897) (lf 1130517865746268182) (lf 101715631349897) (lf 101715631349897)) (lf 16711622837) (lf 53332689952801) (lf 1117024659184680984)) (node (node (lf 53328528777241) (lf 138000118644778) (lf 53328528777241) (lf 53328528777241)) (lf 117111747289221) (lf 132507192058031) (lf 131955623886960))) (node (node (node (lf 918820095555379332) (lf 136354744336460) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 58827831877675) (lf 7453250294686092181516) (lf 58827831877675) (lf 58827831877675)) (lf 1827023) (lf 3178765)) (node (node (lf 117108525703317) (lf 1130496974085505032) (lf 117108525703317) (lf 117108525703317)) (lf 12953460909) (lf 16711884953) (lf 3539313)) (node (node (lf 102814874558611) (lf 1130525562596212762) (lf 102814874558611) (lf 102814874558611)) (lf 11732696719620923834398) (lf 9445746397716005191888) (lf 1117015863359963164)) (node (node (lf 7084274890716363292816) (lf 138003608961118) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 57730333745221) (lf 132507057660081) (lf 139653279023230))))) (node (node (node (node (node (lf 286727) (lf 139650057355370) (lf 286727) (lf 286727)) (node (lf 8265006124671490523280) (lf 1130514569895690302) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 57730333745161) (lf 9445818464107209818288)) (node (node (lf 139271) (lf 136354073313370) (lf 139271) (lf 139271)) (node (lf 90068884532267569981440010) (lf 7674521155976508391444) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 62127843434569) (lf 3211535)) (node (node (lf 117108525670533) (lf 1130517864806744072) (lf 117108525670533) (lf 117108525670533)) (lf 132503030833297) (lf 1794139) (lf 3359103)) (node (node (lf 981886983952629915) (lf 1130496975696117792) (lf 981886983952629915) (lf 981886983952629915)) (lf 17114341567) (lf 15369789635) (lf 7084387488397454164012))) (node (node (node (lf 4630585349) (lf 1117004870256787514) (lf 4630585349) (lf 4630585349)) (node (lf 1315075282931302404) (lf 1130525566220091472) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 58829979623499) (lf 2056411)) (node (node (lf 113261375897744) (lf 1035947768177016922) (lf 113261375897744) (lf 113261375897744)) (node (lf 97318390243469) (lf 936849887629803542) (lf 97318390243469) (lf 97318390243469)) (lf 132505178579089) (lf 3277089)) (node (node (lf 10671546515) (lf 1130514566540247052) (lf 10671546515) (lf 10671546515)) (lf 101716973625493) (lf 14832804045) (lf 131948912394247)) (node (node (lf 990879889489084556) (lf 1130500274499485732) (lf 990879889489084556) (lf 990879889489084556)) (lf 141300197744801) (lf 15504007335) (lf 136354744074284))) (node (node (node (lf 319495) (lf 8265060184905422045248) (lf 319495) (lf 319495)) (node (lf 8412526040113556504708) (lf 7674521149379438624776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 42336231399437) (lf 1153061709118554334)) (node (node (lf 10805715081) (lf 136354877751398) (lf 10805715081) (lf 10805715081)) (node (lf 7449600047) (lf 936836690403262496) (lf 7449600047) (lf 7449600047)) (lf 14698569875) (lf 3244337)) (node (node (lf 88520954929289) (lf 1130525562193559572) (lf 88520954929289) (lf 88520954929289)) (lf 104465551376534) (lf 17114603743) (lf 1116998270905221144)) (node (node (lf 12819112095) (lf 137999850209318) (lf 12819112095) (lf 12819112095)) (lf 15235375299) (lf 69826572574827) (lf 109963243241544))) (node (node (node (lf 42334217805837) (lf 125358554284104) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416508041) (lf 909828288926007304) (lf 12416508041) (lf 12416508041)) (lf 7449747535) (lf 3219847)) (node (node (lf 12013723795) (lf 16845766704) (lf 12013723795) (lf 12013723795)) (node (lf 62126769446929) (lf 909834889216999492) (lf 62126769446929) (lf 62126769446929)) (lf 122060287918230) (lf 3293535)) (node (node (lf 7969822190145161560200) (lf 1130491477735243802) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 34638576050203) (lf 123710025179345) (lf 7527109337371195686940)) (node (node (lf 87046200935750735069642768) (lf 1130511270421233712) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 8412670170696942895236) (lf 1080995317645164718) (lf 119858847891546)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7527136375461634375738) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2886000675) (lf 138001460822078) (lf 2886000675) (lf 2886000675)) (lf 13490495625) (lf 2056403)) (node (node (lf 253963) (lf 131956697890928) (lf 253963) (lf 253963)) (node (lf 95669055742114) (lf 7231844334202947633172) (lf 95669055742114) (lf 95669055742114)) (lf 62128917192777) (lf 3162391)) (node (node (lf 7822122132367603810436) (lf 81373255860236) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 132504104607889) (lf 122610379350171) (lf 3539327)) (node (node (lf 18143888236565) (lf 1130511269347491872) (lf 18143888236565) (lf 18143888236565)) (lf 17114325167) (lf 1035953273856082082) (lf 837764095804915756))) (node (node (node (lf 9463472261) (lf 981886980462428218) (lf 9463472261) (lf 9463472261)) (node (lf 15369281699) (lf 130856380121176) (lf 15369281699) (lf 15369281699)) (lf 99740291179273090748661770) (lf 2056413)) (node (node (lf 3288473613) (lf 1144034160576118874) (lf 3288473613) (lf 3288473613)) (node (lf 1062944631225090188) (lf 7674566195271317061658) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 8265082710607389065360) (lf 3162407)) (node (node (lf 18143619768341) (lf 137998105378828) (lf 18143619768341) (lf 18143619768341)) (lf 99517749035156) (lf 1826911) (lf 1116987275788779544)) (node (node (lf 2214846491) (lf 1130517866685792292) (lf 2214846491) (lf 2214846491)) (lf 1153027620231119008) (lf 61030076604459) (lf 136350985437228))) (node (node (node (lf 79791760533807327459983364) (lf 8855419045659984740416) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1324114368157466630) (lf 6272613635771236352008) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 112713566560397) (lf 17249067249)) (node (node (lf 14027071633) (lf 136355548889194) (lf 14027071633) (lf 14027071633)) (node (lf 16040468655) (lf 1071944679627227168) (lf 16040468655) (lf 16040468655)) (lf 121510330671253) (lf 3408193)) (node (node (lf 119309428007063) (lf 1130493676490096662) (lf 119309428007063) (lf 119309428007063)) (lf 16711622837) (lf 17114587355) (lf 1117012564556595224)) (node (node (lf 14966579355) (lf 1130507971483648042) (lf 14966579355) (lf 14966579355)) (lf 125907840311491) (lf 69826438324327) (lf 112162266497100))) (node (node (node (lf 95118293082253) (lf 1117015866312753224) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416589961) (lf 1071957875511640072) (lf 12416589961) (lf 12416589961)) (lf 14027448523) (lf 3293443)) (node (node (lf 7748434236364146507923) (lf 1130480481410842632) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 91882494649641645491191824) (lf 114361558171728) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 16711885013) (lf 3391851)) (node (node (lf 50031738707987) (lf 1130500273828397082) (lf 50031738707987) (lf 50031738707987)) (lf 1126004372998013082) (lf 141302345490593) (lf 8043645193033766928412)) (node (node (lf 106113677910169) (lf 1130522265537675312) (lf 106113677910169) (lf 106113677910169)) (lf 1892553) (lf 62129856913489) (lf 1035951071677956192)))) (node (node (node (node (lf 1335443) (lf 8855301948771138011194) (lf 1335443) (lf 1335443)) (node (lf 15235063971) (lf 1130534361507938372) (lf 15235063971) (lf 15235063971)) (lf 114912455598217) (lf 1728691)) (node (node (lf 647215) (lf 16644735082) (lf 647215) (lf 647215)) (node (lf 1417261) (lf 828747003898052630) (lf 1417261) (lf 1417261)) (lf 114912858317001) (lf 3293463)) (node (node (lf 1237015) (lf 87970325725196) (lf 1237015) (lf 1237015)) (lf 12148170915) (lf 9224362949183415074970) (lf 918836583665713159)) (node (node (lf 88521223397525) (lf 1130517866417356832) (lf 88521223397525) (lf 88521223397525)) (lf 35738356162593) (lf 129757741858980) (lf 8043699245025388494892))) (node (node (node (lf 10000375941) (lf 125356808683578) (lf 10000375941) (lf 10000375941)) (node (lf 11611185285) (lf 5903588682303826657288) (lf 11611185285) (lf 11611185285)) (lf 981897982156300482) (lf 140754267504860)) (node (node (lf 5435957257) (lf 1080990369707851878) (lf 5435957257) (lf 5435957257)) (node (lf 3288719399) (lf 828752502127362080) (lf 3288719399) (lf 3288719399)) (lf 8855446076609772716176) (lf 3309863)) (node (node (lf 48930482233367) (lf 1130491477332590612) (lf 48930482233367) (lf 48930482233367)) (lf 12416508055) (lf 69825364451407) (lf 8043618169236979400728)) (node (node (lf 2080595991) (lf 1130500274633703462) (lf 2080595991) (lf 2080595991)) (lf 5033730115) (lf 16175177933) (lf 102266661847098))) (node (node (node (lf 13490069641) (lf 125357211336768) (lf 13490069641) (lf 13490069641)) (node (lf 1433767) (lf 720650714149552136) (lf 1433767) (lf 1433767)) (lf 121509793800333) (lf 17249018081)) (node (node (lf 1543675923) (lf 16845438984) (lf 1543675923) (lf 1543675923)) (node (lf 12819226791) (lf 101166076461092) (lf 12819226791) (lf 12819226791)) (lf 990909030104334484) (lf 3195211)) (node (node (lf 101715094446217) (lf 138001058545686) (lf 101715094446217) (lf 101715094446217)) (lf 2039993) (lf 1843297) (lf 125354526982168)) (node (node (lf 8191210140627843104918) (lf 1130517867088445482) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 125908377215173) (lf 110621361574202983892762670) (lf 15302557876))) (node (node (node (lf 112711552835717) (lf 136353670594636) (lf 112711552835717) (lf 112711552835717)) (node (lf 101166882259080) (lf 828750301761896460) (lf 101166882259080) (lf 101166882259080)) (lf 1695947) (lf 3227913)) (node (node (lf 117108525670547) (lf 1130491476527284232) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953460911) (lf 8781623070961850581072) (lf 12953460911) (lf 12953460911)) (lf 15101272217) (lf 3309935)) (node (node (lf 85232590957989897410068490) (lf 1130514567479771162) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 69823216705567) (lf 141302345441489) (lf 9371810766343270563868)) (node (node (lf 123708011454621) (lf 138001461477438) (lf 123708011454621) (lf 123708011454621)) (lf 1646665) (lf 1657386792662138960) (lf 15302295658)))) (node (node (node (node (lf 1089541) (lf 9371846811632964010042) (lf 1089541) (lf 1089541)) (node (lf 12013887651) (lf 1130525565817438282) (lf 12013887651) (lf 12013887651)) (lf 1663051) (lf 140754200232120)) (node (node (lf 1695889) (lf 8855446081551400173658) (lf 1695889) (lf 1695889)) (node (lf 26941055082509) (lf 720658410730946582) (lf 26941055082509) (lf 26941055082509)) (lf 132506252353743) (lf 3277083)) (node (node (lf 1252013892092182534) (lf 1130496974353940492) (lf 1252013892092182534) (lf 1252013892092182534)) (lf 1466515) (lf 14832853149) (lf 981890277923356679)) (node (node (lf 121506572230805) (lf 137999447556128) (lf 121506572230805) (lf 121506572230805)) (lf 106115691389105) (lf 1892455) (lf 136353670332460))) (node (node (node (lf 13221666949) (lf 8855473085556978401338) (lf 13221666949) (lf 13221666949)) (node (lf 15369281669) (lf 666607518621007880) (lf 15369281669) (lf 15369281669)) (lf 119860593516738) (lf 210015244632126)) (node (node (lf 9731940489) (lf 136355549839472) (lf 9731940489) (lf 9731940489)) (node (lf 4228243499) (lf 936849888300892192) (lf 4228243499) (lf 4228243499)) (lf 14295916691) (lf 3260715)) (node (node (lf 88520954929301) (lf 138001058529300) (lf 88520954929301) (lf 88520954929301)) (lf 104465954128038) (lf 12913288357382577569822) (lf 1116994972370288664)) (node (node (lf 6375596055) (lf 1130514568285077542) (lf 6375596055) (lf 6375596055)) (lf 15235326147) (lf 15906480301) (lf 105565196730432))) (node (node (node (lf 221195) (lf 1080969471202246720) (lf 221195) (lf 221195)) (node (lf 12416508069) (lf 7453223270889304653832) (lf 12416508069) (lf 12416508069)) (lf 8707854109071898083468) (lf 17248821441)) (node (node (lf 10403094675) (lf 16845635616) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 1071950177185366058) (lf 1450033) (lf 1450033)) (lf 1777815) (lf 3391835)) (node (node (lf 119307817394313) (lf 1130522263792844822) (lf 119307817394313) (lf 119307817394313)) (lf 136901614280857) (lf 1585320401457315920) (lf 6862963500321660567580)) (node (node (lf 53330676293661) (lf 130853293113386) (lf 53330676293661) (lf 53330676293661)) (lf 125907840311429) (lf 140203907735759) (lf 16644735156))) (node (node (node (lf 918828891648401540) (lf 8855473095452583051340) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 58827831894059) (lf 828759097855049740) (lf 58827831894059) (lf 58827831894059)) (lf 1958095) (lf 3195149)) (node (node (lf 99516071190661) (lf 1130500272620437512) (lf 99516071190661) (lf 99516071190661)) (lf 11879686289) (lf 123709622493385) (lf 3252619)) (node (node (lf 120407060603027) (lf 137999044902938) (lf 120407060603027) (lf 120407060603027)) (lf 11732696719070832476190) (lf 9445746397716005191840) (lf 136354743943196)) (node (node (lf 8264866511433774596240) (lf 16845832296) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 48933166948361) (lf 141303419117745) (lf 126455917658214))))))
set_option maxRecDepth 524288 in
private def p25661 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19cc0268a0302620cd44b24b9997062e625d4c19916c12e46021812d027e0134011894897072e0c5da890c97072ea416b89c9172e023c15389f5054a278410782b517222e0a5dac26d14052ece1748b2b04952ea60ec8b97011e0a9c31586290c4a0e4c1a883b2972f24c4047830317562684056805d0c5a2ecc4f082af172e07540e881cd146a25944c08ba9026a2ed25d4c04516e22dfc5d48099057a09744e44b97811e0c0c16686290c4a2e5a5dac26b12192e5e5cb8392976724c40478303175626840568b7f059a017414b86290c4e189415082951366005c00d802b0cee26040c880690cfa198c34c8bb30726028c0ea81d1087e28d44b28a2301b614240b94bb3811e2e5c181c62d0c520ab415882d3175d01ce047862d0c52189404d809d07260c0c03982ad17630ac45d7c213052901ce04786290136189404e8393060627d41ca809f052e18ac3138073018a030405f843b145626841d9890d14462dfc199804300c6272415b86d8975b1c0c3434bab838e18a431282cd07460e4a047c08f14052ea606d8045173d2e365c6868c96d718ac314862516d52e9e31486250726029c1ca846103ca2e9604c87610d452d863148627030d023e5c289e116c2121c4d0808f13ea0cd419989651392011410782bd04d209bc12589b3121a1abc01280b3026a2e2e33186730099121e3148625038e0e841c9408f970a2784047829913660a6c4988039056a2d84314862713422dfc136890d090e063403d809b030e0cd4199898112ca272406d820f1715121e02180b916fe0ad4030848703aa07440e68a3512ca26045b881351747036c5d0c099173f1a243358b938d26046a243c2b500c218a43128393066a0ccc1ca8965139204d410784868cef07345b2448781722dfc02381e50d461a9435386630cd619b434286af0cee1b2404c824d00a60134178859f090e009c5158b0d142d2d8604e8b8513c2023c16689f5053226cc14d8931007201ec16b89c9041e0acc19a896504da24345c889a1033206845b04b91808e092c35786630ce602d45bf8b8b026a00040264b8b808e04d408c824b0d2a1bd435a4b619302036c0db8047129209b44868131004602d438ac119009a1a7e34787010ce5023e5b08b8b0d3e2e4c0478b851722278234fc6270e2a023c5c289e1013607540e881cd038e28d44b2898101b61a7c5b74b9d8826016a5cdc44108592e664d083a114052e465c88964972f0e7c5014b95889a10ea5c5cb611716023c314862512ca2e4c1c982d313c22e465c88b6781aa036c5b34b9386a2280a5c8c0450c5218941c982b305ae048c4e48b8f8d2e083c5c6c24b0ce21ada5c5c62703aa073451a8981171314245b7470b8e161bbe38286ee970f1adc04c86710d192df6314862716f92e16314809185a60a42047c08f170a2602047cb7f134206b404780890c52189c0c38197031a06644a48931005201a433f86670d8a2dfc4d081ad01260224314862501220e4c1ca83a305d227d25bfc1ad0c52189c0d781b116fd2e06107824a812306b404980910c52189c31280a505ae0b4c5c089c913c228d4107855504961ad43368695170a26040c580d501ca037c4b289490362047c4d081330ad228c25c2c1b717072d844b24b818c52189c0df81bb16ff25944c08b7d81ca062a5bdc2e916f302645bbc6c30ec31c0434246d98c4e02f417486c30cc61a1404c846316dd1a7e4c089a116ea2dc402f862f0c52189c28487a30f1a09fc3b08173034e069434d869f006e01fc333866d08821a1c36c842d01320edc05d8a1708a628aa5bac18d031e06444a4893116e700dc03d4b718c4e11a45b7cb3114452db61ab861c96d702740648b6987660e4a5b3c98116cb18a4313818a96c70ccc5014b61866a280a5afc60d0b552d76314862505b617ac051839296b718b4315862507060c2c301860b16b311d42f546498c9e176432443d387a62d5e29384d096ab13bc30f421b8436087430c4b5386120eca5a8c12506852d3e189832a969b195430e4b4b8caa186a5a4cb2500390d7e25c84ef169103ee07d835e96930424269435f862a0d7c1954b47897213c429480fd09a52d1632c83630c3d2d0e3128648968303ac30c436f8c520db41b78321051d0bee18782fb014d2cfe00b80190b1d2cf611082d5051d2cee3068b008e0f0b4414745f78a4e16ec1ed8458896f18f42fb87070e121be2256c4ad013e12da59cc64d0c392cde008801907c5085610a821306e12cd61b6837104262cce169828e864b0c94070810c966311dc1e0843e965f0d6c1944b2d85da2cae35787010d850dc6314837082a3031c0a8805a96531bd434a4b27862a0ca2592c215042e1862591c479087d2c86067815f0837106c02d4b1f818e07140a381fc963b180430582cf163712040534b198a46116a58bc61309cd188e32c86228927118c24945618a62158220cc0c702be106402d4b158a0e18945848b0e840f148c22f4201840e026c1004b138c4a18a4422457b8af615d431b4b1188e612d404d8554961f2414284890a961b11c42058b0b87720fd2581c47116052c260e4856d08e61552583c47108260fd2582c0cb082f105c02d4b03882612d2119c24504660072580c52b0c6d0a3610c828c95ff148c31b4afd84b20d0a57dc7090e0d12fe25e84bf003921ee245848f10f5) (q (ReplayFast.packedGroup 6 0xd0a016c02f008e18b431489a70416093435886670cca2c1c00d83b5052a003c155802d00fe114c4f3456996c628a404389b7058a011c3148569014206b40e6896f00be0264344866b0d6627cc2d0824d0412083c14a89ca8ad304cc04389b716c62f945f389cb0ad22c7c5f04569841e0b14023892316fa25bc51482c5008e1acc33586890ad202625f3c6290c4a0b4c14882a507260d441384be58c52017c030896f13962d941698be3802e0a525f0ca29058a011c04c86890cd61acc023862904962e0410489cb179f0b4c14a4b1f963e2f3c5efcba913112c7e0d781b112de2df44aa4923849a1ece2d089f28267021c4db8303170a272c107892116c628a4162804704961acc3358689026601740d681c7013202b44c441338f6627b44db8303170a272c10782c5008e092c35a866d0d2a1acc33586891242017451486270c4a18443078133013202a405689891612248c1a1835506a208142bc84e69453189c23589ff966227aa491c92100ba189c3128b09019e27c42368099015623fc23889230706029a491cb7d0c5e2c7c0d4803108260542099c6270c4a04cc5be896f037606bc4f88b0913111ece4db8303170a272c10782c5008e092c35a866d0d2a1acc3358689124201740588467013206b40998b7d12de15a60dd84e513e104ce0d689b7008e18a43128611068625545e7835506a206c40df8b65072626244f880d501be027449e8205023e15a409989ee810f2d8c314862505ae021c1818bdf13fe06b41c98351067a09644f1862b07660e540d6808905820184313862512460a6c17486c30d8a198c33386b90cfe1ecc58480cf17b2029c5b0819708de0634034800300520a0c2d789428f6718b431586070f6617cc2f88a288f6718943d587b30f5927fe5b18bdf010e0c0c5c282d70c5218944ff81c7090e0e4c19e89e312460e54313862517c21184233846d014e033c0fd8555144d1ece2e787b293ff0b5c31586290c4a0ccc1d98393067a07544f182c100c2248c14d80af13fa255c236804501321a1433186c305da17c44ff4be180c20a6c057800697bf021c1818b8517752f76313862508ce11b44eb8b0913b52f6e06a80db0cee25b25e9cb3112ed1b2e026800102310bbe17780988ce31c0c3624087810e097c04382d716fe2d8c33881ad03aa07440e681c704c2255c36589e297932e7c04c46cb97aa1b2a5e1c6ff0d252176312886310be173c42e4b9f8d261bfc34446cb9202011415d80b5131625c45e1813501b62e7a338c2d716d2021c5bf8b630c5618a43128393014e0e541d9833d17522f2414b8bd285df1a3417786710d952f4e5e9847d17b32f644be81bf12952f660db81bb12c12f4e4f18bd508c2001c238826117a5001e15d862705d22dec3618007008a198c4a986b916620a0c5ebc5af12b52f5602f806112d92f4e05e80b5120d2f2610880390c5a1844307860d00fe2f2c19580ef048e00741e78594810f0b5c5bf8b630c5618a4312808707260e54199833d16d20ecc0538ba9179227344ab89e312e20b040db805f08c201145bd80bd17a311c44fd4bcf92de06dc4aa4bcd92da06dc4a94bc993c62f244d44bcb83422dca5e4c29913992f1e36b842e978b1c04347408785ae2dfc5b181ad03aa07440e681c7177601841608087134e253c4b48983136202e42368ba3026a26a413388f8810f2d8c16b8b7f17760b0403081c703a207540d68087131225544f8846d17822f1447f4ba3808a2e8a5e2c26713c52f060228025016604d43d1c04d0ec302643b08672810f2d8c16b8b7f177608340e381cd03a207540d680a30c5a0aac14c83331782189c04380b9017a1e8c4cb8b9513252f06160806117821b0c33186851787255c4fe804508da02625e0c2c10c4e0bb42f9895713f601143d18b9513f12eee19989cc973317c44ee47a385820184313846b0b5e1e8c14186bb0cce1a1c04c80b912ce14244cd4b698c5618a4312809b01822da25bfc62904320a525b1cb6300e52d9e20583e4811f08340308453089a285c511802d076e003a039cb67136627241058047011e0a5c31686290c4a01cc0448093035a2dfc4d08bab13ea0aac1698393172f0e545d9407396ce26cc4e4820b008e2e5c039808f173227d416682a313c2018415e8bbb1782092c35986ff0d12029c23080989783023c5cb82a313c20af4030804703aa28d45b88bbf81321a245dec66b0d662e025ddc08f173227d45d589a1016624345da81d10c2209bc1a14bb5859a18a431282fd07252e665b389b31392082c047862d0c520b7c15582d3052a005c33b898100be2e645c880b91342121c5014b9985a601cc2308b71014e075451a4b91856e011c5c6cb8d01312e0e359824a96cf2e5c04782a5054e27844fa8061056a2d9c0d681d503a2071c51a896513422dc402280b901321a2433586b316c62e044e44b67973204b45cb8b8313422ea44c08bb5121a010c04782a713ea0a944f082b51722198c34786af1702272419e896516ce2ee60db811897232e640968b97011e0a9c4fa8bb5121a02d40218b8313420a944f082b5052e18a431286110ce61b0c0268b9105d2008c1ca89490726054c5dbc2d706852e665cb808f054e27d45da890d016a010c5c189a1054a278415a80730c5218945cc839303fa0b5c0d089c912922e0401186af0cc6) (ReplayFast.packedGroup 6 0x2c1a332c197005a021c5b1862d0c56183430185ab0c1a18b42cb86648ccf0d441c946658c4e2cc451085f10b4222da331c0cf074315e410242e1817202d447b4197805a021c5b1866d0cca065c2d7866301720b841d0866a85c3198c3368197041e2d8c2d7804700c600b415d862d0c562e0435886670d760a0c17082e50c06217a331cb63032e16bc4b186650cda11ac031802d0576021c33181ad036206dc43f829b0cd60e84316862b0c1a180c2d5885b05c623142d0892f175225fa42dc62510b621742e5886090ff083c02382830f031aec33386b1170119ae316862b0c1a180c2d58be9133d198e1078b90832f258c332866d008e2d8c2358063005a0aec3c08b8517da065c4c381b101321a2433586b30cc623f413689dd134a1684105824c8cc7011c0d880990d1219ac35986850cc619cc09a804d000627742d0824c832f2d8c016853500c611ac336866512c61e045f6887f170a2f6c02382bb010e18b4315860d038e121c1d0809d06aa07f45e68ba9032e247c49d829f134a09b430185ab13ba23f42f885a102621d625e6c063179a2fbe04c86890cd61a4c0914bed970a02a405c80bd016a02bc4c389d711fa247c0e383a102ba00bc02d807f0942081243fcb8517da06c45e6887f130d2fb602382bb17322de243fcb85039a2d9406f893b16c2063402382bb0c4a2ea448f802900d219f433f86630cce1abc362825105da17142e587b08f03258c332866d008e2d8c23580630a6a00b415d862d052e0c0c3c082ab04da277447e85f1016a2de40d681b1179a2ea44c347818606258c3368b6308d6018c29a802d010e18b431586290c4e183416982950bae005c104867717d62e4405c89670c0616ac4cf85f10b4222a43c088c5084e01e443f4beb836206dc4b349638cda2d8c23580630a6a00b4043862912c6254c16982950bae005c104894d0cee02e44a581af1721258e2d789628ce319c417649638c5a18ac30686030b56258c5f4c5f10b422312332c0870a6a19925f3cb2109cd246e14c891a82a300c40a848e380460132336c08711c5175e3088487068514d6043866d010e175c29a8be1137d2f96381867e96f32de41764be18c4e2cc229acb630a6a175c31385a1166228822ebc1d116fa14d40438b630bae25ac2d0897e8baf175c27288ec972b1394513484d89ca24b22ebc53516c6175c2d7862d0c56189c3128509115e172c30188ac8baf07445be8bd50a6a2d8c01682bb010e189c4da896d008e2cc427285d713a6276c23581bb0a12026434386890cce19ac34d86d70d6621345ca824a978f172c2e288ae972b0a5c3138b3113a611ac316862b0c4a0024006820b02e610cc21689a5031a17142e780671162247c3038b1f818a22d601c807a909b011c23582bb01321a1c33386d70d0a198c3618b9105da00342e284328a6b07445be8b63005a0aec04386271662139429a866d136a276c4b689d308da1c9e03185d7008e139445a46f38de602622ebc0a9017202f405a80af130e275c47e85d7123d1bce344866b0d660942336c62905a60a4414a822b0cd914d60e884e516fa2d8c01682bb010e14d437985af0f5625ac39389c48f570184023820f02660a0c35887030d751c9e5b18087005a1bcc2d786270c1a1424392c5ab114d1bce03081d109ca189c5988b7d12ee26fc50f81bb041e11b45c880a9017202f405a80af1326286c48289270baf051c2e9c02f173914d603084e50c4e2cc45be82bb052e0a6414d85d30be617c417182e50a6a25dc4df8a1f0376011c099846d170d14d6313846b0b5e1c9c29a8047172a1c9229ac46b0b5e1c9c03087ab0a6a19ac3598133138d14e60fb83b28a6b189c34486f30132175c0dd8535036a14e44b48979113a259c4268039018a07dc03d472780c224b44d889c5144e00e402380c500fe04cc22084530d62285433383b7178d174e2728b7d05762c7c23585af0ba61bcc33586b30e4e271402381328e4f18b431586030c4e1c9c4568133172b14244b54b1f85360a6414b806109ca189c5988b7d0576249c4bb89bf135a287c0238133007211b40dd86b10d66199c335869b0d121bcc04c85d3017a09f450d862716622df44bb82bb018a01ec272818d143e11b40dd809902e202e406c89931796250a226c629089a2312583c9bf120a04cc05a8b2c8f57018448e8915125a1eac09949f38d0a1c0433e49e7805e01ea420c6290c4a21042e3883c8f0318a431388a9107e05b43c0493d8c5e248c02d814702820692491c62f005e00c40d4408588de021245ac25113b61eae35981bb0cd61a2404c466d866a09c22b4c209052904ce107824c805b021c5b18133005a07445be8be712de272c27289f1136e1ecc313860d166227ac2d585af0a12229a042c627172900b62b480a9011204cc5b18087136e0b140238955005a2f9c4e5820f010a23fc0598989175225bc12580db0d6a19b434a8119025a04c44f1893d074206840fe4085810e2d8c099802d17ce15a405489e3005e26dc4e5820f14520b14023862d0c5618a4306826d0c0616ac4f985970556168403f824d0d6619ac379808513da17bc3d585d3089b09f441f4085889a27ac2d788b4805b25542b480a9010a04cc5b18087136e0b1430680a1039a071c4b7898901b602ec05989ed11fe199413685ab13e6168401646658c22))) (q (ReplayFast.packedGroup 6 0x1c7401686250c522ffc0cb86db12de2fb44b58047056e199c1c98b5d0146071c2cf85e912ce09442f680b91659199e38e802d0db625bc5f6896b056e011c5c88303032e2ffc3158629072a199c5b483b3038e029c23d847512ee25e403180bd10fe0ba44b686c7052a1bfc1048b828ccf25ac15b804717fe189c3338487035a07544b3897d01722cc44bb806308d22dea38ec02d0c221894314871d17fe1cec3ab8b7d039a199c1c9834305fa0c2c12c87ad0bca2ff43d447a5873e25c23abc02d0e3a18ac3ab82fd073e18743d74757805a1c745d5896717fe184430686250c5a18a41c981d112961e941a1835504d209bc47a8597026a1d5a3d2c62917fe18941c981d512fa07444a581ad1756259c12e826517d62dfc4b488f516c625b45ea846d05822f0239dc71d17fe184430686250c5a18a43d882fd072607443d2883d06851c7638e86110c1a18943168c1912e61cec1ba87a5067e20f612e859711791e963128c0a8e7730643d282fd05e60c04308883d04b21cec19f483d8c4a179442d89808f4b30644b9871d0c221834312862d0f620dd43ca8351067e09742cb87a48e771834134862d0b2e215c17e87a48e3b1844314878f05fa0bcc38e8c050e7520de2d5878188fe17a239dc6290f0225c238ec6290c4a0e4c0e6873a805b18443128629005a2c4c38e883717fe305c5be81cd0cce0e4c1a1830b04b2210c41e85e517f9305e41b871d005a1cee4b88bab12ce18a41aa826f066a305c39d48378e3a00b4306862d0c5230644b882690b2e20da60ec25d067d30663088c0596fa0d045be86110f6f098c1a3471d805a18a4602871d18261e061a587b68e3b25c44b7802d180a25cc3148b13052e189c312862b1832027405080a50e3a25a414c829f12da245414982d50026260403f807b0c7625f42aa878110860b8c40a81f707611e06315862d0946181a38ec02d180a18a414b825f12ea25ac4b9896f057218a438e871b0f0225b260cc2b90c5200b438e871b052e0a444b6829912d2097c4b58781841e1e041434c05852e18a45c28bff0db625b44b88355090e0cd4602873b12ce305e4a5813511e91b6e5ff81cd16b6199c4f1402d8c221b6c60b8c19126a0cac0168625100d30664b88c178db62ffc33381cd11b91b6e36d88e8982327dc12f826313560a644f24c0d97c2281a604ca0708d628423dfc6290f7d25d610982928f7f0a4c148801701422d9236dcc1106e618444ba83750f7e302414b86290db525d66088373052e18a46068b7d0db725b436d88d184120a4a36dc2970c4e1894315862d0c5225b414982910026006c1098219013a029415982c905aa10fc4b4896b12de26044bb829f008e092c031846b122a1adc03f86e908821a3436d842f076e25d422989790c0e02f42f9809906ee2342608cc11182e0dd460c4c1b8802009c0284c198f7e25c260bc3730c4a303460b8c0b0c2218941948806982f25c431282970c5618b4134835106aa25bc430829b05c60e5c48a88d112ce030401c860b038a01fc251820498232df41b98c0d06ea304260ac25f068d304e5be8611068130465be861106821efe1a587be981f070c5d447bf86a21efa606c6110c4a0d04605c35711a530265be8340980f2f2c1d94c0584de09b44b7829912d12df60e58b7c9803189c3148c009807189c3148021004624944a08c0181be06740c4402d97fe18bc31386250c52073449a818716b6199c1c9802d00ca06ac5d589e297ff0b6c1668196805b07345be89350c221894016830b05ee0e7c195834304b2200c2f287ff17fb172c5b1402d839a18ac016892105b62ea45fdc66707652d6e0e68b7d0c22189431482df032e0b6c333839316b60d0a5e5c0c11795244609a8131126e2ea44884bf992da16bc4bb4b6b8136031c5b54b0f961e23d25fbc48d084e286a5fac6270c4a18ac3168b0909022fce30585e897e3036c2264b9197222fb416f819705b61844312862b0c5a18a41a181d107260ecc23f85e904ea09c430580c7028e00cc5ce4bef856a0adc4da4bed85be065c16d862517d62d6e12c8b5b0bc92fae12c8b5c97232e1416f86251722065c16d8487066a199c05181ad039a07542f585e917aa17b412c862712a226d44c289c5008a0ad405c8b3116f211a44df4b7388d214d249ac0df0ced065604d8b728327064c0ca8911031e24520cac195032224d20c9c93712ce064c48c4b9186aa2fbc5f68beb05b6121c5c286671722026c05780bd017224642e9899697df2fb45f582db090e2e141708b9185b60adc02386250cce028c0ea85e90bda07345ea8b9116f22f3423489da8ccf1894314866697230b6c15b80470c4a083c5c884610bd617a42cf85ed165a04ca5f6cbeb05b6189431481ad0ccd2fae16f819697d3264c0d8895a97b72fac4a581af12992eb60d68987035e06c44b68b7d12a5246e04c8bad0d751d663ac891b123d2f363138b079662274a4b1c2d30c520a541048b9091c7008403548c592a624ec47e88b7826204623acc29f05362692358c04711c519b62d789be8cd7189c2358534889b01145f74197810e189c0cb844d0a6b2cc44df444d8a6a021c308844d0685199605e8098889b011c0cb853516c600b415d80870c5a18ac30683550cca09b430185ab17c2256c4828a210be216843ac81351326121c16989d3089a) (q (ReplayFast.packedGroup 6 0x4d405980d7035a2f24341896f049e25a44af871512d9093e09a80b301ae06b405180a1008618941058c270d960b1437489810d6e093a341c1ad17921a0c09a80b30086237434787010ce61eb4490802100992f2609a80b3056e309a3d6c043026a06b446e86950dea1ad434787010ce602cc05180a10c4a1eb4613804d058a000c01287bf049f093c2cf85ea96bb064403447bf93c2257c4d947ad826a06b40598715857a309a340c6810c5e076406b81a70d07010c09a81ad0d06237434787010ce61a5437a86b5026a02cc0d680a30142010c3128c27009a0adc15e82c5000600945d7824f1706167c2f589e08d0704d405980d7035a028461382b7057a25bc5c1896c8d03035c0c68135022e06b4021862712d6017c06d88dd0d261bfc34e81730a6a1844284837d938a07541a340d7835a028c05086270c5207340e781c318420df43408b5d137627144c28c39187626d43df8295052e005c00d8189087e06344df806301ae0e5c4db8c1917061bd448e868300d1035e09a8c3916ba07943d886a701ae1bd449c8683180201a448e468181460284312883d181e1c54340846d0b522dc238ac62700c2018c5834681907a0df40e181cd035a010c34089cf130e02cc09a87ad01321a2438a86ff00022e4a3d6c83d0146028431282c70b52278238ac37d038620f44c3813501662e2a340c37d038607345be81ad0086189c3148c290d021eb409a898b131a310c49b82bf0042037c04c81890d0a0634380867d00d20a6c61a468198520df40e681ad00861a040008c0302320afc5e4468198520df40d680430c4e18a4340818901aa1c52614c1c3009202cc17080ab18662622340c1c300921a0461481cd0d0231140d687a380861e8a622c2bf056a2792340c1cd035a028c05080430c4a1a046198b8b01320afc16085a914212e2e0218b8a988724646008936986705a401481c30146028431280b3016e265c48c80851866264a340c18d02d200a40d6804301561a0413d87a28d0302ac1be81ad008601a434086ff0d260482607c83d06fa070c0e781cd035a010c506899b13b602cc03082bf1886026434286890e021bfc3518693181e0e5c4fe826313e1310e0e78627187f30fc620cb31143d30fe05180a10c4a11ac2d48a34987b16bc50f4c3b984230e45b9837d0386261409a81cd13762d740d6804300c20afc3d14c398042008c48e8c0112712dce3138b72986f0b1c4f04c3584c62622619c5af0db62682618c39705e1269641e89cd04be26925e0cbc11349305e4d9825f14050df65be81cf12c2305c0e689591842254441e8953057e070c4a680b3035a010c03080990d161bd43668c2f12ca18ec1be839712ae098c4aa4c2f81460284616c6250b5316a42f54c2b8aba1252614c0b305c226222b4c0a10c522e041258569130d309e02186cb0dd21adc125800900061c52612c56913b51b2e021867b0d2e1b2a611c46d16e130865be81cd0c2209241a34c1f9662264a60cc695035a010c09a8120981f06b402186270c5204d408c81e501aa303a5c5cb8b0d09305e31384691662256a607c18d0311302e2348098978705c446e8bc30d39301634682810dd21b025d7c629134e2ebc4e54bfd859e17aa5f6cbed1301257e109895e97db0d9c4f04ba5859226d25c1c62905460a425bfc9f301312da6167860096bb02cc0558985181e247206bc0d901ae25ac5be8950965b272c1b389e493330f2c119495f8c520a8414947ad82621eb20a1c6df028520de3068625106d2446098893e91bb036c08c48bd8c4a18a40e688b5859a0e4a43fc7050131215e5b280df035520f6314866e82c32df43088161126a0d023d8c043016606c40f2811917861a923d7c6270c52061c3178b6501be06ac0328b7d122224cc3d6c13b12991ea606182a711691e565d5896e8cdf08641688294801f1b0400786e90cdd1c765d281e88e0b1bd434546df8dbe253409e88f28dbf04e409b88f68287257c4cc8135121104fe3158143027e0eba36dc5fb0bd11b1638286de8ce325cc5be895884a3255c016cb7d12e100a631386250c5200b438e825111ba2df436d89e512b20114014898d017206c433880a10146073c50686c5139e0a545bf801b137610fc15b8a0700c611a45bc85ed0bd21ae635c8a108d8b189415a86c5142217ac2cf87ab0b5226ea362c46d0d8919c65be86db12b200a44c681b1008a279431786270c52062c0c380170032037c0d587a9139e19c43ca8a110d8a1184235843f140d1b1615a806101721b123cac47f0c4a18ac31680a70bd20314305467193ca273c15a80610172189c31280a5087e281c3ca82d913761eac107859f0506178c35d85ed0ce11e564f289cf056a018405c879514211ea65be8959036202e402286270c521efc14a8079014a0acc16a843b1422281c031879588d61b165bc86b98be2283a014c6db16fa256402289e50c4e189431481c30316061c5d480170032037c0c6892512820174057802900d219fc33e87030e021a1c36286b90f2a0a5405282b305aa10fc1768a11140e17cc2358a0901322c240df8a0c8f2b249402e89e5139e0ad4141820f041a26ec4d5825f13ed1d5e14a89ce8db72df4308862d068e0d0412b8b7f04be0d4415586da8e7717cc42146db8c4a18a43c787b106ea1e52363c3510759199e308834684a3) (ReplayFast.packedGroup 6 0x273c31d816f02da276c0e989530f6304d43d84c0d907a0e5c60889ce85df007c41e80a30c4a028461785e9010e236c31581d90762035c0d68043181a2f54312862905de218c40b885f0ba22fb45084c0d872e2844626846b1819313606b801f107a2f540d6804316f130be315862d16ee180a612c13511b9308650681d312b12ebe14c89ce96ef30bc00f4787872e0d9c3c348db988a0ae44e7468381322de434287010d8630c44e78299135515a65bb8098803f035c0d680a30142010c3128c2111b607440e286830bd217b45d7801f12d626144dd89c516e6017c05980990d0a1c043618569186226da2b4c8db038a007c4c280b301ae25ac02f8baf035a010c61089c516e6026434287010dba028c31280a10d0617a42f685fb138e27042ae84050929007e5d780a30142189434185eb0b3e236c0e28c2101ae010c314801f0ad225f44cd805f0166309462889f1072e1d84104820f189931460518625014217a431385fb144e313e5988463143d30960d680990d121bfc35980a10c522e1c0998c24989b0a544ed4569975e028c05086250d0617ac2cf88db038a035c0d680430c4e18a42b489670166311c62582950036082421f8b8700c625da625cbd512da083c5c34c478c4e11a45e94569975e028c05086250d0617ac2cf85e911b607140d680430c4e017c623856918922e1c2348c1e989302d405b89890bf6265a2b4c0a10c5208241078568988f017c00f8baf0146028431286830bd6167c2f481ad0086189c31480b31662311c104820f052a2f3423486f2988f17b45c3824d08ca11a43578a1b0e0217ec3618c3113d52dde5bb82f08d030d9c416401f975e028c05086250d0617ac2cf88db038a0744610801f035a010c338898d0d02283402f80b3170e30ee313846918672cc45034baf8146189405086830bd2236c0e8862918660b0c15b82bd139e2ebc4f24c338146189405086830bd2236c0e8862913760afc15c89b5136e2ebe18082908d07236c0e886830e471c8c16282c713751c8e4e482c314211a0e61988db038a074461080d7035a028402186290d0627244c089a1142228d45b8805f01321a1438086a90e46278414a82910412084c14b89b3004a08a2391c0d71302017c0d6804316e2026434387030d761a6c04d862706ce083c140829716ea2e240ba46839866236c0e88c2101ae189c34189c5141a25f439189db06ce2ebc61cc46b18812ebe39189db041e035c4be805f035a010c31380990d0e1c0c35d8287171b16bc620472381ae25f402f81ad0146028402186270c520a5400d8209042610fc4d88a1f004a11ac62346839866236c0e281d10c4e18943158683076230e43918c3b171a26144dd89bf136e18ec6244b8d971a18ac0e881c50762028431386250c5208241058681052a2ebc31d898713a631261cb850910a12e3623681ad11c7010c02f8b8c8e4718ac46d81d1038a0ec423680d7035a0284312862912d625cc4b3896f12da18ec1cb82950e4608244714c398c56236c0e881c50d060ec423680d7035a018461c896b12e6259c4b7820f072e238a341c46d1866035c3138683005225ac6248b3117f1312606b81ad014602840218629052a2e0c00d8209122a01740108c47813230065c386850b3e1c043398c008d0711b461988db038a07440d6804300be026434586f50dca30e461d8683131a310c4c9468388da30cc0d6804300be026461c8c3b0d161bd437286850e0219f446d81d1014218a4624863b188e14244e9829117060a5c34189269893017c0508629139e0a445c182970d062492623c1ad0a7d310e31d85090a7d30ee05180a10c4e18a420f843f00360a545e64c3988da30cc0d6804300be026434586f50d9a236c0e881ad11d218ec1b3837e9853189c3148c29131930d62d7882e9867236c0e281d11842035c05086270c5202cc05a80ab016e259c4c6899b1342262448c8997170602144c38c2993260d9c2d78509105d2e1e5c3824c91b7007c46d4c2183a607543334c19835a1eb2607c62708d6307a471c2c5008602d404c86850d121c0437f86c30d660bc412685ed0b8a167c42d4761856e028c05086250bd617a42cf85ed049a2cac1784569852a261a08bc5c3032d007e00f811701ae02843b0856912e6175c4b34715839207544c645698ec21c542b488e298030fd41fb80509787168450748e38d02036c0d6804311c62d763d6824a91c7028c05086250c520adc15e82c513ca273c50888e3052115a638a801f022e028c05086250bae15a415b82bd058a26244c389a1170a238e18085e88f5b1adc374869702451d8608b861106e60d1a3abc297050115a606d81ad0086048c34a86f50d6a15a238ac01f022e028430889850bae0d1a1bcc36706f11b2e06d805f1785014e3b080528d0302843148209041e1d5a1bec1d9022e035c0eb83f70d9628241be8a0507fe1a02365c4030d03136c505437d81ae25cc06d805f026a02cc0d680a30136010c08d868f0e0219f4351837d03ce155c257844108a6238c492437d8136063c0c88941124a00dc229807c849f02cc0218052803f04d4059811701ae06b40218681049e25ac02f88dd0d1e1a5438086f50ce61a2c1be8099003e268c012804c803f02cc04d8043009a007c010891d0f5201ec4db82a517dd1a0e0108b5c86fb18445b9837c849f)))) (q (q (ReplayFast.packedGroup 6 0x2cc4236c63b18790dfe4d08a1116ea0d9c14b817700120a0209fc6270c4a273c4c3886113b6278431d853d03be0774428813f0ea1001e06b801f107a2f540d680a30142010c3138007038e07245cc842b1712053c04c868b0dea1b345bb8b31028a0d9c0b7837f143d05be28488ec82d72584284895a828b28d42848b6e800f007c0d680a30142189c0a281d503a6001c215816f08da2cc46168c0906ce1af42d4816a8d7b2594235895a8b53010c2d4446d907a30b43a0442b88560afc1608c2d142110ae41e89cf185a17320b7c007028a074c06b801f107a2f540d680a30142010c31380990d0e1c0c34d86bb166230b4174816f02e2002406d828717ae25920b7c14505d21a2437f869303aa14bc0d6816f06ce2c1c4c642e98d121bfc349801f107a10ac4c34007828a074c2368b77000e05ae17489a0800f007c41e8741012e05ac0b6818d000e035c5ea81ad0136010c0c781910eae11ac5f0895b1286249c3d48195135a0a5c10682810d7a1bfc349884e8eaf064404b816b02da18a45b78b751262118c2148421052e0a9c5158825050a26cc04786bd0dfe19a23a0cbcd08d62782236c14503aa007c41e8b7708da1c562e68b1288db05140ea81d316ee05b40c680d7003e20f45ea81ad0136010c31380990d0e1a2438186ff0d361aec36b869306f62cc423689a10e2a264c17785af085e0a142208067052e020448c446d82d605b40c681d3000e035c00f883d17aa06b40c78191109e24cc48987a90ead0dee06b801f107a2f540d6804301321a2437f8693000e273c5e6898712a6278423687a91781051606b801f107a2f540d680431712053c0a281d716ee2d8c16080990d121bfc349837b12c230944cd437b803e20f45c480d7028a075c5bb8b630582053c5ea81ad0c4e1424598899312b604d45d14145803e053c41e8b8901ae2f540d680430c4e07445cc8367057e02640a286870e061a6c35d8b7702e20024143837b171a28d21bdc01f000e1834312862d0c5214245b7863b04ba165c41d414f814602843138c2d184630fa0a2c18d003e20f45c481d117320afc1b380d717aa06b4021862701321a1c34587030dea1aec3668b77028a28d44cd8b31031e064450f8947125a16bc0ca8297050905165cc82bf06ce189c2848b6f0c760dec0a28b311851051631786250c5618a40c781df03b620d43a0857f029e051449f4b6f8c4e2dba5ccc627141a2cc42848a0697132f3428489da96e316bc5034b13939e0b045084b07909e30824d2c84f12ad253e31d853e86ff18ec1bf48638d0a1c04339805090c3261c0c7893a8eaf254c489894f032a08343ab484f808604d408d4779803e20f406b86cb80522fe44c044338b5e10ca215c0d7003e20f44b681ad008610aa236c01f107a261c06b896d035a010c317891f034e064423686b98c4e189431d85090ef1173615f8c368b5304d4365412381b6048a236c9db0857074c6128952800f001c47342ef857e0d9c005800d02ee10ac1434007803e028c05086250b520bbc06b801f107a2f5404388db0b9a1ae400f883d010e236c17780d70c4a18ac314886105d2001c4b3898707620d9c40c88150b5e2c1a174c46b08d9001e0e482ef003e021c41e88db0d72218406b8bd5035a010c04c86850e021b0c003863b13b627f412f884f1361001e06b801f107a2f5404388db035a010c04c868b0dea1b340e286b906f6001c4a983671295001e06b801f107a2f5404388db035a010c04c868b0dea1b3435c837b0d0a1c043618673038a0bbc430862d000e27344d2825f004a0aac174804d0eb204c45e5893a800f035c00f883d17aa06b41b3802904fa001a430c0d7003e20f45ea81ad008626844f081c9146a2dc404c86850e021b0c60b884f85320ba235cc01f107a021c46d82ef01ae2f540d680430c4e1ae4427898113422fb40e281c912ca28d406d8b7101321a1c381869b171205da427c04301ae007c1778087107a236c35c8627109e21842d7846d160e218c5e94b078c4e18ec42f81c9183d217e3138c4088db189c607846d10bd218e1b380d7003e20f45ea81ad0086026434586f50d9a0dfa430cbd5035a189c4c3896d17ba072404c89db0d161bd43728c43160d213e5ea81ad0052213c4c38bdd038a216e5f88952909f06b404d862706ce2c4c31d884f10b61aec38186870132303c42fc1c91881216e315862d0c520a1417186031085213e23580990d0e1c0c34d86bb0dae0a1c142800d00120a5c14d842f02e211040c6808111b11ae641e8bd50b9b1c544c68973141a07144ac80db035a30ec22642ef803e028c0508625185e17a404382ef0b9a0e5c35c45cd985e007c0518625014217a4043862b03b20ec4177884f107a236c06b8bd5035a010c313862d0c52216c2e6898113c22fb43c38811102a0ab45bd86d9085228ac0428a228b9b035c00f883d17aa06b402185cc90b7035c00f883d17aa06b40218a110b9b2dec2e4c6250b921734430484f8146189405085e90d720b8c0518625014217a400f883d01ae18a4427881517da096442d484f85c6028c31280a10bd2007c41e8629109e20642e389e10532305a427c0a30c4a02842f480d7003e20f45f6827d17310bbe31581d9003e028c31280a1185e17a404383b1107a035c313862905de3034431884f102e217c13e89e112da) (q (ReplayFast.packedGroup 6 0x17c5f8408d8086189404648d980860014028442f86ce0afc0dc805f05de16bc2178287050a1104004820d052e05c40c6806711b2238401c8082934b11cc2408a2a8d7b189c59881b902de001c3138625128e2694595846708d61d042728a1b107a1af4584866b13262f2450a89ea9657269416381b902de017c02180990d121bfc3498b2b107a2dc6272895301b6136c08d813913b12cae583816e9627010c272895101b6136c08d813913852c1e1b989ef8c22263a090c04313de255409c8120942b0b24508c62f0c4e1894315847d0aaa029c26d80d1019a160a4d6c2c700be06e4272885a934b05bc4a383730c22278441e898f89ca0d1a3dfc6890dfe1acc4f0883d13920dcc39180430f7e082c12549478902251c4c1c2d91859251e00384810372218c49984e509b621ac4da89d912a624fe09c8c2692670ae416189b691d712040dc805f09ca216c435c6250c5618b416a85e9011e182a431c6270c4a12042aa862f0c560b3c2f485fb09b6160c430c0cd014d05be3138b3102dd1a761648b8282df1a740b78a1e884b001c3128629059a10941c9483b858e026434486ff0d6618a45bc82970526082412548358776030c22f481f88de207606880a68d3b189c598869c8ef32d8c50846e38b422882208c0b3016a10444c9469d8a1223aa334c0430c5220f414a89bf0036082410982c5135a02640128c008b53010c5c0453f88f61894174c2e90bd1129e1788b2b170110961cf89fc801f010c314883d052a271410982c3001e26c2211c0b501562482208cbab13d50dfe4f589d306e618ac3168629019e03144c983b106fb249c156837b85361e1a174c62705d1023e316862905220a540538213011d0ba606b843a835b289c02f8463035a276c15e8bbe835b289c231805f0c520a444b182fd13e1053e2cf814588fe17aa06bc4a7014d023e06282b0811b17ac025c59f170d007e16a8294801f02640128862800f189405080a301ae001c05a80ab016e003c4b7891512f2021436d8778801f007c05180a10c4e18a400781c703922f840478c2d011a012c5068a1f146a0d9c61a404b811a023c5f0800f038e189c3128629028a20bc419804b0c762dc2025c145035a035c00f883d17aa023c00781c5038e023405080a3000e02dc616813f0d3a1bfc349896501b628ac0e480430c4e18a430784e702361044025881a828b003c0e481c50c1e139c00781c70142028c00f8007016e30b40468367142202ac5f08a070b5e2494504808f0136189c208857910d612bc2298a050802283a046c0a10146007c00380b7185a20f44f0800f038e273c0e489db0c7607144a980db13ae023c04681ad0086189c312860f09ce14fc20886e310da1bfc0258b92811f003c0e481c50c1e139c00781c90142028c00f8007015602dc6168145038e2e645f0808f143e18ec4938a1b107a2e241b3809b0c4a18a42088579103e12bc2298a1308022882047c00f03920284051801f185a051441e8b89038e2e641b381c50c1e14242d784e7000e02dc0e48a27015624b4051809b0c5210442bc881d095e114c50a84011465003e00380b3003e003c199898a801f001c05980ab123202dc4cb80851326007c41e8987011e26842d786270c5226340078367076e20bc4c7842508a62092007c007016602ac48c80b7132e02144c9801f107a261c04789a10b5e02d44c4808b01ae2f544c68c2906ce266c0e9894d01b6003c12e8982801f010c012820d001e0a1a047c0070166028c0508625189217a2003c01f014602843138007166230b43bc400781ae007c41e8bd5035a028c0508043000e023c0e281c7039210ac0a780990d0e1a2c38186f50d361aec36b86e5185a189c59882e9027e1d5c06d817706ce23a209fc965027e2842174c9cf179a276c62189e0827f036c1b38176811f001c06b801f107a2f540d680a30142010c31386250c5204fc0ea81d308562ddc0478b3105d20dec34d87030d0e026435e8c0906ce20cc41785a90ba226821bdc17302ea036c1b3895885d30284051801f03aa10ac06b883d17aa06b4021874105d20262047cb77027e074c0ea800701ae007c41e8bd5035a010c31386250c5206341bd837d16621af460480db06ce20cc41781770ba21a744d08b6f0dfe064423184230cd224c45158821011e305a1bec18d06f62ddc05080a3003e04fc0ea842b03a6001c06b883d17aa06b404d80430c4e026434286870e021c0c339869b0d761b5c1bf8b310eae036c0bb8367131a281c1be813508660014027475792b2256c177843286f72ddc05080a3003e04fc0ea842b03a620f43a0837a827f007c41e813f16ee0284051842b16c60b045dd413f96ee007c0a7800701ae20f45ea81ad0086026409f833303a22d8c06b801f107a2f540d6804301321a1c38186d7000e189c3ab8b31106a002c06d843312b520d64c580d7003e20f45ea81ad0086026434486ff0d2626923abc01f107a273209fc68b0dea1b9434387030dae1aec34d8bd5035a028c04d862703ae04fc0ba817300161d5c1b38a11166210cc50347578d161bd437286870e061b5c4e78bcd130e276c4f0842d0c76110429e85570aba156c4eb89d9082212ba09fc1ad0136189c0c6813f06fe1d5c4c68b31031e06445038941124a16bc01b8431088201f23abc6270c4a18a41b38833105e) (ReplayFast.packedGroup 6 0x139426d88e10eae160c09f89ac850f0b24053404b88fa0012007c8d908590016029805f0086189c007804f000a28344dd81bb1662281c14387230ef2026434286870e021c0c33986d717ea0ed400688d907ee012a143c0070c4a0b3c2f485eb182e167c50789cf080a0af45fd404f8c4e119462740058372003c029805f000e010c31386250c52001439180990d161bd4372804f138a272431d88330a7a0d9c2ae89b5130a04fe1648860809f189c598805f0372010c04c86870e061b5c02986250c52013c201828707520d9c419881b0372017c02986870e061a6c09f84df14610ea634586f50dca1a1c38186d70372014c02f88790f7d0a1e1fb805f0372010c1da800d0097012c1fa404f8c4e2cc434387030dae1a6c34287010ce606e4029805f0086189431483a90cd20d9c419817502ee0634000804f025a0a1c40dc43314590a1e0038285050e280a334c62716621a2c37a86e50d0e1c0c36b81b900a6017c00386250f7e210431d853d10da156440d82c90cd2305c216848d1161206e5e689d9085a103422189d0850f0334143400580a6001c31386250c520b3c2f485eb166217b42cf8c17000a24bc4e389b5080a0d9c1f7881a925f06e4029805f000e010c16180990d0e1c0c36b8bfb080a28842168445125e030c0534bfb8086026434287010ce601440018b86800b06e402f8043000a002c5fd89c5138e10144da8c0d057e026260bc62905220c1e18380a6981b014c02f800700861a1434387010e0619cc36e869b009e12546158173025a155c4c2818d019a07fa5fdc00d0372017c02182c3170d003e00788e897eb10cc21689cf088a1a744924a2d8c76287a43cc4830c5e189c312862d108218ec29e8489085a21e45e6869d08b5210650f89db085a1a74222892c801f010c029847f08c2017c0dc872301320fb434586f50dca003c20181b908c223844a7896109be28b21f6c6870e061aec34d81b900be2dbc3df82ef1081003e3138b310d0e1c0c36b848300a61894315862d07522104007863b115e21b41f688ab0b8a1804458400f83721184052805300be003a420c6870e061b5c34d81b908c2027c029805f16de1efc21683670882110c2228175142e24c40c68681807601f2007c00f143e10cc4ed43a98d0a1c0433988d8850f0ea40fe4285890618ac317858100a6189c3148a3513421efc2ae868082df249434e89ce80a7001c0b7828500a602a405980b5016e2f4c5c682cd1756265c08bc473014d014e0b780070c4a18ac314811700a60a1c16b808707260ccc5fa83b2850f014c08b883d10820a1431389e51662260c46d8c091819014e08b80530c4e05bc3128007108215541428bc1050e03445c942878c5e18ac6104117850e2fec08b8bfb02de001c4208c11059a20725fdc2870b860a143138c1705772cc4604428780a6189c0b78625000e21042aa82850ef20aec14386df98021afe3bc862505b6001c31483930c4e18ac5848bfa850f05bc14288410c4e1894003855500a60aec2ab805f009226ec50489e517ae2f4c59884e510d62c245f786df035e281c4ac89cf181a10a406d820f109e1a3c34a87010dea1a8c35f81e702da0a1a15dc62f0c4a18ac1678bc109b617a42fd858280a72104142805313061de42338c1f010e279415d8c0c983f21040b786270c4a001c2aa8053090618bc31582cb183e2eac610c4db0b05307e142884100a6260c3bc846708563032029c48302de001c420828500a61de42338c171822065a60bc7231819304631386250aaa18bc308862b0c520b345d583930b060e7c26e8342981b05bc142805f00862e8627284db12b2282c06d81b702722e82029c483108205bc312862b0c5a2f7402982b317e5014e0b7828510822f7424186271802014c5988463140d30063128bf18c5618b416d8bf280a705bc142805f0086139426d8959141606dc09c840300a52f76003886297a7189c3128bd297af28242b38a0a97a72824584898c979305a40d78bdb067a26325e0c6270c4a2c245d58a089777189c21f4ba38bda189431488450b9620fa420c47d02dd20fe3148841107d0a160b780070c220dcc14280a9016602d405b8b8d08fa2e4c4c74b99972a0d1a5c9c2cb014d2e36313862513122c244f64b758c4e18945838b09130e1a7448c4b0792561a744eb484393c21a74498442f8d361aec36b842e850b2f8414248258c4a18ac316848308ce2dbc35ec2d917e51086313843f077610ec31682cb103e029c0618206850b1af40dc816f000e010c313862516ea11842aa8557050a139426d895b143a036c09c811b0d1e1c0435184211306288c2338a1b1612264c0f5839713d60b2c508442192b60afc61389be850b05bc35e8b750c4e189400384610aaa155c1b382bf0372017c024862908d6118c2108429104a2c1c4c18b771456139426d868f0d2a2c2425184a50e021bd44d081431086029c35186bf059607ac14282e313e92e261cb88149707128c3054b758d7a0afc0dc816f00be010c04c86870d121c0c37f869b0d761b5c3498b75085e13944ad80db09b6046c09c8a1c96eb1af415f805f0372010c04c86890dfe1a4c0b7847d16ee260c5ba4b778086285426d80db023604e45184b7582de1af415f805f0372010c04c86890dfe1acc3498b8116252cae021804a942b13944b248e18372))) (q (ReplayFast.packedGroup 6 0x10aa162c535080620f438a805f0086014c24180050c5618b4303800f05de06e404c86870e061b5c35d869b0d0a1c0433981690c4e18a41624403913a14d4391800f09060014315862d0c0e014c02f80430c52100c3bc89bb05de17cc40d859f16f22e1c14b88d0880714d4391805f0086026434287010d86003c24180050c5618b430380530c4e189431484030be622c441885d586ea0bc2201c5350e46017c02180990d0a1c0433989c900060144201848b9462137c47089648007000c47142ef8c4e1de44e785f3166219a2163c291139d0b165b789e117da0bbc1628831091610b2090c6270c4a17cc31d88b0801f120c002862b0c5a14d4303805300be010c313862513ca27d40dc8b31058e27ac04c86890dfe1a4c09089f10c7622a4007412189ca136c090400f8372017c02182c701321a3437486f70d161bd437286870e061b5c34287010ce6014c31d853d0baa123c246800e915322bc2e288b08a6b120c29a8005113f11fc60045358906001429a847f0d7914d629a889d837206dc046881d89ca256229ac483103a11fc002805300be001c02186270c4a14d44dd8b3110d60adc50389cf0132083c3438b2b0e0617ac2f1869b0dae02742f68b79052e0a6c14c8925135600e403f807b08820634218827d02e914d624180050c5618b4305853490c7001c435453580be010c241881d0572026434387030dae1a6c34287010ce611fc02986270c4a18a42f1886306ce0b140bb8831001600242458b2b085a14d2431c62508fe17a416a87bf080a277240ec00500be001c312862b0c5a27940dc847f10d6260c4e589b71266083c595860b0bc5206e2f984208d7b1894315862d0d791efe02f804301321a2437f86b30d0a1c0433989b500a2000c1254669940e16bc45642c580a6017c02182c488db171c41844218c4e189445888ad0b9e22a21f6c9e5108227d2142cbef057a26da002c007000a20f4165828508c20fb46168c2308da1de4235881d084111b6611846c8843189c3128a27143610842aa43ed88c2119c231898316dd0a16002828507da06e45e48bab178202321f6c285000a0b2c41e805f000e010c1f68bab067a1efc6168b6310360b0404c86890dfe1a4c40e86689037001c43647bf80be010c3df881b0582026434486ff0d2611c4334c043132e30944ae43ed850a0014165883d00a6001c4318c2d10f219a41f6886c90f3207450443ed90820fb2436c81d13ad218e23e847f0f7e206c4308841084921862388a089083189c312862906ce18ec419481b88fe11c451547bf88e2275a1f6c0a701a228aa1dac48108ea289a142c0050596001c1da8285037221845e44285850a00140038625059618a419e839306662eac1b983b5107a0fb43bc86db85f617a2142c3b5000a0b2c0038285130619a45088a0c8cd30b2c41e846d80a6001c50884248857010c5b844258c4e18a44ed8a3516620d9c61a8a1e850b017c02183b5000a0b2c2158099084a0a144744425876a260c0024285876a0014165800710c21a2c37a86e50a5e001441e80530c4e189431482850c7620cc29e83670aba261a1dac005107a0ed41b98bab06662f2419e847f16c60fb602f8043139a0b0404c86890dfe1a4c4ab88dd026a262a1dac3b508fa02321dac8e9000a20f423f871500be010c04c868b0dea1b9424180530c4e1894315862d0c520fb44a783b506ce20bc41985c70c0220c21dac47d13b50b160bb800100a102360dc81bb1419001600386110c4a18a400282cd07260e7c1a182c5076a1094272808c884b0b345b18c2308d62e5440f84e5143d0ed623084831822013a162c2c5076a001431482cd000e18941c9839f103a27ea162c3b50c52001416680070c4a0e4c5d580530c5e189c3158483182216041628985138a1574451889d05f617a444f85c716c50b165d5813f0c520b34003862507260dcc1628779061617a21dac3b5000a18a416680070c4a0e4c1cf8bd0876b0014166800717560ed4508813e876b001423f8b630c520b34003862507260e7c4dc82cd000e2844162c3a909062eac317862b0b020b1421243a9800e1894166862907260e7c5d5898a858b017c02182c500a6189c312855d114622742e786f2827f06ec0d7899a800b0014474404b8c4a0b3c36d4005800a1844025898f0c4e02346118c391469023623086270c4a0b3c2f48b310bf6289c2348a1a809727bc0dc800500a6017c00386270c4a18a4025808d027e27144e089c90c76034441980a706ce2e9209fc1b900be010c002804b011a1c8c04c868b0dea1b9402986270c4a18a4598813f07520d9c417846d10650ea600383a9050f289c4ed80d1050d0ea60dc8053129d089e0c886b8827f06e402f804301321a1c38186d70d761a6c0298a2b0f7e2dbc0688367041e0bbc216817505021104033818d052e0204498408d800e189416785e90bf6305c4e089d70586083c046404b83720014029805f0086189c3128629014a11fc39180990d0a1c043548471144e28ac31d883306ce275c583895f052a0a4401089af04120a5c1134005800a012c233846317ba2dba025c04b000a017c0218bdd0e462e82025c005000e012c233846310c62dba025c1b9000a120c029805f000e010c31786270c4a18ac025855510c61c8c04c86870d121c0c37f869b0d761b5c3498b771662) (q (ReplayFast.packedGroup 6 0x20f4165847110d9003e00180ab016602dc5ba800b1086001c02980a90c4e1834312800f050e18ec45780a705f222c42e282ee801f014c00180b5015602dc0058471001b189c31489ed141228ac5838367105e16bc19b400b800e002c23a804b000602dc05a800d13ca0d9c02980a9014e0b644db80b313120224045805f008618441a3833f17020d440a484310d6d002e00180b7016a02a400389ed059e001623f80a6800700140138197004e000c230800f000a001c31286290b860b6c1c985eb0bd20e542f6800b012a14fc12c8373012e1afc0a1828316e62712141c043094d050e4f5846913e102560028003004e18942308bf080170b6c2e1837308c2001c0068169001614fc4e984690d7e276a013c003000a014c31386250c5618a4141802718460b141d0809506ce20bc41985d1146a2c241d889a102430e5c40840958006009c31382ba804f000c230898308060a0c0018095012e003c02180490c4e18940908c3b137628345e98b0909ca136c4ac814301b6213c34786950e021bd433986b5009a04cc013859f07fd0486308898f06fe0a0c201812100060d9c31480530c4e271404a809700be001c0218611067e2e041a883550d6e204437483970d42266c0ba80cf031a07f21bfc40317c20a0c1b3862900a6189c3128833000614cc416846916e614bc13c800506fe014c04a809700be001c021862f0c2218ac1a3833f1702049426f83510d6e15fc218c6e903fa1a840c68174885b0a6c3c644038006118400780050c4e184435e8b31143611a45cc4121800611844c18005000618440908469076b263c4f842838006118400280530c220a0c61182c507420ed42358741107a263c42f43b5800e189c30886250c561de44f08a35107a15545848567076226845188397027a1d0c1aa833e8743000c0078627145611ac19bcb3114350b1651489f48507000c002800702d2273c5e68469128e276a0b4c46110d500364f689cb05aa023a001c005000600340cb400b93ae0b4c005400d80060b14007862505b6003415a8169050611d42f582590c4a000c16d8005001e001c31482c5001a0ad40b4828308ea17a42f68393072a170c1b9805f00861afc4e281bb0ad10a0e02f89c1067a257406d81b7089905a6162800d056a001c31280030c520b6c1c98395001e017c0218b810d6e1abc37487010d1a1b0c04c82f1037617b41da85e8801b000c16d82c5001e002c23a8c2d058a001c002800f00060b6c0058475080618942f5859f0a7e274c2e1837300be05a402189b50d7e2fbc379872717b1002e00386250c520e4c1ca804313ae20f45c2829513820a5c10482b71765000e162800f000a014c02f80430c4e14d4001883d11b6026434387030d361aec36b83a1066e10b450487791662281c2d784330862002c006844102e60a0c0c6829705362494040c0c5010110b646d853500be0d9c0bb8175085a002406c80db031a0a0414b829b05322f84236875710821394212446d929224c44d9803d08cd10b631286290c4e20cc417862b0c5a181c2368a2a866f000c41e833713990ede2f888b0866f000c41e800f0a6a0b1400288db107a017c19b885a8743003c29a805f00860b140028003107a236c04c86870e061aec34d83a1076e0ae450443b7801e0014029805f06ce05dc0ba800901b20634140829705360a6415c8945125626bc35e803d013e01ea1d0c83d13ae0ae623a89828007003c29a805300be010c31382b90e46026434386890e061bfc36b86b300060e8450489bb0ef22cc450381330866167c1db83ff961a28121d0c0530e46189c3148367105e2f842d4866d1391000e007853500be010c15c872301321a2c37a86e50d0e1c0c36b86850e0219cc0028053000e189c0018a0910c2273c598808f140e02745af8b0d140a009c1db8051085a0fdc1ff8441141612bc26d85570a762832001c00f0a6a017c02182b90e46026434586f50dca1a2437f869300a6000c4e48b130741000e007853500be010c15c872301321a1438086c3058a001402986270c4a18ac31686690de6167c001848b115e171430188b08917189c31485cf0b961754417400380be010c04c86850e0219cc0018b0d00a2285c1ff848a8cd3189c312862b0c5a181c51586f30b3e2f1c2104467818a01ea215c293052e2de21d0c94f13890ae60078535000a017c02182b9188a026434287010ce60e8421589bb041e2cac5868a051836283a215c05f0086026434387030d761a6c162805306ce05dc0ba8009031a0a0414b829b0532119c0218bbe8743003c29a805f0086001415c8c4501321a2437f86b31702270215cc47f000a001c15c886b139d0ae6215800f0a6a11fc162800500be001c02186110572026434287010d86218c5e689b50f7e0fdc33485ed05e230c44ee8395130e101c1a3833f019e05241d089d88cd3017c02180990d0e1c0c36b847f00a618942f485e3013a2cac258800d173514d60dc81af17a60232233c91d163e268a215c00f0c5227044eb8a0905860b5414a81b90412238a201c2d3011d0bbe2d588aa858b0014473400f800a120c007846108ce118c5b78825180227bc02741218c4e27fa007c0050a6a065c24180050c5618b429a860700a6017c02186270c52003c201883d0e2a0bbc0dc80990d121bfc34982c50be60484418842506ce) (ReplayFast.packedGroup 6 0xccc001897080a70034308805301522df413c80b5917a0e7c1a140a9816a02cc00680030f2a259a029c00d000e189c30886250c52014c1598393072a02a45be8b610316175c1a1818d002e03541cf8295050a0cda054c629001a001c31282b30726000c4b582b70f4a25ba029c02d001a065c054846100a6001c5b0800d126a00b416d80a7050e3002054c00d00a62ffc3138629000e062c06a801716c206345be800d008618941c985d7052a0e543d7833700c2026434286890e021bfc351869303ca04644a64053805a00341b9800312de25dc4b5805308d211ac231897d0d7e25e2029c00312ee018c00680430132258c3448bbd12d900b60068003000e18443128629059a0e4c1cf802d0685003631380531866000c029867112e6189c31480070316037c4a08131001a09e460180290c4a018c05489bb107a273c02785af0ef2058c3d181bf036228344c681c189022c2435e416388c2260a054c0630006014c33889730c4e18a4003818b01be25040988b61031a003413c8c030d6219d4381867f015206fc0d88a0d131a2f4c5d48925088a01aa054c00d00a6000c33889730c4e18a4003818b01be250409882790d6219cc380868f01aa010c08d40538c4e2cc4029408b8c4a11ec16c82e90d79014e00180290576070441e816f16fa02a415d81c1107a05bc3138629000e062c06f800d04f22df4001802905fe173402180490c4a18ac0298b6f12b6250c4e98023026201845c5809908c2209461185d11436287c58483b1181e136c1cb81630e91014e15d81c1107a05bc3138629000e062c06f800d04f22df4001802905fe173402180490c4a18ac031805301160264234846b0852118c4a48a35145604c458484db076226840b183970e85022e0018029107a014c02186850e0219cc1bf85af011624ea1bfc6850e0219cc021808b1291070615d8723001a0704001898102de25bc4bb896b00c611ac1bf83a9837a002c1d0c4e512950dfe05a80030052010c31480990d121bfc35986f304961714104842a80a7014c4b242ff93d6272c2d789f4857711fc4c1847f001a070415d42878c5e0a1a15dc933000625bc4bb896b016a0aec27284db129625ec0de893e8577000c003886b12da018c4b780b50086002c4be8c47177d0a1e06780c5035509e600380b3016a2f7c211408589ba0d1a027cc4511b6272a006c0030052189c02780850ef200342d78c32801b021400682c9139d021602780070c5e189c316808504f220f41658097050e05bc241843b087e20d45c942798c4e2cc40278723010a000c01480070086189c314827916fa062c04b80d501be0b2415d82ff0b5e26fc4ad8943041e04c408f86950dea1ad4371825285ff2df44e98953037a0bfa15dc04312ca27844e481bd171e0aea17fc6270c52001c0c580df01aa2df400180290086018c23585af1276254c09881190d2a1bd43458099016602ac4c38ba9123d09e6003862902de0b2414882ff014d025e31786270c52025a0b7c0030d95021613c8085014a013c41e816f050d0cde4a987b1130d0a1e0018029000e25e44c0881f17f102160018279050e002c052804f000e189c3148723066e2df40c5801701aa037c14a8b31010a11c404a433788e225e2143c0a5000600a400386270c5211cc4d2847912f2286c0c585af002e0a544eb4279809e000c23e800b050e20f42e6816f04f10a1e001847d0016013c39180b7014a001c313862904f22df40c5801701aa037c14a8b31010b1184001802900860a1c03080990d121bfc34982bb0b5e02144ad42bb8086259445b8948850f118405280430092009c0318099173e231213cc0b708c2029400180290086189c314898116622fe44bb895f0d3a0a440318969122a0a5c04c8025088a27cc03641c196fa199a054c1bd12ca256c029c5af12a5013e00180070c5e189c31482cf009e25cc5b0818b01be11fc029404f80960b3c00180070c5e189c314847f015211fc1678007038209e4508804e8383189416781c10bd109e631282cf08fe17a42f5859f009602540018007008618445088c1700160d1c5be896b0586312a0e0c007061a2e4a0b7cb7d02931844131834082870b0c4da40a992f2025e5b0818b01be014e02980a6812b000c00380b3015602dc4cb892b175225e2045c02302620132042c8b71285014e06180cd0355012e23a804a801b000c00386270c5225cc00689ce804f000c00386270c5225dc4e9800d97c6062a005c1bd038225845be897c8007001c00180a9016a02dc005800d13da065c007c2db08ea029a006c00b000602cc1d4400b800602dc05a80b300a6002c007800d171a0fb44f8400d800e014c00180b5015602dc005800d010a0b2c013847110f10216007800700a6000c05a80ab016e002c00680a90c4e18343128027124a1de40428a070b5e22bc23880a705f222b42e58724804f003c13c8053000602d405580b70016003405986270c4a18a41b3882f1662009c42085af084a2c244c940278c4e001c00180a90c52014c0078367016602dc00580b50156003423880a705f20bdc41888110bf21bf436986d10739003e0298003016a02dc00580b30c4e18940078b8d13ca27d44e589f1107a18ec4db80270f6622aa013c003016a003c00589cb107a2d7a007c00700a6000c05a80ab016e002c006816f001e))))) (q (q (q (ReplayFast.packedGroup 6 0x18a4156845b123a111414d878a80db02c44da8367004626dc0b0862f0c4e18943158629076201b44c280bf005e0e5c408850903622712058c02302c224cc0dc805f0c4e18943168047036a05bc2408555016205c41b3820f04fe0a5c155827b050209b436086e90d1a27ec141c4630cc909fe01780c70c5e18b44f3807f03e21164207805a84f718b415581c184da278a0b8c9331396275c05e81708163120431386250aaa155c29789330c5e18b431482ad08b607041b380b113da24ac14d878f0f1a109c3c540b188c602c449080bd044f238442689128163118c1b380c7008e06e402f86290162111404c88e10f161a1414d829d0e0225544d386dd028e00cc24883f700b5070649989cb123e275c057817188c623aa0b7c1c1005e031c317862d04a20574136805b055605bc03f40d981b205c20e0c62f0c4e18b431482ad08b607041b38279044e27b4513829b0a121e3213cc62d055a189c3148921125a14243c6875904da0946308833e844f189c31484450f16208414d850913e1070631682ad0c4e18444e5891f13b6275c28484450f2e1d64136833e836b008c0b089330c5e189c312862b076201b405f802f017606c6240855502eb160c0b5c4f709e6016a05dc0bf008e06e402f816306ce083c05d86870e061a6c35d8281052e279c0bb818d02ea05c406d816a817702ec4f68997144e02e460540bb88c6026405e80bb131105de01780bf0c5e18b44f3807f127a05be207845882c718ac31785810c4e272c4c389db13ae0e5c284855d109501b63158023076218bc31386110c4a18b422d81a700da1204042c555010a160a036c62d055a18bc313862b0c5216040b1836700da14243b48821105a20443c6806703be24620b1c62b0c5e16044e5891f130e276c4eb8445072e15744234161926606e402f800311f6241c47e88ff008e02f42318367041e0264343868b0e061bd434d86bb0d9a0a0414b829b053223bc47c803902c22f2c06088f100f603640c6817082c306e400188f7072e0de2054ca2b1262111443e4093800618bc4868b0f121623dc42088fd0d3a069c045c22711dd02262848841012500b606d82c3008e083c01640238c22008c1a3406d8c5224b44cd8a27032211143b340278c5618bc2c080030c4e18a4587890b120e23dc2ae882c804704ac01380030045009e01380030151009e02f808b0c52009c1648291052e1a744af81b902c20224001806d120905860688471014d01b6001890d08d623ec023806c8287034408b408b804e11fc04540a98112240a045c2c90c4a305c2f4406d800623ec48388f911de0b0c015844501622dfc0364027804e22741d48972805b1eb412940278cce00b4013808b0d95024e51a862f0c56024a04bc2f7014d025617c80a6812716040498a2a8117022c044c6110111024e313862906ce2104416855d1341022e00186270c52240c482890d06ce16bc41784e5161d009e1678027019a0012044c26f067d021e00188d6804f0b3c001802711ea0324002402780960b3c016802717aa189423f85eb09ca167c04389c5143e266c5138047041e118c05d8b86810f13941678003010e02245874087809618ac31784e50b020b3c001808706ce240c044c0c9014d021e02582cf0006189c314882d014e137c06489090ab2241a030c00311ee02ec483402d800623f413789cc804f009c15f82bd1375009e0a189ce804723d4137897080130a04004820f02ee26fc28489c4801b20dc2f240078aba14ea001c6250c52001c0068023005a0b5c1c98395067a000c0138bab17b6018423c8096804f000c016800d000e009a001c00d01122d6c016800d0006021c003808905ae2d843148625072618ac19983b303e6029c240833d004625540df89f080070224006802d000e189431482d7067a0e4c1ca883d1756025c001806109022d8a044c00d005a189419e883d0046189c5ed8bd902de2eac0e0405389021af2016cbe100a600b40068089032d000e011800300522eb42d78be8811300340038b7d005a0dcc31286290b860b6c1c985d7072a018424086de80c3189c3148007031603545b0818d16fa008c03087b1037e266a030c94d036a2582029c02d00460224049800d0006001c02186250c5225ac4b78053170a0b4c14a8297072608245cb40538006008c0448093001a001c312862902de25b416d8393072a0a0c2f68780804f022c043402397c200340018029000e189c312862900a620f416b8393072a0cf40118095082202a45b0818b04f2063406a8bab00960cdc2d78b628047003402980070c4a18a416b833d06660e4c41e862b0046009c5b08061010e0ecc0f9800f113e0032030c6270c52009c003818b01aa2d840c6800d126a18941c98395000600a4024862f0c562eac04b87af02c20cdc0d582c104fe09ec5b187370e5a012c2408079060a160439a873d17ee1ce2013c629001a001c3128393000605bc4b682b512de11fc36d4023801a014c00386250c520b5c19983930086189c315816316c2062c49a80d500460ecc0f980a708c206c404c806100c6009a0d8c00d0666010c34486ff0d2606c4488811883630034199800304a1008e3138629000e062c06a8b61031a003449a862505ae0cf41c98395107a010c5d580970f5e0cdc04f846100c22e9c04c893700462e2a0b1c00d00a6) (q (ReplayFast.packedGroup 6 0x22c05d8121072e04744e4866b138a142438f8084824318ac31386250c5a26844cd85090c76180c1db899e823b02fc017811d0372017c05c8047126611ac04c86850e021b0c351862b076202141cb81210826016c09681eb1862155c2f68b02824311ac02381b900be289c2f9883a823b02e402389330372017c51a8c230132094434486ff0d6609b4125820b136502ee00186270c4a243447b8b0f12160e5c31d8850811718ac1d8862f0c4a069c0458121072e047405d80470e4218ec4e241218c5e069c04586111342266c35c825103260d1c018815701ba0d2c086411d872e02ec235808511d902ee3138a35126214240c8876e8117000c48688f70116242a058c62b076224cc0dc800311fe26dc4c482c513ea011c04289f1016202ec272895501b62d7205dc6290412082c14982a5134d02c649080ad11c213944aa40898c5a18a45d88290810b24cc0dc805f0c4e184431285090c7609444288347029a1d440f181e10a7a026438286e4800b18ac01183b100020b740028009005a021405f847d014d021601180010c560ec4002862d0c520ab447281b5001218ac01183b11266189c312808508e615542ab8140810b18ac31780090c4e1844312847d010900b60018629121a23f447b85af06ce2e22004c023000218ac1d8800902c204840588933017602244e240058c22189431482ff165a27d4422863b07690006011862d0c52000416a8291052a084c158802d01820014316802300020b543148295005a082400989330c4a18ac30780a3038a07242f585e90b3e09e40e2800311f623cc023824d01b63062016c0010c520b5414a820905220a5c01189330372017c01689bf13d6264c023839701722dec3b08168805b18ac01183b10c5a000416a862905220a5410982b10412004c14b89330c4a00b404d80a30bd617a42cf85ed02c6074c08e827f0c16104c02d84db0a9204b413884af02ae114c03c8281130a271c4e18939137a0e5c0c783fd0ed90a060dc8047049a1adc35786e90e021a5c36182eb072e23744a6427f800623ec47b82e1008e0e5c3b0411d8b3e082400989330372000c315862d11fe26dc4aa804701b6094c30586b708261ba402d8697025a04720b1c12b03ad00b631682d50c520a4414a821305620a5c49981b900be000c0b4802d0902029c05f816311fd00b631583b1126606e402f802d02c602fc002427b8c1617920b1c00311f623dc1708047072e2dea016c0030c5e189c312862b0c5223fc4c489f1017e142405384750b0227b42ae884b105a0dd445140018372008c31280010142028c2f5859f02c626fc4e9827b038a00b44ad427b93a6083c02389eb13260e5c05c876082c700040b181c50ccd09e65f3860a82c7189400080a3014217a430881630383074c1a341b5930a0dec48e41638c56008c31681610c1500263158023076205840b14001804624cc0dc805f0006189c312862d000224144df89d3008e083c1b381b5038200242408555161209fc155826d13f100260018905005e0d9c4df804713d624cc0dc805f143e0024381868701b2286c0ff815d13f107fe0638b9c81b302f423280988013000c48280c700be1a6c35d8009052e279c5e5818d01b2250a0e0c9d313d6000c482862f0c4e18943168629055a249c14d80af0f1a0a043c886bb0e061a1c04c8537143e2c2450d845b0f1612142248789081e284a0dac9d306ce26fc0238003120a27ac2e18933037218bc31386250c5618a41d88993072e02e440c806d017e00bc0b7852f090215542ab816b0b06120c209880d00b604b40f586a50d4e1bfc37a86b30d9204cc61885ad096d05be31386291022189440c8003120a18bc3158a1f0a62204c0b5857e80db274c4f5862d0c520df2000c0230c4e1894036816f1612033c00081b50382021c017825102ba2e720e0c367004624cc0dc805f0c4e18b431482ad038209e414d80af0f1a1c4c3c785090852271404c820f1809070600186270c522c3c21688ee836b0d9c06786270c4a2c24001862d0c52183c47f89f10a1209440ae826d0556269c3c6829d124200bc03f805b16420f4c4144001819e189c3128b09126606e400188fd139626d44ed804708d21424128815d0ba6000c47e815d0c4e189458489db019e017c48f80af01321a14343868b0e021c0c37a867d0d361b9400081ff0aae14ea000c0af00be06340b9826d00021d6403441b191c21394479416f80da27bc0b04141808e06e402f862f0c5a18a415681a703620d9c10781b502de050448c829b015e1e3c1408429123505060e0836702de18bc0d3862d0c520e5c05c8787102a1d9414d8759084e10a40c98033101e238422e891302822c120e0c0030c5223dc1bd88ee836b0d9c001862911fe262449081910ebe0a740e089a6836306e402f86271396247c4c38191015e0e5c0b8c1e90ee61dbc353842910fd05863158023076202c4090802f019618441288347029a2e72090c62f0c5a18a415681a702420d9c0b0816f0a12266c1bd892c82df189c31488110f1a0e5c14d891882c3189c3148989124227c40c885090ed1048631389cb123e261c4ed8191072e14243b740b18006189c31488fd11fe23dc5878367024101b601186270c4a18b40b080b1136a0d9c036816f090215540b8827f055609b44dc4171936e26d44e0862f0c5a) (ReplayFast.packedGroup 6 0x724240855512de2c244bc80bd08c6000c47a80c7008e018c4b9862b072a0eb40fb826d12d2022c046c1bd0741022e00188f516f602c414b89e71229002e02f800112ee018c011897312fa002c4c0863b12e226044b7800311ea1834312862b0c5a09b4301897f0b2e17c4460400b92e6023406c897112d625bc23a897d188e002c00188f512661834316815d04da25a42cb808b011e02bc48a802f03fd023e10580470c4a2e1c5bc859f0532023c2f5408b92de11d4312862d0bda022c2f482e705ca0b54155879281b325ac4b7897d188e25cc005800311ea031c02389330c560e541d6815d04da25a405885d3122902364be8c4712e6002c4b58047126625bc00188f50c4a18ac3168979017a036434287010dba02344b8815d04da25a4305897f041617d45c380850b3e02842f2408f85aa25b2046c973001625bc023897d01b21a1438086c3017a0e5400382f080bf27bc011800112e618ac1d8896b126625bc4b380b912ee018c0d9804712fa311c04c86850e021b74361839700be30c42f6808b130217c44bf408b808e189423a85e90bc60b542cf8c4a80bf25f44b380b912ee00a431786270c5625e42c0855d1096109c24980078bea25fa000c02300be000450389bb13ca001c0ec808b0ef230240468bd3017a046c4fb8003120609b44d5820b056e011c5e18b86811b023c045c1d913762794001890301162f4c04689ab04da27da046c48100be023408dc1b71039023610580bd08c60adc023862505062e1c342859f0e02178c2f586c30bda0b545d782ec811726ec02f808d141a11a428489f70006240c063860d0c5a18a40ae826d011602ec2cd811b05aa0a54209801300b5046e4d589e50c4e18b44e782ab05321e8205dc0351609022e4f28003120609b44d5820b056e011c312862b0c5a282405e8b870b3e022c16a827a8117279405e89ab139e0a640458b78800f00040118a07131a001c604877913ca02e40d789bb056e011c02f8a0f0b421bca047ca0d0a121de44f2860d0c5618b430185ab141e17c4210400793ee27944c680b913760adc02380031206189431480070902023c24180cb082609b44d5820b017617b408d80a10bd6167c12686af0e021b0c176829705320b1a08ec2d50bd5046e05c81af0006240c31386250aaa13942ab8bd712b2036c09b811b0d1e1c0435186c303ce0bb40c68191052e279c49240bb890612040d780470c4e18942f18b110b3e2f5c272824d12b21adc06d81370dd21a5c08d408f890218ac312862d011e02845f9408f8c5e189c312862b18421552045c5f5141d001e4c681af0006240c02f8629141a11a400384750196022c16a8295011e104c00981d7029a016a045c003120611d44f280b9008e0adc04c86890dfe1acc4e7808b04da1a0a045c2b7008e18942f685e30b3e04ca003c98d035e017c4f280b9008e0adc506846901321a2c37a86e50a12001c5044085818e07f410289230aae0212000c9ef0001021602d83f709290016001862911fa241c1b385af0e7500060008023000a288c50f863b144627ac4df860d0c4a18ac316811c800b02ec002800100460484042808b138a1834312862b0c5a180c2d58a330be2168442e883f06ea232a045c60d0c5618b40454123800623f458788411215048649981b90006184448689c9146a031c0238c230a1209440ae826d068e26cc0e2820b040a092c2ab86b70dd21b9c29d411d8c0616ac51085f10b42232a05dc62b00461b1a045c6030b56022a058c29f015e2dea045c6270c4a142431d8421115e02262e288aa810b27d44f885090c7627d44db86270c1a18943d982ee80130a643c640058002008c49986110c560ec40028009137e27ac4c98047072e02e405881c1143d00260028611038218ac01183b10002000c004808b11fe26dc4c482c513ea27c4023808480db16bc51a40058c56008c1d88001126606e402f80030c5e189c3128005120a26fc4f58a231326011c1cb80b900da02c450f8089005e02fc05d855502d6160c09086a70dea1a2c36480990b9230c205dc461028102264f589930172017c31786270c4a249c0d38089032202943bb87730aaa17442ab871c8163000c4828993144606e402f862f0c4e18943148c230c76026442888190d0a05b438087770d46248c0d381e903ca02fc2ae855b025a286c20d8a1c80db27ac4c9839700062414511862b07621894316862905ba274c0368367005e02fc40a881902de029c2e384730c0e205a002c62b00460ec400080050162022c05d88df126606e402f80030c5e189c312862b072e02e408e89c911f619ac01780bf08fa15540b5858302421a9c37a868b013201142728950823b02e41cb81b900be18bc31386250c56011c08e846b01321a1438086a3024600bc05f81410aaa04840ba4141808e18a40528291052e2dea091c0b908d6000c0d8411d808e02e41cb81b900be000c31786270c4a18ac486802f017e04742aa816b0b06048435286ff0d26048c50a41218aae02fc01781e903d60634096807d0942016a08ec0470c5202944d28291052e1b6205dc52f126618bc3138625034e022405285550aae02ec4d08c0f123202bc47084e5129902ee0dc805f072e02e408e891d03221c4405d411d8372017c02380bb032224c423582268177189c0b8408b8c56008c1d880010c4e))) (q (ReplayFast.packedGroup 6 0x4540088110841312ec268420787820fd20ffc6550c6d07d62da860a83db031403f41eb84820cba0f4c3db09ad079e32e830b0c0507961eb81e1897213520ecc65b0c6d075e25c84d283a70f6c2cd41cb824a0d020e2c65f03ee0eba0e0c5870b2906f6375855e8373049427884e6836b087c11086188367162400e41b18cba0c2c1d940998b1202620d7c181035b130402f419385ea0c1a0c7c5e1014d0636275857e82ef07d40f680a682eb08f41944173887610fc1dd8206822f0724067811681cb072c07281848153186459280a882e3169430c416f8b1e18620b5c3c502d30f0c30c416381720f8a0b0c47107e9057625c84d082af177c031414f86260ca20a6c1d1014d0526328854700c1050e2ff85fd0c6d050605284ae827f149c31b413387260c6c1b84123859a07540a1411b83aa046a090c4ed09720f4a08fc0b907cd046e16d8b1a823311c425740e787720f8a06dcb25048d036600b80e70656091a05ec3b907c902e61df83bd0c31021e026869f010d02d6326861e816319442a38062815f033c25740a9848e02662c3801c801f071c00740518c522cd2021c04300a10136021804c808b011408f406b808a046202ec05d00d5024e36986d0811f1bec378408d8e121bb2045c6e90d59022638186aa810f036c0228bb8810b14a41af40738c4a1922036c03d064901a6314836c80c7189432340618c4a192a02fc6270a29014e3138516809f189c289404b8c520daa002c41f0009011e01a84188007000c483403180062412016c00311fd00a600188fc8047000c47b400d800623ba005c4f90c35001e2aa84c10a2d00160008611000a2df405a400580020b3430886250c5200141a181d10726001c17e8b84800f00340008611000a0d0c011800b09ca00a431482cd0c4a07441c982cd0c4e1834312830b04d6001c2d58b63005a142445784210b96229a016c9c513b624b44d88a33057a0a742d087aa8047032400086110686074416680a7004600040e88bb4804700bc03f89e702ee125c49e400b8c2200141a184e50c5e00045d58629059a18943088005068607441c9862b0c5a002c4b3897d12da1b2c48a804b08b625e42c0855d088a208c13e82fd0f31002e0008bab001a032430880050686074416680a70016261c2d7847f00e5002e0008629059a18943088005068607441c986270c1a002c18580070b562d8c21085c70111002e1668bab027e18a431283930a122714005892d008e012c05681ac801b0024002c26f000a000431482cd0c4a0e7c1c981d50006189c587834b0fcd001600680010c520b34312839f072607545d5833517b6018c002895f0d3a2e1414b826f000623d447b8b0f11f223bc06d802b032202b403481730cfa1c0434c400580022eac19a8bdb04de000c47d88fd057a16bc002890c801b000419a800304de23ca000c001182600045be8611010e099c1a3400b80da276a004c0031201001e312800c800b018c02380030c520b3c025890700c2118c04c86890dfe1acc00282530412083c14a88fc800b0b3c312814e8003000c000800511ea099c4b840058002000c0058001107a18443168023005a00141338261055627e400384e50681001e1b386270c52278c4fe85090f1a0a644d44005805a0d9c0118007000220f400180050062002412f89008013000c47f86270c5a18a447c82ab001100c60018b0f162a014a002c00311fe241431386250c5618b448681231612181c002402d800220f400188fd04ce2732011c00104ca008a013c1c5014d008e00182631201001e00380010006002e481826713ed001e31580070762000441e86250c5a18a401189eb1326274c1cb8367103220540058a230b8e180c40b40238c56001c1d88001107a18443168023004e00b4065841308e2099c1308603055612c401889e7127a0d02018c62f0c5a117412c8b0c805b009c00080070c560ec4011883d0c1a18b44728367005a0984155859700be00c405f804e80bf118c2358a2a809f18bc316807f13ce11640d2840f0772016c07e83e68063000441e88e506ce18bc313862d0c52116c01887190e36109c38b4031800220f4003862b0762008c13082670c3a009c47283670372013c5ea82590c1a18b42cb862f08b602a401885af1745009e00082b9004d00c6018805f131202bc48c405f817202b4490403181321a14380867d006226244d38921032200ac14e806880631d645bc402d8c5e189c3168629006200bc4918035032611743b4876b084e1d9a013c00105b2001c31586250c5a096413d4023907a000c47f800b0059001e0008003004e0004001802300be001c000883d17aa09940dc883d0e2a0b2c0018629121a23f423585af06ce1c6c21787030d0e0264030814303a6052202fc00b0001001e0008003000e009e1328902800f000400180070047099448240078002001c1328092800f000441e804b04ca001a005c47f1305001e00188fd06ce009a000c6270c4a18ac3168023000225cc4bb896f1266018c02f800b161225e423180bd000e260430385f312e226044b58047000623d4306862504da25a42d5897f041616844658b8706ee20fa003c96f0c4e1894584897912d6011c03189731266022c003808d0505001e3138625161225e405e84630392000c47a86850e021b74003897102ba0212045c6270c4a) (q (ReplayFast.packedGroup 6 0x14c421384a1112a161430c84c306dd02863e587d30fb6109c21740758a66054c03a81c1079e09143ea82d702a601d4295862903fe07041e782450a661e0c3ed87c30fba1f843e987bb091e171c1718531014217e2122c5bb0ad20c541b8817d04660d3c59341538a66054c12287ca82a714cc2208153048b0c540de853300a205f4304824506df0f8c1198598848b130c31486090c3106f60828245065d054e3ea87d30fb61f0c3f08427091210bc24b81bc822710e400a81130351001e0c0863b0a3e14cc0d782150c0a0c6c21685350c1e131c0098631000e17fc0d481530c390b4627c859e838301d42dd81c08597193418d83890a76169421982d1167a138424842158b7614341ef8214843f096c2d540a1843e1be2003c0a10c52069c165809d013e0dbc09983ff000d172629a84c10b91192e2608618864316d4161c60f0a1a0c8419182c28c930d545a846478b6a0dda31ec5b50b3906f629881bd058918ee29987de80a3181402885350026006c1f18598835306940d480c100fd188e2da860e8c3f00d413942ed884e0bb2307c60500a2165a2abc23f0b39085630285bb0b2a165c1e782150bc511b61e7859a8383155c0e085e280eb14ac2dd801500ea0f7c23646098b12161c2f146058c2a162429a45ff822617422b4c2130bc514ce29983e107a212e42e485e288f710ec23c847b0ad117f611e832e8a6714cc2f6c5290972135c08385b08ba3174403481c7034917962e980688bc7174c2ebc01d0bab05f429a45d386420c8c00e45d1834a06a4060820488db11b422e453b86360e2429d8346874316d41d045cd877610e22e4c6290642162430c45c3884e092a2d9c2590b0a16aa0ffc5b503fd0cee19d863e8b6314a430985890b53161c24284d68a1b1654286859c8ae312e42b840a1814207541b7452f8b7614ba1fec38107fa089a2d2c31b0712012a281c3590a06188219ac3350c411686274859f86ae18822bbc5850b3115c627784d08ad31934031456787b6157e2dd85948ab716dc0ff42eb8b720baa23bc46f08ed15662f581488aaf16242ca454789de2d2a29fc58d0c3114f601b80c300f514ee10c804a8a6f0f7422f453586e22ccc034439781fa0e5a299c62906360b9a28bc589045e165a118c5890462165a253c041007a135a110c5b50441023e2e7808f094d1286253870b0a2d10fe110843f087a126c23d84a08a5f18a458045178b9e18f2259c52309650e7632a84a10c16170c16f839d0d9e1bbc2d841b38b3a165c1ef81b28a2b0c2c1d6451396d2182a288cbfd0c15143630a80508a1713f430d44ff8caa2db21fec21907f913d609284e6896f128c2c043fd86a20ff2259c4a30af902561868094894f173c2d844a18caa180224bc4e91695124e1808492892b0f1c2c74477844210e21e0c3c108ee10e2249c239055512463128618891711bc25a448783be076c3a9448581ee0072236c43f08de117a20cc4190ee111ae06e84e688d30d441a24465839a0e4a0dec6c50379118e261801c88c30c0415842ed8b660bb42864221878e1182109c2210426165a230c3bb0b29113615d843e88670e24030442f8fb610bc3f0443187aa1082217c7d30fba092c3ea442d863618a430c442b898a1862214c65b0b0110961ba8838811f023c386863e8847090c2cd44218472167220dc239056110660ee874488230b540a440d981ba0362007c0cf001d0ad629082b4835f147c0d743ed8c4e18a40c48019030e028c21f81cd00010d9632983ec81db073c07642bd8cae0af2174c64f05d10a061b2828085a319345a1428d85a20a321ffc3ff00fe004c00a828f014a10e2201c4ed02b90ffe04e809f051e006c21c42e183ee0b821fec31b067d0fb61c38b4287b30db41f243d38902075432285548797153c0d642ef8b5a22e2150c37105420142076c0ed05dd017e25d805e8787073c08a43b78b1a007210cc2190e0d0ed62f180a50bc90ea629384d68333066403e43a18c9e18da1cfc5770ae218da1ccc2e307390e5e2ca837f8c26135a1bec5b5058d0dee243800086f3001401843778b0a165a1b6c52703ad07a625c852703d1056e0ad84cd0a090dae2da859486cf16f431b43638c9a186a1afca47025e28f219dc399066f024c3874325826a04ec54343078226043429484d085ff00bc05f805a85e311fc1fa41578c9e055a177c51103150aee26183c70c31052630286310c1102c62a380b10292194431284eb057615f419d84b909a205c458642ed811e1b82175c6290c6d0ba62ec806285cf12e430c42e58cbe18da170c5250b010a1e1c3828685bb1304103804e8497092c16242d786c60afa165c635034e069401b807e858f16142ca42c58a62142a161c3cb07b20072160c03b01050a7e14f8a7a857f196430e42bd89ea187a15dc4b90a8e139a0fcc1f907650ae62508582856f16d431b42b589fe1342159c52109d6075a143c65300c10a162c2861885071304029428189fa188a13fc61904420dc213dc0d10965072606681c9014d09e6019805a84df0fa400e426388fe018a126c4f50499097e16980a684a7071c0534251949616bc522424d8cae186a0afc0c702be016a103c477040d092e370808f0b8e16c2120c0c300fd089e1c0831b0095083e10783b2843f2bec31e420f8246160a0c2c52109a1045606f81848223) (ReplayFast.packedGroup 6 0x184c00e850502c704a41db84e6800f001c016818b079e10d2052c1290685001e00385b50a2e00b40c5816303520f3c00e85050252131459884e7014a00041cc41d1982a0d020e1c311085506a6016852b0b6a1f7c1ed83968347185c1a0418b8b6a0f7c2ab41638a5616d432e830b03ce2cec31b860b0b2a114c225818b001e0002016c5b50a2e00b411c830109260ddc2ce85970562183430a8587007601bc0f981d902c6052c16a821280ff02fc03f40a98b0e0f442ca402d8b6a07443ef81a30a521214054837d0352196c301860b0bb6177425583ff044200b402d81d903160dec00441a98b6a02a43ef837d07a2121428b82cb03a202a40e185db044217741be87df099a13242da81a30a5207c41e884850a2e161429481a908ca00045a0801c838702a41be87df099a16d40d1852903e212140a481bd03da06ac5a3866281531f7c24285290b6a145c05480af8b2a184c2d440a98b6a1f7c242851707a20b2c05484eb0fbd02a62da85170b6a1f7c29481a3085e18ac24284bf015e16742ca84d70c2a03dc05440af8fbe12141e882cb03461f7c2da8529044612142668b47091e06ac057809d038512162da83b187c2155a111c65d03ce07c430581f7093e0f8c1d841a383a20a440d18589045e095418e8222834716d40e8830b05f2068c3ef83e107a21214248449797560002248c5b503a20c2c17c81a309220acc3ef41a38b3a165412e8269034512460e882910fbe0f441f0849701ee0c44248801c89430d1412e8597093318541a0449787c20c341858529168e070a248c589045e095411141c380fe06a40d581c30409123e03f81ed087d07ce32e81d9085d07c632e83210c16026c0f980c5086507462da848f000d052e2e98529097e052c00e41a38c2a0742057c2c3015e15620bec43b000103f600e817d0bc903b61978606805b03f40f885010afe068c07684d28053109c047400d805a00a4006448f8c52076223dc3db08bd11461e884bd09ad0a7e56c829f15a110fe197814880d3075403444358c4e0c44325429185920a42219c63710ae069a110c221087106f604d81bc885f0c841978602885301042ca4029970a2e4414d80288317069c0d5818b01be24d401f8001077600721b1c3630f09062e00d80170c4e062c33b80a3073b2eec00040a1873a10ac05043ff894607b21f1c2db0bd50ede23e83f4814b07542aa80a507250e6e1ba839a873b0c4c30c41a582c20bc40a4414b859603dc0be80ef034a052c2e843218c160c84301439986221862074c34301d218621b7c09d01360e4a1b1c7b904fa201219bc5970c2a0ca219ac0f500390c6618b831900390c4618e8310865f027404f85ea86471524214432188ea12ba188c31f00390ba623984ae8427084c0a481410529074619f834303a20e4a16ac5b505aa084c14a42e5898a0c7c30c42cb8a5212fc00e80f709a5076629281d8858b038407186188587027c0518204857314941724173963205cc21a8b22850311442c1427f84ea09e4138427b833e0ca20d7c4f30571054e19b863e81f7129424c80a6810b14a42694007800e02143fd831502a6042419780fb0a5206ba125c619048b162c1db4215879a135a0d7c629035d07fe1a881c18cba14520d7c23b045a067c25f80b909ad067e116823b003906062db845e82a7021400388908227193c2ec82e90c06048c3004085810a001c18d88890fda0d3c0a940fb802e1752042c2d70109024e27781d6810b0b2c0038181022606bc04287fd0f9a1fdc2e187d70a8e1fe2042c19f035e03ec04288751126024c446888f0e9a109c0ff81e3058a219c36284890dd615820d7c7e3010a22120cfc7bd010a21220bdc4ef0c35054e084832a8227001c314852b0ab6044c3fc8085111d044e0c0817b000e0b2c314852b0fae12e4277857103ae041c1e681130ba6054c2f1417b800e0b2c07d80851092024e3ce88930e9a223417181e30b8e024c2fc848f033e219a0a9c17b036a014419a804a8127024c37e41138a5612e42b881070226054a0cfc4f906ba18820cdc4f90c41024e049839883030604260831b02a718a413f853482270f342e9407589020182005c64d00150146273847d0aa9001e0288181042a01d4028851f03020f2c0038533035e18ec0c086050a3e18a414084c10a9a18640298323022501d6028831503021722028c05100ea14bc32681530c7501d60cf863b05ae067c29987d5033e14cc3ed819f0c76014403a83630b6a10fc31483a10a661f4c3dd87cb084e13f439881e313220e74067819b0cc60b0c0dec0a3095d067e314805100ea0e8418a8623033e17f203ac53300a201d431d87d505ae1f6c23d87d30f761e0c3e587dd05c6109c2468a1913d209ec06880a506210286261823280eb08f41a58b2680a3014403a8533112d01d60de85330fb501460288533110e14cc0de87d280a3014403a8533111501d629981bd0fa90146028807507aa070203ac53300ea226c29981bd0fc101d60288533014218ec43b8427049601d444c40a180a214cc0de80a103ff195400541bd862a07fa03ac315037a18242da832106d601d42cb41ff86ba05d203ac17d1331014603a863b00a2054e18a85bb0c1e05f40de86090b2a165c1e7823280a301d4299888b0a6601d431d8315037a01440be889b110e225c18a862910ee)))) (q (q (ReplayFast.packedGroup 6 0x197c0fc420f83ee083c2184449836a0a4a03ac075168503be077834d00390b762a782dc888b154405344438a7211242228443150111265738449150514e65428aed088e2ba20f6c1ed0b0513d6064805a8213042429d40978612025a272c4e50b51048e1c385d280c718045a1812300c513a61e68b56866b041419a44558cba07d2204c5b7027d0f2632f853887232944535855d14d10a662e283e284cf14842be40d78936035a132c39108a9096e2f785f515c9092633782aa8093099c0248259081e00d41dc83f5013e049402d408d853229e2024c40f006a096c02d8035081e09541dc8259003a099426281a5076e0f241308249009213d40dc84e902b213f419887c9112a20242d684090daa02342d1425b8772103c01a809f06220fd41a0825b0b4e2dac0b441c3897e135a0b4c169038517a605684d4851b04e45664091851a024419f45e5876e2c5a297caf70be22b82270c52f09c104061dc810107e9094e25c825309e202b41dc84d08bc708e4180863d03ea144415845018a9214022ecc12901dd08de18885d8845708ac11b801c8bb32edc28745d5897206122d2c6150b55144e549812f153d137626e8ab90be22b2226ec5f50bde2af20a9c1df02a50f2e260854f079603942734263847218f20d6c4dd01ca06b2080c55104c502b60798101003900ae056802a85b316d416c446381a2118a218c65f0a250c0e2df843085d3158c17442158a4e0852006c30300191186322846083df0d4c0f741e589da07920d0c1a10b49123e25c848e8b9b189423f8627166210ac0004511818a1442074c31f01d1036600880d88a7f189c32541af8a4606ba249c5bd0925102e18e853e8233102c08c4199818206622d0c03d16910eee01d83bb089e0f921d2c3a50c6d153608380f7048912ce32d84b287ef0ee45b341038206094a1f1c8050fee17342ea864d100e195440185a107ee1ffc1da85cb07c628ba1fbc5d50c620b1c3ed85d50caa16841ed84ef0a9a1fc43e78803091a0fdc2568a248bab0f8c30d45d386a205de329817687c713bc3ed43c38cba0c2c0fa43058b6a0f0a111c22307c60c122e8c5290805173616887c6841f197c292820f0389172612b82590bcd170e2c281d28b53096423445138a4a144a2a6c24d100912de32d8523096d14be29788c90b9e233a297c5c70b96231a270c8cd11aa1714469447595822aac09a8a6e88c711d42a643e388ea07040d880cf01150f56270860a869f00fc2974205819a08120a7c34f029d0ebe12e860282ef05dc03040a18626028214dc3d508b10a0e273812904dd05de32983af075a05dc5a1406580ca0a6c14f411f8026005c087411d807e047a071c0e308c5012e08e83e30095013e02782828b4b030403ec03700f90f1e1a78b4e85df21c417788be87530f1c21e43058cba16e4182860a869b0f741d4432d85c200f419140ff86260d3407f832c83970c4c1a681ca8b170c4c1a68b508ad308d4217434986260b841a48c1d0759158600c80150219156e31883ac894b2a9c54a813114d10b6e25c84a484a713c40eb420b8c5218945ff839281170b6c1294043841600940218229011619ea2abc5a70c3115362fd84b4808702dc02144178896105a2a5c329169e00f40874425884a216226cc4d90c31143e188834088ab193c03f41cf839e143c0c342e9818a11541744547804a021a2a1c25904e914ee1a58b4e8a6b0f5c201417586960c4c0ba453389de167a298c26d0b2d09461288a408a5f13341f341b38b7606ca28ac20702c2116a211c52904410dfe29383db06fe074a1cdc5bd07c2108a1bac2af018601f20a9c37502a60e6a063c0c704f1144e0fb857e8a23114c340450d8aa2055a280c12b09cd13ce17c825704e913860bb8600878712a4305406f80de0ac2027c3c3009d131e01b8082898716f415844af847216f42cb44a58a4e0f6c26841c3838600720bbc48102ed01fe2a9806080d3073c034402f805e01fa248c39d077600020dcc4b90371123e159852109d611be01f84d0822716f40894461890210aa22cc5bb0b3910d629484d6885f0d2c0a74075876a01d42f34327864e0eca215c2db0bd10efe1df83e48137026c05184b0882f11bc2e6419180ce1cba02ec01100320f92015c191005601721ffc5bd0b29079e2da81e6874f04940b2414d86a20cfc1a1827507060c240a643a18082091a1cbc35d047a0ca430a861d0c62165a1bdc319003a03c4195436182122d3a19dc30b06a20cde12c827083df07bc1c283aa865f08f417042d986161974323860b0c06167423a85eb065e0b64138827306c200d420b432386922d3a170c349029d0b561d3863680bf146c02f412f826204bc52b42cb8c2a0d0a118c64f1685088e2dc865d060a180a110c6250741084e32f82e0841316f421041d38b76074a0f9c5bd046107c628d820883b32cc400040b18ca21464058411384720dda039c5b5022601ca0e4c54b0b01063e2ef818e82ef0b3c0e440b18a86160203cc521016100b62888600800f16d4003823d06960cda003c5b5005a001c03c823908c102be1ba833a800f16d4016852b000e128c32d860b061a144c300847f02ee0c8c0534007805a062c29585b50a2e001c1ed80ae800f00b429585b5000e0df42ca85870353081c0b08458800f06a4016818b0b6a145c1e780070b0a) (q (ReplayFast.packedGroup 6 0xc4c08f81f7009d017e01486270626017c29d40298ad205d429d84c703ba00a41a585690a76131c0ba81350626084c0a782df0b46098412e85f5001a0d02109c3130b460d0a0a1c14313bd04d61a58313026a2d3c07c83e904f508461eb855c826b12e41a5831300520e5c5aa84ef0c5618cc23782e7077e15c2014c135000a05d40148425118504d62b4834b167204d40b6c175112104d609a862506960c4c173816d047a161c2c48539066102d627780b482db21f445d88390efe22940df816d05d906fe0df88ba80bf017c15d84d2841f0c941af41fb921e28dc0988a7283030804148899c81c70074071846a80732d3c07c81f90a4e0d840fd83cd030200e421741fb862609ea0fcc6250c9e10220fbc62f0bf1078e31285f883bb10bc0edc22d0396162c12e8261001a17d407fc31301fe05a41e2801c809f14fc24a804e838b0e3c12b833e826b146c1e584ed05b903ee07d813503c61df2014c8bb10fa22e446180291149061625c84e90a720db209ac74701f61dd205ec521030a11bc05e40f581ea1caa097c135025e28fa02ac26b00a906b60d6844c806b00d402d41bf907209f43d3419f891611720a1c897097a20aa09dc3750555047643d848c80ab015419040fb83ba076c42a40f58eaa077c3a340d98c4e0e02068c1bf1569001619182e1047a0d6c00282bf1121001617080f9000a08ec116826e800b0344308862b000a0d6c597832b04d6054419340d186b60014170831304c20d0c050c12902d609ea002c35b000a0b8419680d903ee149432f83c9038a0e141c180a10c5a10cc0618241014e03ec2a28212814307141c183850792083c19180f505c20ae4050813b0552147c0538545073e084a002c35b01a21844194823506b6036432f80d10c220ca4195854b000a2f84068c32f05c20d6c18980d901a2050c1a182110cbe0c8c1d981f9065a0af412c819f05be047400c84c502c615e41fc8868833f10c407c80b90039050e32f83ad076607ec0fc833d04fd034606c865f01a20e8c1a440d181b2197c1ad80d1028613dc1d3414386260b842d1825d06850346275852108620344140863681a313ac29080d081b30d6c00480d8806318bc313862d000212442004005800200c4006825d0009036616b835b062605ac196832305c205d42b4822d033e00741db80f9098a03640a184e6833f067c17041438a0a13641e2837a827714940a1813b042503462c1857f01a2050c23984b08233034408c413b8a92151417d41358a2604ec09a8a888aa700641f344b589a218d42cd407188ba01c425a448d90e62194246886e825f04bc524454f8b0a0a1431685948a971ea4603452f8a4e117222fcacb14e204d455640ab815602cc53b440188be10ea1cfc39f01f617021fdca5f14c216bc52d43f988020fec20283f914c90fee53683fb15d5147e32f854e862f13341e6831689ab2bc457685af15b513061ed84ac84b7096c57c8ae30be62bd225ec27d0f3d121e2448882859f0b3c2f3440195de29a42008ae888b3189c28f8366888b026418882e685930f6c2d841038a4e040a037c19300de029a145c113059108ae00d8301045616e4145443989aa2c7218bc31706550b06160810e85d7193c17544198aa611121c5c49d0c150dfe1ed84588633074c2fe837e85230a44243841910a50c5e30b8316858b1614162421f8b1a087a179c5870abd085625e821485bf0c4c2a5406585be0192027c4c1009d0a463b8872903c61dea08ac2b1055e0bcc14a405f89a610e4051811500bd09c61488270833f0c4c1a58259068604a40b5819e862f0c5c29c834d06310a9e1c6838b014d096e12d852e84830a9c12042498a3614d20b3c3d7041105960b380dd02c908c627681e0831f0924139407f8c9e01fc0c78230807300e42fd43358bc608ec11683348bc70ca4198810506310cd619a83190655020624e8148805f0204017442187b617ba164c5b90602108411c85e30562193c16445e38b72178a110c221000d04fe2df813e8acf16142b34245848a16aa307c26104da0d0a2f2c5930bc9045e08b83aa8abf0f3c2af460984ee0ccc139430d8c9e09942868601014e0c1618683048c0f0d1c12b80748c0b13140b141b38b7606ca300c38f0bc208c21ccc3d1073117be29485bb03d2116407b85ee8bff08fc117801c8b33000424b800c8abb16642ce86130ab917f62c385890a710e662c283e1073117be05485950c2618342f74501897213ac280437986f20002028c40309da146c02884e6882307542aa42c98a2217f2147c28f05921042028c1d500a117f634080c3087d17ee03d87a9087d17962648618897f14440a44233897212fa050c2330b0e02820d9c59d079e06ca20ec4f105b50b162c385e485832cfc162402f858200bc20e45f98626152c2facb3f05c917c623986008b4704a42a544d58cb613521c0c5190c6d07fe1c081fe80bf017c23c84d38976146c02744bf8c3218bc269437986f200321ccc4bf0731127624e84a9014d0a2e14582aa8a73042c2d144d58b6e14e4061817287b30f6426a446f88de134a2f7c5a109ad1756020861e8ba70a1c2408364873b082c1ce45a78622029408645a381f200722bec35106120eaa0e1c0f7038513961c384e5050d03fe11d80fe8abb18d4268454f83f62d4a29cc5b7170510c627585d483f3) (ReplayFast.packedGroup 6 0xbe18681f700fe0e1c005838f071207640028625024209240f285d1097213b401e8b2507de0a0c0e285510c8a10642b08201060e10dc0948209179e00bc02b825501fe03ec0b181ac80ff0764312818d0c2618542c2858700fe07dc20181e50c661684094860683ef002c115418d87d218940c6407f8c9e0c1403f41f58c9e07d20ecc00500160f5c3ef413d949204f454f41cb813a027c254830f0ab106be0028808835b29641468aa083372a6c5298131151d0646313833303b101661de823480ab016402a4051886201420bdc63302f5063617285fe803f16d428b823904c6124c1808115003e12fa0c5cb3904b905ce3f687f502e605f61ab81ac82e71fd40b987f307c61fbc2e28b6d06ae19340cd83b50f8a16b4579417389fe1fd20b6c5b50396001a080c64f07ea04042c3836a82c70a64404411b800a03b207fc75b032202841058a7c81db1ccc299873081af1164145402d817609e42ce400f8b6a035c1268005005a003c32d80ed0fbd0286050875a81db14840c640c3800a1f22058c4290b2d00b62da802d0cb6151405881f50c0612ac2b1811b02f902c62a28549012901ee1f185cf101500b600784a3005a02c4291816d096e16d432d8438805b0934007865b005a06bc003402d81da191c25185b50cb600b406180ff031601ea016c0ed001e196c25184b70b6a191c291845b08f200b2076c00f096e128c2da865b01da058c0b940ed894616d432d87a90c15003e32d85b5001e15e430580ed0ae609a41358009056d003e2da865b001e15b41ea400f8b6a12cc12084770b6a196c2bd823d001e125c30140ff8cb607da076c0ff000a03b207fc647161a18f2076c5b50cb603b407f427b8c7a07d405d8276847b16d406b865b0946127c2ba817c83231d2c0c8872a82c714640b140ed8ae6159411e40c3818603b20cec03701be0674086401b803600541234271893a064c0fa426f86d22f3a133c005022109961dc831081d30d44074425d876a2bca0d9c2f30bfe06ca0fbc21304720dfc181811303ee06cc1328b6d04b9010e5458a91151a28ec549840500850996285800504720dfc3ef425d8a0a05aa12bc311067d05f60be8636822f045c16c4255800a2002120c005047b196c133861b0fbd08ee00283e2846b13241f340b7816602dc54e422d800a1f5a115c0050fbd045e1a88116808318543db84988073010401c4139826e04e452b4215800a1fea109c60d095d082e397827d0e7d07e60088552828302740a041f78b762bfa0d1ca9114aa04c454e4027814e009c0e381a283e315842d341e3854222d20eec97504e1076e3ee87e10b961f620ebc4dd158e2b3c2f98aba83970f5c2f6859483930c4400e816907da05d20b7c239053616f4089816f022a01dc04c846d003907161f480ac82eb0c7c0ba41bb87ae0ad20dbc4eb05b5050e2908252822f18041858387050e045c22a410b8c4e07c40a1810a81d313942d9825908fe03a40c2809681d309642c285b30b9a03a423f83370bfe0ee42ca842b0ab505be0088019025205bc28741ad8c3a18c416383770c56161412c80e9077217fa0cfc5950b2e01040b44197879e0f7c1884195833e12b20c2c38502560d12052c31f0149037618f80dd15f9047608e88b3090e21ca0c0c22b003905de240814882eb13142ec416f846e0e4c05183f481a305bc0688a9682df06dc0dd8aa880fb01f408a416d8ca207220b5c0190c09014625c805081df085407740db800a036a0b1c5410b01053e2c283770aee18b417281088287189c25d81f108160e6203ec03700f9040e2788102826b12e427885e8823f02dc2a340758ca601d2087c4ed0421042e25c83d102c604261f083d10889040e25c81b9024a0edc16283d1096903fe2cb860d0c6d03e625c81d708de15840b1810c81b30e1c0bb40c981920ac2025c04b0326052203ec13b00fa027414a40d78cb60362050c74f084e1d2a037c4f103c1013e592816e805316e4037400580520c4c002834b04b20cfc1a1812b0416028201cc03b022900a601c835d00520cd41898b6d0c5605aa014c039009e00a4285858b01e218ac07f4029885e0c4c027802900720e5c11d810f16da18ac2fa402980720d7401484ef097203e4274827a809f0f1c01cc039085e08ec11683150c5205a40ba804e8123035c0a4405f8b8a1d6a01cc16d0212001402f856906960c4c048803902ea10bc19581030b16072c0ed8257032a0e4a081c31306960cac11d80290b6e001416085a3042618ac1a08beb075d00e6048805f0a7610bc085810304ba095c11680290b6e0c4c1a585690072061429c831701ae126c233852f025617ac15d81970681040e217822d0052149c2db8313069615a4002833f06860dbc095807b0072061418b820b093606b4297409180be15a4189834b076a1384048814300be15a41a58313012213841da80290242040c17781bf15bd040e11e831880bf00a402f85b70c9e0d2c18981c504ca040c0ba81e30b1610bc12e810581ae182a081c1f90051017e014805f020605b202fc16d02ea0014014812100f20bbc0c0402986960c4c014842f0a76041402f822d16da18ac0b483c50669017e014810902d900a61a580290c520c54593822d047a08ec0b4804f82d6163a014c0290c4e0d2c189805f169e05d42fa804f16a203fe12a80fe809f))) (q (q (ReplayFast.packedGroup 6 0x108c0b6407d8a4e14da03dc0730bc901de278815c80b31754139805901b5019625380da8093012427f800504761f8c3f4804916da0d5c0be864d0fca0ed42e28af300ca01a2039c3d107c20c42035c5c707c501a62d6806080cb0b4402440638bda161c2c483e10bad018603085330185018600287c280af12b4578404f85c602ba025c52b03a60f6c11f822f038617fa023c02f000d00ee14f8047011a29fa014c58501ce165200fc01f00ae013c01d85bd00d2044c1318493060208e414482b1005205dc025402988e600a428840578c2a12ba01dc1f30b7a0c6c314819f0b0a161c3098263060208e4158803b030204a40d2840d09cd013e2de864f00d612bc30a858700ca018c0278061071a0a9c0c981f5018a106a027c2eb0b7a013c32781f3001e01a41e98271032607d402b801d05d214b4158824301f9018e32780630c0501ae175851d0c9e035a033c80b02e61d8c3e087b900f6054a032c64f0bbe17c40ab403186de00c202fc5bb08f50176440879b04fa209a02bc5b70209013e32785e105ea180a024c0050fd5011e14f8065053a2b4a022c7d10ec6019c3c2402f801e00ba021c00502e5009e0d081ec803707fc09680270086011c111833b006601142ed85dd0035011e1e180bb06f9006e01982590036091c188858d030a095c1a180a716d6138c30c40458b66087c1234043804e0c2c2a140278616010c06c802704ee088c02281e700360692022c04309e603640a24027801207040d8865d039613cc111830b038e0e2c13a8339038e13cc13b85b50036013c013847f0101010e021830b0cba06c4209860b0292156c02b847f0115010e0968043018e06c2021c12d05fe088c0218b4d0616197413d87a7037e0a7a021c21903b901060a8805b017e069a01cc04700b602fc0d54021841e068a00ec005003a1fec2de82130472008409481090b3900862de803904260b9c0b38045047200842c4801d052e0b14275805d03d607a410483e1021201240ba835100820ccc13781cd0c1204ec249820502fe12b408e83a90086083c076404380862a7452a8ac302620282020c021007216f410982e70b12059c0228239058a01741048351021205d41f0804903d213ac2c3801d0082130c0c78199029614441458025023a265202ec03904260b9c0b382c509d616f411c8021003a056c2ce4045824a13c4162402182ce16f41d885bd047200e410982e70b0e162425c8285088a04a40b583410042149c29484cb027609bc0ba4021807212e4109828505ce161c2de8239088a05ac27581290682040c024801d06ce008402283010b3a0dfc33084cd04aa04742568641094a2bc402f875c804308e413b401d807212e40bd801d024a142c1ac83430c56086c129401d89de0074315861a803b05ec1ab8039004202e4173809309de12e42378005009a03dc5a280b516aa00743188217036a087412b82ab055e0b2c166819d025604ca026c00d021900e630a803907fe0134010803980720992026c3130ff500e618e831b062618541cd805d009a00e202ec4b90b7e01dc1a6803d022900e600a84b908de18d42948039026a0784036807c809b13bc3fd404985fe032402d4045874a0102010c17b0ae1004600680190022005c2c981c8801b00340228021000a04441eb859f0ff50116006802109da099a012c0fb01e90036010800d099a099a006c04502d600341358269004900360b5800d00570d4406e400d8032004400b80e3008a05ac02481d50042001408884c5063e00ac0a881fd01820804006856f050a036c09f805c809304a418f81d080570084022812902d600440028019098a005c071847d063e0754024851105fe0e742cf828501b605c41dd82a5029203b401588bb0f92202412d81d7080e04dc12840498032004400b80e303aa11f40b5804500420c7c0888049009a042c0078073082101362628019002e0e8402e839d0b7e0ab40b882d301210126008801902d6005c07184610092004400c816b0b660f92024c0190022005c07181d508fa0f6c1d080dd073a167c09f85bf055a09b4321825f01a615ac33040458042001408884cd099e001408880f901ba053c1ab87fa8057117c09c813c804b131418f80a50012155a010c017003202b40158b3703f201242dd8025025a037c09480d506ee0d540b58aa3156205540ac8045156e297459480b3010e2b5c33c8021049e29e4202851115a9012618f8011002e01fc1aa864904c20022015c31f0c9200ac20780490b260b940c880088093140c07887fa805713ec1aa802a804b0d54112802500570c7c0948341014a00640088237002e038c23e804903aa059405380cd04ed009618f81290682089400b8019015a04b406f84c501aa13dc27d834f09fa05540ac8b37001211042dd8609004a290c5288a4d008a1a445f2802b1472144422b844f0a7a0a8c02983a506ce0dc4044864302dd009622080df02520354012806b015601343398675178a2f940228a99152e00ac53a406b844a002418f81290682005c30485bb01be035428884570a7a0a8c1d2829706ce0dc407f816f0c860834068806a8113299c5358391149a1424450406b804a08a43548089178a19d403580b7009903fe56d8ab314c6047c552407f832e164c0b4402f80161434039810080170764017800b000a167431a84030fbd) (ReplayFast.packedGroup 6 0xb52008c0010236006c2188063001a00441f78042802300342938351000e16cc00840158002046c00d80630aee1674009c00106a210c403186350b7614d400680070023138402b400b800210c4031800b001b0d441c3865300ea0eb2005c00106a217440318529011210c400180070b66138402b82c900e2012a003c0e90769000e0318003001a0792001c003000200741fe4003803a000c11d848f00c60f8400980010526001c01e80370016149c2dd807d0b8611740ca835104aa107c18480cf0afa00ec1b98387011e1ed2005c48f003a018c01b801305260f8400084ad023a0d4456d83c108860172003c01d00260a4c001848f00c60f8400a8001097207a426b808b012203a408e84ad04760d4409183b509a9000e24280628003018c002801d0002123c001803d006e041c008800b0906017c003401180c60004001800d807a043a005c485002a002c29385bb0b861452005c4ad010d000e000806307c212e426b8635000600cc2ce4007890a0472001c06300020f8425c8013002a04d42478435040207840f482310236001400380190005001e24284ac8007137c010400180c612e40058001001a0acc0f48007008e021421a84ad023a01cc00882c302be000c1428b0a8023018c00681e90566002c0038047023a12b400084b9086a016408d8011002e000c10781290211005e25c843500720212008c063000200341598007097210d403981e90016011c08e84ad02362afc4cb81090c3204a42c880110041001e031801d000a002c000800d056607a410080250106005c00f85b50046001c054844480331f440408172802f001c00e8063001a07a4041800105660094100800b00b6032c04c8031088a0424228836b0c6a04742988abe800f0074031800d03d2020c00082b3004a08040058005002e0064094817503920fb42c282c5004e01ec2c883c1000e13d4016805b013a027c01785e703ae2022017c02f087d001e11d811b03f604bc0038021023a018414782f107f6293c14e8784804f00040318005002e003400c81c90b0a09540f4801d047605d4075812901060acc01282010972135c31a80530b3a046c30781d1033607ec1b983890fa2202c223808e801b018c25c802701ee0384006854f004e03dc0208001001a10c4012820100c6038406f81290032002c25c816b09960f0402484db07ea0bc40b080a3008a0474017863d0292078c0e84045958a2b0c2848aae8083009c07b800d00c6002c2b380630b76149c00c81a8804f00040318005021a10840008063000a043400e84b9004e01142164027803a018c0058001000a04340238059009e10c4275850107a21114316862b009a2d940138433008202442cc404f803a002c00284b9095a04741b1804f08922752000c05101e60002028c4f10016018c09282c500de01cc1194001968e002c031801d083a020c0028001005e01e400fc4ad023a021a000c4b909e2018c0dc847d083a0144317804d003e134400083b903aa0e72028c06309e2002c09282c50972186418e814309e2002c0318125058a12e42168b47000a11141f9806704a9002e03181e50a6a18bc00580f307d21112005c4b900c606ec00584ed03ca0f5c00283070252038402881d10421014e04585290972073c02980e5011a139c00c80eb01460734276834704b20fd2031c53304290166294822a808b1854031404385ae0d4427083b5140100d61a88255000a00fc1da803515e500fe1a885d306ca0e1c2f382cf0b920d1404e83ab04ea051c13f401b86a2006a01ac0691011007e23c809280230f5c01a826d013e0ddc58540078a66007c2478011042a0f6c1eb809b000e16141e8831101d212e4238839d0c31007e00880a1042900460218511003e001401780070972096420b804500220f6c1e6849b0622007432480bb007e0de40a683d9049601640ba812905f202540c18465068d00461f983e50c8e00442ff404584b212e41ee83e10baa046427580bc8087001c02183dd04b2175424781188087001c12c84b900fe14a400f800708e20fdc00e8b470896128c22980bb06f201941398463012a16ac2d282450b1a1534093817901dd001e299806b000a001c05087fa800f00140038533005e202a003c00700d6010a003c53300d6001c022821507b6028431c8215028200143e08b5903cd0116299801e800f14cc003801f87ae0852003c533000a08541ed806b0142011c0de83950c7205040038511003e1d8c02281df122d02861eb84c080d701ac1eb84150b3e0852035c24d04aa08540078069035d013e3c286290c4a01ac0274061880a018204bc5070aa9024e283843a8123141c21e408d8a0e061a029c5070311012602980488117146c024404d8c4e012201fc03f0099022627f822080631894018405f8a4e017a00dc005003501fe27f807e809f1ee404487b91012202c02787c101d20852044c06b101620241da8a01009e0d443e04087808a24a2016c0cb005900be27f802f042902062448060800f003c067849d000e080a00fc07f003d01ae405806b101101d603a8469010204ac1f5809680eb0bf410c8227000a0d44185808107de0bdc03a83b509c20d8c56e4081861603a41a8830b05ee01d427083b500ae16ec25081290365015e08e805680e306dc1ed85bb040e0fc403885f68063027c314803080ff)) (q (ReplayFast.packedGroup 3 0x13640cb80148003003c008800d0002001400b801300d2076c0014019800208b200bc0050fb100560058631000200a2009c00500021f72001c18b000500463108002801f2d34001400d89f2000a005c61d000500261ab8002800f2ce4001c0050fbe000629980630002000c20e81b9024a0d4c23e800707ae2c2c2d985a9070e10ac00785b50cba0c2c08b80550a85001e00181b908fa0004031843100ee022c0068097070a01d40f7400380c6000c1eb811b0002006c074803f09c200d2001c0030236000403180050972002c1a8801b002a004429a84d7021a01b40f88129005609840e8803f0012001c27084750026) (ReplayFast.packedGroup 0 0x12001c008800d00020064008800b0b0a18c431580b10b2a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25661 : (runProg 6 (evenMask 217) (s25661,get4 s25661 0) p25661).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [43, 54] [57] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h69 h84 h91 h94 h99 h107 h116 h117
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u35 := (R u99 Z1765 99)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u58 (R u57 Z2933 57) 58)
  have u49 := (R u58 (R u57 Z2935 57) 58)
  have u41 := (R u58 (R u57 Z2936 57) 58)
  have u122 := (R u58 Z2965 58)
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u60 := (R u62 (R u58 (R u57 Z2966 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2970 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2971 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2972 57) 58) 62)
  have good : Claims4 f s25661 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5410 u26 26) u60 60),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z807,(R u58 (R Z6565 u28 28) 58),Z807,Z807⟩,Z1834,(R Z2925 u116 116)⟩,⟨⟨(R Z297 u69 69),(R (R Z5748 u60 60) u117 117),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1044,(R Z6993 u28 28),Z1044,Z1044⟩,(R u71 Z2023 71),Z3375⟩,⟨⟨Z481,(R Z5992 u28 28),Z481,Z481⟩,(R u84 Z1221 84),Z2281,Z3866⟩,⟨⟨Z635,Z6292,Z635,Z635⟩,(R u91 Z1580 91),Z2504,Z5048⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5534,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z856 65),(R Z6668 u116 116),(R u65 Z856 65),(R u65 Z856 65)⟩,Z1873,(R (R (R Z3121 u116 116) u122 122) u123 123)⟩,⟨⟨(R u71 Z330 71),(R Z5821 u60 60),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1103,Z7201,Z1103,Z1103⟩,Z2067,Z3447⟩,⟨⟨(R (R Z518 u27 27) u43 43),Z6060,(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,(R u121 Z1279 121),(R u126 Z2386 126),Z4465⟩,⟨⟨Z689,Z6348,Z689,Z689⟩,Z1638,Z2620,(R Z5286 u50 50)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5580,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z908,Z6752,Z908,Z908⟩,Z1924,Z3246⟩,⟨⟨(R u71 Z362 71),(R Z5861 u50 50),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1145 7),(R Z7452 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u121 (R u107 Z2121 107) 121),Z3524⟩,⟨⟨Z574,Z6136,Z574,Z574⟩,(R (R u91 Z1390 91) u123 123),(R u107 Z2428 107),Z4825⟩,⟨⟨(R u7 Z725 7),Z6432,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u99 (R u65 Z1698 65) 99),(R Z2821 u117 117),(R (R Z5350 u26 26) u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5649 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z999 84),Z6805,(R u84 Z999 84),(R u84 Z999 84)⟩,Z1977,Z3315⟩,⟨⟨(R u65 Z421 65),(R u58 Z5898 58),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1196,Z7723,Z1196,Z1196⟩,(R u107 Z2228 107),Z3738⟩,⟨⟨Z593,Z6224,Z593,Z593⟩,(R u84 Z1437 84),(R (R Z2478 u46 46) u64 64),Z4929⟩,⟨⟨Z775,Z6492,Z775,Z775⟩,Z1758,Z2860,(R (R Z5381 u26 26) u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5415 u26 26) u60 60),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z811,Z6584,Z811,Z811⟩,(R Z1842 u35 35),(R Z2929 u116 116)⟩,⟨⟨(R u7 Z304 7),(R (R Z5768 u42 42) u50 50),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1051,(R Z7051 u116 116),Z1051,Z1051⟩,Z2041,Z3385⟩,⟨⟨Z485,Z6016,Z485,Z485⟩,(R u84 Z1225 84),Z2310,Z3881⟩,⟨⟨(R Z650 u69 69),Z6308,(R Z650 u69 69),(R Z650 u69 69)⟩,(R u91 Z1592 91),(R u121 Z2542 121),Z5223⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5543 u42 42),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z887 u20 20) u50 50),(R Z6684 u116 116),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,Z1885,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z334,Z5829,Z334,Z334⟩,⟨Z1115,(R Z7254 u28 28),Z1115,Z1115⟩,Z2075,Z3488⟩,⟨⟨(R u107 (R u91 Z535 91) 107),(R u58 Z6081 58),(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,(R (R Z1336 u94 94) u122 122),(R u126 Z2393 126),(R Z4745 u50 50)⟩,⟨⟨(R Z703 u94 94),(R Z6364 u28 28),(R Z703 u94 94),(R Z703 u94 94)⟩,Z1649,(R u99 Z2658 99),(R Z5303 u117 117)⟩⟩,⟨⟨⟨Z141,(R (R Z5611 u42 42) u50 50),Z141,Z141⟩,⟨Z917,(R Z6762 u116 116),Z917,Z917⟩,Z1937,(R Z3259 u123 123)⟩,⟨⟨(R u71 Z366 71),(R Z5866 u60 60),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1158 71),Z7482,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2164,Z3548⟩,⟨⟨Z578,Z6168,Z578,Z578⟩,(R u91 Z1421 91),(R u107 Z2434 107),Z4837⟩,⟨⟨(R u71 Z740 71),Z6448,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1712,Z2828,(R (R Z5361 u26 26) u60 60)⟩⟩,⟨⟨⟨Z268,(R (R Z5670 u42 42) u60 60),Z268,Z268⟩,⟨(R u84 Z1007 84),(R Z6843 u28 28),(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R u7 Z1992 7),Z3321⟩,⟨⟨(R u65 Z428 65),(R u58 Z5918 58),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1203 u20 20),(R Z7743 u28 28),(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2242,Z3756⟩,⟨⟨Z599,Z6240,Z599,Z599⟩,Z1487,Z2487,Z4971⟩,⟨⟨Z782,(R u58 Z6509 58),Z782,Z782⟩,(R u107 (R u99 Z1793 99) 107),(R Z2875 u117 117),(R Z5394 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5513,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z840 65),Z6600,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u99 Z1849 99),(R u121 Z2960 121)⟩,⟨⟨(R u7 Z311 7),(R (R (R Z5777 u42 42) u50 50) u60 60),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R (R Z1073 u69 69) u117 117),Z7077,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,Z2052,Z3424⟩,⟨⟨Z489,Z6032,Z489,Z489⟩,Z1232,Z2334,Z4069⟩,⟨⟨Z654,(R u58 Z6325 58),Z654,Z654⟩,(R u91 Z1598 91),Z2592,Z5234⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5563,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z897,Z6700,Z897,Z897⟩,Z1895,(R u126 Z3201 126)⟩,⟨⟨(R u7 Z338 7),Z5836,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1128 u94 94),(R Z7310 u28 28),(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2079,Z3500⟩,⟨⟨Z548,Z6100,Z548,Z548⟩,(R (R Z1340 u94 94) u122 122),Z2404,(R (R Z4789 u26 26) u42 42)⟩,⟨⟨(R u7 Z710 7),Z6392,(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1656 u94 94),(R (R (R Z2740 u49 49) u54 54) u61 61),(R Z5309 u117 117)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5631,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z942 u20 20) u27 27),(R Z6783 u28 28),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,Z1962,(R u126 Z3293 126)⟩,⟨⟨(R u71 Z370 71),(R Z5870 u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1167 71),(R Z7502 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R Z2183 u122 122),Z3619⟩,⟨⟨Z583,Z6184,Z583,Z583⟩,(R u91 (R u84 Z1425 84) 91),(R u107 Z2444 107),Z4882⟩,⟨⟨(R u71 Z748 71),Z6464,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1746,Z2839,(R (R Z5371 u26 26) u60 60)⟩⟩,⟨⟨⟨Z288,(R (R Z5696 u50 50) u60 60),Z288,Z288⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z6879 u116 116),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,(R u99 (R u71 Z2010 71) 99),Z3326⟩,⟨⟨Z469,Z5960,Z469,Z469⟩,⟨(R Z1207 u20 20),(R Z7762 u28 28),(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R u107 Z2272 107),Z3806⟩,⟨⟨Z620,(R Z6256 u28 28),Z620,Z620⟩,(R Z1498 u94 94),Z2491,(R Z4985 u50 50)⟩,⟨⟨Z797,Z6524,Z797,Z797⟩,(R u107 (R u99 Z1802 99) 107),Z2885,(R (R Z5399 u26 26) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5520,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z849 65),(R u58 Z6653 58),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1859,(R (R (R u121 Z2964 121) u122 122) u123 123)⟩,⟨⟨(R u7 Z317 7),(R (R Z5786 u42 42) u60 60),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1077,(R Z7192 u28 28),Z1077,Z1077⟩,Z2058,Z3441⟩,⟨⟨(R Z514 u27 27),Z6044,(R Z514 u27 27),(R Z514 u27 27)⟩,(R u121 Z1271 121),(R u126 Z2377 126),Z4389⟩,⟨⟨Z680,Z6336,Z680,Z680⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z2610 u116 116) u122 122),Z5261⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5575 u50 50) u60 60),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z903 84),(R Z6721 u28 28),(R u84 Z903 84),(R u84 Z903 84)⟩,(R (R Z1920 u69 69) u117 117),Z3211⟩,⟨⟨(R u7 Z342 7),(R (R Z5855 u50 50) u60 60),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1137 7),Z7439,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u121 (R u107 Z2112 107) 121),Z3517⟩,⟨⟨Z555,Z6120,Z555,Z555⟩,(R u91 Z1378 91),Z2417,Z4819⟩,⟨⟨(R u7 Z719 7),(R Z6412 u28 28),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u99 (R u65 Z1689 65) 99),(R u126 Z2813 126),(R (R Z5338 u26 26) u60 60)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z5641 u50 50) u60 60),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u91 (R u84 Z952 84) 91),Z6792,(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,Z1971,(R u126 Z3303 126)⟩,⟨⟨(R u1 Z392 1),(R u58 Z5878 58),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1174 71),(R Z7633 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u107 (R u99 Z2217 99) 107),Z3666⟩,⟨⟨Z587,Z6200,Z587,Z587⟩,(R u91 Z1430 91),Z2459,Z4895⟩,⟨⟨Z758,Z6480,Z758,Z758⟩,Z1754,Z2856,(R (R Z5377 u26 26) u42 42)⟩⟩,⟨⟨⟨Z293,Z5731,Z293,Z293⟩,⟨Z1023,(R Z6949 u28 28),Z1023,Z1023⟩,(R u71 Z2018 71),Z3355⟩,⟨⟨Z476,Z5976,Z476,Z476⟩,⟨(R u84 Z1215 84),(R Z7851 u116 116),(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R u107 Z2276 107),Z3826⟩,⟨⟨Z626,Z6276,Z626,Z626⟩,(R Z1574 u27 27),Z2498,Z5035⟩,⟨⟨Z803,(R Z6548 u28 28),Z803,Z803⟩,Z1830,(R (R Z2902 u54 54) u64 64),(R (R Z5405 u26 26) u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5412 u26 26) u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z808,(R Z6568 u28 28),Z808,Z808⟩,Z1836,(R Z2926 u116 116)⟩,⟨⟨(R Z298 u69 69),(R Z5750 u60 60),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1046,(R Z6995 u28 28),Z1046,Z1046⟩,Z2030,Z3376⟩,⟨⟨Z482,Z5996,Z482,Z482⟩,Z1222,Z2288,Z3868⟩,⟨⟨Z637,Z6296,Z637,Z637⟩,(R u91 Z1584 91),Z2506,(R (R Z5198 u26 26) u42 42)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5535,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z859,Z6672,Z859,Z859⟩,Z1874,(R (R Z3123 u116 116) u122 122)⟩,⟨⟨(R u71 Z331 71),Z5822,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1105,(R Z7205 u28 28),Z1105,Z1105⟩,Z2070,Z3469⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R Z6064 u28 28),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,(R u121 Z1280 121),(R u126 Z2388 126),Z4467⟩,⟨⟨(R Z699 u94 94),Z6352,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1640,(R (R (R Z2637 u35 35) u49 49) u59 59),(R Z5288 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5581 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z909,(R Z6754 u28 28),Z909,Z909⟩,Z1925,Z3247⟩,⟨⟨(R u71 Z363 71),(R (R Z5862 u50 50) u60 60),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1146 7),Z7474,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u121 (R u107 Z2123 107) 121),Z3545⟩,⟨⟨Z575,Z6148,Z575,Z575⟩,(R (R u91 Z1391 91) u123 123),Z2430,Z4830⟩,⟨⟨(R u71 Z733 71),Z6436,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u99 (R u65 Z1700 65) 99),Z2825,(R (R Z5353 u26 26) u42 42)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5651,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1001 84),(R Z6819 u28 28),(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u7 Z1981 7),Z3318⟩,⟨⟨(R u65 Z422 65),(R u58 Z5902 58),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1197,(R Z7728 u116 116),Z1197,Z1197⟩,(R u107 (R u99 Z2230 99) 107),Z3753⟩,⟨⟨Z594,(R Z6228 u116 116),Z594,Z594⟩,(R u84 Z1438 84),Z2482,(R (R Z4950 u26 26) u60 60)⟩,⟨⟨Z777,(R Z6496 u28 28),Z777,Z777⟩,Z1760,(R Z2872 u117 117),(R (R Z5391 u26 26) u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5417 u26 26) u60 60),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z814 1),Z6588,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u99 Z1845 99),(R Z2930 u116 116)⟩,⟨⟨(R u7 Z305 7),(R (R Z5772 u42 42) u60 60),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1054,Z7068,Z1054,Z1054⟩,Z2042,Z3386⟩,⟨⟨Z486,Z6020,Z486,Z486⟩,(R u84 Z1226 84),(R (R (R Z2316 u41 41) u46 46) u61 61),Z3882⟩,⟨⟨(R Z651 u69 69),(R Z6312 u28 28),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1594,(R u121 Z2547 121),Z5224⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5549 u42 42) u60 60),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z891 84),Z6688,(R u84 Z891 84),(R u84 Z891 84)⟩,Z1888,(R u126 Z3195 126)⟩,⟨⟨(R u7 Z335 7),Z5831,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1124 u94 94),(R Z7256 u28 28),(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2076,Z3489⟩,⟨⟨(R u107 (R u91 Z538 91) 107),Z6084,(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,(R (R Z1337 u94 94) u122 122),(R u126 Z2394 126),(R Z4749 u60 60)⟩,⟨⟨(R Z704 u94 94),Z6368,(R Z704 u94 94),(R Z704 u94 94)⟩,(R Z1653 u94 94),(R (R Z2661 u116 116) u123 123),Z5304⟩⟩,⟨⟨⟨Z159,Z5625,Z159,Z159⟩,⟨(R (R Z938 u20 20) u27 27),Z6763,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,Z1951,(R Z3260 u123 123)⟩,⟨⟨(R u71 Z367 71),Z5867,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1161 71),(R Z7484 u116 116),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2175,Z3550⟩,⟨⟨Z579,Z6172,Z579,Z579⟩,(R u91 (R u84 Z1422 84) 91),Z2437,(R Z4857 u60 60)⟩,⟨⟨(R u71 Z742 71),Z6452,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1741,Z2830,(R (R Z5363 u26 26) u42 42)⟩⟩,⟨⟨⟨Z269,(R Z5683 u117 117),Z269,Z269⟩,⟨(R u84 Z1008 84),(R Z6845 u28 28),(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u7 Z1993 7),Z3322⟩,⟨⟨(R u65 Z430 65),(R u58 Z5930 58),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1204 u20 20),(R (R Z7746 u28 28) u116 116),(R Z1204 u20 20),(R Z1204 u20 20)⟩,(R u107 Z2269 107),Z3759⟩,⟨⟨Z606,Z6244,Z606,Z606⟩,(R Z1495 u94 94),Z2488,(R Z4975 u117 117)⟩,⟨⟨Z783,Z6512,Z783,Z783⟩,(R u107 (R u99 Z1796 99) 107),(R Z2877 u117 117),(R (R Z5395 u26 26) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5514,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z843 65),Z6608,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u99 Z1851 99),(R u121 Z2961 121)⟩,⟨⟨(R u7 Z314 7),(R (R Z5778 u42 42) u50 50),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z7080 u116 116),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,Z2054,Z3425⟩,⟨⟨Z490,Z6036,Z490,Z490⟩,(R u121 (R u91 Z1265 91) 121),Z2342,Z4197⟩,⟨⟨Z657,Z6328,Z657,Z657⟩,Z1603,Z2596,(R Z5241 u50 50)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5565,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z899,(R Z6704 u116 116),Z899,Z899⟩,Z1897,(R u126 Z3202 126)⟩,⟨⟨(R u7 Z339 7),(R Z5850 u60 60),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1129,(R Z7333 u28 28),Z1129,Z1129⟩,Z2080,Z3501⟩,⟨⟨Z550,Z6104,Z550,Z550⟩,(R u91 Z1372 91),Z2409,(R (R Z4797 u26 26) u60 60)⟩,⟨⟨(R u7 Z713 7),Z6400,(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1658 u94 94),(R (R (R Z2744 u49 49) u54 54) u61 61),Z5311⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z5632 u50 50),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z943 u27 27),Z6785,(R Z943 u27 27),(R Z943 u27 27)⟩,Z1963,(R u126 Z3294 126)⟩,⟨⟨Z386,(R (R Z5871 u60 60) u117 117),Z386,Z386⟩,⟨(R u71 Z1169 71),(R Z7512 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R Z2185 u122 122),Z3620⟩,⟨⟨Z584,Z6188,Z584,Z584⟩,(R u91 Z1426 91),(R u107 Z2446 107),(R Z4883 u50 50)⟩,⟨⟨(R u71 Z749 71),Z6472,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1749,Z2848,(R (R Z5374 u26 26) u42 42)⟩⟩,⟨⟨⟨Z289,(R Z5705 u60 60),Z289,Z289⟩,⟨(R (R u84 Z1019 84) u116 116),Z6902,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,(R u71 Z2012 71),Z3351⟩,⟨⟨Z470,Z5964,Z470,Z470⟩,⟨(R u84 Z1209 84),(R (R Z7768 u28 28) u116 116),(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R u107 Z2273 107),Z3821⟩,⟨⟨Z621,Z6260,Z621,Z621⟩,Z1553,Z2493,(R Z4987 u117 117)⟩,⟨⟨Z798,(R Z6528 u116 116),Z798,Z798⟩,(R u107 (R u99 Z1805 99) 107),Z2888,(R Z5400 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5524,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z851 65),Z6656,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1862,(R (R (R Z3118 u116 116) u122 122) u123 123)⟩,⟨⟨(R u71 Z320 71),(R (R Z5788 u42 42) u60 60),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1079,Z7194,Z1079,Z1079⟩,Z2059,Z3443⟩,⟨⟨(R Z515 u43 43),Z6048,(R Z515 u43 43),(R Z515 u43 43)⟩,(R u121 (R u91 Z1274 91) 121),(R u126 Z2380 126),(R Z4405 u117 117)⟩,⟨⟨Z682,Z6340,Z682,Z682⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z2611 u122 122),(R Z5266 u60 60)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5576 u50 50),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z904 84),Z6733,(R u84 Z904 84),(R u84 Z904 84)⟩,(R (R Z1921 u69 69) u117 117),Z3231⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5858 u50 50) u60 60) u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1139 7),(R Z7442 u116 116),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u121 Z2115 121),Z3519⟩,⟨⟨Z557,Z6124,Z557,Z557⟩,(R u91 Z1379 91),(R Z2423 u43 43),(R Z4822 u117 117)⟩,⟨⟨(R u7 Z720 7),Z6416,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u65 Z1692 65),(R u126 Z2815 126),(R (R Z5342 u26 26) u42 42)⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z5643 u117 117),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u91 Z958 91),Z6794,(R u91 Z958 91),(R u91 Z958 91)⟩,Z1974,(R u126 Z3304 126)⟩,⟨⟨(R u1 Z398 1),(R u58 Z5886 58),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1175 71),(R Z7647 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u107 (R u99 Z2220 99) 107),Z3668⟩,⟨⟨Z588,Z6212,Z588,Z588⟩,(R u84 Z1431 84),Z2461,(R (R Z4899 u60 60) u117 117)⟩,⟨⟨Z770,Z6484,Z770,Z770⟩,Z1755,Z2857,(R (R (R Z5378 u26 26) u42 42) u117 117)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z5736 u60 60),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1027,(R Z6972 u28 28),Z1027,Z1027⟩,(R u71 Z2019 71),Z3357⟩,⟨⟨Z478,Z5980,Z478,Z478⟩,Z1217,(R u107 Z2277 107),Z3830⟩,⟨⟨Z628,Z6280,Z628,Z628⟩,Z1577,Z2500,(R Z5036 u50 50)⟩,⟨⟨Z804,(R Z6552 u28 28),Z804,Z804⟩,Z1831,Z2914,(R (R (R Z5406 u26 26) u50 50) u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5413 u26 26) u60 60) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z809,Z6572,Z809,Z809⟩,Z1837,(R Z2927 u116 116)⟩,⟨⟨(R u7 Z302 7),(R (R Z5762 u42 42) u50 50),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1047,(R Z6996 u28 28),Z1047,Z1047⟩,Z2031,Z3382⟩,⟨⟨Z483,Z6008,Z483,Z483⟩,Z1223,Z2294,Z3875⟩,⟨⟨(R Z646 u69 69),Z6300,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u91 Z1585 91),(R u121 Z2535 121),(R (R Z5206 u26 26) u60 60)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5538 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z864,(R u58 Z6673 58),Z864,Z864⟩,Z1876,(R u126 (R u121 Z3151 121) 126)⟩,⟨⟨(R u71 Z332 71),(R (R Z5826 u50 50) u60 60),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1108,(R Z7228 u28 28),Z1108,Z1108⟩,Z2071,Z3471⟩,⟨⟨(R u107 (R u91 Z529 91) 107),Z6068,(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,Z1322,(R u126 Z2390 126),(R Z4633 u117 117)⟩,⟨⟨(R Z701 u94 94),Z6356,(R Z701 u94 94),(R Z701 u94 94)⟩,Z1641,(R u99 Z2651 99),(R (R Z5299 u50 50) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5583 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z910,Z6758,Z910,Z910⟩,Z1928,Z3257⟩,⟨⟨(R u71 Z364 71),(R Z5863 u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1148 7),Z7480,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u121 (R u107 Z2125 107) 121),Z3546⟩,⟨⟨Z576,Z6152,Z576,Z576⟩,(R (R u91 Z1392 91) u123 123),(R u107 Z2432 107),(R Z4832 u50 50)⟩,⟨⟨(R u71 Z736 71),Z6440,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u99 (R u65 Z1701 65) 99),Z2826,(R Z5356 u26 26)⟩⟩,⟨⟨⟨Z247,(R Z5661 u60 60),Z247,Z247⟩,⟨(R u84 Z1002 84),(R Z6840 u28 28),(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u7 Z1986 7),Z3319⟩,⟨⟨(R u65 Z424 65),(R u58 Z5906 58),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1198,Z7729,Z1198,Z1198⟩,(R u107 (R u99 Z2233 99) 107),Z3754⟩,⟨⟨Z597,Z6232,Z597,Z597⟩,Z1439,Z2484,Z4966⟩,⟨⟨Z779,Z6500,Z779,Z779⟩,Z1761,(R Z2873 u117 117),(R Z5392 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5509,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z817 1),Z6592,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u99 Z1846 99),(R u121 Z2958 121)⟩,⟨⟨(R u7 Z306 7),(R (R (R Z5775 u42 42) u50 50) u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1070 u69 69),Z7069,(R Z1070 u69 69),(R Z1070 u69 69)⟩,Z2044,Z3388⟩,⟨⟨Z487,Z6028,Z487,Z487⟩,(R u84 Z1227 84),(R (R (R Z2320 u41 41) u46 46) u61 61),Z3884⟩,⟨⟨Z652,Z6316,Z652,Z652⟩,Z1595,(R u121 Z2548 121),Z5227⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5559,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z892 84),Z6692,(R u84 Z892 84),(R u84 Z892 84)⟩,Z1893,(R u126 Z3197 126)⟩,⟨⟨(R u7 Z336 7),(R Z5832 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1126 u94 94),(R Z7288 u116 116),(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2077,Z3495⟩,⟨⟨Z546,Z6092,Z546,Z546⟩,(R Z1338 u122 122),Z2396,Z4770⟩,⟨⟨Z705,Z6380,Z705,Z705⟩,(R Z1654 u94 94),Z2672,(R Z5307 u117 117)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5628 u117 117),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z940 u20 20),(R Z6769 u28 28),(R Z940 u20 20),(R Z940 u20 20)⟩,Z1954,(R u126 Z3291 126)⟩,⟨⟨(R u71 Z368 71),(R Z5868 u60 60),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1163 71),Z7485,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2177,Z3610⟩,⟨⟨Z580,Z6176,Z580,Z580⟩,(R u91 Z1423 91),(R u107 Z2438 107),(R (R Z4862 u42 42) u50 50)⟩,⟨⟨(R u71 Z745 71),(R Z6456 u28 28),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1743,Z2833,(R (R Z5367 u26 26) u50 50)⟩⟩,⟨⟨⟨Z270,Z5686,Z270,Z270⟩,⟨(R u84 Z1010 84),(R (R Z6846 u28 28) u116 116),(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u7 Z1997 7),Z3324⟩,⟨⟨(R u65 Z431 65),(R u58 Z5942 58),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1205 u20 20),(R Z7754 u28 28),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u107 Z2270 107),Z3784⟩,⟨⟨Z609,Z6248,Z609,Z609⟩,(R Z1496 u94 94),Z2489,Z4979⟩,⟨⟨Z788,Z6516,Z788,Z788⟩,(R u99 Z1797 99),Z2878,(R (R Z5397 u26 26) u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5517 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z845 65),Z6620,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1855,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z315 7),(R (R Z5781 u42 42) u60 60),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1075 u69 69) u117 117),(R Z7132 u28 28),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,Z2055,Z3427⟩,⟨⟨Z492,Z6040,Z492,Z492⟩,(R u121 Z1268 121),Z2344,Z4221⟩,⟨⟨Z663,(R u58 Z6329 58),Z663,Z663⟩,Z1606,(R (R Z2607 u116 116) u122 122),(R Z5243 u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5571,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z901 84),Z6708,(R u84 Z901 84),(R u84 Z901 84)⟩,Z1898,(R u126 Z3207 126)⟩,⟨⟨(R u7 Z340 7),(R (R Z5853 u50 50) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1132 7),(R Z7359 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2081,Z3503⟩,⟨⟨Z551,Z6108,Z551,Z551⟩,(R u91 Z1373 91),Z2411,Z4815⟩,⟨⟨(R u7 Z714 7),Z6404,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1659,(R u126 Z2809 126),(R Z5312 u60 60)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z5636 u60 60),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u91 (R u84 Z945 84) 91),Z6788,(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,Z1965,(R u126 Z3301 126)⟩,⟨⟨Z387,(R Z5872 u60 60),Z387,Z387⟩,⟨(R u71 Z1171 71),(R Z7526 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R Z2186 u122 122),Z3652⟩,⟨⟨Z585,Z6192,Z585,Z585⟩,(R u91 (R u84 Z1428 84) 91),Z2451,(R Z4887 u60 60)⟩,⟨⟨(R u71 Z751 71),(R u58 Z6473 58),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1750,Z2850,(R (R Z5375 u26 26) u42 42)⟩⟩,⟨⟨⟨Z291,(R (R Z5711 u42 42) u50 50),Z291,Z291⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z6907 u28 28),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,(R u71 Z2013 71),Z3352⟩,⟨⟨Z472,Z5968,Z472,Z472⟩,⟨Z1212,(R Z7844 u116 116),Z1212,Z1212⟩,(R u107 Z2274 107),Z3823⟩,⟨⟨Z623,Z6264,Z623,Z623⟩,Z1557,Z2495,(R Z4989 u60 60)⟩,⟨⟨Z799,Z6532,Z799,Z799⟩,(R u99 (R Z1814 u67 67) 99),Z2897,(R (R Z5401 u26 26) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5528 u117 117),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u65 Z853 65),Z6660,(R u65 Z853 65),(R u65 Z853 65)⟩,(R Z1870 u116 116),(R (R (R Z3119 u116 116) u122 122) u123 123)⟩,⟨⟨(R u71 Z321 71),(R Z5819 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1082,Z7197,Z1082,Z1082⟩,Z2062,Z3445⟩,⟨⟨(R (R Z516 u27 27) u43 43),Z6052,(R (R Z516 u27 27) u43 43),(R (R Z516 u27 27) u43 43)⟩,(R u121 (R u91 Z1276 91) 121),(R u126 Z2382 126),(R Z4407 u117 117)⟩,⟨⟨Z683,(R (R u58 Z6341 58) u116 116),Z683,Z683⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z2612 u116 116) u122 122),(R (R Z5271 u42 42) u50 50)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5577 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z905 84),Z6743,(R u84 Z905 84),(R u84 Z905 84)⟩,(R (R Z1922 u69 69) u117 117),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 Z344 7),(R (R Z5859 u50 50) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1141 7),Z7443,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u121 Z2117 121),Z3521⟩,⟨⟨Z564,Z6128,Z564,Z564⟩,(R u91 Z1384 91),Z2425,Z4823⟩,⟨⟨(R u7 Z722 7),Z6420,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u65 Z1694 65),(R u126 Z2816 126),(R (R Z5346 u26 26) u50 50)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5644,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z997 84),(R Z6796 u28 28),(R u84 Z997 84),(R u84 Z997 84)⟩,Z1975,(R u126 Z3305 126)⟩,⟨⟨(R u65 Z415 65),(R u58 Z5890 58),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1177,(R Z7651 u28 28),Z1177,Z1177⟩,(R u107 Z2222 107),Z3689⟩,⟨⟨Z589,Z6216,Z589,Z589⟩,(R u84 Z1435 84),Z2463,(R Z4901 u60 60)⟩,⟨⟨Z771,(R Z6488 u116 116),Z771,Z771⟩,Z1756,Z2858,(R (R Z5379 u26 26) u42 42)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z5741 u50 50) u60 60),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1032,Z6976,Z1032,Z1032⟩,(R u99 (R u71 Z2021 71) 99),Z3372⟩,⟨⟨Z479,Z5984,Z479,Z479⟩,(R u84 Z1219 84),(R u107 Z2278 107),Z3832⟩,⟨⟨Z631,Z6284,Z631,Z631⟩,(R Z1578 u27 27),Z2501,(R Z5040 u60 60)⟩,⟨⟨Z805,(R Z6560 u28 28),Z805,Z805⟩,Z1832,Z2920,(R (R Z5407 u26 26) u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z5414 u26 26) u117 117),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z810,Z6580,Z810,Z810⟩,Z1838,Z2928⟩,⟨⟨(R u7 Z303 7),(R (R Z5766 u42 42) u60 60),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1049,Z7048,Z1049,Z1049⟩,Z2036,Z3384⟩,⟨⟨Z484,Z6012,Z484,Z484⟩,Z1224,Z2295,Z3880⟩,⟨⟨(R Z649 u69 69),Z6304,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u91 Z1586 91),(R u121 Z2541 121),Z5222⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5540 u60 60),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z885 u20 20) u26 26),Z6680,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,Z1879,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z5828 u117 117),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1114,(R Z7252 u28 28),Z1114,Z1114⟩,Z2072,Z3472⟩,⟨⟨(R u107 Z532 107),Z6080,(R u107 Z532 107),(R u107 Z532 107)⟩,Z1328,(R u126 Z2391 126),(R Z4709 u117 117)⟩,⟨⟨(R Z702 u94 94),Z6360,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1642,(R u99 Z2655 99),(R (R Z5301 u50 50) u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5601,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z915,Z6759,Z915,Z915⟩,Z1931,(R Z3258 u123 123)⟩,⟨⟨(R u71 Z365 71),(R (R Z5864 u60 60) u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1149 7),(R Z7481 u116 116),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u121 Z2128 121),Z3547⟩,⟨⟨Z577,Z6160,Z577,Z577⟩,(R (R u91 Z1393 91) u123 123),(R u107 Z2433 107),(R Z4836 u60 60)⟩,⟨⟨(R u71 Z739 71),(R Z6444 u116 116),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u65 Z1704 65),Z2827,(R (R Z5359 u26 26) u117 117)⟩⟩,⟨⟨⟨Z267,(R (R Z5666 u42 42) u50 50),Z267,Z267⟩,⟨(R u84 Z1004 84),(R Z6842 u28 28),(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R u7 Z1987 7),Z3320⟩,⟨⟨(R u65 Z427 65),(R u58 Z5910 58),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1202,(R Z7742 u28 28),Z1202,Z1202⟩,(R (R u107 Z2238 107) u123 123),Z3755⟩,⟨⟨Z598,Z6236,Z598,Z598⟩,Z1461,Z2485,Z4968⟩,⟨⟨Z780,Z6504,Z780,Z780⟩,Z1762,(R Z2874 u117 117),(R (R Z5393 u26 26) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5510,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z823 1),(R Z6596 u116 116),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u99 Z1848 99),(R u121 Z2959 121)⟩,⟨⟨(R u7 Z308 7),(R (R Z5776 u42 42) u50 50),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1072 u69 69) u117 117),Z7074,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,Z2047,Z3422⟩,⟨⟨Z488,(R u58 Z6029 58),Z488,Z488⟩,Z1228,Z2325,Z3886⟩,⟨⟨Z653,Z6320,Z653,Z653⟩,(R u91 Z1597 91),(R Z2556 u117 117),(R Z5231 u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5562 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z894 84),(R u58 Z6697 58),(R u84 Z894 84),(R u84 Z894 84)⟩,Z1894,(R u126 Z3198 126)⟩,⟨⟨(R u7 Z337 7),(R Z5834 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1127 u94 94),Z7302,(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2078,Z3498⟩,⟨⟨Z547,(R Z6096 u116 116),Z547,Z547⟩,(R (R Z1339 u94 94) u122 122),Z2401,(R Z4782 u60 60)⟩,⟨⟨(R u7 Z707 7),Z6384,(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1655 u94 94),Z2735,(R (R Z5308 u60 60) u117 117)⟩⟩,⟨⟨⟨Z163,Z5629,Z163,Z163⟩,⟨(R (R Z941 u20 20) u27 27),Z6781,(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,Z1957,(R u126 Z3292 126)⟩,⟨⟨(R u71 Z369 71),(R (R Z5869 u60 60) u117 117),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1165 71),(R Z7488 u116 116),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2180,Z3615⟩,⟨⟨Z582,Z6180,Z582,Z582⟩,(R u91 Z1424 91),(R u107 Z2439 107),(R Z4881 u60 60)⟩,⟨⟨(R u71 Z746 71),Z6460,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1744,Z2836,(R (R Z5369 u26 26) u117 117)⟩⟩,⟨⟨⟨Z287,(R Z5691 u60 60),Z287,Z287⟩,⟨(R u84 Z1013 84),(R Z6847 u28 28),(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R u71 Z2007 71),Z3325⟩,⟨⟨Z436,Z5956,Z436,Z436⟩,⟨Z1206,(R (R Z7761 u28 28) u116 116),Z1206,Z1206⟩,(R u107 Z2271 107),Z3803⟩,⟨⟨Z618,Z6252,Z618,Z618⟩,(R Z1497 u94 94),Z2490,Z4983⟩,⟨⟨Z790,Z6520,Z790,Z790⟩,(R u107 (R u99 Z1799 99) 107),Z2884,(R Z5398 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5518,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z847 65),Z6628,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1857,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z316 7),(R (R (R Z5784 u42 42) u60 60) u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1076,(R Z7178 u28 28),Z1076,Z1076⟩,Z2057,Z3428⟩,⟨⟨Z493,(R u58 Z6041 58),Z493,Z493⟩,(R u121 Z1270 121),Z2346,Z4377⟩,⟨⟨Z679,Z6332,Z679,Z679⟩,Z1614,(R (R Z2608 u116 116) u122 122),Z5260⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5573 u50 50) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z902 84),Z6716,(R u84 Z902 84),(R u84 Z902 84)⟩,(R Z1919 u69 69),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩,⟨⟨(R u7 Z341 7),(R Z5854 u50 50),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1135 7),(R Z7401 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2082,Z3505⟩,⟨⟨Z553,Z6112,Z553,Z553⟩,(R u91 Z1375 91),Z2415,Z4818⟩,⟨⟨(R u7 Z716 7),Z6408,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u1 Z1666 1),(R u126 Z2812 126),(R (R Z5336 u26 26) u117 117)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z5639 u50 50) u117 117),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u91 (R u84 Z948 84) 91),(R Z6791 u116 116),(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,Z1968,(R u126 Z3302 126)⟩,⟨⟨(R u1 Z389 1),(R u58 Z5874 58),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1172 71),(R (R Z7529 u28 28) u116 116),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R Z2187 u122 122),Z3663⟩,⟨⟨Z586,(R Z6196 u28 28),Z586,Z586⟩,(R u91 (R u84 Z1429 84) 91),Z2454,(R (R Z4890 u50 50) u117 117)⟩,⟨⟨Z754,Z6476,Z754,Z754⟩,Z1752,Z2851,(R (R (R Z5376 u26 26) u42 42) u50 50)⟩⟩,⟨⟨⟨Z292,(R (R Z5715 u42 42) u60 60),Z292,Z292⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z6936 u28 28),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,(R u99 (R u71 Z2016 71) 99),Z3353⟩,⟨⟨Z473,Z5972,Z473,Z473⟩,⟨(R u84 Z1213 84),Z7845,(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R u107 Z2275 107),Z3824⟩,⟨⟨Z625,Z6272,Z625,Z625⟩,Z1569,Z2497,Z4990⟩,⟨⟨Z800,(R Z6536 u28 28),Z800,Z800⟩,Z1818,(R (R Z2899 u54 54) u64 64),(R (R (R Z5404 u26 26) u50 50) u117 117)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5531,Z35,Z35⟩,⟨(R u65 Z854 65),Z6664,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1871,(R (R Z3120 u122 122) u123 123)⟩,⟨⟨(R u71 Z322 71),Z5820,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1088,(R Z7200 u116 116),Z1088,Z1088⟩,Z2064,Z3446⟩,⟨⟨(R (R Z517 u27 27) u43 43),Z6056,(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,(R u121 (R u91 Z1277 91) 121),(R u126 Z2384 126),Z4437⟩,⟨⟨Z685,(R Z6344 u116 116),Z685,Z685⟩,Z1637,Z2613,(R (R Z5275 u42 42) u60 60)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5578,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z906 84),(R Z6746 u116 116),(R u84 Z906 84),(R u84 Z906 84)⟩,(R (R Z1923 u69 69) u117 117),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z361 71),(R (R Z5860 u50 50) u60 60),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1143 7),(R Z7448 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u121 Z2119 121),Z3522⟩,⟨⟨Z573,(R Z6132 u28 28),Z573,Z573⟩,(R (R u91 Z1389 91) u123 123),(R Z2427 u43 43),(R Z4824 u60 60)⟩,⟨⟨(R u7 Z723 7),Z6428,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u65 Z1695 65),(R u126 Z2818 126),(R (R Z5348 u26 26) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5647 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z998 84),Z6800,(R u84 Z998 84),(R u84 Z998 84)⟩,Z1976,(R u126 Z3306 126)⟩,⟨⟨(R u65 Z418 65),(R u58 Z5894 58),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1182,(R Z7687 u116 116),Z1182,Z1182⟩,(R u107 (R u99 Z2224 99) 107),Z3735⟩,⟨⟨Z590,Z6220,Z590,Z590⟩,Z1436,(R (R Z2475 u46 46) u64 64),Z4923⟩,⟨⟨Z774,(R u58 Z6489 58),Z774,Z774⟩,Z1757,Z2859,(R (R (R Z5380 u26 26) u42 42) u60 60)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5744,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1038,(R Z6982 u28 28),Z1038,Z1038⟩,(R u99 (R u71 Z2022 71) 99),Z3373⟩,⟨⟨Z480,Z5988,Z480,Z480⟩,(R u84 Z1220 84),Z2279,Z3854⟩,⟨⟨Z632,(R Z6288 u116 116),Z632,Z632⟩,(R Z1579 u27 27),Z2503,(R (R Z5045 u50 50) u60 60)⟩,⟨⟨Z806,(R (R Z6564 u28 28) u116 116),Z806,Z806⟩,Z1833,Z2924,(R (R Z5408 u26 26) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25661 ok25661)
