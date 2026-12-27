import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s38672 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 810733704162213916) (lf 828755800662294560) (lf 57349)) (node (lf 14966579355) (lf 8043681221830785957916) (lf 14966579355) (lf 14966579355)) (node (lf 1581213) (lf 8412724203990356328502) (lf 1581213) (lf 1581213)) (node (lf 999919527894007962) (lf 7305649318299359805448) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 1187977) (lf 864791193073483830) (lf 7453340380972290916390) (lf 1187977)) (node (lf 1324087980348203014) (lf 7379535393577343860780) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 13624729795) (lf 9372026955618059157562) (lf 13624729795) (lf 13624729795)) (node (lf 58830449360938) (lf 5682272791614206427148) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 1319057) (lf 1117002668079775816) (lf 999910180299456586) (lf 1319057)) (node (lf 7449485359) (lf 8855256909476329340980) (lf 7449485359) (lf 7449485359)) (node (lf 1663051) (lf 8855464086054305038408) (lf 1663051) (lf 1663051)) (node (lf 66528440295513) (lf 720657310145576980) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12416458889) (lf 1080992562758418538) (lf 12416458889) (lf 12416458889)) (node (lf 3557179412) (lf 8634103146174271488052) (lf 3557179412) (lf 3557179412)) (node (lf 16175079569) (lf 136354072559706) (lf 16175079569) (lf 16175079569)) (node (lf 3178785) (lf 8191246163922941165590) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597573) (lf 10470121500) (lf 855771896036704288) (lf 1597573)) (node (lf 123705863954589) (lf 116558702215196) (lf 123705863954589) (lf 123705863954589)) (node (lf 96111964126363120197550110) (lf 9371999931821271629878) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 17114587355) (lf 828759097586614280) (lf 17114587355) (lf 17114587355))) (node (node (lf 42334217805837) (lf 1053942377691824182) (lf 792726999885283370) (lf 42334217805837)) (node (lf 828759099600830600) (lf 8043699245025388494892) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 117111478853827) (lf 8634031095177303195712) (lf 117111478853827) (lf 117111478853827)) (node (lf 110621361578709332567638062) (lf 828750301761896460) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 7748434236364146507923) (lf 1026937272333533268) (lf 909831585313407038) (lf 7748434236364146507923)) (node (lf 16040583343) (lf 7822284277342989189172) (lf 16040583343) (lf 16040583343)) (node (lf 8043708269824413548682) (lf 9371900864724097204300) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 140204310257855) (lf 855765300040679444) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 102814874558611) (lf 8855211860285916020764) (lf 102814874558611) (lf 102814874558611)) (node (lf 531458844581478422) (lf 8264979114614571089974) (lf 531458844581478422) (lf 531458844581478422)) (node (lf 14698569923) (lf 9372063005305799114848) (lf 14698569923) (lf 14698569923)) (node (lf 3260715) (lf 6493992588950267789338) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1409392645) (lf 11543830572) (lf 765702103586127908) (lf 1409392645)) (node (lf 11208532131) (lf 8855464061865049227292) (lf 11208532131) (lf 11208532131)) (node (lf 140200551833775) (lf 8265042167208377647162) (lf 140200551833775) (lf 140200551833775)) (node (lf 1859683) (lf 855758702970912776) (lf 1859683) (lf 1859683))) (node (node (lf 385055) (lf 12483387450) (lf 8191264189316566958122) (lf 385055)) (node (lf 129204361732267) (lf 8634058105779951190060) (lf 129204361732267) (lf 129204361732267)) (node (lf 8412634141899923931268) (lf 131954281152576) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129856913457) (lf 765688909446594572) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10537312389) (lf 14630469643) (lf 999907975236354118) (lf 10537312389)) (node (lf 132504104607919) (lf 8855337974269622157364) (lf 132504104607919) (lf 132504104607919)) (node (lf 1695823) (lf 9150566961834990714964) (lf 1695823) (lf 1695823)) (node (lf 3178761) (lf 8191048005539336503318) (lf 3178761) (lf 3178761))) (node (node (lf 17594132414484) (lf 7379517370382741323804) (lf 17594132414484) (lf 17594132414484)) (node (lf 12416639157) (lf 7527172402059630149686) (lf 12416639157) (lf 12416639157)) (node (lf 14966907031) (lf 5903588682303826657288) (lf 14966907031) (lf 14966907031)) (node (lf 3162439) (lf 792718202718519322) (lf 3162439) (lf 3162439)))) (node (node (node (lf 73735) (lf 1008905279020367879) (lf 828755801064947750) (lf 73735)) (node (lf 10773348927598900822020) (lf 7822230229749414133804) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 106115691389105) (lf 9371900854828492554298) (lf 106115691389105) (lf 106115691389105)) (node (lf 125909316706469) (lf 5534689831825006821388) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1695903) (lf 1053947875249963072) (lf 909823888732012592) (lf 1695903)) (node (lf 24741830492172) (lf 139649520484396) (lf 24741830492172) (lf 24741830492172)) (node (lf 1646665) (lf 9371900862525073948744) (lf 1646665) (lf 1646665)) (node (lf 2023603) (lf 8191264172823892541452) (lf 2023603) (lf 2023603))) (node (node (lf 1237139) (lf 15301640203) (lf 1237139) (lf 1237139)) (node (lf 3959873587) (lf 9150539922645040398388) (lf 3959873587) (lf 3959873587)) (node (lf 16040845519) (lf 139652204838996) (lf 16040845519) (lf 16040845519)) (node (lf 3326223) (lf 792716003695263766) (lf 3326223) (lf 3326223))) (node (node (lf 2214846491) (lf 8412553052910864777244) (lf 2214846491) (lf 2214846491)) (node (lf 32438948806682) (lf 8855355989767643299894) (lf 32438948806682) (lf 32438948806682)) (node (lf 12691900407449987481672) (lf 675614716802023432) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3318163) (lf 7453376403172240179226) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548869) (lf 864776899690758172) (lf 7305703374689027883040) (lf 548869)) (node (lf 8191210140627843104918) (lf 8633977032190565351452) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 864793395117523100) (lf 9150593966940080570422) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 69825498701903) (lf 8781388844198808289288) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 106507) (lf 918834388870463542) (lf 891803991590617126) (lf 106507)) (node (lf 12282355879) (lf 8043645201829859950636) (lf 12282355879) (lf 12282355879)) (node (lf 15235375299) (lf 8265042170506912530496) (lf 15235375299) (lf 15235375299)) (node (lf 130857656139978) (lf 675616915825278988) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1812111379) (lf 1008918476045942860) (lf 12348883032) (lf 1812111379)) (node (lf 4228243495) (lf 7379535397975390371892) (lf 4228243495) (lf 4228243495)) (node (lf 58829040083011) (lf 131954818023496) (lf 58829040083011) (lf 58829040083011)) (node (lf 8121024600) (lf 7453232284685629177876) (lf 8121024600) (lf 8121024600))) (node (node (lf 101165137297544) (lf 1144050653854679160) (lf 101165137297544) (lf 101165137297544)) (node (lf 12148170901) (lf 131953475846196) (lf 12148170901) (lf 12148170901)) (node (lf 1080987069697327248) (lf 9372063002007264231514) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 3293473) (lf 8191264178321450680342) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1204363) (lf 1116978478823964700) (lf 7453376406470775062560) (lf 1204363)) (node (lf 10805813393) (lf 8412697168098940895260) (lf 10805813393) (lf 10805813393)) (node (lf 106115691405495) (lf 7379562422871689527354) (lf 106115691405495) (lf 106115691405495)) (node (lf 17114587343) (lf 792708307113869320) (lf 17114587343) (lf 17114587343))) (node (node (lf 81000834017453136398098442) (lf 1144014369970962486) (lf 101166479114282) (lf 81000834017453136398098442)) (node (lf 101166882275464) (lf 9150503889449974857772) (lf 101166882275464) (lf 101166882275464)) (node (lf 125908377182403) (lf 8265123235300205346880) (lf 125908377182403) (lf 125908377182403)) (node (lf 132507192090799) (lf 720652912099065868) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 46732801122323) (lf 14228217940) (lf 1071961172301643838) (lf 46732801122323)) (node (lf 35737416605713) (lf 105565196386356) (lf 35737416605713) (lf 35737416605713)) (node (lf 8634058124478159274122) (lf 125358016593996) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140204243140798) (lf 891794095985967124) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 120409073901723) (lf 7379508363183486566428) (lf 120409073901723) (lf 120409073901723)) (node (lf 101717107859607) (lf 8855274924974350483510) (lf 101717107859607) (lf 101717107859607)) (node (lf 48933972254741) (lf 139653278580836) (lf 48933972254741) (lf 48933972254741)) (node (lf 3244337) (lf 7453223280784909303834) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630683653) (lf 1144008872681259052) (lf 855785095276511268) (lf 4630683653)) (node (lf 11476983971) (lf 131951865233436) (lf 11476983971) (lf 11476983971)) (node (lf 9371810785588751548574) (lf 8855337977568157040698) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 15369789603) (lf 882780300735184904) (lf 15369789603) (lf 15369789603))) (node (node (lf 1187979) (lf 1116994971498381370) (lf 93465468403754) (lf 1187979)) (node (lf 129205167022243) (lf 8412724198492798189612) (lf 129205167022243) (lf 129205167022243)) (node (lf 1630279) (lf 9372062987713613070400) (lf 1630279) (lf 1630279)) (node (lf 7584153648) (lf 855785093665898508) (lf 7584153648) (lf 7584153648))) (node (node (lf 14295408773) (lf 1117012563684425818) (lf 1071965570348154950) (lf 14295408773)) (node (lf 132504104607917) (lf 8043699249423435006004) (lf 132504104607917) (lf 132504104607917)) (node (lf 6375989319) (lf 8634085149367948017748) (lf 6375989319) (lf 6375989319)) (node (lf 3293449) (lf 7453223278585886048278) (lf 3293449) (lf 3293449))) (node (node (lf 88521223397525) (lf 8264961085922410414108) (lf 88521223397525) (lf 88521223397525)) (node (lf 1515703) (lf 8412616117599299239990) (lf 1515703) (lf 1515703)) (node (lf 122059885166742) (lf 7453115184498247565320) (lf 122059885166742) (lf 122059885166742)) (node (lf 3293511) (lf 101165405241370) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1122439) (lf 1026919680415924276) (lf 828759099599880230) (lf 1122439)) (node (lf 125906229436579) (lf 8633886968994110799916) (lf 125906229436579) (lf 125906229436579)) (node (lf 12953526433) (lf 8412724206189379584058) (lf 12953526433) (lf 12953526433)) (node (lf 125909249589412) (lf 6124985642184786214924) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1140957193) (lf 954873077803057159) (lf 891817192172601406) (lf 1140957193)) (node (lf 97318390292621) (lf 9372026947921477763116) (lf 97318390292621) (lf 97318390292621)) (node (lf 57730333745223) (lf 8634058121173113978952) (lf 57730333745223) (lf 57730333745223)) (node (lf 135255098540210) (lf 76972793987084) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10671546515) (lf 15704580202) (lf 10671546515) (lf 10671546515)) (node (lf 12282405043) (lf 119858847760436) (lf 12282405043) (lf 12282405043)) (node (lf 15101190345) (lf 9372062998708729348180) (lf 15101190345) (lf 15101190345)) (node (lf 3326229) (lf 101165136805910) (lf 3326229) (lf 3326229))) (node (node (lf 2080595991) (lf 9371783744745506291740) (lf 2080595991) (lf 2080595991)) (node (lf 12550824107) (lf 8412670160794827784246) (lf 12550824107) (lf 12550824107)) (node (lf 51683154083914) (lf 828747002958528520) (lf 51683154083914) (lf 51683154083914)) (node (lf 3244399) (lf 8191264180520473935898) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 286739) (lf 954848891969896476) (lf 891813892027105312) (lf 286739)) (node (lf 53330676293661) (lf 7822338307344378200092) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738356211759) (lf 8855464076158700388406) (lf 35738356211759) (lf 35738356211759)) (node (lf 123710025195727) (lf 7453232278088559411208) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 1155211) (lf 981884783385329718) (lf 8191264187117543702566) (lf 1155211)) (node (lf 11208532105) (lf 9150449846254446313516) (lf 11208532105) (lf 11208532105)) (node (lf 46734412161093) (lf 9150485886046581620800) (lf 46734412161093) (lf 46734412161093)) (node (lf 1071985919098699946) (lf 6272586616372495335436) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 10403094675) (lf 13691347020) (lf 882809986475393086) (lf 10403094675)) (node (lf 11879702695) (lf 8264979113515059462196) (lf 11879702695) (lf 11879702695)) (node (lf 99739700883462732043010058) (lf 9150666034429723279432) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2039992) (lf 7453277320681902964756) (lf 2039992) (lf 2039992))) (node (node (lf 50029859676187) (lf 7084324429206577840156) (lf 50029859676187) (lf 50029859676187)) (node (lf 828761849185206420) (lf 9371999930721760002100) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 6107603027) (lf 9150612004428334268512) (lf 6107603027) (lf 6107603027)) (node (lf 3211559) (lf 82470352125974) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597587) (lf 819749699509993516) (lf 8191264183819008819232) (lf 1597587)) (node (lf 12953329809) (lf 8412724189696705167388) (lf 12953329809) (lf 12953329809)) (node (lf 140200686117047) (lf 8265006138411358617658) (lf 140200686117047) (lf 140200686117047)) (node (lf 53332690018337) (lf 891813890416492552) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 7526974222789667537028) (lf 900822189384204346) (lf 7453367404769078444074) (lf 7526974222789667537028)) (node (lf 32438613270563) (lf 8412670155297269645356) (lf 32438613270563) (lf 32438613270563)) (node (lf 117111478853765) (lf 9371927879724791709760) (lf 117111478853765) (lf 117111478853765)) (node (lf 140203773485231) (lf 828753600296828940) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 46732801122309) (lf 1080980466318344203) (lf 8781541999571487998020) (lf 46732801122309)) (node (lf 11215908654132681342992) (lf 9371810779537410097204) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5167988748) (lf 131955086458956) (lf 5167988748) (lf 5167988748)) (node (lf 3187075) (lf 81370840498196) (lf 3187075) (lf 3187075))) (node (node (lf 8043618172539944263818) (lf 8264952078723155656732) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 135802505322647) (lf 7527136373262611120182) (lf 135802505322647) (lf 135802505322647)) (node (lf 48384216432660) (lf 9372063007504822370404) (lf 48384216432660) (lf 48384216432660)) (node (lf 3211583) (lf 7453232287984164061210) (lf 3211583) (lf 3211583)))) (node (node (node (lf 13221568645) (lf 837768496066019380) (lf 855774095059959844) (lf 13221568645)) (node (lf 15235113123) (lf 9150638988642703196188) (lf 15235113123) (lf 15235113123)) (node (lf 1581121) (lf 8855355991966666555450) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 909801897425715208) (lf 1876069) (lf 1876069))) (node (node (lf 1695889) (lf 918839886428602432) (lf 7305766433879904206896) (lf 1695889)) (node (lf 8633913990596238000266) (lf 9371954890327439704108) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1468213065706651654) (lf 9150503904843137646664) (lf 1468213065706651654) (lf 1468213065706651654)) (node (lf 974931) (lf 1071957875780075532) (lf 974931) (lf 974931))) (node (node (lf 1237015) (lf 1026943869671735392) (lf 130849266532440) (lf 1237015)) (node (lf 16174686353) (lf 8855355988668131672116) (lf 16174686353) (lf 16174686353)) (node (lf 1695943) (lf 125358553464916) (lf 1695943) (lf 1695943)) (node (lf 3244301) (lf 7453232285785140805654) (lf 3244301) (lf 3244301))) (node (node (lf 10537361557) (lf 8855256896282189807644) (lf 10537361557) (lf 10537361557)) (node (lf 16711688377) (lf 9150485880549023481910) (lf 16711688377) (lf 16711688377)) (node (lf 1108007568218308758) (lf 7453151213295266594824) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3178841) (lf 7231979445490303877146) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1122313) (lf 1053941278180196404) (lf 882806693175001126) (lf 1122313)) (node (lf 15369281669) (lf 7527091331768779194412) (lf 15369281669) (lf 15369281669)) (node (lf 1597507) (lf 9150593969139103825978) (lf 1597507) (lf 1597507)) (node (lf 66527500738633) (lf 7010429357724455305228) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 3288473609) (lf 1008916277022687304) (lf 104465953521726) (lf 3288473609)) (node (lf 97318390243469) (lf 7379517383576880857140) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933166948361) (lf 8412724213885960978504) (lf 48933166948361) (lf 48933166948361)) (node (lf 8523800631) (lf 5903651739295679725588) (lf 8523800631) (lf 8523800631))) (node (node (lf 10134659209) (lf 16107266160) (lf 10134659209) (lf 10134659209)) (node (lf 12282388643) (lf 9371927873127721943092) (lf 12282388643) (lf 12282388643)) (node (lf 16174915785) (lf 9150593986731289870426) (lf 16174915785) (lf 16174915785)) (node (lf 3277079) (lf 7453340372176197894166) (lf 3277079) (lf 3277079))) (node (node (lf 6375596055) (lf 8043645193033766928412) (lf 6375596055) (lf 6375596055)) (node (lf 105015911211163) (lf 9150539923744552026166) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245066955) (lf 693629116385280008) (lf 122610245066955) (lf 122610245066955)) (node (lf 3252619) (lf 84669375381530) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1106053) (lf 1026906483658555403) (lf 101165808025632) (lf 1106053)) (node (lf 87046201075363972919820304) (lf 9371864809538799108124) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 69823350956063) (lf 131953610063926) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101321375) (lf 828755799051681800) (lf 15101321375) (lf 15101321375))) (node (node (lf 1155085) (lf 12214919222) (lf 91266445148198) (lf 1155085)) (node (lf 12416589989) (lf 8412616112101741101100) (lf 12416589989) (lf 12416589989)) (node (lf 97926090784102505085681668) (lf 8043735284817523802176) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 69826572574799) (lf 7305604284502109274124) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12013723795) (lf 981901276059746388) (lf 891817185730150462) (lf 12013723795)) (node (lf 12819226795) (lf 9150422829054728552500) (lf 12819226795) (lf 12819226795)) (node (lf 120410282221763) (lf 8412670172889455689804) (lf 120410282221763) (lf 120410282221763)) (node (lf 69826908110910) (lf 909828289731313684) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 85232590957989897477251082) (lf 8043555121041219354652) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 279253416822489110) (lf 7379535399074901999670) (lf 279253416822489110) (lf 279253416822489110)) (node (lf 14295916691) (lf 139653010145376) (lf 14295916691) (lf 14295916691)) (node (lf 3326247) (lf 7453205266386399789082) (lf 3326247) (lf 3326247)))) (node (node (node (lf 872488965) (lf 954857688062918700) (lf 7305658340891777351716) (lf 872488965)) (node (lf 1335331) (lf 9150593952646429409308) (lf 1335331) (lf 1335331)) (node (lf 105015911309471) (lf 9150449853951027707962) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332622901280) (lf 7231979435594699227144) (lf 53332622901280) (lf 53332622901280))) (node (node (lf 253969) (lf 981886982677020730) (lf 891806190613872682) (lf 253969)) (node (lf 90067113590792198824411146) (lf 9150539918246993887276) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 125907840311429) (lf 9371954901322555981888) (lf 125907840311429) (lf 125907840311429)) (node (lf 9372026984762365821102) (lf 828755799320117260) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 12147925139) (lf 1144030862913814612) (lf 1071964470836396100) (lf 12147925139)) (node (lf 106114751783085) (lf 8265042163909842763828) (lf 106114751783085) (lf 106114751783085)) (node (lf 13758980237) (lf 8265123246295321624660) (lf 13758980237) (lf 13758980237)) (node (lf 3260675) (lf 7010456384819777716246) (lf 3260675) (lf 3260675))) (node (node (lf 18143888236565) (lf 9150395794262824747036) (lf 18143888236565) (lf 18143888236565)) (node (lf 9076626847213796245654) (lf 8412580088802280210486) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 117112082825364) (lf 139654083887216) (lf 117112082825364) (lf 117112082825364)) (node (lf 3178821) (lf 7453250302382673575962) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074183301) (lf 900818890849321012) (lf 8191264186018032074788) (lf 11074183301)) (node (lf 55528894275619) (lf 6715425585324827770924) (lf 55528894275619) (lf 55528894275619)) (node (lf 4362469408) (lf 8412670162993851039802) (lf 4362469408) (lf 4362469408)) (node (lf 57181383442500) (lf 999873890375893000) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 1302663) (lf 1008911878976176192) (lf 882802289893998640) (lf 1302663)) (node (lf 26941055131661) (lf 9150611975841031946284) (lf 26941055131661) (lf 26941055131661)) (node (lf 13490512067) (lf 116561655005256) (lf 13490512067) (lf 13490512067)) (node (lf 679987) (lf 855760900920426508) (lf 679987) (lf 679987))) (node (node (lf 1252030385236402182) (lf 1053965467436007520) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 3691421747) (lf 8265096207105371308084) (lf 3691421747) (lf 3691421747)) (node (lf 14966972619) (lf 9371972926716181774420) (lf 14966972619) (lf 14966972619)) (node (lf 3211535) (lf 7453250300183650320406) (lf 3211535) (lf 3211535))) (node (node (lf 10805813389) (lf 7379535384781250838556) (lf 10805813389) (lf 10805813389)) (node (lf 32439015923739) (lf 8265060179407863906358) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526963769417) (lf 6493929528659879837704) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162463) (lf 7305793443383040573466) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1188989884648439812) (lf 1116991672963498036) (lf 999900283486847014) (lf 1188989884648439812)) (node (lf 1368103) (lf 100067101294636) (lf 1368103) (lf 1368103)) (node (lf 13356277955) (lf 9371972912422530613306) (lf 13356277955) (lf 13356277955)) (node (lf 61030076604459) (lf 666609716570521612) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 11879456909) (lf 13422911560) (lf 909835988728627270) (lf 11879456909)) (node (lf 1433647) (lf 8264961099116549947444) (lf 1433647) (lf 1433647)) (node (lf 110514274869385) (lf 9150593976835685220424) (lf 110514274869385) (lf 110514274869385)) (node (lf 2089207) (lf 693635712381304852) (lf 2089207) (lf 2089207))) (node (node (lf 12416376969) (lf 17046757502) (lf 12416376969) (lf 12416376969)) (node (lf 6863008549520194945170) (lf 8855446060660679245876) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16174915729) (lf 8855464095949909688410) (lf 16174915729) (lf 16174915729)) (node (lf 3195163) (lf 7453367393773962166294) (lf 3195163) (lf 3195163))) (node (node (lf 12819112095) (lf 8633941003393546321948) (lf 12819112095) (lf 12819112095)) (node (lf 1532077) (lf 119858981978166) (lf 1532077) (lf 1532077)) (node (lf 122060489244874) (lf 7453205256490795139080) (lf 122060489244874) (lf 122060489244874)) (node (lf 102263909990407) (lf 828753601639006240) (lf 102263909990407) (lf 102263909990407)))))) (node (node (node (node (node (lf 90117) (lf 819740903148535836) (lf 7305676353091263610912) (lf 90117)) (node (lf 12819095703) (lf 8265042150715703230492) (lf 12819095703) (lf 12819095703)) (node (lf 1482925) (lf 123157516910646) (lf 1482925) (lf 1482925)) (node (lf 1826911) (lf 7453223270889304653832) (lf 1826911) (lf 1826911))) (node (node (lf 13490069641) (lf 864791193341919286) (lf 7453367402570055188518) (lf 13490069641)) (node (lf 10846928735012479320070) (lf 8043618180232095678508) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14161600707) (lf 9372062984415078187066) (lf 14161600707) (lf 14161600707)) (node (lf 131407411962059) (lf 828744804203675660) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1450129) (lf 1144024265575612488) (lf 111063023288394) (lf 1450129)) (node (lf 3154468903) (lf 9150404814656219037748) (lf 3154468903) (lf 3154468903)) (node (lf 50033081294923) (lf 9150611991234194735176) (lf 50033081294923) (lf 50033081294923)) (node (lf 66528373178456) (lf 7453223277486374420500) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 828750302433935496) (lf 1117021359777448042) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 29140413874196) (lf 8855464075059188760628) (lf 29140413874196) (lf 29140413874196)) (node (lf 1080987069697327304) (lf 139652607492186) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 3211553) (lf 891795196571336726) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1204359) (lf 1053928084040663068) (lf 7305793446681575456800) (lf 1204359)) (node (lf 12953329823) (lf 8855392004271011168284) (lf 12953329823) (lf 12953329823)) (node (lf 96114251527134608856825886) (lf 9150666024534118629430) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 14967070879) (lf 7010555456314998652936) (lf 14967070879) (lf 14967070879))) (node (node (lf 80999653353768227677749252) (lf 1080963975456096310) (lf 855785095679164458) (lf 80999653353768227677749252)) (node (lf 101166882275492) (lf 112161729380396) (lf 101166882275492) (lf 101166882275492)) (node (lf 125907571876035) (lf 8855392024062220468288) (lf 125907571876035) (lf 125907571876035)) (node (lf 13503584177088541343790) (lf 7010483400919983849484) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 1220629) (lf 1026937272601968724) (lf 999903577189843006) (lf 1220629)) (node (lf 1450033) (lf 8043645206227906461748) (lf 1450033) (lf 1450033)) (node (lf 8634004080183119200394) (lf 9150566957436944203852) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 140203773386943) (lf 7453367392674450538516) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 120407060603027) (lf 9371720694350722990108) (lf 120407060603027) (lf 120407060603027)) (node (lf 101717107957911) (lf 8412553067204515938358) (lf 101717107957911) (lf 101717107957911)) (node (lf 14698569875) (lf 128658162139236) (lf 14698569875) (lf 14698569875)) (node (lf 3309867) (lf 828752501724708890) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483134469) (lf 11543863340) (lf 7453277329477995986980) (lf 2483134469)) (node (lf 11476967587) (lf 9150611967044938924060) (lf 11476967587) (lf 11476967587)) (node (lf 140200551833759) (lf 8412616119798322495546) (lf 140200551833759) (lf 140200551833759)) (node (lf 7181475939) (lf 7305793433487435923464) (lf 7181475939) (lf 7181475939))) (node (node (lf 647199) (lf 1053944576715079738) (lf 909820590197129258) (lf 647199)) (node (lf 129204227498147) (lf 8855419034664868462636) (lf 129204227498147) (lf 129204227498147)) (node (lf 8412670170696942895236) (lf 136352327729216) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7584202856) (lf 7453277316283856453644) (lf 7584202856) (lf 7584202856))) (node (node (lf 12147990677) (lf 14630871130) (lf 108858631192646) (lf 12147990677)) (node (lf 12953460909) (lf 9150485879449511854132) (lf 12953460909) (lf 12953460909)) (node (lf 5302214727) (lf 9371927890719907987540) (lf 5302214727) (lf 5302214727)) (node (lf 3211529) (lf 7305631311597431685142) (lf 3211529) (lf 3211529))) (node (node (lf 17594132414476) (lf 7527091322972686172188) (lf 17594132414476) (lf 17594132414476)) (node (lf 12953526455) (lf 7822320307239519846454) (lf 12953526455) (lf 12953526455)) (node (lf 16577716375) (lf 6493884492663606050824) (lf 16577716375) (lf 16577716375)) (node (lf 3211591) (lf 855785094605422618) (lf 3211591) (lf 3211591)))) (node (node (node (lf 188423) (lf 1008905279020367883) (lf 7305676356389798494246) (lf 188423)) (node (lf 12148056227) (lf 8043591158634331406380) (lf 12148056227) (lf 12148056227)) (node (lf 106115691389089) (lf 119859250413626) (lf 106115691389089) (lf 106115691389089)) (node (lf 15369781444) (lf 5682263784414951669772) (lf 15369781444) (lf 15369781444))) (node (node (lf 1695919) (lf 1116998269764829248) (lf 999895880608448560) (lf 1695919)) (node (lf 26391299260428) (lf 8855491092258906521644) (lf 26391299260428) (lf 26391299260428)) (node (lf 48933166964805) (lf 8265123239698251857992) (lf 48933166964805) (lf 48933166964805)) (node (lf 1859795) (lf 909804097522712588) (lf 1859795) (lf 1859795))) (node (node (lf 12282224791) (lf 15301959780) (lf 12282224791) (lf 12282224791)) (node (lf 3691405347) (lf 9371900851529957670964) (lf 3691405347) (lf 3691405347)) (node (lf 13893214409) (lf 8855491114249139077204) (lf 13893214409) (lf 13893214409)) (node (lf 3178773) (lf 855785094336987158) (lf 3178773) (lf 3178773))) (node (node (lf 2214846487) (lf 102265050841116) (lf 2214846487) (lf 2214846487)) (node (lf 12819325107) (lf 9371864823832450269238) (lf 12819325107) (lf 12819325107)) (node (lf 1794139) (lf 675614717875765256) (lf 1794139) (lf 1794139)) (node (lf 3342687) (lf 891797394520850458) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 155659) (lf 900805696441352220) (lf 7453277327278972731424) (lf 155659)) (node (lf 1318945) (lf 8855337961075482624028) (lf 1318945) (lf 1318945)) (node (lf 1564735) (lf 9371954895824997842998) (lf 1564735) (lf 1564735)) (node (lf 12913153249393756454942) (lf 6494001586253917896712) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 221195) (lf 954863182198259719) (lf 891803992664358950) (lf 221195)) (node (lf 819750800901554310) (lf 8265006130714777223212) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1613893) (lf 8412616123096857378880) (lf 1613893) (lf 1613893)) (node (lf 130857656139946) (lf 5903651734897633214476) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1812127763) (lf 1026932874555457612) (lf 130854232637544) (lf 1812127763)) (node (lf 7449468967) (lf 7527109350565335220276) (lf 7449468967) (lf 7449468967)) (node (lf 58829979623499) (lf 136352864600136) (lf 58829979623499) (lf 58829979623499)) (node (lf 2040054) (lf 6494019607249497178132) (lf 2040054) (lf 2040054))) (node (node (lf 101165808402568) (lf 1144050654123114616) (lf 101165808402568) (lf 101165808402568)) (node (lf 12416622757) (lf 136351522422836) (lf 12416622757) (lf 12416622757)) (node (lf 1080987069697294480) (lf 125359358771296) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 3195173) (lf 909809595080851478) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335435) (lf 1144000076319801372) (lf 891800693055733792) (lf 1335435)) (node (lf 12953329821) (lf 8634058096983858167836) (lf 12953329821) (lf 12953329821)) (node (lf 140200686117051) (lf 7527136375461634375738) (lf 140200686117051) (lf 140200686117051)) (node (lf 17114587295) (lf 792708308187611144) (lf 17114587295) (lf 17114587295))) (node (node (lf 81000834017453136196747268) (lf 1144014370239397942) (lf 7231979454286396899370) (lf 81000834017453136196747268)) (node (lf 101166882259080) (lf 9371864818334892130348) (lf 101166882259080) (lf 101166882259080)) (node (lf 117111747322053) (lf 8412697187890150195264) (lf 117111747322053) (lf 117111747322053)) (node (lf 140203907735759) (lf 7453223273088327909388) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 29139004465157) (lf 1053958870097805396) (lf 7453376426261984362564) (lf 29139004465157)) (node (lf 62126769446957) (lf 8633941016587685855284) (lf 62126769446957) (lf 62126769446957)) (node (lf 1679437) (lf 8634103159368411021388) (lf 1679437) (lf 1679437)) (node (lf 140203706269886) (lf 891794097059708948) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 120409073868947) (lf 7527082315773431414812) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015642841239) (lf 9150422830154240180278) (lf 105015642841239) (lf 105015642841239)) (node (lf 48384216547396) (lf 9150639028225121796196) (lf 48384216547396) (lf 48384216547396)) (node (lf 3260721) (lf 738675007189975066) (lf 3260721) (lf 3260721)))) (node (node (node (lf 4630814725) (lf 819754097288069172) (lf 909828290805055524) (lf 4630814725)) (node (lf 12013854883) (lf 136349911810076) (lf 12013854883) (lf 12013854883)) (node (lf 9371810785588751483038) (lf 9150485882748046737466) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15772442819) (lf 7453376393276635529224) (lf 15772442819) (lf 15772442819))) (node (node (lf 1187975) (lf 1144016568994218042) (lf 909828291610361904) (lf 1187975)) (node (lf 6862972516324592599178) (lf 123156845821996) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 43435608825923) (lf 7822338331533634011208) (lf 43435608825923) (lf 43435608825923)) (node (lf 16175194289) (lf 909828289194442764) (lf 16175194289) (lf 16175194289))) (node (node (lf 14295670933) (lf 1144034161180262490) (lf 111057654448202) (lf 14295670933)) (node (lf 132503030833297) (lf 8412634130898297126964) (lf 132503030833297) (lf 132503030833297)) (node (lf 7449731143) (lf 8855446078252865290324) (lf 7449731143) (lf 7449731143)) (node (lf 3326217) (lf 738672808166719510) (lf 3326217) (lf 3326217))) (node (node (lf 88521223397517) (lf 8412535038512355262492) (lf 88521223397517) (lf 88521223397517)) (node (lf 1515701) (lf 109963377180726) (lf 1515701) (lf 1515701)) (node (lf 135254830104726) (lf 630578720528236552) (lf 135254830104726) (lf 135254830104726)) (node (lf 3342663) (lf 999900282681540634) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1237127) (lf 12080701492) (lf 7453277330577507614758) (lf 1237127)) (node (lf 15369347237) (lf 8855247897879028072492) (lf 15369347237) (lf 15369347237)) (node (lf 12953460897) (lf 123157785346106) (lf 12953460897) (lf 12953460897)) (node (lf 15369535652) (lf 6272559594774731063308) (lf 15369535652) (lf 15369535652))) (node (node (lf 2214731789) (lf 954873081225707592) (lf 909831590682116158) (lf 2214731789)) (node (lf 11611234469) (lf 9372062976718496792620) (lf 11611234469) (lf 11611234469)) (node (lf 48933166964745) (lf 8855419050058031251528) (lf 48933166964745) (lf 48933166964745)) (node (lf 2023543) (lf 1071933684510818316) (lf 2023543) (lf 2023543))) (node (node (lf 12282159251) (lf 15704342539) (lf 12282159251) (lf 12282159251)) (node (lf 12148170915) (lf 8634058110177997701172) (lf 12148170915) (lf 12148170915)) (node (lf 16174932169) (lf 8412724223781565628506) (lf 16174932169) (lf 16174932169)) (node (lf 3162391) (lf 999900282413105174) (lf 3162391) (lf 3162391))) (node (node (lf 4228112411) (lf 7379562406379015110684) (lf 4228112411) (lf 4228112411)) (node (lf 12550824091) (lf 116560447045686) (lf 12550824091) (lf 12550824091)) (node (lf 51683154083866) (lf 7305604282303086018568) (lf 51683154083866) (lf 51683154083866)) (node (lf 3285391) (lf 909811794104107034) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548883) (lf 954848892238331932) (lf 909828290536620064) (lf 548883)) (node (lf 10625612834976808796176) (lf 8412634117704157593628) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 35738356211743) (lf 9150611981338590085174) (lf 35738356211743) (lf 35738356211743)) (node (lf 140202833862875) (lf 747672310840082440) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 1269899) (lf 981884783653765174) (lf 909818391173873702) (lf 1269899)) (node (lf 12416589991) (lf 7822320301741961707564) (lf 12416589991) (lf 12416589991)) (node (lf 55530505183301) (lf 9371846814931498893376) (lf 55530505183301) (lf 55530505183301)) (node (lf 1957999) (lf 6493947545257412608012) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 1053954472319729740) (lf 882809987549134910) (lf 12013707411)) (node (lf 12819243183) (lf 8412553066105004310580) (lf 12819243183) (lf 12819243183)) (node (lf 99740291179273090748661770) (lf 9372026963314640552008) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2089087) (lf 792714904183635988) (lf 2089087) (lf 2089087))) (node (node (lf 50031738724379) (lf 7379472334386467536924) (lf 50031738724379) (lf 50031738724379)) (node (lf 1499191) (lf 9372026952319524274228) (lf 1499191) (lf 1499191)) (node (lf 1745107) (lf 9371972933313251541088) (lf 1745107) (lf 1745107)) (node (lf 3227943) (lf 828750302701420570) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597603) (lf 837764098019508268) (lf 909815092638990368) (lf 1597603)) (node (lf 15100813457) (lf 123155772080156) (lf 15100813457) (lf 15100813457)) (node (lf 140200686117039) (lf 8412580091001303466042) (lf 140200686117039) (lf 140200686117039)) (node (lf 6510329944) (lf 909828288926007304) (lf 6510329944) (lf 6510329944))) (node (node (lf 7527046280383705464964) (lf 918836587893719098) (lf 882798991359115306) (lf 7527046280383705464964)) (node (lf 58826892337187) (lf 116559775957036) (lf 58826892337187) (lf 58826892337187)) (node (lf 125907571875973) (lf 8412724209487914467392) (lf 125907571875973) (lf 125907571875973)) (node (lf 1144046262788374734) (lf 7305658327697637818380) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 10182836931262867980292) (lf 1080980468130512980) (lf 909834883848290372) (lf 10182836931262867980292)) (node (lf 11216124826914795126800) (lf 7527172400960118521908) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 42336164282380) (lf 136353133035596) (lf 42336164282380) (lf 42336164282380)) (node (lf 3195139) (lf 6051225692985136201750) (lf 3195139) (lf 3195139))) (node (node (lf 8043618171440365453450) (lf 8412526031313100505116) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 7010591510958326464662) (lf 7822284278442500816950) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 117112149942421) (lf 131957099724906) (lf 117112149942421) (lf 117112149942421)) (node (lf 3244351) (lf 747682206444732442) (lf 3244351) (lf 3244351)))) (node (node (node (lf 10000375941) (lf 864790093561856052) (lf 7453367401470543560740) (lf 10000375941)) (node (lf 8338730055520019054755) (lf 9371999917527620468764) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 35738356162593) (lf 9150503897146556252218) (lf 35738356162593) (lf 35738356162593)) (node (lf 57731139264581) (lf 8191264170624869285896) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 1302667) (lf 954868683179196480) (lf 7453340386469849055280) (lf 1302667)) (node (lf 8633913991695749628042) (lf 125355869110316) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1468216364308684806) (lf 8043735289215570313288) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 974899) (lf 7231979437793722482700) (lf 974899) (lf 974899))) (node (node (lf 10256632915856606773254) (lf 15033491552) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 132504104607889) (lf 9150503893848021368884) (lf 132504104607889) (lf 132504104607889)) (node (lf 1827023) (lf 8634103163766457532500) (lf 1827023) (lf 1827023)) (node (lf 3260685) (lf 747680007421476886) (lf 3260685) (lf 3260685))) (node (node (lf 10537361549) (lf 9150404801462079504412) (lf 10537361549) (lf 10537361549)) (node (lf 2039993) (lf 9371846809433940754486) (lf 2039993) (lf 2039993)) (node (lf 53332287332425) (lf 666607517547266056) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227993) (lf 7453340374375221149722) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1188959098322862084) (lf 1080962875676033076) (lf 891813892429758502) (lf 1188959098322862084)) (node (lf 125905692565637) (lf 7822239236948668891180) (lf 125905692565637) (lf 125905692565637)) (node (lf 4765294659) (lf 9371954898024021098554) (lf 4765294659) (lf 4765294659)) (node (lf 66528037642313) (lf 7231790286609372577804) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 3288604689) (lf 1026930675532202056) (lf 1071961177267748926) (lf 3288604689)) (node (lf 11879686285) (lf 7527091336166825705524) (lf 11879686285) (lf 11879686285)) (node (lf 57729259970569) (lf 123158724870216) (lf 57729259970569) (lf 57729259970569)) (node (lf 17114800375) (lf 828747003763834900) (lf 17114800375) (lf 17114800375))) (node (node (lf 12416376981) (lf 16644104312) (lf 12416376981) (lf 12416376981)) (node (lf 12282388627) (lf 8412724202890844700724) (lf 12282388627) (lf 12282388627)) (node (lf 13758963857) (lf 9371954915616207143002) (lf 13758963857) (lf 13758963857)) (node (lf 3293463) (lf 855766398478565398) (lf 3293463) (lf 3293463))) (node (node (lf 6375858207) (lf 8265006121918684200988) (lf 6375858207) (lf 6375858207)) (node (lf 855786745484361882) (lf 9371900852629469298742) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610245066907) (lf 6493974564656153624584) (lf 122610245066907) (lf 122610245066907)) (node (lf 3187075) (lf 7305649331493499338784) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138821) (lf 1026906486276390940) (lf 7231979448788838760480) (lf 1138821)) (node (lf 10625756967207516225552) (lf 8043735265026314502172) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 34638576148527) (lf 136351656640566) (lf 34638576148527) (lf 34638576148527)) (node (lf 140202833862863) (lf 7305676339897124077576) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 24740957921293) (lf 12214255627) (lf 828759099868315690) (lf 24740957921293)) (node (lf 11879620745) (lf 109962706092076) (lf 11879620745) (lf 11879620745)) (node (lf 97926681079912863791333380) (lf 8265096213702441074752) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 69826438324303) (lf 7453178237092054122508) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14161207443) (lf 981901276328181844) (lf 891817186803892286) (lf 14161207443)) (node (lf 16040452267) (lf 9371783757939645825076) (lf 16040452267) (lf 16040452267)) (node (lf 129206375243971) (lf 116561923440716) (lf 129206375243971) (lf 129206375243971)) (node (lf 69826907979838) (lf 101165002588180) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 85232590957989897410068490) (lf 8264916049926136627228) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 531458844581576742) (lf 7527109351664846848054) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 1794259) (lf 9150639026026098540640) (lf 1794259) (lf 1794259)) (node (lf 3162411) (lf 720660608680460314) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1409359877) (lf 954857688331354156) (lf 7453232293481722200100) (lf 1409359877)) (node (lf 2617548835) (lf 9371954881531346681884) (lf 2617548835) (lf 2617548835)) (node (lf 140200551866551) (lf 9371810782835944980538) (lf 140200551866551) (lf 140200551866551)) (node (lf 6510280736) (lf 7305766411889671651336) (lf 6510280736) (lf 6510280736))) (node (node (lf 385041) (lf 1008908580441292858) (lf 891806191687614506) (lf 385041)) (node (lf 90068884478223274941366282) (lf 9371900847131911159852) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 125908377182341) (lf 125357211287616) (lf 125908377182341) (lf 125908377182341)) (node (lf 1144046262788145326) (lf 7305676342096147333132) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 14295408787) (lf 1008926172627337306) (lf 999906876395864132) (lf 14295408787)) (node (lf 132503030849709) (lf 8412616116499787612212) (lf 132503030849709) (lf 132503030849709)) (node (lf 112713566560397) (lf 8412697198885266473044) (lf 112713566560397) (lf 112713566560397)) (node (lf 3293443) (lf 7305604289999667413014) (lf 3293443) (lf 3293443))) (node (node (lf 18143888236557) (lf 9371756723147742019612) (lf 18143888236557) (lf 18143888236557)) (node (lf 9076653869361651826838) (lf 105565330604086) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 117112082825364) (lf 139654620758136) (lf 117112082825364) (lf 117112082825364)) (node (lf 3195205) (lf 765696604954247194) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221666949) (lf 918833289358835764) (lf 909817291662245924) (lf 13221666949)) (node (lf 55528894341157) (lf 6862999537914772619308) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575609) (lf 116560715481146) (lf 12953575609) (lf 12953575609)) (node (lf 57181383442468) (lf 74773770731528) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 1433735) (lf 12886007872) (lf 891809489148756016) (lf 1433735)) (node (lf 24741897609229) (lf 9371972904725949218860) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893181639) (lf 8634031099575349706824) (lf 13893181639) (lf 13893181639)) (node (lf 64877763379250) (lf 891789697939456012) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 10256632915856606773254) (lf 1117015861950873696) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3959857203) (lf 8412670159695316156468) (lf 3959857203) (lf 3959857203)) (node (lf 16040714443) (lf 128657088397396) (lf 16040714443) (lf 16040714443)) (node (lf 3244303) (lf 765694405930991638) (lf 3244303) (lf 3244303))) (node (node (lf 10537312397) (lf 7822257242551085383708) (lf 10537312397) (lf 10537312397)) (node (lf 34088820293674) (lf 8412634131997808754742) (lf 34088820293674) (lf 34088820293674)) (node (lf 1549291054346960968) (lf 828744803935240200) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3211615) (lf 7453367395972985421850) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1188989885118226438) (lf 1144013270727770164) (lf 101166210678822) (lf 1188989885118226438)) (node (lf 30239724199971) (lf 8633895976193365557292) (lf 30239724199971) (lf 30239724199971)) (node (lf 13624713411) (lf 131953878499386) (lf 13624713411) (lf 13624713411)) (node (lf 60480320979018) (lf 8191020978444014092300) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 1187981) (lf 1053952273296474184) (lf 108863999901766) (lf 1187981)) (node (lf 3288719403) (lf 8412535051706494795828) (lf 3288719403) (lf 3288719403)) (node (lf 13490512009) (lf 9371954905720602493000) (lf 13490512009) (lf 13490512009)) (node (lf 17114783927) (lf 828750302298767380) (lf 17114783927) (lf 17114783927))) (node (node (lf 10805747849) (lf 17046683659) (lf 10805747849) (lf 10805747849)) (node (lf 1482805) (lf 9150593965840568942644) (lf 1482805) (lf 1482805)) (node (lf 16175079625) (lf 9150612001129799385178) (lf 16175079625) (lf 16175079625)) (node (lf 3244315) (lf 882787996242837526) (lf 3244315) (lf 3244315))) (node (node (lf 14966595743) (lf 9150449837458353291292) (lf 14966595743) (lf 14966595743)) (node (lf 1532061) (lf 8634058111277509328950) (lf 1532061) (lf 1532061)) (node (lf 122060489244826) (lf 720650713075810312) (lf 122060489244826) (lf 122060489244826)) (node (lf 116557561364487) (lf 7305658338692754096160) (lf 116557561364487) (lf 116557561364487)))))) (node (node (node (node (node (lf 155653) (lf 819740903416971292) (lf 7453250305681208459296) (lf 155653)) (node (lf 14966579351) (lf 8412616103305648078876) (lf 14966579351) (lf 14966579351)) (node (lf 1482909) (lf 8634085132875273601078) (lf 1482909) (lf 1482909)) (node (lf 53332690034767) (lf 738665111585325064) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 1646729) (lf 900819990092513334) (lf 882796792335859750) (lf 1646729)) (node (lf 11745419427) (lf 7379562415175108132908) (lf 11745419427) (lf 11745419427)) (node (lf 15235342531) (lf 7822320312737077985344) (lf 15235342531) (lf 15235342531)) (node (lf 131407411962027) (lf 7305586270103599759372) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1204243) (lf 954875280517398604) (lf 1071967774337515594) (lf 1204243)) (node (lf 4228243499) (lf 9371765743541136310324) (lf 4228243499) (lf 4228243499)) (node (lf 58829174317131) (lf 9371972920119112007752) (lf 58829174317131) (lf 58829174317131)) (node (lf 8121139304) (lf 738671708655091732) (lf 8121139304) (lf 8121139304))) (node (node (lf 87970997764232) (lf 1144042957541720170) (lf 87970997764232) (lf 87970997764232)) (node (lf 3557064724) (lf 9371972909123995729972) (lf 3557064724) (lf 3557064724)) (node (lf 1008919579920498832) (lf 9150639022727563657306) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 3244321) (lf 8781541974282720559126) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1335431) (lf 1080949681804935196) (lf 7453367399271520305184) (lf 1335431)) (node (lf 15100813471) (lf 9371900838335818137628) (lf 15100813471) (lf 15100813471)) (node (lf 96114251527134608588390430) (lf 9372026953419035902006) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 140202699612367) (lf 7305703361494888349704) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 81000833945388945089052676) (lf 1116992772206690358) (lf 909828291207708714) (lf 81000833945388945089052676)) (node (lf 96768164659336) (lf 8633995055385167888428) (lf 96768164659336) (lf 96768164659336)) (node (lf 117111747289283) (lf 9150539929242110165056) (lf 117111747289283) (lf 117111747289283)) (node (lf 140203907735787) (lf 7305631306099873546252) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 29139004465171) (lf 14228185172) (lf 104460584681534) (lf 29139004465171)) (node (lf 35737416622125) (lf 8265006135112823734324) (lf 35737416622125) (lf 35737416622125)) (node (lf 8634058124478226456714) (lf 123158993305676) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 140204243271902) (lf 882786896731209748) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 120409073885339) (lf 6862999529118679597084) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015777091751) (lf 102266795671606) (lf 105015777091751) (lf 105015777091751)) (node (lf 1744981) (lf 131956697071716) (lf 1744981) (lf 1744981)) (node (lf 3178801) (lf 7010501423015074758682) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630618117) (lf 1080958477897957420) (lf 792723700276658212) (lf 4630618117)) (node (lf 12013838499) (lf 9371972895929856196636) (lf 12013838499) (lf 12013838499)) (node (lf 7084410014100092207262) (lf 109963645616186) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15772459235) (lf 7453367386077380771848) (lf 15772459235) (lf 15772459235))) (node (node (lf 647215) (lf 1080966174479351866) (lf 8781559999676346351658) (lf 647215)) (node (lf 102816082649251) (lf 9150566939844758159404) (lf 102816082649251) (lf 102816082649251)) (node (lf 8412670172895966150788) (lf 139650862661696) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129789796400) (lf 792710506137124876) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 14295474325) (lf 1053962168901124186) (lf 1071965570348023878) (lf 14295474325)) (node (lf 11879686289) (lf 9371846808334429126708) (lf 11879686289) (lf 11879686289)) (node (lf 6375989323) (lf 8412724220483030745172) (lf 6375989323) (lf 6375989323)) (node (lf 3227913) (lf 7453205264187376533526) (lf 3227913) (lf 3227913))) (node (node (lf 15944663597068) (lf 7822239228152575868956) (lf 15944663597068) (lf 15944663597068)) (node (lf 12953526455) (lf 8043681236124437119030) (lf 12953526455) (lf 12953526455)) (node (lf 16577519767) (lf 828739306377019400) (lf 16577519767) (lf 16577519767)) (node (lf 3227975) (lf 891813891624452122) (lf 3227975) (lf 3227975)))) (node (node (node (lf 319495) (lf 1008905281906409524) (lf 7453250308979743342630) (lf 319495)) (node (lf 15369281699) (lf 8412526040109193527340) (lf 15369281699) (lf 15369281699)) (node (lf 106115691323553) (lf 8855419042361449857082) (lf 106115691323553) (lf 106115691323553)) (node (lf 15369781412) (lf 5903624713299868942348) (lf 15369781412) (lf 15369781412))) (node (node (lf 7600842271574581133446) (lf 1116998270033264704) (lf 96764003287088) (lf 7600842271574581133446)) (node (lf 97318390292645) (lf 9150638997438796218412) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729259987013) (lf 8412697192288196706376) (lf 57729259987013) (lf 57729259987013)) (node (lf 1859763) (lf 8781559983183671934988) (lf 1859763) (lf 1859763))) (node (node (lf 1302679) (lf 1080989262411497483) (lf 1302679) (lf 1302679)) (node (lf 3959840803) (lf 8265123228703135580212) (lf 3959840803) (lf 3959840803)) (node (lf 15101190349) (lf 9371999948313946046548) (lf 15101190349) (lf 15101190349)) (node (lf 3195157) (lf 891813891356016662) (lf 3195157) (lf 3195157))) (node (node (lf 4228128799) (lf 8855274910680699322396) (lf 4228128799) (lf 4228128799)) (node (lf 12819325099) (lf 8043735279319965663286) (lf 12819325099) (lf 12819325099)) (node (lf 52232909840411) (lf 5903651732698609958920) (lf 52232909840411) (lf 52232909840411)) (node (lf 3228009) (lf 891797395594592282) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 286731) (lf 900805696709787676) (lf 792721501253402656) (lf 286731)) (node (lf 35736342749213) (lf 9150485866255372320796) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738356244535) (lf 125356540198966) (lf 35738356244535) (lf 35738356244535)) (node (lf 12913288357932668928030) (lf 828753600028393480) (lf 12913288357932668928030) (lf 12913288357932668928030))) (node (node (lf 352267) (lf 954863185621057590) (lf 8781541983078813581350) (lf 352267)) (node (lf 11879637157) (lf 105564659515436) (lf 11879637157) (lf 11879637157)) (node (lf 42336097181763) (lf 109964048269376) (lf 42336097181763) (lf 42336097181763)) (node (lf 130857655943338) (lf 6051225687487578062860) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 5570256915) (lf 13691314252) (lf 7305793463174249873470) (lf 5570256915)) (node (lf 7449600047) (lf 7822257255745224917044) (lf 7449600047) (lf 7449600047)) (node (lf 58829979639883) (lf 139651399532616) (lf 58829979639883) (lf 58829979639883)) (node (lf 16712122552) (lf 7453250299084138692628) (lf 16712122552) (lf 16712122552))) (node (node (lf 101165808386184) (lf 6641602571436743295004) (lf 101165808386184) (lf 101165808386184)) (node (lf 12416622741) (lf 139650057355316) (lf 12416622741) (lf 12416622741)) (node (lf 1080987069563076752) (lf 8634103170363527299168) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 3227941) (lf 8781559988681230073878) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597579) (lf 1144000076588236828) (lf 891800694129475616) (lf 1597579)) (node (lf 15100813469) (lf 8855419025868775440412) (lf 15100813469) (lf 15100813469)) (node (lf 106115691372719) (lf 7822284280641524072506) (lf 106115691372719) (lf 106115691372719)) (node (lf 9371954918371161129118) (lf 855785093397463048) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 112710479093893) (lf 864793392096739386) (lf 7453340383171314171946) (lf 112710479093893)) (node (lf 1400875) (lf 8043735273822407524396) (lf 1400875) (lf 1400875)) (node (lf 125907840344261) (lf 119859653066816) (lf 125907840344261) (lf 125907840344261)) (node (lf 140203907735727) (lf 738667310608580620) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 46731190509573) (lf 1053958870366240852) (lf 891820484265033796) (lf 46731190509573)) (node (lf 62125695672337) (lf 8855301945472603127860) (lf 62125695672337) (lf 62125695672337)) (node (lf 42336231399437) (lf 8855464088253328293964) (lf 42336231399437) (lf 42336231399437)) (node (lf 1148553160883421374) (lf 909808494495481876) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 6862900449933387776138) (lf 7822230220953321111580) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 100617327796375) (lf 9371783759039157452854) (lf 100617327796375) (lf 100617327796375)) (node (lf 48384216547348) (lf 9371999957110039068772) (lf 48384216547348) (lf 48384216547348)) (node (lf 3309873) (lf 828753601236353050) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9463472261) (lf 819754097556504628) (lf 7231979450987862016036) (lf 9463472261)) (node (lf 15235080355) (lf 139648446742556) (lf 15235080355) (lf 15235080355)) (node (lf 9371810785588483047582) (lf 9371846811632964010042) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15772442787) (lf 891787498916200456) (lf 15772442787) (lf 15772442787))) (node (node (lf 1302673) (lf 1144016569262653498) (lf 101166881636400) (lf 1302673)) (node (lf 8633859947400709554314) (lf 8634085127377715462188) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12027628456416746422278) (lf 8265060189303468556360) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 16175186096) (lf 101164465717260) (lf 16175186096) (lf 16175186096))) (node (node (lf 117110136283269) (lf 1144034161448697946) (lf 122052770775128) (lf 117110136283269)) (node (lf 12953460881) (lf 112162266251316) (lf 12953460881) (lf 12953460881)) (node (lf 7449862223) (lf 9150593983432754987092) (lf 7449862223) (lf 7449862223)) (node (lf 3178765) (lf 828753600967917590) (lf 3178765) (lf 3178765))) (node (node (lf 10805813403) (lf 100066027552796) (lf 10805813403) (lf 10805813403)) (node (lf 16711622837) (lf 8633977046484216512566) (lf 16711622837) (lf 16711622837)) (node (lf 135254024700054) (lf 630578721601978376) (lf 135254024700054) (lf 135254024700054)) (node (lf 3162443) (lf 101165405372442) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1368199) (lf 12080021515) (lf 8781442903887011250214) (lf 1368199)) (node (lf 12148056197) (lf 9371756731943835041836) (lf 12148056197) (lf 12148056197)) (node (lf 106115288670369) (lf 8634085135074296856634) (lf 106115288670369) (lf 106115288670369)) (node (lf 66528037642341) (lf 6493920523659648335884) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 3288473613) (lf 954873081494143048) (lf 104465953390654) (lf 3288473613)) (node (lf 11611234445) (lf 6863008549512073887796) (lf 11611234445) (lf 11611234445)) (node (lf 57729259986953) (lf 9150566955237920948296) (lf 57729259986953) (lf 57729259986953)) (node (lf 8523817079) (lf 7453160227091591118868) (lf 8523817079) (lf 8523817079))) (node (node (lf 12282224791) (lf 15704612970) (lf 12282224791) (lf 12282224791)) (node (lf 12148170899) (lf 8855419039062914973748) (lf 12148170899) (lf 12148170899)) (node (lf 16175079631) (lf 123159932829786) (lf 16175079631) (lf 16175079631)) (node (lf 3211543) (lf 101165136936982) (lf 3211543) (lf 3211543))) (node (node (lf 6375596059) (lf 7527136358968959959068) (lf 6375596059) (lf 6375596059)) (node (lf 12550758555) (lf 8634031089679745056822) (lf 12550758555) (lf 12550758555)) (node (lf 51683154018330) (lf 7453178234893030866952) (lf 51683154018330) (lf 51683154018330)) (node (lf 3309935) (lf 8781559990880253329434) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 548899) (lf 981870490002604060) (lf 101165807894560) (lf 548899)) (node (lf 10625756950164884652048) (lf 112160655638556) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 69823350956087) (lf 9371972910223507357750) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101321423) (lf 747672311913824264) (lf 15101321423) (lf 15101321423))) (node (node (lf 1400971) (lf 1008906381418037302) (lf 8781559997477323096102) (lf 1400971)) (node (lf 11879637129) (lf 8043681230626878980140) (lf 11879637129) (lf 11879637129)) (node (lf 55531042054213) (lf 112163071557696) (lf 55531042054213) (lf 55531042054213)) (node (lf 69826572574827) (lf 828747003226963980) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14161191059) (lf 1080976070084001868) (lf 8781532989073698357310) (lf 14161191059)) (node (lf 16040468655) (lf 102266661453876) (lf 16040468655) (lf 16040468655)) (node (lf 120410416455883) (lf 9372062992111659581512) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826438225983) (lf 8781442893991406600212) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 85231410240267290920763402) (lf 7527046286976412385308) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 30239992635415) (lf 9372062981116543303732) (lf 30239992635415) (lf 30239992635415)) (node (lf 14698586323) (lf 131956428636256) (lf 14698586323) (lf 14698586323)) (node (lf 3260711) (lf 7010483408616565243930) (lf 3260711) (lf 3260711)))) (node (node (node (lf 7158066364012550996100) (lf 864785695783780396) (lf 87967910264864) (lf 7158066364012550996100)) (node (lf 15101075617) (lf 8634085118581622439964) (lf 15101075617) (lf 15101075617)) (node (lf 140200686117023) (lf 105565599039546) (lf 140200686117023) (lf 140200686117023)) (node (lf 53332622901280) (lf 101164197281800) (lf 53332622901280) (lf 53332622901280))) (node (node (lf 7527046286980976582794) (lf 954865384644313146) (lf 882798992432857130) (lf 7527046286980976582794)) (node (lf 58827831877675) (lf 8634031084182186917932) (lf 58827831877675) (lf 58827831877675)) (node (lf 125908377247941) (lf 123158187999296) (lf 125908377247941) (lf 125908377247941)) (node (lf 1144046262788374702) (lf 7453232280287582666764) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 10182981046450943836164) (lf 1117009264881107028) (lf 999906875724726340) (lf 10182981046450943836164)) (node (lf 11216124835161333678096) (lf 7822320306140008218676) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5167939596) (lf 139651667968076) (lf 5167939596) (lf 5167939596)) (node (lf 3227907) (lf 6272586621870053474326) (lf 3227907) (lf 3227907))) (node (node (lf 8043618172539877081226) (lf 98966515908636) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9076653869361651925158) (lf 8043645207327418089526) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14295908548) (lf 136355146301546) (lf 14295908548) (lf 14295908548)) (node (lf 3309887) (lf 828755800259641370) (lf 3309887) (lf 3309887)))) (node (node (node (lf 11074117765) (lf 864790093830291508) (lf 891802892078989348) (lf 11074117765)) (node (lf 1351717) (lf 9150666010240467468316) (lf 1351717) (lf 1351717)) (node (lf 4362584112) (lf 8043735281518988918842) (lf 4362584112) (lf 4362584112)) (node (lf 57731139264549) (lf 909801898499457032) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 1433739) (lf 954868683447631936) (lf 855780692129726512) (lf 1433739)) (node (lf 1417261) (lf 8634103141776224976940) (lf 1417261) (lf 1417261)) (node (lf 1468216364241534982) (lf 8265096218100487585864) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 811091) (lf 7305766414088694906892) (lf 811091) (lf 811091))) (node (node (lf 1252017190627065862) (lf 15033171979) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 8855301943827497320592) (lf 9371864822732938641460) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1958095) (lf 8855464092651374805076) (lf 1958095) (lf 1958095)) (node (lf 3293453) (lf 828755799991205910) (lf 3293453) (lf 3293453))) (node (node (lf 88521223348365) (lf 9371765730346996776988) (lf 88521223348365) (lf 88521223348365)) (node (lf 1531963) (lf 7822338321638029361206) (lf 1531963) (lf 1531963)) (node (lf 66526963769429) (lf 8191020976244990836744) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277145) (lf 855768597501820954) (lf 3277145) (lf 3277145)))) (node (node (node (lf 9740205138888510980100) (lf 1080962875944468532) (lf 909828290939273254) (lf 9740205138888510980100)) (node (lf 125906229436549) (lf 8043600165833586163756) (lf 125906229436549) (lf 125906229436549)) (node (lf 5033730115) (lf 125356808634426) (lf 5033730115) (lf 5033730115)) (node (lf 13282196226605860028488) (lf 7305577262904345001996) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 9731940489) (lf 13422878792) (lf 909834889216999492) (lf 9731940489)) (node (lf 11611185293) (lf 7822239241346715402292) (lf 11611185293) (lf 11611185293)) (node (lf 57730333745161) (lf 8634085142770878251080) (lf 57730333745161) (lf 57730333745161)) (node (lf 2040055) (lf 7010456383720266088468) (lf 2040055) (lf 2040055))) (node (node (lf 10805764233) (lf 16643981323) (lf 10805764233) (lf 10805764233)) (node (lf 12550824099) (lf 123157382692916) (lf 12550824099) (lf 12550824099)) (node (lf 16175079629) (lf 125358956118106) (lf 16175079629) (lf 16175079629)) (node (lf 3326231) (lf 8191210135125922136086) (lf 3326231) (lf 3326231))) (node (node (lf 10805829787) (lf 8412580074508629049372) (lf 10805829787) (lf 10805829787)) (node (lf 1581243) (lf 8265123229802647207990) (lf 1581243) (lf 1581243)) (node (lf 122610245001371) (lf 828750301493461000) (lf 122610245001371) (lf 122610245001371)) (node (lf 3219847) (lf 7453223284083444187168) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204357) (lf 10470088732) (lf 7305766425083811184672) (lf 1204357)) (node (lf 10625756967207516209168) (lf 8265096193911231774748) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 34638576148511) (lf 139650191573046) (lf 34638576148511) (lf 34638576148511)) (node (lf 140202833862815) (lf 7453250292487068925960) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 24740957888517) (lf 12214951990) (lf 7453277332776530870314) (lf 24740957888517)) (node (lf 12416491657) (lf 9150485875051465343020) (lf 12416491657) (lf 12416491657)) (node (lf 97926681115941660810297348) (lf 8412670166292385923136) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 69826438324271) (lf 693631314334793740) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 12013756563) (lf 1008922873824018516) (lf 8781541996272953114686) (lf 12013756563)) (node (lf 12819226791) (lf 7379562419573154644020) (lf 12819226791) (lf 12819226791)) (node (lf 129207314784459) (lf 8855392030659290234956) (lf 129207314784459) (lf 129207314784459)) (node (lf 69826371108926) (lf 7453340371076686266388) (lf 69826371108926) (lf 69826371108926))) (node (node (lf 87421711769747) (lf 8412490002516081475612) (lf 87421711769747) (lf 87421711769747)) (node (lf 531458844581576726) (lf 7822257256844736544822) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 1728707) (lf 9371999954911015813216) (lf 1728707) (lf 1728707)) (node (lf 3195179) (lf 6125057707475405668378) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483101701) (lf 981879286095626284) (lf 7453250307880231714852) (lf 2483101701)) (node (lf 2885984291) (lf 125354795368476) (lf 2885984291) (lf 2885984291)) (node (lf 140200551866543) (lf 7822320309438543102010) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101321377) (lf 7453340364479616499720) (lf 15101321377) (lf 15101321377))) (node (node (lf 647185) (lf 1026922978950807610) (lf 8781541985277836836906) (lf 647185)) (node (lf 90068884532267570048622602) (lf 8412697176895033917484) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8412670172896167502018) (lf 9150611986836148224064) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1144045712696787118) (lf 7453250294686092181516) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 117108525670547) (lf 1026940571136852058) (lf 909835982286176326) (lf 117108525670547)) (node (lf 12953460911) (lf 109963242962996) (lf 12953460911) (lf 12953460911)) (node (lf 13758931085) (lf 119860995244116) (lf 13758931085) (lf 13758931085)) (node (lf 3318163) (lf 7453178242589612261398) (lf 3318163) (lf 3318163))) (node (node (lf 15944730714125) (lf 6863008536317934354460) (lf 15944730714125) (lf 15944730714125)) (node (lf 9076653868811560468630) (lf 9150449851752004452406) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14295793812) (lf 9372063010803357253738) (lf 14295793812) (lf 14295793812)) (node (lf 3227973) (lf 828759098794573850) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221798021) (lf 954862086109429812) (lf 999889283538681892) (lf 13221798021)) (node (lf 10773132750418740527108) (lf 7379508371979579588652) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12953575601) (lf 8855392020763685584954) (lf 12953575601) (lf 12953575601)) (node (lf 55531914428452) (lf 1071931485487562760) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 1695879) (lf 12885426187) (lf 891809490222497840) (lf 1695879)) (node (lf 26941055082509) (lf 131952938975276) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893165251) (lf 8855392028460266979400) (lf 13893165251) (lf 13893165251)) (node (lf 2023651) (lf 891789699013197836) (lf 2023651) (lf 2023651))) (node (node (lf 10671546515) (lf 1117015862219309152) (lf 10671546515) (lf 10671546515)) (node (lf 3557187619) (lf 116560312827956) (lf 3557187619) (lf 3557187619)) (node (lf 14966972615) (lf 131955623329876) (lf 14966972615) (lf 14966972615)) (node (lf 3260687) (lf 828759098526138390) (lf 3260687) (lf 3260687))) (node (node (lf 720662262378037388) (lf 8043618171436002656284) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 34088820293658) (lf 112162400469046) (lf 34088820293658) (lf 34088820293658)) (node (lf 1549304248486494280) (lf 7305586267904576503816) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3244383) (lf 882790195266093082) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1122437) (lf 837769595309211702) (lf 1071957877524906022) (lf 1122437)) (node (lf 10846928735012479320070) (lf 8855256905078282829868) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14161584323) (lf 136351925076026) (lf 14161584323) (lf 14161584323)) (node (lf 60480320978986) (lf 666609717644263436) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 1187977) (lf 1080973871060746312) (lf 108864000032838) (lf 1187977)) (node (lf 3288719399) (lf 100067638165556) (lf 3288719399) (lf 3288719399)) (node (lf 13490495625) (lf 125357748158536) (lf 13490495625) (lf 13490495625)) (node (lf 2023607) (lf 7010483405318030360596) (lf 2023607) (lf 2023607))) (node (node (lf 12416458901) (lf 17046790270) (lf 12416458901) (lf 12416458901)) (node (lf 29140480991253) (lf 9371954894725486215220) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101141137) (lf 9371972930014716657754) (lf 15101141137) (lf 15101141137)) (node (lf 3277083) (lf 7453376400973216923670) (lf 3277083) (lf 3277083))) (node (node (lf 10671579287) (lf 9371810766343270563868) (lf 10671579287) (lf 10671579287)) (node (lf 1581237) (lf 8855419040162426601526) (lf 1581237) (lf 1581237)) (node (lf 122060489179290) (lf 720650714149552136) (lf 122060489179290) (lf 122060489179290)) (node (lf 1105931) (lf 7453232291282698944544) (lf 1105931) (lf 1105931)))))) (node (node (node (node (node (lf 286725) (lf 837755301926486044) (lf 765699903489130528) (lf 286725)) (node (lf 14966841503) (lf 109961632350236) (lf 14966841503) (lf 14966841503)) (node (lf 1417373) (lf 8855446061760190873654) (lf 1417373) (lf 1417373)) (node (lf 69825498701915) (lf 738665112659066888) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 1138699) (lf 900819990360948790) (lf 7453376409769309945894) (lf 1138699)) (node (lf 12282290339) (lf 7822284272944942678060) (lf 12282290339) (lf 12282290339)) (node (lf 14161633475) (lf 8043681241621995257920) (lf 14161633475) (lf 14161633475)) (node (lf 131407411765419) (lf 7453160222693544607756) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1543675923) (lf 981896878281670732) (lf 122058139484248) (lf 1543675923)) (node (lf 7449468971) (lf 7084387492795500675124) (lf 7449468971) (lf 7449468971)) (node (lf 50032947060803) (lf 128656283091016) (lf 50032947060803) (lf 50032947060803)) (node (lf 8121139288) (lf 828753600833699860) (lf 8121139288) (lf 8121139288))) (node (node (lf 101165808402580) (lf 1117024658312331376) (lf 101165808402580) (lf 101165808402580)) (node (lf 12148170917) (lf 128654940913716) (lf 12148170917) (lf 12148170917)) (node (lf 1080977173958426768) (lf 9150666044325327929434) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 3277089) (lf 909809594007109654) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597575) (lf 1116978478555529244) (lf 882793493800976416) (lf 1597575)) (node (lf 123708011454623) (lf 8265123215508996046876) (lf 123708011454623) (lf 123708011454623)) (node (lf 96114251522628260181950494) (lf 9372062982216054931510) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 140202699612319) (lf 7453277314084833198088) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 81000834017446539126980612) (lf 1116992772475125814) (lf 101166478983210) (lf 81000834017446539126980612)) (node (lf 101166211170440) (lf 8855355984270085161004) (lf 101166211170440) (lf 101166211170440)) (node (lf 125907840311491) (lf 9371900858127027437632) (lf 125907840311491) (lf 125907840311491)) (node (lf 132507192090831) (lf 7453205258689818394636) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 46731190509587) (lf 14227767307) (lf 1071961172301512766) (lf 46731190509587)) (node (lf 62125695688749) (lf 8412580087702768582708) (lf 62125695688749) (lf 62125695688749)) (node (lf 8634058123378647646346) (lf 9371954907919625748556) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 140204243271870) (lf 7453376399873705295892) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 102815008776339) (lf 7084360458003596869660) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015777091735) (lf 8633913996089433210934) (lf 105015777091735) (lf 105015777091735)) (node (lf 48933972369429) (lf 136354743648356) (lf 48933972369429) (lf 48933972369429)) (node (lf 3211569) (lf 7305649328194964455450) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2483200005) (lf 1116987274916986924) (lf 792723701350400036) (lf 2483200005)) (node (lf 15235063971) (lf 128653330300956) (lf 15235063971) (lf 15235063971)) (node (lf 9371810785588751548590) (lf 8633977048683239768122) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 15369789635) (lf 882780299661443080) (lf 15369789635) (lf 15369789635))) (node (node (lf 81605370723245044590002182) (lf 1116994971229945914) (lf 999892582073565226) (lf 81605370723245044590002182)) (node (lf 129205167055019) (lf 9371927868729675431980) (lf 129205167055019) (lf 129205167055019)) (node (lf 8412670172896167501956) (lf 9150639008433912496192) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 7584202800) (lf 792710507210866700) (lf 7584202800) (lf 7584202800))) (node (node (lf 12147925125) (lf 1080983766665396314) (lf 999907975907491910) (lf 12147925125)) (node (lf 16174686381) (lf 7822338320538517733428) (lf 16174686381) (lf 16174686381)) (node (lf 7449731147) (lf 123159530176596) (lf 7449731147) (lf 7449731147)) (node (lf 3260681) (lf 720658409657204758) (lf 3260681) (lf 3260681))) (node (node (lf 17594132365324) (lf 8043600157037493141532) (lf 17594132365324) (lf 17594132365324)) (node (lf 136902151184567) (lf 8265042165009354391606) (lf 136902151184567) (lf 136902151184567)) (node (lf 135254830104774) (lf 7305541231908302716936) (lf 135254830104774) (lf 135254830104774)) (node (lf 3260743) (lf 909828290133966874) (lf 3260743) (lf 3260743)))) (node (node (node (lf 581639) (lf 1026919680147488820) (lf 765703202024013862) (lf 581639)) (node (lf 125905692565667) (lf 98967589650476) (lf 125905692565667) (lf 125905692565667)) (node (lf 12953526449) (lf 9150566947541339553850) (lf 12953526449) (lf 12953526449)) (node (lf 125909249589412) (lf 6051198665889813790732) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1187857) (lf 1144019867797536832) (lf 882809992917844030) (lf 1187857)) (node (lf 11879686315) (lf 9371999926323713490988) (lf 11879686315) (lf 11879686315)) (node (lf 40136939708425) (lf 119860189937736) (lf 40136939708425) (lf 40136939708425)) (node (lf 1728691) (lf 999876089399148556) (lf 1728691) (lf 1728691))) (node (node (lf 1499287) (lf 1117018061242564708) (lf 1499287) (lf 1499287)) (node (lf 3959840787) (lf 8412697181293080428596) (lf 3959840787) (lf 3959840787)) (node (lf 16174932173) (lf 9372026969911710318676) (lf 16174932173) (lf 16174932173)) (node (lf 3227925) (lf 909828289865531414) (lf 3227925) (lf 3227925))) (node (node (lf 6375612447) (lf 9150422815860589019164) (lf 6375612447) (lf 6375612447)) (node (lf 12819325083) (lf 8265096208204882935862) (lf 12819325083) (lf 12819325083)) (node (lf 50033349713947) (lf 6493947543058389352456) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162479) (lf 909811793030365210) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 548875) (lf 918820095219302428) (lf 855785095008075808) (lf 548875)) (node (lf 35736342732817) (lf 9371846795140289593372) (lf 35736342732817) (lf 35736342732817)) (node (lf 69823350956091) (lf 8634103147273783115830) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101321435) (lf 7305658325498614562824) (lf 15101321435) (lf 15101321435))) (node (node (lf 614411) (lf 954863185889493046) (lf 909818390100131878) (lf 614411)) (node (lf 12416508069) (lf 8855301941074556616748) (lf 12416508069) (lf 12416508069)) (node (lf 55530505150531) (lf 8855337980866691924032) (lf 55530505150531) (lf 55530505150531)) (node (lf 129207784521898) (lf 6125012663782550487052) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 10134659219) (lf 13690830859) (lf 7453367415764194721854) (lf 10134659219)) (node (lf 11879702699) (lf 8043618184630142189620) (lf 11879702699) (lf 11879702699)) (node (lf 58829979607107) (lf 9150639012831959007304) (lf 58829979607107) (lf 58829979607107)) (node (lf 16712122552) (lf 765693306419363860) (lf 16712122552) (lf 16712122552))) (node (node (lf 1269787) (lf 6715389547731715719196) (lf 1269787) (lf 1269787)) (node (lf 12148056213) (lf 9150639001836842729524) (lf 12148056213) (lf 12148056213)) (node (lf 1728595) (lf 8855464099248444571744) (lf 1728595) (lf 1728595)) (node (lf 3162407) (lf 999881586957287446) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335443) (lf 810742500255236140) (lf 909815091565248544) (lf 1335443)) (node (lf 123705863938193) (lf 9150566931048665137180) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115691372703) (lf 8043645209526441345082) (lf 106115691372703) (lf 106115691372703)) (node (lf 1843297) (lf 882806691161735176) (lf 1843297) (lf 1843297))) (node (node (lf 6346382602072256233604) (lf 864793392365174842) (lf 855777393594843178) (lf 6346382602072256233604)) (node (lf 25841543503907) (lf 8265096202707324796972) (lf 25841543503907) (lf 25841543503907)) (node (lf 125908377215173) (lf 9150566950839874437184) (lf 125908377215173) (lf 125908377215173)) (node (lf 140203773485263) (lf 738667311682322444) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 46732801187861) (lf 1080980467862077524) (lf 891820485338775620) (lf 46732801187861)) (node (lf 62126769446929) (lf 9150449850652492824628) (lf 62126769446929) (lf 62126769446929)) (node (lf 5167988804) (lf 9150611993433217990732) (lf 5167988804) (lf 5167988804)) (node (lf 3162371) (lf 999880487445659668) (lf 3162371) (lf 3162371))) (node (node (lf 8043492070650799079562) (lf 8043591149838238384156) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015642742935) (lf 7379562420672666271798) (lf 105015642742935) (lf 105015642742935)) (node (lf 46734747664404) (lf 9372026978707803340900) (lf 46734747664404) (lf 46734747664404)) (node (lf 3162431) (lf 7305658335394219212826) (lf 3162431) (lf 3162431)))) (node (node (node (lf 10000343173) (lf 837768495797583924) (lf 7453340379872779288612) (lf 10000343173)) (node (lf 12013887651) (lf 8855491083462813499420) (lf 12013887651) (lf 12013887651)) (node (lf 9371806279240076607646) (lf 8412634134196832010298) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1053967672365564066) (lf 891787499989942280) (lf 1053967672365564066) (lf 1053967672365564066))) (node (node (lf 1433745) (lf 900825487919087680) (lf 101166881767472) (lf 1433745)) (node (lf 8633913991695816810634) (lf 9150593961442522431532) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 12027628456416746422278) (lf 112163608428616) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 974947) (lf 101164465848332) (lf 974947) (lf 974947))) (node (node (lf 7822230220957683957892) (lf 1026943867054456843) (lf 1071978764487606360) (lf 7822230220957683957892)) (node (lf 16174817457) (lf 8633995059783214399540) (lf 16174817457) (lf 16174817457)) (node (lf 1695947) (lf 9371954912317672259668) (lf 1695947) (lf 1695947)) (node (lf 3195149) (lf 7305658333195195957270) (lf 3195149) (lf 3195149))) (node (node (lf 86322065875085) (lf 8633895967397272535068) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581241) (lf 8855337975369133785142) (lf 1581241) (lf 1581241)) (node (lf 135254830006422) (lf 7305577260705321746440) (lf 135254830006422) (lf 135254830006422)) (node (lf 3195211) (lf 1071957876719599642) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1630343) (lf 12080734260) (lf 855785095410728998) (lf 1630343)) (node (lf 15369412773) (lf 7379517379178834346028) (lf 15369412773) (lf 15369412773)) (node (lf 869299194036617376) (lf 8855446063959214129210) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 62129454227529) (lf 828743704692031500) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 2214731785) (lf 1008916276754251848) (lf 999903583229689918) (lf 2214731785)) (node (lf 11879686309) (lf 7084369478396991160372) (lf 11879686309) (lf 11879686309)) (node (lf 57730333745221) (lf 9371927884122838220872) (lf 57730333745221) (lf 57730333745221)) (node (lf 8121147447) (lf 675621313871790100) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805764245) (lf 16107233392) (lf 10805764245) (lf 10805764245)) (node (lf 12550856883) (lf 9150566944242804670516) (lf 12550856883) (lf 12550856883)) (node (lf 15101173961) (lf 8855446081551400173658) (lf 15101173961) (lf 15101173961)) (node (lf 3227927) (lf 7305766419586253045782) (lf 3227927) (lf 3227927))) (node (node (lf 4228112407) (lf 7822284264148849655836) (lf 4228112407) (lf 4228112407)) (node (lf 105015911276699) (lf 8855392018564662329398) (lf 105015911276699) (lf 105015911276699)) (node (lf 50033282596890) (lf 693629115311538184) (lf 50033282596890) (lf 50033282596890)) (node (lf 3342703) (lf 999883785980543002) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008892087766876188) (lf 999900283084193824) (lf 77978150488493595035746308)) (node (lf 10625756967207516225564) (lf 8855355975473992138780) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 69823350956079) (lf 128655075131446) (lf 69823350956079) (lf 69823350956079)) (node (lf 17114603743) (lf 6494019600652427411464) (lf 17114603743) (lf 17114603743))) (node (node (lf 1663115) (lf 12214255623) (lf 999890383050309670) (lf 1663115)) (node (lf 12416508041) (lf 8265042159511796252716) (lf 12416508041) (lf 12416508041)) (node (lf 55531042086981) (lf 9150503900445091135552) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129856929839) (lf 7010456379322219577356) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10403111059) (lf 1117004867103031372) (lf 7453376422963449479230) (lf 10403111059)) (node (lf 11745452199) (lf 8855274923874838855732) (lf 11745452199) (lf 11745452199)) (node (lf 129206509478091) (lf 8265096220299510841420) (lf 129206509478091) (lf 129206509478091)) (node (lf 69826908110942) (lf 855785094202769428) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 85232590831888008332066826) (lf 7822194192156302082076) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638307581975) (lf 7084387493895012302902) (lf 34638307581975) (lf 34638307581975)) (node (lf 14295916739) (lf 136354475212896) (lf 14295916739) (lf 14295916739)) (node (lf 3309863) (lf 7305631313796454940698) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1089541) (lf 900814492802809900) (lf 828753601907441700) (lf 1089541)) (node (lf 8265006124671624773776) (lf 8855446047466539712540) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 105015911309487) (lf 8633941019886220738618) (lf 105015911309487) (lf 105015911309487)) (node (lf 6510329888) (lf 101164197412872) (lf 6510329888) (lf 6510329888))) (node (node (lf 7527046286980775231620) (lf 954865384912748602) (lf 7453376411968333201450) (lf 7527046286980775231620)) (node (lf 58827831894059) (lf 8855392013067104190508) (lf 58827831894059) (lf 58827831894059)) (node (lf 117111747289221) (lf 9150593972437638709312) (lf 117111747289221) (lf 117111747289221)) (node (lf 1080995317913600174) (lf 747674509863337996) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 10537312403) (lf 1117009265149542484) (lf 107759119564868) (lf 10537312403)) (node (lf 11879702701) (lf 8043681235024925491252) (lf 11879702701) (lf 11879702701)) (node (lf 13758980293) (lf 9372062994310682837068) (lf 13758980293) (lf 13758980293)) (node (lf 3252619) (lf 828747003898052630) (lf 3252619) (lf 3252619))) (node (node (lf 1286173) (lf 8855247889082935050268) (lf 1286173) (lf 1286173)) (node (lf 9076653869361651925142) (lf 8265006136212335362102) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14295908500) (lf 136355548954736) (lf 14295908500) (lf 14295908500)) (node (lf 3350935) (lf 7305676349792728727578) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221601413) (lf 900818890580885556) (lf 909817290588504100) (lf 13221601413)) (node (lf 29140078338083) (lf 9372062967922403770396) (lf 29140078338083) (lf 29140078338083)) (node (lf 4362584096) (lf 8265096210403906191418) (lf 4362584096) (lf 4362584096)) (node (lf 57731139018789) (lf 8781559980984648679432) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1695883) (lf 981890281211904064) (lf 7453367408067613327408) (lf 1695883)) (node (lf 26941055131685) (lf 8855464070661142249516) (lf 26941055131685) (lf 26941055131685)) (node (lf 113812943986883) (lf 8412670170690432434248) (lf 113812943986883) (lf 113812943986883)) (node (lf 811059) (lf 7453340366678639755276) (lf 811059) (lf 811059))) (node (node (lf 1252030384766599174) (lf 15033524320) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 1466419) (lf 8043735278220454035508) (lf 1466419) (lf 1466419)) (node (lf 13893198023) (lf 9150611997831264501844) (lf 13893198023) (lf 13893198023)) (node (lf 3162383) (lf 7305676347593705472022) (lf 3162383) (lf 3162383))) (node (node (lf 10805813397) (lf 7084387479601361141788) (lf 10805813397) (lf 10805813397)) (node (lf 34638576050203) (lf 8043699250522946633782) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426865737) (lf 5682272789415183171592) (lf 66526426865737) (lf 66526426865737)) (node (lf 3342681) (lf 8191210137324945391642) (lf 3342681) (lf 3342681)))) (node (node (node (lf 9740205138888510980100) (lf 1116991672695062580) (lf 101166210547750) (lf 9740205138888510980100)) (node (lf 8412526040113556504708) (lf 8412535047308448284716) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5033746499) (lf 9150611983537613340730) (lf 5033746499) (lf 5033746499)) (node (lf 1925227) (lf 7453151215494289850380) (lf 1925227) (lf 1925227))) (node (node (lf 10805715085) (lf 13422362635) (lf 107764488273988) (lf 10805715085)) (node (lf 792728653582860428) (lf 8043600170231632674868) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13490512069) (lf 8855446071655795523656) (lf 13490512069) (lf 13490512069)) (node (lf 16712130743) (lf 7453178241490100633620) (lf 16712130743) (lf 16712130743))) (node (node (lf 12416458903) (lf 16644137080) (lf 12416458903) (lf 12416458903)) (node (lf 12550824083) (lf 8634085131775761973300) (lf 12550824083) (lf 12550824083)) (node (lf 15101173905) (lf 8634103167064992415834) (lf 15101173905) (lf 15101173905)) (node (lf 3162395) (lf 7305793441184017317910) (lf 3162395) (lf 3162395))) (node (node (lf 10805829783) (lf 105563585773596) (lf 10805829783) (lf 10805829783)) (node (lf 1532085) (lf 8412697182392592056374) (lf 1532085) (lf 1532085)) (node (lf 120410684874907) (lf 7305631303900850290696) (lf 120410684874907) (lf 120410684874907)) (node (lf 100064886702087) (lf 738678305724858400) (lf 100064886702087) (lf 100064886702087))))) (node (node (node (node (lf 1335429) (lf 10469212171) (lf 7453340377673756033056) (lf 1335429)) (node (lf 10805829789) (lf 8412670146501176623132) (lf 10805829789) (lf 10805829789)) (node (lf 69823216705591) (lf 8855491097756464660534) (lf 69823216705591) (lf 69823216705591)) (node (lf 14967070927) (lf 765686709349597192) (lf 14967070927) (lf 14967070927))) (node (node (lf 42333143932933) (lf 1053942377423388726) (lf 792726998811541546) (lf 42333143932933)) (node (lf 12416589961) (lf 9371846803936382615596) (lf 12416589961) (lf 12416589961)) (node (lf 97926681115943860034904068) (lf 116561118134336) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 13503521126143666798638) (lf 693631315408535564) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 14161240211) (lf 1008922874092453972) (lf 909831584239665214) (lf 14161240211)) (node (lf 16040452263) (lf 7527136372163099492404) (lf 16040452263) (lf 16040452263)) (node (lf 129207314768067) (lf 9150539935839179931724) (lf 129207314768067) (lf 129207314768067)) (node (lf 140204310388927) (lf 855765298966937620) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 120407194837147) (lf 94568469331996) (lf 120407194837147) (lf 120407194837147)) (node (lf 531454995955236886) (lf 8043618185729653817398) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 1728659) (lf 9372026976508780085344) (lf 1728659) (lf 1728659)) (node (lf 3244331) (lf 6272631660065350516762) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630585349) (lf 1008900883859898412) (lf 765702102512386084) (lf 4630585349)) (node (lf 2886000675) (lf 8634103132980131954716) (lf 2886000675) (lf 2886000675)) (node (lf 140200551866527) (lf 8043681238323460374586) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101313184) (lf 855758701897170952) (lf 15101313184) (lf 15101313184))) (node (node (lf 385031) (lf 12482723851) (lf 909820589123387434) (lf 385031)) (node (lf 90068884532267569981440010) (lf 119858310889516) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7822338331541218279556) (lf 9371972915721065496640) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1974385) (lf 765688908372852748) (lf 1974385) (lf 1974385))) (node (node (lf 117110136283283) (lf 14630838362) (lf 909835983359918150) (lf 117110136283283)) (node (lf 16174686383) (lf 8633977045384704884788) (lf 16174686383) (lf 16174686383)) (node (lf 112713499443340) (lf 8855419056655101018196) (lf 112713499443340) (lf 112713499443340)) (node (lf 3326211) (lf 693636811892932630) (lf 3326211) (lf 3326211))) (node (node (lf 18143888187405) (lf 7084369465202851627036) (lf 18143888187405) (lf 18143888187405)) (node (lf 12416639157) (lf 9371810780636921724982) (lf 12416639157) (lf 12416639157)) (node (lf 14967005335) (lf 5460866824533992112136) (lf 14967005335) (lf 14967005335)) (node (lf 3342661) (lf 7453277323980437848090) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1105927) (lf 981883684142137396) (lf 90166933520420) (lf 1105927)) (node (lf 10773348923200854310916) (lf 7527082324569524437036) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953575585) (lf 9150539925943575281722) (lf 12953575585) (lf 12953575585)) (node (lf 57181383196708) (lf 1071931485487693832) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 1433759) (lf 12886040640) (lf 909823887658270768) (lf 1433759)) (node (lf 26391299309604) (lf 136350985551916) (lf 26391299309604) (lf 26391299309604)) (node (lf 927851487757353094) (lf 9150539933640156676168) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2023635) (lf 909804096448970764) (lf 2023635) (lf 2023635))) (node (node (lf 12282159251) (lf 1144037459983581280) (lf 12282159251) (lf 12282159251)) (node (lf 3557187603) (lf 8855392017465150701620) (lf 3557187603) (lf 3557187603)) (node (lf 16040714439) (lf 136353669906516) (lf 16040714439) (lf 16040714439)) (node (lf 3293455) (lf 7453277321781414592534) (lf 3293455) (lf 3293455))) (node (node (lf 1302559) (lf 8264979100320919928860) (lf 1302559) (lf 1302559)) (node (lf 34088820228122) (lf 8633995060882726027318) (lf 34088820228122) (lf 34088820228122)) (node (lf 1549304248956297288) (lf 7453160220494521352200) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3277151) (lf 882790196339834906) (lf 3277151) (lf 3277151)))) (node (node (node (lf 13490004101) (lf 837769595577647158) (lf 7231979452087373643814) (lf 13490004101)) (node (lf 1324083581831888902) (lf 9371765739143089799212) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 15235326147) (lf 139650460008506) (lf 15235326147) (lf 15235326147)) (node (lf 60480320782378) (lf 8781316788803793485836) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 11879587985) (lf 1117002667811340360) (lf 111063023157322) (lf 11879587985)) (node (lf 4228259887) (lf 8633895980591412068404) (lf 4228259887) (lf 4228259887)) (node (lf 110514207752328) (lf 8634103157169387765832) (lf 110514207752328) (lf 110514207752328)) (node (lf 2039929) (lf 7453205263087864905748) (lf 2039929) (lf 2039929))) (node (node (lf 12416360585) (lf 1080992560946429963) (lf 12416360585) (lf 12416360585)) (node (lf 3557179428) (lf 125356405981236) (lf 3557179428) (lf 3557179428)) (node (lf 16174882961) (lf 131956025983066) (lf 16174882961) (lf 16174882961)) (node (lf 3293467) (lf 891795195497594902) (lf 3293467) (lf 3293467))) (node (node (lf 12819095707) (lf 7822320292945868685340) (lf 12819095707) (lf 12819095707)) (node (lf 1581229) (lf 9150566945342316298294) (lf 1581229) (lf 1581229)) (node (lf 120410617757850) (lf 828752500516749320) (lf 120410617757850) (lf 120410617757850)) (node (lf 774704907143184412) (lf 747685504979615776) (lf 774704907143184412) (lf 774704907143184412)))))))
set_option maxRecDepth 524288 in
private def p38672 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e8c3f887f50fc21cd43a287590eaa005c03b80c7014e1234265910f22ea445a930cfb11f7e3a6c7dc80650612022416c9260a5cb49b415f52e39c3a03c48fa52e18c5a4b7e2cd85fea5bb1a94395526da4da1df23dac08b00ca0c241cb8f5f1bbe3d6474380f107ae08fc01c82bf0f3e1fc43a280728f6748a43f087b4884f0c240f583d723ca109c3c987f10f654b6e83a92d9872e3d9a3bbc7f30eed467e8f282b5233d1e5e04480ed05ba010c051427f8fe21e4c13f473b802e1cec3cb52d7820e054a96ac1f701c94b4e01984c4a5a3057c090524fa49e0afa8b6c09522d94b3e032827e8ebb1d74063528980ca4a22966c1030aa20392965c1032593154c07252c7937a10544eb427d847609f2962c33d01c94b0e19f80e4a583114c10952bf872e479295ec7c10e814aee0038072a437486c06352b98606479295bc7c30f9f1fd43e752b5812a0c3c0724525812e14923abc061018e1d5c3f9874100ee001c8f4434b86960392294c0970a514ace036831101c948660f5808b24314ac622989eaa55f0e5c8fa521982160e5c90c52ad857e00440ca52ab8072029a954d2470f3d4a9e1d782a88f8b03c42a187c4a54b03c42a487c48ec31d8406352a38f3e1fc43b792a180c2055294ac0cd01a64a5294fc40d04251f1627680610f894a7616b833087b30f6436d529b8eae031a8f4d1e904fd056e3cb87e10ee6056a948c061252147de8fb879ea533491c3d452978e821fcc3b58154a52b14f4058529380c201ea948c03d00e54a3e07782fd23e94a36030803f09e601d2945c453066947d603092290fc21e5c13e8011000e47d2914c0610e921dcc914521ba4360a02944c10b03d202341eb8397032a49e4943d21f0ef5480e00b80c724061cca942c7e10f454a0e10183b48f7b1fc43de47cb8f6e1f2a940c759018d49fe9248212a4fb018407480a300ea49ee9238750a4f3042c0a942b987ae0ae293bc313089549d66ba850b1a5149ce04682b8a4e3103c22a526fa43e1e12936c7eb0f4149ae05192698f461f843aa5267812203e417892388e771f8439d5265a43e1e7a3afc75f018d498e1ad8380a33b1e6c8ce8330a4c308fc91ad23523c9497e0ff844ea4bb0d8420f83dca3c303dc8f047658eca1fd43a1525b86b60f7292cc55501c9495e19182a8a4ab03d4398525386b60dfa928c2bb249f031c901879ca49b1fcc3cd524b8fe21e4a924c785248f1fc43a2523d80ca48f2922c62f043148660319218a4870f2422347378e6e1dbc0ad52418f3a4894199523f8d8236ca91ec03b00e51d3e3fa874ea47703ec91cc055015d48de0468065047e48ac91ac2bb0f2248ce3fa879ca437486c3c9523180ca48aa39ec1e10376031c05287570fe61d32398c091009a02ba267c78f0f2e1cc439e87410f92133a3adc75b018d1f1606387570eb61cc439b87410f8a133e2678076a45f1fc43e2522d8f2e1f843e4522b847e09fa914c073000a054a913c74f244b1fd43d35223812e48862a780e4a43b48740635219a432031a90fc7f10edd48763b7921b8fe21d6a90cc75d2332054a3d6c73d0f59133e00484cea3c302440ea91e0a42f1fcc3b551fb80c647ea90ac063007a03bc909c07323c7031c8f18740a4231fac3be520f89ee13028cfd19f066148360f48152a4170c741dc52098fe61e3a903c7f50ef11f063f987c0a40b031c3ad87370f8a1332901c7f50eb14806232844aa3ff1e0410a51fd8426031c8f187808363024c0d851fb821647e6063875b23ef1cdc3b781548ee31dc43f58794a3eb054c03991f38ed61fcc3a051f18f0647be3fa8764a3cf02548f35191812e46428f6c73d0f2d47ae321867aa3d31e5c063873d0ebd479e18c82ce836b024c0da51e5847e09f20dac1170369478e3f98756a3c3014c05751df819a033c22751dd8dda1c628edc093036911263768704888f112406f8446a3b31bf41e2816706e20eda8ebc6730e05475625585b4a3a7092c12686e8a3a3021415451cf8102062a8e6c1670771472e0c981c0a3931bb438d51c7820208da8e2c6f70e15470e8c98034a38316442f551bf8de21c6a8dec593237705142db51b982a206128dbc123070146d61088456a3671bcc39351b186a60d0407251af805e00c432751ad84a20c6c166458d86320b2a2c1c58301a216328d5c6f1082a0e6a8d4c01d006212fa8d3c24305d60b2a8bdc48122f5469604b8557090214a28d1cd2918a334c43368d32989f313c629866d18a14686199919f8f1e46763f987a48f5f1fcc3d744df80de137a8cdc7c723331fac3b8519783f61be4316519581ae037401a5193848a091c37445c98b9201bc2ab84dea3231564294518f8dea1c2a8c6c56101c9462e36e86e30b951f663f987d8a313032c06c8236a30f2a441fc8c38a30b18f42a9858aa307037c11b518188d645fe07f8354a2fb0c5435d517b812e155c29045cf8b9e1b7c2e4517984de19aa8bbd1750b9109d604b847b04e945d62a8806f09ee11e426f517383f618f42a9862ca2e301a42a884fb09bd09d629b854f0a4109a613a8269006945be28585e8a2db0c6c167516b84920b2a8b4c50b0cfd459e28585eea2cb15a42be80e4a2c7047c0d751618dde1c1a8afc5970b3200d28aec70722b71b4c1bf515986561b228abc361081a0f6a8aac249062e0a2a8a9c32b05bd) (ReplayFast.packedGroup 6 0x42c031920ca33b078491d518580ae4a528b5c6f50e1d458e04a91ac8b1b02542c65155812a469a869c1012309148604b8520816f024405b40b3812202ca291c0970a45149e04b8526851701b414542d3812a0b4a165c09505950b3604a82cc859f025416747a3812a45aa168c09505a102c604880b0815f024405740b5812202d23cdc09322c506be04981ae835b024c0d641b3812606ca34cc06d22a9056e190925880ef01dc0ad908121a61a6480f90ad0f3638f43c78f1d02e643aa3ced19d05751e3e07982fd00ca48f43a087f30f1e48aa3cdc17921d51a660bb90ea82b701dc34c879b0f460bfc93c815b1f623a6c7dc8f9901120b6411f879c82b707ac0ad8065253a387475e900501e200e422981bb00e749fc039415b81160bfc8328e111ffa3ad41eb80f1037600e416c815aa4f348d40b782ff011a49e477b8fb11bda3a6c11f82d905761d163cf87f10e8a49aa93cc08d02de0bfc0f583d7255a08fc15f879f0fe205dc93c52bb9ba206f46e452ad811a3ad478482d9021206f415e926d03291e6e03b879b0f473efc835909d011607ac1eb8309047e0afc3d187e10efe432c0bb900b247605cc788523b811604240dc81948f371a6403b879b1f72419470e81eb246a4014229923b1e1a05cc85252a38c9600d294bc53d0b0d48ee07881b924fe48f291ac17721491e6e34c8077246a48ec94e8ded1f321e6c77b81731f8d48ee17f8e111f623ff407881eb07ae114c94b8f0902e641d23cdc45303ca03c411f808d05fe024491e87410e8a1fcc3f8879b0f0a0aec10982d505ae06dc91d8fa8a53b0bfc3dac08d047e1ed294bc1b90ef2084a91ac08d05fe1a6403b9235047e05dc0b792790fe21e7c15f83d71f8d49e63a28e331e3249ae078923ca46b01dc0bb90748e6303dc04882f5015d1a6603b869902f2432a34cc0770d321cc40bc90a484ff019413f879e8e630bfc046823f02ea1cc491a8e9b1f320b643cec2bb0f3a1fd43d391e4a46b08fc17f81791d96404c07682d9037648d2922d245037606e473b52459d4e06f477f5239853a3aaa91ac08d07ae0afc3d187e10eaa1df400280a2a3cb0bfc8f247318e6205e47e34731847e023417f83d7057e1cc43be810902f247d60b88f188e6303d40db873105aa05e48fa5225a02606e478c51f58f3a1fd43d382ff20264796079845306611df604681eb07ae4b940ca4699a0ca3ec40ba8ffd08a603cc1eb82ff0d3241d23bcc08d0f0e1e0c3f587f50f421de49564699811a0a7481d823d05ae467415f44cba44a1e720add26b057901de03b815b2102434c8568f7121d63f4c08581e90116132c16b829d209d132e11f82fd00ca1a6213ed04f053a43aa0adc15b1f7e41ac84e8f5f011607ac1eb810b00ca0c2411f839725cd056e17f827d0996056c17f808d047e1df479e87b587ae0afc3d8c79f0f271fc43c992308efb0e5c11f808d00ca0bfc3be8e9b05b248d23bec397047e023403282ff07ae4b8a265c2ff20ca3ec47a88eb5011a07ac1eb810b05b20af43d187e10efe06540dd81bd1ffa05ec784427d85fe132c3be815b9f723d640f58397214a042c032815b00ca0a7413e903c8efb0bfc3be8f3d072e08fc046806523ca1e4c3f8879f05760b5c7d4829d1f8d1df611f808d00ca0bfc1eb82bf0f3e1e743f887f50f261e9c3be80f3257e3d9c0c08f448efb019417f91e525b60e5c0c0829d1e8a3d24229929c8edf07ac032839724f1132e2658fb08ed7042c3acc06323ed132e7a8810b00c607ac83283d701ea0bfc26581b70f69132e7a8810b00c607ac1eb808d05fe06543bd877d0fe21fac3b787a124f20afc96d823d00f70a7481d4077899601dc84090d31fa642b471e8f7105fa1ec488b8f1d00a607a411f808b05fa01940db81d5203e031c07d807a818f042c0f487410fe61dac950407b81e201ec27091f505761e743fa87590f061e9c06382150666150431786bf0b1547d60788073007e443c04882d50a7a02ca88bc10b1f1707a40788065252e48f23d8d23701220b5416b923b209d1a668fb82ba80ef132c03b906b20ca38447d88f51011a0f5c0f5810b0d3206540db92a305fe03ec3d847b5a3ee1ec60468091057e0af411e82d5247240ea34cc0f100c20f5c04682ff0ef61df43f887eb0e8a1e8434c473780c201ca34cd2bb057d01de265809100ca0c2439b92db072e3cf47af8ddf1eb2022c0f580f107ae08fc15f879f0f3a1e8c3f887f50fc21d143ac87830f4e1ec43bf80c70a821ed42f180771f123e2c7a284532516108c19886bf0d321c4c16a82d71f1a3d2435d8055019e037c057862d036e49127c5c0f102fa48f4776407781e2031c2a48f7d22ea3de401f807709e63e2a3dac0f10116066c00280728e6f0c2488b8ded1f7e3cf407881ef23e9132e265873725b61ed483590651c223ec475a82ff011a0f5c078803905b20af43d187e10eaa028c0dd81bd1ffa49860be8f088f6b0e5c3da8f3c8e6f132c93084cb011607ac88b906b20ca38447a88eb505fe0f5c030810b05b21cdc15e511783d6022c0328309222e42747af83d7047e042c973c2bf0e6f1cdc3cf511786120194045911707ae08fc971c2bf0f3e1fc43c991e4a22f0c240f592e31eb1132e84090d31fa642b471e8f711dae019417e808b047e03c40f4810b00720b6415d879f0f3a)) (q (ReplayFast.packedGroup 6 0x424936927907aa380c02a931f05760b5405780b30a7a391420084050092445c99993370eb54cce96b82fb047e374408481e1037249b41ea84471c8a0124046806501e64c7c15d92790a824ccc729854d0a92395c725832100de03941018ddf266a08543c293378ece4c5a99ac605250f05549438196a66739146e887231ca216f42d48ca106561b346b1531f83c21e7c3d09233243e48443c39281032e0854109860508a2394c22387231cae152c0aa8e4b0b82377a829c1e1047e0bec0268179263e0aec16a82d7015e02cc0db829d1e063d2482b81090a7a414c02485a9026a4cc69508762a63f0bec3d852d787260e9c9818dde8f4f1e9c22251178d1e191432682768f3b01ec11f808d00ee102c3ce80f1263e445c96b532f82fa3b2a993c73700723b2a97ac23f24124934954c283057e0e4c1ea8444a22f4c7c3ce80f100f608fc17d911702fa3b2c16c803925e9445e98f879d00f64aa40bb8f2705b239dc88b8e869e4f08fc17d82bb0f3e491c79352a9847e0bec7658f1905b249ac95482baa63f4c7c3ce807b264e404c98d8ff500aa03c417d81731e8a07a4085932b05aa03ec0b98f450166042c0f4853d204a00fc955532da54a4a4a995c23f25d149b60ca926d057d4ca61ea8194a64f4c7c3ce931b1fea015403d823f05f63bfc084926b00761d043a1924d23de0aec15f82d5262e06dc992c0fb015d4c7e3ce931f00f54c8e8c98276a64311e426f531f8e624c7a793c0f124d64a4c98e8f2d09d645d4793531fa636412c98d817d02ee3c0c88b8f48a63b03c49358737007e3c8a98dc0f105f60b5c97b4745847e0bec3a282d71e060424935803b0e821d0c92691ef26330afc98bd25302651d16078823f05f64bdc15d87451e054c2e22384450df21e9e19087248f3b1e7407687a71d4e4c2c6e4530d88e61332985c0ed03023b2a3d3c79d017201ec3d38df9261608fc17d82d705761e7c809921f02fe05e477f930d1e891e9e3d3873105494c563508e568f4f1cc43d353138df21c92986c10902a91e9e0c082a28f3b01ec11f808d00ee102c3d3879d25af3a9c16c92d68f3b08fc17d879d1b920b6415d879f250a487c3aa930d02de377c987c1e902160552986cdc925764c346e8479d88161e7414e8ecb05b208fc04692d68f3b102c11f8457011a4b943ce82d91d554c3602080a28f4f1e9c986930f1bf14c460ed9254a61f05fc809530d82f605f471947a780f61e9c9868df8a4830bec92082baa61b49e4985cff5053a404a93cc2d70fd509fe13f82ba8f4f01ec3d392791c654c1e2d48d62a4f3374407b930705aa0b5c93c8e02a6131a346505307821208fc17d82bb0f3e487c0bb8ddf260b07a40aa53018e460c8422647a7a6021e9a930c06924c14c0e8d68771234d4c0616a81d924a91e9e03b807b047e0bec15d92330f4e0ccc0c0806901ee07e40489261a2061b040ad9104818f0f54228844480f749847fe80f300f638440638eb505b206ec01c92f18146420c3a840c7818e41d294bd2472525420e9238736818f4bc478481731ea2014c079929705aa031c39b803f21064bfe07d853d01654bf623c84c2a52f018407981e105f6023497e8007007e0aec841879f2466491c3d3928125260ccc2a084e10d7e03ec94b52fd81e64bee085873725f31d0490b87f0a5ef08f401e92f585764bce9548736a5e3018407981e105f602340dc810900761cdc3a087430e8e1ddc3f391ef0f0e065c09a82150b224bbe30285e880f7498403d52ed808608f4975c0a324d20aea03dcffd20ea07840bc8f51021601ec17d82d7047a4ba63ac82baa5cf487c0aa52e5811a0b5c11e879ca5c70e4c1d391a71ea14b5e22b879ca59b11fc23e86e8a53b1cdc8f991a6a4c341d494e8e1101e249840bb92ad1ea14afe222844706424ae637c86170e494ab601d810903d24aae39b92a58e824a8690b8154a53b060483a529b84ba4a563c6879ea51f06f41dd528b8202161293fc7952332054a398c05503b21cc293ec6fd077949e602a81d9015d0eee084877c87670ecc37083baa45b48b4266523d82fa41d28fbc1f123ed467e032919ea47707b48fd479d85f61e728f4c06523d1486e032921a8e7b03ac39e47c5811e1f1291bc2fd2549133e03384cea42b078c90a477d860a1df2213c065084d0ae604682b8a4570bfc945521986124862906c08924f91fd60f192d68fe701bc96647f183c64a823f7c1e3251d1fb604492aa8fd70c0c91b407980c201e203ac06100e906560458194814f022405340ab811202aa15dc08d0575065e04581968337022c0cd44d180ce1342051c0890145144e0478512899b019c26644d580ce1352269c06709a50666045819885070194141428180ca0a020aac06302a9055e031815682b3018c0ac415380c6054a288c08f0a21029604480a48153022405442bf811a0afa15ec08d05791cd63f887348fcb1fc43f247d38fe21f4a3c6c7f10f191d9e3f887668fcf1fcc94d472f8fe61cba3f1c7f30fcd1f363f987cc8f6f1edc3f747e18f6e1f8a3ebc7b70fad1efe3db87be8fbf1f843f647d58fd61f7a3ddc7eb0fa91e1e3f587868e671fd4399478b8fea1eea39fc7f50f15005e39f80168e731ce400b47358e6a005a399c733002d1cbe397801680e703bc030807288430f5c0f58305084146b603292b8a34f) (q (ReplayFast.packedGroup 6 0xe403b873703763ff407f81bd1e1206dc84081eb07ae0c14074806101161d043bb924d0f5e1f9c15f82bd00220b540cd85e320a610841aa86cb212a153484881fb212718f411b442188a211b4210816f25b5414e2a08315212a1534848863d22e6465c3934f5180ee03e4048807b1c223ec483290531ffa03bc849918d21020c4c7a8803d007640ec78481db24cd3d4607781e100c2022c39b8741248e485c930926f1ea149e61038444a4c301ac10180e50a821d6c183815b212946368c687410e6e0014003877ca31b0f5c1828777249a432c00882bea12703e40db81b91e12014c835c2f3015d414e83a906b012201ec70890651f6201dc82981d51e12042401d918d0e8201e4930877d21020c4c0fc87f3210e13b48495261847a0a6481d518d9f6204242369065242e1ddc8659081062607e40bb92e31ea211140f49328a1970f5c0f58194a0d706dc83a905380ee3ec403d8e1124ce40ec01e81771ea207a408592a5212613d4847407b80f641d2821c313040e4b2a3b5c2070ed5097e11e82bb252a097a805c59323a93efe35380e480f70a7c03bc07700f6432a0adc20300d6056a7afc39323593c0e3a7878280f701dc03d90a48f3b4b342614073807206ec039478f85fa1b0434f476b864246323a2c6450d1d09fe3b3875080f701dc7e3807b047e0bf413f82d905764a143aa87a10f0e03b4046806500ee1e740f081bb268a08543af8f030152011431785410a5643d471980fd09fa161213fc0771f8e01dc765879d00f601dc13f8e330e8a03ec98d904b00a60bd499947458f1e3c6213fc0770ed61d143b5807b0f3a09fc16a93108ed703d403b92608e8b05c47b3427f83c20bf411f876b057501de3a2807720d63efc84e8ec320a6402c0f080eb2086389c01c827f1e2205cc9558f5ea4731ddc0cb50439d8641ac1818fbf201606ec07590d7053a410a86bc2db25d9414e84e8fbf1d860604713827f02fa3c42781c03901d24baa13fc1bd021200e4074823f06061cdc3a08743249a47bc15d82bf05b64c5a03bc74500ee01ec86b8f031f7208fc17e8e9b05b209fa781cf0324723af401c81bb03c203cc20580730e6e1d043a1877723de414c78681731eb2042c3f791570329414e0849052a4730bf411f923900724d1291cc78f1cee05cc76f80f31d0e042c97c8ee29e0703cc7818ebd1c3a06ec14e9239008640f291cc2fd053a40f411d82dd01461d4492592ce9e0703cc105923924f23c0c6e48ddf008205cc6e85239847e03cc10582fd00ca49e49a48f0382fe0bf492293472472010414e8f02a693042c0f0808b01e6372416c81bb057649b41ea8f26a68f0b5c97680471ced49e611f82fd268a372493c9238a68b03cc0dd82d925d5435e03d82fd0e8a435c7dc8e9b1f3208fc16c80ed05761e7c92381811bda438601c8736a1af1d143ce8ebd200a060470e80ed21ae05dc7ac50d780721cdc858c741242e4c3a03dcfb100f641923a2d0b10e8a41ac84e8e2721c2402c077830321ae4d0e99e8736a557042c95550d781f600dc01f90d70a7a02cc99bc2d50fd5438684e817d1e2200ec870531f82aa4c768cc8738a1c34c7487052a5a54a01e298ec303263a4cf403c531d89ea437a7bcc5510b091d1685880770e8a41947dc8e1d1ef23c340b98f5903d2042c86181731eb203c4952929309ea42fa862d2a525213de67dc840b021200ec7bc9005037249ac3a087430eee47bc829d19d02663e2e1ad83da9ef33ee408481771f163d62793c79f263e487c1c991a68e8b03ec9a1823f05f642c403b840b1e4e03cc3a28ded218a3bdc02981731e7a1fbc0f183951ef20b54059853d1fb600fc39b8741249a0f7415f474581f63c9c9a19053263a1d127bcc0f301f608fc03282fb011a0aec920879f24661afc923921f25021cdc9498541000a00fc27085870a7a1fc47bc531d80a603ec99b87ea8e8b1d1402a80fb05f61fac16a80b30a7a4c7499ec741241248c297cc4f525f24a4a995c479097d4c6601984c0a4df042c3f84f27a68608fc17d90b10f3a37b47cc931b02fa05dc7d48ef71e7a3c9c02a803b24d6041c16a87410e8602bc92691ef036e4c62862c23f05f649ac3a09209249a0a0c15f90c186c20f723a2d31b0e8a06e478150b1a16241ac84e90e11f7e05fc78881090302402c0dc81791ebe437c0f0804d01ea430416a80b30a5614f486b84ef009216a414e813520861da432b87bf093d4306181932aa163013407a8069012201dc99e90651f72060480281e101e605fc0bc8f0d217e3d640dc8109053a40f411d8047218649bc86082070aa6039419090c505fa468496782d50f2202cc8f7853d026a16a4858526f8c6208549378154a3430bf436091a1259d4cfe3cc87cb09a14cf617d9343047e4cf40c08f9902fe05e477b933f1e7a041c15d81e30eb14d0e03d8fb0a6831f9c8ff533f85ae0a747d4533d80e2414a983c3210d754986026879d01e6078403d823f05f6023403b87eb05aa0b5c05784052096445c8f487eb009a0b54059853d0122150487f80690416061c10180e506421b342de8f1921ea4984983533b8b5204d2829c0fb20a54ce61e7844ca0a701dc03d879d20a607840bf81731bbe042c0299337047e0bec974533785aa4cce0ed80aea0a703ec04880f303c208fc03282fb011a414c6e892d70372) (ReplayFast.packedGroup 6 0x3aae3d881df06260c0c23092f50e824a4482d92928f633c8c75587b108160c8c765901308aa01ca755cf230f620c4c181846503f23a1e97a8741264d1ec611f83030f620afc1ea831308c23e2490c8299047e0c0c3d882bb1d0e02340328eab0e821d1c3f392f50f0e081c7fa91011e92412c82c4e87807a0b6c74392fb1d4d3aae948873700723aaa90ccf8908c20c4c18181f925ea111414c874107264a449818f48a3ff01ac10180e49e473c8c8fec741241247de1819230a097085408593349e474a4439b9293006e00fc01d905b01f2412c93382f10166076c29e8f22a0b70a6482d84f520ad4206398904a84c30434840807700f6098474d8303047e1ec47edc2bb05b63ea414c8fc684c33f4c13081e51f323f6c3a092910e6e3ea401d926703aa3bda7edc303047e482492691ad083a0afa130cfd323ee3e647e38303047e09847ed87410e8e48249268787235a4a7c15f4fdba5220a647d4426181f20c0c11f81b724ce3ea497b929105aa1d0c05a80af0e7e1e2c295805300ae3bdc7ed8feb007a195c2798261025e127a8fbcfc71fa60c0c95781771e7947d637c86170e51465e03a918da4f60292880ceab03763fd2827d04f1d95435e743928f1dd9425601c93428f630c0c3d8508180ee01ec086908121d6420419c8303267a4a42840c3030f6941ae1eb90658f620afa827d28f1e310ce614c904e821b01ec03b810d067206627f6c6af0e493e362a686cb1fd90ce608183389c970c4c98183931c6611842224339860608fc19c8e4b1e4f377c7198e5782e63e246e883d5057e1e84908919d02ee37e2725ce330606392c6e48e531bf206ec86b82991c05394e210817d2575392e230810b03d20c4c181823f011a01947258df91f1a49b41ea8f2705760b541aa92d7088a081c729923b0a9a1b2c72b4f8d88c2392c08581e9060608fc70882d525d1392e0f4831303f210840db877903f20244189854101ca006483543399c960ce2772d21723fd392e7258303053e3e347724ffd8c8a198a7c6c1bb2025392e14f81751c953b9686b829b2095392e1818ee121ae10847254ee1837a05ec78c433986723b947704f8984060c4c23083a708893b9619c8ee521013d46352868c9dcb01a40488ee503c207b482190309dcb01a41018313012203942a0845d0ef13b8684080911bda01a41898303047e02340328ee51dc23d147a88f890eb61d7c3ae924b250a1f7c3c391ad057e0aec109839307aa0b54228844706aa1c4c35f86cb0d423e327c4c2071f120384189854d1f1a1b2c35d843505e60d52770c29f012237b40348313060608fc046806520263d440708207220248ec770854d0576441416a86cb06aa10d435d4f518606023403280e50a821de422891fc9dc3042c8fb4ded83c207a47a2433982ea0ce23bec3fb08951de6181823f011a01943ad875f24964a149544339867206dc7fe842183f211941898303047e07a4085926d07aa11141c99302867307e418981811ece0c0c11f806503d23b2c034808d0122495407282d50a824942086c077020601dc0868199833237b213ec0650fea1dcc8f691ac83330a7c7e3410d80f60c0c11f808d00ca01dc19c827d1dc210847a88e3d1bf20f5c3be8779057e043410a87a12466484494092ef03313d4618190d705360a7c8254e4b85363d22210c099060608fc0dd92451bf2407c1eb82bf0f3e487c3b781711e8909f611f860504fa38f494792891ea109f618190d7084209f2302c099060608fc3028e3d25760f5c15f879f243e1dbc0b78dde8c0b4194210c303047e0f5c15f879f249605d414f92db23590ce603d8303047e023403280770672108477090951c7a37246fc83d7251202443bc82bf1bbe08543d0923300d6484494081990a82181472982050b82039472583150a96395a84ac07b00ee419411f877d251204247fe829f23e93ff614f8f6688430ce403d823f084238f43be928902123d466ef816f1ba1108619c807b08423b5c9448f5088430ce403d8077053e10840ea8f09a1d608fc3be81091e310ce603b807b06723c247fe9081853e3b2a832c29f21d53ff60db925505aa013405892670a7a0c0c14f904b220643d432b804b04bd0ce619c81b700f60c0c11f808d00ca108471e8dc907ae07ac04882bf0f3e48cc90f92810ede15046ef8fb180d64b52210c07b060608fc03b84211dae0f5c15f879f243e1dbc7a8c1751d0d1086181823f24aa0b5415d879f243e05d414f90eb0ede3d9a19cc1b700f601dc19c84211e133724772c2f31c211086181823f08423b5c92283d7057e1e7c90f876f02e23a1a210c1b708413b860f581e1203d3ad690f876e9c2306dc92a80af1bf2014c0dc8dd0867301dc18a80df060608fc0468065067208dc31e8e111c7a395c72983d703d615349274e1180ee0c5406f82370c7a05d42108ed71dca3b84743854d2431108619b925486730ce42368ecb24aa38ca03dc0771f62419403d8e111ea23ad421083131e1242047fe8103060e425407480390e6e1d0c3a780a305aa45ce3658354a12314ac052508188c241d27fec07720ca01ec7a88eb51f623ff4708503b81d243827fecf0901d2435c81d829920e93c260dd81bd1ffa48f4784442180f638447a88eb501d241947d8908108424632829c0e30b0910867d8906500f638447a88eb501d2)))) (q (q (ReplayFast.packedGroup 6 0x1c941908f090a3a145435b4f0987be255430986df0e4a1a4c3fe8087011e02342fe8f090cfe25aa784c6df0e5207fc39283210d5e15dc0724eff8116023c76585ed0bde249c301858f0df2171c8ba85b4917f102c22b43df87be23747848eff117d3d0632286649e13022c04683e11e120d6c40f8f3d880a21b21efc08b011a0f7c45f83fd1e3a21b21efc3df12823c9e37c842b0c421ca21efc3df103e022c04785ef0116023436c83e11e1222fc1fa88dc87bf1be4045808f0bda180c394840b07bd3c8e1fd88be87bf022c04683fb07be22fa78ec35b07c13c6612182cc9e1b023c0468ed69e13022c0448ef69dff022c04483fb103e3bde10881c29ddb154c770c58101c93b5e32186809d9716442f74eb586320fc492f4eab80ca1f2491791ed0eb600349674ea7811e151c3f34e9b80ae02c272bce9b03d2395a74dce9b1e7207c47eb4e9b83de07ac0f98f409d0f04048494e5783da07ac7ba4e538e9e1f0a725c1fb02024b22722c1bf014538f601f80f109e601d270ec4cd1c234af403a4df989ce13ac86c4ddf809a02c26e8c3150d96155435b4dc98c3e1fa62cd85f88f6b07f408b81ac8f3717cc3cd47b181a24c1a3c9c6f90e4d1e360518f0304291dbe3749193006a191c13b475983de0e5c0a944838b36183c2fc4421822207d40e481ac876306b40d8811f0bf10ce616b823d248109861fd80ae83331934951410d8df61c9203dc48509061ba203bc07700f6043405d819904c2387407780e9200a3af419c8fb9076240f414c90a487633c3401d809104760ec418981f90fe642dc86184ed1bda01e21d8c23b215a09f491a8f5884fb0e5c3b787710505098603b82610333043405c80bb00f601dc0cc80ef01d209f47cc8e9b07620ce477b43b1812200ec1d8831308ca07e43f992f51fc21d0403c84ed1fd50ec67e983ab1e7a05dc7e343ab872e041c93f91ac84fb04340cc80e901de02ec03d807704fa3a9c9978e7707563b5c0fc8465062600ec97a874100f23b8c27a8ede875708fc1eb82bf0f3e487c3b790d702ee413a13ec10d033203bc05c80bb00f601dc13e83b10672404c0b982991e8a3fd4085803d03b60eaa1d8c27d021a0664077807b047e02ec03b8339203e0f5c15f879f243e1dbc7a2817320250ce617991e084fb04340cc807b00ee09f407780b901760ce477f90130076042411f9033075606dc93683d51f123d1495087410ec601e409a84e109e613b42d290252052015c29e932a87570c4c2309033075601e495287411e8a080c97a43ab812213cc2769025205246143f9433981760ce478c831303f202443f980bb08ca4bd43a0803b00f21384084876300e208fc05c878d036e108493681351ece0f5487c85a5088a139c1d883ab0eb243d23c6c1f908ca0c4c04880e7046e06248ff856505e602d23acc0570a7a0eee96684be867307e42328313047e0f2422283d520c909f6086819901de01ec11f80bb04fa41ac80f427d821a066405d807b00ee09f43da90ea84fb05dc05d827d021200ec3da8f71067202e489083bb00ae443c27992a48777076405d80e7015e02c416a853d04be195c88743958aa2137a13ecf1d0f623bb20ccc0770332043403d8077077609f41ca87591b9203ac6fc8e3302e6394c6ef4759853e05ec3ac46058b2616d21cac27d0c0a38cc029812302e6377c0be810b0626118414c8e03047e02e405d80e725ae4c0c1ca878d24da0f543c9478d836e384405882d50a7a0aec722879f00961e34791460585e64c4213ec23f017609f430292bb1b9203ac6fc84211e4d181614f86050eb33b2c07590128c0b0a7c0ba8ecb1dc210847b3427d817202ec3028dd10eb23e3471980bb01721d646fc8109047e49b41ea831308c2395c6ef827d07261e4e223871325ce02f405d80e70f3e1fa415d82d506aa1afc36593148eb338cc0fc810902ee377c11f8e4b07aa1d6415f460581ce181414f809106261e4c8ff9337009a0c4c059856708ba0d523c9c0bd017202ec07392251ece0c4c11f810b260649b41c983d50f261e7c3f482bb05aa117422383550e261afc36586a1220918160ec82f324a90eee1dd807b021a02ec03b86051c6605cc7434605853e43ac11f80bb07ae0afc3cf924b235a05c496c43bb80f601dc08680bb0c0a3c2403d823f00ee043405d8605053e38f41dd8dd09d0f08fc71e8ddf07ae1dbc93282be8c0b3aac9128eab1c6606dc3028175047e3a1c765925505aa0aec3cf90eb1d6a3d9a755ceab053e3e366e881b91bf13aae0bb829f1d0f38f46ef87b1872e4c0a086c077021a1ec47438eab21493d2635587249d573ee47558f0d02e63d6408581e90532431481e4f23836e02bc16a838104b93aae01d87370e821ddc7dc92ad1eb205dc7c4900507aa4672743c10d214a043403d87b100ee42b41848299207a08ec9488ded8e82482496747b1821a01dc70e8261853e4292086c07b00ee043413087b11bda3a6c01c8303047e1cdc3a0924d1fb537b63d88fc701f20c4c181846105323ea49488ded0e82077c97a4ded86260c0c046806525ee4a4416a874106aa1f9c97a8f8d040e3fa23d8c7b103c20c0c6f68e87212a3a9a743cded1d561ec40ef8313060611947434ded9d561ec47919081012207b40f08ded206201ac8214f2383c2077c189830325221d0497a84652025) (ReplayFast.packedGroup 6 0xff41c0880083230d84851819107022152956d2631099235685192e302de05cc0918f9908222354402888f1106064c2c881c10bd60844301863f112923560a883610dde235446cd24510112356851819111aa164495688d90b594b8e0b781731f32224c40a819111ad4b6e30385eaa4f73f5481081bb1db1428e04b809325bd403e40985d520251fb601c807524f61fb27ccc41102a2403c7cc90a301a603542008444a5b30d841c052d79236175449d52d5925a17544ac50a38802428a95dc88f0baa225246cc8d50baa2362851d013237a428c95288d50baa236411692ada3ea18fc47392ab8c064aa620f91c8a54b1bbc1b09245881a0e72851d1bd1106223c2ea8895045a47d431f88ab0c06412620791c8a02f405c2ea88d5081a223a80bc8d9081a2252809c09501263f2485383d721d93e66069900f082203542038401080a11147cc500f8122024c0bb817303b93e6604b80910036025438888a711ca211c20690a31d920ad416d8983222e412277dc40d08ad21fe349868c882310444038efb0286214443f8f1786b246da77dc411100e46f445b887f0122024c0ee8177045a22ec38888c91de317548b04ea18b2216b2745c6170c7d379604880931f923b340dd90149167024404992a288231044750916b119221fc6f283fd10a20d648db809101264a8c0c680851162175c4594de588223a848b588c90122024c11a816f11764a8c2ea88b3a00a22da208c41107a62322208c3cb10a221fc1ac81510dde0f3c208839c8ff33bd40df8e968a0706e40dd8e70882706f47544411915e034c06a8445005221fc20a88cd23ea22ec10886f90826104475083d311921bbc0b9817902ee1fe404b8091010e00ac049837910a20d6477d8e8b1f363e647788de50bb2175402080e9116201e445b8741103e3d6425587e71172140c4594efb812e02449228efb1cca04bc45b881f0b2622e437485e70c821b6a77dc1bd07013a86750916b11913a86457887f01a6035422280970122024c77d92a503223a842cd8601082a18844664efb836e22bc43f80d301aa11140648091012605bc11b91f5119a10547e18ec9037a3c5a0c8c091254a3a84206819111713a8676481bb201d064695281910ff2025c04880870822105446691f5117608447509013037a179477d901702e217046fa9015202203a42ec84770a864812952c0931f263f0c108840d082a22ec8fa88cca5473c6c7e481bd1d994a8602b80b2a53f0ad41ed5295849e0944374528f92aa49fe20380b0a4df040c2c4472f80ca08ec397526d8a8e11dc26a52698bde14a2933c08f0a8a1f9a932c30903e61d6a6e0c0ed01e63702930c0f905d202ca92fc1ff07e206b2928c0ff249f07e4072524181fe48f60fd80e4a4770c3c172918584860b2a868d02b2232436c86881f923094346236846321a148d6338866d1a1148c6336865ea44f136401a522580d6489278ac6430cb93c4619584549e173c4478a86791e15489603785ce8743157c392439987321b4c1d0521d890a137a90cc5e50a2147e616c80a324d249ca8f0c6790a2546161898444a24316448b7509181d200e4743863d0b0a06dc848510f80924cea882c09506320392880c0f10e6d43e627885a90bb51d9627885a90eca01d287ac1070216398a3b2c765026943ae23a87330e85435e03191f8a18b0b6411f9272a16f041c0de90ad83d24b9c3bd8194a12b017401a5093847a0b6c93944cb85f60cc42659272a103152c266506ba44e0cca263c557098d41960f1921d02b1416e0ff83f10632111282cc0f901650f461e88710a03f04440d64f238d2a1c624bdc4ad0cc525d62ca85b492d70c6c8aa44c78902137a117c22f12ea1bd4117870b12e912f625e8021098d255607d80b2928311ec25f490f86b20dfa117cf23045e407a40fc5950b6d08be117897b0dda1c1c40f890f20b225ac045808f0baa25544b08ecb1281258628e8482903f207c4b0808f0112125c2995059903e3c344b048f78b2a16ea40fc81f11ed413e1378390a097059c81ec6fd0ba140ce37e83b6924f0d3c366481f903e2554791822f12f61bb438385d52062249a7acc5930b7121b613782aa903f23dc7ac886d103d40c625785bc90db08b44364f5991ee3d6443648dd810a063244dc6030e2d21b6791822f12f61bb4042818d030a0f3c1e583c902a22374436889b204b0d6420a839c9eb3022c0448f5891ef08bc4bd86ed11ee409438350298dc61994331805d08fa12fa812cf230bae407e49390058b2616da7fac36907213fae30191c89fd312d43344f3d8dfa059c1db4f238246022c04481c5103e3cf47914fdb8c8a1a2279ec08b011a0f841ad8f3c9faf14742fc4fd38c8e198a7dcc6fd02ce172a7d4c4af0cc53e3632480349f131bb43834f098b5a1b443834eff8d9e19623fec6490c8e00d233fc5950bf106960d285ef8b3617ea1a5c08f011a19fa19dc33b069508be045808f045e163c3fe85ef12811ff62cd822e87bf1ab4072422f9e120f7c4aa86170df21c9435586ad0e521ff4043858101ca07fc2fd8eff12810886117822101c93dc619086b69e133bfc4a08f091ee2243a7bac12f03893dc604780890a613d6610581c29e8b1be43944f0987be2554309931307be25543098f090bf214744b5808f011a1a4c33f4f0987be255430986df0e52)) (q (ReplayFast.packedGroup 6 0x107c4af8ea3127501de3ff8411012e025403b89590e8a254449183fd10c901de3ff8411079e100420e80970122024c03b892d0bce24140508e950326246c746860080ef1ffc20883cf0802107404b8091012601dc407891301423a544a28e8d0bfa261477e8fea901f1bbc38385d70ade23ea03bc7ff08220f3c200841d0bce01da20dc085031501de1b086ef012e024404a80930d1a1a3c34986e30c8217fc20d807701423a5435281931de61c644a645e7812e02543a28091005a006c7cf441d812e0244016801b012a205c409841d101e179c41187451f3d179e1b0929f0816107c8fa882c883b0d8420e8823056a4a7c205841f105a3a3440a859122de45a430186930e55107604b80950e8a206c491890a80ef0d84048809300ee244c4a2841c80ef1bbc06a80970122025401580930e8a1a3c320828b00ee106c05086db1d2a179c48d8947127a19b43fdc4970cb1106e48286db0b22241a208c4010ffe10440c883cf08361fec443881b124620040a591610bb20624042880c9247096c9294887910e242e1fe8800910f1bbc931870702461764818880c8ff7100420d8ef11025106e200880488231ffc1e781910ff6104444787f91126064c2c9841b012202540498e9d1f760b6416d8fc11f5611ac14d818a8837176444391d5111202840e281c30246082c0c344118ff606dc31787ff079e06441b0841b1216458449192d7032610449714923812e024c75186018b3624e4955860092170d8448583dd03261fe44a1490b8ff2242c0c98942921706441e787ff0ff6106c208c40b082123668c5868e88231ffc1b083e10ca2064406a8091003600ac049828b08220ff413b441b8dde18bc04b8091010e025404987070bb2106c46c8745124623cc3fc8593127a47540c9890b083b028474a441b86c20ad494f8fb51eaa3ae4852841d0836026c0dd91fb0a8a18da46cc1b70122024c96a88fb0ff2164c4a291d51d2e3a523fdc5d50ff620de0978f088ff717548b087fa8fff20c441b84010ffe1bbc41d883d107e3e840c988d8907b1754383483790620f3c0c8883708021ffa41bc7f9107a064c1b086ef24ba0f74424840b0e0e20dc8fa883e906f18bc41b8085200a062c091820b03813e861b0925d07ba212420591f49f3f14fc2b784c29f3b0d641c04f998a8e1a8c799c7df0ebd3a5e050891288233a5c16d84111f493a5e7408e8f072e3a5a749c6430cb53a3604b80930c2617f2453c091012a024c0c980a1114e3a4c16b8e90928b2514411498b8baa3c223fcc09701261fe2472c643056a142c34048a7812202540498e8d1f3e0b647d047f98b2a17fa208cf9d072e3cca0c8d01311ca06447cc841101a6035422288a713161fe41e98828931745ac414836107ba064c4a480970126166c75186011316180c8df48a7900a229c38887f982ee05cc3fc48e583221044809918f114e1034472501383223f0e1e889769f2b0ad41f04837907e176441b4efd9142107c4c24ef3929a107c449494583262512751c0970126166c310860091b3025c41e8483107d22ce04b80951ea11fe604880930a07140c3fc47fb87fa21320c8d0a31f3210440a881911166224c40a836111b21fec20592e691ab08d474547fba146224c8028ea3083e25348fa893b25ae3bcc3fd88d49de7024404a83d71d7e06f47874ea381223bcc281823525ae3c7c0de8ed88a07140c77e81bd1d453bce04880931faa3bd474b92d7037e08d47ca48d98822224c377836102a2491446b48b381a606448028f990822035404880931de6111445988051106064c46c91f51156103c77a8e97037e3e540bb8fc291b3034c064823725dd22ce45988d9081a107c952901691b3054495686ef06c22362459c6ef06c2054446c819311aa05dc4594ef381a606448028f990822035477982350c7e3a2c301844f20264aec954882ca57702440498193201e24e420f87f98ff23e52809c805111e403e0c991c09de706448028f99082205440488093201e05dc8098ef325764a8a779c151200a05dc8098ef307fa4bb2779c36103260f743fdc09302ea05dc80280970122021c205841f0836107445985d50bb21fec49c86f90e5217046f48fc71d2a3bcc7e2803b01d201d42a191e2a027201440b88130baa4bac2059012a01f06448028f990822403c977c8052576064c46a500fa00a05441e7900e91ab024404988d51df1403e975840b07fa4bb480781930122024c7c98e95037e3bca976c093102e247c4328193025e3bca975c36125cf1bbc1ce52ad86c2379246acf9b037e3a720c8c0d321463e6420880d5024605cc0b781910816113c74588d5255a052c9738805109a4ba60c9925aa5cf0d8496c8de510014ab609192ad25760d849718de5102d4b8e2ea8de510254ab69568ea1111d4ab61b08de51d42204a6f2c19307b923560918893102a4b6442f814b25ae37920c8c123214610440c8889325c60d841fe838110bd06460918f9908220644402819325ce20c446a83fd109a0d6c0e2838305b60f8246ac1910822048c46a814b25594b9e20192aca54b47d4473419182a210447cc8173254a064c973816f024623540a58190a5cf00a40b9841106c23e64091801b07fe0ff40a785930b6a0e0404980951f6a024474a801b005620bc05082db10b63e8c25a8276a54b0d8409192a51012) (q (ReplayFast.packedGroup 6 0x207405081bb108237f66f58df387f206b26e6c06d264d002e00580691b823732005c06d00d238541c6806f00d2381c72784e1019603742c38027003212fc044863d00d601a402f8de31bfa078c0758df30d96397c185854b001537ce034863d1bfa03ac06c80231c56051430781af04ea37ca70bc60f04e9381e03780691bcf393c2718e488017435c0058dc3802613521c6c06f00d2393472d80690196138406e85871b82372c013801909820e3431e80691bf603ac0358de103c603646e182d507f237946f781bb0f1a010c1358e049b8701b40348e1300de393431e8dfb01d602240358de103c6370c6f386cb1cba0a64420886b0616152c702825723d1370e03480db004a210416c8e1f05960fb41fd8def037620726e0c0cb00324a3a39ec06f00d21cf46e08e5b1c99370639e806f00d2370472184ef1c9d370603484e309d2392239ecf291b9e489431e80d90046006401285370a7a0e341e7873d0532379c6e1814f096a09dc17583f91bca37026e1c0db004a101c0e883fb059637060348dc101b60364036806b079211147118df31bc2384c6fd8dcb1bde387c70b8e3e8e7b373c79492250a5614dc29e83cf0aea18f406d80d90196382c6e18de51bce0d5417380db01b201b4034805f079211147118e071c2637ec7288dcb1c0a37bc39e8e3e9c4701bc036806b00d237747078df71b8e37ac70d8e3b1c2f06ec9444e0780da01a402f84e91c2a37f472a8dcd1c0e37c4720873d86121cf26f3c06f00d2379a6e1c0db01960fe41aa8dc29c1701b403492aa8e7b023c2a1873c9be701b4035806909d2378c70a8dfd1caa37c417e81e3011e150c8fd4de79c5638942748e289bb3078c10d4dc380de01b4035806900be38947058df31bb2389c6e181e3011e150c07590651c460f9c1f28de71c2e0c0c8fd532f85b6385a717ce3709ca38ba72dce4709ca396a977c4ed0e113cae27991429e53209c4a94dd58da60e026e7cdd500d201bc6e78f2b09ea3ca26eacdd509da13ac7984dd580d23754413895300d601a431e8184904f209c319400b8f8e48bc8cc875b00160552413c62f231e037406c806f00d617642e989350b9e4bbc316881f231e01ac03486330bb2174c31b8935041605140c583cf104d4cae2a5830b01161cf6021873ca6531b8c36e85cca64f01a41524827904e0844471531b86124aba98bcf9d11494c5698a84f509d643f298ad0fb09da44227cbc3f7029d09fe0df827e9d333a647cb81bd1d493a660df81b91d314c463768716a0cb0e5c1849064a60f08ec8fc530388ee144297dc1e923f54aa606c8023255206ba97cc5910b554bde06d80d926714bbe37c92e2a5db096c32f427f814a09fc09a4e1d802a001c70e52eb807e01d424d870d8f161d0a37bc7410f8213321e3c6f7078e1c32973c6f525c54b5606e80d900de01ac96a862ca5c701bc03592d78b26173296ac59b0b994aee20a91bea5570c8c15252a987f6476a952c6f30e194a1e01f84e724194916266800900e947e617e91e8899f133c96751d583d6115a88bc47309c61332867c23b214b0c2c9675017a32a137a809c55f09bd400629d8fc388f614827d2c6fb0e4d17ce2f991da9f4710ac31091da9f430f5c16c8fa3032a00140088fa09f471dfc90892850ea60ae400380a29f430bec8fc4f9f8b3a12243744f718bea45ea79ac5151b913cce0f4810b03724a1a3f5c08f0cf208fc8f492cf0fd61e6419687b70d3d3bce799869e9bcb074480f4221844231ec37791f5087630626d9d22522c908868fa92b90642185c79a897112de36cc3578de51492088431f4de5a3ea3bcc6bf840b0da6379279ad2b90aaa47d433b8efd9ee24ae2779d1f50816185c36985ef031e0f7275cc55b0d061224291480fa00a3a2c0b7880e9d2f15d42604e958de61c2a740c5931bdb1bf43744985892a25ae321865892bf1bf42e549598da216b24a2c6fb08621ca24a0c59b0bf2131c2e8493d892619c432c492d8cda244e32d86cf0e09242e2ca863d0bf6108440f490783f24412482c6ed0e0523ee322874512d61a2244ac51d0a7d223e332866300ba2502443c0a10a69219630385e89027128c2598034900b0f2c04281888fff105422b47f79c1a41c427390728d2f418483a867920f901de03b88c08a1f12bc27f45079bda01d220ec5d90e0d104604282aa86cf42a476782d9219d01de03b8fc286cb102c393412d86c2049e20f929e813b1b8c2e8409b812e024c2fe407383c201ca043c4910b5501de1e78191012e1ffc208840100ee201444a841d010e120c4494087911e1fdc0488087012a024c0c985911d9617ac04d88890142141c7488e81038a070c158812d024e4c743fa409b8a8a064c3fb8091010e025404985751146179c45082b50a1e3a4479a83e1013602740f886d706ce0d9433e87330d2e4a0220ec7f91126064c04b8091003602540498fb51d2a0ad416d88a11f460ff488b407783220f3c3ff8411080201dc3fc841d102624ec1fe87f910be498c0918815846a061a409c091012a024c0c983611f6a3a5479b82d905b63ef47d183dd072e0a347d6480f8b26185c300c6f90b9510761fe880106c2494c1c0892304aa048c40d85b70dc6199203bc7ff08220f3c200841d00ee0ad41b08091012a0f843008eb9037608d4800460186c20ad41f08193253e) (ReplayFast.packedGroup 6 0x1cf2130c7f5001601bc13090111bd6402424682f300de032c00c80b31bee40b2246c06f00d63d0c083806d1ff600ec270805f004e0064752808901d237e46f28751014a14ac14c8ff3252208ec3a1873323de123409a90230b4a12fa6f2c06f1d4a03a46f24df980de3a94074806b1e8601b47fd803b036e3a646fc901d1c1f07bc98d4df9804603640d683d500de497c8018df905b60a647f94df980da01bc7fd823f060603a497992729bd7002c037806b04c23d0c083806d1ff61fd406c802324d60bf43a0924d242e1d6480e8deb036e37e47528e9924be06b480183d5218937e600587f504c201bc6f581b700d63d0c083806d1ff649ac3a092170eb21d243d682fd01e2032c00c80af05aa115c1984df789e614f48114deb80de01ac7a1810700da3fec935874323de1d3c078803b09c204d42d28deb204613cc8164deb80de009c00c84bf0a5614f40528ea492d3169409a426181b60364037806b0046009413081e303c207940f38f651e763dbc7c092a908b60f9c2fa844b035a3df439184071f0a0b2c3468f570cf225a26f2c03b2105098613084e101ba032c6f585850a561fd400580ef007601bc03587370e821d0c90b874f102237e4742426181ba032c2708deb0b1616143fa800b01de00ec03780db00d60064012853d0a721cdc3a08743242e37dc17a8261059637947bb8df9820e1fc26f2c03b00de01b4035805f09e6422c7c1913f2176041c6f24df781de01bc06d80cb00be00640128dcd068e1b2c13082cb1bee37e47078ea7225613cc89f4e0fa26213cc8a44df986160c0c85e4df780de01b40358f4f210e418c81c908d011e0c1c2a392149bd71fd400580ef007637ac84187849bd718bc3fa800b01de0364037806d00d6008c10a81b7037e37ac7598e991d0a06b41f383ed1daa0eac75d4deb836e032c00c80b10a7a14e406581b7003202bc0dc80ef00760364037806d00d6017c01182ed05ea0fe40d68fe11f4e3edc7ec8faf1e7611d4948810712321d0a3fac06900de002c3fa8e309bcb11d448c4811837e204248cc08d047e1cca408c0eb01491fd603780691c9a01a403784e1102216942d48e430fea24646e3c06900d6048c0c2491980d201bc0358ddd020e01b470780d9004611a471281550ee647b448c8deb035a37f41f68e3b1c360c241cb823f05052466034806f00d6377408381550eda47bc3a78027003212fc29589190a7a371a48cc107008242dc0de80ab02660f5416a837b08111fd627088110b4a009c00c806f00d216a472184bf0a56174c0358ddd020e036c01281b71232371c02087f5039a37ac0f483fb080e0554165876d1c361d3c05280ab01da37923fac06900de371c6fb80eb0fe924662708027003214f425f481180d201bc035812301b2008c7158df91b8e20446f581af03960612408c06900de048c7158df91b8e032c00c8e41015e2044802891903260fe445a4811a00a2042720c06900de01ac6fc8dc7024607640c24df980d201bc0358ddd020e37e46f581e92662389a6fcc04100d201bc0358ddd020e01b470780d9004606bc8ed81b7026a1d8c3b392170ea21d640aa8e3b01720fc40518df91c3538ae037806b103e173c307918f123b24742ec89349c4f01040de81349bfb03640118dfc9c4b01a4037806b1bba036401181ef03d238ec6f58dfd839a0f9c0d647f580d201bc0358ddd03c6041c0368e0f01b6036402f8dfd042a1e143c1921f240e1fd43ac83931c76116c22283d507ce46746f54dfd80de01a40df8dc701b2032c0378069004600640db81b91bfa02ba711c52d014909fe02080eb04fd38563318e078dc616ea6fcc2d91bcb0b6c71282991c01373e3a0873692df0b74053490d8c161f843ba47618ec21f843054841856a455a413c06f00d61b8c36e85d0903b0fec0d7400b80161fbe30192248fd711a431f473d8e7a44b427a912e8e7b13c4795446789ce13b427591368017209c6e78f2900161cf43f584eb09da01bc40e931501b60364065806d00d6119c14c905f206a42647c8803d01de078c39b87410e8e48243c382150fde0d5436590cf22a11fbe1fc82f31bca3ba40dd8ff08fd7373c794800b0e7a13ac27380db01b201b4035881d0c7e1fac81390f71ef642146fc80ef03c61fbc17e92af0726444497b845b088a1c8c1f383e522723f74859854b011608fc8f447eb9b9e3ca4005873d09d6207431f84ed01b60364037806d00d64c5481a90991f22439407781e30fde0bf49578393224a4bdc22d84450c261c8c1f2827522a243248a5854b0fd5207631e817d220d1de612d83848e7b3ca4005873d01b201bc036806b0c7a1de487d8f7f211240ac07781e32286207486d82fd0fde4abc1c9911908b64c0436691450d8225ba40ec06f08ce0a6482a803d00de01b484480db01961cdc3a09209103a0d5436590cf2289207617391f721711de6005806f262a002c27a84f11e521cf431e806f00d640b47c1912f01de078c1e4881d22364bdc3bc861304ea44fa40ec06b00de3e0c0f180ef00da4c6c845477980da01bc84580db01b2116c222930107ca452485d85470cf21de239ec06f228213d48a3438d83de4aba005cf29244a01ac034863d03163ca46e792250c7a209c27080d900de01a4013802300321cf41c6800b09d213bc6fb8e431b8212fc6e3890d028a))))) (q (q (q (ReplayFast.packedGroup 6 0x1a4c19186cca64f08443ff531584aa19aa980c12f1eed4bde38386d10dda1c248ae85ab0cae2912979c12f13154bc68b08b04a5df1224327528f84aa0dfa944c18f0bdd49962d181ab0bf5497e2a78522a4a310ec37d87289eef3ddc2d7522b8ce2241290ac5d51f1142de85b8b90a41b12042ab8522a3f727d424a89eaa3032f9420a8d42a2c710548e4515181323bda8a4c5370a9e16d42cb85950a51451e37c86e8a28b19b43388a0aa287153c29451418cde197a89fc4210c7d23fe00588fea27307fc22551378246498a898c5d7168944be2ea8708a25b15cc07250d1804e4342895c20b08ad442e2ce8034a203059c2e750e58de2105438c50dd8dde1c1286bc21f01c9434606e8528a19f1bd42e350c9825e498a848c48921213e0e1878f82a18b0944121866499eb17542eb8cf4a17b17542eb8cf6a1771b8c36e85c6a17307f408b81aea16f105457f50b384aa19a2856c1010b1542667ce8c04a12311ec331508d8cda1b12845c66d0e1142266ea8704a10f08440e350858b2216ba841c28b054d41961088636a0c710e41db505f963a105457850558d2a357281cc695171121962c88864a06b00d41bb902d8b3e1ba2811c1610ba1407e2cf816b207940763388448a023084431a5009895a19a2801c12f0b593fee0978f9c9fe707d40724fe584aa0e127f0c12f07013f7634986cc9fb304bc1c248578016215a7dbc26b0cd53ebe506866d14153e9e2e985d51a053e8e13586649f4304bc2d8480b8016202a475c00b11d53e1610881c09f070c6c3664f81810a06127bfc249062e0b4a7bec1f5046d3dde36c83809ecb0c6c35c4f578dda1bbc5824f4f8ba617545a14f43842218ea79dc2ff1f411e36075878c9bb7156c6ed491981e62462795c59b1f713ca603292649c4f03bc10a427d861209f24b7c1091c4d1cf6021896e88cf119c39e4ee98a96134a76ec31324a13b5608590ac9c8b010472242b9860a0ae275dc0f324553ace01c920c92b708044ad43e584020f92408c04110213a9618f828a9d33081c9804e8781f64a3a742c1fb1d0d17ce10085f284f70c6413d479b84021e6a72fc68522c51e8e18b87a29cbb158418d80e49cb7096c1704e5588623e92727c6e70771393623984d09c9303ec05a4e4385ae479270ec55b06361a1c35b44cf9c3a133a720c6f90b3618842e34e338c4217ba717c059029d31d63368c749c4b440c8858679215138863368da29c37125c78a4413892e221a0a9c15308263e6a70cc66f0ce6369a709cb3b19ae04bc5024dff9a1a124c69a4dfd9abe125c6994df98cde19b46854dc78072371a2f9c11f0be537de3b881589bbf08ec1848282933b03d46ef4997932a267424b89969beb16542fd4deb8402407a6f1c5d50e05376e34392689b8f03a49784dc583fe0fc418c83a7022e111475a91db0b363e8c6e0c6f90b8d0436225810d0889256e2ac85f50c592476325851b0d111ad601d91008d67090414542618d66038c35a400b80d60984005891d09d613b47c8491d80d601a46f084e91bc524660df8df68feb072c0584759839606ba399c1231eb118e6091900487cb17d40d7427b87ca4552053c1e3014d017e06d80cb079e0d52005c00b024601ac034805f0309054e0df81b91d39017e6e087ef04c2054c13d805f09d6002c091806b00d20614246c20b0c7109ee8c7895a82a7098402f84eb25dd017e005805f0246371c6e09005231e24742e985d712b5017e005812300d601a402f8184814f03cc86b405f80be11a427080dd0196002c1308dc10b0a14ac2c5806d00d2384c083805f01b208dc0db80a71b9601040a9876d0ee61d3c8f680a501da38a43658e5d0532433c702415380d201b4709875902aa38fc0f48dfd1bdd029e03487f51cb5017e034848d04c238bc005806900d612346ed810700da3834130805f0fea37140208deb0a5614dc719854308ee054c6fa80a70eda1d6413d8e2d03d237f46f440a7811201b40348e0d01b6017c01287cf0e9e1ccc48c85130476386433b8dff059a0b5417280a701da388213dc48d00d2002c03584631bb5054e0208089020e078c40880eb0ea21d3490f87350fce09ec0a94deb8016048c27080270032401425f47f58196006429e928e891b01bc98a446d83c6118e0838154875707c40aa42618fea01bc98a82610fea002c03783ab08c6436c27a90dc88c737ac130800b0fea12346fc810701e2048c27080dd01b2032c037806d00be3894720846d09ea422c89f82fd24d61d043a192170e9e1d6488d84632122386c8a3446d81e2037406c80cb00de01b402f908908da44f417e926b08c61d043a1874f2122386c8a04e41804e0064718c53704ea38ae40f84be9c4b3b7427a8eda9c3707c49334df980de01ac7bf84f51f0537de16e80a29bd71fd4037873c9bcb0cac22c4dc18c7a4892236c0f100de01b40358f7f211244641c6c2fd07190eae037812309c2009c00c83ab0e7a12fc26085b70dc60a6433243ab88da1234191820b00de036c06c80cb00da01ac0118de5046e3a1c2ba918105ce0fe41e481ad088a370472b84f521163e0c85d83ab2235379620381b700de11b424683230416036c06c806d00d600940e683fb07920b2c2228dc109ea422c7c190bb1fca4a2488d4dc180de01b40358f7f1db6434484480e91c1d12360378dc10a7a) (ReplayFast.packedGroup 6 0x27c8fd84888ef3153c2ba85248913122404f83f914d204bc5738501154a15d46bb8779158221945664aa5825e46942808527154a2b547ce9339181e0dbc37e8f9e95cf36b43bc8ae694d314045b58b9114d221942ba8b769aef35dc4328d8ca16f164409784970b5d36c62ea8c008913027c8fd898507f2122404f8db10aea04bc85b87790a022b2c4328abea16f14046ba88651b1536c685b898507f2122404f8db10ae2433c12d8f15092a3432867c12f268e4d8a6d8d1a51b62153c2948487219d42de04f8489025e26145c791fb0aea4bcc6c54985813e48aa244c09f091248ac1fa850123f642dc8f5857526ae4d64594448987ea027c244922b130a4a6c2b88b1ca5374d4c2b88575167148ae2a785248913027c2808489216e47ee8489142a16f2d9c5c288650aea2dca244c52708f612243318b7ea1331b641c143e78a020f9a7c6c1a9087e17ec36f872887cf47ac6a8409f813e1be471983e70e51265e7ce8c1287d7458457e41a58baa2dd204fc3eb013e0694510409f932e0fac04b83f9013e49942b888eb0a32328429b86630dc61b9436e82710edd3286335866509723e3255ac6ed0839265e04f857507d6027c1fc8501132e0fd455a8b21194232745438c9b04b63a4c8f586931e2a15c43668c85064613bc171863b037e0e1255acb5d1aca2ad47bacab31aa2096c7498f150ae213bc66c4ab5956a354c12d890f238a2fb26b2cd651eea096c4878f43238a2f9a7bacf431a8935967a18aae932f0fe404f83eb1aca3dd484c8501132e47ec85b83f5194142de915825b1d2619c42b890b6a4570fd464e51fb87ea329285bc3f51909265e5588ab5132e2a1a84cc3f9013e0fac6b28f7507ea2c827bacb5d1eea3524108859b1f721ffc5f64f759eea2acc84c8d5704b63a4c78a84ef0ae2337a84cc6ed0e0a15c484c82110bb21ffc7958bc2a13335143388cd49eeb3e247a18d4c9acb2d8c6b28abb1ab2353c12d8e931e2a15c41fa8ce1194e13bc7a14cbd842211621f5c09f0aea463c04f83fb0ae20fac5268a4b1f12175c57fc5d514050fae04f857507d52b9614483b28d3b095433243eb813e1a741fa8ae515fe32f4661812f24ca146404b859b0dea17bc1f586e90c92209c01a84b91fca19aa65ecaff025e0fe45728501197a426485b8f9d0bde0fac7ba91c5180942de7ce8f2b181142668c78ace997b04bc9984aff87ea2ca404f857116ea3d0c7a7859b0dea131c2e34ae5813e1a742b883f515ca04bc57f898b1912175c2d685b10db2122c98a838295ff2b9409783f9013e15c428092f31e12175c67a8a971eea0fac2f74ae5971a269e90a8b748d3b2b9404f83f90d3a269c1fd8a46934f0fec57f89a7197a096c1fa857123f63c5265ec3f51321269e1fa89a695ff0fec65e469d95ca1a740d28a468d3b2bfc572809f07f21a741fd8819936a267c12d890f1e2a12542b88a0d238a270234ec1a51366290c5228819238a272c1ac86f1082a1ffc872839d0702115434e869b020e029a65ec3f513e92bfe57f8ae5013e0fe42ba8cbd07f64bdc2ea899b0b363ee470d89c8997b06949a14aff95ca027c57f83fb137648ac2b889a895ff0fec4d94ae5813e0fe457f8cbd21322b94097929b26c23e7453d4ae5a16e2b949b0c25b1fb12b968e28ae4a16f47146d550999e5615d4979812f213132f61fc809f15fe04bc85b8cbd26c21de49b1c12f1f3a29e29b0ccbd025e3e746064cbd825e140465e83f526c21de48e28a90a6c30dbc0978f75268f47142b88a9d092a16c42e98575159d32f69a383f5238a32f29a3c36f0a024d1c7bac12f070a0e0436b8681055a0b6c16b8f7508aa063c20583f2a68f471456c5331a5123e1285bc3f9013e2bfc0978f2b216e3e744c287790ae229ba85bc57517012e3e1c283810db21b4c2d786570e092e060978b3f9e121754595cf9d18012bfe9a38b91167e2bfc1fa8b2b216e4cc48724b3f97022cfc8e28b8e967f48ac2b88b3ea6ab082c22c522b8bae48aa9a3c50126aa4d1c9afc3f516514d1e9a391eb0aea4d629aec6e707e54d6634986cd0646116422a821126b14d1e2288b8515f610542ba9346a6b7175c8b052c386a24b0a9accaf9082a2df29aad35526b24d5c1fa8571163a26163388984a6b30fd45935355a6aa4d5e8e28b8aa6ab4d4c2ba8b74a6a717547a153518ce225aa94dcf9d181d34ae7ce8bb8932b1c94349867a813f0fec04f8a21013e0fe44ca4997a53647aa4cac50115664d1468d409f87f6027c523934b07f20fec04f89950a0234ac50a49958a0226544cb852ea69f08d431f4e1b84b6243a695ca3d092e3b5c29982db1c35027e9a583f9013e4d44906812f154a4d3c56ac7791a552a960978aa515aa125c7ce8a7b0b5e163c82553518a024d2c534409fa696027c1fc9351025e4d4c0508f75031e17ec243925ea6a71de469453518a022a8c9a48ad2a69f02849448f74a69b4bcc6c9409f813e4d2e848925ea693125c2975347964e46d45b9409f87f2027a94dc693124d027e280934907aa4d1c5a6849723d60c1c2998e1b0142027c11e929b21254d1e2809346a6933b5c9a3cb4b14ca4d160508530a687291490a8a30a67b156c072533b82463c227c1cf8305992d3e05082e094d329a45c08b4f2673125c99bc0a10a654cd602a80b0a6670d64947533188aa)) (q (ReplayFast.packedGroup 6 0x2aa430393ed0e361b4c94f8db495532aa4562942f157150e633c82baa86f2dec9298c70a86b121c290543386fe494c1ac8baaa8632dbc9298c66a6b34d642ec940ca85f021c54e49558aea2552a16c3210d7950ae7e084531f3550a62ae84de9b7b36f457554278de24092811cc83081a309a413c6dd0dc6408c4135425881e115aa11c6451fb61a3c1219418904f46544138034a84305840c2541f8b46068ca0f937f0bfd507e2fc85fb0a46068c8ca419f833e17eaa06cbc3178e17545e853efa81a1b325b0cc5f24a62d825ded3ef177950762078b98a837176461e4dbd9b7a0ad4641502d8dfa40b2a0cc68f0d520b2aa0bca970baa2a4aa0ac36b06da00d2a09d3530e0d50261b89408a7c301b406d93e0a5ff015c97f4acf953a2b3c2e98ab8a82305840c1540f819e034435e540d8aaa1612a05c4bf08f2412aa04c3730069501e2a9858498731b442d54bbd9872107c5de53f9876a0ee4101844a843f067409b821f03b94fde37e859f06e61ba29f2d15f006a04f42db4cb7a7ca32da9b4d3f927ee4da2a02c1671f72173c2ce84de98a7317c62984911895500e68a84911ad1473637e91cca803320c78e8b94a7ff059c1d953fd9c6a371c7664c0998122fc29fdc5d517394d8e9b18c91194a174c65b5363a6c6175c2ea8c88a7f334546b485d31b414fde2eb85d519f54fd687690cd08a640529f9c3790dd14fc6616841f17654fbe20a840f175505b60b6903ca7db317c6338c5318e2021c62550d78226045437442298452435a9f5c1f908954fa61ad835917414f9e3228fa2a7cb325c6578ca5010e32429f1c1190b994f8603580d908960eca9efc5a30bf54f762eb8b62a7b711245c653d9a49a1e029ebc5a10a4524b612d892ca7ab08b420dc1670792106a9e9c64312794f4637686ef18494f3e3368b88889b033c066844ca79b2b7c12d8b8aa79710ec8fa53c98d264ae2668c49719a14f1e1168e8aa78b10ac8fa4cd1892a33429e1c43d0d5a1c9a9e0c5770aca03929dfc5930ef14ef68b08f8918294eee245852ea77346dc2db53a784b60e141bf81230dae4e9c2dd53b784c609b401a53b586b21bc436d537d8dfa4df2955c39b08aa09e495553b38baa457497c86570e114ec638386cf0cb54ebe3148724a75b3a4c36282d727494eae301871aa753102c78853a7891619729d2c6430cf948ae255922aa74718a426d85cea25b158c89653a184b60dfa9cfd2cd09810f361e692a4a73b172c2e6855d0c594e6e0708584a7330c6c3c953978b3a451a9cac5590a494e4e2ce86e8a72347bc3e1538f86561b1a9c6c8130cc54e2e34a90e4a7130cac362538784aa122c335538586520c943ae53838baa18d29c0c6950de21c5a9bfc5590a4526563018994a6fb0f248e6537b84864cc29bcc3cf0319021e2c885d3010d48469088738a4fb059c93e53778d2a1b0a9bac01f006612fa9b9c50b0a5d4b6e2c892daa6e309c4335536f8bb2351a9b6c6ef17d54dae3788718815b008405684b922854da66a785d919c1302660485d317a14d9e1ac86ef07354d960b79176a6c74d8c64d4f4f9e9e2d0c5bd85d316c13d3e9b28f4f0bb22cd29b2cb390bae2d629b1c5d919094d665f385d7178d4d5e06480d70b154d4e37686ef18394d1e3398b8a904f03643168826a68719cc59e53398b26451a1bac37506ee00d28a1d1430a7d4cc618782cca3e304d48f88214a5ef12d423d8522a5371a54988522b828a16f28fdc649202d46960918fe4a2931b5c1bf50d18d2a19ec3678718a19f04bc7c250c5a18a0b327bac32b1979308637686ef18413bde02980ae9c2b181c38d4dd584b618e41c24dc1896a198a6d6c6490cc535f612d8abe95ab2ffc65784151b112a965ff8e1b1589149e0a28e14813f2a9456a852708f6121c2da809e9aef0dbc7404d738bb23d0a6b2c5950b6a207c23d805b0981303e32482650cc92e4625a85b496ef37543834b6b8c92099c3324ae781423bda552caa515ab452404f4ac78dd61c1a552c09f0b2a16d4515c47b24bd261624581230b7520665a580a114c91f7e091881e8ef33e7409185b68253165402e80590b75027e094809f1ab50f9e20a8454813f027c8fd83f50ef20fe44c283e702520fec2ba8f75193e3594510477982522d721f3c3f5013e47ec3bc8129013e20643ef869307cd1f7e2a78a2a8ef3027c3bc8129013e327c3ef8d5e94a70dbc1f947dfa34a34f46b08d470c0e472420a910117d504a604f8129234a1f7c29484871b8128ae86880970e5610f421f857901c921967788afa903314943efc6f91e9112263ef87c88253027c3bc809f02521224280881907f628d44328a2a90330fec52946538ca61b6a351c4970b5517a62e984950b5504a60948489013e0fe48fd87790dfe140491583fb103228c45228865145104a6094857513090df602e84c28253027c8fd83f90912027c28081290bd21a8c1be886507f628e21bec5910dda21946c58643171e0df47c446a39b021bb43518643171e3e242d3837d8db616a41be8f148d4748546b545e98bd221941fd89b08bd32d9490a8b6e825314045528ac702520fec52b41298b221afc1ea8ad523d63b5c5c78307025217a4765854d03da06543bf87df0d452b561fd8a44958f35cc6c48d7d158e2b362ea8ac184b64572552c3fb137529a62ea8ce28913) (q (ReplayFast.packedGroup 6 0x1fbe37a87ef10d6254c47185d51312214c46986fd200a3c5c44049898dfa1be4912860312f24aec44c48e390d6238c37c8989244a180c37e92bb11491fbe4358ac711c61fbc8c786fd0df2229495d898891c71bd44715433881a496aa18c40f10f9503e2808688a817492403a51b7a36e4012435d40b0dfa1b7c43587791131502e0358069280201ac0348023003208ac0a783cf031150061e7818aa7f31a947ed52f586921b3239dc23b0e76377a48cc04112311cf6076873c9c8b03ac7224f99811e3e628eac1e123a9467e18192f4856f0adc8cf522da45a429297dc08b25f54b8612a82ad05ed227e44f8e8aa5b7198c6078812a3b7016c25f48a18202496244fc6f90c2e1ca40fc87250642228444f823324b10f7e35583dea35310d421980e4a14f0214816c1670311336e67a8cdb0bb235227d9c607237d07366f78fd51f664c6c79f419d880a101c0e6857503393cee04880970a7d2d8604980970bfd149e0b585cd2852172a1dbc3b7051e0ef210fd409205906760e6819d096a149a0cec19d11fe002c4778f89120506760e69131181e087c33186e30dca191c0ce90a7006a4654413c093012e034c970809a833b087c33186470dca1b8c1fd8c0f1e7607348989143012200d409b94630cc644c40ce86470ace0e54413421f839a44c460784a7043e1b8c3728b61214e50bc01a80930bfd429e09b81a328c52d8610f81cd094e0fec8988b610052034c06b91fb104d2d8610f8661039a129c65081370dba1b943718161273a067409048278c5a209a43cc15f0771087e1fd8c0f1e760b442008665043e024c04b92df10f122e60b38fb911571b9c819487984aa21e412a8b6101ae034c31680d50896025c04988ab079243b4853910721fe3f241eb85e5117122ae7c4916111552d867a792532835087e0e69131181e129c01a866507f63cec10f85a3034614dc2ff421f84aa2d8429e813702c246a42cf821f273934de18f86cc96c3167c0c7811d205a1ba4375946f1a6e3e245b0943725b650c28d4c6df0dc2048269bc7071a6d44c625c93709e7707341fd86450cc6199429b942283430dd401a81370342167ca3141cd880e073207ac0f5016536f632384a90cc536b6a1785fe98a703b479d4ab98cd6199432384be90f321e492988c88edf12ec9b845c78c920994143837104a50eee37286dd076d07368de83fb205250fc0e68dad26e219ac33186e50dba191c2e383bb15721b342b686bd285a035406d8289077a05ac3b74ab987f650fc2e3940e92ab0ee41db828908950eee20083950dba1b9412a83bb0d9a15b44aa86bd01aa036c3b7822d026e077408b93289553481c3a145c7839a19ac14c828d067e0d3c33186dd0dca0fec9fc81cd26e219ac14c829b067e0d3c331864704aa0feca1f8dad077608b40c5863f00d6064410292ca877751bca36946918a62ae49a98aa8839b0feca1f85c7039a1b342b683bb0d7a50b414483c927fd34de6de94008777171c0e692ff0d9a1a4c1fd91a9205208b41dd863f0c0634dc091805b097e00cc32383790cca1ba412a86eb0e2e0e145b19131172934de116863f23520774100860f23b50eee2e381cd07f608b436686932352122c81483bb0246016c25f80330c8e0de433286e904aa1bac69b863f0c064c442d88b609ddb180c31f43bb8b8e4bfc1fd822d0b0215b41dd91a9287e077477680df23b6183ca284eed845a077404980e5040218fa69bc70728662e521ddc019004e12fa0e6c33f0b8e0734138829b053212fc0168027045a062c31f82051dd907361a892a10b8e46a41fd86650dca1b741dd805100b60732629cd3722ba4bc20e6c22d039a51022e3c3fb287e503c2e383fb06a240a46298271280e502a6e4c2070895314e19f834f0cca1b9436e83bb00a2016c1e4816720664fac0c145c78b8e0fec6e48661111e314ca074dc98cca1914a0745c7a35240a41fd834f06a2511c19f85c704aa09c4330826528de12fc4478379005a4b34375946d157217e42ff8dc90402039255ccab90e0e2aa22e3c3512052199436e94071ef2171aa38c479281151be7a7890f18112ae63838ab8a8db215c005890f110951ae07e82a8a6b305940c54c09a6b23022a34d0a3283e00d2811d0231991519e0fc81dca8cb1924332546382c204829c9c36f23992d9637e939296b32d6497c8b64a8c30514116863f03ba17cc2db545f856a3c72477c8eb00161754477545d8d521a2aa2dc2b505bd07363079459039a18faa2cc60f0bdd515e16b8454a8ab183c31f54538952165c2dd4cb78da61c6a629d4231e812aa665b8c53286250dc2078aa8a85f025ca175451a0524d2c2fc48278dc61b74324904b0ba20644413503fa07e427c76282db208940fe81f82d705ba3afa81fcead05b240faa27c40f07b937b6a048deca89b103458253df83464f7aa25c30f059d37b62cd8deca8930c3c18a868aa88f0feca1fd43f1e81362618782ca9a6f34dc6c4539b819a4e6aa07d3ef281e1b32629cc5f18a64be4633544580ba198a6c4cd6925f23622a21c24305a1113e0c581670406113aa20c1dd030a07f48ed543f8c8a223ca11543d83fe476aa1dd1a90cc550be23d8034a837506c62085d718ad506e2ea941a957335a455c8da0a8071914345868f0d4e4fb684885209a6f500c69b4ab99a2a34dc0438d889553) (ReplayFast.packedGroup 6 0x48c1fd838106b62302a8fc66d12e15476a80867111f1546e3018944aa33122c3025517895e1812a8ac02d09bd209e06b8826a74b0ad49d25513851e0bdaa88c12f1ced543e21891f4a7534ea48fa550d877e0da479e550b87920aaa7e3cfc70e4d4d5e9ab84ad1e7554260ba83b2aa0f15ec11b5505a6661992a81c28b054953fe06a80d329fd54068c78976a9ff01dc22254fd812a024c21d8a52a9f7025c04a868ea9f306ec10a54f787fe0fd403b54f5908a260415a88c4a9e700cc0188378a9e304eca77c1610311381e25a8e071fd13d5601885a10bfe3d542fc54ed812a025c3a242678c92099c7f454eb8c424c4aa74c35f024a0e02a73c295030553961749254a9c7157c7d854e187fe01daa6fd3cf16fd055e0838156a9bb1f043e854db8912134a95ec079257a511aa6cd1f525723a2c21984351141535e66a812f1405535695e8078a9a713fc74dc0fb0a7a3a6aa68c28b0541533e0f78462a99b089430c863ea99704bc50654c987be4ae2a63c6291e9136466ab8fa71b21530e2eb94c2a05b0f2481654c599e23e9c66b54c38bb23512955c3590de210544878255255553061159378a97f1ab436650a78792429aa5ec151031152ee12a9252a97319b46a854b7946e175451154b5867e0a2415454b38de2107c38c43e582220f92243c4870be214a2a58c5ff1bd617e2a57c25b12254c6600f9318a95b03c4948421f843e00d2a55c6f90c561ca2a54c0850549529e2cd94349bbb01846ee435d86ba0e02a52ca67162a0ad45c3506d860e0c0c17d906c9bbb018c0338ddca947018407882fb0eb937666ec9290a94319b451e549da8fa10c47d2846f04620f7aa48c59328171bf40b385cca3e3041c0f191f081eb013407a532f82e64012972c5931f714b262ea92f8a533401402d85b4a4db1a5433e522d812a0c6c4504e8f837e06e4747514586120a028a0ccc5186a107c5dd50e18d0e0b322c6c58d059a0fdc7ed82769fe3152c2674fcf81d201d27e3c2610d6e15843944fc586360b4a7b3d1a90e513ce624986589e07040431f4e178cda25aa704c3c308dd22de45b812f10a1380e73c8ef903763c02700c23f0a9648b23d5c0eb037e2044781821c843308642e1c7870f550cf601c80a2800303ac19e820b0002500222ec5430fcd113e322844e88b7042c0cb433d8416401431f845b01d60004228862f043a1e143c1922f248e1d3c0b98e170679113ea2492ca867b18fc227846f07ea0814035816703220cf4965444f8c7e043c2e0806b0b66016c1fe83ff07ea11742e18de91e72113c2168321015200d48c990e11c1238047014e0980861e5c99780a29c0338249368e00889f3a2c2274f3982ce01da6f8d2950595130623f84c09bd34a542c64dd9a5320cc222dc45b037606dc075800104160f3c1fa90050c7e37ac6eb820b031617047e24dd79bae13ac2748df09baf37bc2768ff088b7082c802863f037606dc075800108a218bc2d283f51bd6375c7b3845b1bb21e143e985da9baf06dc6f581bb01d605cc79c8dd70e8e37a26ebc5a50f76176a22dc451037603ac6eb8fc70e8e1e1c10d81e508b63cda79cc1b72921116e22d81731e7137a66f48fc7807201d27b3c0eb1bde3cfc01c81e32816086a7aec0cd01c2161a7aac20103590ebe1d783a908dd000607e80009d0702340458e909487481c3c147898cc25232265c23d05ae132a193ce6d1cce4b9473540a9806600c41bc92cc8003082c31f800108020fd43da8deb293900067e383cf200a46f40b892c91d06082c228862f2942078410d87890f5a1e0c3a787810c7e183c13a900502e2052c30c91bd07a23f1c1e784fd091606ec7aa852b0aea12d40548fcf014a00047ae8327141a450452143279ece0c9c8a2867314090c9e36486c3064e3a9a7aec9b71416290452a867125d93d561e7855300d211442c386bf069e11bc8828f5d1eaa0bec19a54a1a00a05c47e383cf1e6d4b2629e899c9f9f06ec02180a49f8f082c0f184510c5e086c3c28781243e05640a8949d028a0f3c31f855309fa01a41c994a108de0ffc1fa80771bd64b243b582f91f8e14dc49385869f8f018c0aa810b1f8e3a9c7e754a18726154c0348343067a0fd403b861901c9527e839839721d152761e78186a937362c6a885d51b4d526675584cd001f003c00a91e88913122434f549780c601941cf54958a3a17faa49c6130bf51846308854f0bf152460df81bb1e3637ac7e4548f82ce062a969c05d25a609daa46c05d04ed52261e59488a91719b49d8548984de303c8bc8665072211fc02d81390069521e37c87250c4252162ac8520a9071b9c37085ca8fb7182c0cb92070fb55206634841f180150fe33194190a6e50faa3fc54f0d4e1a22a3ec223085e11baa3dc51f0bf11af61a786cd0cca155432286bd063e51e61e782a2a8ef0f14115846ea8eb0174a1754738c421fa2910c1f501260404910546f83ea06b2025c47500961ce2900c1f924012aa601d8109037203bc0cb8aa900e951b60f88462a8d3152488b52c981fa01a410392c8a8c7025418b80e4a88f150c23b84cca88304240f08196a32f13c4296919684a30b3c16582510d1150de31881e71c4d3d9608b83e48ecb00ec3b24ac78d0e3d924c4c0fb0a9e14e405880210a41238e322868a91a71a9436648818d4a1a2a435c0f100e9)))) (q (q (ReplayFast.packedGroup 6 0x36fc738845305fe03bc74c8e671bb20b5c34c8e6a9b9f36fc0778e710f6639b43608ebb0f523a6492392911ccd1ece1498e6e884b03bc22987b308491ede36083348f1f018418591e90fce001c6e7469f80de0f84072910505f20c741898e6b1cd239b411f92cf01e21e643db878f0cf21a7c73b54d589da535426954e3863e538aa95c2971cdd49ce03d84de8f2b138427984df08f239ca063c2fb05ae376406392728f2313d407887568e7f4a4c6df425d80d21e443ca92330e7e46640ac8155072e001408590f51cde39c4049829d03fe441473380e51cd60c4c12e8e6caa53141c7335521802600540aa8771259d1f263e387c9233247b40aa8011259d547e04683050eb554760bb8e6ea12b4b3484a5511830239baa80ce6d29eb0a7c737547785ae0cca243c559090d50760fa8e64945714dc51552af87c239f2922d2090eaf1d04949400380061d5a34fc55700de1b0417e91051cd608fc8fb91a10f32482416b87b70e82399c34f8677241a14dc7398e3d1b7e141e14e8e6e801b39842e08e7a8007000c00685069dd34abc7304e99851e39ba700ce7909d239f26e2ce6f02f236fc3d8c4eb1cf1118623081771cc911860ef81e103ce07947318e7b1ce205e42e08dbf1cf239d42758461245e491c92244618b823714735879f0f521184734831d051e0a4c1e78e671cda111411e82d707aa49ca230c5c11b8a39ac73a81791b7e39e4275809300d6380473f876b0e463a6422884611cda0cd435f87b09c03380477480091c21097611e82d704ba496c93953fba3ca086622981e504314eeea6380e4a6ab0d4407e82aaa283164c2e54cb39966175464e513da28231fc2068c1c98f3305465f840d18f130ce89e8bb9083e30ca89ec415081e2e8a868d141082a103c5d2509d8d660aaa811cbbd20452ede5de8bb7081e235c20a93fa976f4fc42ea8bb7083e30c284dcca7197217546644aeb95d62b442ea8abaa06717545488b24a05b2ecca598c2c9523175409789f2951732944fd812f165d2a1e5438a8b0baa2a42785d40920653b0e0b28188857f0f5c15f4ebd879240ca6fed19900952e3e2399080930337f46d3497183c605624b6c61b1e9124ce3b692330571245602e84c48fdb03a43f6491180a6053a47cc05b029d1d5e185875691cb07fc09048df844a18fa46bc40f082a2e82468c62d104e0392462c11d0359230e32b8cd691831054a0e489d97e631842068ca691135124436c6a90d9921669db8390908b223c25e482f84ca3d0232ec03309850f861f0882f0af620bc48a80852a02255c32e89290b2217548b085ad113a048c816465d8cba545c417483b8422472a417c8f9105e1974a768915005a00a400d802b202e25b4488850b0a5e245432e94ed12da142c04b84ef09ca44f2417d50107c21974a7689150bc6024401695230aea255c49485d925f2122c8a14719a6aa061232ec65d11be006c015886d0e320dec13b83e1079e0d3c42247198cba54044b186710e32233c1fe88588e33197443683e1003600ac042871904ee21541e7834f05551c6632e83fd11bd1976a8083e112c621b448a87192a3a222432e883b105e4ecc2bd883e8cbb222438c950112c621bc560825b06fe0e1436b865d0b5224a2444c86d1086258c38c8dd510dd21d61bf83850dae048c32e887189163d6238cc3f707c2114448a87192a3a21b44b185e30ae22392436c86d080621ba436c3e1012202541a382f707f2095442dd2531181211615580852a392096377841c87c30f8446b4821825e2e3a400c6550db50f8648a80d50192025c048809529da216c43883e10a5620044c088450a16208446194f5104a3af4202887510da0b7484e840106a921b6438880129da216c1f089151302142c4109253118920864228933012e0244014801b07ee0fec43a814f104a0284a884801922a0f84438885b01aa032404a80932a3e142c43683f506aa200452994fd081643444248f1111cd200648a94ed0a560fdc1fd8801125222747fd8820900320bc42a832b100121b648a887107c2547c28588c110da0c8c42182b528b61a0412a86412776199a436c86d056a210a436c9150a16025c04a91690d8242721f0d4ed12da25c4438884310da24441f083f511810f86a8086731d86095448a83d5056a01dca2d83230d8219f432086d70cc64a7c1f084ad0816064ca3b880c90db5404339887110860354064835511be0cac468886d056a516c8ab82551d86426c4444ec38cd612b447c48d190de1164105885b0122024ca9094ed01ae035404b8029003602540a786b7125220840978f0a8b5f04bc2d74871a9da2344135866b091612b44b6891126e6245242dd51711a1200604b809110e2216c400850b01423b0a468c8f92a0219cc4b8483591a220d2a93c25507823fd2436c3f7116202141e5886caa4b103494f509b8782025446f951f2a4a0caca9382b52135549e1fb88c0aa4b100c421551fa9da25b2a8ed51d12c5428e30192e49d2309548ae4915a146250a470d4fb0dc62d82461c84529ea230c48a48d792c6547ca804719aa02025c04a8f510d1a25f434986ed0e31234640488e111ae23444578e03856a230a472c94312da244446088e510851c6638c88c1081e237a461c0970122025404980a11d7a3a4428581931185054e0a98e02aa4712d479d552183ba) (q (ReplayFast.packedGroup 6 0x39a417e90e1050239fc2a5800e8503398403280c11cd20bf40668dbf21c2001c73e84ed045e1f1491b8e771cf646e41408e6b248a47da140d22d1c3a1a1c01388f50ae24dfa060c0c1062e39ac18f8e7f00ca43840668dbf1cfa1b0474c8e6706720a0433b86790f5239dc9238a2b1c7a39ca060c06d000e488c73b8327018239d2193c06d000e154419340c180da001c0608e7b0aa60c9e95780e4818301b473e854300ca43840668dbf000e0f8407285551cfe0c043e280c11cdd0c2e3e5874b25250a0617d9476818303040f88e6080cb019473641598a6e161a032c0651cf90316037951501c901960668dbf00ca01ac036806f0f9239a473a84ed1cde0a64733823b007a01d43a087c124124b3c06284d280cb10940ac8e7f07c203346df800706160a0495a80e51cd601948fb92090e820c9c73a854b056d0c9e0668dbf0f2a033439f428186160f840668dbf000e038c2a08281056e1fcc73a42b789da133a140c0cd1b7e0cd43e4415987c2001c13e40cdaa02141c73e80cd1cfe0f8403480fd000e05642a880e51cce118473e86c105f24384a888e6504764b3c8d0924b05ae1ea47358ebb063239c2066ce7d07c201a407e800702b2154407290e106465444732831f06360c847348e6b1ce2114c2838e6705460c9c26582b7072e03320acc0fd1cfa0f84a888e6500d2001c0ac8e7f0aaa039418f831b064239a47358e7123ee492c3d48e432a5105662838e672a560a02063c28f1cce1d243d68741249a031c73881591cc20ea41d641598e8249340638e71051e399c3a487ad242e07bc1d6839302b10eb634c8e6b0202390c73240c7819e0a3c73380e7000e0e9414586990472031c735424b84960eb41454df7a1c24a5a6efce6103de3ba26e7c6450cd10cd607783348f9339841f090e11cda001c03880650fe639d427680bd017202ec6e78e7b259601b473495210f9213326e7ce6107c24384736800700e201943f98e7509da02f426984ed0f8e1f2c8cc874b0756001403c40659b7e03bc732951d1cc2438473683111cd20c4c73880b900c91fc627690808f67079c933478f82ee3994318845304351d5e0038e7d07c201bc2a68e7f04fa39b42a28e77017a13dc739803f09c201d43a387870e82030c73c88a1225a399490686310cee1a1c10d8e6b08a2114c8cf8e7084fb040c13e471f863a0a2a007ceab001e1352230d52b1cd110963d98e68866b547473243038e3e1a1437442838e4a1b7434440c1818207cc23083a71ce10a06734823b1cea42943cc87cb0a963804269427d862a496212ec0ef00e908fe1839438819b05e47304065872e37dc8a2400780ca39b400394f51b7d01960038dbf2a22399419a8e6903be0bf4079806509c213ec27e8e751ce611cca4c933f050101960038dbf066a39a407080cd00ca162c11f825d1ce239bc14e81791cce39841cb8dde84bb081ca88863e847f0cd473482fd03be03840668e6f02f2097473040658d7e0cd473480071b7e141c733823b06460a8ca888e6501e60bf403281df01c203340bc8e61047e1ea475d8e7103fe081c7318e7b01161d6c12e82810a8a39d42638e76847f0cd473482fd243e492c14183971ce207fc3ab40079cfa0cd4734823f01de39940fb81f503f239847318e71072e109413e9199000e1d1ca0e42bf8d96162a11fc23f066a39a40ef82bf1cea13b4a4c83091ce254bc8f99292857f1fc415f8e77011e0cd47348dcf1cf608fc0ef878f1cfe0c0c9468ddba2ea39ca181c08f066a39a403281df01c203343a08747248e485c3bb92670f0e3ca418182fd1ce239b40fc820303fe54b43658e651cc2398c2c590f50bca18bc0cd915704351fc615f8e77011e0cd47348dcf1cf608fc27092930e82491c90b8f292a5e39c23abce6321ea4c1215fc3351cd208fc0ef84c709c213dc739803f0eae39fc15f830305fa39ac73686871ba10afe19a8e6900ca077c909808b1cc607f40ff82be8eaf0c2c001423f817a373c73d85490a8a39d473b823f09c2131a11fc7f11cfe02f46e78e7b0a9239d411f87569b9f0cd473481df040a081c730931b1ce11fc605e80c5066a39a40ef854d1cf6081410382bf9dd239c2140c0c5066a39a42a482811cf608141038e61072e39c211fd217249a02f419a8e6903be0afc738823f1cf6081498d8e60857f07e410181ff1cca398487a87f0847f02f406283351cd2077c07086030a8a39dc2408ee903fa398c9348ddb0cee39ac11f82be866b373c19a90e181e603c473295111b7d0cd68f481df01be39bc14b828f1b7e39f47338061253a48a43a48e7b0f5a54c473882ff24ce39dc19a8e6103ee39942298e4323ca1edc73582d51cfe092487043359cde0a5ca988e7d245239ec8f49217066a39940fa90f5075554c68f492172a5f077c10181ff1cc243d40aa51e98e824a748f447b786021eda94ecdcf253a037c07892910d66399a94ece992539507603c84f309da39cc8ba8e74a53b399c94e8dce884b07dc0fa8424a53b54ac6df803d072603c439b8741242e54b473783a91cfa398494e8335283a398aa96c20303fe10962128e60a453081410381fb1cc20cd473251e9aa5636fa6e7c7b31cd90cd63d98334884b469c73143359b9e39fc6df80ef1ce2077c07080df1cda0bfc22991e90726109491487130f5a0cd435f86baa3d3) (ReplayFast.packedGroup 6 0x47da1d0c6290741470e08e81b2a373107c8df519f8276052401a504183c24102063c101018d2aa60f08aa88f930f3c3e44dbf807e36fa7aac5191ea9023604694a2a1b700bc86d4c5383d6314a8b9c54326050afe08182be875318bc1d4400f8206003a3c4c2470f113f3e01c8fcea2930c4c9004ac78ab62b1a8a2c1b9288144b60369462a2170f14a3e479983921e6287ac6f9298d3a0e0448e82a1c3164c94c41b583fa06d286dc01d283d10ce2199398a14b191c8fd4f8d8c4e3e32850c90d08c503fe06780ff20d74274154506389ee3de23fac0f70fe9411e02c91c2a08303aca7c433d85b20cf2812c3fb080e36220acc54f02b13fc60ff91049faf17d48c84fbf86361a1c78c4f9981da41ac0514b8f89ca2e3a727c6df1c9d3d2623c920e930b1c1436786d30cb226141c04f338296401249ec7030d9e24f2720c6211c82483433f4f2b8bb218ea4a0c7b5128118963128f488963052425885b89e530a2435b4ee9832617aa770c975145619fa063c555018d3b1e8fa80c725713b0680285931cf216d2333c2650ccd3aee18f82a89d5f122c443421981e60862755cf030b0d36b6373836f06e206b46d6465d8cba09da62ec12f03812796a128b1713ca31747fd8ba89b6f36dc34a8db4857f155415f4dc381d200e439b8741242e1f042a48dc307550b8e05082e2823304641bc4e9985ee0fe47e24e7f8c8a25ec0ce4e7d8d1e1a2418d86ba9cf728ac2414e79a6ca18fa73bc35b070539d683083d720dd39ce14686cc885310a41b78f3c9ce3050c46e4e6f8c423caa736c6210b363f5a735d1c91f1239a631884569ccf1b3463d4e65a292196a073c0e70dc65252731c35b27713986378841506b21c6c1c08607204a5094799944e9cb712542d84e4383321a3a10cc2191d7538f6337866d1a2938760f182149c331b941b98371271938468d494ab07bd3806256866a9bf3257c825816b244d00362a3800c99430c7493c4c39805e00cc9ba8ca109851f4e61c87068fa31a9472a40c38bb61f443e987c10f0a133406180bd042937de2a48631099a53742ed47a78f4e1ca26efc40d083e324a265c0f308a60f5c2654ddb811608f490890ca8e1b195c03c870d093937162a785209b7f13c4a1b924904b91d9608487649b67151490c4c279c22511a4a1d0db0b82438a49fc1f9046e033c222491d8192034c11b486b850e473242cc11522151f2611891ce8f8b0f24144842d27fd1ede30a85510b9d1ece1e5814b0b6e1b9c2cb859910b11ec63318ffd0c8e450a3d4c4d90dfa164c25884f9281253c48e691d300691e9608881ae8f3304440fa81ae8f2b014c05847918ce21c223c7c5a30b4209a23abd4150dd11d2635287928e7f2ef461340098012386439f86711b491cfe70c8db68e7700cc16582d10636247234fc3f10be5199e3fe86668c1b1a943934541867e52fa283d2db181e1ff4409937089a3058c1b79062899f1aa47df43c186d20f040a38390898335b41d4c4c107524ae2260c6ed1b0511861b483c123990ea637683a91b05113687890a907ae3f321d4c3a90dde250c5fc8d6d101e47d469e8321075a339c212c5d70e110eb68fa84430c2e36ca1d4c6ef07c20eb41d486ad0d562fe46b6893f23ea110c77043ad8dde19cc1f08bf91ada339c30b91f50642110c6d943a9844235ba1d3c09700da0c7c99e4397812e156491e406580ca3b1c75782d71d810ce67ed84c10d110cd61ad825b28be0ad472d81bd07050c9e2c98b90862f12ac2de42fd8d26238a15bc359251e3d02140c2c910263ff2073c51d0d1d0336992853e818f0c8492740c1872e1cea032c06521420b6c823406585ba0b64820401583fe519a007c31522e5003623a91e0801333f491a8df91a21001e13086bb0ab61a3a001c0030202001c73080cd2371001e0018103019a36fc7368e79000e1e4473e40079cf203346df800709ea39f2003c0cd1b7e39b46fb87850fb2002473a85c11cf639e473680071cd20bf40668dbf0006039c0678061020239940f386310f66086c73b8e6f08a2114c73883a7089a1c4c3068757098d002673680071cd20bf400487410f82482470092cf002a1342004c0cd1b7e000c0738dc52525001e736800301ce03346df8e6f051e399c06392908007003c0048e7500de01940608e6905fa03346df90e100c2001c2a880031cfa0f84072831b1cd60234006875b248e38f46ed400d8006002473a806f0aa2001c73e83e101ca0c8400640039cfa000c73b808f1cfe002473a8551001e01940608e6905fa03346df90e100c2001c360869f1ce200347cc8ea7243610543d287b6801b39c40f781f30019000e73f800f001239d403280c11cd20bf40668dbf21c20a0473884c709c2377c00185c103e639ea140c0091cea154400780cd1b7e001c34f8e7c801f002473a806f00ca030473482fd019a36fc87080070a82003c6ef8e71220a39ac8ba8e73007e47f439b400f8186002473a80cd1b7e019487085c11cf239ec2a68e7f1cfa4abc27a815b1bee39c43c2878f1cdd002600780c30011003e0668dbf00ca43840608e6905fa0adc73e4009850201ac0078543001239da007c065018239a417e90e1001d00260668dbf000e488c3d88065018239a417e80cd1b7e43847f88e7f063639ac8fb879924121f2c3a084d1001221aa140c0650182))) (q (ReplayFast.packedGroup 6 0xffc1fc840708060b5430f921106ba1f7c39f88d711a222b246bc9fb13ce39844e948ad915a1754a0948ad9cd627ba39fd211115a234438d86030bde063c39f925b2826175461648d1977a2edca0948ada36a349c5de8bb724891f7e3ef88ad236a2ef45db8f88915b26e492585d513591f7e5978f890baa2c8230fc40316ea066c37e83f9080e4fa430f89df1fc2315a30fc19b0dfa0fe49f484070c3e3f84519461f83361bf41ff8403231e0fe420392110dd60d7464d88d7244e180c2f7818f24b50d761ae8b7d1476353c9f48fe086bb320c1ae89fd16624bcc653435d86ba20f4512435d8422504c22b85d51139066e8c783ff07f2101c908859b080632dc2fd860303360d7464192110c3e2df44dd8b3116c608449c1461f8c3e28ec63990c91a9d187e52692f3194e3184914901124c648d49b483a38246429a1aec3ff07f2100c2038cb725be166c2fd819b0c46187c9089005027605248f085b5024650bc1d1929523260d74598926318750d76201840707f20d744dd926313d10d7620183f906ba2df458d8b0504223bea1aec3f906ba4fa41c0435d8422071c04c88d08337166c65b85fb25be463c1ff83f9080e484420182d503360d743ef91e10746213c5818e631755213e30192ba874752442e0881f0b3616d402d847b16c250246f686232422483c909864d20160e8c4aa47dfa30e2cbc3bfd137103d0d762cd85fb231e0ffc203840305aa0d74933918686bb0fe42018407231e180c1ae906514950d766a68b7b18e2432451c419b8b3632dc2fd860306ba18cc1ff819b0efe486c1ae477f8336166c65b85fb0c064b7c1ff83f916c2100c3bf8b07115a47243bc840b172e207c2da949108f6016c2e0940919711dfe3ef835d0336166c65b85fb25be0ffc1fc84072422100c3bf85d923c2207c2da847b00b6498c2cd85fb0c3e180c96f8b61163a483c80591c90a46107c3268ded15dd1dfe1ae859b196e17ec301863286bf44dc802435d87fe100c0cd8b2507f230c41ad840713e60d747f08c9a86bb30c440f812324c62c920cdc59b196e17ec30183ff07f2101c9088403033647dc0cd859b196e17ec311860325be0ffc1fc84072422100c824859b16c2213c4d28211239218d420584150baa2bb49348b0d292204ec0a48605090236b401a8345a3a649f20cdc59b196e17ec311861f0c060ffc1fc840724222d8420191c90892103c98891e10d26451c0cd8c6f0d2a19b463693e718d1066e2cd8b6108060ffc1fc8407242232dc2fd8f8923c2187c22486230c06463c9888693228e472420c840f082a1bb496f850105aa2ad441e8345189e120462d85c10c064724205859b0bc6207c091838106ba1b5c1ab835f0dd2066c3bf928505721a045d38cb9877a474c9074ba7974e19349074c4f881e166c2e68cb91b42402c2da9517091614bc6274345881e105465b918f0b36101c1fc83ff068a17346648da182ce2eda664c81f2922048c7c289bc9973103c61e949111810d1620792df098e166c20183ff07f2101c90885fb23c2187c3118c5b2a2e31d41a28e66996f0fe4203818f24b2180c6f58cc91972368465b8f89103e49e662d85d518d549a68fb89a52022175440f8b0c9b4333241ff83f9080e484465c92590c0637ac20192691b4247dc7c485d5103e2c82934c9f31f12175440f89ee9b430ffc1fc840724b237ac6648cb91b421bb440f87072437175464f4da198620d6c7f0881f193532e620383f924b237ac8c783ff2422100c65c8b1b18e6207c90d4cb987f2101c92c8deb0c06463c1ff92111b4232e440f909b0c65368666483ff07f2101c90892591bd6180c2018da116fa26ec80885d5103e2d8a6d0c3ff07f2101c908925304aa063c78e82ad06b649646f5881f149a101c7f092290386116404c832305ed332620383f924b237ac0c7918f07fe4844201926914ae36845ca8cc90422207c62e8d68a4d30fe420392591bd6180c0c7918f07fe100c16a881f24d231c48c389e71632433c62f5269a4ce32de2078cb7289d499e5459263165d496620383f90f6a493e2cd85ca9907295c5ca8c83219235a2925c9b91f1226ea39fd24b17561cfc92d524ba4964974a198cc8a497320c8c3932713cd49167c49161175948f620690c0a46f103c20689d4a423188471986f90e523ae490845b18922174c2d8863b037e14d291ad425113a115a90ec6e512a917262cd85c8a2fb1b941b9938c86770b9c19d917d0d190e8e37e937f241a3e7c1d185cca28f0cec3664d2784225092690cd2714324bcc690503d96e626cc1088b269d731bf42cd862129d638cc3949147088217e42ad87b51d721a0c81e921d0ae21ada914cd4f04222892913cd4f25762f9a90dc9e918c24bcc64145c98b9217e27aacf550906183c2b785c8a433166c3108e330df21ed42e552138b364014a4884c7296148460ff87a691a30d1417b430986120c148304345866e0d14468520f8b362d84802913f233e48263f792e28b93166c2f787b50b91480675c85f8a3fb06e4a1251fba2ea4ca28a3c59b0c4238cc37c8729228e07fc46251f796222c948248b7ca3d327d40978c9c98f335649a68a44986730cc63c51e18fde4b5289fd4590c1e44fa4a0c6211c661be44a051cf8d4a53aa4f0c40f24b51dc65898c5918d227849798c7687b743041ed930f0ee2) (q (ReplayFast.packedGroup 6 0x237c31f8f030c5e066c0bb81810b9e1544082821b01820a3c14ec48122f615bc1ca428f9f0e3944707908e84373e3c72c838d212d0416191912d2a25030604585e50a8a1d8497d80611bc100e617f8ee71d9a05f40bb818100063a246e5930f01e2466497d87470a8a15349358edf1dd60e9c75b4037806e00e4766895f0c7a00e480a81e10c2a185c30c86030c5e066c203840307f20ffc16a809113120bb417a82f31d3603ec0608069009a039417c81051222061c0b3844727ea05e4789894321aa427c82290d90212011c0dc806708e6376a082c2f903c200c40828161030e044c51c844727ea05e47b08063053d05e607983310b86086a060c18b031a05844884039806e18f430a86170c32022c4af862f0336101c201803900c203040bc8ea91e02262417682f505e6244474d902f200e3fdc8068105204e08f401e90eb295905e631786190c2e185431e8037007203040f080ef02f20a74744930f0ee6487c8cc91ed0f0a1d1c10d828f1d8a0bbc9488eac851f0fe41ff94ad08a63ab476c82eb051e111c75f8f5f1d6d0a7631e803900e2185c01b862f0c3218540608179030a01844af819b080e100c1fc83ff05aa02444c482ed05ea0bcc4888e9b01f6008c08280e505f20a7c14e924300c2022c7b9911f215e4144888930f08ea08f401e931c853f022c84f904521be43647b0823d1bfa4c3a14ec0ef03c2114c10d8dd90f0a3d2c14bd21f261d05e61fc83ff02ce05cc22380031e3e0bb417a82f309950306038819b080e0fe41ff8123021200ec0c2806b02ce17040c8844702f206e407780c10f0a1e0c923920700ea467411d8ed922323a6c2739110847748dc4d289fc82f3022c815902103d63aa4030840713120bb417a82f31d3603ec07282f9205e401c7fb900d204e11d42a1823d01e2480a060c1e10372389a01cc0370c7a18bc14e817901824664987803882f318bc31e8037053a042430b808b03360fe41ff87850f061e0490f9207261e08ec0dc829702ce05e42238dcb1c7e0bb48658e1e852f101c6f08e8913120bd474d8f871e963dec23a80470e5e0a5c7a940c18c5e18f401b829d018200e611d81e103720854079803902f23a241798f60847737ec0bc8f4681831e840848123006e18f430b8619011618bc0cd840707f20ffc031815103d2061411d829f13120bd41798e9b07920a5c22380c11daa1e5c8178ff70096409a3cbc215042e03cc91b90d4853f063c1fc83ff05aa3aa40a9821501e63b141738ebf057249dc76c423b83d2048c0c7862f04763aa40a9821501e63b1417382ef1d7e08f4756423b824605440c281e90c5e101c1fc83ff13120bb417a82f31d360f2414b8447018208ec7fb89e7208908ee11e823b20cd0a760cd829f261e487c8cc8785053a1e5c0bf8dcb05da0bd470f823d1c091e5e00182ed05ea3c3c11e8f04853b0a7414f81e90216018c04589e502fe3c043cb89e781e608524f2c4071b96262417a8e9b1ca238140258e468f2f022c0c7840702a6262417a8e9b1e5a3c140258f24853b00e40bf800305e63c4a01ccdcb05e638a201bc63d12be18bc16a8037053a06ec0f090410f1a1e140208039243e4c3c14fc29f02e605fc6f0429f9dde05e46e9429d8c7a18bc04c818f053a4c3c7a3817902e637ec0a98dc6853b02640c7876d13ca1d3c0bf829f053a054c80687971fed00de01b89e694731bf49058f0a806f100c20382d502c240540dd81e10f1a00dc020814f1e35257e0cd840707f20ffc16a90051d8218146f5863d1d36257c99781711f92405476681bb27f9257e30282751d8218f48028deb101e18bc4af817f1f92181431790051d82203c31e827512be05fc74d8ecd200a05fc760863d0c5e279e7b4930f243e1e148209014934b107c4df495f9d3626948ba9491088e257c4f2930f1bc23d1c0dd8dc693cb487c8cc87850e8e410481d8dfa92bf257c6ee8ea91d123b7c6e58ed91db64c3c0778543243e383ca8f8eb70d323afa4d2ce9b1bd63e6c7f38e9d1bde03ac01c91751bde3f8c6eb8c2692bf07ac0f48f728183022c0dc81091e8e40848178ff7204e3ffc0318475008e0302265cf051e1e132c78949558b2645dc2da48d78e5223460638e8a915b082c77647df8ce61c223bfc50b163d187e2c8900283370ffc1fc8403080e463c0cd877f06ba51643da818f0c1e120c908859b11be3d544af8f030c7e48948c585cf035a48348bb92210416007426382c1289202c42bd868b05ee198c34982550c3e32944fd8c5d165d187e30f89f7205a112462e93cf164d1dfe1fc819b06ba101ca2c87b50c1e120c1ff9211231e166c2018f5512be3c0c31f92252316173c90691772442082ca3784c70582512400e857b0162198c17b82550efe320ca128c7c8eff187ca1289e518ea112230fcb8d24a631fa1aed13f2009066e1ff83f9080e48442cd840303361bf41ae861f0fbe1dfc45688d11cc61de44de48d1a1a246d2456c9b5236a10542078aec8eff0ffc1fc840303361bf41ae8b290b361dfc3bc8b968fbf0fe40cd86fd06ba1f7c2018b748fbf166c3bf87791741187e1ff83f90806101c1ae92110c3e2df43bf8c728c3f066c37e83ff07f2101c90884030b360d7489e861e8e7f513458d461f8c3e26ec8da8b308c3f187c3bc8bbe8c3f46d43bc89d486bb066c37e86eb231e) (ReplayFast.packedGroup 6 0xc4010814e85eb1b9437192d083031bf40c0428f849a101c20183f907fe53340b382f5051e0304177837329060cc430a820b01ca0a2445f93fe81830064011806901810cc60b38187291e0c16027814e85eb08cc07e948e85df3cf48e6831d0896234495c428f82ce1bf4870880f0c0a4b8c90e829e849b093414783ff07f24014091926318690bb62608704852750a4994428f88060ffc1fc8b07049a463c597885510a6203c5988605051e2cb4149885510a6203c59890e11d82180c8e4841f15de0a7ea4894711d010a4e302900521c211fc149810f0af61ff474b4293a3f61812147c4490ce619b458e9517164d09361ff8c9f231e0ffc1fc8403080e066c01b828f052618fc10582d5049a0a7c17691871516472a176c5d718520af458e42b9832604bc77a424da99a0ffc1fc8403080e066c14782930c7e15bc176816702ee05840ba857b07fe489431f85691e060fe4201840703360a4c17681911d8e093415c827522f613fa15cc3f903223ec416092251cfa0cec34690bb29c60aa2126c3ff244a18fc2b48f031d8e0fe4201840703360a4c29282b90dc61b9436e90bb00f613dc139864f2326093415342738ffa09cc33542b98af615a4203840307f20ffc15c42ed8af615a49128f030b9e462c8bd82b90df21ca495c910506420b9e34786b6857318fc1058e7d186a27dc0c98c5d1d961dfc5c3429393e20ae4617428f8c2e180c0cd840707f20ffc17383ff0336101c201828f052627c464c82b9a1922c8a149c28f08060ae48e28603080e0ffc1498591194a2c844f781930bda140478e82ad26221a4c33c930885270a3c301840707fe0a4c77489ee85270a3c15c91c507fe0fe430c8617039a059c37e8292853f27ec2eb89ea8527180c01b840707fe0a4c14f85d71dd227ea14fc40707fe3ba44f542938336185430c86030ade086c2b7840707fe3ba44fd880905264c448b282c110fd0a3e15c91c507fe0fe401b86190c2e07340b386fd0c2a180c0cd82d5230e22bc6178c2d0bae1644614856f22ca30ac10d916f186e0a3c160840b053d0ae60cd83f90c2e180c20383ff05ce101c1ff82b905da08ec8df89be85db46e45da900f17650ae6203840307f20ffc15c4297852e1e12173c9fd187632c48078ca6857b064c62e42b993ae2e5c5838ffb18590a7e347868d0dca0c7c93e429393e227e489089ec851f461c8e48c3a843745eca1a85cc839b059c37e806d00de036c2e6844b0dce49f20c0c5cd11560c74727407f82ce05fc03f942882ff0354a048a3882fb054c95d817995da26f40978b9c82a72c6c4f4812f18c10416582808d93aa04bc5f9404384764b1a01cc3f907fe434201bc3f90336101ca6681b1006e3f241e483f90336101ca6681b1006e00e41798e9d05de3eac021862f07fe0b5495f8fd5011a3e6c0f2878d01d6054c0b9817f05260732046c03707f2066c20394cd036200e41738fbb1faa0c141798e831d3a0ffc742817d02ee06047f78ef91e7e173c72b8def299e018c14e80e9243e02347f340c1829e062201cc3f90336101ca6681b1006e00e41e48fc880730fe40cd8407299a06c401b8fc10c5e0ffc95f8fd505fe3f2401c942b1d0a05f40bb81811fde173c72b8ef91e7e37bc14e846300c603c47f3921f011e02362a2875a80730b5417f80391f3605f40bb81811df23cfc6f786b523e6533a01cc1e502f100de01b863f007202340bb90cd006e18fc046817702ea05bc0c782f305aa4a8c9fe408d818200e401b88df1e06063c4af862f0336101c20185cf1cae0a7404683370b9e1544912862f01ca006c01483e1029e45347988f91229617942a290a0818300e401b92250c7e3c0c317819b07f20ffc08285cf2316154414e89070d1e02348a48dd12571023687190df01823d8201cc03711be489431f8f0312be18bc0cd83f907fe00e408285cf011a154414e8f87120e4c3c85f877323da4c2c1c9821b08960c748d6908e8437154476383e1229504160b3819102b64ae4223408da44a173c2a8890704360a3c7c781ed0a8a04143ea808d053d0a3e91285cf0aa2241c10d82fb23161404347819b080e100c16a81e9261e1db43ba919924661f84082828f0572023472c8181220d0ae62a3850d229e0af4063819310450a3e987876d240e07a40858197051e151c8a780c7003600a448d885f029e04bc797428fa61e1db43e7919903d20bec97d808d01da3964773899d1d3614ac89a84750a21086e8638f5b018307b41984039806e18fc317819b080e0b5401c898905da0bd406081eb04360a3c1c682b9218e0cc47ad438da0ba3d2c198c5e50a8a243498742b9847a0ae43cf9247243e52b4987829f9bc206047b4428fa17e415c7c3823d12664c3a10dc17702ea43fc17f81eb1c6a01840789107011617942a287608183448c88f90af03da17942a2860b0fba1f5490f808d261e38fc0ba8f72807300dc31f862f033600e489181ed01823dcc2e7930f053a1dd488f87e1020b17942a2860a818305dc8764039a3ea00dc46f863f1e06063c0cd840707f20ffc01c80ed018222e4082821b1ed205bc88392a30bca08ec4ee421b85fe4bec2a29106820b030401b863f031e066c16a821b02de05d487f8275020a38d487b92a3250e43ea082c19b0209086e01b819b0b9e041614e90fe818303b417f81eb006e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x70e2038503038604bc2af8f891499157e0e1812f0a061c24203880b02620f6c503450d880e281a1edc4070ce219cc52483e1080e273451e81671f460f24135834707764d54366844307bd070e0919005080e28840cd8123200a34f40a983db024640140a980370336101c0e1850d1a72064c50e450d806e101c0978a32838700dc203819b02a604c44f0925b0816070c09789c9144e28ec37e85910e52180c2f541c382a6066c01b8123200a101c92d840b13c204c41fc8be71a9e52ac0d881c30416114c0b383c927fe539c7de45038a06048c8028407006e535c2eb815302621bfc60481670386082c1e481868387066c01b84071a7228740c981c3013211642038037143a066c69c81930646494c9708f1c8a07048c802819b080e054c2ea85d913fe334c1edc193073732f49298f1d06460954156833ba2a20bda0bec40b0e91054e091900502a60fe4201819b02fa2c3c586859106760e3624585aa8677100c1fc8407006e1bfc19d83f9080605f4586819b161e164401b8b11071a17a4584438d87f2100c2038131074605e20bec17d07f2066c203812f13ba164401b89df080604c40bc815302461bfc85389d9080e100c1fc85ab0bd2122c19dcfb70ee105f61fc8c5a82a70fe42018407006e04c4091900502f2429ca0d4131806e101c20183f90262054c8b085d513be04bc588415387f2101c098812302a640144ed415387fe0fe4201840702620cec1c98123006e066c8028c5718aa08448b0941b071a05947c0893f295605f43038152871b04c41c9840708060fe41ff86370c06181c9858f4502a50cee09189d7160e04bc8028c2c853b401464f424d895a373a098c03707fe101c03f812308064584802903307fe327a082c607239101fe206836100731bbc19d839a806f066c203840307f20ffc16a8037049a01fc8c78039020a1034286855f09960ae409190050abe0f6c206829d071a28942d4813121824754317856f1432115c3c68534853b0ae4091900507b61bbc2068447025e0a74a66923503264d9c22a87050362082c92982790646140c12a94a91d3633842778fd087b710341ed45c38ab614822afc123200a0ae42af859d1ad204bc52b459da84a082c427863e8a1b00e4082836107fe0fe403f82b9231e066c20384030a1a0e042afcb9516de26e42a3c19324b9143601c824d020a10340cd83f907fe01fc15c840708064b641edc3db0997115c456904887b710344dd92ad16e10606824860303010cee1ed839c866309ac1a3866b0d9a2dac7a082339d363a62082c03907f20ffc03f82b9231e09342018105066208cc2a390050b26181473c860322c508ce201840707f209348c783ff00fe0ae401c81050662132c11943319f3a2c62119c33b08060fe4082824d07fe01fc15c80390466533419886030c2a143422485479f3a2c6a286c69307f20f848a3850d0a4b1b0422a450da5763202198c33104990cee201840707f209341ff807f057200e4265833b0c060cc2265c4150e7e22747fd89e88677100c20383f907fe01fc15c80390e3a2c6c4f48ffb18c104161fc824d07fe01fc15c8039080e100c091900502a6105442783308073093419d863f0416115c0cd83f900fe0ffc2018407049a463c08282b900710cee126840300fe0fe41ff84070336463c0828bab05722eb430191c900730fe401c8bac820b0ae4082840f0302180c19d904913a62ffc0c989e0867747245814331a25618fa15cc6f90c2e1ca474581f90f4d041615c8123200a041215cd263160908ce03f824d0336101c20183f907fe006401180d92552489495f861704664b9c0a782ef0662200c43e884b1122223420782b88663213c91242ef919622a4415894b05cf103495642bd80d601a40c44233a44a185c30183f900fe09344bc92bb10fa412445241cd8016221495d890280ff059c37e807f0c0a45d496b407f80fe1bf420383ff039a0af47428232857b101c1ff828f9d0a173a0e6d4cd080e100c1fc83ff1d16073419842338b9615ec2ce839480ff01fc3029175292101fea6681670dfa01fc30b872925723a2c2208f03244a173c8c5922d0abe488c173407fa99a0a3c126840708060fe41ff81cd00fe509410583308303060431f407fa38a08cc0918037080e01fc52b90a7071901fe1ff83f9299a073411981230806066c20381b102ce0a3c14e81930792061c0c4820b057a0bbca41807f1f990a766a1812f16e108ce1ff83f9299a0a7430b81cd080e100c198823307fe0fe4a66829d0c2e073430184030336101c147820b0a1a132c19d9263201e2dc2286c29d0806101c0cd828f0c2e08cc10583570a1a0e044dd438d944a175c50742bd905a24e44a682bd10f508ce1ff83f9299a0a7430b81cd080e100c119833187920cc2139c2730cc50cc6198802906e60bba119c28f049a0606105942480ff08cc1ff83f9299a185c0e6861502ce47141f080e505de0604372807f08f213643318008853b0fe40cd8407299a059c147824d08060ffc781863f244a3ee42e794832316082c2cf8551053a151c292840f071a006c06a83e1029e112c79045478dfa1ca495c8441220a0b9a292c4cb0a1b498c8e58b70899720b41c6c3c905dd0cee8e58d42851f4714203840307f20a3c40388c910a20f8422488cd0e0a203c36988b707010a3e1e4828e866f) (ReplayFast.packedGroup 6 0xf4c1e5825500de01a427f848b0046243c43b4023921e21cc91888668033006406083cb00be009444c81cd019609dc14c825500de01a401380230af61fbc31a88d30c9e036420384ff057a16cc1fc93f2819703041e5825501960366487885c819701bc034850e80bf0304036806b00d2008c00c80cb01b2037406d83cb054a017c7db84af0285036e06e80d9039a226406083d308b224bc49089350cda036a22cc0c107960f4c0358069030a048c22c90dd10ad1166091806f00d213fc2d984590ef221ca22ccf9d10ee19b44334143829e061206ec20b11b601b403484590549036e86e893481b3032c06c80c1004600641e5814f0579036606582bd0af6050a065d1bd019603641a38dcc81b3032c0e688db0af6382c44c80c10e320f2c3f7863507f6236c06d80d9088a22d43069157056a24aa065c1cd01ba032c0358069124a05149158185045a162238cc06b00d220e40a2871890af3e7443b46358fde01bc03592d50b9d073631a81cd12e518d644c806f00d6173c301863511b64aec4bc46358dde185c41e895285df02e403a42bd81b2032c03580692a0e06120e6c3d30181050e0a592088183073417780c101b2032c037806d00d6215c15e82370246050c42e87ef0b9a393c7ce888c85df0364065806b00d20af40c58145046d0736034806b031608b4037806b051d030638888db00d601a406081cd10ee0bbc895818a85df01b4035840b0766229420683f7118d073631a89530b4a22f415e8885028601a4035818b00de07342e788db0c06102c8fa860f07ee0bbc95d9430839b0734037806b00d223147b190e91c5a534c7648e851b8643ba462c0db01b20fdc22248bd8c6a22f44a94635918a1754037806b0c6a173a462c20b10ad030603580690182048c0c4488580d601a444240c18e220dec2d2806f00da01ac03488c50316030411687ef0b9a393c98b48c580d60dec2d280691316254c442c8cb0315215e03580690315073638888ff00d601a442b88eb039a23bc99d8188839b22f40e648578016231444288570579232e11680c08c6b180c31a48c580de52420e6c06b00d2062c00588850e2223fc03580690312048c42b88eb039a08b44778f08839b236c8c492250c06185c0e648578246052c7ce8856917f527c7b748bd80d601b4727806f2726412c30b93e0916f12bc7fe48af869e0022456c71d225122a6344868f063637c2448c36106b62be243fc2551c0121f686b85b3208d214e37c83a10b9921463568792909f110ca55484b8df24f0c3c986cd0e4a10fc965482d9c2246a43c9482b9b1a0ad4634482381263fca40ec773159d17c62f885592869112e06983f70895202e37e85cd26521b9c10f4809a2be16ea10fcb65043d201e033854b2409200e2d48df68fc3467c2dc47dd8b52012424e45a38dd216862d185a10069045608a8e2e8fab191473e47a99c5e23e433447a197264bcc6b342c38c9a0b0c34547978d321a2a3c6c81d07e51dfe3d191e707690fbe04a8e5c847707fc1f788c48087010c11d89e88cff027c33f42938526462a3b9c5d70baa2a5a3b8d369237e302239fc03b01de1cda397c1030b151c766db8dba8d6f45cc95b944684e709cc5b588128d6b156c7e1435f8df6184c394429f97221b8c7f4419b86e64b4201bd18f080e04c452580370262463c35a83f9033631c4864835f1a99066e098819b231e1adc35a83f918ce0d6c7f0829e8d6f463c09883f90d6e064c63e46b78d6a0a7c86786b6853f1adc10881310336463c1fc829f1a82317c0c983f9080e066c098918f07fe1adc62f871d079217b401b94251f2635a40a991c68e3b48f45f8429f8d6a0d7c1fc918f0262232446385930d6e1ad480285b50e3a0d645d5829f081646d238ed1b70d6908ce1a3826b1e8208cc36646b787fe04c48c78cc28d6b463c0988403171508ce203826b1f6e2dac11945e98b22064c8e085ad0c62472a2afc35b07460e021d0c6f908f20e8426f42f7810a523a0b6c1671d7904c60b682f70262498a17bc03707f20bdc635455d895a3ff217bc3f905ee04c40b68b770baa316a17bc3f907fe30d41fc840713c605b40988b77042205b42ec855d05ee116619184588abb100c01b92090aba46d217bc3f9012a02441f088b105ee545c12a8e651179157620585930b6a40141fc816d053e1de45d24345918231320b6c40307f22c5401b840316ea066c2018b69026205b48e5821107fe100c594429f8292164c37e9491053e11e43728345233d0f6ea4887a90c09070e2c9949125ca157499085b482db100c20389b482a707e4a5541318bd2157c1fc8407033605b401b86ff080618e40e18f4f02a604c41e48fc903262da20b6c1b3023e00c40b641318386100c42b80370dfe18e47a78131080e26a47c4870907b626ea2f6d1c3036207fc79e45e98746157e0e1813108062bf20b6c1b101c2080426f816c8737502401a864d1d010e36338893c8387048c80283ff0386327c1ff819b080e070c09789f10b2200dc20190330736157c12a838d0cd5157e92981528737070c0988123006e066c20383ff0736169409791e913e627c44df85910bd2429c4f5439b824640141ff8c9f0387054c0988123006e066c0e190050abe04bc1cd90a717cd0e6e1cd8193214e2f922afc1c30262048c20390a71399140e51d85d51449)) (q (ReplayFast.packedGroup 6 0xf7a2f5ccd9231e17aa333c3f70399190e32593968bd7190c2f58667191e21cc64846678ca6190c0e686671a221fbc67c485d88763cf23f7ca0d042237941fc8a9c8ccf194c32181cd0cce282c67b92f307ee2d02333c5eb0c86199c0e645eb9916340c3298a050c8633c49798b3b042234046f285ea8ccf19b4845888d21ba3d3c604843b2a19190e00586f90c2e4ae432188cf11ad190e0058643039a47d421f843d0c2e4ae437c866712024f02333c00b0d26073492886670fde23f446b47ef8cda4e2486e83f914dd199e00588f311ad194e1fd81cc8c874ae430b85551d5517c6309949327ae17f20e6c1cd128210040e68941039a166c37c862128e6067c26385f08c3f1a9496e87250dbe1b7437d85fb20b622022f8d04b0f4d0ec61d885fc8bd7100c54c424f892e3bfc6f1421d87fe2a020e6d18f0016093c2f8821d039a23b487a85ea839b002c10e824f0be2073487a861f0baa24042f5461f801615d487a88f10bd715e441643d9a836312a0e6cce70c8608742f5861f07fa07342f8821d0bd6187c32183fd0b22199c3f783d90b220d8437787030ca64be23f7c993124626a21ecc3d91dd21a94301885c839b340c54e8b43039a096c73b46679c263a82321c4010439187e61f840113b2187c300c3fd16110f661ec951b1dd10f665e58d070c860f622f5c3ff043b33642f88c450c0200dc10e866726c6215c2f58a6919d917ae37c85910fde33e450685e91dd207343018b430e4a1a942f547ef8b221be42ea87ef14061a94442466799ce33f464688b519f228342f481cd0cce2d0a45ad16119e622d4462860320224ecc33389a8918b217454d8d070d264e9245ac6a510ba180c44cd011140d217639286fb1795087601b8601080a08746728ced166e2a545668ce2843b101462280370c0208747a7881d1246215e7d38cf0843b33f4202821d1686248c54e421d8c6a4ecc10e42d385a63f1441cc3190e4d17ae87a8591080a1fbc50681930bd6180c91e940517a11fbe87a85910baa33d450186431dd20f6430194051811199e6468405140e3d0c6794601849e15d42f8d18f0be2180466e8cd719be0ff459a866d07fe52bc5494601801217c467e86010cce0ff45a183ff153a096c20081cd1ced199e2f88cfd0c020ff43f78ceb0b22199c5e789450c0610047748a0a8ccf199c00588fd29b11fbe41c87ef1ca920e61ff90dd14de2bc412d92ed291616a473b46678dde378c67b46019892312c30086ef173210c48fa941b2115180600588b11bc6536462045f199b217c46728ceb19da321c336888d166e100c8ac8a948be3002430085f10cce22646888d0f1d26324445a8bd10fde25ac42b88391686217445ec5a9070121762c8885d0b5920e637d8591107122d61b0840d253e00dc54e489991321c143848221217922164428724913317c43338899111a1fbc45a908b25723d3a45ac5912116175495c84052a1a280c22084431dd2180c086488d911a229677f8704913343745e5488da11216a484548858c063ba2333cd01191600244428d030d26199c3844885a71200dc54c45f198863124625866d0d861a4c2f8460180121802433cc8f0cda3242300c24f19fa18044338d0a90e74d8c845486790ce21cc44290bd0e11221684588778baa33ca439c00b0bce3e9422084432781219e34986c31a11217642e8b4304b607342038a9c90bb1bec41c48578df616441ad8b4310731c9420286031dd228323f7c6930d8518065e590dd1a1517c62f8908a86070c6412883031bd1093e8c7824e81bb3d4406e8880849f093c66743d986c21bbc36d424f99ce180467e824f19b2342c1ec8d06849f336467e8497049e1c6614186f38a0214ba141c00b0d4a234c45982830d12410c36e860c8d230d1c46946679f4e4ae46784601849e310c6258c3f187a125c3008c470a164be433391ea8c0330fc61e86a50be24be2127d18f199e3364127860087b3190c2858591092e16ac4b591671dae1c041ec46678d2617c2300ccfd1a12125c6838e171a15093e66c824f036a063c30086df0be6047ca1e87288c03339c8e086030c01093e8c7824e8be34ae4a0d424f999e093c66c43038dbe50d42f88fec849f093c0048c450b1e12f467e84971fbe16ac6738d0b0baa064c67993c7140d093e667824f19b214049a48cfc849f463c1278ccf097a339c0048cfd19b2125c85a83031fbe31141eb91130e461a443208658849f093c33386f323664a5435880370595199e667803719ce002425e866719fa06dc38c8c3d1526064c0508e491d3d1c6624b8fdf03263112333c00919fa336424b865f1536281c12d8635880a2cf2181d13b226617947ef424f863200dc1658251049e0c0a2d0c00b0c8a147434782c90c6a168425c8ffc8c6b1474322868f07da5252287ccdf19a2340a22cc00b0b4251ec01a42bd9352096c502421d95822a5a0ccc00b0331085e00586131d1a235c0a141cda996337a0a1c6130e490376325948481b71a9449340d9879e11ba065c40b1e7901b61fd8407150101ae005866680d3040c959400b801601a4036806b280211ac005406d801601b403483cf0551030610e80b9042d01be0c7923c80bf178c0cb40278dce16ea012c5010905008e206945722ad006674381dc801703041e48019001623d200cc0191132073402f80cb0182) (q (ReplayFast.packedGroup 6 0x8743038a070bd60d8420f80388bd730f47fd8600838b0c0c10e80571a0a0ff45a283ff1c362a7a0e0c1c10002071206cc23501b1132e307924e860708745e48b9907fa2bc41ff85ea843b181c02b821d0606132c400880d1f12219c64686ef10ee4eac22b821124ba063c0c98df519c521de3778a0308ae18c438d4867985227648da8c40901b132c3778057043a203443389eb1fd618fc4858547190d219e37787d0901b30a43e8c7d108ad200602b8c4d141e324c40091b519f520066498801141d132e02b821d17a62e644e08baf099646d45e347d18416241a181c60700ae08743e88303101a4d8c22b8867042233ca433caff13fd203602b821d191a115c105886686070c0c3e8860700ae31345078c9326d2200691e818f0326516467743038fa2181c02b821d088e0d145e98bc917322f0ca0683030aea12f45e084971002439c1e58af08fa3458402b8f8917a5181e20091bd0fa2015c10e880d118222c4303936322c1181e377887719aa1c6c3018607247a4a24669487790ee4582458c057043a1f44458880c920f4eac31f48c180ae08743e8880d11620f648b048b1845a219e7f5863e901b015c626807f19251f4602b8bd317922e648de87d1080a2bc4116945510030d6c5e186ed178a1644224880124a51f46a068f888c4b33b42e4c41f237e180c860818f1be90f764b08e7a868b0b44685433586c23f82168c0090892015c5e982d121b90c0e60494590c1e120c2e487b50902173a168c0571a0a38f4689421d843a2ebc10e8ddf185108761a2840d11822f4a0bed29505a105b635283030c19015e0b683f502fa05b402b8625043a1f444a283ff07fa100440683dd10ce188459b833519d1219e4a2862115290f7645883dd187d203602b816d101a0f74500462582fa05b402b8c45043a1f444a2860307fe18940c98ee90db22a6c7ca8d068c4b015c0b683ff1caa1a4c3e8840113264e94504421d988a05f4433821d0c4a23ce59e888d9c362a6a312caf10bd7248c537421d87fe05b206ec6a50df2164c3a487251bd203720e6cb091c3608720becc4311e605b402b81cd10ce2cec1ff8a99080228140be8ce50b2a0f743bc8bc887bb1bec4a283c50c4a189c446890282fb0d6c02b819328be05f41ee416d991a241c2f58cfd10ce0fe44b98b3d19e646d42058a9b04b6386c1bf8bcb06ae05b24b9c3fb140d241e6468037120e219c0e68953167a494c12d8a9a92a72c246ea8a809157122c399417d82fa33fa433cf330399207637c86a50e92234c2f9c8990e490c0e18180dc80af17cc1e88d09039a17cc1fe8cfd103a2d0c1fa83ff1896015c31c8e76903b07342f983fd19fa19b438286cf0dde196440e848b086239541e28693211a0c8c2da85bd08de05bc455481d8cda196c57845f3a31e219c4a985f3039a002440e86fb06de257e972949100f650a240ec95f0b2620724afcb4321ba2bc24a9c8671676340c00481cd10fb18e4844486787ee17ce8c785f31916073464888671e662c7432dc593130917ce74a85f3039a17ac32d81c310f9196e48385f30bd6073432d89531892257c90c8cea92bf07340c9923d03862f3a4a9c5930cda261438286cf0cb2122c7ac89750246052c59c8b0910762cda32dcfaf0b261c1486e89850d9e27044d4865b0296549a483c5f3188628144838bc9247a063c0c98e3319c9241e0e181cc91af235c392487d992233e450691b5189632442068bd090af033c8c1482d8c520392410c43129fe23f230ec61d0e5120762db898502463e745e8472da2da479c39645f3a37a073202bc057168517ae40781cc828b0c5475d405784b62a7200cd4612376051411685bd0c7e015c29e85f3003107360e683f50bd5199e87a882c8ca70d3448345eb8bd6336207cc0f9016917ae8c785eb103a32246488667163a194c97989ea903b463c2f581cd0cce208442b8f4f10ee0fec506936107f22072005c00b10f92026005880887df002c1f748238016208a405c00b1015168e00585a29097002c42548d78016235a10fc00b043d1f8600587e087b7002c1ed439b80160e6a4a6c00b208d252e005919e84e7002c139417f801605fa4a1c00b22f9031e00580c69283002c7f8493f80164b0a49ec00b1c851ece00587b28503002c1404939801638623c7c00b0f1d0e5e0058396926b002c61c485980162162499c00b1bf11d5e0058756899f002c267482d801620b2497c00b244524ae0059094924b002ca3a427d801609f2490c00b1e15246e00593ba8ffb002c3fe490d801640d2483c00b2589240e005949c9203002c7b3444f8016113a47fc00b299123f600591a89143002c45048f580164882478c00b29110f7e00583de8a0f002c28341a180160682114c00b045123be005942e91db002c6f648eb80164f9246fc00b2781236e005940891a3002c9db437580160dd2409c00b1025233e0058906919b002c95a48cb80164902463c00b220923160058edc916b002c725476b80161daa44cc00b2085223600591b084d3002c13440e580160392442c00b22c900d6005803490e7002c8af48218bd607344108cf907f63d0c5064821839a17ac1fd91611042180c44c8cf2904349445e545eb9d2a17ac0e6882112021fbe00587ee904321cc9e38667140e208459e4873801617ac0e688f30fdf47d495c843f0b02) (ReplayFast.packedGroup 6 0x141c0af83ba92e705440c5492b96a22e1c2858b6c8b3b4bcc524447d8dfa0f843228f411ffa22c47d18c0f12722494495847d06de22a2216c16707921bf401283e1085a09c4132859d010a429c0c588591016172c26c817f11691676012842d04ca09c40b383e10526202c33184790b3922e645c867319e6339c9648cd8917322e46758cf72592337245ccd951aba35fc2ec92f8885b059c1e4842d12e60214111842f054e062c144917f07f222e24b9c167004a0a4c3324939981e09c401a463590e618d2499c3e100b204dc4e9413f8c8e192409f45bb819e038c2c4442d885a15ec2dd4635929616da1d6c01d09760eb44b945bb838618d21d6cdbd07c2198c37186dd075904f609e85ba885f0214a85442d885e009421683e10a0e00c400e8c0f0ae224e437e816b0b3e22c486d8933273a081c1db93f713c747ec33548b18c8a4fda217c42d004a0f84283842f02be0f2437e82f70b3e3a142e5442f87c2249c21788b093b70f8440989d38ffa198a21cc6a71f850ece257898482c7058c21c83b2910b303c1f083bf06d209bc8bc86650722191c09f91da8a4f1bf4293442d804a0f8421686351b7a1dbc46d88848c6b009431a902902ce3ee4a05829313a650a24ecccf3140e33649798b3c93af175c9b749d388f2198a4e0c3e106d223c24ded37f013d26969cd91c6930b36f41f086630dc619243f0497387c219ac33284bb0ff923fe1f088cb806a1ff440cc4a70cc510b61a78927085a22c2149c647052518d601283e11032129c25c88db181e4df41e4803505123cf42cf91750c6920660b386fd004a0f8433586630dc61b94323937d076e0a241ca8635a096081c30ec5790ace0392265c6fb0886187208ac58111fd00661fd8018804b045401281cd0385032e40c89b2804b032c08a857b004a132c08a8cfd1aa2175c78481230792059c1168186804b132c08a80cb147a33f46a885d7106e2dfc2018ad30aea34a424892f9266e00946ba44cb8ce2336426586350ce204540658575199e125c1e48167045a3ddc0918186899719c466c80cb022a281c2658b3d08062a6c2ba8413199d132e33886fd022a032c0b385750996333c85b8ce689a32dd4565892318d5045606584d1119625e402b811521ea25ca4bcc6711b15232e46580cb0bd613424b9c3e107920214a5a8229291d232e08a91bd09a2015c33880cb1aa2015c4af8d29010e35d4a3986210b36131c82541159196362c46581151479242e3498fa4822b134408a8d731215258693a8da2822b232c08a8cba92bf15041f08953909e43d448dc57901c9242e02b85eb0195232e06584d10ce2015c2f5c6fb109e0f842a0857f1235151e8d793f689a3134408a8d8b0a8e232c2ec85eb19f9232e26888c19f1236a2442c5eb1181151e2a384d1910a032c46583c9010a52d41f086fd09a22032465c0cb0792221404294b5022a22e604283c907c2523c9f588b51171221633888851a19230637e895e910b19c467986711f1217540e18cd8822b22141f081151182059c97287c90ed504561fe81149183221445880ca885b10b488583c507c2155407287c901fa4a9a458c34f22160f1423788b1296a0c7ca844115878a032c1a7910b110a1bf40b387c508020f841ff85551142039407e93550306016408a932291630f84450846e910b249c065487984a21a3243bc5852516040c23748678b2a52c2217c42f085a203242ec19322cd20362b5857f01c9136e22080e4886f10dc21c80e4827f053409f44b7896e16dc2da84a5129512de2cb8873129612dc2de43ad929a16ea19ac5950669032e37f8009019607361f083ac81971bfc00480cb039a088e1e183e102ce02143e287c9291e088c07284db116a44020e6c66d039a35742f5c59307c20f240429491237a4b94a7884b1291e136c26c803510ae232c14382a8839b19b40e68d948abf0efc1f08167010a0f042af85eb09b2202a402c111036520064a285611ca9032e37f83e1019600241d6c3ad02ce0f24042948f046a0894312828907664e4c93b82a88c4b0f8444243ada3ea11041d646018c2e235a2afc3c9010a17ac1e083e10c0200d409c8804827f04fc01a437386e621e2065c0cb1b150cd609493228197032c37f8009237a0cd2065cd8b0abe0fd42af8cbb07920dbc065885d1b51032e0658e6a8abf28f46c586ff0012369463a855f16fe100c56983fd1eea32ea300c3e1010a0f042f5815f006917ae1438263054d0f0613683c08b3b236c10f45478dfe36a4a4d8f88883f0cac9384345a14618da19ac1cd1aa10c0e5208d5525e62e0a10eca3121922dca0e6c3a31315071602b80391a2a2f44625806f038a073467c821d020a189210ec03917a2312c03781c5141a0ff45a1833519bd07365068c4b00ae34540e6854706ba33b20e0d0050c0a048c0e041cd941a337c1fe8ffb16850716200806e820b107c7d9406f8072041467c80571a2a32446258bd1083e1bc470a871b19da180c03785ee820b00e402b8d15189632442ce8bd08073087418181c5007218041a281cd020a17242a383fd166e386c1ff8a94820b107c67881050b9233920e6cc4307fa07321a2c345043a0c0c0e280390bd6310c30393110d264bd41fe89528c0f180c76046018c0e08741818a0507fa26a41ff8e1b132517ae20f86ef27563b0201cc1c50606)))) (q (q (ReplayFast.packedGroup 6 0x225c4e68e6b29d2028412d82e30422106420b82e1038e3c541948637056604ac24786092405010e4e989ef066227a44e9804307c2141c0128503010a0fac0d2835925560e045488c9e8087274c4f48043004a27b419849f9946235146008ffb16e527de6ac85d51b2527be6b085d51b3127b637f949b0a0602144f683f7034927b637f8e1b25562a1a4f4c3f5008506960d28b5c8a07300c2ea8bea8087009437f89df13a6010c28184bb15d6426c47991b51b3a2104639404393a6277c01286ff26a62edc4f28043236a300c03f8c6a93cb486c65a49df866200944cdc085079e266a4e9c0252825266e1a786b385560aa469b86b287b300941ec4921879639c225dcc0b0baa2fca1eccf8922c212ec1ec8b0491ff081c10185ce8087010c22b871b0c6227244cd8a35025a277a479c40d113a175463948a1810a052c0c681f7831207dc11b47b386b21bbc36dc37f0caa23cc36d459984aa0f3c1a7841087b329fc12d8c1486630cc420183d90662341c54d89ed07ee311442083fd19190f6633983d906620f842cc87b31ab9166633983d906621bfc00485991a6220962eb84910fa516663398025183209bc33584b526b63572217d39b11410f661988825066200941ec86ff085d0f661988403080a0f642cc833091e321cc2db43d986620f841ec850d84de199437288f087b314341ec86711aa228f45698d29092234a499b850109062582286c3d90a1a0cc4412c26f0cca1b941f088f08a1b19c46a88a3d1a5216c44bc43d98aea0f6419883e12262303c47f83eb86da23c21ecc671004a3034412897886630f6419883eb13da4efc4f243eb87d60cc459e43eb8a1a101c198802507b20fac4a18bca87d70cc401283ea8a1b1434119850d066224824c2c8b51f11250e3bc86e32a0923ce2c787788a1b0cc41ec80251796341c54d8a0706b20fac2868ccf0702048c40f8ce7130a142c24593368a1b0094198850d07d50cc61ec83e10ce20cc44f28b7f0ede36f460788eb0ce22dfc11989b514ce23cc5a680a113b213bc29a48f3804a2bf4377857513d10cc61ec91bd0ce60cc40128c190ce236941ec88f31f461b8c3bc48f38ce60cc452486711b4a0f6456e88f309de261444384b51a6123ce3398331083b00944e9433187b246f41ec841d066219c4460c025277e303220ec3d9083a0eb46de83e1181e18d2286c32707b11076338802515a6303451e86ef083a25e428684ef0aea221c694450d8ce2009460686ef083a25e41ec880f0ce223021ecc3d911e6250c4f28cd90a1a3fec4f6494387b2101c47983d906622482479c3d90ce219cc4798da51712357413585d70cd6122c7d08407149123ce1ec84070ce2250c47983311aa1250e338833116fd23ce19885d70ce220dc51e43eb979623cc67e43d987d62cf41ec83fb07d600945e58cd91ff6281a1f5c3d90ce60fac2eb84ef0bb22acc6ae8d470aea0fec68d888714410fae012894307d527a620e8b7493a7458460c494387b20fec4a143d987b22cf44f68c4506b233647f08a070802341c54d89f3191908a636e822887b30f64012867313a6175c2778b5d1566316c5f58d5d1ab615d468d8887144227cc2008c9e93b300941f54943a2c200944a143d9804a1bfc4f489ef282e3d3c60483d919b627644f9840126c527ce1ac952493df27a48b089ed804a2f2a4f4c9d713a700944e983eb004a279e8b08beb22ba4e1c3e949d38ce22706012895fa2c230322cecd5d0b3a36524a1cbeb126720dc4e64921804a1bfc1fc80388c0f181c94d48b990ce207a45ad2bb082a39a211dc6130475221611093d0847708ec39447d1804a4f4438346818c323b022f5c94b200905fe1f0817e8b7f04ec49c459987c21eca2bbca771396221c5ed455fa3ea15dc47e400394fa27440018be08a4f04bc84c900280070284097800289774574582447da2c23002217c3f7007110b620a87d084531b8c30992010285073645a846e82ff1604072411591c61d143578520804b10b40128229022a11f421784af20163edc8bc81cd1c82198c5c3843b02fe1904a528680885f10bc012842d022a164c1f0884f21ea1ab43b78dbd181e039401a857f0a4d05fe5c38b4d0a162da208ac4bb0abe045401284bb02fe10b225dc115085f009411489c113c904560128229085a1bfc1f0884f21ea1ab44af811501ca15fc4f388852052122c1d08f4f2096180c310863316b10e962df83bc8453009425d859909760dec21680250bd605fa111c2ab074a0a920e6c3e1039a05ac28341cd8df60f84335826512860eda0bfc3e10792059c04290a703164e8c0e684b3094624840bf88c5045210bc47c866127ed07360b393a3010a0f240c590a70446073408085891c02274c4998443046d17ae25d85eb085912ee45c8593004a27a425d83e10952236c74085270ff922e621689e91172185c1d09100822b0f8408a49eb8b3e149a45cc9eb13d2122c2168e6f117127ae21690f5109e0f8435680e5004a257c81489e90742412c49f86cd0e464a2c07e83c902ce060c9aa8f3d024609541ab838293d30094331866b07c2191c49c86e30a4d279e37d83e1109e43d4335866326e224fc37286470ffa1b341ca816b203e1c8c1db46ad88821ab47d249e5a6862e222ccc4af2062469433545978b6a19ac2cb85991271274e1e483e10cc6) (ReplayFast.packedGroup 6 0x2dfc5ba89b50c6612b43318f430c061b744808b28824b0cc400b856f004a1bfc09283030cda526c700825508250c0e0218331004a0cb443f8302824b0cc400b856f06620094023866d22c2104c43f8c0c808f010c20e40178006010c198849d002e06944ec8017869604c42828527144200941988beb06b21c0433684e11f3a243c0238125292e08bc5598d5b1a36095c9a288870a12005a293c505004a45845f54505804a14142ea8a33025e3e742814505906e00948b089cc8697000c0218331069612762b488f2802f005c3df849c8697010c012834b0d722c021a5c0430b39032e0128c1880070cc4001900b01960cc400184ad0cc619047008255008615bc09880250696104c5c38b8d14ce40e4936938f26be5292209c90f139a2fac2818526869709541968b8716022d7c4db8b9320722de4a5985d51e862c5c1fa8b2c865b0cb45118a371de22742196c90f180e2fbc2ea852680070cc4065951700050b861ac931506fd000e1708003008600941968b8726a62e3457e90391e461b1c872840b064603645944337846a0632196c00302623924021832d22c23e744878337148e28545268a21133e1a542d486c705ba14d219bc35904c23fec6b08d5b20aa4394209432d85c2000c0988025139a305c60e86ed0c5e009434a929b1e461b1c1a581f305fe0cdc539888b17aa0cb405085310a0a142c3b043379fb23f8436b926d05ae29e2170c337008616ec35181311c92009417081a528250b86021833106b245844f7808505c2104c51085d51465104e7f08ab31a36356c82a8c9f01420f3c7684337804a2bf40128beb0a0624ca001c331004a010c098841300060cdc5358b51136e02842988501090624aa19bc62f27a213848b083591f3a243ca4b83371446285c52785a90a5e1404285848314590cde7fd94e9156e24c468e85db04ae221c05087bb009614c2001ce4914fa2c045f789d117c2307c00180a1066e14c492f850b09062ff2209ce490b761a8c20985770d732d7c7788b788aef4584a5b91611ff62adc6b38d631a3a352c05088b519460f3c82a8ed088272c04603889117dd032e19886b920161ae409884130cda00942bb8b8715f62d2c5c280cb270214c4301850b1dc22d9a2bbc6b90262104c33680250b2618143bc848b0aed1ae620983310e2e15bc35c47178262104c336871711362e1c5a580cb0a621404285848316cd226e38b84130cda0cc40128c0d22c23e74042812b090635447fd85a9142628fc9b98a2890e308d49bc471788261ae63368679804a1bfc450949b22c1104e33c89d3082519e6209802500864f4409886b914d62e1c5a88b83136e2e4c44380a10cae14c45a7892b0cf2226c77046b9808604c4209802527a21ae47ce8123103e21c438b8e1b15c62a9c9b98ac28e2f34b44f68a408d7329f460889d117c2307c612825b01422d3c29886790a161c5c5fe86031dc1104e02181310662104c2b783028827104c35c8a6b16a22e0c4f28b5e8d730d6448789df04b6195c4d09301156d104e0128c11004a29f435c89d108262f824f6c88715ad27a678b831693cb104c4db49df9aaa3f84520430380860c0c2ce93ce93a7402c19848f39dfa47d2450cc01112f2fa457d92f31395224697989d086070c0c6c74851831a043c0c5484186b22ea235cc02517de19b45f446a38aaa1ae2247c593091d1826257866a8ad718ac98944d196e617545ad43778dde30320d3c1a90bfd010e098804282d30ddc2cf8169034e048210ed0d12279010e02191bd0439010e10e804306620f8440784d11f5215fc2b585410dc6123e24783d889a313444ef8331043a15fc15944d1866218242bf84d08c1343d402144d1843a010c19883e107b2164c37c84b12646123c19f831d2951123e37c80e523fe18ac2e544198afe199a10ec3310afe087419883e10a0e010c2b585410b3e1be4072862b02d2172a1f5c1611f01027604e866287b352ac1ef8792843b0cc42bd821d083210041fd804306620094304848f07d632cc01284d10baa22446c68ac907b24a7a1f5cc6b0baa31621ecc3eb081a31aa10ec3310af6010c198802513be08741e583f707b11066012841906531c1c36886ef26da0ca45ee460987960f6604283e10df243d40a9893f0f4e0aa465088512139054e0a99358843b010c198821d07c21be49e1880d087e52aa10ec9df004a0f643839279091e13442ea821c89a32fa46a98ab110823272247c02509a2140c0d285d51c362aca1ecc0250dde4db41f589cd25e62bf21d6c6ef15f90ca63518c0c80870cc42bd833100860f641d6832908320fec01286ff07c215fc2838401003a04dc05994130976426c479845704163e0408b81dc883315c419843ad87c23ea425783ad027b1b8c09e87fc86530cc42bd8043080a0ca220bc6e506d60db440986628653009419889df1f12021419443d9808646f419883d913a615ec4f743eb804a300a1ecc043080a010c198857b080202141ec80250653140c17089e48257483451584fe80870cc42bd804306620ecc19880430afe277c159812b0652010c6d487b317190ca60128c1c82570cc402183b3066215fc02189df02560ace1e588a082570cc404283310086402c7c489df02560b841598cba85c322d49558b7485671ecc594412b804a08bc6068afd17762f7460b8a791806)) (q (ReplayFast.packedGroup 6 0x1a1449a892b063e0a82096cc7d15be36d46dd812d183525ae4b58db48b7716ec4e9906a93db437438b489b84de373a448c64b0e771cec44846bb9cfa038c4514685819e034435d40d584c2066434280d51135222e44582aa9267192c4994935862a0d520a2c145126a1aea4f4d4c5298636424e9c10306a9135e24084d71cf922b600488ac913b30cc44e89df1cb512464e984911aad279e33889d31da634cc56f80a114950d8607f902306c1279686e8c1493c30dac31949dfa046175c44ec89d27e2103c20a8b9c8c670aac31982a6932337fc32f436198ee304c6d583611321276678a8db4892b522c9e887028923124424a8d2e93a7124c24a8d1e9383211c15a88c8933f19cc86e499198ee4a7c56c497f81024fba472c8e51b7525ce9fa927b207e26424b2c26112c303fc811871d21e5256691d82a8926b03441aa906a90f3137c80984c701c621e2499d4190d11139e71f84e7223124c606f908292570d54a6849218f460a82481ce931b6923f637c86af275d23be2ea8d5891cb36e43368da891470b2c3d348a183e23f2a44fd4fb043d226e325872f232a1aea448c51b0d1d222e2aa926e910701ec2e6487f8926125468b483182164cb240cc5530b0d159e36685790ace0c840ad88e501c91f6e6e788ef0e891e9e003868a8ef30c6c165472f8d161a3404b81988be3016c2614597a06e3ac416d906085cb0b949bd44678aa21cba1d8c4671bcd0d7e24a85ab0daa1962133c4af0b2d04f6a9184b5027906b67039523096a514c8a180551012099c992414389961bec1af861302860ec42ad85230be200c40d6435f88760d7a386c0571689112e4ac8702842f27848fe926281ff085c07f8c168257112c10b80ff113e04aa225c0ff042e301400191bd225e2fb210bc44b0fb603fc386844b000619ec3d382168cf7112c1168e8b1031085e3bc87050df24ae436782170d2619ec5ee850b17f120b62eb883690430c7c39347db8fb6206600187efa6a61c123edc3f705711e9e3d3877988921c1436987788f4f112c07f80371d1618042ba820b110620c46f288a28ef327545828fe117e51c36799870c8ee70954489444b81fe000c38485031e66112a38bcdb117d1112e07f800308961c3607f800310fa2bf2225c5030e110f761ee860481a71c34069857b08951c3637c861707ee1e9a225c6f912da47d430b87ef2616112c93988fe8e030f2c827432d84de0f2c042832d0556100c06480d506a908ee11d86e88daf12d447b46c7a322027a35cc60101ae23ca315c62b10591a8e02b8ce08d3709bc700463386220a2a09fcfe92a4604fc7034629878a240a2b4c0e90ad10b4637f82d080731bfc01c46018df21802215c42b10410cf6074833c8a6300ac298423b8dc208ea2cec0571a09164632388188b1b090c2c6403d807a1c322bbc54b29a915a602291968ac707b43ed4281812a0a02298c01f1269149e07993fa8097023c02545098a0a2b3a227d4ed089d1416a0b87730bb22aba225d1f50c2e4afc101948284771b9c11d949286974374604433181aa112a181c003089104ae0018c210e0903fe00190dc80ff1e4c31488fc808701c4153400380860cc401283e101fe01fc282830306962fac60b832d010a15bc0018bdd036e12740959353183a2fe434a8f230b22142c8b391690d8e314c298434b8a0a009403f834b0606140c4f38afc86970cc41a5850580fe03fc20bc66d08270094606407f80fe0c0e8de8f33000501fe8b0807f060603fc33683b38dfe526a181c30300fe03fc001866d00860cc4a6f80850802127465d92ab1b510e761e588dc860701fc37780ff0cda1bfc1818399a9361c1a181c0ff00fe3884021866d066212746d4869521ca0ff465d407f86620ecc19880850606104c0019161034a3e7409194c10732327c03f839d1ab501fe1f08b6b1f463edc03f86470966068462d439d87f62acc4f98c5a87330c0c20980030baa32d403f83fb18d50c0e20980ff0662000c200822d00860f8424e83031f3a048c7c081610a0d0c0e5c38b2927162e3207fc0430196010c18180ff1b2a3bc48de8d5c856735742ea8d9481ff000c1818331004a02141e5839902960ff415980ff03190e6602183031b2a3bc46ae43038606010c065436387f606d2095c12b09050c0e1818003045a3a2c198804306c602146608db925562e221b1c3030802000a181c331060608b4490430387fa010c209804719820f2c1988043010a12740128885060636e420a87ff07ce4394107820d06c6082c4b94363873a0e6491f869b06c647e2209c33106970f84196c26f082e0f2c1c881390a0d0c0e4bf8f0d12c9068e0d1945885e30bc482c42e19462287c77889ca82634f8c3744047a942292200bcc070baa2fba001c0470006203c00b4047802e010c1988047279e0ecc5bf4047802e04c41988025008e0c0c257832712ea0b844e68bdd14f2305c0928bf8860719b40218331004a1bfc6068a3d15a627a47ce91a302464d1440f8960808f010c0238701002e000c19880cb20161be42c983590b760e040918fc71eb2102c27b839d02a21732023c01702620cc401280470606402c25782e1139a300c5ee8a79182e18cc9a286030a163b845fc43038cda2702092c50b2689005e19880170ade04940d281250662005c2b9856f0ac6000c02183e1279e) (q (ReplayFast.packedGroup 6 0xcc4143880b00f600d2032c3f70796064419486fb080a0da41af80d5004a0ff43bf836d0122032406b835508c223cc48e948f010a0a44032850486db06441e5836910d606441e583290df6057c1e08369004a00d4966807b06da0e548e6436d83221bec1b483cb02be0f0401a807b1fea2164a05415f86d204e40af839086bf1bec2208289076903561fb835f032210141b683cb01a90d7e0c8835f06db06441e583c10712098c1c7836c872b0a441d884ff00ad0db637d836902be0db404a80970e5e1a3c371950d0e463ee20afc15f06e60a440c4438987821bec1b48ff5027254342308167050e1e8c1b6872f012e1c8c46c4387877205c4150436d833200d47cf86890d1e1ac4165436b894a3e7c06643618b5a288469e8c9f18b620ec6a340d587820da423085ed050e227c06a86e302724b421afc3fd2a1a11841448dc9227217ba194c19105b70094384419187ee0ff406282b903210a3e86e87050d9e4db432c849717b906461fe8f33018a0a3c07f8e6d03220a1437f8705293619b46ae8d951afe4b242d4898a82bb48f40ae9156851f0ff437f8f3307960ca41428705001202142dd42858dde140a130cc7518f5094e4698d89006637120b6c6a50df2473c0b642498d4a05b60b68724841303fc0fbc6a5116643d42b5893f11a501be37f867100dd064638386ef181a1bbc8458c1882fb1a9495c406f8af601ba0aec2ad031e039a0a2cd65117104b66638a511f0a366a062c3cb000d02de79a851d1cf9001e05b80070af60ff4201871107ee04b400380b7010a1acc1a883fd080a100c062838f010a07dc46e40c5810a0ff40a282a70272051c34c800f0e5d02de0038f33016e0314137850d003615d455c40c587fa0fdc2028403000e3ccc05b8711041201bc22394cd0aea12f4062925501020d7c130856d02ba1b342678191265253ea0aec33f119a1b2c497868c818b12f403783950d6615442c0833f018902de8c7840307ee0ff409683fd07ee101420180071e6605f40a580b704c20924131826d070e1a1479d93250af214fc28d803504a60a6c36684cf02ba0a3c0c3425382c2167ca08812110ae23d2124c3910dce1b84372836b06da1ceca7d88a9006a145c03e8931127e0a8434c945d051508264f9806e82fb0e3c09c814702fa05c41048665214a4ca2104c3fd07ee100c0968f3307fa0fdc037817d010205ec0b88403080a4954003838f043a051c09c8389016e14ac22382610d0a3cec29f889503322014444892f0412180c12486cd0d0e1dc44b94249852a1b2c14284e51812138c45f417d871e05f4607863282fb0ff41fb8403000e3ccc10e81470712111c037812d04c21a141ca40b787fa3ccc00383f7088e100c20280b7029612f403789f306c2495412483910dce1b841ce817d01fe094c24882da873b02dc003836104920e441b6808100fa0fdc201839c86c3101405b83fd134a063205bc4051e660ff400383f7088e100c1c78139028e02dc55c84bd00de0d84040821d06be0e762c280d701c6153c353825112790b6e16d850886c310142018147016e3ccc1fe800707ee111c25e806f043a0e54130835f81fe0d8424889e712d509862638879006624ca129c44701fe0d846af89e706bd092614d897e829709bc33286e5072105164f08390804f007c3194007804e02141fe800707ee100c388812d028a0e3c131826d29de09220a2c3fd07ee100c01380850e2204b400384dd00b604e40a58144849324940a586ba800f1c440034145828a1a2c3d18959054d001e003826107fa0fdc2238960800f009c0428027000e0e3c0c483f7032209b4131816111a2035426b84fe800f13740138085000e009c20183f707fa44fc09c81470ade1254019864d0492371473e400787fa0fdc223800712c904b607f812c800f009c042800704a609b41318027080610141fb83fd073a062448e885702c2066445144dd8f2e0e42129c40307ee0ff426e4007804e02140a3838f0712100c1fb83fd0272125432682491cfa001c129449581aa24820a5c64d01a9009e388849507fa0fdc013806f04de052c07f8d0a892b1c4424a44dd87221b941b58920892b0ff41fb802722f201ba013c3fd07ee009c13784950e221a0a24ac5f1004e0e1c136826f07fa0fdc20184dd0d0a1c4424a4395872a277c273449584aa111c24a800913fd1a163ce89fb09791a0e13080ff088e1e9a2f8c9fd004f1c440134395a21a38e42759110850b443488a904d1da63f4483f901b00ce4caa129c68b0f46274c15040078d06001c342402787fa0fdc223802712ca052e7a0814a800f2b1c003828504a5052e0a5840307ee12f43cb8391112217c20a5c79702960e42013c3fd07ee111c01380ff04c21c748119115115a19a4323889b072a447244dc4e3224d009e013840307ee0ff444d80090f2e0e4426e889c8f2f100c1fb83fd0dca0dac45180cf289224ac3cb82a2913b111c091889d13ff444c88d84e32249009e0a5802693fb0e3c8024027804e0e424efc4f109c638ea24acc332046277c338849489cb4494272911893f7130c36e873a92431a14451868b289224824f9d0231866277c3c849d3a892274a3d3d023115903560cc80d5012a1cba26ec4c710f2121426e8e7c8493038c06887a706aa092415042dba156413416d8ed2925724d475282a28d0b) (ReplayFast.packedGroup 6 0x53c0c64329878a3ca49ff42f7895216d217ac3c3046a18fc2a9858701fa1f241d782a085e3435c3d442e7a69e040c40c412b846a059c0c3406b80d610047a0812a8517128c0d041ad825e4222092cab71ff62682046c6a511c501ae19883ff06620494035866b0cca519435e834f0a82191ca81805109fa12fa035c1ad024a02341458331000e057c86e83cf010a0aac4458633003e00ac017806b11f223742328793089212ea046c2f105ce04940af90dd0892023484442f185ce001c0af828685cf0cc437c93c50c2e01dc46b428b824a057c37f81ad069606b4092815f05160b9c2eb90dd179d0b9e86e8bee851706b47a0812502be0a2c17390dd17a64ddc5e642e78bae43745f9937717d90a2e9e486c2850f3d5c3824285825e112a092c331024a1af41a78541181e0a2ca3c4125835a18241428125050e0b4e0af90dc850f301c2ec8bce824b0a147a0833102be0b9c09290dd17c1049686e8c1f13a229f40928bfc850b06b4304815f1e820a1c14282d305e243743038be285e343745ef42e78b2a207c308897525ee0fd443342d385a64374361869513aa0a4453f42d3a1ba29ec4e782919d5e1812143c1ad0c12203c142c15f21ba300c2ec8bca84df2cf42ec8b7484db064c5b6426382be1c120d6c15f0e11060e2eb92f882bf3d04001415391c63f6c16580e31f8505363fe85a282971bec06f84431f8d04fe35886af01c904e602a82f08243031438440d5a52a0b4a062c2850e09021e36b81ac80f73ff4001406588664612003c065018a47140034065879a001e1fb8405010e0354062840306d2001c799812100ca01ec131826d0a8e0db417a407b818a1bf41df807b1fe9019606283bf02a5001e06a80c5077e0194090813904aa09bc6d38903000e002209cc13901aa031437e83bf00f504e606a806502421c740628369077e100c0438ff504c609bc136854705ea0f844238967130e4eb44c1412181aa048406240d58806021c09c83cb05ce035409f815f05ce021c137869b0cca45e437183a1281504fe043836906be213c0a386fb1d0205341c7836b027e193c015819081ab0f2c173836906be021c09c8ff50296098c136884f028e151c17a802d01aa0db20a3c8b30c3904e620183cb010e019479982e706d239bc23083c1050e1e8c0a381230272060c14882f5105224dc46489490bd2257217ac21f006a0ca4977847f01990a4635c82378bce18020c1c461050e0f041b4808704de1f6c1c48647272d051ea86844302ce0f042308369010e3ccc37c83fd1fea429c38082910f3a3cec0c191c709960da41af88df010d034e25c8668810f10141fb83cb010e034c003c00706d20ff48e682f72a1a0a249f540d38796021c00380d306d2051c8e640d38796021c00391c50796021c0038ff51e6608dc032812101a508de1e58087000e054e37e836904de0e4403dc07b028f0a1c144823681a7095406984910a1d034e4ec8da6810f100c1fe921101a63ccc0a3806502da0f341d882f521ea0f2c0438057010a054c49f857f101a0aa418e83d8810f357c6c08d33010e365a069c14700ca05b41e683b12572034c2c0838681a7051c1fe80d285eb1be41e5826f029645e4332805b08fe4d542a08c0f0c560e520a3c3cb254a051c37c83cb00ca3ccc17a83b912ee095417383690a8e3fd48e683c102ce0a1c01a885911050b9e03283fd05cd0bd624283fd0659051e1ef83cb07fa12541b48643090a0f3417a81470272473417b8287123a00d217ac3690c860f2c1af86f900ca0ff47fa826304da455490888fd036214844bb868f05ea00d224ac3fd00ca0f34173d21905ce330a242c58307bf01941e5871112ee1802173cc7d149636041738c1a8773369c4c089d8876b1a3c34486b123090ec64c188291192211c48b8e031291094e145871f10410926141824904a61b74440439da2da479c39341ff8d161a343258520836306c40ff82010e5101962018064872b00d442c810f0b950e2613783bf1fea04e42308287006a4654479935680cb01948bc838900ca09bc332816723f50e26032826f07fa0cc67a080fe80cb0fdc799806483231ab44a9415f8d5a213c30e801b06d901960c8815f07961184143828900ca0e247fa823782720cc2032c15f046e11841e08065109e0db4144861c870f132c1ef42379e66057c0c88387046e0f2c1c4c26307fa5434230816705120a449f581830a8e0cc21c3c40502be019411b83cb070e43d41c4861728090e26230829102ce0ff41c789a503050e1e0af8065109e0ff435683cb0af60bdc48e880c846f06440af83cb1fea08dc37e854700f60a1c14483318dfa0da41fe83c12a1a059c1988dc9043e216401a84850ba108de0af83cb1fea048c202819100ca0ff487a884f1d724d5411b83618c2e15eca024237804a08dc17b80570dfe0d8466d89e90bb221fc9a843618e061b441b04191832204840af4209899e1a2a090c36907fa5434230816704120a2409c859f02420fdc89c407b86d20ee4941807a86db00b479d857109850ca60cc873b006908261e0836907fa54342308331050e066410f419180ca057c1fb86fb0d5a22cc30684430c3a05b20afc065018a0ff410440d58c9e3a02032cf3300c901ee1b483b507fa3fd41fb9277070d01960c883c100ca0da41e583fd0dfa5434230816702be))))) (q (q (q (ReplayFast.packedGroup 6 0xd6470d8aa3068e0fe40e294a904f246aa10ec06f01be43740138007041e52bc07f8bd91762270c5388211068e0fe45cd942511a62f8a06fc0df004e03fc037820d04960964147825901fe386c48786570e3236645268ae1236a0fe410e428f804e386c6628691151909661ac8f891c363e74091890f0caa09649da85a7051e10541f391ab21ca115c07991a0851f386c3778713193e32d4546881f07f232b410e8e148497009c037820d0496009c07f8c1d1776300c4e6828f11a5092e5dd8f890e26300c2818e6b043a0fe42c993a714f1083607f800715fa08341258007171a234c4da8b75051f0c8c65e424b800e2ca2106c6bf0cee3e2459488b513622184431820c81bf037c01388a52112122c39988a5092e52bc22480ff21ba29cc3488bf281bf1124003806b114a125c249870d04964374003884d160a15042bf83cc80df01bc06f420fa1ba2bca106c7ff082a1154106820f23ba4724180854d1de5029e2a680a68497437457a40df800e01ac06f866d0196537c02388851ff635740a2c3590db5037e14784650e0901be06f8671004e01ac03783f9024a15ec338888d17950496003857b1679037e01380ff02fa1fba06ec0df06320822013c02700d6092c09280dd028a0a440358e550d2600941dc4291879e0d3c208862900ae17644a841459caa1a4c01283b9128a180c1e78431069e18a4237848d12a103761e7806b0496001c37f837707fe0d7c06e814529be0e24004414580d6092c01383ff06be437438b8bdb14ee0a444e540dd879e092c092802700d61bfc1a7841107ea015c4f485d9028a28c45648c691ad61be406e8193073a06c44158fb486bf01ac125895e85eb0ddc38142e78142142c77142498492000a125c3ff024a001c12580030cda09240658add1c362e22125c2e7024a092c17a85d506be0d9472a869307ea0dcc12d86c315b90dce3618c7b06b6197c24583830e6635721b2c35f295e437453c435f824a092c003835f1caa1a4c3618b8886bf001c013812505ce092c5a683f5000e0d7c52c898d14b629ac37c921914c61b0c0c9869306ca43021afc007034a0a444da42f5804e0bd4a578aca85eb009c137c00716e9092e1738125004e01ac1a783cf08220fd402b85d90bae092c314883f102e242445d88a712761fe448f424b84de0b9c0358125079e0d3c20880570bb20fd401386ff00ee4fa49d083cf069e104428486f90cce164c06780810f9216d4150824b25324e7a137c2e7079e0d3c2088027000e09ba173c1250e12000c12482ab8cda1072092c02700d61bfc155812505ce2392092c2ab1f121bb4012806b024a0bd41e7835f06e617641688389810a0a9c13c841306b23e741cf812329790dce013812500d6362a1afc00700d6537a155c125089201ac6d4412587fe04943368025000e01ac17a94df18320a1670d8adc824b0ffc1af828505561764224812506e60f3c86e897d07b630721b9c99104b62a7a1afc4490687001c5c642ab8892009c6cc42858e1200943368f8905ea0e22092c02700d61bfc17a8125050a526c1558f8918f10aae00394de850b0494013806b050a11244fb4285855604940358905148a0a146ac42ab824a001c03589051709049601382f5079e01ac1b9835f004a19b433882d1010a0aac1a1838d002e386c092438d8cda1f421c4d16118490d7e0138389071a0d0c1e7835f072a345c2ec841119950e562eb85d5082233321afc02705ea0e241c6834306e60f3c1ca835f0bb233641e7834308210d7e6a5835f082233521afc49327a63ce46a4864106bd0e562ea84970ff628cc36a85ae871b11fc1b9438986e6009c1e78389068601ac4828d21082224141c387d3071a1a8a1c4d3b1120a096c1ca437385ea001c03594df000e009c1b98905000e06921b9cb7d16c6093c5aa42f5804e0b9e1e7834f0822112c9f7412b9f122e32013c027025608d420d82e705e90c161b9814e8257009c1fe857b038615ec11a83c30256523c219830480d30094224402787120f842158027079e4d3c2a98443054e0aac3408068804f10ac03583890dfe0f3c0138008871310ac1c4934f0c064014091880f0c0a122c84483ff000e3d5c242848f14da2d54248c8871375123e38d86c908160c8c06c4485936e2d444438a6a88870214221438980d60e2422488d513c90e26035838907fe235423fd4af0892422455d812f13450e261ff800708920e2446a8b8487132354224838914d91196407935288b30eb43824027800e08d40428026889702041a682aa888703f42c3402790e22144013814e885710ac001856d124e1aa41f0858101ca089c221876b0c7d110e1a780030ada249c35483e10b020394113846f0c321faa21cc367109110ae1ff87ef08721aac8fa8581085510e695c87ee886b53b42d043878ca20e1a219c03113d503768e780dc87bf0c642c643cda1ea123a1e5c00726450f062bd849c877f026c22c435381c61f5201ec4f300790d26118846e868327b438442498506234c1a4834106a624bc21a92dd0c4e0fd412443b98d8636921d8c5d705090ebe24b8b6287472d3424b8b5c872b2b44555824f15750e46a578b6287131c14a578f56870f125c24986a286d753cc7cf4369874642221afc6c30a5e1a4ca07434b8b261f82198c6450d1e10e4471406b80d6059c4f18664865b) (ReplayFast.packedGroup 6 0x1b3218bd49109b2252a17bc63510e60bda15ac35b056a4a7c33e840b12150b467fe8f411162128c49c4285981e191414282d085c3303c89888ca85a3303c7a088b1284624947fe42b3a30a0822155c645287d0736356834f086207344a2429f853e01aa147c8e3170d0a161b786630cca017410f426d9abe04bc5254259953e096c5a2424b80aa4c9211dc05904ed08763e28431100252ac329834901c9083e25b806e8387059c37e90a7026e050401a885909b21732092c37110d5048680581c2818b04842b880170ca2049400b91bd0e1204842ba80c4841b46f400b41258ce20fec01c4121802e101c0908017003204842b78007041a051c07f85e70c02194416885d70ce24074092420d8ca208343c882d0841b15bc09041ad826e0faa090c651002e048433882d10cda48ac15982ab0243005c8de812082db4f7c1df415d880e005a0a3c401002d050e0a188a11e6d050e0f481ed1ed504961c88aba802f001c00b83f902ba051c09281430cda0a120aec12502864f3a0a3c1250496050e06f8571024a005c3388b3d17960fe44464017802e051c09286710ca200e406f81430cda19440238f9d024604bc18b8d5c8287037c0a18124828f049433680cb01be050e33886510ae200e200bc0df002e049457e89b501fe19c432880390cda15c45968b1702ba09b491e4125a1ba116409289cd07f206b4a57865b14e5049609284590286051c32d9089025e4db43824147a112229484581230b52122c2de89c48287050c4e88fe10cb62fba092c03701be005c07f812508121a943a4856b087a051a092c7050dda1bbc0928f56802f001c1ff816d002e037c328867100ae15c410e401782da19c406f8651041e083400b421d8cda08ec60c420d87ea402c01c401782da19c433680df002e293410e85711a19005e0b6866d041a3e2400b823b8cda0a149e7420d841a1bfc7c48f4f0a12386c604421d8f42367a107c3f501be05b433886510ade00e20b6c00702d908362b880de838f43745f9416d87fe05b4a8c88a482db04841fa844900ee05b4a57860121ba29fa0b6c0770c020a1a092d4af14fd037e00380df024a01bc12a915d121e21d4281412580de095406f89130ce2049412a89130cda05f2092c06f04aa15ec4878bca81bf05b422880df024a08349e7412581be19c409293ce82db01bc0b681c704aa243c5dd41c782da037c338866d00de09540be890f13362f2a0bec90f183105b659480df0ce24f3c4cd8b3c82870d6c420413fa632523206fc77300df001c035806f004e2d2c509813f004a037c844413f804e01ac0378b4b14262f6c7ce80df824604bc8028d18814f1d0c03c40a18a020ab43474027800e04fc01380a1000621f2050c06f00d62dfa013c13f01be009c050802510f9028601b820f00de01ac053814302da0284569416d828601bc03582111b15028605081c7024602847ac848b0a69050e037806b13964374035806f1036050c02340a782da029c5648a77264e2b6a053c0a1014e05f46c940a78142029c0bec2110c72071a053d4e9129e30043ff83e7284e4aec8728325014d05b651889cb130a2912013c0df041e04fc013802500de01ac5b988690e12176410e8b3a804f01bc013806b207a21a457d80370ffe2e1486e94df02871a94425816c81bf04fc407820f01be4014091806f00d6230484440df80d601bc5c28449004a037a09fc143027e000c01380ff00de01ac0be8259035a35420bec0030475050e09f8003004e03fc037806b02fa112438286cf05c206b414781431aa50b86367802701fe01bc0358a3f028629120bec00313662d6c412828f07822cea09fc06b004e01bc10786ff027e05f4012825905c24224091812f1a8a084431d90a713d10966037806b004a28c48978a1e82fb04fc035806f0cf205f409f806b00de0962170cb73207a134431d417d827e01ac03782e0827f01ac037820f02fa0094224835f051e4ae430b86af280a15f44b1813e86bf206c50f8a45104a04fc2be8a0482fb0a4451e80df08263fec6a840df95f6537c0be80df17090a461bb8704851f11246ac81ad170909e64328b5a84b308ec5c090dd17d108ee2688708841f001c107421da922164c85384b109b204ec1cd420f80d6009c0378b27043a4014091820e843b001c035802700de27d464e8b27025e083e013806b00de42240128d2a828b00dc204413f89961bec09f87251f4a186c26d406f800e0514107806f004a196c5a6420f800e05140378025114a083c5a69089025e346a107c9ab142242242d48708828b001c0378025114a122c302820f00de009411d8144841f01bc012820e828b01bc012814504b24f6a0a2c06f004a051401284490439096612c806e84771c4c10ec8a5043a0e1a0a1c6d10df618bc0a184c10a1626548b742298b2a08a411d4259804a196a10ec02506d1083e1d188a4828b11241d788a481bf1bbc216406f8dfe037c0a28c51028a01bc003820f21ba2f644e192f3114a42244558bd4828b01bc06f8007043a4f3c12587b30cda4f3c0a286ef04b23fec6ae4259907a288a0a2c6ef0cda28dc7fd81451a95092e33680ca843b437445284970916087484481231eb22faa10ec00708b1037e01380df01fe01ac10e83e10ce2092c69a86a50a82015c2b5880c849719c4013800700d61bfc5ee8c95169a)) (q (ReplayFast.packedGroup 6 0x140aa800502e203741ab84ff001a3ac47069071036e07547fc8dbf0b8241e20aac10f000e2442006d07b07c200140b880dd06ae13fc706907120ea11d427085691f9e03a429687410fda4bac3e682d50ca2195c81b805902de0a0c7fc906103760b640068fad20d241f40fe83150fe5001683b8f4d20ea0374838835709c2066427d9073288e1f0c3e3874f23324c3c7d68005036e07240e78ff91d6201140758e22800b0d5c27084fb20e6511c3e39199261e3eb406e907102f63fe40f1897102aa0e4c002830b0a5614b44ce8eb086170d5c27094470f8e1eec3e1878b01ba41c423a86b70936178c00b87a50bbe08041a241999e9a41d406e907106ae13840818e0d007e066403c8741242e4c3c7d684b7031501e603c8e0c83330374838803f06ae13840db85691d6207540e78ff91f5a42c412e40dd86ae13840fd805b09fa13dc706907301ba3d340cc9075087e511c75887c71d3646640e78484833338348399077089641ec0818a2b08f6153c2628589023223fc24940dda0f60f8402d81fb0206043c1858a2b0a6e11ec2a781990b12131408c80dd23fd0c2e83a835709fa38340b78ff901de13dc27090731c1a0c2ca2344b788420fd47be44ab8f82485c266801302a912960bd8e0c89430214706449d80e2062a24ac4851e990d5e09181fb22d641dc0038f4f07023e741ab91cd1811123e83a83db087d112e29e85371d62112c83a447fa61e07460e88fac867305bc7fc42afa88e41ca0fdc60508fe040c2d990630672138427e84a120f6123c13a8a2b0a9e162424981fb1bea07f48bb41fb83be38341578fad03f608147fc8f4d01de20c2249c6bf0cee0f84839810301ca133c17c907d0a96536a247c33909fa383423f810320c641cc83b805b20ea112c7438eb086e753742ee433988fe040c02d939b06e616144978555067241ec3888003024111fe23f907322ea181223fc60520ee14f429b8eb120ea11fc246c17108c911fe29b9075096a12ac23f8ff920ee14ac2d28f4d089e11dc02b8df7288e1adc83c87c70bc6154c3169199040212169878fac88ff41dc302853d0a6e3ac483a817b08cb112c706444f89d241ea225c4eb087f11dc2a186f71f9d10f618d906085532314154442da0d23fe4837846f256110ae003814e883b17047a644138f4a3eb2208c1bf1dca11b2206c4f320f50f6e276907a87af13d483d43cd8fda1cf416a82d9206e3efc83043458c6241e2081c10328d50cee1f8906084db0094a574217800e2d6a090c12115be085c525833b1abe001c5c5826d26c2369c7bb93871fb10cee19d8da70ede303c6de89770c690cee0038b8b279a21d215ac76f05ed08a673f940282430484208421782420fec63e4121856a101c1ed8cc30242306c2068a4b0826292c1ed8cc30242306c10b8dbb000e2e2c91e818f032636043098df52192357a090c3d714960cec6da82171b761bec0038b8b06b604846998381024609b41a28d97045216dc6c0858f10b90d160038b8b07ae0d6c1c0826d068a292a090c3d71496001c0908b8a86770f5c525833b0816085c6dd800717160d6c1ed8cc3236a365c7f0880f1abd0cee19d83d7000e2e2c1ad8a4b1e3a063c0c98d811fc20e046af8123037a165447b85ff292a122c28085331a650cee1ed8cc306760f5c52583cd082746d46cb43d7880e0ad219dc2ad056a0f5c20383db19860ad40038b8b14960f346cb9253197a0954191833a868b0f6c661821106890f3610b8412856b001c5c582b51b4e4f3492942b595be001c5c583db1986494c12a80231836085c6dd800717163d043328db50c820ad210bc3cd24a60f6c661840f1f16107416b8adf080e085a20ec3db24e2330a209d1f51b7510461fc8c7c842f292c1ed821719850fae307934e87b710041ed83f518fa001c9318b8a87b7001c5c58123200a09b2090c35b1fc204846af43cd800e2e2a1e0c52523b90efe82f8b44855f17d4a4242578ea6151404780eb1c8a1d741098257055e4e1416f43b9965e41944dc42859846051c608421d8c8a3e8c32294ed07860fd414287c5043a049445143af8bca158a1d1c3870cc902b625c8dcf01590e7e12a839ba2b61c121c8c43b0e4d0e3e1ba83f282334d2c7fe8f4100ba11ec2a78fc30c8a025c47680970a9e4d2c3228f411ffa3f0c23d805d07220e6c1c78ffd1e820174322811887371e3c3ab411987360dd408c439b84ca168a08cc24502310e3e9a58ffd07220e3c2a7924f1f850e5691d86cc87230e449a58ffd1e820e3c13284f70dbe153c7e189250bf6045c2e74391a6963d04132934b0c8a3ff4422847b012e17aa1c7c54f1ffa3f0c322839b108a207c7a08391231e0e54227848b0c06048c12a86cd071e1bcc349838516aa4c445a9439b872a191404b888910190e562a78ffd0c463f0a1c8c39125ba1a942ac8ffd0d9a3f0c313844e87234244291937f0ab61caa07bc0f726690b3e1fd82ce871309541c4438d828e03fa1c4c02512250e1e1fd82cb84860b2c91d886d28850a0e121800704ed07fe35288b30506234c081854f03fe0e1c44086dd0be618321c3c8cd0c4e187a0ffc2830a9e234c08186a51b8a07fc019830f119a0b2c21f874886a71d141a9918486e7033c82943719c0201aa1b4ce0700d50d96839854920f10d7e4e08982869338944c143258642) (q (ReplayFast.packedGroup 6 0x129c08b811f023a41d47a6856700c6137c837907305fe07bc22e400d8aaa41a40028f07020604cc83c814301ca07f400641438c5e0c6c190906120de0b644c98527017904ce317810304021dac31e83ef20de3fe483082d90a4d01c627e805d026612f497e853700e104ce002900481831ddc2aa80131c1a0a6c83480ed09fa09540028f070082030416a80a30eaa04cc3d686bf06660bec1759060818300147838fad02121ddc3e085550026383414d906901da001c27e805d04aa010408181d10a5614dc05287510ece1f944b785a50266030432e4133800a3c1c0208fad02121d443b381330ea61e1c081858b0c5e41047fc90d302ea494c0a18194818319441f086bf0cea000c47d84cf07aa03020e8c0070f1213f402e83e1027e099417b84bf108a11e4038c2af20e9004e1f080051e0e0104081807101d205547e78eb30a561d043a1874705aa1f043bb91ef0f0e495c83480131f5a04244b781330b4a0dec3c492d303a2155413e86cb126a49bc0ef8451044e084c7fc41d1800a3c1c084810303aa48ec172830f07aa1a2449780c183be0652009d06905aa01740028f0703a2030483e81d51e9241cc3f88471002625a448a41d5a0fa238c515907503aa45d483941d588ee1fc2060c1030aaa1b2c18a893524de208c228862f01823fe20e8c255055a0b7a0e7c47b1c5645ea0ddc1030a7600dc95041538d6a054a0ccc0051e0e06f408487410e861ddc3a78197000a3c1c0de810303da07ac83c906f0ab2233c46281988367078c0028f07020e018c0df80eb0082023c081846d08221db490f91990c5e1d3c8f78785102204d4099852b0a5a1694838805109fa12fca03847120f2095c39c418b800a1cfc783410b800a3c1c0dc810920ee042c8878e0d02f70444838416f820624bc2a780051e0e1dec8ce816f20d223341898e7482df0014783810903c21dec0cb85e3020624bc0b1907d01e6085483b827520e20014783810900b6443c318876320f21f042e090730a96445a0b1c315064241a4022906e822311ec02884fd1c61042e0028f0700b603bca1b876520f241c42e0827520e6178c2758aa880f3178c13a405b841600140c3404581e64b0201fd4692722443a018c103012a1dac83c80051e0e031c2aa8ff9128203cc0f38fad0372179410a8a4322890036a368f4c800b003483980311e9a17040188f4d000a05bc31f403180b641c402281111f5a042c0188e0d007e42c403c4031808a00c4006917120e5042e02d907101bb41dc029c4ef20f5011602d907120ee037402284f100a501160a8805b01ba011424e805382163832022c0451f5a41dc002862f261e1dd48cc87d70e8e176c2d284a501ba040c7e78eb11dee100c488404580c6011483c81f102c60374210805b0f3225d40bd8e0d07aa178c0069073020615444118f9705f20014317805300b23ac481b80891f9e03a43a08761249a1534849843d20f9058e0a8805b01ba042c0c5413b80b201ba085c04f0c0a10aa022c15100b603743cd85b5008a062c027842a808b18f40024043807e0972006c00d00b61812006c10301ba003475880371ded003626480dd000a18bc0068f4d0b9e183c30c863d0f4a3fe40858fac801b003402d8099008614fa006d07701ba040c3ca8eb1001a41d4022848d1e99011600690750a86040c06e87951d62016c838852d008a11cc83b84e3000a18bc98686b70f861f1c2f1878b23321eec24d930f0bbe3eb400b81110f4a058c0d9400d820603743ca8eb10992001431780431e9a00341b2863d1ff2042c1f28fac82170a5c8204043a0ee016c83884e301ba05c47068fcf0e821f04a3490791eca010a006c0dd20ee016c83884e3000a18bc98687c723321eec98785df1f5a01bc088800c80b741dc06e917520e63a6c758805b20ea119409d917520e6016c83a854301ba3a6c75880050c5e05c40bd8f4d1ff203ac08581bb0906173c30c8412827745d4839810f889e41da02dd17520e641dc09d8e0d09d604ec706847b0a6e28ac04b80dd1d363ac402d8fcf0e821d1c90b87bb039e16942628f41021e09a40a741cfa0ee001431785da827711ec29b8a2b04ea025c27e91db1aca04ec49c8f4083933a6c75840dd81ba076c75840dd81ba07420ccd061067a41a206ec1d71ff2037470680050c5e41043c292471f9e0f5c83b410b83c63874255878081bb05c47a681b7000a18bc06e817b1ff238740cc878481bb03ac05ec22d1ff1010e7d680050c5e13c47e787470f0e410419c400586ae138406e9071000a010c0db810b0a5614e4758804502aa38340b88f4d017a02943a88199a43e11fa05ec35709c2010c0db810b0a56001429c8eb101ba41c402281551c1a13ec839907702e23d3405e80eb222e3fe43e381c9233212120aacfcf01d24632085c0430216075c7fc410b81ba41c41ab80050086153c0aa819920e611cc0338eb101d6011404481b709c213fc0b88f4d03c6529c2e785cd0df2256c7d6810b261e3b5498f876d0eea481c3a787cb08b6028c84085e3056241f49ca868720c1066675881b709c213ec8bd90771c1a178c7e78dbf0e8241e43bb8f711f5a078422d841c82ab076c021c0050206010c29c879480870d5c250835709c23ac47e78741242e010c087c10f02221252021c1fb008600360038e2e800b41dc0068eb103f6) (ReplayFast.packedGroup 6 0x1d9c3de92330f021264295852d1d6201344ce80f5036e0b54022910f20d20044930823f20c1010603084f101de478c021401d82123eb200cd079040e040c2a988c720c241dc105801520ea00140c385c120e611dc83d83e109d21dac44c907d0d2e41b483490810d821222006c00d20f5005600280411d6200540268019003a41c429d84f9039d007602a81b7003212042ab801d1f5a014483c81ed000a3c1c08480411d6241dc88787630eee065c2f185390a4101560208eb1002a01340818054803301047588015009a040c00c80558a7202c200cc05120f241dc83980051e0e00747d6810900823ac40db803f037641c200ac05120f2010475890770a02383400a80f101de41a47fc8539003204e483984eb03b200147838e9b00de41c42d4837328d1014602880410a723ac2028c559000a3c1c00e8fad021201047589077020601448388055016a02cc07a81b70042383488787650a421d8c05c85e3247101560028f0700a241c40248559003a3eb4084808b00823ac483b810305aa017c010804d00aa14849bf8e0d206e178c33b806109e22aa47fc839705f20b04830823d05761e7c923873500ea11cc00c907280bf0104758810324fd014602081bb1d6100760208eb10a0214e40289079003a06dc4ce8e491c1a005407882f320d1007602f85f700823ac402890790a7241dc00e819f03ea267474d8ff91c1a36fc838401d820601047588539125e01b40588e49003a37ca036c05f00823ac402890790a72153c83b80970a02072c9ef8ff903ce01b429180711c1a03bc00a40718cee0be402680f5006a0b5416082390586418415d93d902c501b631880051e0e11c423d848120e241cc2d484e30185017e0208eb100a241e429c854f20ee00147838989200245ec29081cb20e241cc2388ff90b52138c6fb40518bea074c4c44041a0ee0014783804100a23fe407581bf00e241e42a7805f1f5a17d413a90710b5201b47a6810723e209fc317852b12b61be410d406d8bea0d8c7b2405f80a23fe40389079000a3c1c0df90770212078402d820500da1d9c887810b20e21e0c13a920700bd01b63c2816e80a341dc04b80051e0e01b470680e9013241cc2758fcf00a23eb40de8765033201e4838405180da383483b809920e613ac7e787410f82140402890790bea09d4726907081331404036805120f2022600285c1031101b6036800502f641cc83b81751e9a138c83980051e0e082c0448e4d0b521f1c3dd86370bb50226a36919b28d101c62808051000a3c1c83b80eb03ce06fc318821502221e14838922f28d241cc036c4fb098d014670680e90029006600c8ff90a72076401b8e488033120407791711c19005683a860320ee00147838e0d0076040c2a780150032161427080750e821f0490b87e328da3d34028906320e60d9426940518a9e040c2c49077000a41c4a349073241a063433b86bf012e040c7d882f90d5241f42a686a10e2a0aa483740198a9e0014783803b020614ac29c85371d6241c4278807502aa1d043a181b7037e06f43d792170e9e3fe47d6946d10463df47a682f908a211ac22f87b520d241bc1ea83cd03e6108c38a907c802b41dc0028f071c1a00ec31780150a5615bc29c85370b7a15d4758907109e216a403a8d090fda1d0c3a383370f161eec642849f0bc20cac33686c8802b18bc83b80051e0e383401d87370e821d1c90b87d90f7651b47a6801521f241c200ac62f1c1a001413a8a2b103e00542bd88450c8a12f200ac2750bc6180c04b80051e0e00ec081815920f613dc83983650aee182c83e81f302b641ba000d07b0002383400a82a6800341ec1f0862f05aa02640028f07020613f402880190b2e0a8c187806d06aa114411a8ff900021eac298852b26623d04038406d861e15d40368071897a4c64478401989fa0064388800700a241ec16a829b0f1241a416c90610d9a41f4360862f020605641ef868920de000c10c80bd14a9006683d83e10c5e0b540028f070206155400c829b20d20b648308fbf063641d40728031044a41bc7fc84530f56086429586bf088500662aa862f05aa02640028f070206165c15188cd0d96003c7ae822508a214ac3d58ff8802b003427a907680270054009907a802b40dc16e90690132165c08180a3061e00542ba8089054e00640288ab90979005618782d502b20d540038401057a3f6c1fa944a802700147838041001a40dc83e801320d2026400a8071014713f415340718b2e0c3c16a903700e2022616a8007057a01b67a090c4802b00147838041001a40dc83e801320d23acc70684fd00da0d1c19f801513260c1c038906080db3acc70684fd000a3c1c020800d206e41f400990690206119c2c1815920e614ac83a94471ca602aa00aceb31c1a001c27e9037000a3c1c0208099069e0d1c19f899300e2418400a86511e82097c5158696802b2a14002805715320964036840f20de00543be4071859e3d041fd902504a214dc98c401385ba0c043608f98801b004c70684fd053641a4006907d0d821b34684400d8026383414d906901da13f41f080051e0e01040818555001a1d3405180a505aa0b642959061088616147df8387063618bc83a80e500620894216400d8aaa004c706829b20d203b427e83e10112001408187c1242e0304038826b001a162c2c282e10a6e)))) (q (q (ReplayFast.packedGroup 6 0x1aa430e401f803e15047c6861d0087006c3fc836c803f007c2ba882700860cfc30e81a925bd010e020801f0aea209c1fa86cd0086011430e831f05460f4c1e4804b81fe0482022c1a926ba069a021c5790ed60c842fe81a90c39007e02083f7012e145428c809f0bea0124021801f008a0e3a024c09f012e1b841f98045840e24fc00886cc80874bbc1fb809f090e146404b86e906ea145404b8623127e15e436683a700fa0a92020c3f9008214740218f83058a0254311861c80870fdc04f404187da4b7a01fc3f523bd00f62fc86630a6e223a01dc693055a0a3a019c02901c900c6126806a804f122c03d402180de0e2406f401d804a1c1200cc033004209da00ad4df1715004ea5d806a801f02541f08983122e3a8c4a494fd006e142c1af90c2800b01fc98940018002004c8384001801a13840028f07001e383401d80a7000a3c1c83b85a9001e383400a907508ea003401d84e120f600f481b80011ff2040c3c591ef093214ac2968eb1266a06dc0e5801d221d00360078e0d002641c4206801320e2003c00680011ff2005483a80051e0e040c83b8f590b5206242e280190a5614b47588f790a561c3c1168cdf01ee009a00cc00500263c1c83890770b52003c0c481611d86005483a801920f2151423a8e0d007600047fc84990f721efc3e6874b0a2236cc7e785e31f5a1d647584019801e02240064013a2ea0032007c00d22ea003c0028f0720ee41c42d4800d09f641ec38884ef000e16f466f8003004a3ff400b8e12801f0014783907720e216a400a907508ea012400684fb00023fe408181b702ea08b47a68f79020e14ac09a87690f7e41ec2778498801b00047fc800d02ea41cc70683db000a3c1c01d801520ea4af4839400d801a3d3400a907520e6003c087944680231584391942c801f00147838107002a41d423b854302061f0c3e387cf2332144c0ab83ab261e533c33b839320f23eb483780930ed61a5c34f8eb507e21c8406a400d800a3c1c7a6801520ea41cc2a1852b001a41c42968eb1001e38343fb8049261a1f1c3e591990e960bbc231400f800a3c1c083801520ea150c0008ff9009a26743fa81b71f5a41dc0f484e3221e12ac3b1400d8a5641cc0008ff902060144758800d1c1a13f42e7863d280d003600a848e8003000483880051e0e41dc2d4800d0b7a014c00790770c62180c105863f19a9003600a9075011e0004838800f0a8a079c00680411c1a001478385a908ea138427d8df720e50036006820b000a0632006c01520ea00048388475001e0014783800d09c213ec839880320ed00360088f4d001e180c00a80051e0e004c0848fad03fa00343f481b4802700447a6801320d20a6c81b80bf01760004838800f03ce005483a80051e0e040c00c906106120c1c11e906f20fa012c0ad82bf0f0e024c048862f1d1e085200cc0111e9a004c83482f9000241c400780051e0e025400c907d061a41bc10187f320e600c401f90768063001478381b7037e53947584019802a41d40078545000a3c1c13e82bf03fa18bc7d681b9075d004e08182ff05f60c04837906120fa02540ad4011817e0be400a9075000241c423a80051e0e0124007854503ce023c083846d263e1db43e780111c1a06cc7588019002641a200cc04d0472005483a829b206e08f483082e924c20b3429586770a25004e007801520ea0bfc17d830120de418483e80310c6241da008d1990e8e062a006c09302060be4072855520fa0c34183833b20dd000600084e1001a41cc2a89320801b41dc2278001a0ee004400781e70c62000410a80eb00a23ac2000c7830e9e014410580051e0e003c0f380110c62006470681871d62391400081dd012607f400680051e0e391400890370026246413e9068800313f40008a02803300ec12e92491c4d00460028f07036e06fc0e4400fa0f2005483a800f0a8641cc2e0805a801f41dc00790790416001402f400f802241f400c906f03ca41dc83c801520ea023c0028f070206010c706803b01de097402a87430e8e0bfc184874f0f0e41a41f7800f04023ac47d682e903721d9497f90708087004483e801920de41e41058005020601840318043061201141f74063a0f2019c83980630839018683c820b000a03ac0798eb120d2024413e8045840a061a021d079002241f42b0801920de079483b801520ea023c0028f0702064a043af87e70e9e1eb43c0800f1d6202440268043036e06e40578fad05aa0804072831523ca41a2021c1e5002a41d404792810e9e1f9c3c0800f1d621d6c3de9341008a18bc83482bf09fa41ec0219070801f07940028f07037e3914022821305aa41a4228800e8023006483781e520f2082c00a9075011e001418680111d6203ac03681870b8241cc23b880680ab018402a406d800a41dc83c820b00bf061c2e0844f20e501568f1825c802300448388051a5fe101c74d4011803241bc18681e520ee005483a808f000a3c1c24585a900823834008806720e603742de84fb11d1004683b8053002a41d40479077003241bc0f2830d008238340028f070b52122c00880eb01e63ac4834907b00861ee43e08b8f20e613ec14d90370cd616f44614043802a41d423a80051e0e16a402487dd0932195c2958139206d004600a9075011e079418680411c1a11d40028f070b5201243ad92811d4e) (q (ReplayFast.packedGroup 6 0x11540448456816b4d4c4c2883d17d5025e00b91bd0122051c6628147012e327a04ec3fb002d025e0a392151969024e00b91bd012602440628d35018a485468d40958cda02d2049c0c51a4902460ae809100b203145514091828e0e340418059000e031453380911566093c33681ff15b902469df8a7881070164565405f8916125c3028aac80b301640109519018a00944524021804246f402cc083004a017ca57800716ea112402c40838122001c041915d1c36140a048c25b000e020e02f81a50255017e16a86510dfe020c048805f04b652bc0018025018a07fc8ae85d50162375402fc091000e0b5402f8003004a19b406281ff1711017e384800700be26d48de81a48123001c02f8147004a52bc20089b48107001c5ba808304da051a041c00716ea020ca57866d1b29020e16a808301fe03140ff4083800e09b45ba405f836e005c01294af114a122c3028007004a06943844059a25e2d8a024c3ff069e10c402981cc805b1c14059890f29bd00a634585c30d1d004600786fb21ea213c014893f00be1b34469802d0cc619ac02486e502d600441db402da1ea003c02f949102ce003c016902910a50046008809c805b0644014c3e1012e00b4014801b0056024c0078393202e059c1e48f6d1f9a440c87e91a708ee150c3ba87cb09a9014e1f08091012a024c22683671065003e017800f26ae00bc00780d701921622007c571005e463ca7694fd012e001c007806b04aa014a017c059005e19aa02cc265214e020c21d84310df6001c02c8859281613644a681370289027e012839a8107020c37286fb02ce0eda041c663005f030425984a30106027c32488ed005d027e25984a311b61bec409816b0b3e0ef42e582890c5500be01780bf04e61bec25984a311b619243748083013e171c7bf83a50e5902fe01784b30946236c04180bf013e030c0a5878c81871bec1628fc68183020c05f809f0df6033c7e340bf8afe0f62041c4b30946236c21d808327ee087c2e38273013e479a041c4410862102c8c784af096612b437d86e30ffa1914330816b00d6172c30186210c56020c111832308aa32946578cc72242325a055c0ab0df2240400286b10c5502f62cf813081772bec09789ca8173000c1cd40b5800e2e22059c417019502c66ae94b91abd017602e83ca815f3e4488481731e6102ae06880d70d5e0012053c35300610296295933300d5028e6de88ea80e710541f38457065e01ca050c5d31e85007e00f89bc813f53b4168409b8df60e4204cc3c90249023e1e2842881170b74843408981e601ca03fc8e3055a454a03ec6ef00f3243c12a826280eb3ddc24590b3070901c603a8a050b3a01e46458071179210543788457236a082c4838cf080eb01d41fd8c4280f301d41fa8c4280eb463c2ce8d030dda0f5400e81c480e70d6487292bb121e46ac2a681e7260d01c603891c51a0501c6034859c808301047a0406d9806366420a8cb480cf2d3c050933680c71914a1190910a42038c06880e105650186071852080bf137c1d08fd280b7001c0a240559fd201aa00fc01f0d8d0146257807a809b092400193e703fd012e3228dc0807b19cc224400d801a120c848803c809319ac3318647127100f62ba803d24bd01160bc838480875114332400d801a010c31f400d8af6303c0038043007a463c30c86150c2e06741198f83001a1b342c080450ed6012421981af00b638240a24049a31e048400686cd0b0201143b5803d01b203fa022c575231e185c0ce803d046600347248c0f1f064e54026804529ee03fa022c3e10792112421c400d981e00f42ba918f0c2e06741198f830c2a18649ca804306460d3c19f893f01f205fc049804d00d603fc14c829b051a0e4c8548fcd203238dc767800d0892109c22a8072808718f40218255007a15d42bd934b008a012402580c700a20fec202805390b621ba028c45f0816010c398918f041600f401b83e1009a03fc2248457106a4944473404d87c2211c4148983122e0b9c4a4404b8aea00f49a5804908be07e4021827b0ada463c36688c506260f8408682991ce60f8c9be80ff069101262ba8f03007a15ec2b68045009208b411a804b000e303c1198f830812294c41190b915c9012e8c7803d046a012a024c46900860e2c01e85750af60114116822502ee00dc0a294832316255402a943b0f19010e8c78042808b3b84a2840438aea01ac090403d8aea00f4322947f008616049f6864529da51640d483ed0411010e2bd864529da3f6c2c084cf0d02198c814861902ca45da01ec6450cc61914332857b0c8a010c307835d0b3600f2021c64506623e8c1654041872a238a00fc3fb003e0fdc1fc80410a3a011421a8283003204a4026404180a2014c00f83f907ee010400c8fd70a2a010c02a83f5009215e402d80ff0e16048202dc43714a501561218f8280a7014430183f90082010c00f83f7003209542ba804d07ea165409480cd066a17fc2458789031e23b437a80ff200a365c091812d07723c544cb4051803e0fe41fb80410032027c33f804d8ae20df4125853e8083010404d926505c101061fc801f04ca3e0c2cd8591003e09c45b0837505c206ac2ff83f30a2a081c49f83251235007e00f84350cca19ac89886e30dca1b743248b61029a06ac51585fe803f010400f80458a3a2384073868d0352) (ReplayFast.packedGroup 6 0x3761e78939010a2142045c08b0709036e1d1822881b3092c3d840d3888e0464a1140c98d9a17cc393408f801e1fba046c08d10de11243008b8c811b1bfc9a380511679017602e8b75001e0eb438385d9034a22dc59e405d8006003c22c4011a1ca4aec2a6841506b2115422b890f235603cc0f380dc8017003419390f52a2e002c06485848017545c00680110df2002c607854100ba0d4407e950280170c9c37c800d0a8236f449c805d06a21b3421780fd0016508202ed0f507b218ac07282032281002e6de894b0c92198c00586648067191433180db27f24244352808d0c8a53b400686f90e9200442b594870632111425c82c9121900be069806a801f00bc019800f0c0a122c8028123101e007436986cf004a112400383810cb22e12017c033064e0a7c00382550066003c4078037004a1124017839b14d900be0128033001e1814245880f0892027c5aa91bd0921003e0078033006e164c0128709003a1bac224897d15c2366402c85d91b52343414f903123260c5a007c00f01de10c4a55808f01d9003e003803701de0094384805d001e03645c48b750bb200bc8ac8a5c81b30094019805d073e0a7a02ec007006600dc2c980250e120074375805d01b2015c2ec80eb237a026410740d9806600dc0038593003a1bac02e80f4806700dc07780d9004a11240198db9198a456457040d9800e009438480d901ee0694007816705261a741cd40f7806600740778025044247d495c93cb08161a4c08180f70d8a3c441cd82d71f1630d206cc0070066007407780250e121b4c36780d9044247d4205810301f232ec7888ad28207001c5338f11165103e649680f79086180206cc6ff2936069407b88bd0cb100ce077808f006610c4a5580ec806700cc07c404f91de040a019c01d0dd608d41e2816708022054a4787b7009e041c06c829507fa03f48858033029d041e230830481df041c012844901de00346d480250892001c9ed94af006e2b82083c0ef003a1bac4b6836081df009438480ef01f2041c14f825502121764003809f16e90426077810701f200942248d0d12fa099a083c037004a112457080591b51040e6c9805915a103e60128709089227ba077c0250e121ab4008884f01de03e46a385d700ae255c40640f9909e004435680250e1211242ea85d90d4624a440640f78dfe526c02c8ab281df004400380250e1200743758593006e017407785d900ae03d680580f1a37a01ba077c0370022020e0418d8a81db200472a8431078a059c8ec83ff27fe0eec3e487791e520e9c34740eb907e01644a8405da326017411d85b881d3095404f40e7804a1b22017c00710aa00bc58e40e387ea0aaa070cf272431037e089941080e708bc03940dd845e4c1a057d0fd1c6e13ac057407fa71e3d04349825500fd036618e831108dd0086856846e802735f45b440019b060004009802080bf35c465e8cae809b00dc5624021a31e0482009cce70042004c2bf804d07fe0fec02480770ccd01360108013009a001c2b8806f04aa017c1cd885e80bf008420c8012809b15c4124404987860122010c0131a120fd40038b6d004201346b78401145a4bcc8058d3e809b543c0038b6d128e051c5fe8d79080228b402686011add0136979890f1f3a34fc12a812306d100866328021080201ba010c00729762db2009c021009a35fc003805f166e015c0098c3e80bf001c5b48c6300be494c12a806b1ae9017e06c80c5295e244c12a806f080e017a06cc02501af15ec03640bf806e02fa067d2f305d901366bf857119cd00861fc8021000e013402b8571017f35e405f809a809b00846bf83fb0ae2001c0068b3719c62804979832719a5008600380370042342459b805700d60954026839a8043008403580cf087603747d240cf81fe07fc010806b04aa001c5b680cb921e2ff2010c0cb019e2b0c6bc89470c020082067c1ff01fd032e6ba800716d20094065409b96da2b0ca578d78800300dc6c18e950002033c04d8caf158a4ea45628d7107f63dd4517409b9b06000406780c5157e339c04d80d906e2035c06ec6fb06de10ec1db80dd07f642e41f940dd9cbe0c6c3748f1902360a0204dc09b125a35d406bc07d17f1033e74a81211d2a031467380cf01ae03664968d7481af2af4541866d00be0d6c45283810e1216a48058aac80bf2a8402f88a4819f033c1b88120819f09540678ac518ce32bc195945b01ae3612000cd83018a3a540008ced00ae0fd461f835b080228047f08cd324a6095414f400187ea100400040cf86e2095413280d907350006067800118ce28bc06e80de81af099432280d71ff9037e1ad86091fc2350206ec94904aa09941388e77024604bc6a084af101100060678d8306e20954132800101b3000c03d864501af0ed425681528003360c35f890f01ae1bec40084311caa0f0c10e81b1073a43c48548f291f9a109c00040d7a4a6243c5cf40cf819e35d206ad0dd17ed033e1fa80cf158a248c63340cf8cda032ea578abe818f09ac1b840c5800e2da2061c3a90e0902b603580ad027a0152060c26505ed02fe01280c4816b402403540418d4a010204bd3dd1689024e0068010803f424400f40918dde19c438240898ce21092036c20d012e024c048806d092e351c6b0898517d501b60368d6113de1f4a036c22f028e02d4601806d04de))) (q (ReplayFast.packedGroup 6 0xa41568065121e26bc4438b48816319cc8eb85d721ba2f92046c0070076298c53a89991ff62ab201dc05d000e545c016803b135e250c4e3403b80ba00146c18039007629d4193867300de2f5c12a8b4f26ee1b0c15682fd17f500ee01c867300ba00146c180071286298c193806f169209545a7937700761b0a02ec039002e001c5b38bf714520d647f08d3b00ba402c4cf802c80bb001c0468b66807300e402e80ab802e35d2031c0050892360a02ec03901560f446bd83ff07a22a9201cc0ab07a200e45ff8d8706b20ffc56280630162002c1fa8d830ae2319c093805d1b0902c61e88a2f1a8204bc1fa926318cd018e1e8800d1ae22ffc5178d2300c6350409783590b6200b42cc838280c70ffc5628d231292002c44386bd04ca122c6de834a807302ac0028d830dda00e40378255015e0ffc031890f015300344e3889317ea29d40548bd680c700341ff806f04aa00146c186ed07ea53840318003121e2f946f18bf4815f01e45fe4039815600e45fe8a2d015e01ec25a84ad1a7e4d6c01640af9286033c69f4039800a360c37680ab001a15c401680af0072000c5fa85d90e0502be2b8805d8c8a0ffc6e0805c8157001c1e88af716da2dbc377801716ce00345ba80ab16ae02bc2b88de307fe017400140af800e00345ba8b570baa0ffc0028d8310be01bc1fa890500c6000a055c007001a2dd41ff8a63000a360c42f89af064e2d24054c0a90bb2099c016405180a200b2054c887004e241204ec3f914e901964e38a75169e2f5a01ec03d005900261c98017001227d40328c9f000e3fec5934065a77e001c593400980ca0e4c07f800921b9024e0038b8480130f841c980171b5220741c980171b52001c5bf801b0dfe0024805808da66601ba032c6ef0e0a01941f38323082a3f749b5406587ce10540328393002e3692040c00715f501fe0328455197501c605d8be880cb1b048ee404795b619b4574402da31e00b201cc90f04aa1af2016c02d0242000c38286ef001e2f2a016c039024200b4021c00f024100e6090800f000e048401c8bcb008601f41198a5c80870484003803900662f2c0ce800d008e010a02ec6450cca09940718926808f2f2c32286631b82122c03e89a9110e2cca01cc0070c8a04846848047179600e46e0808d014a333a01cc0391a12017409080071796006c86e815f04aa114448783bf1e210176090800717960b4c12a826b121e2972025c80f0035011e5e5803902423424003804700d609ac03f82b714b9011e09080070096010e37780470e0d00e601c8121000e2f2c37787050e0e01ec0af8043096a011c03e8b1d07ea0fac13a88fa808f01f47a7404397961bbc382815f04aa01ec2458645008601f459980671351010e5e5840100fa2c7201cc121000e2f2c3228fa300fa2972016c071013a00e2015c9bf025e2bba00dc02d0046010c00d86f9000e003c015804700b7005c4fc40478dfe016c02e804725e602c202ec0170521016e00b82788087010c011800500b5010e41786450df253b402e874500864244486405d8c8a1be4a7680430cc624341f492cc805f09c4017405793ae4582016c00f0041008e1fd800f003601b401183770e0e006c007806d0766008e011800f004239b40078023080e0084a76864500d60ed428f89390c424f7a011c4070dfe006c007806d00460ddc1cc4023801e0084a768645000e008c37c8ffd1e8202a48c288e3022a1abc4bd9321017a24e2011c00f00421be435880231072238a011c005000e003c20386ff0036015c036805d06ee02cc05882610e0e00b42ea8cb300462b2202ec06d0681015e00781f7004100ae35288b30191006e007801b07f6001415c401b801e006c11b80208037001c01b801b001e00840158459000e1914037825500f6122c5338b4d00ce26d2015c017004201bc12a8007000a299459389b316960b8c191832b11a62e2200dc06f04aa027c003803700de0084300802b003653b413b402181fe001601b802100ba001440084311caa024c194400587ea015c03b80050aca157a002c02100ae0fd403b80650802038404080050aaa162c25680d906e102061fa80770df2008402b8401000e040407e8081064e0bc417083cf2821020607e834d00421be4324825301020f3c15040818df20174010805707ea034407080e501f6198429f40658af2199a02ec021043a0fd4010805d02be001c02b84010c8a402402a87050dde4db41d689cd07622f2a02ec02104ca008402b805d112253b42cf893880bb0084a7686450df2001c374837901560f3c118808101bd015e02b83f500ba01dc300405daa1e015e010805700d6000c00382550736017202bc0e1004201ac1fa80650df2001c32283b5022a08741b5404990a20cb2010c401001e00840038147009201bc12a837700a7266c016404980420fd402483ff00ee15cc0554049800601240a38290809301241fa814b01d901261fa8049133600861ff83f500a6015c01080770b02199a02bc6ff0042051c004829080a7014c02b86ff115d015e010814705ea015c37f89e90bb2164c4bc85b5200a0e84429812302a205cc0b880ae80a700840a383770e0a1bfc00188d300110086a87805301d610c440083c50c520082075d50f057e3952029d50f1caa10c4a7e82bf0786014a072c00706d614a2070c40101c1) (q (ReplayFast.packedGroup 6 0x82c1fd8c3308ae2ee4659916080830ecc383403f87f230ca01dc099038500e600780208047004c0108023007203fca7680c08073004c0108605095209ac1fa900500ee16fa011c02104e2004a010c01302be1c2400980210c8a01540af8449005a175c00d81c680430084009815f011d002e0168013001a002c4eb801b2825002e009800b003f03fca768c0f0569002e00983270026002c1e7800d124e0d3c2aa93ef007e21da009c01f002600b433880910112006c2248bf2803f0834009cc0d002600248de8013005a001c00f800913962bec4168be8803f006c00f8c9f0bae4ef200fc3fb003600742eb89d71ab2060462c401d80364ef2009c005028e4ef400e8023028e007c009802d0bb2207c09183dd1655008e00e802d00460fac4eb4023a2c20ff40a3840117d201c4784401d87fa051c200802d0072008c4eb801d112e00b401c80570047051c01c801f005a15d401185d717d2267c6aa4039828e00e42008013200a048c1fa8f9d0002272c5d181930381008e002814722c2008c60a40398802004c01690050002051c00283f5007217646358d9314625204974403987ea048c0a3916124c62e8a00fc401003d008e37f890522c219cc142401f87fa0ffc0098147005a01bc12a813f003e175c487860517d1007e0028147277900760a3847c80270ff40a38b7e8003463c00e80390242101c0038001002619c455f94af16d1004e009801d003e00e46c181210046002c0078bf68027007c00e81210072360c011800b1aea007420380070026243c5b44039803e0104090801d0e26010c07f803b00720b540268d74807300e401d81210082010c07f8713003e00740268abc807700742038abf003a10145b489230086007420283fb173e386c587401f803e048402080b0803f0484003801f007635e45b680391586026c12d8025019500ee02f8121003e001c0308037018600ea030c12100c2017ca578037157d018e007806c80c3017c090801f008232ac01b8abd0656039c06a405f8242009400f866d17ee001c5b38041195619cc0398000803f007c0208cac803f018c12a812100be01840749253003e2e7a031c121003a057c056801b011d0186003800f15ed017e0908645005e53b400e805f1b06008c05682650146007202fc121000e017c03e8b6c80bf1054090801d080e001c03e8f1114c50176322802907464614030835280631914018897b014e3ff4132815280a319143a2802908f63ff2026c64501b50106200801c8073101c00e401f87f600768c78121001e031400e80ab003e01f45da401f8156007407f8645018a00e400f8041138e2f9441b85d7005a3f6412a80b48083031401c801b00e6360a00fc01f01560034062862f098202ba01cc065000e007c31784c100722d9c006806316d900e602e832700de095404f832700de095400f800d019601441cd40359fca01ba00fd18f0072007400f8ca9195e02cc01a8cab00b200dc5444035803a001c59189f125e6327c01988b70139007e6b68007007201040438a2f16de319c026801f0c8a00d46a0812f1f3a2ffc458805f005a198c4bd82810661017e0508d40806b00e4026801f00661914043804118ce28bc00e91b51aee2b5200fc039009a021c51782110082319c4a4800716de00741fc8ac508ae017c0458123025e303c6a08dbd003e002c3b78d2315aa21cc01a8ae7031e066a026c0871af60134043804118ce02340038dd516dd02360038b6f145e35041fc93611589021e02e80b3011a010401c80331b06021c4ee92f318aa22dc55a802c810f00e405980331b06191404388b7005a17648b083f91b8200e46bb80a8810f00e405980331b061bb40468087107a286a043c03325e6003c8c091b4803f0fe400f84b5010e052406640b3803a02c2046c01d011a02c600780fe811b001c4d782110072003c0558af700661ffc6c14041800e00e404689af16de0844058805d07aa0104a128d828163084400e80ff284a00042ec82da811b52ec090806f00ba0234700801b013b00b455a8d8280bb003c0554039800e01746b6803916da28b4632918f1b0e4bcc69f925304aa01bc05f808da26e381a032c00f002d00e600e805d000e00e461789f116460d6c9318fe102460a7201cc05d1ada02344ee8039081e00dc0328998807301746b6808d0002463c01c8a2e811b08440468d8300023cac74a8f750099023610894251eea00dc541405da31e007400380b100ba02745fe8d87011a2e2204ec01d000e02745918caf176a32a497980091286327a04ec0b3013a105405e91b51ae102f600e800700124c9c03e8b74813b2fd47ba809c816700040598bf51ae62ffa059c001003a02f405980091af619bc364832b07f22b1205ec007133e2dba05dc6730e0902ce6c180b31286006a059cd7104220fe46f28ac48163017400e8007135e271c8c78a2f011b01f4004405d801e01748e28a2e80cb007478889f080bb003c02e806507f247145624065803a47146578f751ae1017600791c51b0d00ee531805916cd00e62ec87de803b00ec09080051b061bb400e803880770f1c01cc3d1024200ec02e803904d601ba01cc05d000a360c01c84490ce601ec256802c80c71c14028c67300a100ee01c808d007601740028d830dda001c058802d00c6000c03d815f0c8a122c25684a304aa) (ReplayFast.packedGroup 6 0x231e048400280030002003c00c4001801e000400f8002800b46f4001400187ea003c001802329ee00041338053006e001c8708ec10d021854329840100de09dc12083cf23a1000600180230002545c0014001800a004401b80070006020c0048b1301262bec08285c9000100260018053002200245d1925304aa03c2004d3bf000700dc00480030726002c99980128007002400a815f04aa002c00b915d002a0094004815f04aa002c9298b9d14e609c4132807b09160034001864507c21bfc604855d0946068400e4017801200540af825500f6122c005925306fe0e1436c812f0b56002400a815f04e2099403d802507c2003437f85d5181231ac14589c8802b003c0198008801b008422480150012009c00d821d0802005c006800b005200b42eb8673106e2742014c00900f6009c00d821d002653b42518046802b002400a8020803700842248009004e008400b801b045a19140178029181e06b44ed401b8036005c005800902be0954012800d1fb2243c4e8401b8012057c12a8025004e191401086ed002e002c0038673005a157400d803100a20ab401a807505be01e4195802a806b057c12a8025154602947ec898e806300c400480270c8a00bc6078673005a01544ed4031803600240af8255004a002c0038044803700240138645005e303c339802d13b6003400d81a30061009e18180218012009c00780208067002c1cf8012804f00cc016801b0016002401380171d22373c01a848b0306000201ac645001a016a019c009004e0dc412a915d0015009e00480170bae00b47fe848b0036303c25194ed0c8a00bc013800b03424c0452640278012002c00d800f00260954013890f1759009e004800f00260954929800a8043004c12a80b90015005e005801b002e0024007801326662fca00ec9c500ce2f5200bc30300121914006800b002a005c01683710aba3ff412a848b003a29cc5ea806724a627141fd8b9c803b00241b88255013e002a00bc6ed001e02ec5f7401580161bb403c401386e20082004c01b002200245588d59002a327400e801317d2105400b857b1e22355200ac00f002e004c2008014803b0044004801b00d2356200bc009003600440208d58802b001c1e780170ade021446e80430091002600483fb002a003c009857b004e1124013800f0036004400e8c331b4a004403f4027801e006c008801d1866004c00a8adb197e15ec7888dae803b100400440158012004437f8015003a262c7848951007627a200ec01500222cfc0054015802a003c008801c802b003c009812300220024005804f0e2e021400b94c1030a32cc0a894268013006c0038011002a00247c4803e8013002400a8f088013002c097801502460b6c00889cb002600240428870802b002c00885d70baa00b40428015024604bc01390a710e200244e54015801600d42eb802d0baa002c0088015002e106c5954027810a004400b90a7031a30041e78008802b175c2b7802c8017009c0058011042e0054014c02d0bae3e2200ac0271f12009c376800b0022085c00a80070baa15ec5ba40158dfe0054382400b8016031c13580388017002c03480268017001c0148b75001600f40378255006619140138ffd091648540264029801600f40378255006653b432280270dda006c003800d17121c14339807b005a122c28384a3009a011c0258055000200a484282c7024605a4312405583565162025c6ed000e1c1403d848b17120d4c3798056807b00cc01380070096157401e8b8880670c0c013c01b0685002e00d80070066101c005887b00aa009c0078059012e0dc42ae8ffd0a0e128c0d183fb00b9016600392f0804f001c00d803300162d8c0138055000e006c005809727aa19ea02ac0070036002c5b18033000e01545ba400b800e002c5c4840700b229842008c9f0656112401283e715e90166019801b00160164181800717121124018c4070ce600b41fd803080b30164019800b0036183c1818645005e05b4132805b816e01aa019c00b003610040088007164e024c5c4800f15f610541e084488017006c0088033001a024c034857b001500ce200801b002200cc10b809300b3001c4d34033880e003c01940558baa009a022c90f24a60112027c01b0022013a029d00b0045009e38480270fa5012e2b8800a806703fc3228033001625ec0294047846a0372008c011001e0572008c011001e051a008c00f0022016c023892d04b605f2023c05b0022016402580548023003c02f805b0ca20154030866d008e004453e406180be1c1437686ef14fd017e025806280b7194400780d70025015602a806480af297c58f8b0b083e2d5202ac00f012a101414340118022386c54740539e820fec069404d968e26b40338a60802b001c00a4043828204ea01fcc791709005e007804d0096082c021804d046a005c0048bb9002600fc53b857b1bca304201fc04d046a010c00b800904162ee401f8456809b010c0268019802600dc805806f0b2612c41418255002e01541bd82770032091c12283772672015c029800880af004c8058c1506060e143478123103e371202ac0170102004c805806f04aa1bbc00483fd00a501360218017000e016c13c80430036005c63c80418dda0102021c22b001e08b403691bd0036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38672 : (runProg 6 (evenMask 217) (s38672,get4 s38672 0) p38672).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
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
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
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
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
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
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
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
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h51 h54 h58 h61 h64 h76 h84 h94 h104 h107 h108 h115 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s38672 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4060,(R Z7424 u28 28),(R u1 Z3 1)⟩,⟨(R u71 Z746 71),Z4994,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u126 (R u94 Z1542 94) 126),Z5488,(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,⟨(R Z2347 u125 125),Z6799,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z4318,Z7599,(R u84 (R u76 Z184 76) 84)⟩,⟨(R (R Z942 u20 20) u51 51),Z5223,(R (R Z942 u20 20) u51 51),(R (R Z942 u20 20) u51 51)⟩,⟨(R u65 Z1698 65),Z5585,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6901,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4508,(R Z7756 u28 28),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u7 Z1139 7),Z5324,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1871,Z5695,Z1871,Z1871⟩,⟨Z3079,(R Z7078 u108 108),Z3079,Z3079⟩⟩,⟨⟨(R u76 Z589 76),Z4712,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5404,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u104 Z2076 104),(R (R Z5830 u51 51) u115 115),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3469,Z7275,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4104 u51 51) u115 115),(R Z7457 u108 108),(R u65 Z23 65)⟩,⟨Z788,(R (R Z5016 u51 51) u115 115),Z788,Z788⟩,⟨Z1574,Z5505,Z1574,Z1574⟩,⟨(R u107 Z2439 107),(R Z6829 u28 28),(R u107 Z2439 107),(R u107 Z2439 107)⟩⟩,⟨⟨Z267,Z4356,(R Z7641 u116 116),Z267⟩,⟨(R u84 Z1017 84),Z5260,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1740,Z5613,Z1740,Z1740⟩,⟨Z2849,(R Z6936 u28 28),Z2849,Z2849⟩⟩,⟨⟨Z436,Z4566,(R Z7785 u116 116),Z436⟩,⟨(R u71 Z1175 71),Z5342,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1919,Z5716,Z1919,Z1919⟩,⟨Z3256,(R Z7143 u116 116),Z3256,Z3256⟩⟩,⟨⟨Z631,Z4934,Z631,Z631⟩,⟨(R (R Z1366 u28 28) u155 155),Z5424,(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩,⟨(R u121 Z2126 121),Z5852,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3522,Z7309,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4234 u51 51) u115 115),(R Z7510 u116 116),(R u1 Z40 1)⟩,⟨(R u65 Z840 65),Z5044,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1597,Z5525,Z1597,Z1597⟩,⟨Z2507,(R Z6854 u116 116),Z2507,Z2507⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4404 u51 51) u115 115),Z7675,(R u7 Z314 7)⟩,⟨Z1053,Z5288,Z1053,Z1053⟩,⟨Z1761,(R (R Z5644 u51 51) u115 115),Z1761,Z1761⟩,⟨Z2885,(R Z6980 u116 116),Z2885,Z2885⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4631 u51 51) u115 115),(R Z7827 u108 108),(R u76 Z477 76)⟩,⟨Z1217,Z5360,Z1217,Z1217⟩,⟨Z1977,Z5766,Z1977,Z1977⟩,⟨Z3351,Z7185,Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z4954,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u76 Z1423 76),Z5443,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u107 Z2233 107),Z6716,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3642,(R Z7349 u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4285,(R Z7568 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z888 u20 20),Z5198,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1637,Z5550,Z1637,Z1637⟩,⟨Z2596,Z6884,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z331 71),Z4456,(R Z7721 u116 116),(R u71 Z331 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R Z5306 u51 51) u115 115),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1818,Z5671,Z1818,Z1818⟩,⟨(R u121 Z2957 121),Z7024,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R (R Z4675 u51 51) u115 115),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨(R u57 Z1248 57),Z5380,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2023 71),(R (R Z5782 u51 51) u115 115),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3390,(R Z7244 u108 108),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z707 7),Z4973,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5461,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R Z2268 u12 12),(R Z6760 u108 108),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3756,Z7377,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4072,Z7437,(R u1 Z7 1)⟩,⟨Z754,Z4998,Z754,Z754⟩,⟨(R u94 Z1547 94),Z5492,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2409,Z6805,Z2409,Z2409⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4328,(R Z7614 u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z948 84),Z5239,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u65 Z1704 65),Z5591,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6913 u108 108),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z392 1),Z4528,(R (R (R Z7764 u28 28) u108 108) u116 116),(R u1 Z392 1)⟩,⟨(R u7 Z1146 7),Z5328,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1877,(R (R Z5699 u51 51) u115 115),Z1877,Z1877⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z7101,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),Z4730,(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨(R u94 Z1320 94),(R (R Z5409 u51 51) u115 115),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u104 Z2080 104),Z5837,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z3473,Z7280,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4116,Z7468,(R u65 Z28 65)⟩,⟨(R u76 Z795 76),Z5030,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1580,Z5509,Z1580,Z1580⟩,⟨(R u107 Z2444 107),(R Z6835 u108 108),(R u107 Z2444 107),(R u107 Z2444 107)⟩⟩,⟨⟨Z271,Z4366,(R (R Z7650 u28 28) u116 116),Z271⟩,⟨(R (R u84 Z1021 84) u116 116),Z5266,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1746,Z5625,Z1746,Z1746⟩,⟨Z2855,(R Z6942 u108 108),Z2855,Z2855⟩⟩,⟨⟨Z450,(R (R Z4572 u51 51) u115 115),(R Z7796 u116 116),Z450⟩,⟨Z1196,(R (R Z5347 u51 51) u115 115),Z1196,Z1196⟩,⟨Z1923,(R (R Z5738 u51 51) u115 115),Z1923,Z1923⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7154 u108 108),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z641,Z4940,Z641,Z641⟩,⟨Z1375,Z5428,Z1375,Z1375⟩,⟨Z2151,(R (R Z5856 u51 51) u115 115),Z2151,Z2151⟩,⟨Z3547,Z7314,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4252,(R Z7522 u28 28),(R u1 Z44 1)⟩,⟨(R u65 Z849 65),(R (R Z5048 u51 51) u115 115),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1602,Z5529,Z1602,Z1602⟩,⟨(R u121 Z2542 121),(R Z6861 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4416,(R (R Z7683 u108 108) u116 116),(R u71 Z318 71)⟩,⟨Z1067,Z5292,Z1067,Z1067⟩,⟨Z1765,Z5652,Z1765,Z1765⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R Z6992 u28 28),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z481 76),Z4644,(R Z7832 u116 116),(R u76 Z481 76)⟩,⟨Z1223,Z5365,Z1223,Z1223⟩,⟨(R u7 Z1995 7),Z5770,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3357,Z7209,Z3357,Z3357⟩⟩,⟨⟨Z679,Z4959,Z679,Z679⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5448,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R (R u107 Z2237 107) u108 108),Z6725,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3649,(R (R Z7358 u28 28) u108 108),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4292,(R Z7578 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z899,Z5204,Z899,Z899⟩,⟨(R u94 Z1644 94),Z5566,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R (R Z2611 u118 118) u122 122),Z6888,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z335 7),Z4473,(R Z7734 u28 28),(R u7 Z335 7)⟩,⟨Z1105,Z5311,Z1105,Z1105⟩,⟨Z1826,Z5683,Z1826,Z1826⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z7032 u108 108) u116 116),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u107 Z532 107),(R (R Z4694 u51 51) u115 115),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u121 Z1265 121),(R (R Z5392 u51 51) u115 115),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u104 Z2061 104),Z5788,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3420,(R (R Z7253 u28 28) u108 108),Z3420,Z3420⟩⟩,⟨⟨(R u7 Z716 7),Z4978,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u94 Z1478 94),Z5467,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6769 u28 28),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3821,Z7385,Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4082,(R Z7446 u28 28),(R u1 Z15 1)⟩,⟨Z774,Z5002,Z774,Z774⟩,⟨Z1558,Z5496,Z1558,Z1558⟩,⟨Z2429,Z6812,Z2429,Z2429⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4338,Z7620,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z999 84),Z5245,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1723,Z5596,Z1723,Z1723⟩,⟨(R Z2771 u125 125),Z6920,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4536 u51 51) u115 115),(R Z7772 u108 108),(R u65 Z418 65)⟩,⟨(R u71 Z1161 71),Z5333,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1893,Z5705,Z1893,Z1893⟩,⟨(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),Z7122,(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z603,Z4924,Z603,Z603⟩,⟨(R Z1338 u122 122),Z5414,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u57 Z2089 57),Z5841,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3500,(R (R Z7288 u108 108) u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4196,Z7476,(R u65 Z32 65)⟩,⟨(R u76 Z801 76),Z5036,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1586,Z5514,Z1586,Z1586⟩,⟨Z2461,(R Z6841 u28 28),Z2461,Z2461⟩⟩,⟨⟨Z295,Z4376,Z7661,Z295⟩,⟨Z1028,Z5271,Z1028,Z1028⟩,⟨Z1753,Z5631,Z1753,Z1753⟩,⟨Z2866,(R Z6961 u28 28),Z2866,Z2866⟩⟩,⟨⟨Z460,Z4579,Z7802,Z460⟩,⟨(R Z1203 u20 20),Z5351,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R Z5744 u51 51) u115 115),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨Z3318,(R (R Z7168 u108 108) u116 116),Z3318,Z3318⟩⟩,⟨⟨Z649,Z4945,Z649,Z649⟩,⟨Z1386,Z5432,Z1386,Z1386⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z5862,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3608,Z7326,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4260,(R Z7535 u108 108),(R u65 Z65 65)⟩,⟨(R u65 Z856 65),Z5052,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1606,Z5539,Z1606,Z1606⟩,⟨Z2560,(R Z6870 u108 108),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z322 71),Z4428,Z7698,(R u71 Z322 71)⟩,⟨Z1074,Z5297,Z1074,Z1074⟩,⟨(R (R Z1789 u43 43) u51 51),Z5661,(R (R Z1789 u43 43) u51 51),(R (R Z1789 u43 43) u51 51)⟩,⟨(R u57 Z2940 57),(R Z7000 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z493,Z4652,(R (R Z7851 u108 108) u116 116),Z493⟩,⟨(R u84 Z1227 84),Z5370,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R (R Z5774 u51 51) u115 115),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3375,Z7221,Z3375,Z3375⟩⟩,⟨⟨(R u94 Z684 94),Z4963,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R u84 Z1438 84),Z5452,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u107 Z2241 107),Z6742,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3725,Z7362,Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z141,Z4300,(R Z7589 u28 28),Z141⟩,⟨(R u84 Z906 84),Z5211,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1659,Z5570,Z1659,Z1659⟩,⟨Z2680,Z6892,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z340 7),Z4488,(R (R Z7739 u28 28) u116 116),(R u7 Z340 7)⟩,⟨Z1114,Z5315,Z1114,Z1114⟩,⟨Z1833,Z5687,Z1833,Z1833⟩,⟨(R u57 Z3031 57),Z7053,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4700 u51 51) u115 115),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u121 Z1276 121),Z5396,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u104 Z2068 104),Z5821,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z3427,Z7259,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z723 7),Z4983,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1487,Z5471,Z1487,Z1487⟩,⟨Z2332,(R Z6777 u116 116),Z2332,Z2332⟩,⟨Z3854,(R (R Z7393 u108 108) u116 116),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4099,(R (R Z7451 u28 28) u116 116),(R u65 Z19 65)⟩,⟨Z782,Z5011,Z782,Z782⟩,⟨Z1563,(R (R Z5500 u51 51) u115 115),Z1563,Z1563⟩,⟨(R u107 Z2434 107),(R Z6819 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩⟩,⟨⟨Z247,(R (R Z4350 u51 51) u115 115),(R (R Z7628 u108 108) u116 116),Z247⟩,⟨(R u84 Z1007 84),Z5252,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1734,Z5609,Z1734,Z1734⟩,⟨Z2833,Z6925,Z2833,Z2833⟩⟩,⟨⟨(R u65 Z427 65),Z4558,(R Z7778 u108 108),(R u65 Z427 65)⟩,⟨(R u71 Z1169 71),Z5338,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1902,Z5711,Z1902,Z1902⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z7131 u28 28),(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z623,Z4929,Z623,Z623⟩,⟨(R (R Z1362 u28 28) u155 155),Z5419,(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩,⟨(R u121 Z2119 121),(R (R Z5846 u51 51) u115 115),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3506,Z7301,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4214,Z7494,(R u1 Z36 1)⟩,⟨Z811,Z5040,Z811,Z811⟩,⟨Z1591,Z5519,Z1591,Z1591⟩,⟨(R (R (R Z2479 u40 40) u64 64) u176 176),Z6848,(R (R (R Z2479 u40 40) u64 64) u176 176),(R (R (R Z2479 u40 40) u64 64) u176 176)⟩⟩,⟨⟨(R u7 Z304 7),Z4392,(R Z7669 u108 108),(R u7 Z304 7)⟩,⟨Z1044,Z5275,Z1044,Z1044⟩,⟨Z1757,Z5637,Z1757,Z1757⟩,⟨Z2875,(R Z6972 u28 28),Z2875,Z2875⟩⟩,⟨⟨(R u76 Z469 76),Z4588,(R Z7814 u108 108),(R u76 Z469 76)⟩,⟨Z1210,Z5356,Z1210,Z1210⟩,⟨(R u104 Z1954 104),Z5761,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z3323,Z7179,Z3323,Z3323⟩⟩,⟨⟨Z653,Z4950,Z653,Z653⟩,⟨Z1391,Z5437,Z1391,Z1391⟩,⟨(R (R Z2186 u108 108) u122 122),(R (R Z5867 u51 51) u115 115),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3632,Z7337,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4268,Z7554,(R u65 Z69 65)⟩,⟨Z873,Z5193,Z873,Z873⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5545,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z6878 u108 108),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z327 71),Z4444,(R Z7708 u108 108),(R u71 Z327 71)⟩,⟨Z1079,Z5301,Z1079,Z1079⟩,⟨(R u107 Z1793 107),(R (R Z5667 u51 51) u115 115),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u57 Z2947 57),(R Z7005 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z4660,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R u57 Z1239 57),Z5375,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2018 71),Z5778,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3384,Z7232,Z3384,Z3384⟩⟩,⟨⟨(R u94 Z692 94),Z4967,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1464,Z5457,Z1464,Z1464⟩,⟨Z2259,Z6753,Z2259,Z2259⟩,⟨Z3750,Z7370,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4308,(R Z7594 u28 28),(R (R Z165 u12 12) u20 20)⟩,⟨Z917,(R (R Z5217 u51 51) u115 115),Z917,Z917⟩,⟨(R u65 Z1689 65),Z5576,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2735,(R Z6897 u108 108),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4496 u51 51) u115 115),(R Z7748 u28 28),(R u71 Z363 71)⟩,⟨Z1129,Z5320,Z1129,Z1129⟩,⟨Z1848,Z5691,Z1848,Z1848⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7064 u108 108),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z4706 u51 51) u115 115),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1282,Z5400,Z1282,Z1282⟩,⟨(R u104 Z2072 104),Z5825,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z3443,Z7266,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z739 71),Z4987,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R (R Z5483 u51 51) u115 115),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6787,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3918,(R Z7413 u28 28),Z3918,Z3918⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4062,Z7427,(R u1 Z4 1)⟩,⟨(R u71 Z748 71),Z4995,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u126 (R u94 Z1544 94) 126),(R (R Z5489 u51 51) u115 115),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2401,Z6800,Z2401,Z2401⟩⟩,⟨⟨(R u84 Z186 84),Z4320,Z7606,(R u84 Z186 84)⟩,⟨(R Z943 u51 51),Z5227,(R Z943 u51 51),(R Z943 u51 51)⟩,⟨(R u65 Z1700 65),Z5586,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2757,(R Z6907 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4510,(R (R Z7757 u28 28) u116 116),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u7 Z1141 7),Z5325,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1873,Z5696,Z1873,Z1873⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z7089,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u76 Z593 76),Z4716,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5405,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u104 Z2077 104),(R (R Z5831 u51 51) u115 115),(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨Z3470,(R Z7276 u116 116),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4108,Z7461,(R u65 Z25 65)⟩,⟨(R u76 Z790 76),Z5018,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1577,Z5506,Z1577,Z1577⟩,⟨(R u107 Z2440 107),Z6830,(R u107 Z2440 107),(R u107 Z2440 107)⟩⟩,⟨⟨Z268,Z4360,(R Z7643 u28 28),Z268⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5263 u51 51) u115 115),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1741,Z5614,Z1741,Z1741⟩,⟨(R Z2850 u51 51),Z6937,(R Z2850 u51 51),(R Z2850 u51 51)⟩⟩,⟨⟨Z440,Z4568,(R Z7791 u108 108),Z440⟩,⟨Z1182,Z5344,Z1182,Z1182⟩,⟨Z1920,Z5730,Z1920,Z1920⟩,⟨Z3257,Z7146,Z3257,Z3257⟩⟩,⟨⟨Z632,Z4936,Z632,Z632⟩,⟨Z1370,Z5425,Z1370,Z1370⟩,⟨(R u121 Z2128 121),(R (R Z5853 u51 51) u115 115),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3524,(R Z7310 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4236 u51 51) u115 115),Z7516,(R u1 Z41 1)⟩,⟨(R u65 Z843 65),Z5045,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1598,Z5526,Z1598,Z1598⟩,⟨(R u57 Z2512 57),Z6856,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4408,(R Z7676 u116 116),(R u7 Z315 7)⟩,⟨Z1056,Z5289,Z1056,Z1056⟩,⟨Z1762,(R (R Z5645 u51 51) u115 115),Z1762,Z1762⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),Z6986,(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z478 76),(R (R Z4632 u51 51) u115 115),(R (R Z7828 u108 108) u116 116),(R u76 Z478 76)⟩,⟨(R u84 Z1219 84),Z5361,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u7 Z1990 7),Z5767,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3352,Z7195,Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z4955,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1425 84),Z5444,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u107 Z2234 107),Z6720,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3644,(R Z7353 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4287,Z7571,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z892 84),Z5200,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1638,(R (R Z5561 u51 51) u115 115),Z1638,Z1638⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z6885,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z332 71),Z4462,(R Z7727 u108 108),(R u71 Z332 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5307,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1820,Z5680,Z1820,Z1820⟩,⟨(R u121 Z2961 121),(R Z7025 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z4676 u51 51) u115 115),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u57 Z1250 57),Z5381,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u104 Z2057 104),Z5783,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨Z3412,(R Z7248 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4974 u51 51) u115 115),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u94 Z1474 94),Z5463,(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨Z2295,(R Z6762 u116 116),Z2295,Z2295⟩,⟨Z3757,(R Z7379 u108 108),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4074,Z7438,(R u1 Z12 1)⟩,⟨Z758,Z4999,Z758,Z758⟩,⟨Z1553,Z5493,Z1553,Z1553⟩,⟨(R Z2423 u43 43),Z6807,(R Z2423 u43 43),(R Z2423 u43 43)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4329,(R Z7616 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z969 u115 115),Z5240,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1712,Z5592,Z1712,Z1712⟩,⟨(R (R Z2767 u118 118) u125 125),Z6917,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z398 1),Z4532,(R (R Z7768 u28 28) u116 116),(R u1 Z398 1)⟩,⟨(R u7 Z1148 7),Z5329,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1879,(R (R Z5700 u51 51) u115 115),Z1879,Z1879⟩,⟨(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),Z7107,(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),Z4732,(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨(R u94 Z1325 94),(R (R Z5410 u51 51) u115 115),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨(R u104 Z2081 104),(R (R Z5838 u51 51) u115 115),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z3489,(R Z7281 u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4118,(R Z7470 u108 108),(R u65 Z29 65)⟩,⟨(R u76 Z796 76),Z5032,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1583,Z5510,Z1583,Z1583⟩,⟨(R u107 Z2446 107),(R Z6837 u116 116),(R u107 Z2446 107),(R u107 Z2446 107)⟩⟩,⟨⟨Z272,Z4368,Z7652,Z272⟩,⟨(R (R u84 Z1022 84) u116 116),Z5267,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1749,Z5626,Z1749,Z1749⟩,⟨Z2859,Z6953,Z2859,Z2859⟩⟩,⟨⟨Z457,Z4574,Z7797,Z457⟩,⟨Z1197,Z5348,Z1197,Z1197⟩,⟨Z1924,Z5739,Z1924,Z1924⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7156 u116 116),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z644,Z4941,Z644,Z644⟩,⟨Z1379,Z5429,Z1379,Z1379⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z5858,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3548,(R Z7316 u108 108),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4254,(R Z7525 u28 28),(R u1 Z45 1)⟩,⟨(R u65 Z851 65),(R (R Z5049 u51 51) u115 115),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1603,Z5530,Z1603,Z1603⟩,⟨(R u121 Z2550 121),Z6863,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4418,(R Z7691 u28 28),(R u71 Z319 71)⟩,⟨Z1070,(R (R Z5293 u51 51) u115 115),Z1070,Z1070⟩,⟨Z1766,Z5653,Z1766,Z1766⟩,⟨(R u104 Z2914 104),(R Z6995 u28 28),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u76 Z482 76),Z4646,(R (R Z7838 u108 108) u116 116),(R u76 Z482 76)⟩,⟨Z1224,Z5367,Z1224,Z1224⟩,⟨(R u7 Z1996 7),Z5771,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3359,(R Z7211 u108 108),Z3359,Z3359⟩⟩,⟨⟨Z680,Z4960,Z680,Z680⟩,⟨(R u84 (R u76 Z1434 76) 84),(R (R Z5449 u51 51) u115 115),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z6727 u108 108),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3651,(R Z7359 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4294 u51 51) u115 115),Z7582,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z903 84),Z5205,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u94 Z1646 94),(R (R Z5567 u51 51) u115 115),(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z6889,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z336 7),Z4474,(R Z7735 u28 28),(R u7 Z336 7)⟩,⟨(R u94 Z1107 94),Z5312,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z1827,Z5684,Z1827,Z1827⟩,⟨Z3018,(R Z7033 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4695 u51 51) u115 115),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u121 Z1270 121),Z5393,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u104 Z2062 104),Z5817,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z3422,(R Z7254 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z719 7),Z4979,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u94 Z1479 94),(R (R Z5468 u51 51) u115 115),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6772,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3823,(R Z7386 u116 116),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4084,(R Z7447 u28 28),(R u1 Z16 1)⟩,⟨(R Z779 u12 12),Z5006,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1559,Z5497,Z1559,Z1559⟩,⟨Z2430,(R Z6814 u108 108),Z2430,Z2430⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4340,(R Z7621 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1001 84),Z5248,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1724,Z5597,Z1724,Z1724⟩,⟨Z2825,Z6921,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z421 65),Z4540,(R Z7774 u116 116),(R u65 Z421 65)⟩,⟨(R u71 Z1163 71),Z5334,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1894,Z5706,Z1894,Z1894⟩,⟨Z3211,(R Z7124 u108 108),Z3211,Z3211⟩⟩,⟨⟨Z609,Z4925,Z609,Z609⟩,⟨Z1341,Z5416,Z1341,Z1341⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5842,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3501,(R Z7297 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4200,(R Z7477 u116 116),(R u65 Z33 65)⟩,⟨(R u76 Z802 76),(R (R Z5037 u51 51) u115 115),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1588,Z5515,Z1588,Z1588⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R Z6842 u28 28),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z296,Z4380,(R Z7663 u108 108),Z296⟩,⟨Z1030,(R (R Z5272 u51 51) u115 115),Z1030,Z1030⟩,⟨Z1754,Z5632,Z1754,Z1754⟩,⟨(R Z2872 u115 115),Z6964,(R Z2872 u115 115),(R Z2872 u115 115)⟩⟩,⟨⟨(R Z461 u12 12),Z4580,(R Z7806 u116 116),(R Z461 u12 12)⟩,⟨(R Z1205 u20 20),Z5352,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R Z5745 u51 51) u115 115),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨Z3319,Z7174,Z3319,Z3319⟩⟩,⟨⟨Z650,Z4946,Z650,Z650⟩,⟨Z1388,Z5433,Z1388,Z1388⟩,⟨Z2171,(R (R Z5863 u51 51) u115 115),Z2171,Z2171⟩,⟨Z3609,(R Z7328 u108 108),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4262,Z7540,(R u65 Z66 65)⟩,⟨Z859,Z5053,Z859,Z859⟩,⟨Z1614,Z5540,Z1614,Z1614⟩,⟨Z2563,Z6871,Z2563,Z2563⟩⟩,⟨⟨(R u71 Z324 71),Z4430,Z7699,(R u71 Z324 71)⟩,⟨Z1075,(R (R Z5298 u51 51) u115 115),Z1075,Z1075⟩,⟨(R (R Z1790 u43 43) u51 51),Z5664,(R (R Z1790 u43 43) u51 51),(R (R Z1790 u43 43) u51 51)⟩,⟨(R u57 Z2941 57),Z7001,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4654 u51 51) u115 115),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1228,Z5371,Z1228,Z1228⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5775,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z3376,(R Z7223 u108 108),Z3376,Z3376⟩⟩,⟨⟨(R u94 Z686 94),Z4964,(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5453,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2253,(R Z6744 u108 108),Z2253,Z2253⟩,⟨Z3727,Z7364,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4302,(R Z7590 u28 28),(R (R Z162 u12 12) u20 20)⟩,⟨Z909,Z5212,Z909,Z909⟩,⟨(R u1 Z1663 1),Z5571,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2683,Z6893,Z2683,Z2683⟩⟩,⟨⟨(R u7 Z342 7),Z4492,(R Z7740 u28 28),(R u7 Z342 7)⟩,⟨(R u94 Z1116 94),Z5316,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z1834,(R (R Z5688 u51 51) u115 115),Z1834,Z1834⟩,⟨(R u121 Z3045 121),(R Z7058 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4702 u51 51) u115 115),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u121 Z1277 121),Z5397,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u104 Z2069 104),Z5822,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z3428,(R Z7261 u108 108),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z725 7),Z4984,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1499 u125 125),Z5472,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2334,Z6782,Z2334,Z2334⟩,⟨Z3866,Z7404,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4100,Z7453,(R u65 Z20 65)⟩,⟨(R Z783 u12 12),Z5013,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1564,(R (R Z5501 u51 51) u115 115),Z1564,Z1564⟩,⟨Z2435,Z6822,Z2435,Z2435⟩⟩,⟨⟨Z261,(R (R Z4351 u51 51) u115 115),(R Z7633 u28 28),Z261⟩,⟨(R u84 Z1008 84),(R (R Z5253 u51 51) u115 115),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1735,Z5610,Z1735,Z1735⟩,⟨Z2839,Z6926,Z2839,Z2839⟩⟩,⟨⟨(R u65 Z428 65),Z4560,(R Z7780 u116 116),(R u65 Z428 65)⟩,⟨(R u71 Z1171 71),Z5339,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1903,(R (R Z5712 u51 51) u115 115),Z1903,Z1903⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R Z7133 u28 28) u108 108),(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z625,Z4930,Z625,Z625⟩,⟨(R (R Z1363 u28 28) u155 155),Z5420,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5848,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3517,(R Z7303 u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4216,Z7495,(R u1 Z37 1)⟩,⟨(R u1 Z814 1),Z5041,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1592,Z5520,Z1592,Z1592⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z6849,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u7 Z305 7),Z4396,(R Z7671 u116 116),(R u7 Z305 7)⟩,⟨Z1046,Z5276,Z1046,Z1046⟩,⟨Z1758,(R (R Z5638 u51 51) u115 115),Z1758,Z1758⟩,⟨(R Z2876 u115 115),Z6975,(R Z2876 u115 115),(R Z2876 u115 115)⟩⟩,⟨⟨(R u76 Z470 76),Z4624,(R Z7815 u116 116),(R u76 Z470 76)⟩,⟨Z1212,Z5357,Z1212,Z1212⟩,⟨Z1957,Z5762,Z1957,Z1957⟩,⟨Z3325,Z7181,Z3325,Z3325⟩⟩,⟨⟨Z654,Z4951,Z654,Z654⟩,⟨Z1392,(R (R Z5438 u51 51) u115 115),Z1392,Z1392⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R Z5868 u51 51) u115 115),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3633,(R Z7339 u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4272,(R Z7555 u116 116),(R u65 Z70 65)⟩,⟨Z882,Z5194,Z882,Z882⟩,⟨(R u94 Z1633 94),(R (R Z5546 u51 51) u115 115),(R u94 Z1633 94),(R u94 Z1633 94)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R Z6879 u108 108) u116 116),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4450 u51 51) u115 115),(R Z7714 u108 108),(R u71 Z328 71)⟩,⟨Z1082,Z5302,Z1082,Z1082⟩,⟨(R u107 Z1796 107),Z5668,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7018 u108 108),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R Z519 u43 43),Z4666,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u57 Z1242 57),Z5376,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2019 71),(R (R Z5779 u51 51) u115 115),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3385,(R Z7234 u108 108),Z3385,Z3385⟩⟩,⟨⟨(R u94 Z695 94),Z4969,(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5458,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2264 u12 12) u43 43),(R Z6754 u28 28),(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3752,Z7371,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4312,(R (R Z7595 u28 28) u116 116),(R (R Z166 u12 12) u20 20)⟩,⟨Z928,Z5218,Z928,Z928⟩,⟨(R u65 Z1692 65),(R (R Z5578 u51 51) u115 115),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6898,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4500,(R (R Z7750 u28 28) u108 108),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u7 Z1132 7),Z5321,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 Z1851 104),Z5692,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u121 Z3057 121),(R Z7072 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z4707 u51 51) u115 115),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1288,Z5401,Z1288,Z1288⟩,⟨(R u104 Z2073 104),Z5826,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z3445,(R Z7268 u108 108),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z740 71),Z4989,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5484,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6789 u108 108),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3934,Z7416,Z3934,Z3934⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4064,Z7428,(R u1 Z5 1)⟩,⟨(R u71 Z749 71),Z4996,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5490,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2403,(R Z6802 u108 108),Z2403,Z2403⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z4322,(R Z7608 u108 108),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u84 Z944 84),Z5235,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u65 Z1701 65),Z5588,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2758,Z6910,Z2758,Z2758⟩⟩,⟨⟨Z387,Z4516,(R Z7758 u28 28),Z387⟩,⟨(R u7 Z1143 7),Z5326,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1874,Z5697,Z1874,Z1874⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z7091 u108 108),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),Z4720,(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5407,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u104 Z2078 104),Z5833,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z3471,Z7277,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4112,Z7462,(R u65 Z26 65)⟩,⟨(R u76 Z791 76),Z5020,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1578,Z5507,Z1578,Z1578⟩,⟨Z2441,Z6832,Z2441,Z2441⟩⟩,⟨⟨Z269,Z4362,(R Z7646 u28 28),Z269⟩,⟨(R (R u84 Z1019 84) u116 116),Z5264,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1743,Z5615,Z1743,Z1743⟩,⟨Z2853,Z6939,Z2853,Z2853⟩⟩,⟨⟨Z446,(R (R Z4570 u51 51) u115 115),(R (R Z7792 u108 108) u116 116),Z446⟩,⟨Z1184,Z5345,Z1184,Z1184⟩,⟨Z1921,(R (R Z5733 u51 51) u115 115),Z1921,Z1921⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7148 u108 108),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z635,Z4938,Z635,Z635⟩,⟨Z1372,(R (R Z5426 u51 51) u115 115),Z1372,Z1372⟩,⟨Z2136,(R (R Z5854 u51 51) u115 115),Z2136,Z2136⟩,⟨Z3545,Z7311,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4244,(R Z7518 u108 108),(R u1 Z42 1)⟩,⟨(R u65 Z845 65),Z5046,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1600,(R (R Z5527 u51 51) u115 115),Z1600,Z1600⟩,⟨(R u121 Z2538 121),Z6857,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4412,Z7677,(R u7 Z316 7)⟩,⟨Z1060,Z5290,Z1060,Z1060⟩,⟨Z1763,(R (R Z5646 u51 51) u115 115),Z1763,Z1763⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z6988 u108 108),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z479 76),Z4636,(R Z7829 u108 108),(R u76 Z479 76)⟩,⟨(R u84 Z1220 84),Z5362,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u7 Z1992 7),Z5768,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3353,Z7196,Z3353,Z3353⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z4956,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u76 Z1426 76),Z5446,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u107 Z2235 107),(R Z6721 u28 28),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3645,(R Z7355 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4288,Z7572,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z894 84),Z5202,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1640,Z5563,Z1640,Z1640⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z6886,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z333 71),Z4464,(R (R Z7728 u108 108) u116 116),(R u71 Z333 71)⟩,⟨Z1103,Z5308,Z1103,Z1103⟩,⟨Z1821,Z5681,Z1821,Z1821⟩,⟨(R u121 Z2962 121),Z7026,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),Z4683,(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R u57 Z1253 57),Z5390,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u104 Z2058 104),Z5785,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z3413,(R Z7250 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z713 7),Z4976,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u94 Z1475 94),Z5465,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2310,Z6764,Z2310,Z2310⟩,⟨Z3795,(R Z7381 u116 116),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4076,(R Z7440 u108 108),(R u1 Z13 1)⟩,⟨Z761,Z5000,Z761,Z761⟩,⟨Z1554,(R (R Z5494 u51 51) u115 115),Z1554,Z1554⟩,⟨(R Z2426 u43 43),(R Z6808 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4330,Z7617,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z997 84),(R (R Z5242 u51 51) u115 115),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1713,(R (R Z5593 u51 51) u115 115),Z1713,Z1713⟩,⟨(R (R Z2769 u118 118) u125 125),Z6918,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4534 u51 51) u115 115),Z7769,(R u1 Z405 1)⟩,⟨(R u7 Z1149 7),Z5330,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1885,(R (R Z5701 u51 51) u115 115),Z1885,Z1885⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z7112,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),Z4921,(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨(R u94 Z1326 94),(R (R Z5411 u51 51) u115 115),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R u104 Z2082 104),Z5839,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨Z3491,Z7282,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4120,(R Z7472 u116 116),(R u65 Z30 65)⟩,⟨(R u76 Z797 76),Z5033,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1584,Z5511,Z1584,Z1584⟩,⟨Z2451,(R Z6839 u28 28),Z2451,Z2451⟩⟩,⟨⟨Z291,Z4370,Z7654,Z291⟩,⟨Z1023,Z5269,Z1023,Z1023⟩,⟨Z1750,(R (R Z5627 u51 51) u115 115),Z1750,Z1750⟩,⟨Z2860,(R Z6955 u108 108),Z2860,Z2860⟩⟩,⟨⟨Z458,Z4576,(R Z7799 u108 108),Z458⟩,⟨Z1198,Z5349,Z1198,Z1198⟩,⟨Z1931,Z5740,Z1931,Z1931⟩,⟨(R Z3263 u125 125),(R Z7159 u108 108),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z646,Z4942,Z646,Z646⟩,⟨Z1381,Z5430,Z1381,Z1381⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z5859,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3550,(R Z7322 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4256,Z7531,(R u65 Z62 65)⟩,⟨(R u65 Z853 65),(R (R Z5050 u51 51) u115 115),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1604,Z5531,Z1604,Z1604⟩,⟨(R u121 Z2551 121),(R Z6865 u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4420,(R (R Z7693 u28 28) u108 108),(R u71 Z320 71)⟩,⟨Z1072,Z5294,Z1072,Z1072⟩,⟨(R Z1787 u43 43),Z5656,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R Z6997 u28 28) u108 108),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z486,Z4648,(R (R Z7849 u108 108) u116 116),Z486⟩,⟨(R u84 Z1225 84),(R (R Z5368 u51 51) u115 115),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u7 Z1997 7),Z5772,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3372,(R Z7217 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u94 Z681 94),(R (R Z4961 u51 51) u115 115),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R u84 Z1435 84),Z5450,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z6729 u116 116),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3661,(R (R Z7360 u28 28) u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4295 u51 51) u115 115),Z7587,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z904 84),Z5207,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1649,Z5568,Z1649,Z1649⟩,⟨Z2677,Z6890,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z337 7),Z4476,(R (R Z7737 u28 28) u108 108),(R u7 Z337 7)⟩,⟨(R u94 Z1110 94),Z5313,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z1828,Z5685,Z1828,Z1828⟩,⟨(R u57 Z3019 57),Z7047,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z4696 u51 51) u115 115),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u121 Z1271 121),Z5394,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u104 Z2064 104),(R (R Z5818 u51 51) u115 115),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z3424,(R (R Z7255 u28 28) u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z720 7),Z4980,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u94 Z1481 94),Z5469,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6773,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3824,Z7387,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4092,(R (R Z7449 u28 28) u108 108),(R u1 Z17 1)⟩,⟨(R Z780 u12 12),(R (R Z5007 u51 51) u115 115),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1560,Z5498,Z1560,Z1560⟩,⟨(R u107 Z2432 107),(R Z6816 u116 116),(R u107 Z2432 107),(R u107 Z2432 107)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4344,Z7622,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1002 84),Z5250,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1726,(R (R Z5603 u51 51) u115 115),Z1726,Z1726⟩,⟨Z2827,(R Z6922 u28 28),Z2827,Z2827⟩⟩,⟨⟨(R u65 Z422 65),Z4544,Z7775,(R u65 Z422 65)⟩,⟨(R u71 Z1165 71),(R (R Z5335 u51 51) u115 115),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1899,Z5707,Z1899,Z1899⟩,⟨Z3231,Z7127,Z3231,Z3231⟩⟩,⟨⟨Z620,Z4926,Z620,Z620⟩,⟨Z1355,Z5417,Z1355,Z1355⟩,⟨(R u121 Z2115 121),(R (R Z5844 u51 51) u115 115),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3503,Z7298,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4204,(R (R Z7484 u108 108) u116 116),(R u65 Z34 65)⟩,⟨(R u76 Z803 76),Z5038,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1589,(R (R Z5516 u51 51) u115 115),Z1589,Z1589⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R Z6844 u28 28) u108 108),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z297,Z4382,(R Z7665 u116 116),Z297⟩,⟨Z1032,Z5273,Z1032,Z1032⟩,⟨Z1755,(R (R Z5633 u51 51) u115 115),Z1755,Z1755⟩,⟨(R Z2873 u115 115),Z6965,(R Z2873 u115 115),(R Z2873 u115 115)⟩⟩,⟨⟨(R Z462 u12 12),Z4582,(R Z7812 u108 108),(R Z462 u12 12)⟩,⟨(R Z1207 u20 20),Z5353,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R Z5746 u51 51) u115 115),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨Z3321,Z7176,Z3321,Z3321⟩⟩,⟨⟨Z651,(R (R Z4947 u51 51) u115 115),Z651,Z651⟩,⟨Z1389,Z5435,Z1389,Z1389⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R Z5864 u51 51) u115 115),(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨Z3611,(R Z7333 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4264,(R Z7548 u108 108),(R u65 Z67 65)⟩,⟨Z864,Z5054,Z864,Z864⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5543,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2564,(R Z6872 u116 116),Z2564,Z2564⟩⟩,⟨⟨(R u71 Z325 71),Z4432,(R Z7701 u108 108),(R u71 Z325 71)⟩,⟨Z1076,Z5299,Z1076,Z1076⟩,⟨(R (R Z1791 u43 43) u51 51),Z5665,(R (R Z1791 u43 43) u51 51),(R (R Z1791 u43 43) u51 51)⟩,⟨(R u57 Z2945 57),Z7002,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R (R Z4655 u51 51) u115 115),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1232,Z5372,Z1232,Z1232⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5776,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3378,(R Z7228 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z689,Z4965,Z689,Z689⟩,⟨Z1447,Z5454,Z1447,Z1447⟩,⟨Z2254,Z6745,Z2254,Z2254⟩,⟨Z3729,(R Z7366 u108 108),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4304,(R Z7591 u28 28),(R Z163 u12 12)⟩,⟨Z910,Z5214,Z910,Z910⟩,⟨(R u1 Z1666 1),(R (R Z5572 u51 51) u115 115),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2692 u20 20),Z6894,(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4494 u51 51) u115 115),(R Z7742 u28 28),(R u71 Z361 71)⟩,⟨(R u94 Z1119 94),Z5317,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z1838,Z5689,Z1838,Z1838⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7059,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z4703 u51 51) u115 115),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u121 Z1279 121),(R (R Z5398 u51 51) u115 115),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u104 Z2070 104),(R (R Z5823 u51 51) u115 115),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z3430,Z7262,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z733 71),Z4985,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 (R u94 Z1530 94) 126),Z5481,(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨Z2336,(R Z6783 u28 28),Z2336,Z2336⟩,⟨Z3868,Z7405,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4102 u51 51) u115 115),Z7454,(R u65 Z21 65)⟩,⟨(R Z784 u12 12),Z5014,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1565,(R (R Z5502 u51 51) u115 115),Z1565,Z1565⟩,⟨Z2437,Z6823,Z2437,Z2437⟩⟩,⟨⟨Z264,(R (R Z4352 u51 51) u115 115),Z7637,Z264⟩,⟨(R u84 Z1010 84),Z5256,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1736,Z5611,Z1736,Z1736⟩,⟨Z2840,(R Z6928 u108 108),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z430 65),Z4562,Z7781,(R u65 Z430 65)⟩,⟨(R u71 Z1172 71),Z5340,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1905,Z5714,Z1905,Z1905⟩,⟨(R (R (R Z3235 u61 61) u64 64) u191 191),Z7139,(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z626,Z4931,Z626,Z626⟩,⟨(R (R Z1364 u28 28) u155 155),Z5421,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5849,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3519,Z7307,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4224,Z7506,(R u1 Z38 1)⟩,⟨(R u1 Z817 1),(R (R Z5042 u51 51) u115 115),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1594,Z5522,Z1594,Z1594⟩,⟨(R u104 Z2489 104),Z6850,(R u104 Z2489 104),(R u104 Z2489 104)⟩⟩,⟨⟨(R u7 Z306 7),Z4400,Z7672,(R u7 Z306 7)⟩,⟨Z1047,Z5286,Z1047,Z1047⟩,⟨Z1759,Z5641,Z1759,Z1759⟩,⟨(R Z2877 u115 115),Z6976,(R Z2877 u115 115),(R Z2877 u115 115)⟩⟩,⟨⟨Z473,Z4628,(R Z7819 u108 108),Z473⟩,⟨(R u84 Z1213 84),(R (R Z5358 u51 51) u115 115),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u104 Z1963 104),(R (R Z5763 u51 51) u115 115),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z3326,Z7182,Z3326,Z3326⟩⟩,⟨⟨Z657,Z4952,Z657,Z657⟩,⟨Z1393,Z5441,Z1393,Z1393⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z5871,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨Z3635,(R Z7343 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4274,(R Z7561 u108 108),(R u65 Z71 65)⟩,⟨(R Z885 u20 20),Z5196,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u94 Z1634 94),Z5548,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6880 u108 108),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4451 u51 51) u115 115),(R Z7716 u116 116),(R u71 Z329 71)⟩,⟨Z1088,(R (R Z5304 u51 51) u115 115),Z1088,Z1088⟩,⟨(R u107 Z1802 107),Z5669,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u121 Z2955 121),(R Z7020 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z520 76),Z4668,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u57 Z1244 57),(R (R Z5377 u51 51) u115 115),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u71 Z2021 71),(R (R Z5780 u51 51) u115 115),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3386,(R Z7238 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R Z700 u110 110),Z4971,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R Z5459 u51 51) u115 115),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2266 u12 12) u43 43),Z6757,(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,⟨Z3753,(R Z7373 u108 108),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z4314,(R Z7596 u28 28),(R u84 (R u76 Z181 76) 84)⟩,⟨(R Z938 u20 20),Z5219,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u65 Z1694 65),(R (R Z5579 u51 51) u115 115),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z6899 u116 116),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4504,(R (R Z7752 u28 28) u116 116),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u7 Z1135 7),(R (R Z5322 u51 51) u115 115),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z1857 104),(R (R Z5693 u51 51) u115 115),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7073,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z4708 u51 51) u115 115),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1296,Z5402,Z1296,Z1296⟩,⟨(R u104 Z2074 104),Z5827,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3446,Z7272,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z742 71),Z4990,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 (R u94 Z1539 94) 126),Z5485,(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6791 u116 116),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨(R (R Z3955 u51 51) u115 115),Z7417,(R (R Z3955 u51 51) u115 115),(R (R Z3955 u51 51) u115 115)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4068,(R Z7430 u108 108),(R u1 Z6 1)⟩,⟨(R u71 Z751 71),(R (R Z4997 u51 51) u115 115),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z5491,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2404,(R Z6804 u116 116),Z2404,Z2404⟩⟩,⟨⟨Z194,Z4324,Z7612,Z194⟩,⟨(R u84 Z945 84),Z5237,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u65 Z1703 65),Z5590,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2761,Z6911,Z2761,Z2761⟩⟩,⟨⟨(R u1 Z389 1),Z4524,(R (R Z7763 u28 28) u108 108),(R u1 Z389 1)⟩,⟨(R u7 Z1145 7),Z5327,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1876,(R (R Z5698 u51 51) u115 115),Z1876,Z1876⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7097 u28 28),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),Z4724,(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨(R u94 Z1319 94),(R (R Z5408 u51 51) u115 115),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R u104 Z2079 104),Z5835,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨Z3472,(R Z7279 u108 108),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4114,(R Z7464 u108 108),(R u65 Z27 65)⟩,⟨Z794,Z5029,Z794,Z794⟩,⟨Z1579,Z5508,Z1579,Z1579⟩,⟨Z2443,Z6833,Z2443,Z2443⟩⟩,⟨⟨Z270,Z4364,(R (R Z7648 u28 28) u108 108),Z270⟩,⟨(R (R u84 Z1020 84) u116 116),Z5265,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1744,Z5616,Z1744,Z1744⟩,⟨Z2854,Z6940,Z2854,Z2854⟩⟩,⟨⟨Z447,(R (R Z4571 u51 51) u115 115),(R Z7793 u108 108),Z447⟩,⟨Z1186,Z5346,Z1186,Z1186⟩,⟨Z1922,Z5737,Z1922,Z1922⟩,⟨(R (R Z3259 u125 125) u128 128),Z7152,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z637,Z4939,Z637,Z637⟩,⟨Z1373,Z5427,Z1373,Z1373⟩,⟨Z2140,(R (R Z5855 u51 51) u115 115),Z2140,Z2140⟩,⟨Z3546,Z7313,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4248,(R Z7520 u116 116),(R u1 Z43 1)⟩,⟨(R u65 Z847 65),(R (R Z5047 u51 51) u115 115),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1601,Z5528,Z1601,Z1601⟩,⟨(R u121 Z2541 121),(R Z6859 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4414,(R Z7682 u108 108),(R u7 Z317 7)⟩,⟨Z1064,Z5291,Z1064,Z1064⟩,⟨Z1764,Z5648,Z1764,Z1764⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R Z6990 u116 116),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z480 76),Z4640,(R Z7830 u116 116),(R u76 Z480 76)⟩,⟨(R u84 Z1221 84),Z5363,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u7 Z1993 7),(R (R Z5769 u51 51) u115 115),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3355,(R Z7198 u108 108),Z3355,Z3355⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z4958,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1427,Z5447,Z1427,Z1427⟩,⟨(R (R u107 Z2236 107) u108 108),Z6724,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3647,(R Z7356 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4290,(R Z7574 u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨Z897,(R (R Z5203 u51 51) u115 115),Z897,Z897⟩,⟨(R u94 Z1643 94),Z5564,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R (R Z2610 u116 116) u122 122),Z6887,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨Z334,Z4468,(R Z7733 u28 28),Z334⟩,⟨(R u94 Z1104 94),Z5309,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z1822,(R (R Z5682 u51 51) u115 115),Z1822,Z1822⟩,⟨(R u121 Z2963 121),(R Z7031 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),Z4688,(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R u57 Z1254 57),Z5391,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u104 Z2059 104),Z5787,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z3415,(R Z7251 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z714 7),Z4977,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u94 Z1476 94),Z5466,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2313,Z6768,Z2313,Z2313⟩,⟨Z3818,(R Z7384 u108 108),Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4080,(R Z7444 u28 28),(R u1 Z14 1)⟩,⟨Z772,Z5001,Z772,Z772⟩,⟨Z1557,Z5495,Z1557,Z1557⟩,⟨(R u107 Z2428 107),Z6811,(R u107 Z2428 107),(R u107 Z2428 107)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4332,(R Z7619 u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z998 84),Z5244,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1718,Z5595,Z1718,Z1718⟩,⟨(R (R Z2770 u118 118) u125 125),Z6919,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4535 u51 51) u115 115),Z7770,(R u65 Z415 65)⟩,⟨(R u71 Z1158 71),Z5332,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1888,Z5703,Z1888,Z1888⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),(R Z7114 u108 108),(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨Z599,Z4922,Z599,Z599⟩,⟨(R u94 Z1331 94),Z5413,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2083,Z5840,Z2083,Z2083⟩,⟨Z3498,(R Z7287 u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4192,(R Z7475 u108 108),(R u65 Z31 65)⟩,⟨Z799,Z5034,Z799,Z799⟩,⟨Z1585,Z5513,Z1585,Z1585⟩,⟨Z2454,(R Z6840 u28 28),Z2454,Z2454⟩⟩,⟨⟨Z294,Z4372,(R Z7656 u108 108),Z294⟩,⟨Z1024,Z5270,Z1024,Z1024⟩,⟨Z1752,Z5630,Z1752,Z1752⟩,⟨Z2865,(R Z6957 u116 116),Z2865,Z2865⟩⟩,⟨⟨Z459,Z4578,(R Z7801 u116 116),Z459⟩,⟨Z1202,Z5350,Z1202,Z1202⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z5741,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨Z3317,(R Z7167 u108 108),Z3317,Z3317⟩⟩,⟨⟨Z647,Z4944,Z647,Z647⟩,⟨Z1384,Z5431,Z1384,Z1384⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z5861,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3606,Z7325,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4258,Z7533,(R u65 Z63 65)⟩,⟨(R u65 Z854 65),Z5051,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1605,Z5536,Z1605,Z1605⟩,⟨(R Z2556 u115 115),(R Z6867 u116 116),(R Z2556 u115 115),(R Z2556 u115 115)⟩⟩,⟨⟨(R u71 Z321 71),Z4424,(R (R Z7695 u28 28) u116 116),(R u71 Z321 71)⟩,⟨Z1073,Z5296,Z1073,Z1073⟩,⟨(R Z1788 u51 51),(R (R Z5658 u51 51) u115 115),(R Z1788 u51 51),(R Z1788 u51 51)⟩,⟨(R u57 Z2939 57),(R (R Z6999 u28 28) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z491,Z4651,(R Z7850 u108 108),Z491⟩,⟨(R u84 Z1226 84),Z5369,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5773,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3373,Z7220,Z3373,Z3373⟩⟩,⟨⟨Z683,Z4962,Z683,Z683⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5451,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R (R u107 Z2240 107) u108 108),Z6741,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3663,(R Z7361 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4296 u51 51) u115 115),(R Z7588 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z905 84),Z5210,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1657 u128 128),Z5569,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2678,(R Z6891 u28 28),Z2678,Z2678⟩⟩,⟨⟨(R u7 Z339 7),Z4486,(R Z7738 u28 28),(R u7 Z339 7)⟩,⟨(R u94 Z1113 94),Z5314,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z1832,Z5686,Z1832,Z1832⟩,⟨(R u57 Z3022 57),(R Z7049 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4698 u51 51) u115 115),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u121 Z1274 121),Z5395,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u104 Z2067 104),Z5820,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z3425,Z7258,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z722 7),Z4981,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1485,Z5470,Z1485,Z1485⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6775 u108 108),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3825,(R Z7392 u108 108),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4096,(R Z7450 u28 28),(R u1 Z18 1)⟩,⟨(R Z781 u12 12),Z5009,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1562,(R (R Z5499 u51 51) u115 115),Z1562,Z1562⟩,⟨(R u107 Z2433 107),Z6818,(R u107 Z2433 107),(R u107 Z2433 107)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4349 u51 51) u115 115),(R Z7627 u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1004 84),Z5251,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1729,Z5606,Z1729,Z1729⟩,⟨Z2829,Z6923,Z2829,Z2829⟩⟩,⟨⟨(R u65 Z424 65),Z4548,Z7776,(R u65 Z424 65)⟩,⟨(R u71 Z1167 71),Z5337,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1900,Z5710,Z1900,Z1900⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),(R Z7128 u28 28),(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z621,Z4927,Z621,Z621⟩,⟨Z1358,Z5418,Z1358,Z1358⟩,⟨(R u121 Z2117 121),(R (R Z5845 u51 51) u115 115),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3505,Z7300,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z35,Z4208,(R Z7491 u28 28),Z35⟩,⟨Z808,Z5039,Z808,Z808⟩,⟨Z1590,Z5517,Z1590,Z1590⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R Z6846 u28 28) u116 116),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z298,Z4384,Z7667,Z298⟩,⟨Z1038,Z5274,Z1038,Z1038⟩,⟨Z1756,Z5636,Z1756,Z1756⟩,⟨(R Z2874 u115 115),(R Z6967 u108 108),(R Z2874 u115 115),(R Z2874 u115 115)⟩⟩,⟨⟨(R u76 Z467 76),Z4584,(R (R Z7813 u108 108) u116 116),(R u76 Z467 76)⟩,⟨(R u84 Z1209 84),Z5355,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u104 Z1951 104),Z5752,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z3322,(R Z7178 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z652,Z4949,Z652,Z652⟩,⟨Z1390,Z5436,Z1390,Z1390⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R Z5866 u51 51) u115 115),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨Z3613,Z7336,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4266,(R Z7553 u108 108),(R u65 Z68 65)⟩,⟨Z869,Z5056,Z869,Z869⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5544,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2576,Z6873,Z2576,Z2576⟩⟩,⟨⟨(R u71 Z326 71),Z4440,Z7706,(R u71 Z326 71)⟩,⟨Z1077,Z5300,Z1077,Z1077⟩,⟨Z1792,Z5666,Z1792,Z1792⟩,⟨(R u57 Z2946 57),Z7003,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R (R Z4656 u51 51) u115 115),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨Z1235,Z5374,Z1235,Z1235⟩,⟨(R u71 Z2016 71),Z5777,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3382,Z7231,Z3382,Z3382⟩⟩,⟨⟨(R u94 Z690 94),Z4966,(R u94 Z690 94),(R u94 Z690 94)⟩,⟨Z1461,Z5456,Z1461,Z1461⟩,⟨Z2256,Z6748,Z2256,Z2256⟩,⟨Z3732,Z7367,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4306,(R (R Z7593 u28 28) u108 108),(R Z164 u20 20)⟩,⟨Z915,Z5216,Z915,Z915⟩,⟨(R u1 Z1672 1),Z5575,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2719,Z6895,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4495 u51 51) u115 115),(R (R Z7744 u28 28) u108 108),(R u71 Z362 71)⟩,⟨(R Z1125 u118 118),Z5319,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u104 Z1845 104),Z5690,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u121 Z3048 121),Z7062,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z4704 u51 51) u115 115),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u121 Z1280 121),Z5399,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u104 Z2071 104),Z5824,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3441,Z7265,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4986 u51 51) u115 115),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5482,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2339,Z6786,Z2339,Z2339⟩,⟨Z3914,(R Z7407 u108 108),Z3914,Z3914⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4103 u51 51) u115 115),Z7455,(R u65 Z22 65)⟩,⟨(R u76 Z785 76),Z5015,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1566,Z5503,Z1566,Z1566⟩,⟨(R u107 Z2438 107),(R Z6825 u108 108),(R u107 Z2438 107),(R u107 Z2438 107)⟩⟩,⟨⟨Z265,Z4354,(R Z7639 u108 108),Z265⟩,⟨(R u84 Z1013 84),Z5257,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1738,(R (R Z5612 u51 51) u115 115),Z1738,Z1738⟩,⟨(R Z2848 u51 51),(R Z6930 u116 116),(R Z2848 u51 51),(R Z2848 u51 51)⟩⟩,⟨⟨(R u65 Z431 65),Z4564,(R Z7783 u108 108),(R u65 Z431 65)⟩,⟨(R u71 Z1174 71),Z5341,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1914,Z5715,Z1914,Z1914⟩,⟨Z3255,(R Z7141 u108 108),Z3255,Z3255⟩⟩,⟨⟨Z629,(R (R Z4932 u51 51) u115 115),Z629,Z629⟩,⟨(R (R Z1365 u28 28) u155 155),Z5423,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5851,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3521,Z7308,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4228,(R Z7508 u108 108),(R u1 Z39 1)⟩,⟨(R u1 Z823 1),Z5043,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1595,Z5524,Z1595,Z1595⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),(R Z6852 u108 108),(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4403 u51 51) u115 115),(R Z7674 u108 108),(R u7 Z312 7)⟩,⟨Z1049,(R (R Z5287 u51 51) u115 115),Z1049,Z1049⟩,⟨Z1760,Z5642,Z1760,Z1760⟩,⟨Z2878,(R Z6978 u108 108),Z2878,Z2878⟩⟩,⟨⟨Z476,(R (R Z4630 u51 51) u115 115),(R Z7821 u116 116),Z476⟩,⟨(R u84 Z1215 84),Z5359,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5765,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z3327,(R Z7184 u108 108),Z3327,Z3327⟩⟩,⟨⟨Z663,Z4953,Z663,Z663⟩,⟨(R u84 Z1422 84),Z5442,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u107 Z2228 107),Z6713,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3641,Z7347,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z88,Z4284,(R (R Z7562 u108 108) u116 116),Z88⟩,⟨(R Z887 u20 20),Z5197,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u94 Z1635 94),Z5549,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z6883 u116 116),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4452 u51 51) u115 115),(R Z7719 u108 108),(R u71 Z330 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R Z5305 u51 51) u115 115),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R Z1814 u115 115),Z5670,(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R u121 Z2956 121),(R Z7023 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z522 76),Z4672,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u57 Z1245 57),Z5379,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u71 Z2022 71),(R (R Z5781 u51 51) u115 115),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3388,Z7242,Z3388,Z3388⟩⟩,⟨⟨Z705,Z4972,Z705,Z705⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5460,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2267 u12 12) u43 43),Z6758,(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3754,(R Z7375 u116 116),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4316,Z7597,(R u76 Z182 76)⟩,⟨(R (R Z940 u20 20) u51 51),Z5221,(R (R Z940 u20 20) u51 51),(R (R Z940 u20 20) u51 51)⟩,⟨(R u65 Z1695 65),(R (R Z5580 u51 51) u115 115),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z6900,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z368 71),Z4506,(R (R Z7755 u28 28) u108 108),(R u71 Z368 71)⟩,⟨(R u7 Z1137 7),Z5323,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5694,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z3071,Z7076,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z586 76),Z4711,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z5403 u51 51) u115 115),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u104 Z2075 104),(R (R Z5829 u51 51) u115 115),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z3447,(R Z7274 u108 108),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z745 71),Z4992,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 (R u94 Z1541 94) 126),Z5486,(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6796 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z4056,(R Z7419 u108 108),Z4056,Z4056⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38672 ok38672)
