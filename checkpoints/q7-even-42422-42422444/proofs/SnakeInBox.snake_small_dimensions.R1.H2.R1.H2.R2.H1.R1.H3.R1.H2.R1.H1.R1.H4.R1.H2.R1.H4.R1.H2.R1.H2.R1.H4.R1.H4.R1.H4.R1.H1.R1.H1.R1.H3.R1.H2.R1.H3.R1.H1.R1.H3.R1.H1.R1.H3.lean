import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s34991 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13422362631) (lf 130854232637544) (lf 57349)) (node (lf 90067113590792198824411146) (lf 7527082324569524437036) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 110514274869385) (lf 9371954901322555981888) (lf 110514274869385) (lf 110514274869385)) (node (lf 974947) (lf 6272586616372495335436) (lf 974947) (lf 974947))) (node (node (lf 13691363460) (lf 94568200896536) (lf 13691363460) (lf 13691363460)) (node (lf 12550824099) (lf 9150611975841031946284) (lf 12550824099) (lf 12550824099)) (node (lf 5839151123) (lf 8486484176279750525014) (lf 5839151123) (lf 5839151123)) (node (lf 140204310388927) (lf 7453250299084138692628) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 118209782161559) (lf 9371864807339775852568) (lf 118209782161559) (lf 118209782161559)) (node (lf 105016045559979) (lf 8486529193584326639668) (lf 105016045559979) (lf 105016045559979)) (node (lf 999919527894007962) (lf 1103473178505953306) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260711) (lf 104463939911706) (lf 3260711) (lf 3260711))) (node (node (lf 2886000675) (lf 119859250413626) (lf 2886000675) (lf 2886000675)) (node (lf 8338874188302428700867) (lf 8486367067296275890234) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7047258149) (lf 675614717875765256) (lf 7047258149) (lf 7047258149)) (node (lf 3539285) (lf 130852890460196) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1597603) (lf 837764092583575563) (lf 8191246189211708604484) (lf 1597603)) (node (lf 3020201997) (lf 8412535047308448284716) (lf 3020201997) (lf 3020201997)) (node (lf 1679437) (lf 9371900862525073948744) (lf 1679437) (lf 1679437)) (node (lf 1108019663920054450) (lf 6272640659568023879692) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 5436088337) (lf 6862963498122637312024) (lf 5436088337) (lf 5436088337)) (node (lf 9002839869819446395028) (lf 7896044232040197341236) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1531270608053633044) (lf 9371981937213971415130) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3457285) (lf 111060607123476) (lf 3457285) (lf 3457285))) (node (node (lf 101715094462613) (lf 9150611964845915668504) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564735) (lf 7527136373262611120182) (lf 1564735) (lf 1564735)) (node (lf 69825364451407) (lf 1103478676869480486) (lf 69825364451407) (lf 69825364451407)) (node (lf 3424565) (lf 7231916398394055458848) (lf 3424565) (lf 3424565))) (node (node (lf 55528894275589) (lf 112163608428616) (lf 55528894275589) (lf 55528894275589)) (node (lf 125907840344261) (lf 8043735281518988918842) (lf 125907840344261) (lf 125907840344261)) (node (lf 61029808136231) (lf 7453223270889304653832) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490145) (lf 11140923430) (lf 3490145) (lf 3490145)))) (node (node (node (lf 10000375941) (lf 1144013269854748683) (lf 8781650087062056714310) (lf 10000375941)) (node (lf 3288719399) (lf 9150449846254446313516) (lf 3288719399) (lf 3288719399)) (node (lf 121509793800333) (lf 8486457149184428113996) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114800375) (lf 909828289194442764) (lf 17114800375) (lf 17114800375))) (node (node (lf 7748434236364146507923) (lf 8486313005409049673752) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 8265042163909842763828) (lf 101717107859607) (lf 101717107859607)) (node (lf 12618104422856248573974) (lf 1103475376321282056) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3244303) (lf 91269531746326) (lf 3244303) (lf 3244303))) (node (node (lf 10404369013426299748362) (lf 136350985551916) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 140200686117047) (lf 8412634131997808754742) (lf 140200686117047) (lf 140200686117047)) (node (lf 193520556818512) (lf 2007224) (lf 193520556818512) (lf 193520556818512)) (node (lf 3244351) (lf 7674737335355692335136) (lf 3244351) (lf 3244351))) (node (node (lf 125905692565637) (lf 139651667968076) (lf 125905692565637) (lf 125905692565637)) (node (lf 47833655337027) (lf 9150620990736868098106) (lf 47833655337027) (lf 47833655337027)) (node (lf 66527500755017) (lf 8191147077034557440008) (lf 66527500755017) (lf 66527500755017)) (node (lf 3342703) (lf 104465416306736) (lf 3342703) (lf 3342703)))) (node (node (node (lf 9740205143286557491204) (lf 1026926274868150279) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1450157) (lf 8043735273822407524396) (lf 1450157) (lf 1450157)) (node (lf 53331750395977) (lf 9371972922318135263308) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712122612) (lf 114358605185036) (lf 16712122612) (lf 16712122612))) (node (node (lf 954862087250813074) (lf 7527136356769936703512) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12416639129) (lf 8412670159695316156468) (lf 12416639129) (lf 12416639129)) (node (lf 52232909840411) (lf 1103496267310956556) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162395) (lf 108861718052886) (lf 3162395) (lf 3162395))) (node (node (lf 999903581619568790) (lf 105565330604086) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 869299194305118384) (lf 8412724203990356328502) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6913024035) (lf 16443326538) (lf 6913024035) (lf 6913024035)) (node (lf 3342663) (lf 765702103586127908) (lf 3342663) (lf 3342663))) (node (node (lf 12416508069) (lf 126458467762266) (lf 12416508069) (lf 12416508069)) (node (lf 1646665) (lf 7896161332227578953792) (lf 1646665) (lf 1646665)) (node (lf 630829) (lf 108860778528776) (lf 630829) (lf 630829)) (node (lf 3416479) (lf 936856486981271620) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 286727) (lf 14362001419) (lf 882809987549134910) (lf 286727)) (node (lf 11611234467) (lf 8264952087519248678956) (lf 11611234467) (lf 11611234467)) (node (lf 936859236700815496) (lf 9150620994035402981440) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 679987) (lf 84671790792716) (lf 679987) (lf 679987))) (node (node (lf 139271) (lf 105563317338136) (lf 139271) (lf 139271)) (node (lf 29140480991253) (lf 7084369478396991160372) (lf 29140480991253) (lf 29140480991253)) (node (lf 14698586323) (lf 9150593984532266614870) (lf 14698586323) (lf 14698586323)) (node (lf 140203706269886) (lf 909828289731313684) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 14429905047) (lf 8265105198911463276568) (lf 14429905047) (lf 14429905047)) (node (lf 855787295844221098) (lf 9371981916323250487348) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15101305045) (lf 1103472079396962336) (lf 15101305045) (lf 15101305045)) (node (lf 3195179) (lf 10335617050) (lf 3195179) (lf 3195179))) (node (node (lf 15235063971) (lf 136351925076026) (lf 15235063971) (lf 15235063971)) (node (lf 46734412161093) (lf 7822320309438543102010) (lf 46734412161093) (lf 46734412161093)) (node (lf 125909316706469) (lf 6051252706886319079432) (lf 125909316706469) (lf 125909316706469)) (node (lf 3490135) (lf 12349390886) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1409359877) (lf 1026915279751708679) (lf 122058944790596) (lf 1409359877)) (node (lf 97318390292621) (lf 7379535393577343860780) (lf 97318390292621) (lf 97318390292621)) (node (lf 42336231399437) (lf 8265123239698251857992) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007221) (lf 91268860657676) (lf 2007221) (lf 2007221))) (node (node (lf 1812111379) (lf 7822194189957278826520) (lf 1812111379) (lf 1812111379)) (node (lf 30239992635415) (lf 8486340042399976734772) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098999269653364932) (lf 9371972933313251541088) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3178761) (lf 130851816718356) (lf 3178761) (lf 3178761))) (node (node (lf 101715631349909) (lf 98967589650476) (lf 101715631349909) (lf 101715631349909)) (node (lf 35738356211759) (lf 8265006136212335362102) (lf 35738356211759) (lf 35738356211759)) (node (lf 140202833862875) (lf 1103503965637296166) (lf 140202833862875) (lf 140202833862875)) (node (lf 3359031) (lf 909828290536620064) (lf 3359031) (lf 3359031))) (node (node (lf 11611185315) (lf 123158724870216) (lf 11611185315) (lf 11611185315)) (node (lf 125907571875973) (lf 9371900854828492554298) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407143526599) (lf 7305658325498614562824) (lf 131407143526599) (lf 131407143526599)) (node (lf 3457381) (lf 96768432144426) (lf 3457381) (lf 3457381)))) (node (node (node (lf 13221666949) (lf 981884780365135883) (lf 13556842570) (lf 13221666949)) (node (lf 4228243499) (lf 8043681230626878980140) (lf 4228243499) (lf 4228243499)) (node (lf 990904631520952460) (lf 8265105227498765598796) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17114783975) (lf 7305766414088694906892) (lf 17114783975) (lf 17114783975))) (node (node (lf 46732801122309) (lf 7379517368183718068248) (lf 46732801122309) (lf 46732801122309)) (node (lf 7010591510958326464662) (lf 9371846808334429126708) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804653068487) (lf 1103489669972656136) (lf 135804653068487) (lf 135804653068487)) (node (lf 3178773) (lf 7231889371298733047830) (lf 3178773) (lf 3178773))) (node (node (lf 120409073868947) (lf 105565196386356) (lf 120409073868947) (lf 120409073868947)) (node (lf 17114325179) (lf 8412670160794827784246) (lf 17114325179) (lf 17114325179)) (node (lf 193520556703776) (lf 16443228222) (lf 193520556703776) (lf 193520556703776)) (node (lf 3375425) (lf 909815092638990368) (lf 3375425) (lf 3375425))) (node (node (lf 56628540137507) (lf 125358553464916) (lf 56628540137507) (lf 56628540137507)) (node (lf 98531217785703672605851654) (lf 7822320312737077985344) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1621361843598311496) (lf 891813890416492552) (lf 1621361843598311496) (lf 1621361843598311496)) (node (lf 3424627) (lf 111062486171696) (lf 3424627) (lf 3424627)))) (node (node (node (lf 13490135177) (lf 1008918473160097803) (lf 13490135177) (lf 13490135177)) (node (lf 3691421747) (lf 8265105209906579554348) (lf 3691421747) (lf 3691421747)) (node (lf 12396644407632502292496) (lf 8412679184486756958292) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16712106168) (lf 1071933684510949388) (lf 16712106168) (lf 16712106168))) (node (node (lf 1237015) (lf 8412580072309605793816) (lf 1237015) (lf 1237015)) (node (lf 12416622745) (lf 8412679166894570913844) (lf 12416622745) (lf 12416622745)) (node (lf 1558297154224209946) (lf 1103478675661520916) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3293467) (lf 114359276273686) (lf 3293467) (lf 3293467))) (node (node (lf 1297071879269580816) (lf 117659958689846) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 5033730115) (lf 8486529194683838267446) (lf 5033730115) (lf 5033730115)) (node (lf 15369789603) (lf 2007144) (lf 15369789603) (lf 15369789603)) (node (lf 3195211) (lf 855785095276511268) (lf 3195211) (lf 3195211))) (node (node (lf 12416508041) (lf 126458870415456) (lf 12416508041) (lf 12416508041)) (node (lf 57729796874311) (lf 8486457142587358347328) (lf 57729796874311) (lf 57729796874311)) (node (lf 69826438291503) (lf 114358336749576) (lf 69826438291503) (lf 69826438291503)) (node (lf 3441023) (lf 13289062470) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 548883) (lf 15033171979) (lf 111063425695806) (lf 548883)) (node (lf 1417261) (lf 6863008545114027376684) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 7896125307828606435400) (lf 1663051) (lf 1663051)) (node (lf 2007251) (lf 7010483400919983849484) (lf 2007251) (lf 2007251))) (node (node (lf 1140957193) (lf 117657945423896) (lf 1140957193) (lf 1140957193)) (node (lf 169328347742228) (lf 7896026217641687826484) (lf 169328347742228) (lf 169328347742228)) (node (lf 14430134467) (lf 9371981935014948159574) (lf 14430134467) (lf 14430134467)) (node (lf 3219847) (lf 7231979442191768993812) (lf 3219847) (lf 3219847))) (node (node (lf 13745439023113) (lf 8265123213309972791320) (lf 13745439023113) (lf 13745439023113)) (node (lf 855786745484361882) (lf 7896044233139708969014) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1826911) (lf 1103503965234642976) (lf 1826911) (lf 1826911)) (node (lf 3457325) (lf 90170691190816) (lf 3457325) (lf 3457325))) (node (node (lf 12013887651) (lf 116561118134336) (lf 12013887651) (lf 12013887651)) (node (lf 55531042021381) (lf 7822338323837052616762) (lf 55531042021381) (lf 55531042021381)) (node (lf 134155788124324) (lf 7305631303900850290696) (lf 134155788124324) (lf 134155788124324)) (node (lf 3490139) (lf 104464745218086) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2483134469) (lf 837768490630152203) (lf 7674755370644922777670) (lf 2483134469)) (node (lf 97318390243469) (lf 9371783753541599313964) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082885) (lf 9150593976835685220424) (lf 114912724082885) (lf 114912724082885)) (node (lf 8121147479) (lf 7010528436916257636364) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570256915) (lf 8486276976612030644248) (lf 5570256915) (lf 5570256915)) (node (lf 11437512784544503578662) (lf 8043645206227906461748) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1098999269653250196) (lf 9372063007504822370404) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3326217) (lf 87970996813846) (lf 3326217) (lf 3326217))) (node (node (lf 720660063086346376) (lf 109962706092076) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 69823216672815) (lf 9371810780636921724982) (lf 69823216672815) (lf 69823216672815)) (node (lf 17114603743) (lf 1103486374122078256) (lf 17114603743) (lf 17114603743)) (node (lf 3506487) (lf 101165808025632) (lf 3506487) (lf 3506487))) (node (node (lf 125906229436579) (lf 139651399532616) (lf 125906229436579) (lf 125906229436579)) (node (lf 125908377182341) (lf 8412697184591615311930) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805189808295) (lf 7010528434717234380808) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457383) (lf 104465013653546) (lf 3457383) (lf 3457383)))) (node (node (node (lf 188423) (lf 918836583665713163) (lf 14899019870) (lf 188423)) (node (lf 7449600047) (lf 9150485875051465343020) (lf 7449600047) (lf 7449600047)) (node (lf 6376005711) (lf 8412697194487219961932) (lf 6376005711) (lf 6376005711)) (node (lf 16577781943) (lf 107761535320076) (lf 16577781943) (lf 16577781943))) (node (node (lf 117108257235091) (lf 8486322012608304431128) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076653869361651826838) (lf 8265060178308352278580) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568553951430) (lf 16442785800) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3162391) (lf 7453277321781414592534) (lf 3162391) (lf 3162391))) (node (node (lf 1564833) (lf 117659824472116) (lf 1564833) (lf 1564833)) (node (lf 35738356162593) (lf 8412679167994082541622) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709958095056) (lf 1103496271069052996) (lf 123709958095056) (lf 123709958095056)) (node (lf 3522881) (lf 130852622024736) (lf 3522881) (lf 3522881))) (node (node (lf 10847144912192639614982) (lf 119861129461846) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 127007083520195) (lf 9150485886046581620800) (lf 127007083520195) (lf 127007083520195)) (node (lf 16040681643) (lf 7231979435594699227144) (lf 16040681643) (lf 16040681643)) (node (lf 3408249) (lf 130853695766576) (lf 3408249) (lf 3408249)))) (node (node (node (lf 352267) (lf 1144034160575987723) (lf 352267) (lf 352267)) (node (lf 3959873587) (lf 8265123224305089069100) (lf 3959873587) (lf 3959873587)) (node (lf 15101206729) (lf 8412697198885266473044) (lf 15101206729) (lf 15101206729)) (node (lf 16376365244) (lf 828747003763834900) (lf 16376365244) (lf 16376365244))) (node (node (lf 10256632912558071889926) (lf 8412616101106624823320) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 16711622809) (lf 8412697181293080428596) (lf 16711622809) (lf 16711622809)) (node (lf 121510733373595) (lf 1103472078725873686) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244321) (lf 6051252716781923729434) (lf 3244321) (lf 3244321))) (node (node (lf 15100813465) (lf 126456051843126) (lf 15100813465) (lf 15100813465)) (node (lf 13624713411) (lf 9372062982216054931510) (lf 13624713411) (lf 13624713411)) (node (lf 1859779) (lf 76974940848136) (lf 1859779) (lf 1859779)) (node (lf 3211601) (lf 7453367401470543560740) (lf 3211601) (lf 3211601))) (node (node (lf 12416589961) (lf 136354743648356) (lf 12416589961) (lf 12416589961)) (node (lf 44535120437257) (lf 8265105220901695832128) (lf 44535120437257) (lf 44535120437257)) (node (lf 17114718439) (lf 1071931485487693832) (lf 17114718439) (lf 17114718439)) (node (lf 10200743947) (lf 936859785516154954) (lf 10200743947) (lf 10200743947))))) (node (node (node (node (lf 1335429) (lf 16643981323) (lf 12751536190) (lf 1335429)) (node (lf 3020251173) (lf 7822239236948668891180) (lf 3020251173) (lf 3020251173)) (node (lf 13758980291) (lf 8486421118188385828936) (lf 13758980291) (lf 13758980291)) (node (lf 2023603) (lf 720652913172807692) (lf 2023603) (lf 2023603))) (node (node (lf 2214731785) (lf 126454038577176) (lf 2214731785) (lf 2214731785)) (node (lf 101716973625493) (lf 8486322028001467220020) (lf 101716973625493) (lf 101716973625493)) (node (lf 8043744303020015894674) (lf 9150593986731289870426) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3293443) (lf 107762072190996) (lf 3293443) (lf 3293443))) (node (node (lf 1261021641035644936) (lf 8486511163792654336024) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12953559221) (lf 8486340043499488362550) (lf 12953559221) (lf 12953559221)) (node (lf 69825498701911) (lf 1103492970386636836) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260721) (lf 7305658338692754096160) (lf 3260721) (lf 3260721))) (node (node (lf 29140078338083) (lf 125357211287616) (lf 29140078338083) (lf 29140078338083)) (node (lf 117111747289283) (lf 8412634134196832010298) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029942616103) (lf 8191075019440519381000) (lf 61029942616103) (lf 61029942616103)) (node (lf 3318163) (lf 108862791794726) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9463472261) (lf 1008905279020367879) (lf 122059079008326) (lf 9463472261)) (node (lf 846773498580123788) (lf 8043645201829859950636) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 112713566560397) (lf 9371981927318366765128) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523800631) (lf 7010555458514021908492) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161191059) (lf 7896017195049270280216) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957911) (lf 9371810779537410097204) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232641372183) (lf 1103466580228128776) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260685) (lf 7231862349700968775702) (lf 3260685) (lf 3260685))) (node (node (lf 828750302635262088) (lf 119858310889516) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 106115691405495) (lf 7822338321638029361206) (lf 106115691405495) (lf 106115691405495)) (node (lf 17114587351) (lf 134701986414640) (lf 17114587351) (lf 17114587351)) (node (lf 3440955) (lf 7305793446681575456800) (lf 3440955) (lf 3440955))) (node (node (lf 12148056197) (lf 123158993305676) (lf 12148056197) (lf 12148056197)) (node (lf 8412670170696942895236) (lf 9371954898024021098554) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1108012517094375590) (lf 7010555456314998652936) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3342697) (lf 114360618450986) (lf 3342697) (lf 3342697)))) (node (node (node (lf 40133852274697) (lf 1008908577555300359) (lf 40133852274697) (lf 40133852274697)) (node (lf 11215908654132681342992) (lf 8265060173910305767468) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7449731147) (lf 9150593979034708475980) (lf 7449731147) (lf 7449731147)) (node (lf 206716307161192) (lf 891789699013197836) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 117110136316053) (lf 7896044216647034552344) (lf 117110136316053) (lf 117110136316053)) (node (lf 101717107974297) (lf 9371864822732938641460) (lf 101717107974297) (lf 101717107974297)) (node (lf 1108007568553853078) (lf 1103478675124649996) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3293463) (lf 101165136936982) (lf 3293463) (lf 3293463))) (node (node (lf 1826971) (lf 126455917625396) (lf 1826971) (lf 1826971)) (node (lf 106115691421881) (lf 8265123229802647207990) (lf 106115691421881) (lf 106115691421881)) (node (lf 123709823778976) (lf 1103496271203270726) (lf 123709823778976) (lf 123709823778976)) (node (lf 3211591) (lf 747687705076613156) (lf 3211591) (lf 3211591))) (node (node (lf 15503646887) (lf 136353804124246) (lf 15503646887) (lf 15503646887)) (node (lf 126457260597442) (lf 8412634137495366893632) (lf 126457260597442) (lf 126457260597442)) (node (lf 15973564586) (lf 8191210127429340741640) (lf 15973564586) (lf 15973564586)) (node (lf 3506553) (lf 12752191550) (lf 3506553) (lf 3506553)))) (node (node (node (lf 9887797105876965343236) (lf 1117015860944044043) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12148170899) (lf 8412724198492798189612) (lf 12148170899) (lf 12148170899)) (node (lf 6107603027) (lf 9150611997831264501844) (lf 6107603027) (lf 6107603027)) (node (lf 1720444884563640382) (lf 8191075026037589147668) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 100615582834835) (lf 7896125281440327368728) (lf 100615582834835) (lf 100615582834835)) (node (lf 1414164371814629418) (lf 8412724202890844700724) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 999920078253867210) (lf 1103490770423824406) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3227941) (lf 7231862351899992031258) (lf 3227941) (lf 3227941))) (node (node (lf 1335331) (lf 109963645616186) (lf 1335331) (lf 1335331)) (node (lf 14161600707) (lf 7896071256936496496698) (lf 14161600707) (lf 14161600707)) (node (lf 6778806341) (lf 5903633718300100444168) (lf 6778806341) (lf 6778806341)) (node (lf 3391829) (lf 111061680865316) (lf 3391829) (lf 3391829))) (node (node (lf 101166211170440) (lf 139654620758136) (lf 101166211170440) (lf 101166211170440)) (node (lf 12101532526851584983048) (lf 9150566950839874437184) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1949872) (lf 81373255860236) (lf 1949872) (lf 1949872)) (node (lf 12080021515) (lf 14899675230) (lf 12080021515) (lf 12080021515)))))) (node (node (node (node (node (lf 155653) (lf 13690830855) (lf 7305793463174249873470) (lf 155653)) (node (lf 10994466657705893576714) (lf 7822230229749414133804) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 114912455614601) (lf 8486529200181396406336) (lf 114912455614601) (lf 114912455614601)) (node (lf 974931) (lf 828747003226963980) (lf 974931) (lf 974931))) (node (node (lf 112161729912964) (lf 98966247473176) (lf 112161729912964) (lf 112161729912964)) (node (lf 12550824083) (lf 9371972904725949218860) (lf 12550824083) (lf 12550824083)) (node (lf 6107586627) (lf 9150566962934502342742) (lf 6107586627) (lf 6107586627)) (node (lf 140204243271902) (lf 93468420816916) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 12282159251) (lf 8412670144302153367576) (lf 12282159251) (lf 12282159251)) (node (lf 103916399648939) (lf 9150611980239078457396) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101305051) (lf 1103486372645683226) (lf 15101305051) (lf 15101305051)) (node (lf 3309863) (lf 108861986488346) (lf 3309863) (lf 3309863))) (node (node (lf 11208532131) (lf 123157785346106) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 9150449853951027707962) (lf 1613893) (lf 1613893)) (node (lf 57731139018789) (lf 5903651732698609958920) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359063) (lf 96768163708966) (lf 3359063) (lf 3359063)))) (node (node (node (lf 106663500726404) (lf 900814488306286599) (lf 8781541999571487998020) (lf 106663500726404)) (node (lf 11068262641749675245580) (lf 9150404810258172526636) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 44535388921925) (lf 8043744296414825070664) (lf 44535388921925) (lf 44535388921925)) (node (lf 2040053) (lf 7010510422517748121612) (lf 2040053) (lf 2040053))) (node (node (lf 5436219409) (lf 7084324427007554584600) (lf 5436219409) (lf 5436219409)) (node (lf 9002857884217955877012) (lf 8043618184630142189620) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 186922681532436) (lf 9372063002007264231514) (lf 186922681532436) (lf 186922681532436)) (node (lf 3514795) (lf 114359142055956) (lf 3514795) (lf 3514795))) (node (node (lf 101715631349911) (lf 9371972893730832941080) (lf 101715631349911) (lf 101715631349911)) (node (lf 35738356244535) (lf 7822284278442500816950) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825364418639) (lf 1103489671985922086) (lf 69825364418639) (lf 69825364418639)) (node (lf 3473717) (lf 96767761055776) (lf 3473717) (lf 3473717))) (node (node (lf 10773132750418740527108) (lf 116561655005256) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 112713432342661) (lf 8265096210403906191418) (lf 112713432342661) (lf 112713432342661)) (node (lf 108203214782563847118798918) (lf 90169080578056) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3514795) (lf 130853024677926) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074117765) (lf 837769590141796363) (lf 114362765934666) (lf 11074117765)) (node (lf 4228259887) (lf 9371810775139363586092) (lf 4228259887) (lf 4228259887)) (node (lf 990906280989769924) (lf 9150539935839179931724) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16712130791) (lf 936849886958714892) (lf 16712130791) (lf 16712130791))) (node (node (lf 1220629) (lf 9371756720948718764056) (lf 1220629) (lf 1220629)) (node (lf 135802102669479) (lf 8412616116499787612212) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038389123694614) (lf 1103478674856214536) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3260687) (lf 747680008495218710) (lf 3260687) (lf 3260687))) (node (node (lf 12550627475) (lf 139649520484396) (lf 12550627475) (lf 12550627475)) (node (lf 17114341567) (lf 8486421108292781178934) (lf 17114341567) (lf 17114341567)) (node (lf 193520556818464) (lf 134705074077790) (lf 193520556818464) (lf 193520556818464)) (node (lf 3277119) (lf 108862389141536) (lf 3277119) (lf 3277119))) (node (node (lf 125906229436549) (lf 117661971955796) (lf 125906229436549) (lf 125906229436549)) (node (lf 56630687899719) (lf 9371981919621785370682) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500738633) (lf 792708308187611144) (lf 66527500738633) (lf 66527500738633)) (node (lf 3482023) (lf 855780693203468336) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9740205143287027277830) (lf 918844280247222279) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12953460909) (lf 8412670155297269645356) (lf 12953460909) (lf 12953460909)) (node (lf 53331750363153) (lf 9371981929517390020684) (lf 53331750363153) (lf 53331750363153)) (node (lf 136905708437688) (lf 122055186694156) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 7822230218758660702340) (lf 7822284261949826400280) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16711622839) (lf 9371900851529957670964) (lf 16711622839) (lf 16711622839)) (node (lf 50033349713947) (lf 16442818572) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195163) (lf 891795196571336726) (lf 3195163) (lf 3195163))) (node (node (lf 1318945) (lf 109963377180726) (lf 1318945) (lf 1318945)) (node (lf 869299194305052832) (lf 8486511180285328752694) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15504023779) (lf 16443375696) (lf 15504023779) (lf 15504023779)) (node (lf 3457353) (lf 7231916400593078714404) (lf 3457353) (lf 3457353))) (node (node (lf 11208532105) (lf 136354072559706) (lf 11208532105) (lf 11208532105)) (node (lf 44535120453701) (lf 8043735284817523802176) (lf 44535120453701) (lf 44535120453701)) (node (lf 200117827764268) (lf 891787499989942280) (lf 200117827764268) (lf 200117827764268)) (node (lf 3359103) (lf 13154844740) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 286731) (lf 14630469639) (lf 7674737351848366751806) (lf 286731)) (node (lf 12550774955) (lf 8412526040109193527340) (lf 12550774955) (lf 12550774955)) (node (lf 110514207752328) (lf 9371981922920320254016) (lf 110514207752328) (lf 110514207752328)) (node (lf 1666396739890462770) (lf 693631315408535564) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 647185) (lf 109961363914776) (lf 647185) (lf 647185)) (node (lf 169328347856932) (lf 7379517383576880857140) (lf 169328347856932) (lf 169328347856932)) (node (lf 14295916739) (lf 9371954913417183887446) (lf 14295916739) (lf 14295916739)) (node (lf 3162371) (lf 12349243412) (lf 3162371) (lf 3162371))) (node (node (lf 963870386017198226) (lf 8412679151501408124952) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 855787295844221082) (lf 7379535399074901999670) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15101305037) (lf 1103473178908606496) (lf 15101305037) (lf 15101305037)) (node (lf 3260715) (lf 7010501426313609642016) (lf 3260715) (lf 3260715))) (node (node (lf 11476983971) (lf 139650460008506) (lf 11476983971) (lf 11476983971)) (node (lf 55530505183301) (lf 8043681238323460374586) (lf 55530505183301) (lf 55530505183301)) (node (lf 134155788370116) (lf 828750301493461000) (lf 134155788370116) (lf 134155788370116)) (node (lf 3359067) (lf 101166210678822) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2483101701) (lf 1026915279751708683) (lf 13154189380) (lf 2483101701)) (node (lf 103915460059301) (lf 7527109346167288709164) (lf 103915460059301) (lf 103915460059301)) (node (lf 5167996941) (lf 9150566955237920948296) (lf 5167996941) (lf 5167996941)) (node (lf 2023543) (lf 747674510937079820) (lf 2023543) (lf 2023543))) (node (node (lf 5570207763) (lf 7895981166252251250712) (lf 5570207763) (lf 5570207763)) (node (lf 34638307581975) (lf 7379562419573154644020) (lf 34638307581975) (lf 34638307581975)) (node (lf 1098999269653364884) (lf 9371981940512506298464) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3211529) (lf 6051252714582900473878) (lf 3211529) (lf 3211529))) (node (node (lf 101715094446217) (lf 100067101294636) (lf 101715094446217) (lf 101715094446217)) (node (lf 69823350956087) (lf 8412580088802280210486) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101321435) (lf 134701315325990) (lf 15101321435) (lf 15101321435)) (node (lf 3408183) (lf 936849888300892192) (lf 3408183) (lf 3408183))) (node (node (lf 12148056227) (lf 125357748158536) (lf 12148056227) (lf 12148056227)) (node (lf 125908377247941) (lf 8412679170193105797178) (lf 125908377247941) (lf 125908377247941)) (node (lf 127008828350631) (lf 91268592222216) (lf 127008828350631) (lf 127008828350631)) (node (lf 3506533) (lf 792726999885283370) (lf 3506533) (lf 3506533)))) (node (node (node (lf 13221798021) (lf 1008906378532012039) (lf 130855440597066) (lf 13221798021)) (node (lf 7449468971) (lf 8265042159511796252716) (lf 7449468971) (lf 7449468971)) (node (lf 990906280989720716) (lf 8412679180088710447180) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 17114783959) (lf 104463000387596) (lf 17114783959) (lf 17114783959))) (node (node (lf 10182981044251920580612) (lf 7527091320773662916632) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9076653869361651925158) (lf 7822338320538517733428) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122609976533143) (lf 1103490769484300296) (lf 122609976533143) (lf 122609976533143)) (node (lf 3195157) (lf 7453250300183650320406) (lf 3195157) (lf 3195157))) (node (node (lf 119859250946194) (lf 109963242962996) (lf 119859250946194) (lf 119859250946194)) (node (lf 17114325175) (lf 9150539923744552026166) (lf 17114325175) (lf 17114325175)) (node (lf 123710025212113) (lf 1103503967247908926) (lf 123710025212113) (lf 123710025212113)) (node (lf 3408193) (lf 114359947362336) (lf 3408193) (lf 3408193))) (node (node (lf 56628540203047) (lf 126458065109076) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217821735768226848774) (lf 7896107289032050409536) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1621361843598295112) (lf 936849886690279432) (lf 1621361843598295112) (lf 1621361843598295112)) (node (lf 3506547) (lf 114361021104176) (lf 3506547) (lf 3506547)))) (node (node (node (lf 109961364447364) (lf 1026932871938015243) (lf 109961364447364) (lf 109961364447364)) (node (lf 3959857203) (lf 8412679162496524402732) (lf 3959857203) (lf 3959857203)) (node (lf 123709085556937) (lf 8486466160781729382484) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007261) (lf 828744804740546580) (lf 2007261) (lf 2007261))) (node (node (lf 30238247673875) (lf 8486367048604578218008) (lf 30238247673875) (lf 30238247673875)) (node (lf 16711622837) (lf 8486466143189543338036) (lf 16711622837) (lf 16711622837)) (node (lf 1558295504352788506) (lf 134702523645972) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326235) (lf 122055857782806) (lf 3326235) (lf 3326235))) (node (node (lf 1297089471455625232) (lf 119858981978166) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 5033746499) (lf 9150611981338590085174) (lf 5033746499) (lf 5033746499)) (node (lf 1892579) (lf 16443621486) (lf 1892579) (lf 1892579)) (node (lf 3293515) (lf 12349374500) (lf 3293515) (lf 3293515))) (node (node (lf 12416589989) (lf 136354475212896) (lf 12416589989) (lf 12416589989)) (node (lf 44535120453641) (lf 9150539929242110165056) (lf 44535120453641) (lf 44535120453641)) (node (lf 1648378493358686254) (lf 122054918258696) (lf 1648378493358686254) (lf 1648378493358686254)) (node (lf 3506559) (lf 999907981276201030) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 548899) (lf 15301640199) (lf 114361960628286) (lf 548899)) (node (lf 26941055131685) (lf 7084369473998944649260) (lf 26941055131685) (lf 26941055131685)) (node (lf 99739700883462732043010058) (lf 8043699260418551283784) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007219) (lf 7305631306099873546252) (lf 2007219) (lf 2007219))) (node (node (lf 2214731789) (lf 119856968712216) (lf 2214731789) (lf 2214731789)) (node (lf 99517816152213) (lf 8043600170231632674868) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134419) (lf 9372062999808240975958) (lf 14430134419) (lf 14430134419)) (node (lf 3227907) (lf 104463537258516) (lf 3227907) (lf 3227907))) (node (node (lf 18143619768329) (lf 8412697165899917639704) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953559227) (lf 8043618185729653817398) (lf 12953559227) (lf 12953559227)) (node (lf 53332690034775) (lf 134700912672800) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178801) (lf 8191093047033168429088) (lf 3178801) (lf 3178801))) (node (node (lf 15235113123) (lf 117660629778496) (lf 15235113123) (lf 15235113123)) (node (lf 97926681115943860034904130) (lf 7896125300132025040954) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892455) (lf 7453205256490795139080) (lf 1892455) (lf 1892455)) (node (lf 3539291) (lf 855775195645329446) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2483200005) (lf 918833285130780683) (lf 111063962566726) (lf 2483200005)) (node (lf 103915728511117) (lf 7379562415175108132908) (lf 103915728511117) (lf 103915728511117)) (node (lf 121510062301387) (lf 9371954905720602493000) (lf 121510062301387) (lf 121510062301387)) (node (lf 8121147447) (lf 7305676342096147333132) (lf 8121147447) (lf 8121147447))) (node (node (lf 10134659219) (lf 9150359763266782461976) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544503578646) (lf 8265006135112823734324) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1761367) (lf 9372063008604333998182) (lf 1761367) (lf 1761367)) (node (lf 3178765) (lf 720658410730946582) (lf 3178765) (lf 3178765))) (node (node (lf 828750302635278484) (lf 112161729380396) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 11732417495893935570990) (lf 7527172402059630149686) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 140202699612375) (lf 1103489672657010736) (lf 140202699612375) (lf 140202699612375)) (node (lf 3522871) (lf 7305766425083811184672) (lf 3522871) (lf 3522871))) (node (node (lf 12148121765) (lf 116561923440716) (lf 12148121765) (lf 12148121765)) (node (lf 8412670172896167502018) (lf 8412724206189379584058) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1108016365720846534) (lf 7453250292487068925960) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3228009) (lf 855777394668585002) (lf 3228009) (lf 3228009)))) (node (node (node (lf 319495) (lf 954865381221548043) (lf 15972810856) (lf 319495)) (node (lf 1450033) (lf 9371846803936382615596) (lf 1450033) (lf 1450033)) (node (lf 7449747535) (lf 9150566957436944203852) (lf 7449747535) (lf 7449747535)) (node (lf 16577650871) (lf 7453376395475658784780) (lf 16577650871) (lf 16577650871))) (node (node (lf 117110136283283) (lf 9371765728147973521432) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653868811560468630) (lf 8412634130898297126964) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 999917328870719638) (lf 1103503963624030216) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3211543) (lf 96767089967126) (lf 3211543) (lf 3211543))) (node (node (lf 1826977) (lf 119858847760436) (lf 1826977) (lf 1826977)) (node (lf 175926223028272) (lf 8486466144289054965814) (lf 175926223028272) (lf 175926223028272)) (node (lf 123709958095008) (lf 16443277380) (lf 123709958095008) (lf 123709958095008)) (node (lf 3547567) (lf 999887085186564128) (lf 3547567) (lf 3547567))) (node (node (lf 10847144912193109417990) (lf 123159664394326) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 127008023060679) (lf 9371846814931498893376) (lf 127008023060679) (lf 127008023060679)) (node (lf 15235375275) (lf 7305766411889671651336) (lf 15235375275) (lf 15235375275)) (node (lf 3424633) (lf 999895881279586352) (lf 3424633) (lf 3424633)))) (node (node (node (lf 614411) (lf 1026943867054456839) (lf 614411) (lf 614411)) (node (lf 12282405043) (lf 8412697176895033917484) (lf 12282405043) (lf 12282405043)) (node (lf 123159329734856) (lf 9150566961834990714964) (lf 123159329734856) (lf 123159329734856)) (node (lf 2089087) (lf 84672327663636) (lf 2089087) (lf 2089087))) (node (node (lf 10256777027746147745798) (lf 9150485864056349065240) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9150449853405433594008) (lf 8486484157588052852788) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 122610245066955) (lf 1103473178237517846) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277089) (lf 6493974574551758274586) (lf 3277089) (lf 3277089))) (node (node (lf 15101075617) (lf 136351656640566) (lf 15101075617) (lf 15101075617)) (node (lf 14161584323) (lf 7379562422871689527354) (lf 14161584323) (lf 14161584323)) (node (lf 1859747) (lf 828743704423596040) (lf 1859747) (lf 1859747)) (node (lf 3244369) (lf 108862657576996) (lf 3244369) (lf 3244369))) (node (node (lf 828759099600830600) (lf 139653278580836) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 57729259970569) (lf 8412679173491640680512) (lf 57729259970569) (lf 57729259970569)) (node (lf 17114718439) (lf 7231790286609372577804) (lf 17114718439) (lf 17114718439)) (node (lf 819738698689216519) (lf 13557497930) (lf 819738698689216519) (lf 819738698689216519))))) (node (node (node (node (lf 1597573) (lf 17046683659) (lf 130854635290686) (lf 1597573)) (node (lf 26941055082509) (lf 7896026213243641315372) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698520779) (lf 9150503904843137646664) (lf 14698520779) (lf 14698520779)) (node (lf 1859795) (lf 6272631652368769122316) (lf 1859795) (lf 1859795))) (node (node (lf 3288473609) (lf 136349643374616) (lf 3288473609) (lf 3288473609)) (node (lf 103915996881045) (lf 9371765743541136310324) (lf 103915996881045) (lf 103915996881045)) (node (lf 1744981) (lf 8486529214475047567450) (lf 1744981) (lf 1744981)) (node (lf 3318163) (lf 108861583835156) (lf 3318163) (lf 3318163))) (node (node (lf 1261025489527685128) (lf 9150593950447406153752) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12953559213) (lf 9150422830154240180278) (lf 12953559213) (lf 12953559213)) (node (lf 69825498701903) (lf 16443015204) (lf 69825498701903) (lf 69825498701903)) (node (lf 3309873) (lf 747685506053357600) (lf 3309873) (lf 3309873))) (node (node (lf 55528894275619) (lf 126456722931776) (lf 55528894275619) (lf 55528894275619)) (node (lf 125907840311491) (lf 8486421110491804434490) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273252903) (lf 720650714149552136) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375457) (lf 8191246172719034187814) (lf 3375457) (lf 3375457)))) (node (node (node (lf 10000343173) (lf 1008905279020367883) (lf 13288407110) (lf 10000343173)) (node (lf 846771849111306380) (lf 8265006130714777223212) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 121510062301381) (lf 9372062992111659581512) (lf 121510062301381) (lf 121510062301381)) (node (lf 7986798679) (lf 96766418878476) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013723795) (lf 8043591147639215128600) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091751) (lf 7527172400960118521908) (lf 105015777091751) (lf 105015777091751)) (node (lf 12618104422856248672326) (lf 1103469878763061256) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3293453) (lf 90170020102166) (lf 3293453) (lf 3293453))) (node (node (lf 1269787) (lf 123156845821996) (lf 1269787) (lf 1269787)) (node (lf 12953575611) (lf 7896125297933001785398) (lf 12953575611) (lf 12953575611)) (node (lf 1144037465621479638) (lf 134702926594110) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3506491) (lf 7453367399271520305184) (lf 3506491) (lf 3506491))) (node (node (lf 15369412773) (lf 125358016593996) (lf 15369412773) (lf 15369412773)) (node (lf 8412670172895966150788) (lf 8486529196882861523002) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1108016365720617126) (lf 7231916385199915925512) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3178861) (lf 11409358890) (lf 3178861) (lf 3178861)))) (node (node (node (lf 9739988966106397196292) (lf 1008908577555300363) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1369121227842879504) (lf 8412634126500250615852) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 6375989319) (lf 9371954907919625748556) (lf 6375989319) (lf 6375989319)) (node (lf 206716307161192) (lf 8781541968785162420236) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 117110136283269) (lf 8412553050711841521688) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953526455) (lf 7896161325630509187124) (lf 12953526455) (lf 12953526455)) (node (lf 9076798001593970114710) (lf 134702523580428) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3408153) (lf 104463671476246) (lf 3408153) (lf 3408153))) (node (node (lf 1564823) (lf 136351522422836) (lf 1564823) (lf 1564823)) (node (lf 106115557171377) (lf 8412697182392592056374) (lf 106115557171377) (lf 106115557171377)) (node (lf 1859683) (lf 16443293766) (lf 1859683) (lf 1859683)) (node (lf 3227975) (lf 7231889378995314442276) (lf 3227975) (lf 3227975))) (node (node (lf 127005875298467) (lf 139652339056726) (lf 127005875298467) (lf 127005875298467)) (node (lf 1035945575462789314) (lf 8486421113790339317824) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15168258218) (lf 855758702970912776) (lf 15168258218) (lf 15168258218)) (node (lf 3539321) (lf 104465953521726) (lf 3539321) (lf 3539321)))) (node (node (node (lf 81000834017446539126980612) (lf 1117018059967332359) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550856883) (lf 8486511174787770613804) (lf 12550856883) (lf 12550856883)) (node (lf 5704933443) (lf 9371972926716181774420) (lf 5704933443) (lf 5704933443)) (node (lf 1720444884563509310) (lf 720657311219318804) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 118207768879251) (lf 8265060162915189489688) (lf 118207768879251) (lf 118207768879251)) (node (lf 1414164371814629402) (lf 8486511179185817124916) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 999920078253867162) (lf 16442900502) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3162407) (lf 90170288537626) (lf 3162407) (lf 3162407))) (node (node (lf 2617548835) (lf 112162668904506) (lf 2617548835) (lf 2617548835)) (node (lf 15235342531) (lf 8043645209526441345082) (lf 15235342531) (lf 15235342531)) (node (lf 6778806309) (lf 828744803935240200) (lf 6778806309) (lf 6778806309)) (node (lf 3424597) (lf 114360215797796) (lf 3424597) (lf 3424597))) (node (node (lf 101166882275464) (lf 6715425585324827770924) (lf 101166882275464) (lf 101166882275464)) (node (lf 12101532530700077023240) (lf 8412724209487914467392) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 15973613744) (lf 5903633720499123699724) (lf 15973613744) (lf 15973613744)) (node (lf 12214255627) (lf 1507432) (lf 12214255627) (lf 12214255627)))))) (node (node (node (node (node (lf 286725) (lf 13690830859) (lf 7674728344649111994430) (lf 286725)) (node (lf 10994520702000933650442) (lf 7896017206044386557996) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 114912455598217) (lf 9150611986836148224064) (lf 114912455598217) (lf 114912455598217)) (node (lf 974899) (lf 7305604284502109274124) (lf 974899) (lf 974899))) (node (node (lf 13691617421) (lf 100065759117336) (lf 13691617421) (lf 13691617421)) (node (lf 6863008549520194945170) (lf 9371981911925203976236) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6107586579) (lf 8412724221582542372950) (lf 6107586579) (lf 6107586579)) (node (lf 140204243271870) (lf 96766955749396) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 14429642899) (lf 8486457120597125791768) (lf 14429642899) (lf 14429642899)) (node (lf 103916399583387) (lf 9371972909123995729972) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832853205) (lf 16442933274) (lf 14832853205) (lf 14832853205)) (node (lf 3326247) (lf 114359544709146) (lf 3326247) (lf 3326247))) (node (node (lf 11476967587) (lf 125356808634426) (lf 11476967587) (lf 11476967587)) (node (lf 46734143692867) (lf 9371810782835944980538) (lf 46734143692867) (lf 46734143692867)) (node (lf 6778560549) (lf 6051225685288554807304) (lf 6778560549) (lf 6778560549)) (node (lf 3408215) (lf 855785095410728998) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1089541) (lf 918828887084204043) (lf 111063828348996) (lf 1089541)) (node (lf 97318390292645) (lf 9371765739143089799212) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921869) (lf 8265105225299742343240) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007269) (lf 7305658327697637818380) (lf 2007269) (lf 2007269))) (node (node (lf 1204243) (lf 7379472332187444281368) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424645268) (lf 8264979113515059462196) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 117112149942421) (lf 8486529217773582450784) (lf 117112149942421) (lf 117112149942421)) (node (lf 3547567) (lf 122055723565076) (lf 3547567) (lf 3547567))) (node (node (lf 101715094462601) (lf 9371981900930087698456) (lf 101715094462601) (lf 101715094462601)) (node (lf 35738356244527) (lf 7896071254737473241142) (lf 35738356244527) (lf 35738356244527)) (node (lf 12913153249393756520526) (lf 1103490771497566246) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3506485) (lf 792721502327144480) (lf 3506485) (lf 3506485))) (node (node (lf 10773348923200854310916) (lf 117661166649416) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125908377215173) (lf 8412670162993851039802) (lf 125908377215173) (lf 125908377215173)) (node (lf 108203214782563847118798886) (lf 738665112659066888) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3539297) (lf 999890383721447462) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13221601413) (lf 918834384642424843) (lf 8191291228506517274698) (lf 13221601413)) (node (lf 7449485359) (lf 7527172396562072010796) (lf 7449485359) (lf 7449485359)) (node (lf 936861435992506508) (lf 9371900864724097204300) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16712130775) (lf 12349177868) (lf 16712130775) (lf 16712130775))) (node (node (lf 46732801122323) (lf 6863008534118911098904) (lf 46732801122323) (lf 46732801122323)) (node (lf 135802102669463) (lf 8486403092794760036404) (lf 135802102669463) (lf 135802102669463)) (node (lf 122609976631495) (lf 134702523547656) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293455) (lf 6494019608349008805910) (lf 3293455) (lf 3293455))) (node (node (lf 14698111123) (lf 100067638165556) (lf 14698111123) (lf 14698111123)) (node (lf 12819325111) (lf 9150503894947532996662) (lf 12819325111) (lf 12819325111)) (node (lf 1585320401457250336) (lf 16443179112) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3309887) (lf 891800694129475616) (lf 3309887) (lf 3309887))) (node (node (lf 8412526040113556504708) (lf 119860995244116) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56630687948871) (lf 9372062984415078187066) (lf 56630687948871) (lf 56630687948871)) (node (lf 1621353597059760200) (lf 855785093397463048) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3359091) (lf 107763951239216) (lf 3359091) (lf 3359091)))) (node (node (node (lf 10268778629) (lf 963882476215304203) (lf 10268778629) (lf 10268778629)) (node (lf 1581233) (lf 9150539918246993887276) (lf 1581233) (lf 1581233)) (node (lf 101553310987325458780586000) (lf 8043744303011894837332) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 136905708437688) (lf 9396092940) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 954862087049461892) (lf 8043645190834743672856) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 136901614297241) (lf 8043744285419708792884) (lf 136901614297241) (lf 136901614297241)) (node (lf 1558297154224275530) (lf 134699570495500) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244315) (lf 8781541974282720559126) (lf 3244315) (lf 3244315))) (node (node (lf 53330676293657) (lf 112162400469046) (lf 53330676293657) (lf 53330676293657)) (node (lf 869299194036617376) (lf 9150593966940080570422) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1876195) (lf 134704133898320) (lf 1876195) (lf 1876195)) (node (lf 3490121) (lf 96768029491236) (lf 3490121) (lf 3490121))) (node (node (lf 12416589991) (lf 139652607492186) (lf 12416589991) (lf 12416589991)) (node (lf 57729259987013) (lf 8265096213702441074752) (lf 57729259987013) (lf 57729259987013)) (node (lf 1957999) (lf 8781541966586139164680) (lf 1957999) (lf 1957999)) (node (lf 3383707) (lf 107764488405060) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548875) (lf 14630469643) (lf 108864402407486) (lf 548875)) (node (lf 12550758563) (lf 8486313016404165951532) (lf 12550758563) (lf 12550758563)) (node (lf 114362699792520) (lf 9372062987713613070400) (lf 114362699792520) (lf 114362699792520)) (node (lf 2023669) (lf 8781343810401557757964) (lf 2023669) (lf 2023669))) (node (node (lf 647215) (lf 112160387203096) (lf 647215) (lf 647215)) (node (lf 169328347856916) (lf 7527091336166825705524) (lf 169328347856916) (lf 169328347856916)) (node (lf 14295916691) (lf 9150611998930776129622) (lf 14295916691) (lf 14295916691)) (node (lf 3187075) (lf 999900282278887444) (lf 3187075) (lf 3187075))) (node (node (lf 1253401) (lf 8486466127796380549144) (lf 1253401) (lf 1253401)) (node (lf 855787295844155546) (lf 7527109351664846848054) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14832804045) (lf 1103486373048336416) (lf 14832804045) (lf 14832804045)) (node (lf 3309867) (lf 7231862355198526914592) (lf 3309867) (lf 3309867))) (node (node (lf 12013854883) (lf 109964048269376) (lf 12013854883) (lf 12013854883)) (node (lf 55531042054213) (lf 8265042167208377647162) (lf 55531042054213) (lf 55531042054213)) (node (lf 134155788370084) (lf 7010483398720960593928) (lf 134155788370084) (lf 134155788370084)) (node (lf 3391835) (lf 1071957877524906022) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630585349) (lf 1144008871808172043) (lf 130855037943876) (lf 4630585349)) (node (lf 103915460059277) (lf 7896044227642150830124) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535388872717) (lf 9371927884122838220872) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523817079) (lf 8781397853597086302220) (lf 8523817079) (lf 8523817079))) (node (node (lf 1812127763) (lf 8264916047727113371672) (lf 1812127763) (lf 1812127763)) (node (lf 65424633159703) (lf 7527136372163099492404) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098995421161226388) (lf 9372063005305799114848) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3227913) (lf 6493974572352735019030) (lf 3227913) (lf 3227913))) (node (node (lf 101715631349897) (lf 102266124582956) (lf 101715631349897) (lf 101715631349897)) (node (lf 69823350956079) (lf 8486367065097252634678) (lf 69823350956079) (lf 69823350956079)) (node (lf 140202833862871) (lf 1103512761730449446) (lf 140202833862871) (lf 140202833862871)) (node (lf 3424567) (lf 12349341728) (lf 3424567) (lf 3424567))) (node (node (lf 15369281699) (lf 126457259802696) (lf 15369281699) (lf 15369281699)) (node (lf 117111747289221) (lf 9371909862027747311674) (lf 117111747289221) (lf 117111747289221)) (node (lf 135805726941383) (lf 747672311913824264) (lf 135805726941383) (lf 135805726941383)) (node (lf 3359079) (lf 12349423658) (lf 3359079) (lf 3359079)))) (node (node (node (lf 7231862348606289805445) (lf 1026920777309929483) (lf 13959495760) (lf 7231862348606289805445)) (node (lf 4228243495) (lf 8412616112101741101100) (lf 4228243495) (lf 4228243495)) (node (lf 5436465227) (lf 9150548943038434689100) (lf 5436465227) (lf 5436465227)) (node (lf 17114783927) (lf 8191210129628363997196) (lf 17114783927) (lf 17114783927))) (node (node (lf 83418980840614172431630340) (lf 8264961083723387158552) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9076653869361651925142) (lf 7896125296833490157620) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804653068439) (lf 1103492968507588616) (lf 135804653068439) (lf 135804653068439)) (node (lf 3227925) (lf 93468555034646) (lf 3227925) (lf 3227925))) (node (node (lf 1319067) (lf 112162266251316) (lf 1319067) (lf 1319067)) (node (lf 1144019871287689398) (lf 9371900852629469298742) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 123710025113761) (lf 134702925938750) (lf 123710025113761) (lf 123710025113761)) (node (lf 3440961) (lf 936836690403262496) (lf 3440961) (lf 3440961))) (node (node (lf 10846928735012479320070) (lf 136353669906516) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98531217821735768159698950) (lf 8412616123096857378880) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040878283) (lf 12349145096) (lf 16040878283) (lf 16040878283)) (node (lf 3252619) (lf 122057602613296) (lf 3252619) (lf 3252619)))) (node (node (node (lf 106507) (lf 1026937269984591883) (lf 106507) (lf 106507)) (node (lf 3557187619) (lf 9150548925446248644652) (lf 3557187619) (lf 3557187619)) (node (lf 14027432137) (lf 9150548947436481200212) (lf 14027432137) (lf 14027432137)) (node (lf 2007229) (lf 82473304375316) (lf 2007229) (lf 2007229))) (node (node (lf 47830433718291) (lf 9371810764144247308312) (lf 47830433718291) (lf 47830433718291)) (node (lf 12953526425) (lf 9371909858729212428340) (lf 12953526425) (lf 12953526425)) (node (lf 12765570287405265141786) (lf 16442884116) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3178785) (lf 10067181590) (lf 3178785) (lf 3178785))) (node (node (lf 1297089473536073744) (lf 123157516910646) (lf 1297089473536073744) (lf 1297089473536073744)) (node (lf 5570617411) (lf 9371972910223507357750) (lf 5570617411) (lf 5570617411)) (node (lf 15504007363) (lf 134705073422430) (lf 15504007363) (lf 15504007363)) (node (lf 3342667) (lf 7231979450987862016036) (lf 3342667) (lf 3342667))) (node (node (lf 11879620745) (lf 139653010145376) (lf 11879620745) (lf 11879620745)) (node (lf 57729259986953) (lf 9371900858127027437632) (lf 57729259986953) (lf 57729259986953)) (node (lf 1958119) (lf 9127657480) (lf 1958119) (lf 1958119)) (node (lf 3539327) (lf 108864000032838) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 77978150488493595035746308) (lf 15301640203) (lf 936853183077679166) (lf 77978150488493595035746308)) (node (lf 26941055131661) (lf 7379517379178834346028) (lf 26941055131661) (lf 26941055131661)) (node (lf 12175202411205714526218) (lf 8265060189303468556360) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2023651) (lf 87970325725196) (lf 2023651) (lf 2023651))) (node (node (lf 3288473613) (lf 123155503644696) (lf 3288473613) (lf 3288473613)) (node (lf 103916265447589) (lf 8264961099116549947444) (lf 103916265447589) (lf 103916265447589)) (node (lf 14698569923) (lf 8412724223781565628506) (lf 14698569923) (lf 14698569923)) (node (lf 3252619) (lf 7453367392674450538516) (lf 3252619) (lf 3252619))) (node (node (lf 18143619751945) (lf 9371927857734559154200) (lf 18143619751945) (lf 18143619751945)) (node (lf 12685107381) (lf 8264979114614571089974) (lf 12685107381) (lf 12685107381)) (node (lf 53332690034767) (lf 1103473179177041956) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211569) (lf 738678306798600224) (lf 3211569) (lf 3211569))) (node (node (lf 8338730055520019054755) (lf 119859653066816) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111478853827) (lf 8043699252721969889338) (lf 117111478853827) (lf 117111478853827)) (node (lf 61029942616163) (lf 7674566185375712411656) (lf 61029942616163) (lf 61029942616163)) (node (lf 3211615) (lf 7305793449980110340134) (lf 3211615) (lf 3211615)))) (node (node (node (lf 4630814725) (lf 954862082686615563) (lf 8191264204709729747014) (lf 4630814725)) (node (lf 846773498580123812) (lf 7527136367765052981292) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 114912724082829) (lf 9150611991234194735176) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523800679) (lf 93467883945996) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403094675) (lf 9371720692151699734552) (lf 10403094675) (lf 10403094675)) (node (lf 11437512780695877238806) (lf 8412580087702768582708) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232641470487) (lf 1103458883646619656) (lf 52232641470487) (lf 52232641470487)) (node (lf 3195149) (lf 6493992586751244533782) (lf 3195149) (lf 3195149))) (node (node (lf 828746454143238280) (lf 116559775957036) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11732696719620923899950) (lf 8486403093894271664182) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 14967070935) (lf 16443113520) (lf 14967070935) (lf 14967070935)) (node (lf 3359035) (lf 104464342564896) (lf 3359035) (lf 3359035))) (node (node (lf 11611185285) (lf 117661435084876) (lf 11611185285) (lf 11611185285)) (node (lf 7822338331541218279556) (lf 8486511182484352008250) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1108016365720846502) (lf 93467615510536) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3260777) (lf 107763548586026) (lf 3260777) (lf 3260777)))) (node (node (node (lf 581639) (lf 963872580610506763) (lf 1071978764487688286) (lf 581639)) (node (lf 35737416622125) (lf 7822338316140471222316) (lf 35737416622125) (lf 35737416622125)) (node (lf 5302214727) (lf 8412724216084984234060) (lf 5302214727) (lf 5302214727)) (node (lf 9372063017957162926262) (lf 108861046964236) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 99516071190661) (lf 7084387477402337886232) (lf 99516071190661) (lf 99516071190661)) (node (lf 106115288719541) (lf 8486421107193269551156) (lf 106115288719541) (lf 106115288719541)) (node (lf 1108007568553951382) (lf 134699302060040) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3227927) (lf 792716004769005590) (lf 3227927) (lf 3227927))) (node (node (lf 1269911) (lf 123157382692916) (lf 1269911) (lf 1269911)) (node (lf 175926223028256) (lf 9150548930943806783542) (lf 175926223028256) (lf 175926223028256)) (node (lf 1013431976714698912) (lf 1103503967650562116) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3227973) (lf 1071944679627227168) (lf 3227973) (lf 3227973))) (node (node (lf 12282290339) (lf 125358687682646) (lf 12282290339) (lf 12282290339)) (node (lf 127008023044291) (lf 7896125303430559924288) (lf 127008023044291) (lf 127008023044291)) (node (lf 15973761226) (lf 7674701293364533772296) (lf 15973761226) (lf 15973761226)) (node (lf 3449251) (lf 882809992917844030) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1155085) (lf 1026943867054456843) (lf 1155085) (lf 1155085)) (node (lf 12550840499) (lf 9150566939844758159404) (lf 12550840499) (lf 12550840499)) (node (lf 1728595) (lf 8412724220483030745172) (lf 1728595) (lf 1728595)) (node (lf 69826438225983) (lf 828750302298767380) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10256777044238889312262) (lf 9371846792941266337816) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1531963) (lf 9150566944242804670516) (lf 1531963) (lf 1531963)) (node (lf 122610245001371) (lf 1103478675795738646) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178789) (lf 828750302701420570) (lf 3178789) (lf 3178789))) (node (node (lf 123708011454617) (lf 139650191573046) (lf 123708011454617) (lf 123708011454617)) (node (lf 15235326147) (lf 7527136375461634375738) (lf 15235326147) (lf 15235326147)) (node (lf 1876069) (lf 81372987424776) (lf 1876069) (lf 1876069)) (node (lf 3342673) (lf 8191246171619522560036) (lf 3342673) (lf 3342673))) (node (node (lf 101166882275492) (lf 136354877866086) (lf 101166882275492) (lf 101166882275492)) (node (lf 57729796874249) (lf 9371909865326282195008) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040730801) (lf 7453151215494289850380) (lf 16040730801) (lf 16040730801)) (node (lf 1026904284635267079) (lf 13960151120) (lf 1026904284635267079) (lf 1026904284635267079))))) (node (node (node (node (lf 1335443) (lf 810742494416699403) (lf 999903577860980798) (lf 1335443)) (node (lf 3288703013) (lf 8043600165833586163756) (lf 3288703013) (lf 3288703013)) (node (lf 14698504387) (lf 9371864833728054919240) (lf 14698504387) (lf 14698504387)) (node (lf 1859763) (lf 90169349013516) (lf 1859763) (lf 1859763))) (node (node (lf 5435957257) (lf 139648178307096) (lf 5435957257) (lf 5435957257)) (node (lf 9002857885867424759972) (lf 7379535397975390371892) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 186922681647172) (lf 9150612001129799385178) (lf 186922681647172) (lf 186922681647172)) (node (lf 3326211) (lf 891794097059708948) (lf 3326211) (lf 3326211))) (node (node (lf 1261025489527668744) (lf 9371954879332323426328) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 12685058221) (lf 9371783759039157452854) (lf 12685058221) (lf 12685058221)) (node (lf 52232909938767) (lf 1103503965503078436) (lf 52232909938767) (lf 52232909938767)) (node (lf 3375413) (lf 7231889376796291186720) (lf 3375413) (lf 3375413))) (node (node (lf 29140078338053) (lf 136352327729216) (lf 29140078338053) (lf 29140078338053)) (node (lf 125908377182403) (lf 9150503897146556252218) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029808365607) (lf 6493992579054663139336) (lf 61029808365607) (lf 61029808365607)) (node (lf 3408225) (lf 114360350015526) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11074084997) (lf 1026919677798285319) (lf 130855172161606) (lf 11074084997)) (node (lf 846773498580074636) (lf 8412580083304722071596) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 114912724033677) (lf 8043735291414593568844) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986798647) (lf 792710507210866700) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161207443) (lf 8264952076524132401176) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091735) (lf 7822320306140008218676) (lf 105015777091735) (lf 105015777091735)) (node (lf 12618104422856248672278) (lf 1103472077786349576) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3162383) (lf 738672809240461334) (lf 3162383) (lf 3162383))) (node (node (lf 1270046982567772170) (lf 125355869110316) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 140200686117051) (lf 8043699250522946633782) (lf 140200686117051) (lf 140200686117051)) (node (lf 1843297) (lf 134703463465030) (lf 1843297) (lf 1843297)) (node (lf 3522875) (lf 107762877497376) (lf 3522875) (lf 3522875))) (node (node (lf 15369281669) (lf 126457528238156) (lf 15369281669) (lf 15369281669)) (node (lf 8412670172896167501956) (lf 9150611983537613340730) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 66527500755045) (lf 7453277314084833198088) (lf 66527500755045) (lf 66527500755045)) (node (lf 3285391) (lf 130853293113386) (lf 3285391) (lf 3285391)))) (node (node (node (lf 79791760533807327459983364) (lf 1026922976333217803) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1369129474381430800) (lf 9150503889449974857772) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 7449862223) (lf 8486529206778466173004) (lf 7449862223) (lf 7449862223)) (node (lf 25233924214) (lf 111060070252556) (lf 25233924214) (lf 25233924214))) (node (node (lf 810731505810817156) (lf 9371783742546483036184) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 106115288719513) (lf 8043735278220454035508) (lf 106115288719513) (lf 106115288719513)) (node (lf 1794139) (lf 1103489670241091596) (lf 1794139) (lf 1794139)) (node (lf 3490073) (lf 855766399552307222) (lf 3490073) (lf 3490073))) (node (node (lf 1826967) (lf 139650057355316) (lf 1826967) (lf 1826967)) (node (lf 106115557105825) (lf 9150566945342316298294) (lf 106115557105825) (lf 106115557105825)) (node (lf 6913040483) (lf 134703462809670) (lf 6913040483) (lf 6913040483)) (node (lf 3260743) (lf 7453250307880231714852) (lf 3260743) (lf 3260743))) (node (node (lf 126456052375714) (lf 123159932829786) (lf 126456052375714) (lf 126456052375714)) (node (lf 126458200129735) (lf 9150503900445091135552) (lf 126458200129735) (lf 126458200129735)) (node (lf 827469) (lf 7453367386077380771848) (lf 827469) (lf 827469)) (node (lf 3187075) (lf 891820490707484740) (lf 3187075) (lf 3187075)))) (node (node (node (lf 112711552835717) (lf 1144039658134208519) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282388643) (lf 9371954890327439704108) (lf 12282388643) (lf 12282388643)) (node (lf 6107619411) (lf 9371981933915436531796) (lf 6107619411) (lf 6107619411)) (node (lf 1720444884026638398) (lf 90169885884436) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 12282175639) (lf 8412634115505134338072) (lf 12282175639) (lf 12282175639)) (node (lf 1414164371814563866) (lf 9150593965840568942644) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 999920078253801626) (lf 1103503964563554326) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3211559) (lf 93468823470106) (lf 3211559) (lf 3211559))) (node (node (lf 2885984291) (lf 116560715481146) (lf 2885984291) (lf 2885984291)) (node (lf 14161633475) (lf 8265006138411358617658) (lf 14161633475) (lf 14161633475)) (node (lf 55531981545509) (lf 7305586267904576503816) (lf 55531981545509) (lf 55531981545509)) (node (lf 3473749) (lf 122056797306916) (lf 3473749) (lf 3473749))) (node (node (lf 101166882259080) (lf 7084360466799689891884) (lf 101166882259080) (lf 101166882259080)) (node (lf 12101532530700077006856) (lf 8486511185782886891584) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 15973613744) (lf 82472767504396) (lf 15973613744) (lf 15973613744)) (node (lf 12482723851) (lf 15973417070) (lf 12482723851) (lf 12482723851)))))) (node (node (node (node (node (lf 548869) (lf 14227767307) (lf 107764890763326) (lf 548869)) (node (lf 102815948431523) (lf 8043591158634331406380) (lf 102815948431523) (lf 102815948431523)) (node (lf 114362699792580) (lf 9371972915721065496640) (lf 114362699792580) (lf 114362699792580)) (node (lf 811059) (lf 7453178237092054122508) (lf 811059) (lf 811059))) (node (node (lf 112161729912964) (lf 102264782405656) (lf 112161729912964) (lf 112161729912964)) (node (lf 1482805) (lf 9372062976718496792620) (lf 1482805) (lf 1482805)) (node (lf 14430150867) (lf 8486511197877514797142) (lf 14430150867) (lf 14430150867)) (node (lf 140204243140798) (lf 855785094202769428) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 118209782145171) (lf 8043744270026546003992) (lf 118209782145171) (lf 118209782145171)) (node (lf 102816351084699) (lf 9150620987438333214772) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832853197) (lf 1103503964831989786) (lf 14832853197) (lf 14832853197)) (node (lf 3162411) (lf 122056126218266) (lf 3162411) (lf 3162411))) (node (node (lf 12013838499) (lf 126456320278586) (lf 12013838499) (lf 12013838499)) (node (lf 55531042021443) (lf 7527172404258653405242) (lf 55531042021443) (lf 55531042021443)) (node (lf 13134550210374361710628) (lf 84671522357256) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3424599) (lf 891813892429758502) (lf 3424599) (lf 3424599)))) (node (node (node (lf 872488965) (lf 981879282806915083) (lf 114362363281476) (lf 872488965)) (node (lf 103915728511147) (lf 7084387488397454164012) (lf 103915728511147) (lf 103915728511147)) (node (lf 5167996997) (lf 9371909869724328706120) (lf 5167996997) (lf 5167996997)) (node (lf 2007253) (lf 7453232280287582666764) (lf 2007253) (lf 2007253))) (node (node (lf 1543675923) (lf 7527046284777389129752) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 8412553066105004310580) (lf 1499191) (lf 1499191)) (node (lf 121510330671253) (lf 9150612004428334268512) (lf 121510330671253) (lf 121510330671253)) (node (lf 3383707) (lf 9932963860) (lf 3383707) (lf 3383707))) (node (node (lf 88520954912905) (lf 9372062965723380514840) (lf 88520954912905) (lf 88520954912905)) (node (lf 69823350956091) (lf 8043645207327418089526) (lf 69823350956091) (lf 69823350956091)) (node (lf 123710025195735) (lf 16443031590) (lf 123710025195735) (lf 123710025195735)) (node (lf 3522869) (lf 855785095008075808) (lf 3522869) (lf 3522869))) (node (node (lf 10773348927598900822020) (lf 119860189937736) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 117111478853765) (lf 8486457139288823463994) (lf 117111478853765) (lf 117111478853765)) (node (lf 108203214755541699262988326) (lf 7010510420318724866056) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3391845) (lf 8781650069469870669862) (lf 3391845) (lf 3391845)))) (node (node (node (lf 11074183301) (lf 954863182198259723) (lf 122059347443786) (lf 11074183301)) (node (lf 3154468903) (lf 7822320301741961707564) (lf 3154468903) (lf 3154468903)) (node (lf 990906280989769868) (lf 8043744298613848326220) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16712130743) (lf 101164465848332) (lf 16712130743) (lf 16712130743))) (node (node (lf 46732801155093) (lf 7084369463003828371480) (lf 46732801155093) (lf 46732801155093)) (node (lf 135801968320663) (lf 9150485879449511854132) (lf 135801968320663) (lf 135801968320663)) (node (lf 118211661586583) (lf 1103486371437723656) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326223) (lf 7010528442413815775254) (lf 3326223) (lf 3326223))) (node (node (lf 14698373275) (lf 102266661453876) (lf 14698373275) (lf 14698373275)) (node (lf 140200551866551) (lf 9371864823832450269238) (lf 140200551866551) (lf 140200551866551)) (node (lf 1585320401457250336) (lf 1103496270666399806) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3350935) (lf 111061412429856) (lf 3350935) (lf 3350935))) (node (node (lf 1368103) (lf 123159530176596) (lf 1368103) (lf 1368103)) (node (lf 98530627489893313900199942) (lf 7527172407557188288576) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282196222757368004680) (lf 882806691161735176) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3391859) (lf 108863462883376) (lf 3391859) (lf 3391859)))) (node (node (node (lf 13490004101) (lf 981896874993221643) (lf 13490004101) (lf 13490004101)) (node (lf 1466419) (lf 9371900847131911159852) (lf 1466419) (lf 1466419)) (node (lf 12396576851988690042896) (lf 8265105231896812109908) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 136905708437688) (lf 130851279847436) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 954862087250813060) (lf 8265006119719660945432) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12953526453) (lf 8265105214304626065460) (lf 12953526453) (lf 12953526453)) (node (lf 1558297154224275482) (lf 1103464382010146836) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3277083) (lf 111060741341206) (lf 3277083) (lf 3277083))) (node (node (lf 53330676293649) (lf 116560447045686) (lf 53330676293649) (lf 53330676293649)) (node (lf 869298094524989600) (lf 9371954895824997842998) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 15369789635) (lf 16443490398) (lf 15369789635) (lf 15369789635)) (node (lf 3162443) (lf 792723701350400036) (lf 3162443) (lf 3162443))) (node (node (lf 11879637129) (lf 125359358771296) (lf 11879637129) (lf 11879637129)) (node (lf 40136939708425) (lf 8412670166292385923136) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438291535) (lf 111059801817096) (lf 69826438291535) (lf 69826438291535)) (node (lf 3408255) (lf 936857586492899398) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 286739) (lf 15033171975) (lf 891817186803892286) (lf 286739)) (node (lf 102266125508770) (lf 9150395803058917769260) (lf 102266125508770) (lf 102266125508770)) (node (lf 114362699776136) (lf 7822338331533634011208) (lf 114362699776136) (lf 114362699776136)) (node (lf 2007267) (lf 828750301761896460) (lf 2007267) (lf 2007267))) (node (node (lf 9961593105863934033926) (lf 116558433779736) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 1387137825643986964) (lf 7822239241346715402292) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14698602707) (lf 9371972927815693402198) (lf 14698602707) (lf 14698602707)) (node (lf 3195139) (lf 101165002719252) (lf 3195139) (lf 3195139))) (node (node (lf 18143619768341) (lf 9371909843336049639448) (lf 18143619768341) (lf 18143619768341)) (node (lf 846779546229620890) (lf 7822257256844736544822) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1008927827197329612) (lf 16442982432) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3326251) (lf 7453223284083444187168) (lf 3326251) (lf 3326251))) (node (node (lf 15235080355) (lf 112163071557696) (lf 15235080355) (lf 15235080355)) (node (lf 55531042086981) (lf 9371846811632964010042) (lf 55531042086981) (lf 55531042086981)) (node (lf 1099004218327990436) (lf 7231844327605877866504) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3440987) (lf 7305766428382346068006) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1409392645) (lf 819754091852234763) (lf 999906876395864132) (lf 1409392645)) (node (lf 103915728511141) (lf 8412553061706957799468) (lf 103915728511141) (lf 103915728511141)) (node (lf 5167947789) (lf 8486511190180933402696) (lf 5167947789) (lf 5167947789)) (node (lf 8121147495) (lf 828755799320117260) (lf 8121147495) (lf 8121147495))) (node (node (lf 5570224147) (lf 8412490000317058220056) (lf 5570224147) (lf 5570224147)) (node (lf 11437260579116744491030) (lf 7822284277342989189172) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 9003002017000365523092) (lf 9371981942711529554020) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293449) (lf 828750302432985110) (lf 3293449) (lf 3293449))) (node (node (lf 6789122479188201341064) (lf 105564659515436) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 69823216705591) (lf 9150449851752004452406) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101321431) (lf 16443064362) (lf 15101321431) (lf 15101321431)) (node (lf 3473719) (lf 999900283084193824) (lf 3473719) (lf 3473719))) (node (node (lf 125905692565667) (lf 136352864600136) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907840311429) (lf 8265123232001670463546) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407143297191) (lf 8781397851398063046664) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424615) (lf 999900283755282474) (lf 3424615) (lf 3424615)))) (node (node (node (lf 73735) (lf 900822184887795723) (lf 130855843250256) (lf 73735)) (node (lf 7449468967) (lf 8486403088396713525292) (lf 7449468967) (lf 7449468967)) (node (lf 5436465223) (lf 9371909871923351961676) (lf 5436465223) (lf 5436465223)) (node (lf 16577781975) (lf 855760901994168332) (lf 16577781975) (lf 16577781975))) (node (node (lf 99516071190675) (lf 8412535036313332006936) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076626847213796245654) (lf 8043699249423435006004) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116066455) (lf 1103496267042521096) (lf 135804116066455) (lf 135804116066455)) (node (lf 3277077) (lf 7231916392896497319958) (lf 3277077) (lf 3277077))) (node (node (lf 1319063) (lf 116560312827956) (lf 1319063) (lf 1319063)) (node (lf 1581121) (lf 8265105215404137693238) (lf 1581121) (lf 1581121)) (node (lf 123709890896033) (lf 1103490773510832196) (lf 123709890896033) (lf 123709890896033)) (node (lf 3506497) (lf 10738270240) (lf 3506497) (lf 3506497))) (node (node (lf 10847144907794593103878) (lf 139652204838996) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 118210990497987) (lf 8486403099391829803072) (lf 118210990497987) (lf 118210990497987)) (node (lf 16040878251) (lf 101164197412872) (lf 16040878251) (lf 16040878251)) (node (lf 3375481) (lf 11812012080) (lf 3375481) (lf 3375481)))) (node (node (node (lf 221195) (lf 1026940568519524363) (lf 221195) (lf 221195)) (node (lf 3557187603) (lf 9371909854331165917228) (lf 3557187603) (lf 3557187603)) (node (lf 15101206733) (lf 8265123246295321624660) (lf 15101206733) (lf 15101206733)) (node (lf 1810621) (lf 675621314945531924) (lf 1810621) (lf 1810621))) (node (node (lf 47832447000599) (lf 7527172385566955733016) (lf 47832447000599) (lf 47832447000599)) (node (lf 16711688377) (lf 8265123228703135580212) (lf 16711688377) (lf 16711688377)) (node (lf 122610379350219) (lf 134700107366420) (lf 122610379350219) (lf 122610379350219)) (node (lf 3211553) (lf 130851950936086) (lf 3211553) (lf 3211553))) (node (node (lf 12953329817) (lf 125356540198966) (lf 12953329817) (lf 12953329817)) (node (lf 13356277955) (lf 9371981917422762115126) (lf 13356277955) (lf 13356277955)) (node (lf 15504007331) (lf 7010393326728413020168) (lf 15504007331) (lf 15504007331)) (node (lf 3178833) (lf 104464611000356) (lf 3178833) (lf 3178833))) (node (node (lf 12416491657) (lf 126459138850916) (lf 12416491657) (lf 12416491657)) (node (lf 57729796874309) (lf 8043744292016778559552) (lf 57729796874309) (lf 57729796874309)) (node (lf 2089199) (lf 999873891047030792) (lf 2089199) (lf 2089199)) (node (lf 10200743943) (lf 1071965575314260038) (lf 10200743943) (lf 10200743943))))) (node (node (node (node (lf 1204357) (lf 15435874315) (lf 122058542137406) (lf 1204357)) (node (lf 24741897609229) (lf 7527091331768779194412) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410282221763) (lf 8412634141893413404744) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023635) (lf 8191075021639542636556) (lf 2023635) (lf 2023635))) (node (node (lf 5435957261) (lf 125354526933016) (lf 5435957261) (lf 5435957261)) (node (lf 103916265447573) (lf 8412535051706494795828) (lf 103916265447573) (lf 103916265447573)) (node (lf 14698569875) (lf 8486511200076538052698) (lf 14698569875) (lf 14698569875)) (node (lf 3260675) (lf 7674728321559367811092) (lf 3260675) (lf 3260675))) (node (node (lf 1261025489527685140) (lf 8412724187497681911832) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12685107373) (lf 8412553067204515938358) (lf 12685107373) (lf 12685107373)) (node (lf 69825498701915) (lf 1103486373316771876) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244337) (lf 7010510433512864399392) (lf 3244337) (lf 3244337))) (node (node (lf 1351717) (lf 123158187999296) (lf 1351717) (lf 1351717)) (node (lf 125907571876035) (lf 8265060181606887161914) (lf 125907571876035) (lf 125907571876035)) (node (lf 61029942616135) (lf 87970057289736) (lf 61029942616135) (lf 61029942616135)) (node (lf 3277151) (lf 107763280150566) (lf 3277151) (lf 3277151)))) (node (node (node (lf 78582687194285503361908741) (lf 981883680853491723) (lf 114362497499206) (lf 78582687194285503361908741)) (node (lf 792728653582860428) (lf 7822284272944942678060) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121509793849541) (lf 9371972920119112007752) (lf 121509793849541) (lf 121509793849541)) (node (lf 8523800663) (lf 765688909446594572) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013707411) (lf 7379508360984463310872) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503480342) (lf 8486367063997741006900) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 47834326425623) (lf 1103464381204840456) (lf 47834326425623) (lf 47834326425623)) (node (lf 3244301) (lf 7010501420816051503126) (lf 3244301) (lf 3244301))) (node (node (lf 828750302635278472) (lf 117659287601196) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11732696719070832541742) (lf 9371846809433940754486) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 17114587355) (lf 1103503966308384816) (lf 17114587355) (lf 17114587355)) (node (lf 3391803) (lf 855771897110446112) (lf 3391803) (lf 3391803))) (node (node (lf 15369347237) (lf 119860458373196) (lf 15369347237) (lf 15369347237)) (node (lf 8412634141899923931268) (lf 9150593969139103825978) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1071983720075411622) (lf 765686710423339016) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3309929) (lf 108863060230186) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1122313) (lf 981886979388424203) (lf 1122313) (lf 1122313)) (node (lf 35737416605713) (lf 8043699245025388494892) (lf 35737416605713) (lf 35737416605713)) (node (lf 6375989323) (lf 8486511192379956658252) (lf 6375989323) (lf 6375989323)) (node (lf 2039929) (lf 8191246158425383026700) (lf 2039929) (lf 2039929))) (node (node (lf 117108257235077) (lf 7527109335172172431384) (lf 117108257235077) (lf 117108257235077)) (node (lf 12416639157) (lf 9150503893848021368884) (lf 12416639157) (lf 12416639157)) (node (lf 1108003719927611542) (lf 1103473177566429196) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3277079) (lf 12349259798) (lf 3277079) (lf 3277079))) (node (node (lf 1564827) (lf 125356405981236) (lf 1564827) (lf 1564827)) (node (lf 175926222913568) (lf 9371909859828724056118) (lf 175926222913568) (lf 175926222913568)) (node (lf 123709957996704) (lf 134703328591940) (lf 123709957996704) (lf 123709957996704)) (node (lf 3162439) (lf 91270471270436) (lf 3162439) (lf 3162439))) (node (node (lf 15503515811) (lf 126458199326806) (lf 15503515811) (lf 15503515811)) (node (lf 117661167575234) (lf 8265060184905422045248) (lf 117661167575234) (lf 117661167575234)) (node (lf 15973761194) (lf 104462731952136) (lf 15973761194) (lf 15973761194)) (node (lf 3473785) (lf 891817192172601406) (lf 3473785) (lf 3473785)))) (node (node (node (lf 9887652990688889487364) (lf 1117015860944044039) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12148170915) (lf 9371927868729675431980) (lf 12148170915) (lf 12148170915)) (node (lf 5839167571) (lf 8486529211176512684116) (lf 5839167571) (lf 5839167571)) (node (lf 1720444884563640414) (lf 87970862596116) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10256777044238822162438) (lf 7822338305145354944536) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 34638576050203) (lf 9371927873127721943092) (lf 34638576050203) (lf 34638576050203)) (node (lf 120410684874907) (lf 1103489670912180246) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195173) (lf 720660609754202138) (lf 3195173) (lf 3195173))) (node (node (lf 123158188531864) (lf 105565599039546) (lf 123158188531864) (lf 123158188531864)) (node (lf 13624729795) (lf 7822284280641524072506) (lf 13624729795) (lf 13624729795)) (node (lf 7047258211) (lf 666607518621007880) (lf 7047258211) (lf 7047258211)) (node (lf 3375445) (lf 891802893152731172) (lf 3375445) (lf 3375445))) (node (node (lf 96768164659336) (lf 139653412798566) (lf 96768164659336) (lf 96768164659336)) (node (lf 12101532530700077023300) (lf 8412697187890150195264) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1949904) (lf 7674512144379207122956) (lf 1949904) (lf 1949904)) (node (lf 11543085067) (lf 114361558171728) (lf 11543085067) (lf 11543085067))))) (node (node (node (node (lf 1597587) (lf 819749693805658123) (lf 108864805060676) (lf 1597587)) (node (lf 3288702989) (lf 8264961094718503436332) (lf 3288702989) (lf 3288702989)) (node (lf 119860459299010) (lf 9150539933640156676168) (lf 119860459299010) (lf 119860459299010)) (node (lf 1728691) (lf 738667311682322444) (lf 1728691) (lf 1728691))) (node (node (lf 3288604689) (lf 6715389545532692463640) (lf 3288604689) (lf 3288604689)) (node (lf 9002857885867424759956) (lf 7527109350565335220276) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 186922681647124) (lf 9371972930014716657754) (lf 186922681647124) (lf 186922681647124)) (node (lf 3449251) (lf 7674755343157132083220) (lf 3449251) (lf 3449251))) (node (node (lf 84122774184073) (lf 8486529178191163850776) (lf 84122774184073) (lf 84122774184073)) (node (lf 864795044787683500) (lf 7379562420672666271798) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 69825364451415) (lf 134701181108260) (lf 69825364451415) (lf 69825364451415)) (node (lf 3391797) (lf 93469226123296) (lf 3391797) (lf 3391797))) (node (node (lf 55528894341157) (lf 139650862661696) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111747322053) (lf 9371864826031473524794) (lf 117111747322053) (lf 117111747322053)) (node (lf 56631493189671) (lf 7010501413119470108680) (lf 56631493189671) (lf 56631493189671)) (node (lf 3440993) (lf 122056931524646) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13221568645) (lf 1026919677798285323) (lf 999907975907491910) (lf 13221568645)) (node (lf 3288719403) (lf 8486367059599694495788) (lf 3288719403) (lf 3288719403)) (node (lf 121510062301325) (lf 8412670172889455689804) (lf 121510062301325) (lf 121510062301325)) (node (lf 7986667575) (lf 882806691430170636) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013756563) (lf 8412526029114077249560) (lf 12013756563) (lf 12013756563)) (node (lf 135802505339063) (lf 8043681235024925491252) (lf 135802505339063) (lf 135802505339063)) (node (lf 12618104419007622332438) (lf 1103473177297993736) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3211535) (lf 7305658333195195957270) (lf 3211535) (lf 3211535))) (node (node (lf 1270064574753816586) (lf 126455380754476) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 12953575607) (lf 8265060179407863906358) (lf 12953575607) (lf 12953575607)) (node (lf 53332689952801) (lf 134704134553680) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162431) (lf 882793494874718240) (lf 3162431) (lf 3162431))) (node (node (lf 125906229502117) (lf 136353133035596) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 9371972912422530613306) (lf 1630279) (lf 1630279)) (node (lf 57731273498697) (lf 96766150443016) (lf 57731273498697) (lf 57731273498697)) (node (lf 3309935) (lf 12349472816) (lf 3309935) (lf 3309935)))) (node (node (node (lf 9740205138888510980100) (lf 1144016568389681163) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12953460909) (lf 9371864818334892130348) (lf 12953460909) (lf 12953460909)) (node (lf 1712209) (lf 9150611993433217990732) (lf 1712209) (lf 1712209)) (node (lf 25233924200) (lf 909804097522712588) (lf 25233924200) (lf 25233924200))) (node (node (lf 954846693886673028) (lf 7379562404179991855128) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 136902151184567) (lf 8265096207105371308084) (lf 136902151184567) (lf 136902151184567)) (node (lf 52232909905947) (lf 1103490769752735756) (lf 52232909905947) (lf 52232909905947)) (node (lf 3522841) (lf 107762206408726) (lf 3522841) (lf 3522841))) (node (node (lf 1827007) (lf 102266795671606) (lf 1827007) (lf 1827007)) (node (lf 106115288670369) (lf 9371927874227233570870) (lf 106115288670369) (lf 106115288670369)) (node (lf 6913024067) (lf 1103512763877933126) (lf 6913024067) (lf 6913024067)) (node (lf 3293511) (lf 93469494558756) (lf 3293511) (lf 3293511))) (node (node (lf 11879637157) (lf 125358956118106) (lf 11879637157) (lf 11879637157)) (node (lf 126458200121538) (lf 9371864829330008408128) (lf 126458200121538) (lf 126458200121538)) (node (lf 827437) (lf 107761266884616) (lf 827437) (lf 827437)) (node (lf 3219847) (lf 909834889216999492) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11543879812) (lf 1144039658134208523) (lf 11543879812) (lf 11543879812)) (node (lf 12282388627) (lf 8486529189186280128556) (lf 12282388627) (lf 12282388627)) (node (lf 5839151171) (lf 8412697199984778100822) (lf 5839151171) (lf 5839151171)) (node (lf 140204310388959) (lf 91269397528596) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 14429659287) (lf 9150503878454858579992) (lf 14429659287) (lf 14429659287)) (node (lf 1414162721943142426) (lf 9371954894725486215220) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 990912328639266970) (lf 134700241584150) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3227943) (lf 12349292570) (lf 3227943) (lf 3227943))) (node (node (lf 6644080675) (lf 117660227125306) (lf 6644080675) (lf 6644080675)) (node (lf 15235375299) (lf 8412580091001303466042) (lf 15235375299) (lf 15235375299)) (node (lf 7047258181) (lf 82472499068936) (lf 7047258181) (lf 7047258181)) (node (lf 3490133) (lf 11006705700) (lf 3490133) (lf 3490133))) (node (node (lf 1400875) (lf 7379508371979579588652) (lf 1400875) (lf 1400875)) (node (lf 114912455614661) (lf 9150593972437638709312) (lf 114912455614661) (lf 114912455614661)) (node (lf 1704112) (lf 6125012663782550487052) (lf 1704112) (lf 1704112)) (node (lf 12885426187) (lf 122058139566174) (lf 12885426187) (lf 12885426187)))))))
set_option maxRecDepth 524288 in
private def p34991 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b3a8e8c35102d1473e23885fea21f1d5c35446bd811e443c35e47598dc61d628e4c00500b5455612391348ed31f7c3b4475b811e455407946c1811e1af436087dd0f9a1aa43ad91c9078d473622f85fea39711bc2ff517f80de45fa8e4c00700bd450e1559142a2ff02b4155917ea38f009c03d46958136116c2cd86948d8f1b1c04751c5811e1af43ee86a900bd470e027811301e51a561f6804f0d2944de35e808e8fc344dc0e747c78fc21f1c30551c185ee0cca8dfc6ad0e2d46f608991bb8132018e0278062a373044c04c8241228546de1a8825ca287013c8ae87990e06073400780052285457602786af0db2457219ac67506691d0e3de87428d7f1b54372468f802a023c35f868ea36b1e6438651b382b60b2a3aac7cd0ea91d863a387608d671acc04751b1a3420d5a8d7d18102d146b6027809100ee017435bc6ad0d6d46ae05680f084030bdc10051a988fa144c27351a78a2632a28d2c0710401468e19383528e6f1f8439b51458daa1bc2385c7bd0e151aee38687990d7508c61189144a3431f4c3a6519f8f321a62894c47922511a8e351877ea17742ec2a1519d8c5a196a877c7e70f1b1f843c64735a1de1cd23e9c7d50fa51b16362808ea3371e243d187ea8ef31f843bc5199821e0a328cbc26b051943ee1a990fb0e69465688d828aa32711bc2fe51918c6e146433d518f84d60a2a8c6c26506c5462e1328360a31309c419782fa8fc71f943f190bea2fb09ac8be51878406461604786bf0e111c1e3ee8706a3071f3437f51818de21ab63e686aca2ff0144047915501ed45f614590e505f545ee3f28734a2ef446c32d46b5a2ee1ad28bcc70922ef455c12d41278076049a8bad11d0cb545ce04f915ea2e31f7c35a516380e2014c0c0916304061bf48b7c7df0e1145b602991628d671af43ee86b2a2a3025410d825a8df700e403f469b927e25640cf89ee8d1b1bec381868d0d361aa43af9150a2d71b040474695811e1af4360868d0d2a1aa43ad9151a2a2017a8b4c7cd0eb5459e38187990ebd459638d825aa2c706040e7516186d612e41e6515f811e1af4346871304b5457602d800301e1456e03b825922b31ad48abc7df0e29454e8a9808e8dab1f3436a51558daa1f3436051538d86426c078471b8d361c6a8a8c0070791453e3ee86d08d230144348514d80a200ac04c81132267016c04791330d51452e3de86e6a27f44fc37d51498fba1bea371c7df0dc51d5e3ee8756a28f023c37186bf8fbe1afa376c6ed02d51a46056808f0d7a1afc360868d0d221a5437686e30daa05ac09f851301e54516021807e8daf1b5c3de8700a28703c402d91418da244fe3ee86a8a27b1bbc365c7df0d9544ee1328366a2731a6c38151378e06023c34d86c4a26b06040e651338fba1af2898c04100fd44be8368658a0e318b4838512d8be21a12399c627073e143425446a58d4a1cca872d0e50e6919963138664a25706340c78620a253127c893c77f0cba1a8e35187d8a24b43cc353c6a70fc5448e13285fea2430404167511f8c5e170432c51158efe09ac3518725051942fe316867a8d3f196485f87d30d3e1d3488a50d3a1a61cd288ec28d22371f4438fc7e10e3d44663e8865ca21318a488451178fa61a7c3a683528f071e0c353c6a70f9e197288ac45f222717f4888c25306a5443e346876f08cd443623b849ea21718ec1e184baa21309cc14f51078c8e4342882c0c305190b7e323862305be1992331c6230cc5440e32990d0a203182414650ff8c5a197287ec189004543ee3538748a1f3150c23b879f21ef1dec24f50f58f421a8c3a78354a1e718e433d50f182ca0d52877c6a70e920d52876c7490e531f9439450eb8c460bc433250e98a821de43f0879c8e431c841aa869f0e99439e3f190e58fca1c72871c26905194386034840ca1bf189c13a80d9053d43762838670a1b70f0c81e50d981de0aca3e4c7c90c151dee3ea877a8dbb1a8c36e50d78eee1e2e3f2878aa1ab1e2c869c7e50f9d43463118660a19f03bc77050cd8d3e1cb415950cb8eee43263f28782a18f1f5439050c58c7e430e07784bca183141c20d8442a17f196485ec54121771f4c3ea879e8b1718942c550b98c720cac15850b788ee127285ac017003e0ed2859c1850456083a858c33d061542be337850902ee05441b050ad852602dc06e50ab86ee107a854c62905ce0c6414e50a781660372852cde907d23782851c25b0df61f7438950a1862e0c3a39fc7dd0e7d427e18d8670a13b0f6432783d6824f049c035475d8eba426e3de86d6a1330c5413a829c8313061c0c4862089a7193c1ec84d2a12f1904322853aa12b1984321864507bd126605c8498a127142c22350918c2a186c26a46678c86199a847c01f06e60dd407282930c41423628b8544a11704a414c80e6a11302cc06f50878a16112a334c6230cd1421631186410cc9136626c861709a5420e2a78670a103152c338507f8c5206ec2c8507d89aa134c327907a83870dc40e1507b87fe41e61b783d8a0ef100c1ec5075880a01aa0e1c431083d06c60e181b10045062e0c5820e8f4f1f843d350738a1619c2838c65b20df19e4836c7cf20d71f943f150698c621972833c6330cb94196245848d0045418e32e90618c0a0a2a82fc27106460be282ec18b03b9416e289905988fa139282bc3c307ed) (ReplayFast.packedGroup 6 0xdc41da52a7832e48e2952d0d10c2a1632951c72705154a8628b8542a53f141424484aa89db147c276529d88ee4a6e3bc849ca53312242575297864e0bf294ac383242d49f6283862d0aca106c27c927d0ba94a4e2f28676a5230eac257528f8ca6136a946c65305994a2e13285f8a5130e94943c48709594a1628c8542a5070e94258528182a6154293fc4710ab149f62f2927b8a2219da93cc26906560aca93bc61b0b1a162c0258373076949d62849273890e12aa938c3190ce149be13982a0a4db0eac2c7526b8e72431c8cb52698ca60404166526784164282932c5650ba9498e190830aa4c3141c20d84f8a4bf194c08084d4a4bb159492dc3a50b1549662b4802289d3145c274525780d2103a87bc47921ee1e3a92ac1650a914946928828ca4a715a42b38022a4a3181432e524f88be1522926c48909f1492e3128670a49311bc2fb524782c6154a922c3170ce1490e8d08354a4831f4c833523f88de154291ec5ef0d0948ee10585d6a47315942c6523784160c2291ac26b05fd48ce12f8360a46346a43c7922f8fa619723afc47909d5002e029875f22d244e48b5800b039d48b63378442a457141c27f5229808a0202887c3c9221e017a3aec05109721f0c3ae80f6a44f00b404d83f300bd48962b585d4a35700e4040516586a246aa265c36f09960f5a36cd1650db1455e8418176a08b00ac02f50318ae6455a227c44f08a2116c818444fa08a113c81a522386f60de4310507580e2092417b9074a443142c221513f87da166c030913f039d1dbe155876f0dae073290fd17f07690d761ae86708e87121c25443cb8f661e3c27243338e860cca0e8c3cb03a14876139829ca437011c05982992433048406e52178aca162a90ac5ef0bb1484e048802700b5484606f80e7016e0a72907c4870e65483602583b48ddf05ac03c91710ddd482e8bf83b8a2cf15942ed43cba2ce0f2a365c6cb019546068c0816aa08f412c22e9046a41309ac17c52078a1a12aa729ce530b36397a902c28b0e3e1d2c1a9520381e6426c34b5201887e02028ffc36f076947f601083b68ddb1d9c37651fb803a07128fcc09f211547de07986bf027d1b3e06586cf0d2d47d62ed85650ae607128f9c36f07bd47c62868670a3df06240e251ed8d5a017a8f5c6290c460bca8f4c69d0e3911a63b38468a3cf192c34151e581721cca8f1c46d0bfd478600e80bb053e07128efc181211708fc84551dd8f12182a8e4c0292355471e21e8082a36f0dbc1dc51ada2ca1aba847c23f211d460e3a88354a2ff0dd41b98620a2f3016c8a091c8a2c7192c2968682a2c30ac48adc7290e3944de04d9095847e084c847c17d211745e410147e58f4215023eac0950062086c3ea46b5812a1ad23f0c4790712127235ac6b500ed1f7e08991c88e1b02a438642d1a3060732164c2c90c320b423eec1d322ce0f223eac06d22b51ace03686b28f9b014c3f047cb8092423a34ac2410d291a3602a868c89a7134c26a470d84921c32100c07104011f2612191b68f8b09348bf47c388ae45823e0c06d23591efe31190948f7b01b48e347bb848e458a3dcc0472115017e027805e80b7013c02d4061809e018202ec04f00b904f6037813c839b014c0e6407b80da01ea101c071040504fe037813e828301bc0a043c980aa0f2203bc06d00ed10560398414878f01541e343cd80aa0f321e5c0550795074602981d083a7014c0e940f780a203da079c05101e503d602880f4882701cc209407980da01e2102c0710409198631186608f671f543e447af8faa1eba3c3c7d50f0d1cb63ea872c8d271f3434947a38f9a1eca37cc7cd0df11b363e686cc8ecf1f7489b468b8fba1a2a3a9c7dd0ecd1d463a987508e7b1d4c39e47278ea61c9a36fc7530dbd1e863d187a08f231e8c3c847898f461e223bfc7a30efd1d963d18764806f1f0c01b47b18f861ec23b1c7c30ec51ea63e187a88d3b1f9434e47ad8fca1eb23a3c7470f811ede3a387b88eeb1d1c3ba47998f321efa3cbc7990f6d1bde3de87968de71ef437946a18fbe1bda305c7cb0c151a763e2860a8bc71eec2f140378d4200da00ac69d00291a6634c80148d2f1a5c00a46938d260052345c68b002946ae04c804f23550cce17b8249066545560299154a39302b4078c05101e119963228664a1bf0c5486f46678c46199a856c04721591636312858c854318a415042a38c520a8a255c6270955164631285908b1f18942c744b18c4e12c2256c627095912a631384a8895f189c257429f8c520a7a152c62905490a76314829ca383190c86850998c5242628d7c37707ad46ae8d7805aa2bb01bc054813ca2af15c401147118e461f0c38846618c8a1982386c07105ee1c32384d1570e11451603782f7015a09340c0870d8e1a08120b4c76f228a05a2386c70d0f321ba409e476f80a60aac8d544698ede11a2368c09b009e0bdc12191ab0da21f74354804f00e245743cc870d2392081289ac48f09fd1c2e2f786888dcf1c2c37347458f321d1237fc24d00a6470437f91348e8319bc1b046ff8dfe1f343a0476d8e8e1db28cfc46d08851b863ee86e08e0700548cf8702a3b7029c08780f0a3b3007c1dd51d78b7a2caa8eac0f9018146161e984d6a0eb461410246c3807e41d20e7c053039d023e361808e8d671acc03d51d392be0cac4bb46cf8f7a)) (q (ReplayFast.packedGroup 6 0x14c97c476f849a1dba9dfc03127b54ef69df93bca697141c9a553578c4e4d5a96cc0ad25b113b623e84eca39304548e45439813e1f223e1c0550f851f0601387c0a7cb00bc9f25437865643ca8edc05123b51ef604887bca1630c4c858542984ea50a2900c041240150d6a18885ca86707c42fd543180de01c491a46a38d4641a2a17c27b059550b630b90d0a8570d041005429862a0c22a13c61d0b71509614586090939508e30f82cea2cb04540149164a21f09d418a830a8d1b443c34654218a66039aa0fc04701c930f63bc849e94c330f42f08a60a83b14242554cb38c7618c431b8cb2a837194c32883daa14b4ee485253d19bda4ee69e893b8a5bb009c96e541982f609340e65417926624f41c78934a82b122427d54138c4245fca08c56f004544be316912f0ced503e1b783d6a5bb024496e805aa81b15c420c85d4a5b700a496d536d80364db413980dca817060c0ee5409841608d2a03c04500fd50162ae93b58b7a4ed2a01c50d095d500623c849c8d4f1a9c33b46ef805e1bba9ffd1170cbd4ff62f685b6a7f70c0485953f9813e1d6a9fbc6cb0da54fd630b861f05a51da63b48414a7e712e407953f1843a06929f7d29f0769450e120809b22854fb60f5858ca7d70fcc6a753e987ea3d129f3c507088d1e0e31887830975460604c9180a7cb024c03c53e38ca60b4a366c0cb0d9a1b929f0c58b27bf186c25743f98cb21d941fc53dd855646e28c0c1132302016a9edc21b00f54f660bd81cca7af1a8c32f53d58f024f4e3938290a76f4edc74d53d187d60fb482653cf83021f32996d32d223d45b6123916ca79b07fc82f53cb804e45e29e4d2e923391c563508714a78f18cc9e2d17721c54f0e17880dca7834ca48cb53bf87da0f9c81553bda03e0fcc81d53bb8fa21c7c87153b9a06e0fd481d53b787d63a8a9dac6590d3a1f3a9d9c5630b194ec630d861509ad1d963b287d8a75f09348a153ad8d5645c403c45bb8e3e0a422dbc5bb0c2a16da9d5c50d24e54ea61f38fe0a74f044c73653a5890e4a462869290a74718b433b53a1883617529cfd0bb0cbd4e7619390bea7370dac20953998e3e0a2a9cbd32d0cbd4e560878542a7273f746e4510f802600148874fdd87d60fc47ee5391818e128a9c7c2f10cd148161349204a0ab3aec6d181131e21410624384d69d5f19048684d7b821e35ea735ceaf022604547354eaf9cea04447574fa7a0823e947cd85971f4d410682a903f0b32410282ac59b0b424152966d2cd0f354e3633d87e58fca1faa9c5c32b21e64e261a993878ea21fb29c2c71f05194e0e0cb825303ed4e0618a8670a6ff0c4c1b1537d85e242128eec63b23ba442a865c47726f6432c862537b818e4432346c68d039d47b687683548ee7186c30f819488cb11948f68772a6f300e40355377803600849bad06509594dce21c876b86e2107a35dc0a9027d08063268684801f10542f587990ed5000e17b8215040204f4001800f0d750806374914b236a1ae4100800500ed050627081408d7708fc35d5371815a03da9b7c0510d894db6248837f0c414dae024840d076d47de056810f23ed4da61d880470b1d4d9e0b29365a486197a9b1c957112e031c4e4536188de0eda9afc3130ce14d762f8935b8c921a0a9acc62f0cb14d5e24393558ca618829a9c3df08154d4632984d4a637180c302931aa69f19341a08686a69b42cc8b3534b883611229a4c5630b154aa62c6858b00964aa29a3c65309a14d1613c80d305454d0e28b84e4a6830e5c1d48022a67f0ba40348134a3b3005c8ec533d86560d5299dc045010d4ce603481fca25b1924896533782ea0d9a99ac069026d4cce305877f09394cc62f28678a65f17b42fc532d8fa21c7c8cb532b851a4ca639387db0cb946163279184a64f0a3439393258fb6419a991c32f20e14c863e8871f231d4c7e23c849ea1b318fc86c531d88f2031c98dc49f26330a3498bc7270f014c1e1789306a6230acc988865aa19b43343f45315a6220aca989c63305661974988c6a50fb549c63149270a61f1f64833530d8a5a154a985c51709cd0176013805d0d6e1ef2984c6a3093d4c1e3228662a60b1ecc3f453038cde0d9a980c5ef0bf903c68a080f0a5ff1c7c1108290832306440c98620a5fb01c411f86c4a5f701cc22b8766a5f309348b552f781aa0a9297ac4c706f20f7a979c6350cf14bc67f183f11fe94bbe11292ed830a083a747ce47005e3a3a831c3550e961d3438f87d320c54bae01e806aa5d31f8c3e752e7892213241bd8620a5cb0f3c01152e3a0ba07da6f9c425084637ca772d24320cd00563b68014856f3b8c77285991d7d0abe1578605056d1aee10a86ba8e1f1d1c38751a5808e038a35dc0770d764692970c5af03b94b7e056813ca5bb1adc03b52db8136016a3adc0510eb54b6609e86bf01e54b5e0258022a5ab19443104709847e096438491a4a5a708fc0be821304054b46863874ca24b0cbc89252cf88461502966d06b0ced4b2623b92c8a5971e843f552c9a322127c963c77b0fd14b1608a8dd6a5870bbc33452c183660a7295fc5090ce14af628484a8a577191c33152b98c5a44a2073c48f09f50386073801701c14ade2b292b58742162a959c38309394ac630d858aa55f122439952ad86ee0f621dec1b724710ece1d9801b07794aae3118670a553) (q (ReplayFast.packedGroup 6 0x177452b55c98bba2b3aae3c5dd14bd504632786210ada50428cfc39f233d571628f8a68ab870e64257519b8c6e03bca1b84bda33612f2ae0c4792a271f443e7878d20d6544c27355bf81421af2adec7792a0d4ba631692e8ab770b6c8c555b988da448aa4ed191293a1fa28f4c19f04d247a2967c79f259d56de0d581b9004556d613486390f6556ce176913aab07194cac155b182be4d7288cc633223156be2f894e2ab5b43243e755ab8c7218fc64555a9a62e128237bc08f0dee1492ad3c51f189147a631f91e929a5569613480c70519568e134863f0f6556862ae87c6a59b4b342a1559fa86e567687394d2920f145c28c8906ab370e34a0055998dbe1e92acbd0f125a34b44146559585d64212ac9c5ff03da1022812cea11dce043c7a34e518712409c81284251ca14c76134931ca0df41bc32e52318c6248c2ac8c0bd0215563e24883cf0701541e3ce87e72a0d4c2e0dd858ea45f1244310478f8a2e18b4917878f0fd24c2c85f813b0642443a874d0e9280156363bd9400aa0f18dc28c9506a18b11f428990c4ab170e0ca005589a682162aa74c0c729d1561e12b8255011d56161c490b6ab070b8489055818ac6163aabfc3d3296155f628886868d9f0bb409c448589061214367557b82ca0d5aabbc6332aed55e61c49577a24e500285ed0bd0cb955d606388f2a7c704049f15573803200841da52d58c4a158c96a530b88f24c2aab8c1bd0b2155be1348633056155b60a7907caad7558c18455698c5a18cc3178b6e95db55a457b851315d955a628c851715c9559eab1830aaacb3cd4809853f202d558e14082830045557e78883511ec952d6a5a955eaac311f45a7513d819644f40b5555f867a1a1aaaec62d2655447688e919caab7189414085690c41441623a860922094e269c48678aab3147c9d1555787ae16e2aaad48906564e22aa9c519225d55461d29348aa9f078c2db5105a20a12baa31c47928c555363a58356aa971bec2045549843a534aa09c6492825551e01182812825551625d87870f1d446e88d8290aa8717942fc55418756162aa50c517294154fe1959190aa7b2d745fc832b194554ee28b9436aa7319442b78620aa6f147c28b8c88aa6b189c286935eaa6711842a0553184f64d5aa97c51f190954b630e8308aa5742ec32e55298a0a1224254929f06e2549e02483b6aa4b030c87155238ad206b42c655218756547e2448505095154762b481af0b19546e020844aaa33030c94f55178a0a12240259515808e12baa89d0bf0276498a88bd1170cb554462e08c20a9b31794a6c550f84f60c42a86c19f240b0cac902550b88ee320aa52d4a50cb15426063849eaa0f19dca708540aa0b0e3424e550384c2473aa80c04b0771446613487c7223150be0ec942ea9ff031ca3f54fd944a29bc07788b4a9f7183430785b2a6334c6425154f98a3219daa7bc3c30b8253daa40d481093953dea7b865c8f5b1eb43e754f78fae1ec42d154f584d218f434e52598b2216341d79258a2230c8488854f397ce177c51b54678f421e243bf863728cd53c6a69821d06a5519e23b851928cd53be32882cea9db065c2c654eb818e222aa54d4a920cd53a698c937aa9cf11bc2aa54e58f021b7c08e54e388da17daa70c45f0bca17daa6fc25329bb117c2f285fca9b7010c04354d984a617eaa6bc1750aa553560cf94d384d20a2aa68c5b703be17eaa67c1e50bf153360b18554a997094c8e654c9862609ec19c830aa85f1944a1754c780860202a5ec2692979531622e915ea987094c11a53598b7a4d62a3fd31b28fd530611a94bf847206d404054bd832e0a2aa5dc1fd297346ac11e54b7892e052427d54b58c3242c287cc51921f152ce1c790b6a963193c2d95183a3061fb2a57c47908ee31faa56d0a12957055c18454a984d24652a53c2630bfd52963e8878d20b5514e18d9452a947089c2fe546ba8d6197288dd11b0cbd524e2869492a92f525c25454a18a3231faa4bc371292e008aa4fc739293b18b4917549b85b60b22a4cc14d0aa5525e05a84aaa92b0c8c7725493875612a2a48c32b1dc90a3e134828ea91f124401151b1a3621972a46c0c72251522e130823ca91318e41958678a90f11bca3650e5a1ca482291fc50b247d5216193919d21a648221bfc37f06e2162aa2bc19328ad520e8738678a9030e0c2c5547f8cba44063e8871f0ef2440286bd05b21ae4432a3ed1950cbd43de87b9468a8f719142685479868a0b32a3bc1fb044a07e2a3ac6430b6551ce0f7947183e208f2359c0970d65319628b851918c951be063889ca8db09842fe546b8b761f42a34c4792685435623c93430c5a4352a33c49d09760f8c2a0546580460a0c9e8c4930c41429685293d0a8c74d0c86b849c990f147c643546186424f22a2fc0c71111517628b93c8a8b74b441ab54598a2e4e2a978d2f11b99435686a865aa46b48d4872918ea5d34ba432e5457830a1632a2ac38d216d514e12f823ca7774eec8335451875e07042c7544f84c617f2a26c26123c5512e2e08ca4a893031c44a5447836e1642a22c1b70b194f569ea84a2a8870594441544180d204c2a1fc0b501c950f613085fea87711448af5101a202127a9edc62d0c662a6a232cd0f0a7e359a22cc09d08c9003e22c800e8007090c00151258c7244928f0c0b323c11bbe04986eea5f3) (ReplayFast.packedGroup 6 0x265cb7387d10e3e48e40cb81bb2ddd0c361868996ade3107427c544f8bca513a186c2652de227ac31696e70f9e41ac2fc85e50cf20c8418696f38bbe24ea186c26506365b841b082db12da0534991898304160c32b78c9eb2de2279c2de96eb13d15bc64f5862d2dce1f3c83587d10e3e099491c85f9032e06ec2f289550cf2463c14583212de2260ab73d6e712765bac4f48265258627ac8ce85c11352478c2f089b8ade30c4c134836105b625b2b77d18f12a95bb624984d6add7099499756e986260c340a68362adcf0c6c12f83bd13ce5b9c4f59359265e27a2b73c2ef06c20d9e0a88366adcb0b5488456e385aa4872b70c31b04c60d8ab6fc04b2c615a86b5090feadbb30745998bc72b3e2aea8adc63922b55b6e2d085991fd9433631c90cd21e55b661b480350d2d471602791c48327083c0c985d4adaf10d4040801b083d5b562b285d6ada717bc2fc56d18bde175ab67c505282955f6abe8542ad9b044c75d56cb9f120aac7ec56c9864255f2b63c5110a855b162b5923aad8718dc8669190a79702449e556b98bca5ae2b60c3572997532c2a456bf8c32185c27d866f06155af63ed87510fb21e840b385472d77028c1ab56b988221752b5bc26b05f55ad62f286a6ad67143425456b18222043c6cd56af8c3a185416756ad84ca07eab55c26b0d395aa62828670a6134c2432c56a784e20c8c15856a58bde4992b51c2630bf15a8694e87d0a46f0c5c91b569fa476082ca96470382f61c0ca0c5637821e58d2227c511089d576e18c95daa33f14348cf5409862e50229dfc095277d35ee2818d7aaa9b0c54b1b515380a2454a348c06f0d21516ea2d9196a5ff087c97f954cad3b09840d981fcad3714242ac5699809242d406f56978ada0f5ab4ac03b00d54b0618e92c0ab6356c489656938b16548c9a05691863a19c2b47c04907695a362988554a487490c32d52d1a5a2589ab45c069020204d2b44ce8b1b9a044476b55cd8a2e43ca9ded3bd1bbe57346f65687820e4ec2b42c10707b2135ab41c65103b2041c1675681a0a240e41f68deaacff0b340f082d2acfb41bcb0b567b857e1882b3cc1eb2cc159de07c82ceaceb0c8c1a9567383e24292b38c10124be187c946566f83c60b3ab36c6170c320302b35c3af2ae159a632881d92aad599e2b3839d0b15000e04a8002accb0ec4ab8566383ca0b4ab30c2c903be1634b2fc61d0c2a0b32b2ec1d50329596e37186aaacb311e425056578a22154a462c32711895956329810109ad594e2b292a92c9158a69d9856303b258a40de91feac5319442dc4b3d85e607ea359ca1d0bc22cf2018c0310d65326602480e298cf54dc6338c98abd758a4606548389220e02917c653245d32ce65995ea9cd72b7ca008aee9b170c9ca41918e9af7149c0734d739cd6362c6bd8d72aca32c242e08ac89473500451c564f873a122c257564d8bda175a9e8c64f27a1592e0c5963eac93589491c56479f5a3efc10a8e44ac8b05640af830a9ebf3d7c7d48e3b042e3d927afcf5f0426086c71a4f5f9c3a08547af4a1186560c9c5085643864e0beab20d06f26a958fe2db95e7235d4d562479354ac7b4bbc2eb563b864241c2b1cc04b0b1558de13a829eac630dc401153a7ac6239dc9d38d74ac6b029c079563386fe107ab18d6311afe04547585631821e04446cb444f88ae113aab0d56116b158be28b912e86fb0df420f47218e420a2ab16c15d026158ae2f285d689bf1cdc3e384df05f546e67a78ded1f9e3bb48dc8fa0a4f318e493c5629978a0c8c5b85627864e0d52b12c5650bb60614b09562384e64d52b10cf911f82375c79a91b91db557361f28de0aa175734a858c72a2b7534c8ad9278ac3f11cc2ff53158c5a4c5487f561d81fa0582488c9111d2546ce328906f0c412c6e58d91b2ac370c9c58556199f823dbc1098fb09ed73efc7b582131f5937261f483f51b91585e32993d0ac2b163430e829cac27083c2ed561184ee09e4011506f84fa41ba8e3c045238d29f60ae813694ef29f453b851314dd41be13f8022981318b48374bc18cee19f431a8bc1064e3022353c62d0d4d180e301849ca3672e0c1978b2e990746cc167446188c21522633c519190531966328c66ac1f4d04b06c653092609fc310560b88fa147c8854fd39fa640741a88f52ac0f19e4b038676ac1314448975607a9120c9c58a8517162544863299120ac0b2ea48c78ae28597187c1654b11864e0cac58848bb9176147c45c491192223b6ab01cfd91f7e0d447964e87864e0be26e2c32311b931be6e28e87022a3c9a633cc670a3e31ba488c1111bad241e48389110a3e2422b00c9152bff144c48755fd8caa18825bbcb77065e2c8a58dc32b064e2c6aafdcb4d1752417c5f655f982ba0b22afbcbf90a2e2ffaafac72d0fd157ce05b80b90c4143968c7832721c957c61358269162957be990919cabdb439c33b44db8a5e042426d55eb8c5e3242af4c2890941579e32785b4abcb0f3c20655e389ae057426855e183aa0b3aaefc36f07b557760fd92eb03e9430e28f90c2abb70b9c89d55d98af64462aebd5b705395756195835297df11e423b8beea18711f486152a3a5461e02ae7c38f2b9d574e3f49488897b18dc25e8676aba34e1c33c51838656460ca4454cd8a225332ae7c38d1835283e2ef8a0eab9b11e423e8c6cab97)))) (q (q (ReplayFast.packedGroup 6 0x245433482f1052e038248ad0d116163abc1ad90970c2a14ac23786432fca1914323862b0c2e19bc28884a9038617542ed85e50bea4b0c33784a9095601243348297122a08ac91c83b7003e4f0a48ad05d0cde12a425582972e3a030c17886c303ee065c48a96dd12960a4438e906b0cee17845294915922a29bc148894494df1c7486495ed16be59cc5b74915922a254444180ef1dda35fc1f68ee0922b0a4438e906b219219dc5378a85078659cc8678914950b2a142f08c62ace759cc537cc4f0bc229bab39c47d2215425e30b909708e62f2e0ac972086b717fc86886690c2e054c1ad8b0b0cde156484b815909fe5c84a9481eb24712c2e31186712d52142484b435ba5860d6c2ff85f721a2191c31586192ce6179412985111d5e59144c68b0b13610d6e2fb85ff21a2054c33486450c8e18ac30a86190c2e59cc2f282530a223abc337835b0ab2057c84b815909fe5c842e892a906222f2c3a587e70cee2cdc5e99675171d2f2e3bc8bcb2fda2c2e33b8b0b2fae1fb2585cb0b27162dcaa59c5df0bba29125e5cbcb178e2f34a598bc8afdb30742ee8c36afd749c407052c7a58e5002bf4d5b705415f9e2ef8a14ab7b11dcade849cace717dc2f697e50bfe59cc33457e587ba132486857e387de40dabf0d2a907655f7e21b84ef0ed55f761ff858aafb74b2c84657d984ca07f2bebc75123455f5683390d320bd5f4e83593e4afa30e9495892bcaf9f0e943a157cd8a124a0abe5d0830bfd4e1e9c39436a1f3059487c57c984c217e2be3c265239d5f1601385cb2eaa1edc35857c384a643ea968c26b25a137962cd8de4af8307bc2c654278c32509a382c7b70e095efe28184fea467098411b47c3863648ca3acc7c30eb20502bdec6490be215ac2d9423188da19bc1d0844b0b2208c48f154a38bde528cb6857bb8042007c14257b984c24cba9efc50d07564f7c93657b7892a5de2114c31704525ed60ab830eaf67008c0a49566af63007c105828322ce42840a4841eaf5f082c18b97ad810208eabd5c31d036608d2bd4c53323cd574619395d12c4d5e9e33585588f7b3354bd38d648d6f1adc3de57a787d635729ccc7a72732181c2c351778c6645dca6948ff8bba23fabd2c30d13d95e8e12081ceaf4310e41dd579f887a48a2bcec55d29e911662128458af3705d4ad9579982e214bc2a95797937e17844a057958c66490abc9c6250c4e46dabc8c60d0c22054c0a784d4af1f2734063895aaf1b17745a2578b8bba26fa56bc5dd15ad5a2e170968aaf130cac86657878bda17dabc2c66b2c015e0e2ee8c8cac0311c4940927e920f241cb00891caf0315ac2eb577f85ce462aa5ac153029a52d2bbec32320be0d4ca61c1ff29855deeaf98022aef348acbbbc15909f147f600c91fcaeeb030c939567dacfa008abb9c64b0a721a1abb8c1f503ee01a4179576f891e0df26bec50709f1096602782588e2b026c04f80a31b29096602880551af9068e04d823f02fa00ac10982590e2a068abb6c23f011d5dae2439654ad53189cb5453e58a2e4e8a03bc02f012601dc2f093e4a27b029c89e57698cde08e2bb3c03901055d9624392730952012490c5763890e497abb0d2750a125d7e02484a8aebb0cbc13882f8ac9b15acb26575b8436025485157598e2e096ababc4350082020a910c0b5017213ea90ec2d724393f5e23792209f0b17b491241d39fae166c7c2403d849a074a005c15d007a047c035840303de078c0f6814f00163fea165c6170595002e1f08f2d1f123efc7f48fd91ff209342cd809f08b6002a3eec59b049a1f725c0cc0b17020cbc59651d7965e475c59657558122017a050c0a10d8d43ee82f832321f55d4e16d81d903e95d4628684b0ae9f1cb43c382b30c1212fa9c3d38726795d3617783648e333994214902a82db05b43798718ae9737340898ed6ae9336fc0898ed2ad9b5b346d15747803a0372079c0ad01e55d1628485528323064410757439b0e0fb4784468d8b361a32ba0c3ff281d48660599218ae6f005cb9b573f84e20beab9ec71b28715cee6b98884ae7301c40378e008e1305f41098708ae6f007c1db57358042007c142917eae671b0c2ac573193d222640b2899aa14f26c44d48517134d1f3601d90a68793042c00b806a801b0ddc1ef400b80160f2400680130f99531611f94c4ae5f1464b96c99302ca2242b95c99f13da059444e445388ba114c2a0572980a2014c15a57278636097c11a57258b7a169a349c6d50d2611fcb1a572386360bb48c55721883648aab8fc5030a5213eab8ec1212e3702cc0855385818e4e12b8cc50528415c5e0808136ae2b03641525713813646b402f46a38d4642dab88c58129515c3e8c78a2aae1b1134233570b80960712b84c61d0b190dd61748374ae0f584401180cf053d5c1623885f6ae070c5415157018ada0f542dc56ff837648e21bac1bb2a4641fc2c682a106ea01240678022a60b4c1433d54e58f021de43a8879d2d811e56a7284a28dc7187c30c84d48a4b149409f86e30f295bf6286844aadf7162cb0984312ca55be632896f78ad616d2b7ac1ff24115bbe33784aaadcf05bcb71c33f06c90d8618c96e2861b265c96189972dce1f3c83587d10e3e27ac316830d13ce5bbc4c183132dea19e4190826524720d840dd82db12aa52f44b656f58bca4a2ab77c30d13ce) (ReplayFast.packedGroup 6 0xbc0ab92e1031a063c2d785db003a0064a05815f02b605442ff81e504ca079c1a6830f213219bc26480e501ce01ec20783831ae65cec447889b2aee224a58dc3511e3d28462628a110bbe289a518cb8117860c8c5b74a2796da301c1918bbe9423177c3bac77516560cbc5bf477586560c9c58b46d197020cac1938b18898b13145098a27065e290a262ca11144a0c8c51843a98146422a1adc1791b8a23b201acc09113500c6a0581fc805f16bc01a92ad001a5dcc2e6802f0c4e483c24384c92156588ca14951f253e1414b54853509f6100483d80d924e20c7414b814d02aa15440188f2d2e965cac0bc8775065623520bcc35b11a500c6ab2803100bb5d2c7934031915a178447d402f8b5e00d41bb92ad001a17341d4802f006200640ee82d7021209cc94640318b5e00d41bb92ad001a5dcc2e683a9005e50a433083e108221794b0884c525c2502c00e817921521b44960829d054201fc33780c301be043407f8069026e07f40b18153029a05c42fa80e7081e42ac1c18421006201747b78fb1042e392a02ec05d14bb2c6caf5405d94ba0172589d06716d9297652e8b770946177c3bb8bfb2fa62fda52ed491064e29bc58790f716252286594832f16f909262ae972480bb177c4f9403180ba37a46d18dd71b6a37ac6bf8d710492114402880308da316bc01a800d2ee617341bb92ad075200bca1484c52816584485492e1003a18a433085e503d20ba40f291cf23c65eacbb780830c42133c06f81770da217849d3889f116a22cc45788b1114216f49914775865e0d6a368cf5f126513161bb96110c520424b119641251a585c262976f05b20b5491f8177029605821d4c58d0b160ea4a0581e10ee913262d7800d255a483c24390ab2a3e4a7c2828535080241ec1d3922109f617fc0a6815501ba079409b405d809e01747318e611c9638d4704809d0da1119e18b94ac805f16bc01a800d255a0ddc017815d0a6a131426490ab08da478c0f281e7081e0e8c23392e11a8244aa386c5dd14b900be01a83770b5e0034956870d215611b48f181df03ca079c21083e1081e10e41d1802f03ba1dd60848467a0de4a32017c01d01ca39147d6802f1d1501ee07f8134805f00bc6e680912eaa1aac35891710eea01ec10b8f7b1efa1144233470d806a16bc006848f24c21c341308d9325c2502c00c8081046d1c362d78035001a123c93092ad010a36742ff840320f6364c970940b003200740bc8f5f01ca36cc08680ff026205346d0870d1c6a35c471d91371c391c3638694171f691c3696e8d870e1a375a6d9cf5f1b3e36867418d751cfa3a146fc80912129367e4408935018e24a26cec5af006a00342479261255a17d40ef81e71b3a4b8400c8f57081d36762478d9382124d4201ac5af006a0f7c6c4c37b0bb536166f98e96922b245474f84291bed245621684231be91b46228907481eb028c84a4035896616bc8b385db0c36187430a837b031e0f640ee83e1054e0424946967f03ca0b8416d81e923c617fc83d84d502a6056418886d1122a00d47878da1005a362201ac03501ea36cc6de90251b2503d67a3809900be1aa4383914f01ea3b449698eca922b3dc46ee8d9d1e751b466c289150da2367478e91371e413676015809900be1aa4383914f01ea3b3c9698ec88da33d8c7868f5b1eda3ae477c96cd0da1245601689151e22362604c805f0d521abc8a7871b01ea3ad4a1c8eb6922b00b448a8f1f0132017c35486af229e1c6c07a8ec528723b1a07ac11301e924560be8d89122a425c89b8ef29b13026484090951f2e160c7e74d859b6a36146c490cf1b8640946cd4d899b7640946c74d859b3a36246c296cd1b3e0d4417b88d4a19f05f42c18f972102360c6bc909780e60144056937121365b62840d749204b027c84a4f97884e23f27abc021031e16341dd4d5f80960eea02ec09100b934b602080e48ee3011431286271abd1da62118d2d0ed21dc277dc04901c9357e1b897a09a5b108cb86476f82f61dba692cd250b32166c6af4d259a5a165c6924ead808a5e4a3dec7bd07d20fd46654eab828e443a5fac5ed2ded004600883c697db05c42ab48c78a9e11ca462c8991396031c4ac435b918a231a0b4c62306b605a4840909721a12ea6a37895c82d305a48684a398bbe0e3451c4a6f864e0cac58a49159d5a44dc75547198bbe28ca0b4c35b0c2a190c84b97e508de1534334815d0a5605a42ed876b083e007c00d8719052e4f0a38cc2f100d61c620b4c35b212e19a430a852b02ba153423786432fca05a42fa85d50ed6107c17882eb03e2007c00d80dd0e334e9c9de888a82d30d6c757909708de2ea4323864320ba057c0ae86690a9a191448a85110bf21744537938f02d2065c91c8719175b225c2ee888c8e330ecc812974d05d61c645d689b11346258c4c6847723352eb65d68bed26c627244dd83891d312fb62c185bf1f2e3b7c80382ab12e12eb67538f4f021e3bb238cc9a513ae27544da85bf0e3105a61ad909714de15349c7815d02d22eb475d8e7d021e3c425d6d2eb274d05a61ad8eaf212e05642a6938f0c8e190c82e815f02ba19a433785110c4605a414a90b326be222444e88852b3e220a5d4c22d010905a675d8f651e223dbc7ab8efb013e0d440b44b5f8656586a585cb4d17520c8c5f64a85975a2d5c1918bf494df)) (q (ReplayFast.packedGroup 6 0xc9c8cb86610e3a1f8c4f8516d8bba27ca36bd73f05f203cc36b916ca8df51bc27f57fb817e052abfcc47d0a3e12eaad6c63108fa144c32c95ad09755fde319862d16ad328e6338ca2afeb034406b8022af6f0594be941cd849a0732a7cc63729f1105e20b97b6aec3026c031539b88aa4e6a95dc2e525755c0617886668adb193c2b655c38a1a570a3e6c11f0f995b9e327970085bb0b74b734cb38cae32ca926c50524995ce60369738aa73121cbb0536d8ca64db25e0d3a3178153de31894f6a80b18bca0250c38c6e430a8f0c01723c132ce3168cb289b7194c26d4c2d84fa54e2614c36f06f212ba611cc23185a146461457f38626559a018c03103f55fc61ff8472a267011c87e476181ba0384024951e879b014c3b083cd039644ca3b0c7610d62016abf7c4032fc95fb6120870eafd305bc1b257e582565a52bebc04701b9508e022837108720eda19ac2510669378630b942280f701ec6f0901ea7274e4c7f357d3ac4e468487f548188ea186ca40538d8a324e32bd5d42d0e655e8639682b0a85717c4a15579381de5e4a85dd0bb20d15e6620791f308195e4e19782712d855dde06b83a709595dbe0ed8194aeab09c486c574d872a12a21d0c3a1288d5d2e0ec949aae77142c922556daada4af2b14d6292691535e28494d6a57f189c95f54e78a16539ab92c3ab269105b604f816c9bc3378481b570d85360382849c3b30772011484957038c9e135ab7bc5370fb95b962f99224adbb188c322976f0c410a1605d8284a2770c6c8c5815122755b6620d9779092e037c02480412695461e0389186ad9b0b8416b80e0aadb1544ab68552856b03bc15a56c5841a0652b49c34d1e4d5a4628896ceaceb121c93984a900920edc1b795e2a1db43b4158567386423c72b20c2710f8d588e2479260abd31de4af487c6a66315ec3e34a6d9436441c53646018ab6180499885d6ac371bac30d972082370144027811aac2f43343f387ed0e3e1cdc3a891972c4e47dcb2155eda64243faaf5c3272321576e81885da82db05b4a1c530988ee18c498455c78c3a09fc13e9588aae7031c4c854ad8912106cbbc548f86865dcaa3cc3a10b214b969a89347020e4b9273fce931d0a39b46ba8e7727ba39faa37d777029550a691183d6a82f006400e80dea8270074010957324b20ee29e7cac327872aec1c78abca4170124905537385324692301c6030cb94dc62f7942a879b116c25c83cca5bf042c33082f297a70c8c1978bd28e13027c1a882f70e114b76027824122654b5e0ea9120a5a702e4a4752cd8c3e122c24697e8a4430c5c8a3c20b295916ae837976b090e189c2d59120a26f0c6cb5451138082020287bc497092a06c2873d72b02ee3cb2867c6292c221882592cb11164942a628b92cc94e717842ee8a72a12f314c2f08a74a117176c9b9823aa103319c65650758042083a7d5c41b24293e5e2b986ea9ee314ec0af912c9edb082c18b823a9ecf48e402592169ec706d4a454f61ad26548c92993412ae13d6ea6990e729113cee07e827b28f13c862f696c49e3f17b4a714f0d86320d8402396e485b309cc16c80d505413bce13982d924d1325e24392732ed612a406b80d107aa41bca094b599e1a3bcc3178c9716b244b278ec1ff05f12d663198ef316b20d2c7864ef39e1a3bcc8b1863113a13c3631689e48b6719bcbcc456d8ada0f542d94ef984e60b648904ef38c5e18b42f785ed19413b4618e81b324393b3e11b823d0cde17442234ecb803e006c06e4e3d818e255270fc0c712a537de6fb8e3d1c3e084c71b4ec988d6421a640cc810a32325a763c6170c3e0b326f0c07b07e237826d1c2471b453b16ba58f2c9d73121ca4947118a0e3ada111c2230e220a2a75bc6292d213ad61cf97509d3f4ac42564e9785d25a7273ec61524b538d62f296d4989331242ee8c849c3b10742ea4e099f420aac77646e78dce04fa6e2c32f04e203bc98a4b3fa1fe0cac3ed8c090ea2179488948d58bba2cfa381c20b0bb51bae20d85da8d730b240aa950e882706dc9d9435b821a03846b94179813e371204bc17906b60cac19788d480f3029c1558702800f114404b842509c204fc375914b0eda1ae4209800700f137de6fb8fab042e3d9a6fbc21b042a3d826fac3192dc937ce21a80849bbb09d4b81409d805a0fc404e4dc5848a45aa2d8c1dd07be0a9c2599370839b0aac0e641418282115c8a345ab8b5616c431047dd8d0618542ea41d185565062009c2ab0b360fb425c87dd002607426dec5af07bd36ee12187669b6b45fc96b409d813a017a387c59b039d092e12582030e1e17aa6d9c0fd0599368e03893ce9b4349acb5b416d86a205b235fd3710d7e4b7a6c4c64d068e48f203dc07b1bbe0fac813407b87c60f9c6f4402f8b5e00bc1ef800d1b1100be03d8661005d01ee2d792ad1b120f62017c3cf00f600bc30d848f0926176c8558da103aa008a6d0c46d07463676033840e9b270a74884804701bd00be017815f1b2601ea5fbc5dd15b12f0e45388af11fb178447e4b818bbe571a453c5df0993177445340e581ca367a124c48709a901ee2f7807a831f0984bd5418da6b21eb4124407b8b5e4b840c7818d003a0064a05802f02ae057c0a885db00f617d4201907b08da42aca8f80e70cde02041878235069a56ccaed80dd1b6503962ef936280f7) (q (ReplayFast.packedGroup 6 0x1d3c2c087d30f4226ac4f98543223e14449ae89ee864b5edc19083250cbe19743178ba70b8626c489689ac974f27cc89689ee864b0c940b287d10fb21f6c39b86dd0f421d44a18811b0a92150c5d383568fdf12140638ba102ca08c410887ef0c5e19748d887d10fb61cdc3a8943121e20c940b2862f0cba1f6436e811b0f4215242a18ba7814650ea3f7d16f018619bc33687ef090e12bcb2783b1082625c43298ba68fdf104c4e54485846209ac8b780c3044e0c74337866d112622144458485112e1fbc44794052aef104c46254058b82447c959d47d0fa2065c3bc958b0b211fbe3298487095e593c959448591161fbc3f885c30cbe51f43e880330b0a066c3bc94012f7222642429404a5670ec45d3d06f30092e8629680c32892271c33792728463030c3379273062e0c744a38ba1062e089c4c08479046245bc4af80c32d1625e45d3877f0fb243fc88f898b2b62261a5d3c317093a54141c1944713092e86be483170a5a2e8c1138ba122de257c11880c32d162e2495985c10b862e9c2098984a5670c5c2f285ef2c5e262a8b7d2b322de089c18b831d1302251cabb847929520e0c2c29119032e26142ad858ea56719bc18b916f018649cc4be516f844e0c6c8b78633063a603c4ca894908f252a488c865d032e15ec2ad87d113321de4959858eb01f0c6c8b78991301b19bcbba54a38bde528c0e185d4a2df09c431984b304220c8c8338ee526261f443e796370e6e1ca4369916f20bd602e22f943ca2df0ac48b78247848e060410151f7864609c48338ee526261f443ed810f014e58dc39b87510daa417cb9f83530de201c411f91f7013e4fe428a816ab00f19bc2a885590a22601ac04c6d901e51b5e13887e70fd21cdc39682b10dae0acac03c163270d60162b28620a3430d548d0919cb0072ea44e758018c3a186cbffc10701815c66b06935701ba5c64837578f87b24ec2b8cc36f2ed558ae0a785529ce30bcc7385589aa3a56222d9c1ff2c5514b62d9852ca3a71f8c8e956d780de138422b86f6a61b06a40da80228fc71f8c986899ea93342d477d530d865e258288ad6d70ba9410624392bc9ce70f8402f452d863a0c5c18d866f0a5a39cc986895c9ce7251c4a48e730cc2256a739c66f2f1d14b6297852c8d7f19844ce452d8cde0c6c18b831d044e14b4bff94990aa2154c0b1814f02a2600c25980e10d7e39cc4ca89912ae64452739d7d30cc25c6235fc977046239b47498e7306561afa296d0410a5a4c344c55041a61a2792296c26b300a14b4c0089cf090e54e493a80c301ba0a3405980b70e4e1f6cc0390410cc227e4833865f265625d431789f707a64b544d885c313e5601e31586450cba27e2c02c5510aa6053c0a897733002273cc01c48720fa4af2c00cba922295ffe44397ff113a4c36325852d0d0e054498657ff8cc2222444d978fafa6289cb2bc1632cad5c664f193e3139a44544c456178ef24c7a928c3550e961d3438f87d324a1445688a931ea93319bca4c53e3af1e226a9d7c0c32d1544ae89593e2831b18bc0c6525981324eba869d0d320cd45f6191973e8fc70c9c19189748ea739ecb588eb2844f14d4247866f044e039c0aa93508a67527c8b644d38706511a1d0c165130508c64be80c7110d089e3f1831d062e0c6c33782110a660d3411384d3074225dc4bd85750cde14cc26e84170cc208c44a3917d29a6065c9d985e313160f6420d8753065640349cd9010a2fb1c9cbff87db20ce2f121d0c31b0fc645f44c784d30636089c8be9259065e09c4337848f082e104cb8c861507420f649d8961709a15c66a228226ac2f144407490cca4b319bc299899ea2fb134c1138317063619bc299834d0fc61374259831d06465c648be851129da270420b82310cc23f6417981b7082651141ec925901f64ec2a76c32304e2585ca1b517d81ce04ec0aa917d212253b2b8cc66f0a660c744ae84d30fc60c744a68661091e0c74337971909f61444a1b87e90fa6419c4ad44d3862e257c337853312ea0c6c4b087e3044e2594193866f082e600411884d2b003144433092e912e55c6631c813b0cde105c19791890e7a1fb487986790a221794a7184d2844f089c29a9622844f19bc3f182270a662702113c31b0fc6263c3f189bb12ca1f8c18e894d065612cc10897ff29a616041138511286e1fa43f6872d0ea25c62113c7e3091e19bc073815509aa424432282270bca41c44df57ff86565ff631c871d0e3e41ac3a5867906a65d6e2f282530bf15c66134832b24f24e2c1aa90b9051a58dc04f82410db15b76120817b2eb60732a10c88b246726340b289a889a7123c073815509a52cf64fc89f50c6a362a3f1c3bd0fc5289e19392e88a6714cca10864b02ae1a1a3bac775144d1f8e29a87e30842123c33780e709f2055426c90910dc613549a883772dba193c91997190ba25c640aa84d9029a00bc13084d9063a0c6ca1e907702622cf2b8cc1552122089e2eb82270bf148ce33780e702aa424424786e306364d4426c84f906ee135484e864f2dba0c74a1f8047003201040ee92330bae089cbb852338ba248ca3f1c48f0fc614ccb8c864b02aa13523f1c66f091e12a4bfe85110fc55ff6337848f01ce055483e943c8a4f35ec2939498af5317bcbd4516d864e5ada3f1c5dd063a0c5c18d929f018645b44c2899912ae) (ReplayFast.packedGroup 6 0x315ca268c2e8743177429689a91e3e26e2192c3a10a5a0c5c5cb8b8d064a17042e18bb508262eca5cbd12b074214b418b866f2f9e44845d94325862e14b41d083e1223a2ecc2ee8325172d45469df915922a10c9689584870a5a0e8418b85ab01960c74337866d24e612a41d6839922de57c4b8c83250ad60f64b43516f862e45d431797b91769447689584870b560c5c29683a1044e032c18e866f0cda49cc25483b10aca528cb8c8bb92be24472895c52d062e032c2d583a128fe2e8a890c3170bba51345cb43a18b56032c1d0831712ef51fc4be43a1862e0c6c1d08976a0c715acb8c4ecf890e49ccbb597f506de12a25bfcb750bba2dfa1d0c227062e14b42d580cb063a19bc33683a0974325ec2ee8984874326042438ba10742221c93984a91d9e1f4438f828d04d2257c513d76302be289a767c65d21fe419c317898b12be325c4c34ba1a4a20c84767932b051a18ac31687251742262a767c60504d219744af87d90ca61e842a192a10a221a1c4c54e3d9d9e17f246bc8d70bba236a5d3cb5f171d289e06b84870ca65dacb8c836f0c3a44acbfa48bd83fe485237ac5ef0bed16ae18e852d12aa0c5c4a3831b129212cc10885ab128a0c8c13890671dca4c4c3e887db02ca059c39b875120be5cfc1a9823f301116ae113831d12a614b44aa831b1292194c2d588bd1296289c37a87d90f424a84831895c944f0c742e185c112ae104c4ac48bd8b56194c18e822712a614b44aa831b1292032c33788bd02ee3cb4513894f090e1d0cbb284d707fe50f2513d4e5263d22f62d58227063a254c296895501960b840349717117a253c98f87790f3a602c2a448bd82a65d8a2d5c31d0a5a255418d894902c60594441810105c216ac99a894a8b570c742968955063625240b2888305c219bc1f088bd129e121c93980d72ed612a41b785ab07b122f618e852d12aa0c6c4a4816511060b841138953062e251c065931f0eee1dfc8bd87d9223e256420981d912ae44842e18267233a58bc4ae46f5863a46744ae831d223e56c44ac45218e720e34ac642318a724d72065c5210ca660342968227063a032c1188a270dea22f418e831b1292220c4a7894b12a60594bdb847912ba4f5c83189570b8255da37aca27174e058c37a4ba781960c7429685210ca6089c118916f063625244a5895512a6080c4ae940520c51bd618b82270a420b845d3810101960c74513852d301a0c6c118916f018604bc0328949129e252c4aa8953040611e44ae93d7280a255c32f81b70fa21de4a0083830dea163a5d3d7fb02ae49a2513c0cb044e0c744a9831d0196289c44180cb063a14b4c068a27117a14843298231063625240b2820312ba418cad889590b7a0ef44ab48bd95be38f445e4a27a75e148618e80cb22de2512192d06f004615cc9ab40cb818619bc939831b0196264418d82270196265423c8521046209ac19281970b224ecc2c683831336156c3179332864b0c6c11380cb132a14842ba823104d645bc8c795ed0e3a1c94393899f22f61dfc3ed94010cba0e0c317832513351486065916f0186089c18d8521018e26644ca8961111211e49eb968b13191486c06831b0196264209fc3272341032e33780c3019649cc8b7813f0a425a2c4b3413f827e192c296866f018649cc1188521138e223c0b2880f20c61c7c8c781970b0248e44e4480f8f3a1d2c0b28ba721e1148606380cb046209ac8b780c3101e11e42908a272d162264317865d0fa21de43e394010ab615741c1858b112d289e23c89710c5e19743e887790f8e50042ad855d0706162c4b7480f844e45bc061896b2d16224a290c13f01960f4cbde4325a692593a09fc23104d614b41138211027e0c9440789ed064e18b4be98a2721fe1484af687d10fb61cdc26f875105f205fc8d1823f013e461a192c2270a5a08c409f80cb22de080c4ba83250cba18bc4fb853313e651343f7c5dd138114ce336951d2692158cb0743258462089c296813f040645bc4ba80cb01861f643ed87a10ea25b04296831b2d165caa09fc26b101620344ee89e5064e5f4c51390ff0a3614cc0b387d10fb602a4abe813e819708c413582270fde032c062832525660c9cbe98a2721fe146c299820302ce1f443ed806f027e202cabec7370ea2452c17c976d23454ace4d889e508f24f5c4f992b30b82104c4fb52b3a566197a9ebc5c327ae5412192c22722de0c944b5943b86965dca37ad80124a50c9606580c9018a0c94118826b22de11e4a1d865f28fa1f440cb87370ef250c4a0083830b0a55f41c286f52b165604b27c96f2c5f17cc10096732f011bd632f81970fa2084431787c70ab605fc2c788130d161bd40d2558b8b2227baabec591135550ee8b794052b6226b431785bd0cba26ac3e894450ab61f1aa02c5c30b8256c44b889ef02025114170834b2cbd032e3f7866f018649cc1188227138a268c10189cf01961704ad889ca8407145c51340cb8cbe1f6c3a887d10e6e08c4135947d00660c9408682112ee60c84b5b82f906a602a40be823f01961b243838202a0c7197c3ec87a126ca2e9eb64854297431e84abe47ef8cde030c939852d138e14b44d48227046209ac4ee84850cbe1f443bc940128fa0e0c0cb85850b22279a242c5c30b82279c20989e8864b08c41088ba1090a5edc0b287ef064a0d5483193650e9a))))) (q (q (q (ReplayFast.packedGroup 6 0x2bb45738aeea80b327428b8ca6a79b0f94bf153bfa05640ec1f1904c9c0f01b40398e0689e713cc1be53af93f2278c28f89d8a72f329c6468c79259232c299ac65309ae4ec4996c61f25654c9e31897f6a64314242585317a0ca12ba959d22f2cf93b5680b84b920193ace7598edd06a23b52941d7f509592f8e23e8be2a5031884936c497092a008a7aacf551e8a168478d52518172507a8f8d2810ab14776220922883e707540f951d58d76596c5e551d38ae608242eb4239862e082c11c51cd8292125c06051ada122579a8d0c06f0ecd1c3e0bd870e98833064620838d18b9461e04d91ad244d1f8e8e987e3131545d6337836786ce1d02573caff0a3e2b9a8b7d52f1951309e28b8513184d45662b885732fe944ae9908658a243189c8f8506da0ce41b4a44511d80765dea800c48f09a93e2e80096db1f153a0e6fc8e83042a3a12876d54d22120d32831d06f2cf51eee10a87ba9e3f07b42ff4e3382a61a1a62bc687012d2f2e0148099022a016a59ec07100da38ca3cfc447280e110a386c70d18be1784540470d8bbe1c32296c5df064b177449940f38a5a26fc62b879f13ea0ef44f8852d137e03cc4e6838d167a3e142f6841b064a278cac68738967b0ef44f880f3139a0e3406589d90f3e27d423b831d12b60c5c4c4826b266618dcad889f88f3f0ef44f8852d137e032c4ec80f3139a11dc18e895b062e2624135863b0aba1a743bb944d28aa26ba296c31713120c744ad831b133a17744f8852d2472065c1158b3c8a5b17744f893b3045e4cba192c31713120c6c4ce831d12b60c944fc9781064e5bd2079c0f30a591b5e10485732cb903ce079860b84c2472a2f9d2bd0962495c24680dc8b57524c30d926c8a8b11f428991dc864b0c744ad8317131209ac18d899d0ab658bc2f985d7279a25ca113c27f23a903ce079831b133a27ac18b89890196276413095b10bfe27e422f8637064e4e32079c9f513d60c5c4c4831d12b6032c4ec8227232e1c743c5852d064a278c23e851320b603cc208919f135d14b64df85dd077a27c2192c52d09120c92296d52113e1089e18b8989063a256c06589d90cde030ca8c8226864b17744df823197964982113c9eb13c611f428980f3135e4a0c4f88eb52f1503ce13591dd2216156c2ae87850f0e27c438f879f231e54cc0cb926d137d032e18e83170cde19b410884b30a5a032c11883250b5619844f5898913ea09ac11389cd24e6030c8cb871d0e3e1ca48bd874b0a8a05940b3889b0dae25cc31e832322fa0accb53835301e6072c36c45458186465c38f874b0e4a1e844f5945b25a20d5412989f906421512113c6610196089c4f881b70c152cf62b296d52da2179459e460b8cc2032c113923913e1089e305877f044e198406589e308f21774a8289bf18af51344d7460b844e198406589e308f20c9418b898904d608c44fa83bd13e21574305863d12e615743058635287627e2617c6350a2e19ea616d78d16d5289e2ee8c528daf121c9398a2709511afe87683548cfb0b8c4b545ab81960c6c35f4533820a135a242c55d071a4cca1d0d317263d0c9633080cb063a256a118c0cb044e08c433089e28463032c29683250462441c4f5423181960c9411886610a6627c42ee8f1f137d08c68e0831701960c6c18e86bf064a0e842428989113626bc2d589cd08f21b5c3a5879d0fce19f411889f88cfb145c19391a30cfa537c2a046d78e3e1de48c79505032e4ecc4f845ab8cde19b42438c2d1d9d12160b2848506aa0c8489691c11312589c4fc44858e9e1e8495085430a224d748e089f88743441c4ad432586360c5c18e852d01961afc19283a1090a251c4a28883064605941aa874920d65734ad8895c890b0c6c18b852d01960c941d0866f0d7e19844c48973113609ac191931d2b2e5dd44e643a18c9e43444f543258a5a032c192970113d50c96086831b062e032c35f859309665c044c48973064656c44fc86390dae5732065c31b019616ac19283a1090a30bc20989990b864e5a617d32d13352ece24384a920f25daa250d6170fa112162d580cb064a465c39387db0e3a45ec61783a104d6121487f947f0cbe447c4e785c31396104cb2744858b56032c19291970e4e1f6c1d0852d0942121432f44a18b56032c19291970e4e1f6c38f83a1185e19bc87f93c10cbe447c31585c3094227bc4b889f72a3a3b3c40788988943104cad889f2874316ac19280cb0a5a0c7418d866f0cda0e8425091970e4a1e846178c5717665f3c3a19273241e0e9c2438c97144e03745d6801d02ca5b1c9724c9792ca17744b74bb3890e465c38f874b12c6325c8788bb31115325e32991970e4a1e84190832713621a1c28893c10a8618bca108c971359315e06585ab28fe0c944d18c57077a27222a2c64b0d0e14448e6854498af465c39387db0bba4d644e58f1f136512862d580cb06361284a3f898d132216ac0658325232e1c9c3ed831b063a19bc3368743074e49cc9078c2f176a26642ee935920c62f6a617c26b264d2ed659585dd16412ecebb58ecf09520dbc61683d889a701a4b8b44a1863616ac065866f09425f3c4c644a1a8fe26421d0c5ab01960c948cb87250efe0e8429682270cde26a44ee97cf138e11e426984a0972f0404170928c874314b44f385dd0b560c94065852d232e1c9c3ed93590742) (ReplayFast.packedGroup 6 0xd92a4dc3a700ce10225b9c33f309660b45b982db04ca1f0c3a083650bfe05340a9814f2936597c76381d509f6584c0e184a92fd63a2c46285bd26c5612e13282dcb0931704657516fa2de3252c23c14f0591064e0c985d8b08b12242829843a8de02d427f58418c4e41948d9583fa53a1f9a9d1cc65274560f61038234b077010411e5497aebe525ac11c0db304560e62869703095612a41cc97f4ae07143424590652fea0eb4258569782b213fa2dac5b72d2e16d22d7c5af02125c0abafd75f095560de91f8153184960d63168517217960cea9c83b7208160c689984aeb05f056c09b519584d6065c8ca582d83b219445fa582b8bbe290ac14c2e100d25d8c0a99716b04f02d40a558258a3e4e72c0dd0690fa21de42bf90b6b0330b8403481712e2d4cfe170806930320b64c0d8023019e4cfac11c0d300454f065828c7b12464f045df5821872a5fd2c0fc49b050e4d8ca3f567784fe59dac0ec321293950be19c82db285d606e03482d9303203e4011581983aa06ac0fc42d983720b62c09c5190d4d5a7e28c90baa91b0c5cb4f5411a9125364aea4a4789225042452c62d13fe2294523948d1491604605a80deb00f0cecab5533785da4cdab1dc5e52c7544f6087913caeff17940cb8f5aaedb123cb90575581d626bab8fc46f300d52d628b82692b9a4f24a5a87e6aadb121c284956cacb7058cb70565782ea3092075d64312c603ac4d58979065e30242f296a32ed9491e2ef8a52a42b11e490a4b7386325dfa11fc1752cb503ae1008b3701d6258cb21823f21fe4ba44bc87cf2302429a11fc96304022cdc974851116e62634284823e96e714245b992472921590e10089b081d7258c10080ea984b11bc285855881d72cdc4d88979131a03ac4d146919846145c28f8c24847f4494b2b97d281d709c43199067224a41b4be99313047e1f4422e810f2f6e3714075873722521494b21423f84e2419c892906d2fa64c4c3e887db08ba1cdc3a8975d2c86468c11f8690a9db1444a76535d8a22539a8c0c32f20d645ec8c090f2a66303bcb6151818a224604b9f51ad81de147c866518182765b3a895c509213d1a4604f86909b470cbc138862d20da419ca4a87d10f9e1f6c89287370e521d4422e975d0562468c04f8da297a7142c75b4b5f8bca46b259bcb3716be2c7a5d3c02b23012d7e59b8bd316e52cde5d3832316be2cda76dcedb1bae044c79a4ff1868648f2100ceaf04013f8691e870b0c3205641854201840226ac2ef85dd12625d944d04201935e6044b8f820113563f847ef94b29fc3252c7f089789ee33dc49ae4fe184d617744d096f72242604c4d380cb134a18c4834847d22564cc43e84fdf863e4482721c5df114939060b294948323064445e4e3f88fa5e72216d065095510960a886888847390c2168425084638fa216cfdf085a3902721ce431fe210a47f05749ae923c8a8f6c32302ca47b4baa54b58e3e1604145518d80d607e219ec33d062652d48c65817a82e0a8ac0ac9a921762692c09c5bd2b6226b2100c201302326ac2ef8931214317bc91d820b0c3a185485081590d055c7eb8f89ab0bbe5c6449848ef983623bca7f8abaaa3b18a4a8e580f841622f2c06d4ff1295602e2ee88eeb01309d417492c084030804b8f96f78bde106cb7b4fab8bde106c0c98faaae3f26ac2ee89a0acf717bc38586830c2e055c27d4a4d8bc22932294c5ef0a5259ec385861702ae5c7ac00c5dd178d08067578200aff7177c4ff57f783fe5b42bf1c61d04ee5f3e10796d0aecb098c2f7977b0bfa427c21983432eca1752100c9a304025e064d5976d8bbe24c2609c5850afe51f2100c979040226acb8c89a70bde5dec60982610bfa10ccbb64c138ce2032c4d7847912962694135863120d21f443bc8c130f8d5dee2f7860d2de35bc491e57199d6e4ed62f79775086617da90ad641182715e4a004a4582ca117c87a419183260df40c842019d5e080245ed2152ce65b42100d719181e304c5c396db1836305c23c8c19276a2ccc326862f0aba17bc2ef8a4504021a0c1908511117a09ac7688aba917b1ecc1e58739082222f417c53b58c5e157413893b4ae331774b8c57758bde5db63ee85d502be5d9630a923cae331784526970184c25b4ab7ac64d04025bc60af8682adb75ef485596e4ad97159420d85db041a5b2cb35926cad97051cb9056c982be4982a96c20b2a5a1c0ab63c0872676010c2c856c1850603ec8e655cf85d24262849d093218130d660f95cf18695ade93696f100455a2e8188620ad0f033caeb567b8a521a0ab39c571083d59762f7928aacb70bb41b250f5a1ea1522b27c3992d65479688980dd23ca0382b17c1bf04794f0606393c0ac2f044c7aa560f8c3e5072af3c5030ce14a662829298ab1b434430b941cab17137420f558184d218e419594890fce1fa48c1871f0e5a4664159557d82ca151a009c45b002553a613494e8aaef5b2c76b555b8c3e0a7aa97c5090aa154869d0861b24c13b5676a8edaaa3b0c5483955058a1249faa72c20d061d0c1e31083070321537e0c885da97332e642f08a2e945328a42f08b86a94709c41358a94a7c30eac28693e0a8cb03bc8ad545b8c4a556ca32543b82b203025cbc27f172d507e2b481830b194d6e0af935b0699501e4ee89d3279f147c4f64aeda79e2b841c48ad295cf)) (q (ReplayFast.packedGroup 6 0x1f4494d8c64817b018c0ed80bd2a9626b460a89b0aa97548c16b8273037641fc2c682a10ace608cb4749ad80c626b40ed80bd1822548caa596852cce599483280232cee26a4a1089a50a326052b42c88b301a268ab34d2770ada135c2c5836f2419552e03189ad03b602f460881772a461704b3496672cca4194011967707b65cc47968f432a960fb46cb56778ca65a12b34c17701c22314b988e7698230994b0f49ad80c6548c17089ad2cce599483297f520de008c07c8c11018130562e089f6982305340994a53926217844d049ad80c6076c05e89ad138227dc2f085c1077a294a4d6c06303b602f4b3b82e12cd226b4b5e801b0ace162ca2292a906de021c7f98fe91c8a165c21586a71822146460a56bd8aca4832b3bc0630b820b84b3496770036159ca2292a9010e3fcc722842b137959de1ed8fe907ca0fb47f18dcd00ca0ed2b34d27705c20404b2a856d2cd20dbc2c5567184e60dd2b34d277241a597c19092e90a220f64947520d8b1648342c65571836231aaa95c0b301ba011c6355505aa863022635c5910b1a0ec492940bd83b6018c3128c6b2562548cb35950502ee4cd413f952b2d9a2264aa593a7017a0b14c02554b83de48e2a95c1db00c6548cb35933518d64ac4a8281772a5602cc9e0889925d6512aa95c06318d6076c958950502ee4f040dd80e111324bac6b948999116170444c5505aa460b6c132913b0bfe1594b7196fb029a5322a65c62524a636d42c5544b9b9a3a2c08a8f2ca5630eac9589492a66b008c92992e78736162a635c06325ce0e6c1d7906f2a460b8401180f9278231ac09a813303c605346f080c098d74f0463581ed0bfe018c97383af0736548c01180f905c24f0463581e3059206dc21883452c4931ae03192e7075e0e6ca91802301f20b8409b8c6b0bfe4ae60a8966098d7018c9e08c6b25720b8497383af0736548c01180f9026e076caef906f06ea50fc92880c3032e32cc21881532456512c99a89b0a89732ccb4093e1a8d62b9a9e0d23900c54cfe0a88136a66b43fc3e887790706117c218922b0a76128c6329681217a26a2973c0630b22162c30e86152ae20b84929967701f2078c09b815105994ae6b3383ab27c2162c2b497f498d7018c0ed81010c4a15b42c5839b075e548c1ec93348adb159cbc741db80c619449a493b30ac6012c2b681db00c658a42b685af00c515b603193492766012c2b186250ada4d249d9804b073641bc02585630c4a06b495941dbacce555c0ed98408b5f4d242b1839b2cd115b62b69667090e46ca2b6c3b524ee5b9c2d7856c921b31ac57594ff1219305e326834b0a621a1a526ca4d182d364eb8b8a7e992b54bc0a9950495072a0c2f08c6080c7364c0318c952a0660dc8a9c9bb187f178449e4a6394c6178461f5141947a17845ec50e1912e255ca7f89c89e7711c487091f324ad364e0318c952a0660dc2964c95992a364c2e089aa9b2760b464a89ee979b300c2e08bcc992b170cc1685bd00c660dc2ee8c1898eb170ca254b7388da14348cf839f289a1306006954b0895018e031809d8bde5bd2031c063013a279a196d29f3042547a04ec06313e64f04260981b00c60274153862f0cba1f643d0832d02ca4a144ea432d865a242a04ec09d09824f04c0d862f0b82018c4d5920f0cba1f643d08bad02ca532c8d8487d84c25022260d82d10fa027413d92e72782606c03182a7021a2754196c5190c5e41a4a4e98130f9e5af419685e70b2e43243c184c1090220548a9487da7820274c0d85c100c621f44ab933f135521f6be98984813b018c04e89e681ef178462a409d813a018c4f9409d80c602744e4981b00c603dc4ea42558bc2312a07bc51908ee6134c09409d80c6095413d809d195231d479d891701ee2be416b90992a9a0c540dc81ab0186364c95c8b73192903dea7f8c74813b018c4f993c110fa0954c0d862f00c654ac4e4827b09660a9cb3881650cba1f443ec87790dba1e842a4895705ae553418a80c31b26045c08e84a3014a03dc8a0809cace309ec45f82d721320c543c781b90356364c5b98912aa57607c4e453c180c660a25b9c01f068a5eca43ecf3b04a91af681892b284ab018c4f3981b0c5e17040318b732ce2613c4918c0710fe21f49e081652a563b4432e91b115061f642f0825704aa1e842a484510d79613ec1488972f6e2612be9d0ff0fb61d443e88737064e57b4be991a32412059c84a582996e62662b38d81b0b82018cb3889aaa5cf189cc1497632ed64b9c1ec581b80c660b44f757178bc23172031d82d0b7a27dc2de982d00c627a2b4fc00d0811018e031984f0b7a60b4b8b981b1132614c0b2969f13ad614e90798518bba26f2c0dc89930a253fc4e54063b09e16f4c1698531e76018c648981b18fa61542ee8c628a0349b42804063b05a16f403189e8b0ab11b41cf925680c7613cc299717305a3cec03482e10b8616f44eb8519021a205c83498131b9a4ba43ec96bd04a2013c03187a10d52114c3b34f3b85c2194c79d4a3f8bbe28fac29c5bd305a27dcc279671305a16f4b8b90ff0f9e41ac4f489d72bd6261a99fc0d9267e0e549bb585192b23b442ef893eae2f2dcc2de982d133559c603482e12e2e05440a99670b09f60b42de85c3135961362cb8782ab77094c8e74b7396e60ce618983392b755fae16d826502e6) (q (ReplayFast.packedGroup 6 0x4b7604d92dcae9f18fcba7468d87da1a32a09c019282552b628394ac9b77027c6dd4f5780323d5ac06c999112e05944f3580592da05944425443a8862552bf5c6270a124912be9c04924215efe03e8f62af6f0e24ac2940118fd5e6e02483ba91ef0e341c588f6ad7b5af495e574d82223bb2b8bc1b900920a925f1d8232b6e0a925f0cbe317c159f617496112cf95af61d3839530464194a0e5671836e097c0fe41d783ae59c2b5bcbf3221a2f9ab43d31f18fd59f6b83801d2bad579603492572bca0eeab3cc2e9062a5a1caa65671840e0652367c27105fd05d60ba86cea66f0c6c12f9336acdf18c43198b50acd3248c467832b11d1564e1ef9592aca30e942c8562984825c4aa50c34d02ee05828f3c4ab2e9a5fd28b7d4a122dd14e629c91e6abbb16f45825571956a16f455b55518bba2d1aaa7d18f29a62c5aaa5c4032a9d26b676289ac8eb302b43ac44db84c20c7426d818eaa5746ac0fb44dba0ba06cc26d4501828e1402a88c14709fd52fe18d94bf2e4d28c69b18e8a85070a0c249810502860302368c6d11461532e07f919fac8a1362643c1ed081d2d4e3178b529903320428b8c86992b11c464a44c188da483c286839f0982467a8e6c283239952e603482ed292309940185433874e0e54b0853e18c9e0f4c9e5c4872bc52e7e5ef8323173d4f0630f95e2a747057c0ad84d8858f05cc163533f84ee605a95cc313300d48362889386a1cf177c495507f863a063c0d9826120ba08f40fb81f505d24de25a9c6310c662d4a7f3d35f12593ec62f293e49e0f611494f4e9b873a09dcc114e6d8a5e55b26e4d37903ed36d66e48dcb07da3f9a6d9c4870a1a593c659d7f524e531ae5958b6116da233cbdb8b16988b03dc53c4c0f843a52a25d4cae329522d3258dd26d028a48aa486c3132f351bb640a88130dd923be83387db0ea241b422e949122e65752452d5b71bb922669dd8b6c80c70274031475d82a60d9226dd4b903ed0d2e1a58db287ab57cc06f43739f622c6c7d4435b892659da1acd26d09f10b3e32986250aca48e490b8eeb288a548c09796df1b6a0dcc13d94de826b06b4011412faa4606f401140eda0ca04ba05ec3590ce1018e03196ff00c602f407691cf1ec2571c09a82cf2fa248e40f581df02063784164815701c20302167d8191e7504d67b08651276607640f582ce81db018c1de80ec825f5fd4a0e40ed81da018c05e812f09b6552c28481352cce548c01185ff14ce189491c81030ce20f54b3c42c78a56155209ac017076204d4635412f80c603b4b3380bd0a121894237952314ce5994aa5906520de008c1ad812f196648e40cb8671063e040c1a2814301821d7406196790bf217942e897bf058e51acb2842c7858e1704a3586a715d6147c57942c7a8d60b1a3aed50f063e4afa1eac345063d0d6e312856323650b1e4ff85e1157504d6b3386250b16186c30a9830825f599c284848724ea54e45d996772ae20372076c063077a018c05e813509b6552c9e080ed0bfe077c0f681eb242e594ca4c834517520b22076c063017a04d426d93c1037a552ca9182a706b617e42f283d507ba159490b9653255242d4a4c827b068a532c09782e103de0b1444c93a70a9a153cb5b80ed2ca227dca7f951081db195c44c86a701da170445285e111de303a076c8c5121a39b474d8ea101da1d72097c12f01fa0b1caee412f8592078c097968911310d6e03181bd2a96077c0f681eb188a162ca4c8ba9025e0b2444c815106b5311630e861524a60b3e08182ce87ab04241ea4ba9829e03f4a25889894cf0cfcbf544dbaa4618948e5850b2cd6099499a92390ce206ec0f5831f02060d14b3041358ca24d242b181d92c520e6c09a9556825f05c409743d58ca611bcb344135af0e158c2379277241a0f5426d40bd826a02f40318f61002e548c83283a514ce03e483f952b0959299e09a80bd00c6571c7b0801f2aa20e9400b952320ca496c30a85912cfe439c0edc15f09a904d603183bd00c65bfc09a8f07305a02f40318f61256e4e8cae381db02063d820edccb301c22ea432e87cf20d61f443bc801f239a439c1c1971703b6299c2f08c4483b71de40ed85e50aca107c2ea50e78b224d4c0f792b8975332cc00b808721ce03a432e87d90dba4cfc44e972b139e2ea408b533fa52a4cfa873c0e1196605dc90b8383267e439c44e972b274e39dc20281ef286607c46cf858d0b9e3d7a99fd239032e5af4b4795ed12f94ae62c5859126a61854b374f07817a018c7b08eeb803e005ca9186250aca59f209ac0bd00c601a4170813504c206dc0fe4135817a01a4c1680631ec2005ca9195c70c4a15949599799305a018c05e95c71ec2005c31295230aca4acc6599217267e59c4170806901f2043495b82a7026a030c05a95f3026e4ae40a98151242e0e0c0cb8017010e5f4cb5f93e11cc637ac77593cb1e0d5f4e0cb820f2c8e51acb5e8a02a67f018c05e82e100d23d8407c858d267e597a9d1cf612b8e0b6c1329239067e462cc2583652e1a053c0a68ec70181076e0ed93a308ee50044e85341a6820b46929858a800b096c00282d10e2d5c5ea0084a3216e030c8e689d0ad7b19743e887790e3e305485b86092d095a3e56585e114055a16145929b959a17845024135880a04e40a78134982b449c24e49ad920e3fe20edd0ff0d4e) (ReplayFast.packedGroup 6 0x23c613094ba8cc70a7413b861f04f25af484c82e704f20a7430f861d0c3209dc15280db0c5260c433186e3ae2e537a331d71b2a3e609ca504279a00a09e21f1cc4f16760cac5ea427984f209d4aa68dcb213206e40dd92c107c6198c06f8c33272602d4185964502a21b8c76283d7210e3f744784279ad3a0b9c6b982a5053e06e4b0881ab0cc60d3413c9689212109e614f82792422042a6b9c6631ae606ecbe985909ae7198c61993930cd20f8c3148d7321063f8a371c6290dc53f8e173834d1fc63b14848c0971fb11b8e371909109b2575c9e883d89fc7198ca0b90890526617a6f2d0071bae0fcc80c4d739bd25d52611c50b255526b6b07829e8cc70f8c28486290ce10f8e1f190052d390f8e33483e30cc606e46118d73053e037c05c80b52e42007c84481bb0356379417381771fc614ec97589ac9fc706e46b9829f037606ac3148a4727460c2cbaa83d921d935ce13a961120ea6162611c6690cc606e40dd81ab07c6379417381771fc653446b98c2328423cb2611c47325d6308a876d6951fb93a56b26856b1f0a17b4b254d7382ee007c2b880df2a9a43b4b098d73083a3a52a68c663037606e41f181ab1bca18a4908961100460a7c52380b527460c2ca689754a7470f649d154d1ad2a4f061ec93bca423007c2b880df053e553430c961306ee4f027f1c6292112478430f86190c3a09d4b08810b30ba4f026b9d0051ae50f8e80283e28ccb23a44908923167e233a1f1c6690cc606e40d58fe3224215c4832862907c609d431086650caa3a6e7c285ed06ee11cca684665a24219921f1c663035606e47f1801f20ca0b9c0bb921107c6042c74d466585ce09d46e5817708e619941b78ec525e2222a47dc5dd11f52396472851711cd1996b228dcb09b10f8e3328663035606e47f1857103760b9cbaa96132e2e10641bb847307c5484600f8505083a51ba74dc34d1d8a3a5604b8e9a9b9705540ad830a87c70d343f183e28cc70b9c0bb8629054a0a7484c861f0c32187413b834d1b964844be9803b0b22537c33197551d2a5c6c8d78ec5012e401c6eb83e720193a56af18e95041e5932c2fc20f2c9a61160ee81f89d3714ec48390169b970a741528dcb1d3616426e5c29d054a02dc84c8277304661140a5861d0c32187c173862929be10646e5971b294314eca504dcb8c520a7430f861d0c324264a6f90ab0cca5d5414e82770c52187c30e86192132537cb8b8dcb08e6371ac2ec37729bd611620e9844b0b318746559610b08f09d41858155029a04da8d3d1a7193d324629d8c90ae9b611c1b24cab8832176a650c395079e102a62dc5dd18b532466518ff89903320465085131921326e6408caa8f1f1e3c64d5271aad21972840c3d106f657f2651cc672102328c2898c9294eb29d42ef8c9ca28b3e847dd8eed1e12451480c500baad2196a802d2eb00d600ec152500387160e3452a4319883e537a173c2e7063249c413283669d2b484400d83d89cdf61647304dd19d4e5d346f640078152001a6c2c36f21391d4e3a98115022639ba1f8d0a523fe37a2001cfcf1e123eec80c80031cc90f8e6c283e307ce0fc48054d85a00a37441f59002948f15ac9e88a470045245648a8d851d29616e44a889b112660d444e4db79b4a370c1098db6ad63007c1dc53a99b7e3f2c1f58fc69bd34ea46f483ef07e237b26f4cde907e6413201ac03511393606b588d809c13406470491b89bab0cbc13891ac87c7374c1f18dd4ae2f5c5c1b88fe2b0b30fac72a47599ff23b5c7f48ffd1fe61d6477f585784021a4429d90509fc758447f1555baab612b27f7c50d08913e3620c967c9f0f14ecc2b4de587720dc400f85710bb6083c06f954c9b5f36bc2cc859b1fdd36be7c385971f1936a66f28da90b2e36ba3acc5a10eb129462f08a50b0af1a447fc5853a062175ac05cf4f1bda044c77653a9a056409c1fa8dde87ab01241ea539380920ee2478d80b11e137962cc8de4a37f026c12e91bf00b53fde1ee83809867007c00d80de984f48441524c2387ae01ea348c6911846309c6194dcf8052009c6fc4dcba5d601ac06d82a49b6b36d46e74dc7a726371c9d48dca9b9f373c7fb83eb1fd93f8ec11829e9fbb614c7f14dc79fba0f8c6e35089853a0a7c0239088b0a737341f38fe8afa75f4c1525599ab320472929d25320de4d5a3d6c7ad0cb55a36237968cb09f11bc8f8583d84022b222dac64d03b217c42da525788e2495a90ac77924295c2624396b2a10f44c484355cf8376573a5f7c47d29e903b6b3380ec97c32fbc5f0437586ea06ecb844e9780d23a5aab9d1130479081e140820708cd4c360108261261a0c5cc1e545f8a063ada471d45f2ae6238a50eca19263e2872c26c1771e9d612e0b194e6b06318649e083cf2c2127f62ef89fcb0534d8c871582187ce373aa75d4eb129551e60dd9478b03f3a9c6f681151e9d286e2ef8a1ab03760347965819ae5a274ac02d80512c1605e18e92beb02b0f6c1bc84a8acf309d4b3c42c78a060b1a2b6c5630ad9149e2818526aff318dcbfc4f5783063d5a843c46f210d54b618b952cab8714bc5f644178a0e105a61bc201186d4b9e2b392e69c0f01bc70347698916570a1e6c45b07991b0602a86c08d2702bc349407980a601e2226c44d0ed1604e1788132a6db007c9b656758c8a59d2b6cc5072db1)))) (q (q (ReplayFast.packedGroup 6 0x4ab41ec8b1180421262585c1450181296e0f6961e80170b9c0058315063a2c2c52d81bb0b1a18741504b0b80160a6c91c800b063a0b9c18a8a5a950b548c035984494c730cc9c94a5b869a28447ec4a55807e01aa526ca4d065e0cac5ba4a4d961a0c9c59049ad88362c6a48dd26d09f523361e784d886f70dec2ea478f8b32165c7c747658ae20f4e83a8caa86f32ee4600832316cd021e0438a84854b18e433c97a10fd1021e592832f16222de202ec8e7123a2334836891a80170174043951d00ba002cb3c8087281a017413a964500ba002cb3c82a506f226b40438d7d05ce002c02e9809135a021cb3c82a506de18a413a954d244616b489884450bea117c2f2862b077e030cae790df271e11b401880571ff20f4c85345b9987230ec2de8c3687a71d944e68677071a501465842a580ba0a94a8e8086854b26b4043805d001659e4010954d2132573c86f980904ea0a94526964522621404a0683d300d207b40f1938f0bca15c400f82750c5216e430b90828b73553406182750c5218842dc84751ff21a446518a5b2ad217043c78fcf1cca087c53b478f8d223194633878f14a9296e6408c9a94ab196489787d1187a3192526c00b00ba09d4a65478f98ea17042e1878e8cef2734251877720d619dc5f18cb08cef19e433b953d2bee145ca448b64935b021c00582a51f19021e005805d010e01a41e94087810e002c02e98092cf2573c13a82e70c5226b41bd8377244619a45268f850ca9293631583bf0c9e133c0b895c3026e117c02b85d50bca2394334870d0ecb1d94523c5c10b862f34657906d16d11d961fd87650cb126b6005805d2b9e437c84c9679003e5534c048275054a19a452389ad03da047c8cf954d018609d431485f9149a11d48414a4d91e2127c3bf87d924e21c32523d0990bda16dc3acc1df0bf1021e005938f00160174b3c82750c52021c3ac83cf06f242023acc087001601a402e967904ea18a4205837122fe3e143ac865491674c7c8868a73188d021e005805d2b9e437cc0482a5010e22cc52392ad08e623941d988f10e1a39447fd852d0b823172523c05d0016573c86f83b3301211cc47288a7914e4efa4d6c05d0016573c86f83b3301223f69de88e491e3298c2ee85df14a92396a598a4c9167426474d9678914f4f3481383e9203d0e0620e83808eb30f3ca6543d3b08e0c3e0a8982e80bb017400583d31d2e0a947c68f8520fd09e613c830f18f10f4e02e81b311e10eee5d28be72faa2d2202ec66907760174314907300160a9402e83d30eb2229c23895e51e75229e173834d114e1dd47ec48a785ce5d54005805d07a60ecc1a68a110bbe400c7ea475980ba1b8e74a86638bda5c1224cc5712c25100e5858b77064e0cac58743d381b226b2152c1b925ed088630a961280bb08840dc81ab001601747c682a52c250c66508901880bb08840dc81ab00ba002c15281b9035618a4b09967d083a143c33842a58ae25c1a110c29d04ee187430c861f00160a9406a80cf04410c3e1c4838d18bd09e61c5838d18850886173858d069a584c13c9631010e28447b78e4b200e0884217858514b509e63148f8d29bd017600580d92e2a06ac14f861d0c32187c31486e32ab5002e13c800b00ba0c6413a92c1213206e4aa68c3301be06ec238951d061e5e1c8ec9592863309e402e86692a060c641ddc1bb2c290c66005827900ba11c431486712f0e17fc8398503061e195418c81ed2f310c6631482a5053a30cc24c861d06310c3e18781b9035611c431492110bfe41cc1dd8c86861f11c4be98d9d184d017633483d3037206ec0d981ab00160b9c314805d04ea553406180df3022591405c830b061e100c0bb86631ff631bcc0d4733aad20c843998759301a46c4474475986423f8c453846d2d9223942ef8b3f113d100e1908a471ff2241cb6484031fc6249a201c4030a5a23f2201c8a9115a4b24455430f80ba09d400583d303725534c08830f05ce59146e582f504f206ac0bb86291166077476281ed02ee3b14c088c33080619541ef911d0b9e174c3ac8f88880705dc76284d9080617fa637c1770b7a5cc47964be38bbe2a1a51fd5690b7a19743ed875106a628fa459c5ed1d8a07b4aa585fa80bb0b9c02e834d21211cce802889a80bb0f4c0d982e7069a09e40dd800b037205dc508805d03da078c39988b2852711b4386405d80ba42241498c6e916755dcb0189608e6742248f0983102150f4e0058279054a0a7499f97d307a6309a204c5811ed10f4e033861d26160b9c84c834d02ee07f40fc81dd07a65c6c76280971ede401c79a90190b0660321e9c3d3296217d420446639242177c459400b84f2198c0d581b900164194b5e400b8cc606e40d582790c5219a439981ed21da0a7c069800b1b9641942fc85ff2c8a100c26c9082801709e433182e7035606e4334873303da43b414f8d730cc609e40d581b90cd21ccc0f690ed053e034c5f1848727c20b9c1a681e303da19a40bb81bb072a0f3ca8f84072bc6609c2fc800b0c2a520c2e891449f673ecc7e182151c9d4516b01957723ae4512876c2932ab610142ff47338e660a7c314982320ca0e5465090810815420e81885ed2bf940169748fe391da5cac77288d29ae7034c085834d02ee608c1ca951f0a76609c0b04733852650ccaad466384f20a7430f87330cc6) (ReplayFast.packedGroup 6 0xd543a587490e9e1cdc83587a12eba0bf4af592a116ba2d5409d976c8fe730145978c0d170618e4bae873d0fda573433d867917f214442f295210bba2f72399c283031e07fc0d9831d00160bac173805d05d21ccc45987f3119a235eaa88b6c919b3b94bea816511b91fce10892e9181243fc28d87d10fb61cdc3a8835506a605940b3824504b61c4c46b977d05fa1fcc8d048b3914a301c2ee8bde914b43fc3e88737176a5d745bf48a18bba2dd2399c1ff069a05dc39988a12e564d947728f0b0b022db2450d2e9181243fc28885e50fb654843a8835502ca14fcc2d47338e6630dc5c28b3121a60be2399d2e9181243fc28885170bca1f44a90873716f65d74593437986f229bc45046ef92422dac5de91ed191919de2f6856b2afd19962ee85df14b10a4e0ff813b2c350a0e00582eb05ce017417482830e1a284414945b7a1fe302a149c52d301a0a4a18cd5291e0d0a4e6358ee522810a0e00582eb050627c400582eb0a010a0e173805d0506002c1748293142211b4ab4834d02ee16dc32e87db0bbe1d4418c8c0925d217942fd8253147e0d4c79b90150a7e28ea2dbd80d18d63b944cc442f933a109e0b289ea85270b9c02e800b05d65d5414989f105d20a0c1a68a5d02ee3cd480c85bf2e610c66b95835530550a4e02e82e700160bacbaa82e90526170c173805d069a0c62149c177069a60343ba8f34850701742f694e31d2901765f196ff085e09d418a83090b9e017414185b700160bac213870c85070c5413a8309041a0a4c00582eb0c5223346ee81b903de4194310865519420a0c45245b78b6e109c00582e7062a017495f829305d205dc21785e511ca291c7a7972b181217742ef88fd0656285a2dbc42705ce002c174831500ba4afc0bb842f0bca0a4cc0688e5148e3d3a213c315224201762db852d084e377402e800b03d6473c0f782e7062a09d41748dcb187916de005805d084e37740f591e28a03177c4a0442780ba002c1748c33084e54748e7847103e25e6c207444594e63142213c00b05d6109c386800b05d6109c17380c300ba10bc18a82750612173c2e885e505d218a4236913121ba11141c183d50c5619da213c2e700160ba414c805d085e0a4c13a8315084e55a406183090ba2083482e85e51472094c0fb806730220c2cb228501064230245c08be6884f002c173805d085e0c5413a829305d211b42ff956901860c242e88253226211141c180490e666044931405d80160bac21782e7062a09d418485d10bca0a4c6e5862900ba14f4a8e85b71bba07bc0f594db2f961c341d993a711ca291c753902b20923d3c73284270ddd16de02e951d00160bac386800b05d20b9c18a82751b9618a402e9645052610bc61983d901865474af385e511ca291c26c88b280bb0a4c173831504ea10bc184905d0bca002c1748dcb05d605dc2db8ddd03de06e40f593a7113605dc9d3805d2ad219743e787d920d61e843328e430b8601fc7d08ded1e9e3f3c8dc82411b9e46fca44972a8ccb603492786648b6f002c17582e905ce10bc18a827506121744149905d0532298c2db870d1472094cbf281f68b6f5f940fb85f522621112217d6ff0b6e0a4c173800b05d20bacb82842f03d617ec22f846d0e1a55a432e87d90f4214b4c06854913cd30f60bb93a7112d10be00585b71bba233421781f10bf12336149800b062a09d46e582eb119928e6ab48a390cba1f6c3a88b810bba177c47e95d5142d28e6c0691b1133123f62ee85df14691cce32e87d10fb61de43a884a306a653ca217cddd00160ba461985b729c65e6c2db970505ce002c17582e9062a09d41498ddd267e07740fb82532262538c6198dcb0c524d4c33896450a1e40042478eab0c561c340bb842f0e6623f479e8ddf02263b7a47ec1770e6641542c1980a885f05dcc0691b11e7a38542178bd88b6f5bfc0058a3905260ba418a85b72a3a4afc2fc83b303d6377461983d911f928e60f797e51bb916de173800b05d20c5413a8dcb05d616dc14c81eb187a05dc6e593a7147130f60dc91cd2b6e40c470e4a398bf6117cc2d45b7862a37742db934501b6614c818820d0baa608c1bb940d08e6429447245b79bba002c1498275062a0ba45318c33187a0f6c9de913111ca4d2cc2b853b13561a442db48b3aad2196c3e88779116623c251bc5df147228da61ecdcb18665e3c2ea92ad233d16de2c08f7c87a311b41cf96fc8527002c2f68c470b6e0f441758f212dfe0a4c2fb4b79987a30122dbc1eb0bf10f462f68c47001659341068ddd18ca2de4c1183d10b6e07a42054c659bba0b9c2f68c472e0a002c17481770ad655fc9938f211f0a5bfc18a82751b963194b958f111d6253f463391b104a6086c2fd97571c29319e2ef8c0698cb15ac2f68c472afe4c9c00582e72e0a0ba432e87db0ea231942fc82532baa60148d84c658ad617b4623957f264e0b9c32e87d10ef237740618f212dfe5adc2f694e30a5931760b290f4988f002c2f68f850ad6533cb1f4c3d8bbe290261bcb8504e22cc2613c5110bca54825f3cc9f225231ea5f1c2752441233613a83150c52034c06d90312c8a0c241069065304618844668654979b01240208ec886135ed41844ba58806021c3518a5c96f30e54c114b779bb6044c76e4b3fa35e48923a9c7531b0235da452d82311492c967378d709637)) (q (ReplayFast.packedGroup 6 0x3b4400581910c5206cc06a81ab03720a6c83982a1019e0f4a150d6d9192103560d980d30016063c02e8ed104e60b5c0c88629243a48e43378375019e035415083d3206200840ea81950d7a11b423793930a76328c81489f10b0a3df21bac0d32472063c02e921d0cde06cc76882d700160644b6c8c912c02298c84341b38016063c02e82d71da2064493781ab03720f4cc1b89ad1921036e1e188f281a7063c02e8ed10016130416b81b301a6036c06c83d3035623320d9c18f00ba0b5c93781ab037221e20c7c00b0bb2063c0d9831d25820984388861d0dde08f20c7c09d031d0d2e326834a831f12640c741bb8bde538a0c7c1bb03220dd40c741bb85ce06442ec81bb0a0260dc0054a2d8a1647c20ddc00b037651e4b358a848bb3002c16b85d9289a41fa2ecc24f032248e40c745018a0217624c3c5ef249107de52a81f689b71e1425f42eb83c60b22005c2eb09b6002c88382eb09b6002c7688986943b14248f8427984f230d246ec41f2c25136e17584db11ba4b0226dd595130d0e061c08022876f186c2b883b7095d0bae26d82ea94230824bd644db85ae136a175c2eb130f0644b7f870c8bb3176460246ef8bde44542fe45d98dde329a151c5d72ce617620c8c2a303223b44b8c805c924f008c96980b309a90a8e0c8831d03660a8c130957291fb5ebc0208f6c85470644768805d063a06cc15188dd8c320a0a110ce151c7635c47148dfd27ba392a0c8d6ff03220884452d5b1305a002a43bc46d0f3d037e0dc81ab114a0a6c43b80de914b18a40dc827303564acc30d88a516364d1c0ae93b0914b11b40dc81ab04e617fc0ef83d30206378445282c891af17d42ea4877a21218a413992b30ae221da43cd06510f10b661398ef302020b640678493114b055c0604381a4da0e02292c3451d550f561399099243a49bc3149417041e235c29294170ca619bc45285cd25660f54a8d48d78bae17dc2368b1b02124ec2466c1d52319088611081911167018c7fd48a58cde44c4223452588da5a5429247f397022a0a35ec66f0bee17443cf43d3a0620f4c01142d985b209cc3148ef903aa1af2292c5f503f90a8681887f30c2e610c20e802303aa0a7c07e82c8853f055c0af84fa853b008c20e95da850717bcb7842778bbe24ca110c28300ba229413b805d0bde064431490992fc60a8414e866f0442036c06998532062062c2ea88b30a4a538c8c64221a82e17bc459822129c65a54c22427780ba064424c827721be036496697e32dde0a7a24cc53900b909de13b8283114a0172110c7350442185424c85252da122962f792ed07775b4430a96f084431cd420f822084ef017417385ef0322195c84c88a50032007401082770ae6614caeb82a10baa07fc33780c31166107ca7197550776170c2e096d31776300cbe18b6887772d4c32c87d10ef223341dd910d2d0d23362ef8a37143a5f5449a9309145922ce29b967a914b426402e85ef114a0a8406a80cf30a641d401148a58c3a5f3a43cd6ef221121de00b80b9020e59dc972884b82be4a323f9d2810e9f075464142e982ca24ea14bc55d0b490a4e8be829320bd064616b819105060ba416b805d0bde18a439991210a1a0a5c25586172de11cce2f787350b6f1854b6885d50a4b083c010841e85d35aa414b929e83230b9c16b805d05d218a4141824f2b6216dc399819116a614b40bb980d13323c448d8821d0a4a22ba0c8c5ef0c965ea40c847498bba28aa39ac5ef03211cce2db82e705ae017414182e90e6660344cc8985292a25ba399c7330bbe24b2399cfab2b6214e45a985df126a177c495865d0bbe1b8e3e89215127114e62f785388b6f0b5c02e95b10bde195c141852922c64924b8297550a5a26ec5a9865d0fa223c43bc97b68a4b28bc53c8e4114410a0e18a805d06923f82127c1eb2da502c618a912080bb5bfc17380b100ba1f8a058c24f00160bac31480b105060c7483984dfaf1627c2141c00b01620bac0c7c9410bbe27c2058c283049e0174058818f17a607fc26f88d72faa262a26fcc97293e5d745d040b1816227cc17ec5df128502c605890e712dd02c600582e900ba093c14186e305fa55a429e862904e214845e1949f1b8a5cfc8a98da326b216f42ae87d126464f24b2084df08ba02c42924521ae3e41ca17ec95f130a3b940b189870b7a4f2428894e70bba25ea141c24f00ba002c17582e7050630145978b8304e20bf40c7945f302e540c0ff8bf917d65d5429082f885fb0a0c173800b05d62de2141c2e7133e0b9c127805d0506063c5e981ff11490a0e17389990bbe24ba127c2e700ba1f8c141818f03fe084400582eb05ce017439982fd195a2edc5b2887717fe21e431c905f21f61ce439e87370e5a1fb43a596a721e652241aa824f08ba45ca17ec7330506063c0ff800b05ce017417485b705fa2ee4bea8b6685fb0b9c00582e900ba0a0c0c781ff0e6616dc10892e9181243fc22e87d10fb61cdc3a8835506a6027c122825b0e261cd4bea82fd1096468239acb1510b2216c47745b797f630045be8b2911ce18b46e282712eba2fc439c873d0fa61cb43f6935905660ac485f86790b6e03a40e3851116bd1cce00582eb00ba1ccc141818f03fe0b9c17487f30e922f144938b7102ca1cd482f47498e92262444d816506aa1d2c39b975d18591d264c4889b02ca) (q (ReplayFast.packedGroup 6 0xea413d8347246e2e021d4c7ef15aa177406f80e50bbe018c4c789b9138225ec4a6864d04d617bc91e865f28fa1a0c19087d10fb2066c28893ff0e6e1e842a083a924112e0e13d8b8295ab177406f87ef15a92e0e7b69237045250225c0cd890fe52b5660b89c08fdf177406f80630c5a177c3f7827b15a92d0e91b911128112b56072898f126648dca04832104a6445a3f7c0df00c6177c2ee80e5233a1f6c3a887d10e3e263c4bd894d2346589ca42918f013e423a36cc56b23650c960ff8e8681bf037c2ee83250b7a1b644e095b113791b662e185bd01ca002c91c865712ca1b6419587ef04d2177c499826110fa5d5459781c7217228c6395871f0b02534a3f7cad115aa2aeca4e867715991b662e185bd17ae2f6c5e385df0cee24cc5ea887d149a5272192c5dd064a27042ef96d304c224ca192c00b0bba25344b286330cb61f4438f94d30fb61d443e7872920d64f1413485df0af61f1c192832b286e522493c95d52f2a091425a809f0db258da192c0e5131d0a6e04f913c81bf039491c80df0b7a170c2ee83250536198cad88c1c8537318c14d8c18864b170c2de800b064a198cb26932f01d62f1c5998abb0416094ca868932864b002c5ed8ad516863064a819705126617940cf8f5a853717bcb8240df81be21f429640df853617744e085ef0a52458cb6d8b530016196c3e887cf0e3e2534192918f232e15ec06196ab08ea507406f4325961a2e6c5ca8e3f17250a6e07285dd149a41c42f297c904ed039634280e481ef117ca2740e581ee48e4072915281ef44ec16d96eb0535039607285bd0bba5bac4de40e58fde46743e7906b01ca177c2ee8325226e03da478c2ed227503de13280f7069e0c3454289b68bb3178451040e581ca03dc17682652672587a072c8f10bb20b6c031800b247244ec07248f18bb20b6c91c88f10016038451848f180161c462ee894c8bb3002c91c85d9251617b414d852d26c64eeca3f8b488bb3002c91c928b0bda0a6c296895681ef48e407b834322a603dc1a1852c8a4b0994ba9434385b60cfc3e140e581ca1764478423f8bbe177450040f7a472099407b96d3239e4a2c2f285ed16fa05cc29240f7add6099407b972728a6540c99b905d1b9103de07b82650e220d0c11f471184ca002c04287110a1205cc29885528e2303843884b7f89565d7c254973701b92de657090e316911496604852516f12df632b85b90b8661225bcc65718120c841b183132eaa170c2e08d9289a70b842694b738ae65b122b7c50b2d19075e2b781d686b7007c1ad46ef8ade1bba18ec31d2c5d2dc62b88caa96cf122cb274b5f9cfa43422f9c5090be52cc624381da965f002cbb8469380a21a4a594d20f16e5113600591ee80f300cc03c436986d2113252bc263297d075e14081d6921b0d3cb98444580824792163c63727190a6eb93905d04ca54aca2940f7a516179491c829b058e1fcc07b912e858f4a2c91c82c70fe61794132907106421cca163d28b0bca09940059239010a14b44f9912f1786297c28894ff127a23c46fb85d124990a6e945826524720a6c8e785e504ca002c163823f064241c43f942c7aad219643e887790a5a27cc594912f088a144428f956d01a50a6e13291cf04ca55a491c829b05da08fc48680eb02be0b1ca6b845f165e015ca48429ba472002c94585e52ad2140c32c87d10ef21cdc3e787f3165244bc31384890a224d7c0dc813b053503de07b8a57088a145c53c4a578cca177428b8a5681ef177c07b84449653239447880e51652128a597c6590fae1d8c1fe8b2991e20e348a940f78a2e03da14dc7f305362e648c08c96853717742ef829a8e670bb4bf44685ada617bc13183430d0a1c2c30c860d02b214dc858873291fb082cbd782d711fa006c94c8b270c3a119a593c41f0e052c6e313912a950b4f94a6e9834950757349f28a7386421794a464a638bca4c8a52fca0b14b317845694a4780364d4a51fc4450bbe572a51dc5dd187d0d66b18835894730c8412993fe946f121c9414a2f8a122ecc3684a2b83aa5b1250bc5650ed6176a4d6d5eb138d233625194011c3e224a452c2e11ff521e650190b714091c467e78f7f1d4e399410d8d9e8ddf09f4bb746bd890e49ccbaf86bc8da349d4a9c84870d7b3b2cb3b80dc8d6f1c7ca9245f1975e50045d145d9a636440432c452586425b82280c5ef2da91306190920889330c5c105908a87ab1adc9094375869a3f647f482d9810e2cdc1e186d085af5ebc0228f6c8543083418280c100450a6e50b8a5f231228aa13ac5dd0bbe285a139ca2104ab17845a041b98a0613ea069c0d314d506ce13993570ae6608a0d5d69f245900561b580152735064631982712621037e06f89c308fa27120c7c1ff2fa9037e23c847713a1035623e95a081a7177c12a40cf9e2a3af40898da4816324ec49b905b12710176235841e8017002c058827500ba0b5c067405d81a60172058c0b1114a002a067c651019d034ead8800a819f076464140b180160b5c02e82e7225a17c49ad400b8016441c005959500b9002e06780d3062a48740dc827501aa0b5c884800b01620b64c0883450615035606980cf0a4a002c06780d305ae54746c481911921034e06783150c52017400593b50ce1033e0c7805d019e034c16b8ed100160b6406f83d4819f034c0c7805d05ae) (ReplayFast.packedGroup 6 0x50444f243a987522dea271c7d12ad2035207ac711002a0c24ab48711002a0c2428582fd289a03d2201c65b0f9e1f442dc8be10dc625848bb85850af657a2184c46f0bda51b217ec31704164914309830881eb03d42dc871108de0054058865b05fa1f6c3a887cf219241ac3e887790a1615d407584e32b36100c4e1847d0dc60d4c1aa825302c617f42aa85e50a2255648858c7c8dc72fa4bce8b2289c7196c3ed87510f9e41ac3e885b9132a25aca088bae81eb16e4388846f002a02c432d82fd0aea032c8398613228e03ac38885b908de0054065907304c217f42f2865b0fa21de439b871f01620d34271959b080641c46a38d312bf603d4b0244e38cb61f3c835899512d64f1ca44980302e25e9a17ec7db0ea21f3c83587d10ef20bf4271959b15922a2ca088aaa89c71f6c3a887cf20d62b8c5579411151d0bf63ed87510f9e41ac57b8a9328222ac2058c46f0a16106c53d90c1088e0114116961b028a576a00ac01505fa56c42ef85390162286c32d40b1925214e43e8878d0f9e1c44b7b8a1f127224ac49f80b1126e1574a7a84e324610bf600a89870e21005600a8b930bbe196c49487cf0e2224ac9e3917704d2030c2bd8b84802b0bf400a85b90dc61c442ef89ff125624bc49d89391252280e19594b493ff11b4283841b0f3d005617e8b930cb61f443bc85df002a24d4498959b127100562dc871108363e145c9850709ba177c4ff8bb907ba40ec00a904893ff0c7c5b948798a22548200ac07300aa196c3e887790f9e1c44210887912564f1c8bb8269006615ec0cd869d0156005243cc9ff14060e3443c4bb9891e54425c9c62d0c662e4a5c2c69d08ea481a371c2fd0e222e1492445b980161b8c2e187110aea16e413191e301d60cec10596e88b731b8c2dc85750e22170c466c1bb040116e637185c30e22195c2ba88cd2b725bac2dc48cd8dc623342e190ff0fa2177c2c0871f1256534c4ff4a1b8c6218cc50d48cdab721c42371c8cd0c4e1b8c388850d213d233637187112eca1c4413188cd041608e45b8807d25712336388831b14f623344ba8633119a196c5dbc7d1175f262c4e78975242a279253dc50708364374308977894e305ccb70815f29cd03564a3894512a625644a8827101a91b8e3718711175e3fc42f786170c2a17542fb84312d65287e53d8a1f14d238fc5384baf919a0bf25cac6a900c11b8e37188cd067a0bf2371c8cd0dc52e4e2ef8a248dc7439c5c986330bbe196c49686e312692e4e38885df2dee250a5c2c5e5225e144491f43a380fa0e8c9a54b81a7ca5ae49a14ac188361c0ca96861b2d9128e64c0959b12f9233600596eb170228e4466871106362dcc8908263147246743e7906b0fa21de439b834f158245dc0cb85852e4e50240ff975d0be22a144c04ac1a33a1f3c835896b150a0c32466c71106362dcc8908263233a1f3c83588cd15be2a1456e48cd8e220c6ca268b7304c646743e7906b0fa21de44668a852b362b02466c31b157e0e34466972302a256ca5b9d0dd0c22183c5b94b818bbe2e025c1c41b1e0d2e063888265147246743e7906b0fa21cdc49d893f125624a42ae94f5150a11d449c97210a0e2dcc09d860f23123f9a5b9d3a124c21794b044a398e2211bc2fb85e502e64d7489748fd8a322742388c00b01be065c2ee87112952259245ec5dd12c91bb699786631f0a17b42b581df2c7d1a7e2578683808e0a6e8fd80dc832347f4b8540df81ca48e406f89ba831f0a045b940e58016063c2f088bd01be039491c819105361a0c34f827b00c648e45c09409147248da34fca3d2142301a341d23901ca037c031827b0d0646743ed875116862e52341cbf3147a2fec91b851928c10a6e91c80df117a063c0c880e500c6266414d806313ce27544f9864d0bde48f434183210a221a7a14dd19d0f9e41ac4f389d52bd626120c8c18f0322037c91c8b8322a506460c7819101be48e460b89f28323063c03188bd170a064491c80df0c5a196c3e7906b0fa21cdc4ab89d5130a45b4c12939d02765a444ef41918c5a063c031865b0fb61d443e7906b170a14f406f9239130a2e4c193813f273a468c0869071013e091422e86ec831f002c5c285e1117a037c91c818f03220a6c47e9152853748e406f829a97432d44a4e8b60853759bc4f3896f13aa261483494952faa0c8c3e787db02ce1ca43a896a723be0d4a0c8c18f2472037c5c288bd2cde14f424d923901be255c4b79153174223f432d9177278e26143ed8033064606443a8979505360d4a0c7d23901be2e1445e966f172a2ebc4ab865d0fa21f3c835966f13ce25bc4ea89c92a7e09a423b89f30f8e17bc850855b130a063c2eb4baf917a2e5491c80df2cde27544e48ba10cb61f443bc95852a0626aa5cac0df2472454a45ec00b117928ee06592be917b48e45c28b951476032c031923901be255c32f87d10fb61cdc3a88baf130a09ac5d189f32ee65ea41908f1d11792ebe13d8b4297475214a6191a2972b2e1406f92391476032c4b78b9520cd2e8606f923922a60984a81932f13562e6e2e089ee972b1f443ed87370ea25df443e8984972748e406f90e0970b039491c80df13312b56065831e894312848ce41b3836649d234fc6310d3d0ea61d491968fdf018c45243a9a31e030c2bd96ab08ea507206fc00b0bba037c91c87ef1382)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49b493e446b88d628b234cc27f0d312bde0af95f895bf24e449b851f1285246e552875d9ec2005ca91928b04ca0ce4adc875d067e0d943a08153242e285c0a2891a9437548c312856514362b7a541ca8327652bbea91966b26692b7ea9192391dd65894b6f9216950706f45414aaf8a0e106ca374aa5aa46099419c85ff14e628e2541c1d92dce41bcb41812e94e74ac46084a398aca5bea515d3e301c23a0a3aec5cf0ba2584a1a0c26506821d749a74a1fa526499250dc27b1407162c2c6804b256527fe0e2970b2a290ebe1cd83af20dd27f6b188446938715242a0972f2e5526b619f81090591265e7658c2892ff55d456349718212054c763928e92bf3b2c3b446d784fa1b5a4acc61f190524fe1c68aca8f531ea42c3474f84fe02cc3a7493bb07e53e2477c0cb14f5216e13d923690b311dc31d9332907746bca078448907315c4bc7434784f60d1c91b47dda61a008a36bc1a90dad1d3e0ec94ee8e33011c0e2471184fa4b5a373c27b14551a6624997fe8be3483c2868bb281af019406b45b982e65b8a29fc365029e5d2a06bc07d01ae0eb402644e384fa1d3a20bc1c5030a47d2201c41b21250fde1ea8e44879b4194b4543a9a81a175c106802283571bec0d54379863629ea1bad071184e4f2200ac00b002908a61c18586840738ac2d08e5881eb403c2d08f9281d71434b8191e6802b00542e187110aea233407580150e2203d42f6856b1e4249249d0820308da19dc2fd82530452439cb888ae727162572114c5b901ea03ac790801504525c444fe42298bbe284a101c5b90e2215ac9d080150b861c64bf397fb1362269c50189a881eb00542de89712e222562075c0f501d65c4400a40eb802a170c2ba80eb0e2206ec38885b90b7a170c2ba80eb12c2257c4ba89710bda15ac33193a112da080c4b540f58e2216e400a85c30b7a15d40758949128e25144ac81bb0cee0c8c331895d12a252744aa40d5862e082ca048f6d16e201f4ab182292ad5005600a80f521421c4407a96f7002a08444c385391ee22d4c06a865b0fa21c7c1bc837504d2438c8bb81a10336196c3e787292e521f4439b83a90af61f1c055847d090625fc404869920be5a9c8da82468753260482f917d2d4e091c05486e686eb1c44b7b8f7116a6196c3e7895f12d225ac4b8847d06e90de62dc87112dee261c29c8f7116a617bc1bc865b0fb21e843e8871f080614344b0826922ee15ec3e38261220a4c0422f84310a8214443ee437996a6196c3e7837913ba27a471f89d286f32c545b1956106eb1574b5540d581ea1c44b7b89870a723dc45a9865b01aa1f4207ac01506ea03d438882938c4e143492240f58b72005407a829307520dd41bc89ed133e16e43f1897513165e54319917702ce445c84a97d486f316e410887110c5a46743e7906b06f20f34b0385e523a61f8c9e4949d26ce145c4e88db311250f368ce87cf20d616e43f189952b9a25821bcd19d0fb61d443e8871f0b720de4af893c920e20a2c22e899706a60d5404f8245212a096ca42871310b621643b343a9a7b6196c3e787db20d60ea4790895d0ea20f341fb8ab115062a221e6c3cd15650ea69ed865b0f9e41ac4aa83a912b90dd614985b901ea0054388837504163c845b895690cb61f3c3ed906b0ea2105c271897522ee267c0cb8f6d168601f4ab144e38b7255a432d87cf20d60c5c10884e30a7e1f3c83585f1138a54ec4b345f18f9e41ac3e8878d0be2145c23c95c10c3a2e022f8c96b101620344f09489286e17a4477453f8cb61f444b689dd13d2271c8bb855d08f21614af444e3932a265c28b93e514e64f2220bc5b912ba1d447908949079a0fde4a2953b12a50f36108883910762a5457d94892baa4cf42f485e722e50dd607a829306ea4c9c32d87d1175e16e427183cd0fc614fca4e983513a10f361bc940727910dd607a8293002a0dd420b83f7019616e41a684e3079a1f8c809853fa33a1f6c3a893c90a7e0d52271c5b9132a265c28b87e32791105e4ae829301ea4f6c2dc865b0fa21f3c83583a915de2b7c54a921515490ea63f189452b9a254a1bac29301ea0054388845f08da0dd41d483f792ea197c3198bb6875315d4075919d0fa21de41d4919d0fb21e843e88779019612cc1e68541306a25ac51c91f7278d0f368ce87db0ea21f443bc871f2be20a2c6098197174617c21d4c5b9132a566cc1a8be486eb15d407593db0cb61f443bc83a906ea25721d4caef2b362b7a1bad83512a50a4e00a87111582106c78385b90cae03d4388841b1f0a55a432d87cf0e5241ac3eb87630fa21de439b80151582105c283857514f6032c27180eb07b60dd41798261021a0a4c1d4845f2182111c03e83b88527267c4ba829313150ea61d4871108360f341fb85fda912309ca1b43f792d251544d68b0e879b16e41a6865712c24f1c8bb8269006616142bd8ba507ee0ff488c931320223f049e4956f06da026c03983cc89c729ec20d850708da0e8c223822d1f2e586c0a2829c87532544a2a894e81eb1c4407a8c95002a448406583092ad2142c17e80b10cb6138c38885b9061255a432d87cf20d6448406580b10a160bf42ba80eb0752521c2f285fd127645dc4ed847d2bb124ee5ab8b6f0dc71574a7b45fdaab2021c83843a9aad2196c3ed87510f9e41ac3e8871f0e2211bc2dc896b0752) (ReplayFast.packedGroup 6 0x52142ef90712792445c04f94c486cf0bbc89d42a1aefe5f2214ac2ef0c460c4c142c26506ce4d7a117c56b167e51d20dcc4b91dd906c638f878d0516463c3048b8d17164d0c5c741458cb646743178c3880070dfc20f8003028a17fa0c3c4cd2cd90616097858c828b09940a24183838206bc011414584c2051427881830c4a002c18f8670830748e40a284f102b20dfca5b812e8303185430e96632cbd05162b2858d0aca0dfc0c1866f028a06020c1c0032246000c1bf97872d524aa42c5804b2ace2374a22812f03da07ac0c196611fb213140c285e1138106162f08a4c83070414bcc418189f6125c097414584ca13d427792390006492c2fb85cd045e17442c583710096002c18f8135aac60c42081c8951122227449d888e817f000c2fb85cd0b1616343b5804b017e140c27a814d0aa902fe29581b9035a49b2001c565242e48e414a876b06e2000c23897e12d9e05140974003a42e48e43b582950aca15d4279925b298e02fc00195232dbe040c05980b502c21ee420283e11ff6373472280632f89040e30b95c702062c2a001d2172472012c31283710aca571c92d90d1030e188494084f7030606140d793f52daa17d407e800300c628ac4a040bf8aca48e490b876b06e2012c0c08187017e485c91c804b0aca04d20c3d0f7219d04d60c395630269061e31281ad250104d60c38284817f13cc90b818121a248e414a876b0aca496c025837111ba189480081350362548cb6f926d2502473429a90cf017e05840b1875d0fc6485c1ff94270aca496ca5c82a08ebb1744351d2ef0bf10a861a782672472065c90b838308be295c351875d05425e942a485190f3a273c9c2895c8ebb25444b494a913b11a8e44d888d0d46236445c95ed121d1a8e35185e1115106c61b885650c4a57cc0d88efa826b485c0c092390aca012c1b886250eba57cc09a475da472531c90b84f3052a1dac0c085652472012c31281ad2dbe49b429a80bf0eba17442fc91cd25dd1d7690b840507fe5b54b9c85f50b8f3e446eb900d202e406434a8fc0830313cc2b2925b242e48e414a88dd0aea14d40d683ff27fa185c20283e10ed65b7cbcf814509f65afc2e3814f020a195432b81810bea58f20c0c0b30cde17e41b185d10fc606043ae8f371b1a5f1470845c789b20584b3686550f7219a229ac1df03064cbc0ee44f3a47206b42b292170ed65f8424482952d9e1414a4b40bf8c42062405f96de85435e94bcb956921790a5690b876b09ea48e4bef83710aca13cc22f88dd0c4a054c0ae852b0a6a11cc202925b054217e42f685d12496237ca05895921a219a430c8295062229ca0c0c7bb1ade39247118e391c62393c2cd85c703021c14bf647bb8f82374c6dc8ddb1b4e36c42cd87ba8f831f04be28fb294e70bc407093a71cfe600c4428887112a224419782c692b3012c0cb83710caa062486796df2be604c49d38e7f27c62214a54888291bf492ca2281fd11bd2436031889a91bf543c005831e8543485c91c804b0aca18942fa86710bae42ccab182a127da29f4b8648dd8e16485c29b876a91670154039845522d51f0e12093d88ec319bca38475da58a3a4a333c66722de323a3abc41f2ee919963328c448b7316e41f283f31b211d3e0c2800b03890eee2f7874f077614dc385834925da037a3a7d7750016107c010801b06fe071406f4601a4ce187438143258c0e0c9430047418fda57aa25ec51908ee53e425e87e70fd61de43d093952219119e2b2820b28a22dc4ab184668e7f1f443e7878d20d62e02346c09b04821a322e3c3ed0b8d00468a787570972116c00893f28e0331845a0832b17b1199e8b791a6886710cc3384651a8524ef22dccf3907da363a29fc0172d61138e75983510226370a213d42d09590cfe47a88c92306237a19ac99707b5036e45980db0b6a036c01e90850669036e06d866719220cfc3a78760867f199c19f40db807a109c88380da884f441c19f433587ba0cd206dc0db1d960f6c7f4433f99224a7c07843359fd2036e0bb8f2d133a276421380db1219019e2ef980c807b00f403382db22761d72033c03d00ce4bac91c406785b65ab401e806703c648e2033c03d05b6019cb3881fd85b61d72033c06701c2099401e8a7305b616e2078d3e31d15019e16d80671d1622cc16f93e280cf099416d803d00ce14240ea81fd037a10b2033c2df05b64a7c9b888b3192100f601e80e105b60b7c01e8e8b1ff6018c9f1403d84ca00f416d833f2e9900f616d803d01e2138c19a833f05b60d940a7806703aa41942718ecb02a6053427d87c329920b6cb2f81d52b722372271c2db04ca138a19ac067085a075419a84aa89c742bc98140f184ca03c219ac61712b103c619f82db03f60b6c19a84e31f7e0384053ced71b9a0a9cb448e8b25b6029c07844e385b61f0c16d83351d8e07543a089ff03f90cd616d814f06c9097e06f870c84bb007400b81c4807b097c19f82db26f2391401e82651f7e0d9404a814f04ba014476b425f85b63734027825f04ca3efc04d833f04b90cce031907084bb3efc1a782a71fb20d94121815304ba0f747fc87130e363fa439f92fb08b60cd47f992fd1ffa17447d6425f867e00f616d81d91f121944271942f0b260d3c1538fd92e9614fc01e815504be083c3808eff06663eb247ec51711f92c3e7659376945b)) (q (ReplayFast.packedGroup 6 0x41f248ac03105e603fc098491186764dfa46fc6250a4e159413d922f26aa2c9c50d45278aca162c2b2858d0a4e159450b944525d91a8e35196d490ef36bc7c54315ad960c540a3961a862b106c18a44958c524e0218ac50711be19c4181830509fa44d491586170912125418a93e7089211bc23681530706482c1dc803f122217940ae853702624e9c08143158a0e2b0446f8671060a13f489a922b092a21dc24b8489062a1bec696807f0f3e0114236815302ba4ef409893a711152446915861b274121de43b83d691bf141c308951091b336cc4af42858626189414248c9a59619e2461c00b1521230613291ca8127024c04a8f2482cf059cb5d8548883b159438181af03825ec420e8022917f2f3475a47ad8c4e4104a9c8487241e0e6436c8a2e8b4b18bc3d685a4838b008400d81c49173078472248b784a617949c448a9864e0cca44ac32b2711224628580de83a727d452e81d31fb51f9609093728e2750e46dd87128d9b5a5c29d40a981521b348ae47dd86e24fbc85547c189ba070a3c4c09f23a11cc665180150ccd02e607080dd017212a2331c0b30b93002c06e45bd8b8a1eec2e440778d5645c403b455199de19c2271c06327910f56a7589a2822304441ea4459a76e35d2227c0e12aee5a246da88c8880f1224557424b8a36092a14ec14905390fc696395cc8793099416d91cb12350d5e9b1801527c50aee52e80150ee90a5e1ab82bb247e0a5c06f85ff2a5e2fb407081eb1d1503c61ab82bb247e154414b80df298e03c478f85032a5e14f4a4c804b0ed60ed41b78df91d4a3a8c6ba8ea1089e373c22c435781e248fc14b80df1e3e54bc1ab804b07e10d5e91f829701be3c7c6f442bbaa5e03c41e48556852f0a5c1ab82ba8793268c0b894ea86af17fc19fc1eb0cd10aee4ad952f0aae0d5ca9789cd247e54bc2a8850301e20cfc1e4829705761e0498f43c998e6314c1c48c2a867f154428189e32a5e0a5c2ab833f06af05c49f1433f85761e04b2c89cc8577065c9e94297a47203c42a8866f2a5e48fc2ab81630bca0ecc2ff8265052e441c9c790d10cd23abc0a780e10c3207c46f4814d02a20c2c19f8b3712210a5e91f80f12a5e0ecc13c8bed01c24f8c74c40f197da154491f829701be140ca97855701c203c48e7950304ca101c2078085029a053c85581e703e2054433482c927c639c448a8e891d1a138462940f1aa5e038491f829701be473c15d840d03e219a407842bb8aae473c1328151029e48fca9780e1052e037c1b784010f7e226cb4482f303ca4fd49a886632f310a5e2a8866f2a5e48fc2ab91cf052e012c5f680e103da10341b7814d1abe5f1c0d681eb029e05449a096892cc2559c7ec966d18ad0a5e64391ce81cb14643f294f8819f0a9c07783e107ba0434770814f2e3a0f247a28e9d022a378a026c00b019e0bc415d80e503ca478c171905d0cc207a40f0829706ae01347ab81dc809b03840264357af3e291c040404da6a6102c026801f06ee576a15dc0cf05c6417407281e50cc20bc40f4800b21a2185414b82bb08160e9c1ab929f0386176a1abc0dd003a077215dd07b07be3b2c21342978bf61ee420640cf819e2242072c0cf03c2002c3e0829701ca07940f082f105c60aec0e3800b254a19841ab983d15562b1454588b7134a0cac07782af0d4a1fb427143578cc20d5c2df8b05156a22fc54b8ae906560f0c077974f0fd2138eaa192f286af198454c8b09156e23045758639065603bc15787310d4a1e243f690c30cf64644579851115f6122428284f9239654a215dc2e301ca07940f481e105760d5c0ee802128264f021abc1c7001660f45558ac3151618e42fc85e5291207743f48019003a008439696a7153a1f74bfd42bb83c2164417181e128260772067c0cf052f0794b6940cf8016033c2de8b05052e0b8400a42978016033c58481c70cae03942de8b050c5e07841ab865b0fae1ec414b8ab903ca07a417988c305760b04271889523962fda44ac5e50c5e0d5c32d87d90f422bfc92785fa8b7b078491c4357a4725772067c00b01ca07940f080cf2472018c454800b247255c403185bd0b822a5c56183570bf61794836435788da037a067c62d001603940f281e903c2071c32d87d70f62225417082bb058222e491c80cf06ae2ad2067c00b0c5a196c3eb87b12472033c1ab88be819f002c316865b0fae1ec427180cf06af550c14b40cf8c5a196c3ed87512c4e48e4553885b14160d5c06791cb14b1033e0bb821d019d22e60058ab7118222e446c923916012366005885b0bbe2832271c16309c605940678eb3174e376a45cc00b155204fc1938b76915300545804895a47218b432d87cf20d6005455a8a972a865222072c1e105b6225400a923901c9225617788918016256a0d1c0192e8d0396177800b160607a407282db002a41741a781e503c2002cb938a0b1b6e3dfc7dd81a31f9d203e00a8a5e81cb002c16d8015160207940f085c11586478c0728ad28f832c1c56392390b7e2c0a3ddc06300291ee697080211b791d763ae8d9707d63d2a3aecf4127d23642375c4dd0a7507f61de81fd14ce2a9229ac02320de578224cc00b00790b5e2b2820b0b22126437582d689ef18e415895f521e513d6134832b2b2d13ce063880f09df1c7c3bc828d0c125422266d2ed2471131619385bd027e) (q (ReplayFast.packedGroup 6 0x16bc0718063028a1f443bc82bf11ea4dec61042bf850e26940718063028a1f643d087d10ef2222c9bd89c71792059494240e3986230ec5e88c1f11e625fc87c409585c215949f686252472485c04a92a903de07841c190b5243e499407182c5057e17941cd80631f9e37b47d08dd11dda450c80c439b986230ec49d8c1e870309ec1c08a830b5e49dc96a4381886e159413d8625070206169178184870315941ee8f870b1a10dc2b281b7037a06b409783812c620e6c7f9933b1c8a10ac4d044378aca007400b8eeb1f0e49b411890b50b1506c60099107247260b40cb81b72c4a10444d78063028a1f4438f81b1231e106c514443380c646721f1c43f04790ed62fb88b70bfd0d763519238863b0d1442d42df836e4a9214ac2670c4107ee1da8565063a0d7457e81fb052a4fb43344295a42e17fc218847283f70d7457e9107152a07ec55983b50aca3abc57f85d50bca0a54178944323050a561ae866915f907ee1ae8afd076a48e490b831d07c60b7ca0582952c4a0994177912303f610c452d431d86ba2bf475792c306ba2bf49c79107152a2bfc5598a092886460c2f294e306390f8e1ae91c115f90ed657c85df14110d76504844f076a59741da83e308660d742b28afb0bde14046c492b5281a41741ec858d049e21da219c3b514120c7c18e86250bde14049259265086610dc98092ef0b210ed6504844f076a485a1f1ca0907c6113e2ef8af887c756c49a483b594120c741c18aff0c5a0eac1da91271cd50ed620d96cb2c910d76504831d8bc22b42183c5ef0a0249940ff84c111b90c1620e82d686073a9c7e78ded203245947a742c9832e037a15cd4bd24710a5e131961e8407080c734425999aa35741f38d56845f238c4a442219e8a3cfc1f38d9a83c7449446d41738016220a0b6c0b90c364da20a5c5ed045d050694a90b6826b0ce400a410b874a1424be68047017103b615c810a817f142407040ad9c2e384c25c8dfa814f09a442c4095ac721632040c635271100d62b3858e8027004c23785ff04c200d4009850b0c4a0d742b2846f0ce2002c2c5966b0bee0e6c3cf831f02a2053404040358aca004c312850b0ce211bca738035001609842c5966b0bee09941cd815f02b21e7c18f80818ba204d201ad1cb00273d9c14b801302e6244401a92390c4a19c405f934c806b0a5c0b98911239e159428494452ca5004e14b85f90bfe17942b2858b070648e40cb96d3239e4cbc29383dd002619bc28185090a9e152c8ee876b076a02040f081ef012a381c05380ad006a056c07681410e060c2c13d85c7029625d44ae94a913f1052e0a5895b133a3d6c4b9414b8d4e113c56f85e107c505062b29239288a5892076c31d221e2c4201ac161064200d2056c299293100d69d381310069029e703800b2932434432386192da6029c0ad830b0fc6171a053d813274e221444188891eb6227204ad23903de07842b2858b216a49dc50b96d30c4a05540a581570e060c1c04a865500165264c0993a7044239fc036888507aa600c2e396810656238c45d409582ae0554b698575220e0a9c8dc822100c64ebc0564081852e473c2b2858b0026142485a92770a06285c3b596d324724cbc29386250cd202040aa814b02ae1c0c18386550592078c0059499014d020614b85ff002615948e7858b0a06285c2a5854f0a1248e4997852707ba020404a806b2d323734a258ffb1fd20fb44454095ac3a0d140db84cc81030a5c2b2858b0026140c3b585ff23ba381c8e786690a120ed450b854b0a9e48e40cb96d3265e149c1ee862520ba19543e580810266056c005960312922674a548960810301ac7c48ff91ff63fa47df86951b99004e14b85652472473c997852707ba18942ba8671010202fc2ed934d28ae4fec17a8303060a14bc31080ed0a56441c82e8657239e15d429e86692c5607bc70385c702da02546fe80131cc5025604a80ad892a37aa04ac2590ab2025422d84b91d8235fc3468ed2812b3f1c77090331e06090c04a80ad028115664d285591f8e40cc46f8f028ab35d0c1f68dab1bce36fc12687c48a5714acb6983dd0a7a19542a9814f02e201ac12c8559058622e47fc8fe91fb23efc7f98eff1dae12e446fc2430f8b0254b6b45599c0e171c0b68063275e37ac7318495ad025f12009cd711caa004c714416d9e123f3c8248e651f423bb481d9051012a11540dc87c481db18942b28671017e176c91c934d06060a5c8e7932f2da6515c29786210bfe08ac24a808127f6162c293854d02d2057432a855901da12acb9980c302da0b0c762890d1ff505b6153853d1c120884b10806311365d244ad8941133a05b497f4559854e52642ac82e103c207bc8dc93a7121915660999733014f029c7df452fa0ca49da295c52b09f902fe14b85650b16473c05f97e10ed6057c0ab9414852f159414b852f0b1611c4001876b02a2140c0af85548a5f0a5c2b292390b1602fcbf08509257e4fecb6a85f502a2156214bcf8524ca149c2b2923903da077c2fa800b27da5e6414b444f8d4e5a8428f8a60852f149c2b2858b23e60a5c8f8815302be2bdc0ae850914fa113a293c00b11be149c93285f50a5e0a5a293c5272c66051c6bd48dfa65e473c46f8527001619842b28e6d0bfe162c93b9499123600c448a817302e20bca48ac9111229246e29786c301fe) (ReplayFast.packedGroup 6 0x414943929f090e011413f9275026611cc3b582c501fe0554124814f05e639d47958f2f1c1e3bd40038f28858b13646c284d4826749d413f8045019605740a982c50266092479642c585e651cc098427fa22648a4943427d935600544d7425f85e605dc7988249885e0054c0641d381964484082924b2ce9041606586270ce2074c1d38395241e1414082825f004504160e984a70492121c13f8619294e09f4082907c84ff529c1ff85328493032c95f86610492011417981d3074e0e541d2827f02ee603429c82c52ac64882162c7752d2509fe330827f049201141798177085e3cb213fc045002909f60ae943a83a7002c9438487049209f402380dd01663b2c13f80450e861984179904104c242b49f09447287a4804bb4905d28ee0bcc0bb90772bc6136432582c5069a074c00a980d0eea3c9a13fc00b288e4b0c065874304c24a1c13e8047049242b40cb80c3008a121c820951f241e189c06e80b5294e4a2c22f92012ed21b9ca4781ff0b9e1884315827f12b60a4438e872522f61e844c4834f04d60be4190836302c626fc17589f9211a5e92175c5dd193909fe00a946b12ad09f613080cb241e55cc943424984c20924943920f2a3e09f40659159146e563c2fc85d1298109f6010825e8493483c1ca827d0a0a097c25384872eee008c07d9441072a121cbbb920f04fa141412f802301f6129c0a98249029a59b212fc57304bd09f61ca84872eee483c0658cb3041206a4bd6425f84121af2112c099013e370a0c0c04d01b90116005818104fa09fc022825f044a008c1bb976b01b90896005818104fa09fc022825f090e008c112836f2caa0372112c25f030209f413f861d0bb6008c005804509a6563c2d897631d9e057c297822502020b841758137118e17fa297c18104be09f413f8023008a002c065852f291516c6005818104fe011412f80dc85d707bc17544d3804636cc765425f808a0104269404584be16c402292868d7b107c2ed45b184be134e0658f6284bf060413e825f26e9124e13094c084bf060413e827f0046194c243836f0212135a11ac09b0482428c3e1418183024d5c2b8857301964a1c11a8107004601147b142358302121c94393570ca6189c215825f074e5a2a0c0c65300164d5c2b985710302098411a43afa886252211ac0cb090e189cbfa83ae8303041c9ab8653046a2cc40c043af9d9644ccc1d80dc846b09fc2439357020e194c9a880cb0bf2057c2e7967f0469097e0838493009a1a6412dc65302b21352026c04d09a60ebc00580e1073e5f44330801d2a065c2c12f404d89a60ebc00580e1074a0ebc026800b01c2129c313801d2e16032c338404d8016013426981070ca6124c26a83af01c20e7c06f825b220e10ba12dc2db020e09fc425404d89a6041c32996ed08020ffc24984d5075e02d4061800b01c20e7c1d2804d05b65f62026c15f0c4e583432981070926461400b801d2dda0f8413f801f05a64a340c091070dea037c0bb804d16063014658892125a241547918bbd043a5ebc540404d81be23fc76d905530163c8c121804d0e2a067c0d0825b2e261c5c6c18d790daa16c2217c42f1135134e1d7800b01c2129c13f800b01c21af40838653003e005c00e892703b2057c16943af803a007cbfa84d3216a14fc1d793b306b50ebe00b801d075d134e0838653092613540a984d2875f18941d78589256521de1ab8ceb0ce120e6258803f08591f2e1ab8e8a8b5f12cca0385190b5d1f16258803b01711b9e19d830a8177564405d86208d471b9c351423d8772011411e4711910a259c06389448dcf3b2c1ec46a3a796038234ad0a52bbe37a2346cd5f26a5152e2a597368be70c6c0bb85f3024e004c3378eb701960df49de8049143a3b2c9b045f381e20c6cac6817686fb265c1eb40f1863605dc3378eb706fa17cc7eb846f290e054c07845f386fa0c6c0bb80130cde3adc5bf861b0bb608ac06f80f286fb0c6c0bb801306fa17cc3378eb716fd0df624485f306f919660a88e328be70c6c30581768b8f465c4c145b9801625522d7c51313c915ae3ce925485d32204174892e8acf012c2264559a31e260a2a7ca21002a288a2a5c01d307214fa297cd2d11b2444a295c26922c2438a293d1cf08e219a48e081f12f310bce00582f28a071794a4344c98c0a0ed6031865a817302e4258414b9116052c33088ab238222c41ee85bf07863fb488382ef076a3abc45a43b59146227c455863b06560ed423784c88297052c28485750c160a1c280d42d16fd052e2ba828711160d9c30583b3220e5f24330814b0cde47041ee93bd26f23d8c035414b8cc215d41d9888b11ee038431192450bde025c1a690091d2216fc0a588c4899b106c366926089830a64beb44958c6219643ec87a1250a554c28c85e90bce56fc2a042218b7208821d0c3a121c5113e31894a4886f05444b8442b8ad620e21dbc5730dcd03b618a8faa817702ec076439b85c21c420ebc1a903ad0e0600585f2864b15941db42c58cde591215fd3310c12466a0d8d3050fce15e494e4185864e0c92071d2a7240902564b189ab002606c42b2910704f602549ab89a501c6018c318865b24721f440cb81bd035a1c7c832829101864a4491c81b714a5038e2b292b11836511452840958672159413d8625070202547758184812b0b8414389a5012a)))) (q (q (ReplayFast.packedGroup 6 0x2c14a94d30ff50a563c68737040601c441f882f05ca417c20e883083830ae400581af8f1a1cdc101806f00e220fc17286250aca07040d7831d24da20c494b884105fe193414a42b98e6e50c418e87fc8407080c3ff82b903a601bc038833b002a04d4219937110be48d4300433b86760ae40e9833d21fe21fa19ec33b04061ffc0378071001620fc91a833d10b9080e19d81d306820054101887f079256c440b43c98676074c3ff8341002a080c43f884d0c660ae432d868505ab170446642038ffe0cec0cb820300160b543f3834103a6005443782b9233a5bac40b85c113564a2cbe385e527ca21d21a0c34103a60ae4219806306761ffc43f942b09e10d060cb87ff03a60ae429283408677080c3ff81d322460ef491c83c900c6485cb7581c320f6471c40b940b06750f263ff83bd24724a2c039806d00e20f24a6d85b087931ffc1de83c90d7913ce005882e89e3196c317881686834d6440b420383a60ae4101843309e2206a101c7ff09e60d0410146bd8572074c3ff82652dd65b4c8054203a2460ef491c92172dd6502c83c91c7102e080c19d44f383a61ffc00a8341057226ac42686330d7a1704b75881686831ffcadc834089e34dc43ff434185721ffc0e984f300c610cc1a086cf09e248e21a0c5df05b60d0489d882c8d9f4dc443f44f385721ffc0e9801509e6419c42646bd8cb6074a279c0132472531c1de9123035a485c2b296eb09e65fc4b09940b040516c672f85d11c6d13c6037807300da1894a638e5f1c8e382c00184f101790ae63ff87d10572002c40a85b10c771fe430ec73728621ff22d8c13503a5156e0e9850f802a2134a69883e85ab1e3439b81d30a1e0f0429982d5002914cea1a883e87831e3439b806f00e60b94299943107810b560e984f50e6e0c6c2ef82d48a671e3439b885328620b92287c1d3026a0c4c0e9806f00e621bc3af886d09eb448406f42b980160ae2211c0130aca497495a850e8573108c3e88339077a0c4c3c6871f09e60c5489082e505721fea279c5650c4a4d7c037806d00e25b1c279837f09ea1af42788e0089eb13cc2e8928a89e75b1c91c85651f0a205ca0592170676448cbee90788847108c3fe44eda472137e410878d0e3e01bc039819705161784304885109d6589420d88568847002c3e8873728621fe21e0c75f10ad0b96037807305c90d8639b806f00e20d8441786cf10610d8639b94310e3e0ae442142e5906a1d7c41b42d58aea074c0368071026a2084a18881d1e1a0b541b08df50e9e44c471742238bbe26aa0e9c1d30ff6441c40c41d380161fe4172880703a61fdc037807300e2088c10e923529a61ff438e878b0bbe1d7c2f08815101a5b2c402422383a61fdc00587f904d201b40388223032e067c91c881485cb171c1e081d30fee004c17243c1884620341e0828703a61fdcb54831f062a1784402442387821ffc408881909e6206c26f91070ff50b962ef88148547144c82d847d0c760f0caa241d389e6206c172881103a61e4429982a283a72064211880d00de01cc3af84ed100e202428481d285471fec172881107821ffc21188190e761fac27a9489062e082c2f28c23054514ce211880d0ab61e44299455b80de01cc3af84ed100e011440445338e760c7427a42e5884620641e0806f00e601c43ff881b101a16c4274851709be1e4c3fd87510e7a13d413d820b246e591419082e521e21fc2211c4230b8d13ce75788188847108c3fe83172d520f043ff8533103614a440888190c82201c27987f126fa2062211c5331036002c3fc94310e72431c211861d100e031c3f886d50ff6534c2ad97a91011156e0cb877b08ee568c85b855b0af60e0c2c788148dab4aec40c461d80161fe4a8c84228c03002c4204533878214cc3ff45cf8bba2132299c53315820c1429745c780161fe2299c5330ffa13d439e87ed2bd6202439b874b064e43c43f89307103116c618b80cb0b621ff427a88090e7a1d022d8c3c10ffd14ce4088013016214be40a85dd100913d61e0806f00e21ff494b87fe89bf0cac037807309d243bcae644d3903e1784422444f818e13d221bc0c7138d0b961728fae810710d4041442b8b423812211d26b28610f0696188188407205c036807104060f047108e250ba2165c7164203902e0cec03680711c6e174410143c180da16642cd8e5b0ba22cf219dc07300da394c71342eb82ca4a820c5d23120b604ec2088600807b46743ec87a10a3254cc3e790c92aa64f2412897f9089e582c007c3c1001d00be01783130676462a017c265021a0bac2fc913b04ca00f44d68423031600ba211c4372dc50be6132917485d7043433496eb04ca17fca4891750d86485c3e280e10f950b164419197110d09f62e38954849308c4a934183812a2b1a099c1831422008a003c0070492053c13e8105026609fe0a984d884fb04140038249024e0114820847302ee04a426f801525e226aa124c007020a011412482f30256048413e951f09be005413f89ab21564ef213fc539020a011400a842b13561c0c1a687751bc90926124827d800e129c06586270ce10926796800704fe041402290410492547c13e82c509be547c06c9041018614e40828045002a037c4ab819705221c7483582eb08e6108a175c70118aa314463095cd16810b168558473114d04ce1b79526800f) (ReplayFast.packedGroup 6 0xffc816802d00be1aa48a4845720963ff41a7808d001607947d1817b27b2073c153863d0b26225497a800d095a03fc0c5980282fb016c22e8eee80b7115c108805b038205f47698ee7035f17447668215042637f40218eba82fb070402d845702fa08447f985d12c8e3dac021c043010505f60e0805b08ae05f47e4815b20220d440a78f4682fb116c22b81d30116023410882251f9e08d48e38083086a536c0ad8fc5003217447b2961907e63ea4822817d0d5208140d78f82846b089471d85d1046a3d7a102c707229208141919154846b486c742814f00ee3c8a112c45b08ae074c10f8377069e089421a8288844b0ddc2e8834f044a084c11a828985120a347258351029e3852146c2bd0f7e0bca144c1231c2a0d440ad8e4a846b0844a6d815b2c32053caaf422582b6053c1b9420380ea3d7c10a8fb52a3e489c35486e104063a0c05987e48407137435d81551df907ee10a8027084210c47da93ad244d074e8198fc703a6395410a85d11f6d074e1088083008617447b982131f6d070602d84511dd23f2c0a78f4b06a2056c809405b8bea1144774904d069e17d42288ff50a22053c2ab8f4b00b6018c108800b03d60b841718f7b113605940fd819f2472329a02dc4510bea116c81b845720863fd404581eb1ef600ac1bb87bf02b6055417990131e0a174408681211f72016c75182f70d521b848ae407780ee2f2a0d7c2c125c1063e9f1806306ad06366d68de30b4237c20c5ceaf05e5060e105829d24cd02f62f7835c81270a6407084a70b12068c009804701ba02d4313921b1d9657cc04983a50b120eac0db81ef03d60784b69857520ca189c05e935f05e605dc153906328363824001806309fe060c651853b2d0102f683286271d2a584c32a90630005024e1d283ab0c4e193c1ad82f3017a06dcbf9807f80065892039c22501263862037c51b0bce44ba036c1d300da1f44037807180c6197a037c7fb00da1f4483381d280db002c037819700da18ec0e980d501bd01be03f81d300de01c4036871f031601cc417884505ae173a039c71f00e6062c0c6807100da074ca698015107e15941829667164d063641a94d3108d01c6038818b00da1c7c0e984670a1d062e036807f0e3e074c1a38433076a4184420407180fe074c037c0710e6e1c7c101806f031501ce036807306820632039c18f00e601bc3c6875f093601b438f83c105ca0d1ca698848831b06340d7818d00fe1c7c0e9855b00e301c41da418d831e0634036871f068e10742ad418f831a01b40c781c1046a1074297423583821cdc11a85330bba20cca188850846b06340db806c835f15d40c6849b00da18740d7836083830d04036418f80e601bc3c6875f093601fc38f81d305ca21c4a6984331091063624d806d052a03541a083c080db01b4005818f031a178419e418f832e48e403682b90bba0cea0c6c07f0e3e074c40e94d30516132440f418b831645f4a1884f2831720c4a69884280e31cdc38f806f00e2181417f828b106101b603f800b03a61fdc2ef88152472065c38f87f900da205c31794d3076a4ac4269406d80161fe43fb85df102a4eccb92806c80ff171c39b8287286201fc0c588210bbe13b4299418b831601fc14381c10e6e0a240cb818d0b5614ca0c6c1c100fe062c14482110e6e50c40e986270fae1d8c00a82a700c6011442a86d70c62063c1c183ad073e0e64832884f0db2205c1ee83c320ae06341fc845f04c2015c11a93a8831f1cdca18850d0f1a1c7c0378073295a44140c742898e6e50c43c6871f00de01cc1458609295a063e2758856831701fc39b9431050e21442f088210bba0ef4299407f80fe062c0369239031e177c2ee882480db1c7c0cb94d309a6536c0e9806300da39920c7c82b0bc221aa03fc18b03a60a1c0e0871f00da01c403f819729a6063c1d683ab073e105c3a782932846018c71b418f83821c7c03f81970522030c3b4828b0c1214340c584af25321234097818e80ff0704286818b0e3e01fc1d68591220a0a2420d818f8f1a01bc039818e8513143438f83ad220a1e3403780731fde010494c818f8792177c275882680ff07045b381c103160a3403f850d031e0834216407f831e01fc1068023016a5fd43138203069e074c32b806f00da381c70185d10ba60bcc70698412be654c440b82c3001a10ac6ff418f84d2181c144807f2e7202d40119239031e0a4e26f81d2851309a4303850d03a64f7c149828908724c5c0c784df802a2132144c07300e23d741448e80852701b40388e1b051237e20c7c1d300c600740c785730dde0ea40e388170bca1692146c1c10f9e41ac38f828d01864f7c149861b091a41941d4820d0bca0edc10181d3002a2134a4496d110fd0a4e0e0871f051a030c903418b83820a4c0e083172d52074c164871f0382080c0e982d7069e195c00383170f1a0a2c30483c90bba2194433818b257e21a21e4c06f00e613ac43742d785ae065c14582672441070640381c1067a1e3403780730ebe201440683419582002c31d433d857248e4403800b100a01cc037878d0ebe1cdc3fc880d28620c5426f42b98572177c3fb42b98f1a1cdc101806f00e601c4436886b0ebe21bc076831510fe4a5c42e41c18bba070415c433b8bc220aa15cc5e10fed07062108295032e070214ac0df03a50706210871f0382)) (q (ReplayFast.packedGroup 6 0x3249dd418d8c4a0c5418f90dc81835f6c617407380160304039815d02b22d7c9c78f6101c259b486840c182d201ca056cda9031901ce039833f254901ce03985ff002611cc0568669254a07bc2ff91c121a218542c5907b00261984b4086171d5e498405dc5af280e23f44ed40ad80e6434430b8eaf258619849c7800b0bfe004c44580ad08e6524c930869102ee0f549198e78815b01cc2ff91c121a218542c5907b05be471c75792a50cd207bc9618661271e441c0058657002615d4b8e97d7016a0384b678691015901ce75792a525864e3c883800b07c2478c5af8f6106b6050c07082f5014a17fc86886150b160b7c8e386690c56186430b92a503de3abc330938f220e002c2fc85e50cae004c2ba80c102b6053cb5f835d0176361c09e86e50dd21e8c38d85cb1b86366c6ed80730f9102eec0f85cb2f8a1edc6fc86b130061c4405d8bcb230642a4186435d920e0d741b085cb20a10d863da87b70de61ac41b08dc10f1236621b0cdcf00c10d767268dd92f8a40721adc2df00ff0d3403f43578c6a16cc6c543518ab225521a3c063225e255428b8ab111522a8a1a0c0710fa21c7c4ae918f13150cf62b297b10416459cac492a881eb1e3c07a40ad82ee269444592331b323d4cbe280ac849f16340098a5a80930124b52837f242e0eac3ab96a511ba055c0af96ce809315942c585ef00165a941bf85650682012491c812f24a20384a1f96d3049e0cf4059972103da04dc0a8800286835a941bf85ef2d4a159491c858b0bee0cf41ae812f086247340ad8002867b162c0e185f6866f0cdc3a28202867712441bb9654830349d4a9c81812081062631381890ace1c64256430788623e12182c1b714ca1784621406d80da125217fc06d0e250bde036920285cb01b426242c380da4b720bcc06d02f101e60368078858301b436042bd80da1bda050c06d01410ae60368692853b01b4347429980da471214ac06d2b0d0a4e03693f8851b01b4234428980da4dba138c06d25f108d6036875a844b01b434b421780da1a2a10ac06d0d8d023e036808e842701b43b3420380da1b120fdc06d22bd0516036914c81e3080c0fd85750402018c005982d028a1f4438f8205033e03c408683d5232e24c443e94ff171103c62ba820113624afc1018205033e15d41008063305a05143e7906b03f6043432b862d01be24c4a4380f10bca49eca734203840a177c109862703f6224400582030fa2037c3d690691349084e08685750402018c005821315922af42ee8abb08de08542508abf0162106c18a8b110805085600583d484270434031800b042610cc3e883d50b75084e2ba82011842031c88d41fbb05a065c0fd85df0a12189c03182050aea08040a282030fa10816005894a84071c7c8c78979248a24c20fdd82d032e018c005810d07aa15d410081450fa216ec4a541d39fca60847f6406780ce0ba20e0c3ad20c906c623b8519260906be19782710c7211dc28c81b12321062e9e1838b127d05f6211924a828317744db41238ce63abc4f2412193ca048c09082011d5e32740dd8a26824304847578c2a82430484bba40bb8176254a091c1230282002c0be818b017a2bc20c5c17d031602f45d8418b8592463c39387db0e3a45ec0be9069060e14e463f417d813a00520a0c1411199048e09188cd0246050695b89a68247603c1dd41218aca485c95a876a81771c444e289d129d2224a046c77f0281016e177802e8087031c27740418086016c04680bb0bea0102045c66d06c647aa020c45701163fcc7e480411cba086c7bc814f1e8e002c03b8ea101660484beb4041829e3d1c8e48ea102420104331408b8b9a174422d845703a605f40a7808b1c763d7cb238f2300ee048a0bec2111be5022eb23808b029e38547af91c90247486c741408b8116144410a8fbb03f642ac0aa82032d9e0ffcbf040bb811a016c22b845d0422144482380bb1fa2048c6f98e67038211747fe807704363aa47c080b30981048e22e8ffd0a22115c823812302423d4475480771be6399a05dc45d08b640f422e808d0a22115c82380431ffa0ddc22e87bf251607940a78f5123923aa409082f32df20424006408d88ba3bbc22b8ee700b608442fa81af1da5016e02184511dd2115c22d845108ba08448279043206e0ddc02d84c7099e0234751814f23923d2a046cd63042202cc8998f7b0ba23ee410b91311cc1016e22d8451206e115c821837708ba413c7fa8057235e00340ad8dbd0b5a16a48098f9d081e016c09181211e963a8c03b8e6108724cea02dcd6302aa02ec78282a70dfe17447dc404388a2117402d904f00b6115c22d845d011a08440be904b1ffa40f41bb818b255a46bc84e84c7040a3aa40218377255a42748d784c7040a3aa4109814f03ca056c7a88fd106a2406a109cf810b263e8c0bd81cf22921aa45e581c0840b35ac10880b32eae44cc7338f8104363f440f28bf48317116c22e903d1ffa115c825834f0116023410883e107fe40b4016805f0d5245240c580b302425d5c73384c11f02086c7e8800b03ca3e8c9ec82a725bd062e22e845720960844754818b0087010c73380770383053c7a8418b88ba022c1f0845b207a0ffc816802d00be1abc3cb905300ae3e042c1818b1fa2084c2e285cb1f7a164c03192e28317094c22e8f811d52022c1f0845b207a) (q (ReplayFast.packedGroup 6 0x35120fbc0ab02fe09940cb81f923d6018c6b441f581c215420bfc26502fe5dec07f86250c1a184c33686230c2213540af9645057635220bfc0ab0c26560a055c1e51a81025611180ab23820252055c0ab166a07dc5e78201135605fc0058ac50bbe293c0558c390bba306415081f48447441c04a40ab815605fc4d841f7a5860252055c0ab032e0254111800b2f92441c2f281f712963d6c4b141f7844602540558261287a065c31181f7248a081611c843f298d07de04a822306ce441c58f800b15565f242f2817f166e567497940ab812a01cc4d582230b2602ac1b381f5300102ae102809500e626ac11185932f92441c2f285dd03ea218c0558b3283eb025488397c904c208943378247046e41742e881f508920bc40fb4247a20e0984a1e822d086a176c30a857321d607746e4422584c250f41f192aa8447025403989ab02fe491c4d58247044a0254111882311ca441c0b48a15015617942fc92492a42094c5259459149102ae19582690c6a15749798f5b0fce1fa43f681a10336160438f87c70e5a1ebc3a885a321c602ac93c835506da043c25b82f6848f002cbfd4225812a4b0c5198223040301cc04a413d833e5192078d2a722ed025604a89af027a02544d589af00c6088c11282470bba0804078888b126226844c6830908de09d4a43963b10b509d6a3689af00e21f3c83585e5178222a42888b8702e2539a100c9ab0bba080449889af00c6002c400894b135226844c6824b12f20c5442d90a728c1092e31680710f9e41ac3e8871f00c6463c9ce948511520b940cd824a848f0254b214225812a08044d88a67135226bc1128247134a527428c83212cb642ea123c225008a091c00580e107aa0b6c745424784c60b72112d781012b15d40058225054e012404a894a844b26bc00589630aca16340cb94a91295085e2b2858b0b1a18940d6912308764d7c51c417f8092080209ec0151355029e053828281530a04a7240a78c2a1934053813d01520d8400a800b2cba0ef455a8a97154e5fdcbea40a98066004c053813d001602a4326880e827b00cc0058641014e04f40098b02827b029c005864115ae02a64c38032814f00cc0098217014e5974326864b0c5602a41088361002a04f44cc8015084241a43e7896f130a178c39497d50e0e091cb53413d802a2752054c0a70c9a192c00a89d5014e193400a896f0152029c01986150c9a18ac32586490a52005413a93bb018a52bc88c94a902fe41a43e882df04d21f3c39497290f1a002c34d89df0abe08948a5813c84eb59744cc4217842e029c326862b04ea0d8400a80df032e4ca4aa74275842e029c326827904ea0a8ea54827284eb19340538279295209d213cc2c9014f00cc0098033306e17bc01997050c8200cc294864b0c9218542f785d5001a1934b68905d0546542c4fa80a9040209e41d983c31f2a42dc811859d0eee53d4bc680a6854719043258033191a17744c38c4c814f2dac0538c8c842f004c01940a98066004c32089cd0c9a00544e440338c9a1924325862b042e597400a82a3138e264432e87d10f9e1c7c3c6872921920c140248b4918ee31a487194d300660dcc1c58c710a2643148d48bef08fa1e0c054859f2d4d0dce10b82a30c5619743e8871f0c9a0c1400a804916920b24a694305842e0a8c32680150016012457042a38c9a085c00a82a3001601244ab42a3842e193400a82a30c5619743e8871f009207fe06f94bd12dd04f62f796d10baa07fc20897d5027a13aa151c64d042e0054b2e800b0c92192c3158615054611e4024865d0fa21f3c3ed87790f1a1ca43a8849f0bde175420884eb09ca14443858321060a25546528b6110e632145fd94a92ade3b9428e83530396027c10e81fa860b416c5748b5117e647dc98e826925b24c4a151c0490716277a10bc21707160a8c320864d168a17740248b6a8547190415186151886177463c83050b190a8e151837304d218541cc858b0b1a0e0c0cb92a3216d0e661cc86412f150e6632089f086c3185430c83608547192c3208c4d00925e0a10bc3730c8219244fa864d0c9618ac30a950b0732085c6368b5504d20a8c999855d00923232151cc4d07060e3c2c58c8c842f0e64320864b2a16193410b8b4b16ca2d745a283b5093a1ddc3c582a320b50ed61c1838f242e2daa10bc3990c82085c513862b0c8219244fa83730c96542c1da82170aba09a428983cb05471044bba42178c82273432082170092327210bc3b506e60e64320864b2a1619244fa864d0c56185428990cb1136012443d83c10ac2157c2f796d10baa4174208800d0546435c10080c9018a01a410b8b9501590f0662f851304d2568c99992cf07950ed61b983990c82192ca85864913ea18ac4e38c59076a15740248ca6876b09a49998383071e485c653439980920e64320864b2a160dcc32489f50c9a18ac30a81bb0bde5b4410085d520ba104400683c907860f047cc903d16ca0ed465343c996aa3234134848487830f0c15190db1f3232745ae83b58b3a0e34134933287330dcc320864913ea193432589c718da2d2c6398c7904d206ec2ae854504010e2e30a8617274219fc93043738c82002c1b9804916050dce00586412e02283a1b0d2370d0248ea1aec1c50d190d6e824905109c23c2219fc76b257908f6a80823c861b463ca548b1685bf) (ReplayFast.packedGroup 6 0x189431182ba80bf00440558471001a00a401c866b0c1a184c30885f902be5dec0ae967f00be1b3420587710ba234d468d8061212a34ba02fc00d02ba00a4306861109ad00a6668801101560ffc01c800d1aa634d46b492270d5e057c38d8d492872054c687401199a2003401c86250c4e00440148d351aa60ecc756836f0996108467193932a0233ec67680fd1a3500a611c80948023356c0148094801b334400680950022356c014c3ed1ad10046006809519a2091c0068cd10156189431383b3087a0dbcba0939319c633b403b97911a1d0036008800d015611b41f08cd1009e00e431286270c52359c69a8d491ab6026c121845b04261aa420591d92ec2017c16082ff021a00a425c8d0f1932053c6734041807217e2008c00d07c233440ad815119f6359c6878d5b022646f400886a8801b334405583ff008200346a98d69007205440ab8d3508da19ac30884fb215600b430684d5007217e491386a9229e33ec6b38d0f1ac2341408984570fbe0b0c15387b91a4d00366a480ab07fe354c6b480391a6a334401680ab0082359c30686870c22135401c85f908da11c41f0866b0c4a189c314809b0486461c14c821108ae17b41ae800d1a3213e42c18666808300e405583ff19a2056c0208d371aaa35b46a592270d5e1c6ca1c814f1a2101060558cd1021201040a78d0c808302ac668803901d20f84088802d1a6a026c121971300820a62088c3ff1aa504261ff8d53007234d46b4922702b61abcb9e8d4881fb086c08840ab807217fa048c5e103f5020e094844480c300e404d809119b100e60558061012a020c01c80fd022a503c0848cc90bea074208ac0fd0072020c03082610bea04546658d5903da07dc09b41158072018407e85f5010602541f48201199d03f604181ce8073020c01c81e703ca331201cc0fd00c202ac1ee80fd0072018404a86250c460454692826113ea170c53f4115839a020c30785d519aa020c0558061235e332c04a86250c4e0fa4112817f199d03f6a7d860f015601848d785d48107018405581151ad2018404a83ed1ab500e6030809501561894307860d0c4e18a41088039038a07b4a8081df2aae0f6c11b4039842203f40fa803919a2018405580832e820254123cd5304730fcc6b440838072018404a8083238e08de12c822527d6332a112c3e507da3322041cce519be0fb465a403983e2089466d80390105089630788d683eb08940fa820183e234fa0fac22501fa07d403080950402333c6ac83ed1ac9089607e81f50422018404a81f70f7a08060308ead00c237a404a41f780c202ac335976703ee46bc756844283ef07c469e81f100c202541f48d4483eb018404a80ab0cd618943138ce103ea33741d9883b088e337c1b883eb077200fc65a41f580c202541f78ce483a30fcc1f78cce81fb03f40e84137812a19ac31286271ab20fbc1fa8d4f026e332a0e8cd5b00c202ac08ad1af1f0a0f7207ec061012a04541f683e707d6358c07e8d56822b04540e7ccd5039b07c46a2411580ea018404a866b0c4a189c1f283e9022a35446678137876614fca09803f13f90456030809507ca354c07ec0610c4a183c31383b30862235a030c6250c46189c314806101fa35040f88137022a03840d3c18f19d90456335866d0c4e18a46898cd5022a07d209bcd690c46226c031826523d503f607e80610c1a184c0a8814f059a07da07ec06103ca188c1af82f30c1a184c0a7815105a50186bc280ab0cd6183430986230c22018417080fd06963514166806302be0a7c6518d4280c30994034810d07c202ac3358611026e07940f5806102a2056c0af815709f6069cbbd81f8834f057c0ab83e11a2233f46698d6d1a5234746838099237600ac0bd86a90d561abc8bc86e10d421e5c15482ad044a189c0538015069a069c17a915d2655018608686270402018405380151a921894309866d0eea59141858cd31a5205540a68cfd24b23442030c20101561834309866d039a1964343815d2c8a056411b8061197a33c468492591a2901860308cb719721dbc65f4061815600ac03086a92292074467f8cf3049a05eca0c913f039e08e467c85930b0647cc67b41d180560184354914903a2342c6958d01013245e42c082398c4a188c5de8323180908de6638d4d1a1a345c8dd86af0f2e08962c085ca839b189c31286130cda188c0e681532c8a056429d8a5d09ba331c6a68d0d1a06345c8ea8581272d0736309866d0c46352c6698d291a3a2974015817b061601840aa86a919fa45240e64201815619ac312860d0c461844288868703f213ec0a3820114ba353468b82238b0227c2100d26101bd07e631286230e6104de13280ab0cd6189430686230c2204dc0a8865902a6053427d8731040104de132806903f204da100c6250c2619b43118d3b1a86591415d413794fa34ec312860d0c2619b43118687026e055418582ba83f301a4c1741f78cd6189433686230c4e18a4070887683b70cbc553417f88620eca055c0ab021307c46a040ab84ca05fc055862303ee226c100819703f247ac08480ab0c261834132817f0c4607dc44d8201032e07e48f582d30c22076a100c60d0c2635048f581eb197a042467882d30226054468441f7815605fc13281f70c4e188c130866b0c4a19b4314820100c60bcc0fc825d234a21da100cd1f03d6))))) (q (q (q (ReplayFast.packedGroup 6 0x278cc1680828117023404589d113c6278404880cf13be177c2ee86e31272140c4db40cf80260242041c00b12a6020c03c408b8116024429e808d13c62d64005865d0fa21c7c4a983e1021a49d436880c321c625aa045c08d13c6002c4a9808b28fe2712046c661011a27441f091c107ba27841e18fe90b7e033c33e40918016254c04891070122048c07880e3012227944ee896b112609a419593310cc22742078d38f0121038e02f89948123017c4ca89dd13c603c407180791302024418e893881c703c44c0804913ca159407e80e321fe1f4438f82d72a8226dc2f0893881c703f407180df032e26dc2f094a912720c744b540e3938a038c1de893881c701244f2811112d6303c07141118aca4ad404a804913ca43fc3ec946713a204267758aee81fb002c4a940f18016254c078819713c6463c39387db05ea01c403c80bd2bda2792078c9e301be48e403c880b13be03c42ef80a704962792078c07900e21f3c83589df0bbe24e402289d12bd6279409081bb0b6a5bd44f085e50dc502ae0098bb081530034b9d40918bbe277a02fc05f03fa02444ef85df127102461a1805e811b01cc4ef404380861e72045c0c71389020e078896a80bf4b0c4f1805f00f300544ef405f80be01dc96183bd212d017e02f807701be065c1de94a90d6501de95b8565077a550410b405f80164b0c5498af5002a2bc41de805f00ee4adc10b407780160ef403b8a0680bf002c02f8ae5077a281c75c80778bc22b3a02fc00b002625541de8a072cba279428c930f011a2b748928aa30bc254d4567405b8016016a01fc277137500e600c803f0c2a00e400580df032e01c43e7906b0fa21e3438f831d0fe6199451f8b810c1211f4b42403f801600fc020c3170416124a01fc00d0032037c038827b0fe6199401f862108ea1cfc51f403f8c36062201cc00d0cae037c00384870ca611342b38047095900666c486730052005400c80df0072005418a8b5b014e14342f785392b6206ec5a88b69012a0f0c23e95ad0f062d84288846f0d1205442aa4019801a17bc053800b007e14348909245003227fc30b8282807f00a400a8b412142176200ec20d050252ac05440198ae6007400c91d307520c7a014c2a7002a266415380150016255c02085ef005200fc16a80a7278e030cbba96f10dea10c430b9402807f010406f803f0bde4284b7896d30c2a58f201fc3bb008100a601f82a7002a00a44f9405d80162c12014c03f00ba14e4b728411054e5ef4053800b002a46bc1f0802912ae279c4ea906929521f440cb878d01be416c20d812080530ddc294802921550176153801513dd0106153801513e600fe319832b00ba00fc32d90712792490c3e787db08ba1ca43a88353048a027c03b403f854e195c03c82530082017c0e385f90bca17b47ad8197007e2cbc04a4041854e0054020407980f2575203bc0770bd501e6920874c80ef1d1c3cc82150512014c157405d854e01743198077112a57542f2874d0fa646742e09705012901de005832b054e005431995bb012a170483893c9248617a42f3851102c6027ca7380df032e45dc569883d012101761958633002a195c02e85c1012a002c4ab805f038e16649c48f5b04a6065c597405f865655bc352932480bb005419586330cb64f243e887cf0e3e41ac4f3851713be17f40ff80418016255a01fd239002a2e6a01ccb6d2b6223342e08b6880530e7c02e88bf0701009604f81fa801b00340204011823a010c36d400d9a82003400886250c46346c1118d68801b07bc00640119a8200340088163025a00946b48627014e003402b86250c52018c3dd8c7b12462c145b680c7023a1b7c99240259ad200946a085e518120034008812d0c4a188c313862900c647ac01480390106069a01cc34f007234d467182430fa900a600681ef1a3500962f28d4118120c84006801103de04b404a812700d64de4012803f03d200a40a7801500be170403b8d1b0072022c6998cf519d234841c280788117090c0458d2319ae0e248a8408b82f65e8c37e86a127e1017e01c8ce51a72347c69596dd19fd00a63068613029e0b4a008c627014e179431480290a22017c045912f30060044055408b815600a46a0800d0072018c0af8069011502ae01485110c4e029c2f286251ad21a9c2f68b7c80ef189431385c30b8217b463b40618482454202fcd4100be33b2014cd410052017c6768d691a82017c313800d0c4a188c314818f024a510202fc00d0c4e18a409580e0805300a431380a7001a19ac312860d0c22025402f8d6700c2354c01f853f077246dc01084d106b202ea030c6270c4a358c23289c7071a279a02fc627014e3504006866b0c1a1844bf2847300be04946b48d6709aa018c26681f880bf189431186270c52069c6b440298cd6154a008c069001b1834014923d0c2600a400680110c1a057416980768053057c0064011801a0564008805f197203f401c8cc3001a1834309866d2c8a057c0ae8153198e32ec1b18061059a07842fc85d1021232f2008c0fd0052017c6658039198600440558471001a0f843358611199a1b3422a836b02be054c25983c7198e32ec8b48243013e22ca07ed5b1013a03f2084c709198103f6307810880bf183c02f80fd2b62042682e96d081fb017c03bc00d0072184c336964502a6057c1b18d4900c3) (ReplayFast.packedGroup 6 0x7e656a8170814302840a8810105c23b1c0a9925e82df023c00e8272814307e40b78015014107e600a834f012107de43c805e83eb0e2404a41ed841653020f3d3ab000d078e2ee890a83bb1774574400d801a0f320edc00d22ad074e006865083a3003450141cf801a1cd20e6c00d29bd06ee00692808357003495941a7801a418a0c7c00d26bd06260069734830f0034aa3417f801a4db20bdc00d20e505b6006917e82830034310413d92fa031c4a341259b42260a00ed7ab003903ae31f82b4803b002c0758125003a005409e965d012104f6092920f192a007400a966f255e017c1cf850d0e6219743e8878d028103aec2a839f0a1a12a40b68eb4803b615444d8125241e325400e92af00be03acad78b2881d703ac4ec89f9027a26220b8c00d0ce103ae4c18b6519123754656401d88d64abc90781bb0a7604940b88ca32a6a05ec0758207073e483c00e820d08da0f44b2681aa82f70bcc21781771e5d05c6006850d073e049400a935f242e02420a0c9e7217a117c221841120b2275209ed79312e504de7898ef109c23c3a092c46d026e0e7c286800b024a02e209bd20f073e14342218419305a0f7ca4d41258a1a0e7c03482e1307212a40ea830f05950456006861b2659044604a904107ae074a073c00d01f6133c87e407f8a0e017a025c6050c5a18cc1458a9a8063023c2b29445011e48e407b808f242e00c403f80a7001655a483c804b01ce179489180a72ad248e40cb92170706004c0c6865d00be1f443e7877920d60442073c565247202542fd93ed01cd04460539401138e4f945d4404ba42e0e0c91c8013014e10c493296250bca0c5402f865d0fa21f3c3bc906b2802271c9f289ce8063023c2b2923900fe044402580952fc23e1493291ff00625f048528115011d00c62b28095049e36d42fa80308223485c047407f811e0ef404780490222159491c954100fe003404781110cae04940249239242e03dc2b290792a465504b33812f2cca419404a95630c42195409b82f3049e36d209bd7f501f659b40ac84d8824b1594aa08115802611ca088c08f2562023c0098c108217518ca0084110eee49948358fb081ef15947c285ed0eb258fa047c015011d02860148b2a811f023c048c02912dd023e173810b022a023c00a965d024a1f4438f936328fe2de2047c08f002a59744f9408f801a023c284811100be005408a80f7021643fc3e887cf0e3e1cdc86481232776534c061927526be0244861851f03c5024653580911755023e00a896f012a005408580f70222017c09b965d024a1f643d087cf0e5241ac3e8878d0c6609a4b9480a1027a27cc28b9125011d04f638f94d30e6e32a453c80911305028604a80150216044402f813713ce0bd413486332cba005409287cf0e525ca43ec87a120d61f443c689f3011f145cae693e5306a4a84a99833108a6118c050808f0eda452c8ae84e909ce120c20a4137acba005409287d10e3e22648cb93bb00be00545b08b172aba145c189860904ce544a092d0ff16250486244850501be064434f4111891204445b3951f04924a7a08ac115002a0444b2e812302420c544c2912513e504862888115022209940904123802a25ba090c507083613f40ab8732822b597400a812113e6045402f8517306a53843534121acae044606f8197002a03dc151810a81ef042c07b801501be065ca54896e81ef597400a811105ce23c44f989e701ee017c18d91372cba00549b189f321fe1f4438f877916f24c7c08eca7b00bd045600a89e681ef43fc3e7906b306a03dc9f24111801a0c6c00a965d012a2c6c33895e70a16017c4f9862d139255e44dd410b801a0b9c00a810b14160994b2e8b05152e025408a96eb160217042f08ad30a16464c9af8110822b282c4aa82652cba2c14b758b010b82447c3e7906b0bc22b4c08a8a8500bd045618a81db06e9042e13282e72cba0054582809506365bac580911f0fa21f3c3ec877920d61e840858955150a017c89b837915c22b4c1c484610946058cad993628223298c553410b801a0c6caf3805f002a29c458d8ad30fc22b82078d41f03b9039e0f68db481c7061c07340cf84d20cac39040a9a31e09ac055409184325d72046d2570129020e006852080bf0244041938f00be0232048c05f012202a40678c9d0bba182c62940a9a71e020a03cc38d0129017e00680cf01c6017c03c80a713ca024429e8b591016277c2ef85dd127226dc2858309248a2784172898080bf02440058111001601e402f8ab1014e2794048801500e21f3c3ed85df0bba41ac3a88a07159e11bc28580a91546589ca66939c80f3002c0488079002a01c403187d101e2037c0cb95c901fb1c7c3d385bb0516030c30382292641020e041889281e30244284984e81571f6c3a887d10e6e589c8d190251d0d01e6048800b0222024400980910a12020c4898079011705c46124079801a01e403887d10e3e024406f8197231e28fc92280aa81070244005810d0106025407880fd011611ac06f810b13bd022e07e80f10122022c07e8091001604460098af081fb020c04a809108d60502078c0f113c6020c090809100be002c4a989951272004c883866113be25ac09e89d081e3020c04a9503012102360678a748117004ca7f8c708107022c04689e30122020c2e189df0dda48e2041c08b011a)) (q (ReplayFast.packedGroup 6 0x1941e9408f802a023c071896e80d303f408580c30fde00544b7808f005201a40ba410b802a002c9b180fda8fe000e00580150006255a071d5b90051000e1de80e30006159403887d10ef2002c2c5838301fa253a001c5651ece01c43e7906b022a18b400580df035a162c001838304f65a3cb5081ab2535038e018800b0026255400b80df035a15947b381150c5a029c32b92171ec20e5c1c1968f2d4243fc08587d10f9e4a6c02f877920d6520433b84a3093a000ca2d80c30c120524b3696c101c603a4388832126290456053800b12b901b603887d900c6519c03640fda802127402f84750461034e00a80d281b7142c0c740b1802a2e845b640ab802a279a051c22b01bd02769e0809480df00740184003ac4a000c190820f1c6a19e201fc511007b588c02f4017a56e00c200ac5dd007a005c01f806f013a028c18b8015008a4afc0558bdf17aa2f5cc0e885a815704d4051c017001625ec00b80a31299027603780170016597455680ab01462dd2037c09d002e25ec037834f015715d400c406f80de005c4e0409d813a028e00b801501be4654038409d802e002c4a6406f869e1eec00b803d0aea195c01f8007233a1f3c3ed906b0ea201bc9ce8511013a028c00589552bd62b32051d62702c65d1204ed19d04d602acaf7406f80de005c4bd408d813e03f2037c34f0f76005c01e85750cae00fc003801510b60c8427190710bca474cbf5806f00be5174ad3406f84f6060ca8b80de807b0054005806f00e21f4401e81970e3e005c2ee8acb231e036c5c8406f80de00f405380170bba02740468ad8813b01c43e880a3007a065c03187a700de177404e87cf20d61cdc00b808d01b62a7c0c280b10b0e11c40c540db863a00fa046c06300e21f440cb85dd002e4e64a7f8383071a0234446409d802e263a037c0a3002e17744c780170bba029c4e0862d002e00f40cb806300e21f4404e85dd007e1f6c3a887d90f421c7c06d894d05164e6440189b904de09b41c8838710b63c840b38321137a445c199806f048a0a7206dc94d00e21f4438f918f12f5027600b85dd136500f606f8017802a00fc18e803f002a01c43e88063002e00f40cb85bb01864e641c186d7036a027409e8095071a1c7c8c7897c813b143498b407d87b646bc7c2403d802a1fbc01f8261002a1b5c08d813d00fa472c08a803d0a1a5f9441c407d807e046c09e8017050e0054c1b8115008a036a01ec015007e098404e887d305a1b5c08d813d012a005c14380710fb21e843e8871f00c604545c180450a1a017c19a803d1c7a117c4e1827d018612ac0e09750807b14340bb807d017210b4bcf80c30eba09f4b95803d2e5904f6236943d007d04560538017050e005401f811511c6600c09f808b06420c9c42d813d110d04fea2489c6822b005c00a80710fa200fc2dd819710fa01c43e8871f232e25da058c0710fb61d448d194d91151005e005801500e21f643d0803f0dae027408a8ac1083602c44778955027e005c03e83a3080e2abc9f3809508ea117c9eb854115c6146456d413fa4da08c208ac015007e0c7400a803f013a1b5c09f80cb2f7e04540b6815504b505b601f80150016046c04e813f01965efc0bd8955008a1b5c0b6834701161794190940d0ca6008c8378699020e5b34166416d80e21f4402f87790682273c2c29400827f046c0058015305a00fc03887cf219241ac031944d012a257402f816d027e2aa4b058aa082db2adcb058992827f4e7409f851130962b9a08dc01501470d0c01f408b80e21f3c8358063066642fca2e85e503ed00fe01f801500160b6c132802f01160b740b9408b807e0054038808b14ce099416d87d90f421f3c835806301465bcc542805f0a0e106c1ba832106ca058c2a4845f0f3d028e00a80710fa21c7c05182c9231d028e01f80150bbe0ce43a4408b8bbe00fcb2e894280cf13e402f404dad9e017a01fc00b00ce1774026803f1fbd019e2ef803f125a177c05389430bbe24a400a80710fa21c7c2ef826b231e02ac497404d802a037c0cb80710fa21c7c01f85df2e1e08fa01fc5750116013400a85df0236019c02f85dd062a00fa033c06700e21f6c3a887d90f421b7403182a705ea00649508a43014622d208dc04d2de503f612281fa814749549b3957b02ca0bac0518243273e046c28a8336809b15d400c801504f6022c0ff865301fa49d4a9c9041009a03740b681b283ff022c07e81ff062a12242ba80df2a2e002c14d941c83ff177c07e857503fe177401f41ff80be007404a8421002a01c449b8943001f1f3c864906b0fa21e34aac851f001e094485f40fd8a5a022ca8e83150bbe017c00a80710fa21de46cf931f1269022e0ff8207002a022c07e80de801f11f4bfc910b001e416207ec3b73071022e2ef82150016065c00a80710fa2018c2ee821701fa022c5004217802a0864c1682168433002c2ba8197002a01c43e8823f0b76546401c42178aea00542f882e100c6006418a853b1ffe017c53b85172b890806100844a842b07fc103c5df1269080637d8dc683ff14b40ff850b002a01c43e88779062a017cacd809524fe054c91f41ff8bbe5bcc2ee8933002a01c43ed87510fb21e843e8877900c6126c053892f1286059c18a805f2b364354a008369306906ee1538a4d173d038eab197b30376052433780e30ca9) (q (ReplayFast.packedGroup 6 0x4632014c003001e037c1d6806a8033000c00780df00de0194005895f003a0f6c0458094801f003c014800b000a000c2848017003205ec8e5924908de1e7c18f81eb03be17441a286b8803300c4007802900e21f3c835801300c6002c00281c5002e000c0c8983300720484975805f257e044418f81eb003217e42f280d32ab21fca01cc00f0fde00a2018c00f192a000a014c04b0005003e002801700060054007802902de018c00788a50119003e00180311d3e00c4002806d001e01c43e790c90fa21c7c00b804900c6065c00183a50b12025401c828b04ce01d40bb9357305a4a7c7a7805f05d25cacb98960b0bc226d203ac003001e065c03887d10e3e00e4145806305c2001403694db00623a3c086826f0522599c15381ad2cca126c832812f01f2089c76c8075029a3cc203ad3f723b500e600185890062001403694db001e01c43ec87a12cce012403182a7035a599424d800b12aa41bc09781d1014a00e403a810d05c203e47478ed9019a2574364929b229e476c9424075802e002c007806302ee0ebc7a7403980c63a9a018c0032cce06b4b329065242e5fd4253800f00c6000c32b84ab0952024c7fd400f800649740184005801e005c00180750cae037c0db80070352005413095030072001419696d30cce14ec04882e11ffd00e6007950304c200e400b800300ea195c06f81b7000e00a400a80632da61dd40584005801e540c00b8177002a01d406f81b7301a09841f0802904223cc479281e103de3c6c6cd82412c52026c002403980ea0102007d701000601d406f81b700720c6400a807501be06dc001803100e21f4438f81b50352065c0059065001e1424050832501860a444ab400f800600c40388017002a01d406f81b70072017c3ec87a10fa21c7c04a8657000e065c005866706a254cc0078c60814301d400192bf01460cfc2ed403985fa005c001807501be06dc01885090a0a00e203ac00300de018c03a8ffa811711bc6da407580ea000c03781b500c60a9c00581e103d607bc04591b92432056c181408b800601bc0318075003a0254022808b03de37b4286801700160df49dc85f303b5023600a8017301a6132045c00300ea06a4c1c407580061434046806f00c6007402280a100ea20ec05488a5011502a6001801d214a0252045c003011601ae00e806a8143000c037806301523994001801d26f20282054c0a9000601bc0458b6720de002c17098391c8a37340ea9121045a1dcc0ca92070f9a5aba054c0030a1a0234037801d008a015c89080a90466028417081f3307102a604a883b16490286001850d011a2d9c036806f003a011404a8017002a47c4c06817707ae1d72046c46f000601bc22f807100da005404687d90f42005cc06854901550236045800316ce01bc00e804507ae0234bcf838308be01c43eb876300c602542108211021a0b841fb83fc811b000c5b3801d012a01bc286800b2d6612c405c8617091a0b8429a811f1fb9022e001806f003a011404a850d0016035c1d6975f0f8a185c30f81d280db4ac400140698912017a007c03100e2025400a800f1895017613d8140802f017400b831300060ce401896a902f9017600b83390062017400b80032a6a099418981ed04ca005c001953501be002c341806d2a8601a2036c00b002e000ca9a80df038a0c4c3a7980680d3000c00b8339006254d4034965d0cae037ca8b83a7250e1cc435387f280d3005c001833900973254018401780d2017c00194ad00da002c02582db005e099400b82dd178501a6034806d83fa012a034c00b00960b6c017826500d201c43e7906b2cba0b7400a8917150a248a034ca6700950196001800b0301012e001803124ba012a02ed6eb2971012e32b8015002e000c037804b04aa153a025c0150006005c0378b990006597403787f304ca0cbca8240178006005c03780df032e00541de800b2cba00c40829327163619743e891370e3e5a8c333830d2d6a257200bc017032e0c6c27a8002802f005c99b81fd00e21f4438f8003008a5974005801506a201948c78ae900960172032c01703fa000c022965d002a2eac5df804ba93a0c84b9140178006011424c400380060ef400b40038096005444b800329fe01b2025c017077a019400b8003002a022c0508071102626640258069011902860148122811b0c8442d89848117029c00a89f280cb0bb489d80168097018c316801704220ccc2719243222e1174046401780ca005c91c81972952000a00bc065002e48e40de81ad032e022c05380630aca000c02589c7169a286431680a10516182432e87cf0e7e1784835805f145a2ce2050c01700c6029c5a687270fb643fa025c065242e0e0c02587250e4e1dfc3ed86028097019400b9239032e485c1c180a700c6000c005804b0516182460a401780ca48e40cb8017014201c43e887790e3e000c0548383284902a690b80648143000c05380a100e21f4438f8065001648e40cb8291114a600a050c0650116271c03887cf20d61f443c6871f0006002c2b2923903fa065c14586091702017c0c689b30bc224d200bc0651256178400b8964811f0914149408b80260196032806d802a2722034c7d10e3e02a2032c0a7002a042c034893d13e603f406185e11026279c4dd808f05c2022cc16832113de01b44ea80a1073649a45cb813904f6) (ReplayFast.packedGroup 6 0x3fc2b64047982200d617980a8805f198424380352472011c05580130952024c01780a982ee02a47964047806a1d0c1ce80d1025e48e201ac05d094e011c2c780350c2a15a42b197f530461a8a023c0b70166129c02382d0816f01742b684a70b15017692e8661003a04140514045a20e063cb32818f00ba4e94022805a80bb0174775818e80bb172402e80d101c501763298487016e063c080856d00ba5dac75c8045250e1f740e640e3816e063c080856d090e194c02e804524a6038c0e640b7831e4a2405b976b01a20f3c92940b7831e4a24005865301ba041c05b8b312cfe59420c7d103008a02e605c806e831b008c106958b0bb5061696180d32586230406f40498006177c02441818016006209cc1811e823d3409c8d948303060409f81431b3506066c8813d1e8905d607b91c1004d03de07b83b1075a05d20bec0a301ae001a07bc18102fa009c0c28003004e05f407b93b2830b15d4b9b91fd2c623e12033c11100cd0606183802682fb0e9400e817581465ee4013405b811601d2013c02700b6009c03283ab00ea009c03283bd01171784037405b803a0e9406640278116016ca16817508da05f40c08027030a06340bf8073271e2eb20c6d2c308da17744c7418580665e94236800b271e255447d8269065646b486c81110e561adc255402782fa05d423680330116316c9618033004e267a0c1c6cd00cd009e9c78175258611b420280730066016c045845f2f3e1fcc019972b02ee08441308d9721ea3854791802706521ad20c0c17d02ea0e9c236942d0cc200cc02d808b13ae06042ee8c4e830319844e986612586264c195845f00164e3cb9680c1022212ac06e80b5241a01320bed2c30cc2016c045817c82ff146419582be82fb01cc019845f00164e3c44b817d156a2c144aa8ae906560b1a0bec18113a905d633080730066016c153808b08be002c9c786c302ea05f40bf81831216248cb34888311d2245c134851909ee567c9c581c72705060e0198183156a2c144aa8ae9065654fc09180ef2e9e1fa20c1c63d006609a40c08993190a323c19581650d7e16648c14181806627cc4f380ef04d25b0c195899882ff275c6578ca51602247c601851904d203bcbc4417d800a275c01989f713d21464b9885470f3641aca1b899a80b7441c961805a82eb0bbca48405b80e625bc045805b271e05d4330803320f6117c002846d02ee177459d8b471642232c0b280e50b2e3d0a0bac07316c2001423688d480b7022c8838b6300662dbc33089d70a32117c9c788d100b62cb4abe879b0f4a41ac3a894f92eb655ea0b7c0c302db01a408884aa811711c4045938f011650b40058509002611bc5bf4167919e0014468408b8026019605280050005018e04580630a2601920b1c11f00fe04840ac806680bf01fc08f805e82930f841c9414787c216f204ac3fb0129050e1f4809482830f9c04a413f87d6025202cc059012904f61fa809482730fb404a413587de0252092c3f30129048e1e1809480bf13f402f412189fe017a08fc41b00bd046e0a3805e822b125c02f41118a0a017a085c48f00bd03f6039800e805f002c01740a7814e31ea07cc05105ed038e19d817e8177177c03b8002810b1774071406180c207c43344061a71e1b0c25991070016117c01990d10cd24b0c213951f0c2e18640f781e92fde00ecb8e80dd2d6612a495e8085003e02d420f866f00c20c8418587e280c312cc019853b01763f3407e80f9206a3dd47cd90211cae10a403040fd93d20b1c4fb40f981f2166c0dc905081f33e7c25c8ec0817b088404a4033817a00cc37a40b18d2a0252019d6d3069217d434496f10c32591433780b10a6e5dd40e18617095200ca076c1e311f102f675780bd2e0203e407680a281f35c042f780f90b6e073a07cd7010bde02c42fb81930506070c30b96b3006502769a9809c81e704944aa40b18bde02c42b78531084902c675780b100e9037e00980a281633abc058404181be0c5c890804081bf037c19e80cc81bf513406f80e3877a000a06fc095062a017c105964d014a16fc2ae80df001e03540cb85870f561dfcacd40d381a60b9c47880ab005e035c04a831b04c60ef405080e102e2038c74c83b3088208f41b7843b28a607bc22c40e3812a000c06fc38d001d035e18d92bf01a60c6c890829681a70ef4adc80cd8006177403a40b98bbe000a058c0130bba000e00189f08157000c44d40a9800610ba052c00313e9028e001870c8143000c9f1409b800603ca048c00314d902360018a5c8117000ca9b407b80062f7203ac003137d01c600189ea80df000c4a0406d80062902035c003150d01960018c9280c7000c656404b80062e72024c003144500e6001899c8063000c4c44029800627e200cc00312b5005e00189d8802b000c4b9400f80062732002c5bf0129000e001800f01be16ac0028003001e037c3f7806e800b005c0028177002a6034001800f01be01bc0318f4e800b003c06f80030a1a0014237879f0006003c06f806f0016257c01483ad20de005c00c9249000a4afc18f83b70ba21734b1881c1034e050c1884029801e037c005800312be01bc032801d07ae11bc04a850d000a112c37d807a8033000c00780df00de0194237801d012a143400280191fae46bc10040198006003c06f806f003a0eb4014801903b2)))) (q (q (ReplayFast.packedGroup 6 0x2a2203bc039165501d601c8a3c80e700e44514071807228d2037c0030cc25e62036d1c1000500ee120859b00761c3a035c2f10005019eacc854880cb00e40bb40638006044403484a9072a1efa030c00f000e577cc0a400d801a000a02ec5270005016e1718002809719840014049a20e000a022c079263101060c58aec807f10dc4aa403b8e0a051a01cd2c3000500c609e856a8023031c0084015802a57fc48e40158a3e0052010c07f0241007e803900d0282375a00cc00f2e36564425540158a2e2422007c0030cd2001c00785ff003207c400a40198006003c2ff866903e20082007c00321a2143400f8073258614240148177000e044475786eb0c8e18643378019094e1b0c0ba87c1001e372c9d38bc28033000c005845f003e00a486886430c2a19a475781110a12143400392c3084e2c3c00c81a3013a562c01d806101ba275c05a800300e605dc33785db041e559c19098190dd604dc0188c8514d2067c4aa403181821fca00fc00321a2185c00f8668801f000c75792c3069a003c0aa835a80534e3c00140218006434432180072f31007e00f800325861424178817705c6129c08890d11d5e1854a1e86c30f8205d41308703069a0c0a00fc003000e12a4b59800b00360bc4587801921a2190c04e91ab0ec1006e33480028033000c0f790d10c86027200bc0730005005600190d10c8602c2007d80b012e4062006c0730a01000e00683bd00050036001800f2562016a001c0cd017200cc0208003001a00a41938030801b003401c4003801a00e4019804100160064007800700d600540318003002e00a4018807108fa18dc13595eb260a1f9c2bc85770af64e6200ac00f00d2143408f802102b20482006d6eb001e003492e801d003500360c2801f001e035c01980072562000c00683db014a00d403186eb002a0a9c16d8feb0246177c0484015801e007c0199535006a00fc0528123000e1bac031800d07b600541768fea807f003c0038016806b143400380690069005600a80aa806b047c3668021823e00d200fc1851821006e06b80a2801b0034176800f0916008400d82f923cd006e01f8571001e122c0038ff7001e00fc00d833901ae2c4200dc00f073a2d9c019803f0ae2002c0038655008a0622006c03f0ae2006c00f80210016003c003849916ce00cc32a800d2f761c0c587839d0145011638180a2807f034c20c837f014500d60348066802b003c003802900e2005400b97930061004e23b86370d39003e009808b001e01d2009c00f008200d4069800f0026021403d4013801e004c91c80cc8027003c019819700ea00a42ee8013000600642b2841321ca0d5c0524035810a012a009c5dd000606fc91c400f8026000c022803300ca0bd4036803501a600fc046804900ba0054007807907e201c202ec00f00da01c40098003007e0054032800b0032012401a80d3035e005c02e8038809300cc014403f806600a4024803f305a0292024c065006a034c1938038807f18d40058019006a034c036806505ea004c00185df007e01bc33d87e70fda1c7c39b87510092482401c83532c4e066c8fc406f8276144402f851700e100fe31a806500160064135806d05f61cf43f68071232230bc33d803f002d01b6009806b8172026c0bd4065802602e4020803080bb53b401e40458026000c2ef944d00dd00d605c8013877a01dc02e810900ba011402e803500660d3404692b700263a542b2876507b202942c680fd2c4a03c407a802908224bcc3f3878d28d201c202ec5650066004c95b858b15de4b9c07e838300fa01c4035806500b901ae009803300fe047c08a818280cb018c37590e90286414202ec0630dd640e2024d18f0061011e2888517007901160858162806b011401980350026000c02380db0092177c035808300d901260098048808f037c01ac181000e00d40238287014648e42b28285032e03f42c582ed070602849ea4047806a02ec0374035808a00540198181050e001c259803500de028401c802900e204342ef80032472065c07e959f1eb6033c8ad9205018a146c0474035830200cc0148007001e438c037871d20d618e42f085df00ea000c01a90e30e4a1dfcb2c85df0706485c001404580de177c1678002806b00f408f8511143d00be13486390d7d001e07380470cc214e4054802f00ba001c0328003008a024c51d80353072075c0d4834d011a1022054c6610152001c24380472d6603dc89140a9890e011c286975f16ce5acc9d5802f00ba198400380650c9e011417980d901a2061c0fc40078cc2039c0698661016e001c07381a93072011a003c0e70cc2038c059802f000e032c0f39709015236ca073c02f0cc202e2071c0e3016702cc22f912281c7198405bc04505e63fea059c00b0cc202cc023904d005e0114237825f2e1210c405b805d005e5c242a584870a1a5d7c6d9820d2bb502de56a9120816700bc330800301a6177c03740a98412456411d84390bb5024e33080d6808f00bc330817c805f00bc94383b1005e4e9493a805d0cc2011402380930b12093c054864f0166054cb1640b380ba599c049848709aa039c26840a9805e01749d292752cce011433080470126162412783d9015209fc09840a980ba00bc93a9667076249cc08880450cc24e9402380930b1219bc07d958b031a04ccb1240938b1a) (q (ReplayFast.packedGroup 6 0x26004802580021794024801729c60372004c5930bca00f2000c00b001200042f2802529c6005c04285dd014500960048001002e02142c985e5000a00a406d88830bf200f409f813d1f4e19d407a815102b6602a004c04b0002002c014888300120cac2c985e501b617dc2fc83dd027a03d47d38157017e2554239851700bd0026000800b054e19cc2f280291106012c00b94e32e0a25540bf81dd023d000600480270b421664000855d04d20a9c31a8593004a19d4155802f0f8e1e142618050805f00dc00380ab00c611f41ee80751dc5009600482690c6a009439587e70566012c055802f096a19ea017c009000200943f3863504d2012c055855d2f3a1c74871828b01861614879851f266605b405440258002002431a82690aba1f1c38f90e3018600dc00380ab08fa05b2004c02700a60024000855d04d2179c2f486350656039493c80e9004a0154288874b0f8e11d425a810901761352013c009000209a42f385e9004e42e4518802e804f0004134802700b202a4028807180f2157442c40598002009c0028593000e02ac09183dd2075009e00480010aba09a42f2802700b20c8419794e30bba0404a46807080c702ac23e8477015205b40318147207612dc7764059854e18d4158872b0e5e1f1c3d884750b4e0efc02c80ab096e11f423b80a91dda01d60a3816c80b3033c28884f6806f02a423b8050804f0004004855d04d218d42c985e5006e02a400780cd0c2e12a401385f6806f012c05584770f8e1cac07597c9005201ca004c5df0003164c2f28001006e005c2fc8029027e04f404780090b32168404480db007a02b481f867501ea056c0a89617056d00f6956837b07b1002600b80370bca00a404785f9027a04fc09b85e70bd218d40048f591b5a00f433a8fa502a6057478d81451d8500f62958f930186056c0a887528013005c01b85e5000200a404785f9027a04fc00482690bce17a42ca8075033a066404480db00b202ac00380a9018e0e8498c803d020d016613486350b2612cc07583dd0e5602b43e3805908fe120414e4089a9c61784050407584d20a2c38e872901d6014602580aa806f005c00082690c6a01d42ce81c900a249e401b90c70f66534c871819d01124e2c04a84b5015e58d407c86d308f61b2a04ad38b096a56944ea8007139102260008075006e431caa440378c6a17a42f3800100a616740e4805124f216842cc832b04d21d343f4835506a650dc12b829502f2426c3aa85e1043a087c14587230e3a1d8c34e84b5015e08d4b1b91c321e20a3415e809508f2120c0a4803705390146195805080eb0cac13490b900a31cac396871f0e9a53c2000c5e50002005cbe480748013005c052400184d217a431a832b024e0144000800901125ca48ad872d034a1d3437c975906a5049e2f2814b024e02ec19582690bce17a431a80e5217249e42ce80e9004a144402a874b0f8e11d426a414b84d2179c2f485e5029500969c380252715052e00b832b00525f24457882901ca4362093c0172f9229aa084c5df0bca5f2449b40e58e5a1d3402ac355004a0d4a017c55d04d20cac31a802f05621cbc39687b10e9a169c1a98055004902fe2c9847107ba01240058029019a18542f285d70bf2417409f80f502b6054408480bf274d00ee7c890191ede3f0401d900c816f02dc00780d1095502de1ca800700da0f7c09380e5080a02da00dd7e50035051eb8e801a828707a400d412b8256006a096c12d003504fe0f8801a827b079400d413783d6006a094c1ef0035049e094801a81cb006c010801d072a4974094936b08e20192010c017000e01b40938021016102de032806b82a654ba010c06b094a10c40ba8153029a0d6c010406b8036002c2528129001e2dfa02dc01b0bbe016c495801b00b602dc2ba80e50036016c64b801b287a117c02d860b12da006c035805b18ba2212072c01b00da50f422f97c90bca0984035805b0bba19cc1908327026e2c64586860b23c629bc00280e501b6019404380471fa504de17e8205281104ce0e582450549043e2ae81310336068404f810f033e09a431c802500a60154b94872f0f6216042d3410f84d218e422e851b29121f9c3f4871f0f8e1cb48719279021e0ae4378816a8263157419582690c72567ca1b84f7219a4c149c3819b033e06843f381cb013e1c7c871919905725d62097c1750815034e06989d2811b1574055808d015211dc3e39506824322aca2688f8823f2b3456c8a8d02fe028a01cd8030e220cac01c4115801e12aa07fd0131bae04fc80640f181fe03c45a3410b8a264f3a084c15f02a2154a083c07903ea0282082c00f000e0f7c8f9848b095100e601c822e820300e445040ff807206ea07ec03905b103ee01c97308007052c00140f7807259a2043c039010d03c601c8a4c81cf00e4c0640e3ab1a000a06fc0390fc5037601c8bb481b705a400140d980721dd204bc039012d035e01c972a81a700e4b9640d1a85a000a067d47b0005033686880028183191c00140bb8c8a000a05cc643000502de01c8960816700e45fe40ab8072264a054c0391321029601c8860814700e455640a180722f6204ec0391291026e01c8998812700e41a6409180722382047c03911d1023601c88e6811700e4476408580722ad2041c03911d501fe01c8b2c80fb00e4509407b8072) (ReplayFast.packedGroup 6 0x7a001c01d0026001400680210046002400e8013001a001403c85df0aba18f400b80290006009c4558073115a55545e180470261009e000800d04d200cc99984790206032c08e8bac804700cc014889d003a004c002800d0043031c134804480370004054801b000d004e00e80050052003401080070002008c025855d0c7a09a40198029004e022c04680132a061c74a6a8072804f008c23b855d0c7a009c23b8269006600a48f49333116a0e3ca268900804f0024ada95d28047012c0198029121e02ac0048f5b033e177409040218002012c00e8005006600a40068021018e008c055801b2b4a1c943bf80192722038406b80650afe39ea010c001001a001400fc0330152006c00a401d800200140198017009200a4006801d009600840138023003d009e647801b0155008e063863d04d211dc07793850db61cac3c28119022e436407584bf01320f1413886ad1ce600ac01695a9051d0086000863d04d2240c491808f0fea03dc48580092aaa5224152813308ee1f9c3f487ed039256d438f87870ea2157c2cf90e306aa12ec06480c5013e148c14e401d803a000400680050066005c0148923011e0024a4487e70e3e60a200ec001000a005c006801d003f02a400d80a6803b00340028033002e007400f804b191d007e00b800d000a006c04d401d8c7a09a423b80ef02464e1426d40058092005c4b780010092259c0198049000a0074a2685df00b62892002c005003b012445e4005801a177c03c80050aba00cc00f9391003a1df40cb87a8803f00cc024802900b6234a00ec0790092031c9c887810e4e465c02d8b1d01aa289200dc0092b010036000809d0052220c006895502ca006c4a7806501c2007473d801f024a04d4033401f82ca128c3ca877900610076000809d0052220c00689550066012400b936330061c4401c85df0c7224a4a1e97c908be17944649254801b0004014801b002e60dc1d9800d019a00040708017017240ac74c9363000a231200dc0170066012c00c895d013a00a444189550092006c4618ae90656177c5028a452879006e000809d0052220c4aa804902fe2a5c54784bd0bbe1794be489fa8033012c02e40158002273a007c32b2ffa438a006c0010081001e447800180da000401480070016142400e8c250019001e64a800181a20004003812b0229001e0038001005e034400d86c3280611ca003c001027e00f42ff4001805200040308021000e007c01986eb003a05540078019027205d47a9980b00290086003800107ba00a4003801f00661bac000801d001e006409c87c102ea3d4c7a484e11ded0066003801f00661bac00b800101a603ec073810b0246001481f400f8066005c000801f003a001c00c80bd01f60014073400181a2001c00784a9072a00041ef840c8003007400780d10956001c06680c1028e12a400f87c100661bac30a8001004205842ed830102e1008600780d12ebe12a41ca84ab016a008c066801f0f821854000820d0bb5007e000801f0236013200fc01d0002001c00f83170066057401a80db24ba5e64013980b00522f0a00fc11102e10076068800f0952010c25540018066000200cc6eb017a034c085903f205e05046f74001809200a400080190a7a019200cc021006e001c01080010a7a0064375816d028e007492e80930052007c01d808f0bba024201dc00f00d200ec254401f8002024c00f81651e69007e0008019000e14f4375816d003e00a4061888700160b1438e871f20d61d2caf580d706a9007e0108007000214f400c86eb02da051c0368105003a497404980ab010e275c00f802901d9007e76d816502863cdc799859b1e2d006601080010126001c00f810d0032013cab2803d1db5013e0108037803a00da00fc0010126007c0279564807b003c20280548043001c06680b9004202c4017c13f0bfd008606680b900c2003c30b84a90126001c0ba901901fa40ea000c0df0001007e01480968003024c003802f00a600f403689d7003e005c000401f8a1201ac2a6801f02da12c43e0814d2022405c2708f00803f01b40308021003d00f600b806d00b2001c029802f0126275c1ee800101c600f400f4001801602ac4c18b4f19162554a518c852b56000404095d11b1604cc0874059800e00bcb4d8017190a177ca1e8a6880a7001c017925d003a014c02c969b1891016600780b700ab0344254402f805e014e049804f801e033430b84a9007b05d480c401f8036007a017c02f00d600f2021c0b7004100f6017809300da053c01e80b700c203fc0968a54807b003c0368007095201a437581051da900beb4d85b92d36024c143803d005e27b428f9016805f5a6c026816d0276030c017403d800e1bac288828713da18dc33d87e70e3e05bc13e403b9db604a409f8143080200ea01bd25d01e2177406c402faaca03ca008c165002100960b280430a85002600480010bca016c0124027820a04ba012c0492f92538c00b82728013002c0248001002e002402d8a968013000402485e5002e00a400485e70bd2164c06d85f9007a094c09f813d015a3e9c33a80f506a6056c0a8874b0e3e00942cc859702ce3afc0898f18804b013c7aa80990406084c89c86a917960a440a293d91d85002600085e500120124005802500f6005cbe485f900ee01f409b813d000a067c7ac85a11eed))) (q (ReplayFast.packedGroup 3 0x940024009802e0054011804b004200a4041891f001200740b94023802a00cc4fb40218052246200fc00700da11c4037401d80b6001c134832b0c72177c2ee81210a3256f40d8857d2b3d003e007805a8037002c00240158016000a003c00b002e001a000c001007d004e00089ca8013000448240078012001c001806d30a10026000800713920024000802901c24d8c00383b31d310026000800303ea01b4620400780da60dc000800300522314070806501f639da002c0010152000c006806d00520124041807f29d20142001c00d000a09a400e8013000601c4019802900360052001c0050052003400180070002) (q (ReplayFast.packedGroup 2 0x12c001800f00520072002c009000a0034008800e8007012400980170016000c0368b688027003c00f801b089e004a00fc06d002a005c014891e801f003c009c00b0019003e143800300da004a004c05700da007c00a80230012012c4eb8013004a002c000c017016632940068001001d009628c800b001a) (ReplayFast.packedGroup 1 0x3680150016001c00c8003006627dc0008020800700cc00a80030052002c002806d1249000e001800b0009000e00d800b001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34991 : (runProg 6 (evenMask 217) (s34991,get4 s34991 0) p34991).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h44 h46 h54 h64 h78 h79 h84 h108 h116 h117 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s34991 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4073 u14 14) u78 78),(R (R Z7768 u28 28) u116 116),(R u1 Z3 1)⟩,⟨Z1044,Z5197,Z1044,Z1044⟩,⟨Z1848,Z5637,Z1848,Z1848⟩,⟨(R u57 Z2939 57),Z6920,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u78 78),(R (R Z4734 u14 14) u78 78),(R (R (R Z295 u69 69) u72 72) u78 78),(R (R (R Z295 u69 69) u72 72) u78 78)⟩,⟨(R u121 Z1279 121),Z5301,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2099 57),Z5791,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3255,Z7112,Z3255,Z3255⟩⟩,⟨⟨Z529,Z4858,Z529,Z529⟩,⟨Z1475,Z5403,Z1475,Z1475⟩,⟨(R Z2347 u125 125),Z6242,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3503,(R (R Z7366 u44 44) u108 108),Z3503,Z3503⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4971 u14 14) u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1706,Z5516,Z1706,Z1706⟩,⟨(R u54 Z2573 54),(R Z6762 u116 116),(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3715,(R (R Z7563 u44 44) u108 108),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4199,Z7800,(R u65 Z33 65)⟩,⟨(R u54 Z1095 54),Z5216,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1924,Z5671,Z1924,Z1924⟩,⟨(R (R u121 Z2964 121) u125 125),Z6959,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z343 7),Z4770,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1338,Z5331,Z1338,Z1338⟩,⟨(R (R Z2161 u46 46) u58 58),Z5831,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3334,(R (R Z7159 u44 44) u108 108),Z3334,Z3334⟩⟩,⟨⟨Z575,Z4892,Z575,Z575⟩,⟨Z1553,Z5432,Z1553,Z1553⟩,⟨Z2415,Z6406,Z2415,Z2415⟩,⟨Z3566,Z7436,Z3566,Z3566⟩⟩,⟨⟨Z884,(R (R Z4991 u14 14) u78 78),Z884,Z884⟩,⟨Z1750,Z5543,Z1750,Z1750⟩,⟨Z2632,Z6800,Z2632,Z2632⟩,⟨Z3762,(R (R (R Z7628 u44 44) u108 108) u116 116),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4311,Z7831,(R u65 Z66 65)⟩,⟨(R u7 Z1135 7),Z5245,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1968,Z5712,Z1968,Z1968⟩,⟨(R u121 Z3045 121),(R Z6995 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z436,Z4794,Z436,Z436⟩,⟨Z1375,Z5356,Z1375,Z1375⟩,⟨(R Z2214 u44 44),Z5982,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3385,(R (R Z7223 u44 44) u108 108),Z3385,Z3385⟩⟩,⟨⟨(R Z625 u15 15),(R (R Z4935 u14 14) u78 78),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1586,Z5458,Z1586,Z1586⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z6554 u28 28) u44 44) u108 108),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3609,Z7469,Z3609,Z3609⟩⟩,⟨⟨Z909,(R (R Z5011 u14 14) u78 78),Z909,Z909⟩,⟨Z1767,Z5579,Z1767,Z1767⟩,⟨Z2674,Z6836,Z2674,Z2674⟩,⟨Z3825,(R (R Z7701 u44 44) u108 108),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4445,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5269,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z2041,Z5742,Z2041,Z2041⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R Z7027 u44 44) u108 108),(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R Z489 u78 78),Z4827,(R Z489 u78 78),(R Z489 u78 78)⟩,⟨(R u84 Z1428 84),Z5376,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2310,Z6082,Z2310,Z2310⟩,⟨Z3441,(R (R Z7274 u44 44) u108 108),Z3441,Z3441⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4953 u14 14) u78 78),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1654 u128 128),Z5488,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u57 Z2522 57),(R (R Z6658 u44 44) u108 108),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3651,(R Z7510 u116 116),Z3651,Z3651⟩⟩,⟨⟨(R u84 Z998 84),(R (R Z5031 u14 14) u78 78),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1818,Z5608,Z1818,Z1818⟩,⟨(R u62 (R u54 Z2792 54) 62),(R (R Z6865 u44 44) u108 108),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,⟨Z3875,(R Z7743 u28 28),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4087 u14 14) u78 78),(R Z7774 u116 116),(R u1 Z10 1)⟩,⟨(R u117 Z1056 117),Z5201,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1867 u116 116),Z5645,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u57 Z2947 57),(R (R Z6928 u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4738 u14 14) u78 78),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1296,Z5314,Z1296,Z1296⟩,⟨(R u121 Z2115 121),Z5800,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7131 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u79 Z538 79),Z4869,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R Z1495 u125 125),Z5411,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u126 Z2386 126),Z6294,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3519,(R (R (R Z7393 u44 44) u108 108) u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4977 u14 14) u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1723,Z5522,Z1723,Z1723⟩,⟨Z2596,Z6779,Z2596,Z2596⟩,⟨Z3722,(R (R (R Z7593 u28 28) u44 44) u108 108),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4229,(R (R Z7812 u44 44) u108 108),(R u1 Z37 1)⟩,⟨Z1105,Z5223,Z1105,Z1105⟩,⟨Z1931,Z5680,Z1931,Z1931⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z6967 u44 44) u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4774,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1355,Z5335,Z1355,Z1355⟩,⟨(R Z2183 u108 108),Z5842,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3351,(R (R Z7169 u44 44) u108 108),Z3351,Z3351⟩⟩,⟨⟨Z584,(R (R Z4921 u14 14) u78 78),Z584,Z584⟩,⟨Z1558,Z5436,Z1558,Z1558⟩,⟨Z2430,Z6438,Z2430,Z2430⟩,⟨Z3572,(R Z7447 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u84 Z891 84),(R (R Z4995 u14 14) u78 78),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1754,Z5550,Z1754,Z1754⟩,⟨Z2651,Z6811,Z2651,Z2651⟩,⟨Z3780,(R (R Z7639 u44 44) u108 108),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4339,(R (R (R Z7838 u44 44) u108 108) u116 116),(R u65 Z70 65)⟩,⟨(R u7 Z1143 7),Z5250,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1975 u118 118),Z5718,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z3055 121),Z7002,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z460,Z4801,Z460,Z460⟩,⟨Z1388,Z5362,Z1388,Z1388⟩,⟨Z2232,Z5998,Z2232,Z2232⟩,⟨Z3412,Z7230,Z3412,Z3412⟩⟩,⟨⟨Z644,(R (R Z4939 u14 14) u78 78),Z644,Z644⟩,⟨(R u79 Z1595 79),Z5467,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z6586 u44 44) u108 108),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3614,(R Z7477 u116 116),Z3614,Z3614⟩⟩,⟨⟨Z932,(R (R Z5015 u14 14) u78 78),Z932,Z932⟩,⟨Z1788,Z5588,Z1788,Z1788⟩,⟨(R (R Z2691 u20 20) u56 56),(R Z6841 u28 28),(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩,⟨Z3837,(R (R Z7719 u44 44) u108 108),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4527,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u57 Z1239 57),Z5278,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2054 u56 56),Z5755,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),(R Z7036 u116 116),(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z493,Z4832,Z493,Z493⟩,⟨(R u84 Z1434 84),Z5384,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6126,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3447,(R (R Z7283 u44 44) u108 108),Z3447,Z3447⟩⟩,⟨⟨(R (R Z779 u14 14) u15 15),(R (R Z4957 u14 14) u78 78),(R (R Z779 u14 14) u15 15),(R (R Z779 u14 14) u15 15)⟩,⟨(R u1 Z1666 1),Z5494,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2542 121),(R (R (R Z6694 u44 44) u108 108) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3663,(R Z7522 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u84 Z1004 84),(R (R Z5037 u14 14) u78 78),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1824,Z5612,Z1824,Z1824⟩,⟨Z2843,(R (R Z6874 u44 44) u108 108),Z2843,Z2843⟩,⟨Z3883,(R (R (R Z7750 u28 28) u44 44) u108 108),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4095 u14 14) u78 78),(R (R Z7783 u44 44) u108 108),(R u1 Z16 1)⟩,⟨Z1076,Z5208,Z1076,Z1076⟩,⟨Z1871,Z5654,Z1871,Z1871⟩,⟨(R u121 Z2952 121),Z6937,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4742 u14 14) u78 78),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5318,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2123 121),Z5810,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3320,Z7137,Z3320,Z3320⟩⟩,⟨⟨Z548,Z4876,Z548,Z548⟩,⟨(R Z1499 u125 125),Z5422,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2401,Z6338,Z2401,Z2401⟩,⟨Z3531,(R (R Z7407 u44 44) u108 108),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4981 u14 14) u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1732,Z5532,Z1732,Z1732⟩,⟨(R (R Z2612 u116 116) u118 118),Z6786,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3739,(R (R Z7601 u44 44) u108 108),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4259,Z7818,(R u1 Z41 1)⟩,⟨Z1114,Z5234,Z1114,Z1114⟩,⟨Z1951,Z5691,Z1951,Z1951⟩,⟨(R u57 Z3021 57),Z6973,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z405 1),Z4779,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1363 u28 28),Z5344,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2188 u108 108),Z5862,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3359,(R (R Z7198 u44 44) u108 108),Z3359,Z3359⟩⟩,⟨⟨(R Z594 u108 108),(R (R Z4925 u14 14) u78 78),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1571,Z5442,Z1571,Z1571⟩,⟨(R u79 Z2437 79),Z6498,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3578,(R (R Z7451 u28 28) u116 116),Z3578,Z3578⟩⟩,⟨⟨Z899,(R (R Z5001 u14 14) u78 78),Z899,Z899⟩,⟨Z1758,Z5560,Z1758,Z1758⟩,⟨Z2659,Z6820,Z2659,Z2659⟩,⟨Z3789,(R (R Z7656 u44 44) u108 108),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4379,(R (R (R Z7849 u44 44) u108 108) u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1149 7),Z5256,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1986 7),Z5726,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3059 121),(R (R Z7012 u44 44) u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z470,Z4808,Z470,Z470⟩,⟨Z1392,Z5366,Z1392,Z1392⟩,⟨(R Z2236 u108 108),(R (R Z6014 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3422,Z7242,Z3422,Z3422⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R (R Z4943 u14 14) u78 78),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1614,Z5475,Z1614,Z1614⟩,⟨(R (R Z2501 u108 108) u128 128),Z6610,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3619,(R (R Z7485 u44 44) u108 108),Z3619,Z3619⟩⟩,⟨⟨(R Z941 u20 20),(R (R Z5021 u14 14) u78 78),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1794,Z5596,Z1794,Z1794⟩,⟨(R u117 Z2761 117),Z6848,(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3859,(R (R Z7729 u44 44) u108 108),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4647,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1248 57),Z5285,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u120 Z2073 120),Z5762,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R Z7058 u28 28),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z514 u15 15),Z4843,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u84 Z1440 84),Z5391,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2330,Z6178,Z2330,Z2330⟩,⟨Z3471,Z7293,Z3471,Z3471⟩⟩,⟨⟨(R u79 Z791 79),(R (R Z4961 u14 14) u78 78),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u65 Z1692 65),Z5508,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6727 u44 44) u108 108),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3690,Z7540,Z3690,Z3690⟩⟩,⟨⟨(R u84 Z1013 84),(R (R Z5045 u14 14) u78 78),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1831,Z5618,Z1831,Z1831⟩,⟨(R u120 Z2856 120),(R Z6883 u116 116),(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨(R (R Z3975 u14 14) u78 78),(R Z7754 u28 28),(R (R Z3975 u14 14) u78 78),(R (R Z3975 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4115 u14 14) u78 78),(R (R (R Z7792 u44 44) u108 108) u116 116),(R u65 Z22 65)⟩,⟨(R u54 Z1083 54),Z5212,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u117 Z1903 117),Z5658,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2957 121),(R Z6944 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4746 u14 14) u78 78),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1328,Z5322,Z1328,Z1328⟩,⟨Z2131,Z5821,Z2131,Z2131⟩,⟨Z3325,(R (R Z7148 u44 44) u108 108),Z3325,Z3325⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4884,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u126 Z1539 126),Z5426,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2407,Z6378,Z2407,Z2407⟩,⟨Z3548,Z7416,Z3548,Z3548⟩⟩,⟨⟨Z869,(R (R Z4985 u14 14) u78 78),Z869,Z869⟩,⟨Z1743,Z5536,Z1743,Z1743⟩,⟨Z2620,Z6790,Z2620,Z2620⟩,⟨Z3756,(R (R Z7614 u44 44) u108 108),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4285,(R (R Z7827 u44 44) u108 108),(R u65 Z62 65)⟩,⟨(R Z1126 u118 118),Z5239,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1957,Z5701,Z1957,Z1957⟩,⟨(R u57 Z3031 57),Z6983,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4790,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1370,Z5351,Z1370,Z1370⟩,⟨Z2207,Z5966,Z2207,Z2207⟩,⟨Z3376,Z7207,Z3376,Z3376⟩⟩,⟨⟨(R Z598 u108 108),(R (R Z4929 u14 14) u78 78),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1580,Z5454,Z1580,Z1580⟩,⟨(R u79 Z2446 79),(R Z6526 u116 116),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3593,Z7461,Z3593,Z3593⟩⟩,⟨⟨(R u84 Z904 84),(R (R Z5005 u14 14) u78 78),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1762,Z5571,Z1762,Z1762⟩,⟨(R Z2663 u116 116),Z6830,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3800,(R (R Z7678 u44 44) u108 108),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z159,Z4393,Z159,Z159⟩,⟨(R Z1203 u20 20),Z5261,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1993 7),Z5736,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z7020 u116 116),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z482,Z4817,Z482,Z482⟩,⟨Z1423,Z5372,Z1423,Z1423⟩,⟨(R Z2240 u108 108),Z6058,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3428,(R (R Z7255 u28 28) u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R (R Z4947 u14 14) u78 78),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1633,Z5481,Z1633,Z1633⟩,⟨(R (R Z2506 u108 108) u128 128),Z6634,(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,⟨Z3644,(R Z7499 u116 116),Z3644,Z3644⟩⟩,⟨⟨(R u84 Z952 84),(R (R Z5027 u14 14) u78 78),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1814 u67 67) u103 103),Z5602,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6853,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,⟨Z3863,(R (R (R Z7737 u28 28) u44 44) u108 108),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R Z269 u14 14),Z4667,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u121 Z1271 121),Z5292,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2089 57),Z5777,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7079,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z522,Z4850,Z522,Z522⟩,⟨(R (R Z1469 u30 30) u61 61),Z5397,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2342 u125 125),Z6206,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3491,Z7312,Z3491,Z3491⟩⟩,⟨⟨Z811,(R (R Z4967 u14 14) u78 78),Z811,Z811⟩,⟨(R u65 Z1700 65),Z5512,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u54 Z2566 54),Z6749,(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z3708,(R (R Z7553 u44 44) u108 108),Z3708,Z3708⟩⟩,⟨⟨(R (R u84 Z1020 84) u116 116),(R (R Z5056 u14 14) u78 78),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R Z1842 u44 44),Z5630,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R Z6897 u44 44) u108 108),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128)⟩,⟨(R (R Z4059 u14 14) u78 78),(R (R (R Z7763 u28 28) u44 44) u108 108),(R (R Z4059 u14 14) u78 78),(R (R Z4059 u14 14) u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4077 u14 14) u78 78),Z7769,(R u1 Z5 1)⟩,⟨(R Z1046 u53 53),Z5198,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1851,Z5638,Z1851,Z1851⟩,⟨(R u57 Z2940 57),(R Z6922 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z4735 u14 14) u78 78),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u121 Z1280 121),Z5302,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2100 57),Z5794,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R Z7114 u44 44) u108 108),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u79 Z531 79),Z4862,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1478,Z5406,Z1478,Z1478⟩,⟨(R u126 Z2377 126),Z6258,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3505,(R (R Z7379 u44 44) u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4972 u14 14) u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1712,Z5519,Z1712,Z1712⟩,⟨Z2576,Z6764,Z2576,Z2576⟩,⟨Z3716,(R (R Z7584 u44 44) u108 108),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4205,Z7802,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z1097 u30 30),Z5220,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1925,Z5672,Z1925,Z1925⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6962,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4771,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1339,Z5332,Z1339,Z1339⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5837,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3337,(R (R Z7163 u44 44) u108 108),Z3337,Z3337⟩⟩,⟨⟨Z578,Z4893,Z578,Z578⟩,⟨Z1554,Z5433,Z1554,Z1554⟩,⟨Z2418,Z6418,Z2418,Z2418⟩,⟨Z3568,(R (R Z7440 u44 44) u108 108),Z3568,Z3568⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z4992 u14 14) u78 78),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1751,Z5544,Z1751,Z1751⟩,⟨Z2634,(R (R Z6802 u44 44) u108 108),Z2634,Z2634⟩,⟨Z3763,(R (R Z7629 u44 44) u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4315,(R (R Z7833 u44 44) u108 108),(R u65 Z67 65)⟩,⟨(R u7 Z1137 7),Z5246,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1971 u118 118),Z5715,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z3046 121),(R Z6996 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z440,Z4798,Z440,Z440⟩,⟨Z1376,Z5357,Z1376,Z1376⟩,⟨Z2215,Z5986,Z2215,Z2215⟩,⟨Z3386,(R Z7225 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z4936 u14 14) u78 78),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u79 Z1589 79),Z5459,(R u79 Z1589 79),(R u79 Z1589 79)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6558 u28 28),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3610,(R (R Z7470 u44 44) u108 108),Z3610,Z3610⟩⟩,⟨⟨Z910,(R (R Z5012 u14 14) u78 78),Z910,Z910⟩,⟨Z1773,Z5580,Z1773,Z1773⟩,⟨Z2680,(R Z6837 u116 116),Z2680,Z2680⟩,⟨Z3830,(R Z7703 u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4469,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u120 Z1223 120),Z5271,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2048,Z5746,Z2048,Z2048⟩,⟨(R (R Z3119 u116 116) u128 128),(R (R Z7031 u44 44) u108 108),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z490,Z4828,Z490,Z490⟩,⟨(R u84 Z1429 84),Z5381,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2313,(R (R Z6086 u44 44) u108 108),Z2313,Z2313⟩,⟨Z3443,(R Z7276 u116 116),Z3443,Z3443⟩⟩,⟨⟨Z758,(R (R Z4954 u14 14) u78 78),Z758,Z758⟩,⟨(R Z1656 u128 128),Z5489,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u121 Z2535 121),(R (R Z6674 u44 44) u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3656,Z7514,Z3656,Z3656⟩⟩,⟨⟨(R u84 Z999 84),(R (R Z5034 u14 14) u78 78),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1819,Z5609,Z1819,Z1819⟩,⟨(R (R u54 (R Z2795 u53 53) 54) u56 56),(R Z6867 u116 116),(R (R u54 (R Z2795 u53 53) 54) u56 56),(R (R u54 (R Z2795 u53 53) 54) u56 56)⟩,⟨Z3880,(R (R (R Z7744 u28 28) u44 44) u108 108),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4089 u14 14) u78 78),Z7777,(R u1 Z13 1)⟩,⟨(R u117 Z1058 117),Z5202,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5646,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6930 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4739 u14 14) u78 78),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5315,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2117 121),Z5801,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3317,(R (R (R Z7133 u28 28) u44 44) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R Z543 u67 67),Z4870,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R Z1496 u125 125),Z5419,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u126 Z2388 126),Z6298,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3522,Z7402,Z3522,Z3522⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4978 u14 14) u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1724,Z5524,Z1724,Z1724⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z6783 u28 28),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3733,(R (R Z7595 u28 28) u116 116),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4231,(R (R (R Z7813 u44 44) u108 108) u116 116),(R u1 Z38 1)⟩,⟨Z1107,Z5224,Z1107,Z1107⟩,⟨(R u54 Z1934 54),Z5685,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z3018,(R Z6969 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z396 1),Z4775,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1358,Z5340,Z1358,Z1358⟩,⟨(R Z2185 u108 108),Z5846,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3352,Z7188,Z3352,Z3352⟩⟩,⟨⟨Z586,(R (R Z4922 u14 14) u78 78),Z586,Z586⟩,⟨Z1560,Z5437,Z1560,Z1560⟩,⟨(R u79 Z2431 79),(R Z6442 u116 116),(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3574,(R Z7448 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u84 Z892 84),(R (R Z4996 u14 14) u78 78),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1755,Z5553,Z1755,Z1755⟩,⟨Z2655,(R (R Z6814 u44 44) u108 108),Z2655,Z2655⟩,⟨Z3782,(R Z7641 u116 116),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4341,(R (R Z7839 u44 44) u108 108),(R u65 Z71 65)⟩,⟨(R u7 Z1145 7),Z5251,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z1976 u118 118),Z5719,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z3056 121),(R (R Z7005 u44 44) u108 108),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R Z462 u14 14),Z4802,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1389,Z5363,Z1389,Z1389⟩,⟨Z2233,Z6002,Z2233,Z2233⟩,⟨Z3413,Z7232,Z3413,Z3413⟩⟩,⟨⟨(R (R Z650 u69 69) u78 78),(R (R Z4940 u14 14) u78 78),(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨(R u79 Z1598 79),Z5471,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2482,Z6590,Z2482,Z2482⟩,⟨Z3615,(R (R Z7479 u44 44) u108 108),Z3615,Z3615⟩⟩,⟨⟨Z935,(R (R Z5016 u14 14) u78 78),Z935,Z935⟩,⟨Z1790,Z5589,Z1790,Z1790⟩,⟨(R (R Z2692 u20 20) u56 56),(R Z6843 u28 28),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,⟨Z3840,(R (R Z7723 u44 44) u108 108),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z4531,(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨(R u57 Z1242 57),Z5279,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2067,Z5756,Z2067,Z2067⟩,⟨(R u126 Z3205 126),(R Z7043 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z496,Z4833,Z496,Z496⟩,⟨(R u84 Z1435 84),Z5385,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6130 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3449,(R (R Z7287 u44 44) u108 108),Z3449,Z3449⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R Z4958 u14 14) u78 78),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u1 Z1672 1),Z5497,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6698 u44 44) u108 108),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3668,(R (R (R Z7527 u28 28) u44 44) u108 108),Z3668,Z3668⟩⟩,⟨⟨(R u84 Z1007 84),(R (R Z5040 u14 14) u78 78),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1825,Z5615,Z1825,Z1825⟩,⟨(R (R Z2848 u53 53) u56 56),(R (R Z6878 u44 44) u108 108),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,⟨Z3885,(R Z7751 u28 28),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4097 u14 14) u78 78),(R (R Z7787 u44 44) u108 108),(R u1 Z17 1)⟩,⟨Z1077,Z5209,Z1077,Z1077⟩,⟨Z1893,Z5655,Z1893,Z1893⟩,⟨(R u121 Z2953 121),Z6939,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4743 u14 14) u78 78),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1322,Z5319,Z1322,Z1322⟩,⟨(R u121 Z2125 121),Z5816,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3321,(R (R Z7141 u44 44) u108 108),Z3321,Z3321⟩⟩,⟨⟨Z551,Z4877,Z551,Z551⟩,⟨(R u126 Z1530 126),Z5423,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2402,(R Z6342 u116 116),Z2402,Z2402⟩,⟨Z3545,Z7408,Z3545,Z3545⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4982 u14 14) u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1733,Z5533,Z1733,Z1733⟩,⟨Z2613,Z6787,Z2613,Z2613⟩,⟨Z3741,(R Z7603 u116 116),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4271,(R (R Z7819 u44 44) u108 108),(R u1 Z43 1)⟩,⟨Z1116,Z5235,Z1116,Z1116⟩,⟨Z1952,Z5692,Z1952,Z1952⟩,⟨(R u57 Z3022 57),Z6975,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4782,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1364 u28 28),Z5345,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2189,Z5868,Z2189,Z2189⟩,⟨Z3372,(R Z7200 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R Z595 u108 108),(R (R Z4926 u14 14) u78 78),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R Z1574 u15 15),Z5443,(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨Z2439,Z6502,Z2439,Z2439⟩,⟨Z3579,Z7454,Z3579,Z3579⟩⟩,⟨⟨(R u84 Z901 84),(R (R Z5002 u14 14) u78 78),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1759,Z5566,Z1759,Z1759⟩,⟨(R Z2660 u116 116),Z6823,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3795,(R Z7658 u116 116),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4383,(R (R (R Z7851 u44 44) u108 108) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1182,Z5257,Z1182,Z1182⟩,⟨(R u7 Z1987 7),Z5730,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3060 121),Z7016,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z476,Z4812,Z476,Z476⟩,⟨Z1393,Z5367,Z1393,Z1393⟩,⟨(R Z2237 u108 108),Z6018,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3424,(R (R Z7244 u44 44) u108 108),Z3424,Z3424⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R (R Z4944 u14 14) u78 78),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5476,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2503 u108 108) u128 128),(R (R Z6614 u44 44) u108 108),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3620,(R Z7486 u116 116),Z3620,Z3620⟩⟩,⟨⟨(R Z942 u20 20),(R (R Z5022 u14 14) u78 78),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1799,Z5597,Z1799,Z1799⟩,⟨(R u117 Z2764 117),Z6849,(R u117 Z2764 117),(R u117 Z2764 117)⟩,⟨Z3860,(R Z7730 u116 116),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4649,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1265 121),Z5286,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2078 u72 72) u103 103),Z5766,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z3211,(R (R Z7064 u44 44) u108 108),Z3211,Z3211⟩⟩,⟨⟨(R Z515 u15 15),Z4847,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1443,Z5392,Z1443,Z1443⟩,⟨Z2332,Z6182,Z2332,Z2332⟩,⟨Z3472,Z7296,Z3472,Z3472⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z4964 u14 14) u78 78),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u65 Z1694 65),Z5509,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6738 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3691,(R (R Z7548 u44 44) u108 108),Z3691,Z3691⟩⟩,⟨⟨(R u84 Z1017 84),(R (R Z5046 u14 14) u78 78),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1834,Z5619,Z1834,Z1834⟩,⟨(R u117 Z2862 117),Z6893,(R u117 Z2862 117),(R u117 Z2862 117)⟩,⟨Z3989,(R (R (R Z7755 u28 28) u44 44) u108 108),Z3989,Z3989⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4119 u14 14) u78 78),(R (R Z7793 u44 44) u108 108),(R u65 Z23 65)⟩,⟨Z1088,Z5213,Z1088,Z1088⟩,⟨(R u117 Z1905 117),Z5661,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2961 121),Z6947,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4749 u14 14) u78 78),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1331,Z5326,Z1331,Z1331⟩,⟨Z2136,Z5823,Z2136,Z2136⟩,⟨Z3326,(R (R Z7154 u44 44) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4887,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u126 Z1541 126),Z5429,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2409,(R (R Z6386 u44 44) u108 108),Z2409,Z2409⟩,⟨Z3550,(R Z7421 u116 116),Z3550,Z3550⟩⟩,⟨⟨Z873,(R (R Z4986 u14 14) u78 78),Z873,Z873⟩,⟨Z1744,Z5537,Z1744,Z1744⟩,⟨Z2623,(R Z6791 u116 116),Z2623,Z2623⟩,⟨Z3758,Z7615,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4287,(R (R (R Z7828 u44 44) u108 108) u116 116),(R u65 Z63 65)⟩,⟨(R Z1127 u118 118),Z5240,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1961,Z5707,Z1961,Z1961⟩,⟨(R u57 Z3032 57),(R (R Z6988 u44 44) u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4791,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1372,Z5352,Z1372,Z1372⟩,⟨(R Z2210 u44 44),Z5970,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3378,(R (R Z7211 u44 44) u108 108),Z3378,Z3378⟩⟩,⟨⟨Z599,(R (R Z4930 u14 14) u78 78),Z599,Z599⟩,⟨(R u79 Z1582 79),Z5455,(R u79 Z1582 79),(R u79 Z1582 79)⟩,⟨(R Z2448 u103 103),(R Z6534 u28 28),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3595,Z7462,Z3595,Z3595⟩⟩,⟨⟨(R u84 Z905 84),(R (R Z5006 u14 14) u78 78),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1763,Z5572,Z1763,Z1763⟩,⟨(R Z2664 u116 116),Z6831,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3810,(R (R (R Z7683 u44 44) u108 108) u116 116),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4395,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5262,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u7 Z1995 7),Z5737,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7021,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z486,Z4820,Z486,Z486⟩,⟨(R u84 Z1425 84),Z5373,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2241,(R Z6062 u28 28),Z2241,Z2241⟩,⟨Z3433,(R (R Z7261 u44 44) u108 108),Z3433,Z3433⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R (R Z4950 u14 14) u78 78),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1643,Z5482,Z1643,Z1643⟩,⟨Z2507,(R (R Z6638 u44 44) u108 108),Z2507,Z2507⟩,⟨Z3645,Z7504,Z3645,Z3645⟩⟩,⟨⟨Z958,(R (R Z5028 u14 14) u78 78),Z958,Z958⟩,⟨(R Z1815 u67 67),Z5603,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z6854 u116 116),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,⟨Z3864,(R (R Z7739 u28 28) u116 116),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z270,Z4685,Z270,Z270⟩,⟨(R u121 Z1274 121),Z5293,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2091 57),Z5778,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7080 u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z523,Z4852,Z523,Z523⟩,⟨(R (R Z1470 u30 30) u61 61),Z5398,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2344 u125 125),(R (R Z6218 u44 44) u108 108),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3498,(R (R Z7316 u44 44) u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4968 u14 14) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1701 65),Z5513,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u54 Z2567 54),(R Z6754 u28 28),(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3710,(R (R Z7557 u44 44) u108 108),Z3710,Z3710⟩⟩,⟨⟨(R (R u84 Z1021 84) u116 116),Z5193,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R Z1843 u44 44),Z5632,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),Z6902,(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩,⟨(R (R Z4063 u14 14) u78 78),(R (R (R (R Z7764 u28 28) u44 44) u108 108) u116 116),(R (R Z4063 u14 14) u78 78),(R (R Z4063 u14 14) u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4079 u14 14) u78 78),Z7771,(R u1 Z6 1)⟩,⟨(R Z1049 u53 53),Z5199,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1857,Z5641,Z1857,Z1857⟩,⟨(R u57 Z2941 57),Z6925,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u78 78),(R (R Z4736 u14 14) u78 78),(R (R (R Z297 u69 69) u72 72) u78 78),(R (R (R Z297 u69 69) u72 72) u78 78)⟩,⟨Z1282,Z5306,Z1282,Z1282⟩,⟨(R u57 Z2102 57),Z5796,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z7124 u44 44) u108 108),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u79 Z532 79),Z4863,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1481,Z5407,Z1481,Z1481⟩,⟨(R u126 Z2380 126),(R (R Z6278 u44 44) u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3506,(R (R Z7388 u44 44) u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4973 u14 14) u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1714,Z5520,Z1714,Z1714⟩,⟨(R u54 Z2579 54),Z6765,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3718,(R Z7588 u28 28),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z35,Z4211,(R (R Z7804 u44 44) u108 108),Z35⟩,⟨Z1103,Z5221,Z1103,Z1103⟩,⟨Z1928,Z5673,Z1928,Z1928⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6964,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z387,Z4772,Z387,Z387⟩,⟨Z1340,Z5333,Z1340,Z1340⟩,⟨Z2171,Z5838,Z2171,Z2171⟩,⟨Z3339,(R (R Z7167 u44 44) u108 108),Z3339,Z3339⟩⟩,⟨⟨Z580,Z4897,Z580,Z580⟩,⟨Z1555,Z5434,Z1555,Z1555⟩,⟨(R Z2423 u15 15),Z6422,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3569,(R Z7442 u116 116),Z3569,Z3569⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z4993 u14 14) u78 78),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1752,Z5545,Z1752,Z1752⟩,⟨Z2635,(R Z6804 u116 116),Z2635,Z2635⟩,⟨Z3764,(R Z7630 u116 116),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4327,Z7834,(R u65 Z68 65)⟩,⟨(R u7 Z1139 7),Z5247,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1973 u118 118),Z5716,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z3047 121),(R (R (R Z6997 u28 28) u44 44) u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z450,Z4799,Z450,Z450⟩,⟨Z1377,Z5358,Z1377,Z1377⟩,⟨Z2226,(R Z5990 u28 28),Z2226,Z2226⟩,⟨Z3388,Z7227,Z3388,Z3388⟩⟩,⟨⟨(R u79 Z638 79),(R (R Z4937 u14 14) u78 78),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u79 Z1591 79),Z5462,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z6562 u28 28) u116 116),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3611,(R Z7472 u116 116),Z3611,Z3611⟩⟩,⟨⟨Z915,(R (R Z5013 u14 14) u78 78),Z915,Z915⟩,⟨Z1782,Z5586,Z1782,Z1782⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z6839 u28 28),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,⟨Z3833,(R (R Z7708 u44 44) u108 108),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4519,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z5275,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨Z2052,Z5753,Z2052,Z2052⟩,⟨(R (R Z3120 u108 108) u128 128),(R (R (R Z7032 u44 44) u108 108) u116 116),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R Z491 u78 78),Z4830,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1430,Z5382,Z1430,Z1430⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6094 u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3445,Z7277,Z3445,Z3445⟩⟩,⟨⟨Z777,(R (R Z4955 u14 14) u78 78),Z777,Z777⟩,⟨(R Z1657 u128 128),Z5492,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6682 u116 116),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3658,(R (R Z7518 u44 44) u108 108),Z3658,Z3658⟩⟩,⟨⟨(R u84 Z1001 84),(R (R Z5035 u14 14) u78 78),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1821,Z5610,Z1821,Z1821⟩,⟨Z2825,Z6868,Z2825,Z2825⟩,⟨Z3881,(R (R Z7746 u28 28) u116 116),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4091 u14 14) u78 78),(R (R Z7778 u44 44) u108 108),(R u1 Z14 1)⟩,⟨(R u117 Z1067 117),Z5203,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R Z1869 u108 108) u116 116),Z5652,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u121 Z2949 121),Z6931,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4740 u14 14) u78 78),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5316,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2119 121),Z5805,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3318,(R Z7134 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z546,Z4871,Z546,Z546⟩,⟨(R Z1497 u125 125),Z5420,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u126 Z2391 126),Z6314,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3524,Z7403,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4979 u14 14) u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1726,Z5525,Z1726,Z1726⟩,⟨(R (R Z2608 u116 116) u118 118),Z6784,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3735,(R Z7596 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4251,(R (R Z7814 u44 44) u108 108),(R u1 Z39 1)⟩,⟨Z1110,Z5226,Z1110,Z1110⟩,⟨Z1937,Z5686,Z1937,Z1937⟩,⟨(R u57 Z3019 57),Z6970,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4777,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1361,Z5341,Z1361,Z1361⟩,⟨(R Z2186 u108 108),Z5852,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3353,Z7191,Z3353,Z3353⟩⟩,⟨⟨Z589,(R (R Z4923 u14 14) u78 78),Z589,Z589⟩,⟨Z1562,Z5438,Z1562,Z1562⟩,⟨Z2433,Z6446,Z2433,Z2433⟩,⟨Z3575,(R (R (R Z7449 u28 28) u44 44) u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u84 Z894 84),(R (R Z4997 u14 14) u78 78),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1756,Z5558,Z1756,Z1756⟩,⟨Z2656,(R Z6816 u116 116),Z2656,Z2656⟩,⟨Z3784,(R (R (R Z7648 u28 28) u44 44) u108 108),Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z87,Z4347,(R (R (R Z7844 u44 44) u108 108) u116 116),Z87⟩,⟨(R u7 Z1146 7),Z5252,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1981 7),Z5723,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3057 121),Z7006,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z464,Z4806,Z464,Z464⟩,⟨Z1390,Z5364,Z1390,Z1390⟩,⟨Z2234,Z6006,Z2234,Z2234⟩,⟨Z3415,(R (R Z7234 u44 44) u108 108),Z3415,Z3415⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R (R Z4941 u14 14) u78 78),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R Z1601 u87 87),Z5472,(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨Z2489,(R Z6594 u116 116),Z2489,Z2489⟩,⟨Z3616,(R Z7481 u116 116),Z3616,Z3616⟩⟩,⟨⟨(R Z938 u20 20),(R (R Z5019 u14 14) u78 78),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1791,Z5592,Z1791,Z1791⟩,⟨(R u117 Z2757 117),(R (R (R Z6844 u28 28) u44 44) u108 108),(R u117 Z2757 117),(R u117 Z2757 117)⟩,⟨Z3854,(R (R Z7727 u44 44) u108 108),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4567,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1244 57),Z5283,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u120 Z2068 120),Z5759,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u126 Z3206 126),(R (R Z7049 u44 44) u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z497,Z4837,Z497,Z497⟩,⟨(R u84 Z1437 84),Z5389,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2321 u61 61),(R (R Z6154 u44 44) u108 108),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3469,(R (R (R Z7288 u44 44) u108 108) u116 116),Z3469,Z3469⟩⟩,⟨⟨(R (R Z782 u14 14) u15 15),(R (R Z4959 u14 14) u78 78),(R (R Z782 u14 14) u15 15),(R (R Z782 u14 14) u15 15)⟩,⟨(R u1 Z1674 1),Z5498,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2547 121),(R Z6702 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3670,Z7531,Z3670,Z3670⟩⟩,⟨⟨(R u84 Z1008 84),(R (R Z5041 u14 14) u78 78),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1828,Z5616,Z1828,Z1828⟩,⟨(R u120 (R u117 Z2852 117) 120),(R (R (R Z6879 u44 44) u108 108) u116 116),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩,⟨Z3886,(R (R Z7752 u28 28) u116 116),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4099 u14 14) u78 78),(R Z7789 u116 116),(R u1 Z18 1)⟩,⟨Z1079,Z5210,Z1079,Z1079⟩,⟨(R Z1894 u53 53),Z5656,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u121 Z2955 121),(R (R Z6942 u44 44) u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4744 u14 14) u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1325,Z5320,Z1325,Z1325⟩,⟨(R u121 Z2126 121),Z5817,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3322,Z7146,Z3322,Z3322⟩⟩,⟨⟨Z557,Z4882,Z557,Z557⟩,⟨(R u126 Z1533 126),Z5424,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2403,Z6350,Z2403,Z2403⟩,⟨Z3546,(R Z7409 u116 116),Z3546,Z3546⟩⟩,⟨⟨Z859,(R (R Z4983 u14 14) u78 78),Z859,Z859⟩,⟨Z1740,Z5534,Z1740,Z1740⟩,⟨Z2614,Z6788,Z2614,Z2614⟩,⟨Z3752,Z7605,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4275,Z7820,(R u1 Z45 1)⟩,⟨(R Z1124 u118 118),Z5236,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1954,Z5696,Z1954,Z1954⟩,⟨(R u57 Z3029 57),(R (R Z6978 u44 44) u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4783,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1365 u28 28),Z5346,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2202,Z5954,Z2202,Z2202⟩,⟨Z3373,Z7204,Z3373,Z3373⟩⟩,⟨⟨(R Z596 u108 108),(R (R Z4927 u14 14) u78 78),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R Z1578 u15 15),Z5449,(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨(R u79 Z2440 79),(R (R Z6518 u44 44) u108 108),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3589,(R (R Z7457 u44 44) u108 108),Z3589,Z3589⟩⟩,⟨⟨(R u84 Z902 84),(R (R Z5003 u14 14) u78 78),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1760,Z5567,Z1760,Z1760⟩,⟨(R Z2661 u116 116),(R (R Z6825 u44 44) u108 108),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3797,(R (R Z7663 u44 44) u108 108),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4387,(R Z7852 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1184,Z5258,Z1184,Z1184⟩,⟨(R u7 Z1990 7),Z5732,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3069,(R (R Z7018 u44 44) u108 108),Z3069,Z3069⟩⟩,⟨⟨Z480,Z4813,Z480,Z480⟩,⟨Z1421,Z5368,Z1421,Z1421⟩,⟨(R Z2238 u108 108),(R Z6022 u116 116),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3425,(R Z7246 u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R (R Z4945 u14 14) u78 78),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5479,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2504 u128 128),Z6618,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3635,(R Z7488 u116 116),Z3635,Z3635⟩⟩,⟨⟨(R u84 Z945 84),(R (R Z5023 u14 14) u78 78),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1805,Z5599,Z1805,Z1805⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6851,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,⟨Z3861,(R Z7733 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z247,Z4651,Z247,Z247⟩,⟨(R u121 Z1268 121),Z5290,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2083,Z5768,Z2083,Z2083⟩,⟨Z3231,(R Z7072 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R Z518 u15 15),Z4848,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1447,Z5395,Z1447,Z1447⟩,⟨Z2336,Z6190,Z2336,Z2336⟩,⟨Z3488,(R Z7297 u28 28),Z3488,Z3488⟩⟩,⟨⟨Z803,(R (R Z4965 u14 14) u78 78),Z803,Z803⟩,⟨(R u65 Z1695 65),Z5510,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2560,(R (R Z6744 u44 44) u108 108),Z2560,Z2560⟩,⟨Z3696,Z7549,Z3696,Z3696⟩⟩,⟨⟨(R (R u84 Z1018 84) u116 116),(R (R Z5049 u14 14) u78 78),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1837,Z5624,Z1837,Z1837⟩,⟨(R u120 Z2914 120),Z6895,(R u120 Z2914 120),(R u120 Z2914 120)⟩,⟨Z4025,(R (R (R Z7759 u28 28) u44 44) u108 108),Z4025,Z4025⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4191,(R Z7794 u116 116),(R u65 Z31 65)⟩,⟨(R u54 Z1089 54),Z5214,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u117 Z1914 117),Z5662,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2962 121),(R (R Z6955 u44 44) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4750 u14 14) u78 78),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1336,Z5328,Z1336,Z1336⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5826,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3327,(R Z7156 u116 116),Z3327,Z3327⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4888,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u126 Z1544 126),Z5430,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2412,Z6390,Z2412,Z2412⟩,⟨Z3563,Z7426,Z3563,Z3563⟩⟩,⟨⟨Z881,(R (R Z4989 u14 14) u78 78),Z881,Z881⟩,⟨Z1746,Z5540,Z1746,Z1746⟩,⟨Z2626,Z6795,Z2626,Z2626⟩,⟨Z3759,(R (R Z7623 u44 44) u108 108),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4289,(R (R Z7829 u44 44) u108 108),(R u65 Z64 65)⟩,⟨(R Z1128 u118 118),Z5241,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1963,Z5709,Z1963,Z1963⟩,⟨(R u57 Z3033 57),(R Z6990 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4792,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1373,Z5353,Z1373,Z1373⟩,⟨(R Z2212 u44 44),Z5974,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3382,(R Z7213 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z4931 u14 14) u78 78),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1583,Z5456,Z1583,Z1583⟩,⟨Z2454,(R Z6542 u28 28),Z2454,Z2454⟩,⟨Z3596,(R (R Z7464 u44 44) u108 108),Z3596,Z3596⟩⟩,⟨⟨(R u84 Z906 84),(R (R Z5007 u14 14) u78 78),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1764,Z5575,Z1764,Z1764⟩,⟨Z2668,Z6833,Z2668,Z2668⟩,⟨Z3823,(R (R Z7684 u44 44) u108 108),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z163,Z4399,Z163,Z163⟩,⟨(R (R Z1207 u20 20) u56 56),Z5266,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u7 Z1997 7),Z5738,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z7023 u44 44) u108 108),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R Z487 u78 78),Z4825,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1426,Z5374,Z1426,Z1426⟩,⟨Z2295,Z6070,Z2295,Z2295⟩,⟨Z3437,(R Z7263 u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R (R Z4951 u14 14) u78 78),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1646,Z5486,Z1646,Z1646⟩,⟨(R u57 Z2509 57),(R Z6646 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3647,Z7506,Z3647,Z3647⟩⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R (R Z5029 u14 14) u78 78),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R (R Z1816 u67 67) u103 103),Z5606,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6857,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,⟨Z3866,(R Z7741 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z292,Z4689,Z292,Z292⟩,⟨(R u121 Z1276 121),Z5297,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2095 57),Z5782,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7091 u44 44) u108 108),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u79 Z525 79),Z4853,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5401,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2345 u125 125),Z6222,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3500,(R (R Z7339 u44 44) u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4969 u14 14) u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1703 65),Z5514,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2570,Z6757,Z2570,Z2570⟩,⟨Z3712,(R (R Z7561 u44 44) u108 108),Z3712,Z3712⟩⟩,⟨⟨(R (R u84 Z1022 84) u116 116),Z5195,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R Z1844 u44 44),Z5633,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R Z6913 u44 44) u108 108),(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩,⟨(R (R Z4067 u14 14) u78 78),(R (R (R Z7765 u28 28) u44 44) u108 108),(R (R Z4067 u14 14) u78 78),(R (R Z4067 u14 14) u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4083 u14 14) u78 78),(R (R Z7772 u44 44) u108 108),(R u1 Z7 1)⟩,⟨Z1054,Z5200,Z1054,Z1054⟩,⟨(R (R Z1865 u108 108) u116 116),Z5642,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u57 Z2946 57),Z6926,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R (R Z4737 u14 14) u78 78),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨Z1288,Z5312,Z1288,Z1288⟩,⟨(R u121 Z2112 121),Z5797,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7128 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z535,Z4868,Z535,Z535⟩,⟨Z1490,Z5410,Z1490,Z1490⟩,⟨(R u126 Z2382 126),Z6282,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3517,(R (R Z7392 u44 44) u108 108),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4974 u14 14) u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1720,Z5521,Z1720,Z1720⟩,⟨(R Z2584 u58 58),(R (R Z6775 u44 44) u108 108),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3719,(R Z7590 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4223,(R (R Z7808 u44 44) u108 108),(R u1 Z36 1)⟩,⟨Z1104,Z5222,Z1104,Z1104⟩,⟨(R u54 Z1930 54),Z5679,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6965,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4773,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1341,Z5334,Z1341,Z1341⟩,⟨Z2180,Z5841,Z2180,Z2180⟩,⟨Z3341,(R (R (R Z7168 u44 44) u108 108) u116 116),Z3341,Z3341⟩⟩,⟨⟨Z583,Z4903,Z583,Z583⟩,⟨Z1557,Z5435,Z1557,Z1557⟩,⟨Z2428,(R (R Z6434 u44 44) u108 108),Z2428,Z2428⟩,⟨Z3570,(R Z7444 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R Z888 u20 20),(R (R Z4994 u14 14) u78 78),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1753,Z5546,Z1753,Z1753⟩,⟨Z2637,Z6809,Z2637,Z2637⟩,⟨Z3776,Z7631,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4331,(R (R Z7837 u44 44) u108 108),(R u65 Z69 65)⟩,⟨(R u7 Z1141 7),Z5248,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1974 u118 118),Z5717,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z3048 121),(R (R Z6999 u28 28) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z456,Z4800,Z456,Z456⟩,⟨Z1387,Z5361,Z1387,Z1387⟩,⟨Z2230,Z5994,Z2230,Z2230⟩,⟨Z3390,Z7229,Z3390,Z3390⟩⟩,⟨⟨(R u79 Z641 79),(R (R Z4938 u14 14) u78 78),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1592,Z5463,Z1592,Z1592⟩,⟨(R (R Z2479 u44 44) u64 64),Z6582,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3613,(R (R Z7475 u44 44) u108 108),Z3613,Z3613⟩⟩,⟨⟨Z917,(R (R Z5014 u14 14) u78 78),Z917,Z917⟩,⟨Z1787,Z5587,Z1787,Z1787⟩,⟨(R Z2690 u20 20),(R Z6840 u28 28),(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z3835,(R (R Z7714 u44 44) u108 108),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4523,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1235,Z5276,Z1235,Z1235⟩,⟨(R Z2053 u56 56),Z5754,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R Z3121 u108 108) u116 116),(R (R Z7033 u44 44) u108 108),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R Z492 u78 78),Z4831,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u84 Z1431 84),Z5383,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6102,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3446,(R (R Z7279 u44 44) u108 108),Z3446,Z3446⟩⟩,⟨⟨Z778,(R (R Z4956 u14 14) u78 78),Z778,Z778⟩,⟨(R Z1658 u128 128),Z5493,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u121 Z2541 121),(R (R Z6690 u44 44) u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3661,(R Z7520 u116 116),Z3661,Z3661⟩⟩,⟨⟨(R u84 Z1002 84),(R (R Z5036 u14 14) u78 78),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1822,Z5611,Z1822,Z1822⟩,⟨Z2842,(R (R Z6870 u44 44) u108 108),Z2842,Z2842⟩,⟨Z3882,(R Z7749 u28 28),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4093 u14 14) u78 78),(R Z7780 u116 116),(R u1 Z15 1)⟩,⟨(R (R Z1070 u69 69) u87 87),Z5206,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R (R Z1870 u108 108) u116 116),Z5653,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u121 Z2951 121),(R Z6936 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R (R Z4741 u14 14) u78 78),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5317,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u121 Z2121 121),Z5806,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3319,(R (R Z7135 u28 28) u116 116),Z3319,Z3319⟩⟩,⟨⟨Z547,Z4875,Z547,Z547⟩,⟨(R Z1498 u125 125),Z5421,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2396 u78 78),(R (R Z6334 u44 44) u108 108),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3525,Z7405,Z3525,Z3525⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4980 u14 14) u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1729,Z5531,Z1729,Z1729⟩,⟨(R Z2611 u118 118),Z6785,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3737,Z7598,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4255,(R Z7815 u116 116),(R u1 Z40 1)⟩,⟨Z1113,Z5229,Z1113,Z1113⟩,⟨(R u54 Z1943 54),Z5688,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u57 Z3020 57),(R Z6972 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4778,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1362 u28 28),Z5342,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2187,Z5856,Z2187,Z2187⟩,⟨Z3357,(R Z7192 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z593,(R (R Z4924 u14 14) u78 78),Z593,Z593⟩,⟨Z1566,Z5441,Z1566,Z1566⟩,⟨(R u79 Z2434 79),(R (R Z6478 u44 44) u108 108),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3577,(R Z7450 u28 28),Z3577,Z3577⟩⟩,⟨⟨Z897,(R (R Z5000 u14 14) u78 78),Z897,Z897⟩,⟨Z1757,Z5559,Z1757,Z1757⟩,⟨Z2658,Z6817,Z2658,Z2658⟩,⟨Z3787,(R Z7649 u28 28),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4375,(R (R Z7845 u44 44) u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1148 7),Z5253,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1984 7),Z5724,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3058 121),(R Z7007 u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z469,Z4807,Z469,Z469⟩,⟨Z1391,Z5365,Z1391,Z1391⟩,⟨Z2235,Z6010,Z2235,Z2235⟩,⟨Z3417,Z7240,Z3417,Z3417⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R (R Z4942 u14 14) u78 78),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1606,Z5474,Z1606,Z1606⟩,⟨Z2495,Z6602,Z2495,Z2495⟩,⟨Z3618,(R (R (R Z7484 u44 44) u108 108) u116 116),Z3618,Z3618⟩⟩,⟨⟨(R Z940 u20 20),(R (R Z5020 u14 14) u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1793,Z5593,Z1793,Z1793⟩,⟨(R u117 Z2758 117),(R (R Z6846 u28 28) u116 116),(R u117 Z2758 117),(R u117 Z2758 117)⟩,⟨Z3858,(R (R (R Z7728 u44 44) u108 108) u116 116),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4627,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1245 57),Z5284,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u120 Z2070 120),Z5761,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u126 Z3209 126),(R Z7051 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z503,Z4838,Z503,Z503⟩,⟨(R u84 Z1438 84),Z5390,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2323,(R Z6162 u116 116),Z2323,Z2323⟩,⟨Z3470,(R (R Z7289 u44 44) u108 108),Z3470,Z3470⟩⟩,⟨⟨(R u79 Z790 79),(R (R Z4960 u14 14) u78 78),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u65 Z1689 65),Z5502,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2548 121),Z6722,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3689,(R (R Z7535 u44 44) u108 108),Z3689,Z3689⟩⟩,⟨⟨(R u84 Z1010 84),(R (R Z5042 u14 14) u78 78),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1830,Z5617,Z1830,Z1830⟩,⟨(R u120 (R u117 Z2853 117) 120),(R Z6881 u116 116),(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩,⟨(R (R Z3973 u14 14) u78 78),(R Z7753 u28 28),(R (R Z3973 u14 14) u78 78),(R (R Z3973 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4103 u14 14) u78 78),(R (R Z7791 u44 44) u108 108),(R u65 Z21 65)⟩,⟨Z1082,Z5211,Z1082,Z1082⟩,⟨Z1902,Z5657,Z1902,Z1902⟩,⟨(R u121 Z2956 121),Z6943,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4745 u14 14) u78 78),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1326,Z5321,Z1326,Z1326⟩,⟨(R u121 Z2128 121),Z5818,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3323,Z7147,Z3323,Z3323⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4883,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u126 Z1535 126),Z5425,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2404,Z6366,Z2404,Z2404⟩,⟨Z3547,Z7414,Z3547,Z3547⟩⟩,⟨⟨Z864,(R (R Z4984 u14 14) u78 78),Z864,Z864⟩,⟨Z1741,Z5535,Z1741,Z1741⟩,⟨Z2619,(R (R Z6789 u44 44) u108 108),Z2619,Z2619⟩,⟨Z3754,(R (R Z7608 u44 44) u108 108),Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z61,Z4283,(R (R Z7823 u44 44) u108 108),Z61⟩,⟨(R Z1125 u118 118),Z5237,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1955,Z5697,Z1955,Z1955⟩,⟨(R u57 Z3030 57),(R Z6980 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4787,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1366 u28 28),Z5347,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2204,Z5962,Z2204,Z2204⟩,⟨Z3375,Z7206,Z3375,Z3375⟩⟩,⟨⟨(R Z597 u108 108),(R (R Z4928 u14 14) u78 78),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R Z1579 u15 15),Z5453,(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨(R u79 Z2443 79),Z6522,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3591,(R Z7459 u116 116),Z3591,Z3591⟩⟩,⟨⟨(R u84 Z903 84),(R (R Z5004 u14 14) u78 78),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1761,Z5570,Z1761,Z1761⟩,⟨(R Z2662 u116 116),(R Z6827 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3799,(R (R Z7669 u44 44) u108 108),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z141,Z4391,Z141,Z141⟩,⟨Z1196,Z5260,Z1196,Z1196⟩,⟨(R u7 Z1992 7),Z5733,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3071,Z7019,Z3071,Z3071⟩⟩,⟨⟨Z481,Z4815,Z481,Z481⟩,⟨(R u84 Z1422 84),Z5371,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2239 u108 108),Z6050,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3427,(R (R (R Z7253 u28 28) u44 44) u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R (R Z4946 u14 14) u78 78),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5480,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2505 u108 108) u128 128),(R Z6622 u116 116),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3642,(R (R Z7497 u44 44) u108 108),Z3642,Z3642⟩⟩,⟨⟨(R u84 Z947 84),(R (R Z5024 u14 14) u78 78),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1813 u67 67) u103 103),Z5601,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R Z6852 u44 44) u108 108),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,⟨Z3862,(R Z7734 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R Z268 u14 14),Z4665,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u121 Z1270 121),Z5291,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2086 57),Z5774,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7078 u44 44) u108 108),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z519 u15 15),Z4849,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1461,Z5396,Z1461,Z1461⟩,⟨Z2339,Z6202,Z2339,Z2339⟩,⟨Z3489,(R Z7305 u116 116),Z3489,Z3489⟩⟩,⟨⟨(R (R Z810 u72 72) u78 78),(R (R Z4966 u14 14) u78 78),(R (R Z810 u72 72) u78 78),(R (R Z810 u72 72) u78 78)⟩,⟨(R u65 Z1698 65),Z5511,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u54 Z2561 54),(R Z6746 u116 116),(R u54 Z2561 54),(R u54 Z2561 54)⟩,⟨Z3707,(R Z7550 u116 116),Z3707,Z3707⟩⟩,⟨⟨(R (R u84 Z1019 84) u116 116),(R (R Z5050 u14 14) u78 78),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R Z1839 u44 44),Z5626,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),Z6896,(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128)⟩,⟨(R (R Z4055 u14 14) u78 78),(R (R Z7761 u28 28) u116 116),(R (R Z4055 u14 14) u78 78),(R (R Z4055 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4195,(R (R Z7799 u44 44) u108 108),(R u65 Z32 65)⟩,⟨(R u54 Z1092 54),Z5215,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R (R Z1919 u69 69) u103 103),Z5670,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u121 Z2963 121),(R Z6957 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4769,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1337,Z5329,Z1337,Z1337⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5827,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3333,Z7158,Z3333,Z3333⟩⟩,⟨⟨Z574,Z4889,Z574,Z574⟩,⟨(R Z1547 u78 78),Z5431,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2413,(R Z6394 u116 116),Z2413,Z2413⟩,⟨Z3564,(R (R Z7430 u44 44) u108 108),Z3564,Z3564⟩⟩,⟨⟨Z882,(R (R Z4990 u14 14) u78 78),Z882,Z882⟩,⟨Z1749,Z5541,Z1749,Z1749⟩,⟨Z2629,Z6797,Z2629,Z2629⟩,⟨Z3760,(R (R Z7627 u44 44) u108 108),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4291,(R Z7830 u116 116),(R u65 Z65 65)⟩,⟨(R u7 Z1132 7),Z5242,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1965,Z5711,Z1965,Z1965⟩,⟨(R u57 Z3034 57),(R Z6993 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4793,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1374,Z5355,Z1374,Z1374⟩,⟨(R Z2213 u44 44),Z5978,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3384,Z7220,Z3384,Z3384⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4932 u14 14) u78 78),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u79 Z1585 79),Z5457,(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨Z2463,(R Z6550 u28 28),Z2463,Z2463⟩,⟨Z3606,(R Z7466 u116 116),Z3606,Z3606⟩⟩,⟨⟨Z908,(R (R Z5010 u14 14) u78 78),Z908,Z908⟩,⟨Z1765,Z5576,Z1765,Z1765⟩,⟨Z2669,(R (R Z6835 u44 44) u108 108),Z2669,Z2669⟩,⟨Z3824,(R (R (R Z7693 u28 28) u44 44) u108 108),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4419,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1219 84),Z5267,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2030,Z5741,Z2030,Z2030⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z7025 u116 116),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R Z488 u78 78),Z4826,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1427,Z5375,Z1427,Z1427⟩,⟨Z2308,Z6074,Z2308,Z2308⟩,⟨Z3439,(R (R Z7268 u44 44) u108 108),Z3439,Z3439⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R (R Z4952 u14 14) u78 78),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1649,Z5487,Z1649,Z1649⟩,⟨(R u57 Z2521 57),Z6650,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3649,(R (R Z7508 u44 44) u108 108),Z3649,Z3649⟩⟩,⟨⟨(R u84 Z997 84),(R (R Z5030 u14 14) u78 78),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1817 u67 67) u103 103),Z5607,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u62 (R u54 Z2790 54) 62),(R (R Z6859 u44 44) u108 108),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,⟨Z3868,(R Z7742 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u72 72) u78 78),Z4691,(R (R (R Z294 u69 69) u72 72) u78 78),(R (R (R Z294 u69 69) u72 72) u78 78)⟩,⟨(R u121 Z1277 121),Z5298,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2097 57),Z5790,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3254,(R (R Z7103 u44 44) u108 108),Z3254,Z3254⟩⟩,⟨⟨(R u79 Z526 79),Z4857,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5402,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2346 u125 125),(R Z6226 u116 116),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3501,(R (R (R Z7358 u28 28) u44 44) u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u1 Z821 1),(R (R Z4970 u14 14) u78 78),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u65 Z1704 65),Z5515,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u54 Z2572 54),(R (R Z6760 u44 44) u108 108),(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3713,(R (R (R Z7562 u44 44) u108 108) u116 116),Z3713,Z3713⟩⟩,⟨⟨Z1023,Z5196,Z1023,Z1023⟩,⟨Z1845,Z5636,Z1845,Z1845⟩,⟨(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),Z6919,(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128)⟩,⟨(R (R Z4071 u14 14) u78 78),(R (R Z7766 u28 28) u116 116),(R (R Z4071 u14 14) u78 78),(R (R Z4071 u14 14) u78 78)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34991 ok34991)
