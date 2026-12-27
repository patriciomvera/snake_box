import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s38310 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326217) (lf 6494019610548032061466) (lf 90117)) (node (lf 3422904355) (lf 1035927979182309430) (lf 3422904355) (lf 3422904355)) (node (lf 34638576148511) (lf 8412526040109193527340) (lf 34638576148511) (lf 34638576148511)) (node (lf 122610245001371) (lf 9150539933640156676168) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 13490004101) (lf 3506491) (lf 7453367402570055188518) (lf 13490004101)) (node (lf 101166882259080) (lf 1144024264971190283) (lf 101166882259080) (lf 101166882259080)) (node (lf 112713432342723) (lf 9371927868729675431980) (lf 112713432342723) (lf 112713432342723)) (node (lf 15504023779) (lf 9372062998708729348180) (lf 15504023779) (lf 15504023779))) (node (node (lf 792721505079361672) (lf 3408249) (lf 999907975907491910) (lf 792721505079361672)) (node (lf 11215908654132681342992) (lf 1035951066443415563) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 57729796874249) (lf 9150449851752004452406) (lf 57729796874249) (lf 57729796874249)) (node (lf 827469) (lf 7010528434717234380808) (lf 827469) (lf 827469))) (node (node (lf 1269787) (lf 918828887084204043) (lf 1269787) (lf 1269787)) (node (lf 100617327796375) (lf 963872585039921210) (lf 100617327796375) (lf 100617327796375)) (node (lf 6107586579) (lf 9150548933142830039098) (lf 6107586579) (lf 6107586579)) (node (lf 16712130775) (lf 7010528436916257636364) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1138823) (lf 3293463) (lf 7453376403172240179226) (lf 1138823)) (node (lf 10773348923200854310916) (lf 963872580610506763) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1144019321196298414) (lf 8043618180232095678508) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1826911) (lf 9150611991234194735176) (lf 1826911) (lf 1826911))) (node (node (lf 9887797105876965343236) (lf 3293511) (lf 7453340383171314171946) (lf 9887797105876965343236)) (node (lf 26941055131685) (lf 1117004866834595916) (lf 26941055131685) (lf 26941055131685)) (node (lf 7822338331541218279556) (lf 7896071253637961613364) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 125909316706469) (lf 9150593986731289870426) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1220629) (lf 94568201674796) (lf 1220629) (lf 1220629)) (node (lf 3691421747) (lf 1117019160754192486) (lf 3691421747) (lf 3691421747)) (node (lf 8043708269824413548682) (lf 8486457137089800208438) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040911023) (lf 891787498379329544) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403094669) (lf 1035922481624170540) (lf 10403094669) (lf 10403094669)) (node (lf 106115288719513) (lf 918844285347528776) (lf 106115288719513) (lf 106115288719513)) (node (lf 1098999269653364932) (lf 8265042170506912530496) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2105565) (lf 7453376395475658784780) (lf 2105565) (lf 2105565)))) (node (node (node (lf 1409392645) (lf 3211559) (lf 909815091028377632) (lf 1409392645)) (node (lf 125906229436549) (lf 954868679756480523) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115288670369) (lf 7896107278036934131756) (lf 106115288670369) (lf 106115288670369)) (node (lf 123710025195727) (lf 9150548943038434689100) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 647179) (lf 3440987) (lf 891817192172601406) (lf 647179)) (node (lf 846773498580123812) (lf 1117009264881107028) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 118210990497987) (lf 9371864822732938641460) (lf 118210990497987) (lf 118210990497987)) (node (lf 108203214782563847118798918) (lf 1103463281961631756) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 14295670933) (lf 116558434197588) (lf 14295670933) (lf 14295670933)) (node (lf 29140480991253) (lf 1026915283241828396) (lf 29140480991253) (lf 29140480991253)) (node (lf 1695823) (lf 9371981917422762115126) (lf 1695823) (lf 1695823)) (node (lf 974899) (lf 7231790286609372577804) (lf 974899) (lf 974899))) (node (node (lf 2214846491) (lf 963869282075574283) (lf 2214846491) (lf 2214846491)) (node (lf 32439015923739) (lf 963886878691082324) (lf 32439015923739) (lf 32439015923739)) (node (lf 135804653068487) (lf 9150539929242110165056) (lf 135804653068487) (lf 135804653068487)) (node (lf 140203773386943) (lf 909828289731313684) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 73735) (lf 3260721) (lf 855785095276511268) (lf 73735)) (node (lf 127005875298467) (lf 918844284206678088) (lf 127005875298467) (lf 127005875298467)) (node (lf 13624713411) (lf 8043735273822407524396) (lf 13624713411) (lf 13624713411)) (node (lf 6510338081) (lf 8265105231896812109908) (lf 6510338081) (lf 6510338081))) (node (node (lf 1140957193) (lf 3309929) (lf 7453367415764194721854) (lf 1140957193)) (node (lf 11879702699) (lf 1117010363385823243) (lf 11879702699) (lf 11879702699)) (node (lf 57729259987013) (lf 9150620987438333214772) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500755045) (lf 7453151213295266594824) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 963870385950048390) (lf 136349643530360) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 65424633159703) (lf 1144013271600185396) (lf 65424633159703) (lf 65424633159703)) (node (lf 16040714439) (lf 9371846811632964010042) (lf 16040714439) (lf 16040714439)) (node (lf 2007269) (lf 7010456379322219577356) (lf 2007269) (lf 2007269))) (node (node (lf 10805780625) (lf 900819985864507403) (lf 10805780625) (lf 10805780625)) (node (lf 12953559227) (lf 1144034162321113178) (lf 12953559227) (lf 12953559227)) (node (lf 6510256201) (lf 9150620994035402981440) (lf 6510256201) (lf 6510256201)) (node (lf 3162371) (lf 909828289865531414) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 155659) (lf 3162383) (lf 7453250302382673575962) (lf 155659)) (node (lf 12013838499) (lf 1144014369970962486) (lf 12013838499) (lf 12013838499)) (node (lf 106115691405487) (lf 7084369473998944649260) (lf 106115691405487) (lf 106115691405487)) (node (lf 999920078253801626) (lf 8412679177889687191624) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 13490135177) (lf 3350935) (lf 8191264187117543702566) (lf 13490135177)) (node (lf 10994466657705893576714) (lf 963882476215304203) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 125907840311491) (lf 9371954890327439704108) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892579) (lf 9150566962934502342742) (lf 1892579) (lf 1892579))) (node (node (lf 5570207763) (lf 3539321) (lf 5570207763) (lf 5570207763)) (node (lf 12953460911) (lf 1117015862219309152) (lf 12953460911) (lf 12953460911)) (node (lf 110514207752328) (lf 8265042165009354391606) (lf 110514207752328) (lf 110514207752328)) (node (lf 69826438291535) (lf 882806691161735176) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10404224882845061103626) (lf 954857688331354156) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 135801968320663) (lf 1035930179077980218) (lf 135801968320663) (lf 135801968320663)) (node (lf 14295916691) (lf 8412724206189379584058) (lf 14295916691) (lf 14295916691)) (node (lf 17114783927) (lf 765688909446594572) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1204363) (lf 3244315) (lf 7453223284083444187168) (lf 1204363)) (node (lf 99517413499043) (lf 1026922976333217803) (lf 99517413499043) (lf 99517413499043)) (node (lf 175926223028256) (lf 9371783753541599313964) (lf 175926223028256) (lf 175926223028256)) (node (lf 69825498701911) (lf 9372062992111659581512) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 112711552868493) (lf 3457357) (lf 8191264189316566958122) (lf 112711552868493)) (node (lf 3020251173) (lf 1144026464867303500) (lf 3020251173) (lf 3020251173)) (node (lf 1630279) (lf 7527172400960118521908) (lf 1630279) (lf 1630279)) (node (lf 134155788124324) (lf 9371972930014716657754) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 10268876947) (lf 100065759117323) (lf 10268876947) (lf 10268876947)) (node (lf 3959840787) (lf 1144050653250650123) (lf 3959840787) (lf 3959840787)) (node (lf 44535388921869) (lf 8412679167994082541622) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911055) (lf 8191264170624869285896) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805747853) (lf 1144008872681259052) (lf 10805747853) (lf 10805747853)) (node (lf 136901614297241) (lf 1026930676404617288) (lf 136901614297241) (lf 136901614297241)) (node (lf 1098999269653250196) (lf 7822338327135587500096) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2089087) (lf 8191264172823892541452) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630683653) (lf 3326247) (lf 6272640672762163413028) (lf 4630683653)) (node (lf 56628540203047) (lf 981890277923356683) (lf 56628540203047) (lf 56628540203047)) (node (lf 9445602264933595545776) (lf 8486403088396713525292) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 140202833862863) (lf 9150566957436944203852) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 81605370723245044590002182) (lf 3162463) (lf 104465953521726) (lf 81605370723245044590002182)) (node (lf 846773498580074636) (lf 1144030862041055243) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 127008023060679) (lf 8486457135990288580660) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407143526567) (lf 1103492970520854566) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 10256777031044682629126) (lf 119856968712199) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 169328347742228) (lf 819754098428919860) (lf 169328347742228) (lf 169328347742228)) (node (lf 7449747535) (lf 7822284280641524072506) (lf 7449747535) (lf 7449747535)) (node (lf 2023669) (lf 8191020978444014092300) (lf 2023669) (lf 2023669))) (node (node (lf 2080595991) (lf 1008905281906409524) (lf 2080595991) (lf 2080595991)) (node (lf 1414162721943142426) (lf 1035944472729141332) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1108007568553951430) (lf 8412679173491640680512) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153061708313116862) (lf 6272586621870053474326) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 1122439) (lf 3391797) (lf 909817290051633188) (lf 1122439)) (node (lf 11208532105) (lf 963880277192015883) (lf 11208532105) (lf 11208532105)) (node (lf 14161600707) (lf 9150539918246993887276) (lf 14161600707) (lf 14161600707)) (node (lf 123710025212065) (lf 9371909876321398472788) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 2214731785) (lf 3260783) (lf 909831583702794302) (lf 2214731785)) (node (lf 11745452199) (lf 1008926169741606923) (lf 11745452199) (lf 11745452199)) (node (lf 44535120453641) (lf 7527109351664846848054) (lf 44535120453641) (lf 44535120453641)) (node (lf 1621353597059760200) (lf 8191029983444245594120) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 88520954929289) (lf 810742494416699403) (lf 88520954929289) (lf 88520954929289)) (node (lf 11437512784544503480342) (lf 918834389742878774) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12396644407632502292552) (lf 8265060181606887161914) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 8523817079) (lf 8781343810401557757964) (lf 8523817079) (lf 8523817079))) (node (node (lf 15100813457) (lf 954863185621057590) (lf 15100813457) (lf 15100813457)) (node (lf 12953559221) (lf 1144037460855996512) (lf 12953559221) (lf 12953559221)) (node (lf 1794139) (lf 7896125307828606435400) (lf 1794139) (lf 1794139)) (node (lf 3260675) (lf 882787995705966614) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 548883) (lf 3293455) (lf 8781415875692177211418) (lf 548883)) (node (lf 15235080355) (lf 900822189115768890) (lf 15235080355) (lf 15235080355)) (node (lf 105015911309487) (lf 7896026213243641315372) (lf 105015911309487) (lf 105015911309487)) (node (lf 14832853197) (lf 8265123239698251857992) (lf 14832853197) (lf 14832853197))) (node (node (lf 221195) (lf 3506497) (lf 7305703380186586021930) (lf 221195)) (node (lf 11745468587) (lf 1008918473160097803) (lf 11745468587) (lf 11745468587)) (node (lf 112713432342661) (lf 9371981911925203976236) (lf 112713432342661) (lf 112713432342661)) (node (lf 1859747) (lf 9150593984532266614870) (lf 1859747) (lf 1859747))) (node (node (lf 12013707411) (lf 3359103) (lf 12013707411) (lf 12013707411)) (node (lf 106114751766673) (lf 1035953267681312868) (lf 106114751766673) (lf 106114751766673)) (node (lf 12175256455500821782538) (lf 9371846809433940754486) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1648386740299874350) (lf 101164197412872) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 12550627475) (lf 981879282806915083) (lf 12550627475) (lf 12550627475)) (node (lf 9076626847213796245654) (lf 918839887301017664) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14698569923) (lf 9150611983537613340730) (lf 14698569923) (lf 14698569923)) (node (lf 9372063017957162926262) (lf 855785093665898508) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 1597587) (lf 3178785) (lf 7453277327278972731424) (lf 1597587)) (node (lf 11611185285) (lf 1116994971229945914) (lf 11611185285) (lf 11611185285)) (node (lf 106115691421857) (lf 7896071249239915102252) (lf 106115691421857) (lf 106115691421857)) (node (lf 69825364451407) (lf 8412670172889455689804) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 13758734477) (lf 3244369) (lf 909828291610361904) (lf 13758734477)) (node (lf 3288702989) (lf 1008922873824018516) (lf 3288702989) (lf 3288702989)) (node (lf 47834057990211) (lf 8412616116499787612212) (lf 47834057990211) (lf 47834057990211)) (node (lf 61029942616135) (lf 9371972933313251541088) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 117110136283283) (lf 105563317919808) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170899) (lf 837764098891923500) (lf 12148170899) (lf 12148170899)) (node (lf 12248998395249496195084) (lf 8265123229802647207990) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 17248936113) (lf 5682263784414951669772) (lf 17248936113) (lf 17248936113))) (node (node (lf 12684796045) (lf 864790088797028363) (lf 12684796045) (lf 12684796045)) (node (lf 16711622837) (lf 954875281389813836) (lf 16711622837) (lf 16711622837)) (node (lf 7986733143) (lf 8412634137495366893632) (lf 7986733143) (lf 7986733143)) (node (lf 1720444884563509310) (lf 7453160227091591118868) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 11074084997) (lf 3260715) (lf 828755800930730020) (lf 11074084997)) (node (lf 10847144912193109417990) (lf 1035933474257109003) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 9445602263833815416992) (lf 7896125292435443646508) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 140202699579599) (lf 9150593979034708475980) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 1695889) (lf 3490145) (lf 999907981276201030) (lf 1695889)) (node (lf 4228259887) (lf 1008923973335646294) (lf 4228259887) (lf 4228259887)) (node (lf 7896134315035445444742) (lf 9150548929844295155764) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407143297191) (lf 16443179112) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 100615582834835) (lf 123155503644683) (lf 100615582834835) (lf 100615582834835)) (node (lf 9002857885867424759956) (lf 918833290231250996) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6375989319) (lf 8486367067296275890234) (lf 6375989319) (lf 6375989319)) (node (lf 2023651) (lf 7010438364923710062604) (lf 2023651) (lf 2023651))) (node (node (lf 6375596055) (lf 1116991672695062580) (lf 6375596055) (lf 6375596055)) (node (lf 105015911276699) (lf 1008923974476496982) (lf 105015911276699) (lf 105015911276699)) (node (lf 1108007568553853078) (lf 8412697187890150195264) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17249067233) (lf 6272631657866327261206) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1122313) (lf 3522869) (lf 6494019617145101828134) (lf 1122313)) (node (lf 12416589989) (lf 1008916277022687304) (lf 12416589989) (lf 12416589989)) (node (lf 8338874188302428700867) (lf 8412679162496524402732) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1153045214564941984) (lf 8412724220483030745172) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 5436088337) (lf 3482023) (lf 999903577189777470) (lf 5436088337)) (node (lf 16040452263) (lf 1117012562409111563) (lf 16040452263) (lf 16040452263)) (node (lf 5436416069) (lf 8486340043499488362550) (lf 5436416069) (lf 5436416069)) (node (lf 16040878251) (lf 7453178234893030866952) (lf 16040878251) (lf 16040878251))) (node (node (lf 101715631349909) (lf 837764092583575563) (lf 101715631349909) (lf 101715631349909)) (node (lf 105015777091751) (lf 1008906382290452534) (lf 105015777091751) (lf 105015777091751)) (node (lf 12396644407632502259728) (lf 7896161328929044070458) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523800679) (lf 6272631652368769122316) (lf 8523800679) (lf 8523800679))) (node (node (lf 123708011454609) (lf 981884780365135883) (lf 123708011454609) (lf 123708011454609)) (node (lf 1548469) (lf 1117019161626607718) (lf 1548469) (lf 1548469)) (node (lf 1558297154224275530) (lf 8486421118188385828936) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3449251) (lf 999881587628425238) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138821) (lf 3277077) (lf 909828290133966874) (lf 1138821)) (node (lf 1351717) (lf 954865384644313146) (lf 1351717) (lf 1351717)) (node (lf 864796144299327662) (lf 7084387488397454164012) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1843421) (lf 8412724213885960978504) (lf 1843421) (lf 1843421))) (node (node (lf 1269899) (lf 3227973) (lf 855785095679164458) (lf 1269899)) (node (lf 12550791339) (lf 1035940073541779532) (lf 12550791339) (lf 12550791339)) (node (lf 125908377247941) (lf 8264979113515059462196) (lf 125908377247941) (lf 125908377247941)) (node (lf 55531981545509) (lf 9371972927815693402198) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 14161207443) (lf 3506559) (lf 14161207443) (lf 14161207443)) (node (lf 1581233) (lf 1117018059967332363) (lf 1581233) (lf 1581233)) (node (lf 13758980291) (lf 9371864823832450269238) (lf 13758980291) (lf 13758980291)) (node (lf 2089199) (lf 7453367386077380771848) (lf 2089199) (lf 2089199))) (node (node (lf 981886983751221386) (lf 1026915282100977708) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12416639157) (lf 1026926278358106176) (lf 12416639157) (lf 12416639157)) (node (lf 5704933397) (lf 9372062984415078187066) (lf 5704933397) (lf 5704933397)) (node (lf 1153058410315284664) (lf 7305766414088694906892) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 872488965) (lf 3293473) (lf 7453340377673756033056) (lf 872488965)) (node (lf 15369281669) (lf 1144016569262653498) (lf 15369281669) (lf 15369281669)) (node (lf 106115691323553) (lf 9150449846254446313516) (lf 106115691323553) (lf 106115691323553)) (node (lf 105784551419033653416149022) (lf 8043744298613848326220) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 385041) (lf 3424597) (lf 909823887121399856) (lf 385041)) (node (lf 103915460059301) (lf 1026937269984591883) (lf 103915460059301) (lf 103915460059301)) (node (lf 98531217785703672605851654) (lf 8043699249423435006004) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273252903) (lf 9371981942711529554020) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 117108257235077) (lf 109961364430920) (lf 117108257235077) (lf 117108257235077)) (node (lf 12550824099) (lf 954857689203769388) (lf 12550824099) (lf 12550824099)) (node (lf 112713499443340) (lf 9150593966940080570422) (lf 112713499443340) (lf 112713499443340)) (node (lf 17181819056) (lf 6272559594774731063308) (lf 17181819056) (lf 17181819056))) (node (node (lf 990895282853200020) (lf 918833289358835764) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 16711622809) (lf 1026932875427872844) (lf 16711622809) (lf 16711622809)) (node (lf 52232641372183) (lf 8043735284817523802176) (lf 52232641372183) (lf 52232641372183)) (node (lf 141304358887647) (lf 7453223277486374420500) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 13221601413) (lf 3457325) (lf 765702103586127908) (lf 13221601413)) (node (lf 15503515811) (lf 1116998270033264704) (lf 15503515811) (lf 15503515811)) (node (lf 5033746499) (lf 8486421102795223040044) (lf 5033746499) (lf 5033746499)) (node (lf 1144037465621446862) (lf 9150621000632472748108) (lf 1144037465621446862) (lf 1144037465621446862))) (node (node (lf 1695879) (lf 3359079) (lf 111063023288394) (lf 1695879)) (node (lf 7449468971) (lf 1026938369496236043) (lf 7449468971) (lf 7449468971)) (node (lf 8486466157489704943750) (lf 8486511179185817124916) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1071983720075411622) (lf 6272523563778688778248) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 819738705199775878) (lf 126454038577163) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 34638307680295) (lf 1008905282778824756) (lf 34638307680295) (lf 34638307680295)) (node (lf 13893198023) (lf 7896107285733515526202) (lf 13893198023) (lf 13893198023)) (node (lf 1859763) (lf 6125012663782550487052) (lf 1859763) (lf 1859763))) (node (node (lf 53330676293649) (lf 837769590141796363) (lf 53330676293649) (lf 53330676293649)) (node (lf 855787295844221082) (lf 1144031963297857622) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8120885333) (lf 9150593972437638709312) (lf 8120885333) (lf 8120885333)) (node (lf 17249018049) (lf 8191102048734865047574) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1188989884648439812) (lf 3522871) (lf 909828290939273254) (lf 1188989884648439812)) (node (lf 101166882275492) (lf 1035937872303685643) (lf 101166882275492) (lf 101166882275492)) (node (lf 55530505183301) (lf 8265123224305089069100) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859683) (lf 8486529211176512684116) (lf 1859683) (lf 1859683))) (node (node (lf 11879456909) (lf 3473779) (lf 891820485338775620) (lf 11879456909)) (node (lf 35737416605713) (lf 1144034161448697946) (lf 35737416605713) (lf 35737416605713)) (node (lf 4899512329) (lf 7822284278442500816950) (lf 4899512329) (lf 4899512329)) (node (lf 15973761194) (lf 6272640657369000624136) (lf 15973761194) (lf 15973761194))) (node (node (lf 828750302635278484) (lf 900814488306286599) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 135802102669479) (lf 864793393237590074) (lf 135802102669479) (lf 135802102669479)) (node (lf 6107603027) (lf 9150539925943575281722) (lf 6107603027) (lf 6107603027)) (node (lf 7986798647) (lf 7453232280287582666764) (lf 7986798647) (lf 7986798647))) (node (node (lf 2885984291) (lf 1026920777309929483) (lf 2885984291) (lf 2885984291)) (node (lf 69823350956091) (lf 7527082324569524437036) (lf 69823350956091) (lf 69823350956091)) (node (lf 12765570287405265141786) (lf 8043735289215570313288) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3211529) (lf 6493992588950267789338) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 155653) (lf 3178765) (lf 7010528444612839030810) (lf 155653)) (node (lf 6644129827) (lf 1116992772206690358) (lf 6644129827) (lf 6644129827)) (node (lf 69823216705591) (lf 9150395803058917769260) (lf 69823216705591) (lf 69823216705591)) (node (lf 120410684874907) (lf 9371900862525073948744) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 10268844169) (lf 3522875) (lf 8191237165519779430438) (lf 10268844169)) (node (lf 1400875) (lf 954875276826345483) (lf 1400875) (lf 1400875)) (node (lf 117111478853827) (lf 8412724198492798189612) (lf 117111478853827) (lf 117111478853827)) (node (lf 1876195) (lf 8265123247394833252438) (lf 1876195) (lf 1876195))) (node (node (lf 1204243) (lf 3424633) (lf 999910174259544138) (lf 1204243)) (node (lf 1369129474381430800) (lf 1035951068926492768) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 7047028745) (lf 7527172402059630149686) (lf 7047028745) (lf 7047028745)) (node (lf 827437) (lf 7453250292487068925960) (lf 827437) (lf 827437))) (node (node (lf 32437673615379) (lf 918828891312324652) (lf 32437673615379) (lf 32437673615379)) (node (lf 105015642742935) (lf 981886983549435962) (lf 105015642742935) (lf 105015642742935)) (node (lf 14430150867) (lf 8412697184591615311930) (lf 14430150867) (lf 14430150867)) (node (lf 16712130743) (lf 7305676342096147333132) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1204359) (lf 3326231) (lf 909811792493494298) (lf 1204359)) (node (lf 11611185315) (lf 981886979388424203) (lf 11611185315) (lf 11611185315)) (node (lf 1581121) (lf 8264979109117012951084) (lf 1581121) (lf 1581121)) (node (lf 53332690034775) (lf 9371972920119112007752) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 112709673787525) (lf 3342663) (lf 7453367404769078444074) (lf 112709673787525)) (node (lf 26941055131661) (lf 1117004865827602443) (lf 26941055131661) (lf 26941055131661)) (node (lf 8412634141899923931268) (lf 8043645206227906461748) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 134155788370116) (lf 9371954915616207143002) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 46732801122323) (lf 98966248153140) (lf 46732801122323) (lf 46732801122323)) (node (lf 3959857203) (lf 1144040757645852683) (lf 3959857203) (lf 3959857203)) (node (lf 1679437) (lf 9150539923744552026166) (lf 1679437) (lf 1679437)) (node (lf 17114718415) (lf 8191246156226359771144) (lf 17114718415) (lf 17114718415))) (node (node (lf 12684845205) (lf 1116987273641295883) (lf 12684845205) (lf 12684845205)) (node (lf 136902151184567) (lf 954873082366558280) (lf 136902151184567) (lf 136902151184567)) (node (lf 1098999269653364884) (lf 8412616123096857378880) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2105533) (lf 8191246158425383026700) (lf 2105533) (lf 2105533)))) (node (node (node (lf 2483134469) (lf 3227943) (lf 8191264183819008819232) (lf 2483134469)) (node (lf 8412526040113556504708) (lf 954868683447631936) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197695665) (lf 8043681230626878980140) (lf 141300197695665) (lf 141300197695665)) (node (lf 140202833862875) (lf 9371909871923351961676) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 385055) (lf 3473755) (lf 909831590682116158) (lf 385055)) (node (lf 792728653582860428) (lf 1117009263874179083) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 127007083520195) (lf 7896161325630509187124) (lf 127007083520195) (lf 127007083520195)) (node (lf 108203214782563847118798886) (lf 1103492969312894996) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7822230218758660702340) (lf 116558433779723) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 169328347856932) (lf 1035922482496585772) (lf 169328347856932) (lf 169328347856932)) (node (lf 5436465227) (lf 9372062982216054931510) (lf 5436465227) (lf 5436465227)) (node (lf 811059) (lf 7305577262904345001996) (lf 811059) (lf 811059))) (node (node (lf 2214846487) (lf 981883680853491723) (lf 2214846487) (lf 2214846487)) (node (lf 1414164371814629418) (lf 981901277200597076) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122609976533143) (lf 9371900858127027437632) (lf 122609976533143) (lf 122609976533143)) (node (lf 1153061708850118878) (lf 7453340371076686266388) (lf 1153061708850118878) (lf 1153061708850118878)))) (node (node (node (lf 188423) (lf 3309873) (lf 891813892295540772) (lf 188423)) (node (lf 8486322024707295297670) (lf 954873081225707592) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14161584323) (lf 8265096202707324796972) (lf 14161584323) (lf 14161584323)) (node (lf 53332689952801) (lf 8412679184486756958292) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 2214731789) (lf 3342697) (lf 7453376422963449479230) (lf 2214731789)) (node (lf 11879702695) (lf 1144031962157006934) (lf 11879702695) (lf 11879702695)) (node (lf 40136939708425) (lf 9371981916323250487348) (lf 40136939708425) (lf 40136939708425)) (node (lf 57731273498697) (lf 7231799291609604079624) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 88520954929301) (lf 139648178380926) (lf 88520954929301) (lf 88520954929301)) (node (lf 11437260579116744491030) (lf 837769596450062390) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 16040845519) (lf 7822338323837052616762) (lf 16040845519) (lf 16040845519)) (node (lf 2007253) (lf 7305604284502109274124) (lf 2007253) (lf 2007253))) (node (node (lf 12953329817) (lf 918834388602028086) (lf 12953329817) (lf 12953329817)) (node (lf 12685107381) (lf 1026943870544150624) (lf 12685107381) (lf 12685107381)) (node (lf 8120967253) (lf 9371981922920320254016) (lf 8120967253) (lf 8120967253)) (node (lf 3187075) (lf 999900282413105174) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 286731) (lf 3211535) (lf 765696604417376282) (lf 286731)) (node (lf 15235063971) (lf 1144014369366392843) (lf 15235063971) (lf 15235063971)) (node (lf 140200686117051) (lf 7379517379178834346028) (lf 140200686117051) (lf 140200686117051)) (node (lf 990912328639266970) (lf 8486466154184659615816) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 7379382255801213173892) (lf 3375425) (lf 909818391173873702) (lf 7379382255801213173892)) (node (lf 10994520702001000833034) (lf 963882479772155980) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 125908377182403) (lf 9150611975841031946284) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007363) (lf 9371927891819419615318) (lf 15504007363) (lf 15504007363))) (node (node (lf 1812127763) (lf 3187075) (lf 1812127763) (lf 1812127763)) (node (lf 12953460909) (lf 1144037459715145824) (lf 12953460909) (lf 12953460909)) (node (lf 13490503816) (lf 8412616117599299239990) (lf 13490503816) (lf 13490503816)) (node (lf 69826438291503) (lf 891813890416492552) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10404368998033136959498) (lf 963864884028997643) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 7010591510958326464662) (lf 1116994972370796602) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14698602707) (lf 8486511182484352008250) (lf 14698602707) (lf 14698602707)) (node (lf 16577781975) (lf 8781415867995595816972) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1335435) (lf 3277083) (lf 7453232291282698944544) (lf 1335435)) (node (lf 125905692565667) (lf 1026922978950807610) (lf 125905692565667) (lf 125905692565667)) (node (lf 175926222913568) (lf 7379562415175108132908) (lf 175926222913568) (lf 175926222913568)) (node (lf 69825498701903) (lf 7896161338824648720460) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 11610988677) (lf 3440975) (lf 909820590197129258) (lf 11610988677)) (node (lf 3020251149) (lf 963886877550231636) (lf 3020251149) (lf 3020251149)) (node (lf 47834058006599) (lf 7822320306140008218676) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892455) (lf 9372063002007264231514) (lf 1892455) (lf 1892455))) (node (node (lf 117108257235091) (lf 100065759813686) (lf 117108257235091) (lf 117108257235091)) (node (lf 12282405043) (lf 1144050654123114616) (lf 12282405043) (lf 12282405043)) (node (lf 42336231399437) (lf 8486466144289054965814) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911023) (lf 8781559980984648679432) (lf 16040911023) (lf 16040911023))) (node (node (lf 12684894357) (lf 819754091852234763) (lf 12684894357) (lf 12684894357)) (node (lf 12953526453) (lf 1035937875659374664) (lf 12953526453) (lf 12953526453)) (node (lf 1761367) (lf 7896125303430559924288) (lf 1761367) (lf 1761367)) (node (lf 69826438225983) (lf 909804097522712588) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 4630814725) (lf 3162411) (lf 828753601907441700) (lf 4630814725)) (node (lf 10846928735012479320070) (lf 1008911876090232843) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 9445602264933595545760) (lf 9150485875051465343020) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 122610245099727) (lf 9371927886321861476428) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 1187979) (lf 3277151) (lf 107764488208452) (lf 1187979)) (node (lf 1433647) (lf 981902375571374166) (lf 1433647) (lf 1433647)) (node (lf 127007486173379) (lf 9150539922645040398388) (lf 127007486173379) (lf 127007486173379)) (node (lf 127008828350631) (lf 1103492970789290026) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10256777044238822162438) (lf 119856968712203) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 101716973625493) (lf 837768496938434612) (lf 101716973625493) (lf 101716973625493)) (node (lf 5302214727) (lf 7896071256936496496698) (lf 5302214727) (lf 5302214727)) (node (lf 2007267) (lf 666609717644263436) (lf 2007267) (lf 2007267))) (node (node (lf 4228112411) (lf 1026919680147488820) (lf 4228112411) (lf 4228112411)) (node (lf 105016045559979) (lf 1117009266021957716) (lf 105016045559979) (lf 105016045559979)) (node (lf 999917328870719638) (lf 8486466149786613104704) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1148553160883421374) (lf 7453178242589612261398) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1237127) (lf 3424565) (lf 8191264186018032074788) (lf 1237127)) (node (lf 12416589991) (lf 963880280748900424) (lf 12416589991) (lf 12416589991)) (node (lf 15235342531) (lf 9371900847131911159852) (lf 15235342531) (lf 15235342531)) (node (lf 141302345490593) (lf 8265123246295321624660) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 3288473609) (lf 3285391) (lf 8191264200311683235902) (lf 3288473609)) (node (lf 12819226795) (lf 1008926172627337306) (lf 12819226795) (lf 12819226795)) (node (lf 7047028807) (lf 7822257256844736544822) (lf 7047028807) (lf 7047028807)) (node (lf 1621361843598311496) (lf 6125012661583527231496) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 101715631349911) (lf 810742500255236140) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015777091763) (lf 954863186761908278) (lf 105015777091763) (lf 105015777091763)) (node (lf 101553310987325458780586000) (lf 8412634134196832010298) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121147495) (lf 6272613637970259607564) (lf 8121147495) (lf 8121147495))) (node (node (lf 15101075617) (lf 954863182198259723) (lf 15101075617) (lf 15101075617)) (node (lf 12953559213) (lf 1035953268822163556) (lf 12953559213) (lf 12953559213)) (node (lf 52232909905947) (lf 8043699260418551283784) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293443) (lf 8191246163922941165590) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 548899) (lf 3326223) (lf 7453277323980437848090) (lf 548899)) (node (lf 12013887651) (lf 900822184887795723) (lf 12013887651) (lf 12013887651)) (node (lf 140200551866551) (lf 8264961094718503436332) (lf 140200551866551) (lf 140200551866551)) (node (lf 1810651) (lf 8412697192288196706376) (lf 1810651) (lf 1810651))) (node (node (lf 352267) (lf 3522881) (lf 7453277332776530870314) (lf 352267)) (node (lf 102815948431523) (lf 1026932874287022156) (lf 102815948431523) (lf 102815948431523)) (node (lf 125908377215173) (lf 9372062976718496792620) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876069) (lf 9371954913417183887446) (lf 1876069) (lf 1876069))) (node (node (lf 14161191059) (lf 3383707) (lf 14161191059) (lf 14161191059)) (node (lf 12953460909) (lf 1035953265466703883) (lf 12953460909) (lf 12953460909)) (node (lf 12175256455500754599946) (lf 7822338321638029361206) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13503584176538181550126) (lf 7231979435594699227144) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14698111123) (lf 1008900880973791239) (lf 14698111123) (lf 14698111123)) (node (lf 9076653869361651826838) (lf 954868684320047168) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14698569875) (lf 9371972912422530613306) (lf 14698569875) (lf 14698569875)) (node (lf 2039929) (lf 882806691430170636) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1597603) (lf 3211553) (lf 855785095008075808) (lf 1597603)) (node (lf 15369347237) (lf 1116994970222805003) (lf 15369347237) (lf 15369347237)) (node (lf 106115691389105) (lf 8043645201829859950636) (lf 106115691389105) (lf 106115691389105)) (node (lf 69825364451359) (lf 8486457149184428113996) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 7527046280383705464964) (lf 3293521) (lf 7453340386469849055280) (lf 7527046280383705464964)) (node (lf 11068262641749675245580) (lf 1008922871206674443) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 56630151012419) (lf 9150485879449511854132) (lf 56630151012419) (lf 56630151012419)) (node (lf 61029942616103) (lf 9371981940512506298464) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 10268876933) (lf 105563317338123) (lf 10268876933) (lf 10268876933)) (node (lf 12550856883) (lf 864785696656195628) (lf 12550856883) (lf 12550856883)) (node (lf 121509793849541) (lf 8412697182392592056374) (lf 121509793849541) (lf 121509793849541)) (node (lf 2097390) (lf 5903624713299868942348) (lf 2097390) (lf 2097390))) (node (node (lf 14832279693) (lf 900818890580885556) (lf 14832279693) (lf 14832279693)) (node (lf 12953526425) (lf 963882480644571212) (lf 12953526425) (lf 12953526425)) (node (lf 6376054807) (lf 9150503900445091135552) (lf 6376054807) (lf 6376054807)) (node (lf 1720444884026638398) (lf 6272586620770541846548) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 13221568645) (lf 3309867) (lf 7010528450110397169700) (lf 13221568645)) (node (lf 88859811120685952352403462) (lf 1035933476740448320) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1597507) (lf 8043699245025388494892) (lf 1597507) (lf 1597507)) (node (lf 1008928926708973774) (lf 9371954907919625748556) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 1433739) (lf 3514795) (lf 108864000032838) (lf 1433739)) (node (lf 7449485359) (lf 1008923970718318603) (lf 7449485359) (lf 7449485359)) (node (lf 8486430125394151096454) (lf 8412697181293080428596) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805189808295) (lf 134703731048522) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 118207768879251) (lf 125354526932999) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857884217955877012) (lf 954862087250280500) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7449731143) (lf 9150449853951027707962) (lf 7449731143) (lf 7449731143)) (node (lf 2023635) (lf 7453160222693544607756) (lf 2023635) (lf 2023635))) (node (node (lf 6375858207) (lf 1116991671687872523) (lf 6375858207) (lf 6375858207)) (node (lf 105015911211163) (lf 1026938372986011734) (lf 105015911211163) (lf 105015911211163)) (node (lf 9076798001593970114710) (lf 9150566950839874437184) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249067201) (lf 828752501456273430) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 1188959098322862084) (lf 3359031) (lf 7453250308979743342630) (lf 1188959098322862084)) (node (lf 11879620745) (lf 1026930675263766600) (lf 11879620745) (lf 11879620745)) (node (lf 1613893) (lf 8486466138791496826924) (lf 1613893) (lf 1613893)) (node (lf 1153045214564941984) (lf 8486511196778003169364) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 5436219409) (lf 3359091) (lf 104460584615998) (lf 5436219409)) (node (lf 16040583343) (lf 1117012563684425818) (lf 16040583343) (lf 16040583343)) (node (lf 57729796874309) (lf 9150422830154240180278) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040681643) (lf 7453205256490795139080) (lf 16040681643) (lf 16040681643))) (node (node (lf 101715094446217) (lf 837764098019508268) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015777091735) (lf 1026920780799967286) (lf 105015777091735) (lf 105015777091735)) (node (lf 12396644407632368042000) (lf 8043735281518988918842) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8523800663) (lf 7010501415318493364236) (lf 8523800663) (lf 8523800663))) (node (node (lf 1008911880453030032) (lf 1008906378532012043) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1548461) (lf 1144040759390879846) (lf 1548461) (lf 1548461)) (node (lf 1558297154224275482) (lf 9150503904843137646664) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3547567) (lf 6272613645666841002010) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3162391) (lf 101165405175834) (lf 1204357)) (node (lf 55528894275619) (lf 954865381221548043) (lf 55528894275619) (lf 55528894275619)) (node (lf 1144019871287689398) (lf 7379535393577343860780) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 14832804045) (lf 8486511190180933402696) (lf 14832804045) (lf 14832804045))) (node (node (lf 1400971) (lf 3162439) (lf 909828291207708714) (lf 1400971)) (node (lf 12550758563) (lf 1035940071326973963) (lf 12550758563) (lf 12550758563)) (node (lf 117111747289221) (lf 9150422829054728552500) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258149) (lf 9371981935014948159574) (lf 7047258149) (lf 7047258149))) (node (node (lf 12013756563) (lf 3539327) (lf 12013756563) (lf 12013756563)) (node (lf 1450129) (lf 1117018061242564708) (lf 1450129) (lf 1450129)) (node (lf 14698520779) (lf 7896161326730020814902) (lf 14698520779) (lf 14698520779)) (node (lf 1958095) (lf 882780299124572168) (lf 1958095) (lf 1958095))) (node (node (lf 10805797013) (lf 1026915279751708683) (lf 10805797013) (lf 10805797013)) (node (lf 101717107974297) (lf 1035933477612863552) (lf 101717107974297) (lf 101717107974297)) (node (lf 5704818709) (lf 7527172407557188288576) (lf 5704818709) (lf 5704818709)) (node (lf 1153058410315284664) (lf 7453340366678639755276) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 1409359877) (lf 3195173) (lf 855771895499833376) (lf 1409359877)) (node (lf 99517413499013) (lf 900825487650652224) (lf 99517413499013) (lf 99517413499013)) (node (lf 141300197744817) (lf 9371810775139363586092) (lf 141300197744817) (lf 141300197744817)) (node (lf 105785658228184424395685918) (lf 8265105227498765598796) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 647185) (lf 3490133) (lf 8191264192615101841456) (lf 647185)) (node (lf 95119232770189) (lf 1026937272601968724) (lf 95119232770189) (lf 95119232770189)) (node (lf 98531217821732469624815622) (lf 8265060178308352278580) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 61029808365607) (lf 9372063007504822370404) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 117110136316053) (lf 109961363914763) (lf 117110136316053) (lf 117110136316053)) (node (lf 12550824083) (lf 963864888458526764) (lf 12550824083) (lf 12550824083)) (node (lf 120960038027404) (lf 9371954895824997842998) (lf 120960038027404) (lf 120960038027404)) (node (lf 2097328) (lf 6493920523659648335884) (lf 2097328) (lf 2097328))) (node (node (lf 990895282853200012) (lf 954862086109429812) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 9150449853405433594008) (lf 1035940074682630220) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 122609976631495) (lf 8265096213702441074752) (lf 122609976631495) (lf 122609976631495)) (node (lf 141304358887615) (lf 7453232284685629177876) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 11074183301) (lf 3178801) (lf 8781415881189735350308) (lf 11074183301)) (node (lf 12282355879) (lf 1144019867529101376) (lf 12282355879) (lf 12282355879)) (node (lf 5570617411) (lf 9150503889449974857772) (lf 5570617411) (lf 5570617411)) (node (lf 1144036915530088654) (lf 9371981929517390020684) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 1695919) (lf 3424615) (lf 1071967774337515594) (lf 1695919)) (node (lf 4228243495) (lf 1035945571099918422) (lf 4228243495) (lf 4228243495)) (node (lf 1646665) (lf 9150593965840568942644) (lf 1646665) (lf 1646665)) (node (lf 1108012517094375590) (lf 828739306377019400) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 963853893275631750) (lf 126454038880358) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 30239992635415) (lf 1026919681288339508) (lf 30239992635415) (lf 30239992635415)) (node (lf 14966972619) (lf 8265042167208377647162) (lf 14966972619) (lf 14966972619)) (node (lf 1728691) (lf 6272586616372495335436) (lf 1728691) (lf 1728691))) (node (node (lf 1297071879269629968) (lf 837769595577647158) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 855787295844155546) (lf 1008926173499752538) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 6510272585) (lf 9371954901322555981888) (lf 6510272585) (lf 6510272585)) (node (lf 2105569) (lf 6494019608349008805910) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1188989885118226438) (lf 3359035) (lf 999900283486847014) (lf 1188989885118226438)) (node (lf 96768164659336) (lf 1117002667811340360) (lf 96768164659336) (lf 96768164659336)) (node (lf 55531042054213) (lf 8412697176895033917484) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913040483) (lf 9150611997831264501844) (lf 6913040483) (lf 6913040483))) (node (node (lf 10805715081) (lf 3539315) (lf 107759119499332) (lf 10805715081)) (node (lf 11215908654132681342992) (lf 1026943867054456839) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 57729259970569) (lf 8265006136212335362102) (lf 57729259970569) (lf 57729259970569)) (node (lf 15973564586) (lf 7010510420318724866056) (lf 15973564586) (lf 15973564586))) (node (node (lf 828746454143238280) (lf 900814492534374444) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 135802102669463) (lf 900822190256619578) (lf 135802102669463) (lf 135802102669463)) (node (lf 5704933443) (lf 8265105217603160948794) (lf 5704933443) (lf 5704933443)) (node (lf 7986667575) (lf 8191102043237306908684) (lf 7986667575) (lf 7986667575))) (node (node (lf 2886000675) (lf 1026920779927552054) (lf 2886000675) (lf 2886000675)) (node (lf 69823350956087) (lf 7822230229749414133804) (lf 69823350956087) (lf 69823350956087)) (node (lf 121510733373595) (lf 8265096218100487585864) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227913) (lf 7453223280784909303834) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 286725) (lf 3195149) (lf 7231889373497756303386) (lf 286725)) (node (lf 11208532131) (lf 1116992771199516683) (lf 11208532131) (lf 11208532131)) (node (lf 96111964126363120197550110) (lf 9371756731943835041836) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 999920078253867210) (lf 8043744296414825070664) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 110511187435657) (lf 3211583) (lf 8191246172719034187814) (lf 110511187435657)) (node (lf 32438613270563) (lf 954875280517398604) (lf 32438613270563) (lf 32438613270563)) (node (lf 125907571876035) (lf 8486511174787770613804) (lf 125907571876035) (lf 125907571876035)) (node (lf 15369789635) (lf 8412697199984778100822) (lf 15369789635) (lf 15369789635))) (node (node (lf 1543675923) (lf 3449251) (lf 111057654382666) (lf 1543675923)) (node (lf 11879702701) (lf 1117015861950873696) (lf 11879702701) (lf 11879702701)) (node (lf 110514274869385) (lf 7822320307239519846454) (lf 110514274869385) (lf 110514274869385)) (node (lf 630829) (lf 7453277314084833198088) (lf 630829) (lf 630829))) (node (node (lf 50031738740763) (lf 954857684640038919) (lf 50031738740763) (lf 50031738740763)) (node (lf 135802505322663) (lf 1008908581313708090) (lf 135802505322663) (lf 135802505322663)) (node (lf 14698586323) (lf 8486484160886587736122) (lf 14698586323) (lf 14698586323)) (node (lf 17114783975) (lf 7453250294686092181516) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1335431) (lf 3162395) (lf 8191264180520473935898) (lf 1335431)) (node (lf 12148056227) (lf 1008908580172857402) (lf 12148056227) (lf 12148056227)) (node (lf 35738356162593) (lf 8412553061706957799468) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690034767) (lf 9150620998433449492552) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 11611021453) (lf 3195211) (lf 7453376411968333201450) (lf 11611021453)) (node (lf 3288703019) (lf 1117004867103031372) (lf 3288703019) (lf 3288703019)) (node (lf 8412670170696942895236) (lf 8265006135112823734324) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 134155788370084) (lf 8486529214475047567450) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 1243022085866012676) (lf 98966248185908) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 3959873587) (lf 1144040758518464614) (lf 3959873587) (lf 3959873587)) (node (lf 44535388921925) (lf 9371900852629469298742) (lf 44535388921925) (lf 44535388921925)) (node (lf 17114718383) (lf 891787499989942280) (lf 17114718383) (lf 17114718383))) (node (node (lf 12684845197) (lf 1116987274916986924) (lf 12684845197) (lf 12684845197)) (node (lf 12416639129) (lf 963880281621315656) (lf 12416639129) (lf 12416639129)) (node (lf 1098995421161226388) (lf 9150485886046581620800) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1810621) (lf 8781541968785162420236) (lf 1810621) (lf 1810621)))) (node (node (node (lf 4630618117) (lf 3260711) (lf 8781559994178788212768) (lf 4630618117)) (node (lf 1368103) (lf 963875882433953856) (lf 1368103) (lf 1368103)) (node (lf 141300197695649) (lf 8265042159511796252716) (lf 141300197695649) (lf 141300197695649)) (node (lf 123710025162959) (lf 8265123241897275113548) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 647199) (lf 3490139) (lf 104465953325118) (lf 647199)) (node (lf 846773498580123788) (lf 1117009265149542484) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 118211393167559) (lf 8265096207105371308084) (lf 118211393167559) (lf 118211393167559)) (node (lf 108203214755541699262988326) (lf 1103492969715548186) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1237015) (lf 117657945825366) (lf 1237015) (lf 1237015)) (node (lf 169328347856916) (lf 1116987275789402156) (lf 169328347856916) (lf 169328347856916)) (node (lf 5436465223) (lf 7379562422871689527354) (lf 5436465223) (lf 5436465223)) (node (lf 679987) (lf 7453151215494289850380) (lf 679987) (lf 679987))) (node (node (lf 4228128799) (lf 1008905279020367879) (lf 4228128799) (lf 4228128799)) (node (lf 1414164371814629402) (lf 1008922874964869204) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 135804653068439) (lf 8043744292016778559552) (lf 135804653068439) (lf 135804653068439)) (node (lf 1153061708850118846) (lf 909808493958610964) (lf 1153061708850118846) (lf 1153061708850118846)))) (node (node (node (lf 319495) (lf 3326257) (lf 909828290805055524) (lf 319495)) (node (lf 11879637157) (lf 963880277192015879) (lf 11879637157) (lf 11879637157)) (node (lf 15235326147) (lf 8412670155297269645356) (lf 15235326147) (lf 15235326147)) (node (lf 6510223393) (lf 8486466160781729382484) (lf 6510223393) (lf 6510223393))) (node (node (lf 3288473613) (lf 3162479) (lf 8191246185913173721150) (lf 3288473613)) (node (lf 12819243183) (lf 1144031961552699403) (lf 12819243183) (lf 12819243183)) (node (lf 5436416071) (lf 9372062981116543303732) (lf 5436416071) (lf 5436416071)) (node (lf 66527500755017) (lf 7453160220494521352200) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 84122774184073) (lf 139648178307083) (lf 84122774184073) (lf 84122774184073)) (node (lf 11437512784544503578662) (lf 864791194214334518) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53331750412365) (lf 7896125300132025040954) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007221) (lf 7453178237092054122508) (lf 2007221) (lf 2007221))) (node (node (lf 15100813465) (lf 918834384642424843) (lf 15100813465) (lf 15100813465)) (node (lf 12685107373) (lf 1035951069798908000) (lf 12685107373) (lf 12685107373)) (node (lf 8120868937) (lf 9372062987713613070400) (lf 8120868937) (lf 8120868937)) (node (lf 3227907) (lf 101165136936982) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 548875) (lf 3244303) (lf 8191120065332397817882) (lf 548875)) (node (lf 11476983971) (lf 864793387331960843) (lf 11476983971) (lf 11476983971)) (node (lf 106115691372719) (lf 7527091331768779194412) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101305051) (lf 9150548940839411433544) (lf 15101305051) (lf 15101305051))) (node (node (lf 1138699) (lf 3408193) (lf 8781559997477323096102) (lf 1138699)) (node (lf 10994520702000933650442) (lf 981896874993221643) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 117111747322053) (lf 9371972904725949218860) (lf 117111747322053) (lf 117111747322053)) (node (lf 15504007331) (lf 8412724221582542372950) (lf 15504007331) (lf 15504007331))) (node (node (lf 10134659219) (lf 3219847) (lf 10134659219) (lf 10134659219)) (node (lf 11879686289) (lf 1144037459110920203) (lf 11879686289) (lf 11879686289)) (node (lf 13490487432) (lf 8486403093894271664182) (lf 13490487432) (lf 13490487432)) (node (lf 1648386740300070958) (lf 909828288926007304) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 10404369013426501148682) (lf 963864887586111532) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 9076653869361651925158) (lf 1144016570135068730) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14430134467) (lf 9150593969139103825978) (lf 14430134467) (lf 14430134467)) (node (lf 16577781943) (lf 7010555458514021908492) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1597579) (lf 3293467) (lf 828755800662294560) (lf 1597579)) (node (lf 125906229436579) (lf 1035930175722176523) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115691421881) (lf 7527136367765052981292) (lf 106115691421881) (lf 106115691421881)) (node (lf 69825498701855) (lf 8043735291414593568844) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 13758472325) (lf 3178833) (lf 8781559999676346351658) (lf 13758472325)) (node (lf 26941055082509) (lf 981901273039798283) (lf 26941055082509) (lf 26941055082509)) (node (lf 56630151028807) (lf 7896107282434980642868) (lf 56630151028807) (lf 56630151028807)) (node (lf 57731273482311) (lf 8486529217773582450784) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 12147925139) (lf 102264782405643) (lf 12147925139) (lf 12147925139)) (node (lf 12550840499) (lf 810742501127651372) (lf 12550840499) (lf 12550840499)) (node (lf 5167996941) (lf 9150548930943806783542) (lf 5167996941) (lf 5167996941)) (node (lf 17114718415) (lf 74773770665992) (lf 17114718415) (lf 17114718415))) (node (node (lf 12684894349) (lf 837768490630152203) (lf 12684894349) (lf 12684894349)) (node (lf 106115288703129) (lf 1117002668952191048) (lf 106115288703129) (lf 106115288703129)) (node (lf 5839151127) (lf 8043699256020504772672) (lf 5839151127) (lf 5839151127)) (node (lf 1720444884563640414) (lf 8781559983183671934988) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 9463472261) (lf 3195179) (lf 7453232293481722200100) (lf 9463472261)) (node (lf 10847144907794593103878) (lf 1008911878976176192) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 9445602264933595480224) (lf 9371846803936382615596) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 140202699612375) (lf 8412724216084984234060) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 1187975) (lf 3318163) (lf 107764488405060) (lf 1187975)) (node (lf 3288719403) (lf 981902372551442443) (lf 3288719403) (lf 3288719403)) (node (lf 127008023044291) (lf 8265105214304626065460) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805726941383) (lf 134702926594110) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 10256777044239291965446) (lf 119856969113690) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 103915996881045) (lf 864790094702706740) (lf 103915996881045) (lf 103915996881045)) (node (lf 6375989323) (lf 8265006138411358617658) (lf 6375989323) (lf 6375989323)) (node (lf 2007251) (lf 8781316788803793485836) (lf 2007251) (lf 2007251))) (node (node (lf 6375596059) (lf 1026919677798285323) (lf 6375596059) (lf 6375596059)) (node (lf 103916399583387) (lf 1144030863786229844) (lf 103916399583387) (lf 103916399583387)) (node (lf 1108007568553951382) (lf 9150548936441364922432) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17249067257) (lf 7453205264187376533526) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 1368199) (lf 3473717) (lf 909817291662245924) (lf 1368199)) (node (lf 11879637129) (lf 981894678989979720) (lf 11879637129) (lf 11879637129)) (node (lf 14161633475) (lf 8043744281021662281772) (lf 14161633475) (lf 14161633475)) (node (lf 140752589668572) (lf 8412697198885266473044) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 5435957257) (lf 3309935) (lf 909831585313407038) (lf 5435957257)) (node (lf 16040452267) (lf 1026940568519524363) (lf 16040452267) (lf 16040452267)) (node (lf 4899528713) (lf 8264979114614571089974) (lf 4899528713) (lf 4899528713)) (node (lf 1621361843598295112) (lf 828747002958528520) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 101715094462601) (lf 819749693805658123) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107957927) (lf 963870386016665654) (lf 101717107957927) (lf 101717107957927)) (node (lf 12396576851988690042896) (lf 9150503897146556252218) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8121147479) (lf 828750301761896460) (lf 8121147479) (lf 8121147479))) (node (node (lf 123705863905425) (lf 954863185889493046) (lf 123705863905425) (lf 123705863905425)) (node (lf 1581245) (lf 1117018062114979940) (lf 1581245) (lf 1581245)) (node (lf 52232909840411) (lf 8265060189303468556360) (lf 52232909840411) (lf 52232909840411)) (node (lf 3318163) (lf 909809593470238742) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195157) (lf 855785094605422618) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 918836583665713163) (lf 15235113123) (lf 15235113123)) (node (lf 140200551866543) (lf 9150404810258172526636) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101305045) (lf 9150566955237920948296) (lf 15101305045) (lf 15101305045))) (node (node (lf 614411) (lf 3547567) (lf 792726999885283370) (lf 614411)) (node (lf 11611234467) (lf 1026932871938015243) (lf 11611234467) (lf 11611234467)) (node (lf 117111478853765) (lf 8264961099116549947444) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731139264549) (lf 8486529212276024311894) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 10403111059) (lf 3408255) (lf 10403111059) (lf 10403111059)) (node (lf 11879686289) (lf 1117018059967332359) (lf 11879686289) (lf 11879686289)) (node (lf 120410416455883) (lf 8265060179407863906358) (lf 120410416455883) (lf 120410416455883)) (node (lf 13503584176538181550126) (lf 7453340364479616499720) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14698373275) (lf 1008900880973791243) (lf 14698373275) (lf 14698373275)) (node (lf 9076653868811560468630) (lf 981890282084319296) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8043744303020015894674) (lf 9150620990736868098106) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 206716307161192) (lf 909828289194442764) (lf 206716307161192) (lf 206716307161192)))) (node (node (node (lf 7158066364012550996100) (lf 3244321) (lf 909828290536620064) (lf 7158066364012550996100)) (node (lf 12148056197) (lf 1116994971498381370) (lf 12148056197) (lf 12148056197)) (node (lf 106115691389089) (lf 8265006130714777223212) (lf 106115691389089) (lf 106115691389089)) (node (lf 69825364418639) (lf 9150539935839179931724) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 139275) (lf 3342673) (lf 7453367408067613327408) (lf 139275)) (node (lf 97318390292645) (lf 1008922874092453972) (lf 97318390292645) (lf 97318390292645)) (node (lf 56630687948871) (lf 7822338320538517733428) (lf 56630687948871) (lf 56630687948871)) (node (lf 65427989127239) (lf 9372063005305799114848) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 12147957909) (lf 105563317952576) (lf 12147957909) (lf 12147957909)) (node (lf 12282388643) (lf 900814493675225132) (lf 12282388643) (lf 12282388643)) (node (lf 112713566560397) (lf 8412724203990356328502) (lf 112713566560397) (lf 112713566560397)) (node (lf 17181819056) (lf 6051198665889813790732) (lf 17181819056) (lf 17181819056))) (node (node (lf 846764701211852940) (lf 918833289090400308) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 16711688377) (lf 981896879154085964) (lf 16711688377) (lf 16711688377)) (node (lf 5839052823) (lf 9371864829330008408128) (lf 5839052823) (lf 5839052823)) (node (lf 141304358953183) (lf 7453178241490100633620) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 10000375941) (lf 3326251) (lf 7305676355290286866468) (lf 10000375941)) (node (lf 11745419427) (lf 1116998269764829248) (lf 11745419427) (lf 11745419427)) (node (lf 4765294659) (lf 8265060173910305767468) (lf 4765294659) (lf 4765294659)) (node (lf 1144037465621479638) (lf 9150611993433217990732) (lf 1144037465621479638) (lf 1144037465621479638))) (node (node (lf 1695883) (lf 3228003) (lf 111063023091786) (lf 1695883)) (node (lf 3154468903) (lf 1008923973604081750) (lf 3154468903) (lf 3154468903)) (node (lf 8486466154191170060422) (lf 9150566944242804670516) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1108016365720846534) (lf 134703731245130) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 118209782161559) (lf 125354526933003) (lf 118209782161559) (lf 118209782161559)) (node (lf 9002857885867424645268) (lf 963869286505037876) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 7449862223) (lf 7527172404258653405242) (lf 7449862223) (lf 7449862223)) (node (lf 2023603) (lf 8781325796003048243212) (lf 2023603) (lf 2023603))) (node (node (lf 1318945) (lf 1116991672963498036) (lf 1318945) (lf 1318945)) (node (lf 102816351084699) (lf 1035945572240769110) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510272597) (lf 8412724209487914467392) (lf 6510272597) (lf 6510272597)) (node (lf 2105593) (lf 7453223278585886048278) (lf 2105593) (lf 2105593)))) (node (node (node (lf 9740205138888510980100) (lf 3408183) (lf 7453277330577507614758) (lf 9740205138888510980100)) (node (lf 12416491657) (lf 1026930675532202056) (lf 12416491657) (lf 12416491657)) (node (lf 46734412128323) (lf 9150548925446248644652) (lf 46734412128323) (lf 46734412128323)) (node (lf 140752589668512) (lf 9150593983432754987092) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 9731940489) (lf 3391859) (lf 891820483728162884) (lf 9731940489)) (node (lf 8781505959783715651750) (lf 1144034161180262490) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535120437257) (lf 7379562420672666271798) (lf 44535120437257) (lf 44535120437257)) (node (lf 15235375275) (lf 720650712538939400) (lf 15235375275) (lf 15235375275))) (node (node (lf 101715631349897) (lf 864785690750451723) (lf 101715631349897) (lf 101715631349897)) (node (lf 135802505339063) (lf 1116992773347541046) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728595) (lf 8265096210403906191418) (lf 1728595) (lf 1728595)) (node (lf 8523800631) (lf 7453223273088327909388) (lf 8523800631) (lf 8523800631))) (node (node (lf 1335331) (lf 1008906381418037302) (lf 1335331) (lf 1335331)) (node (lf 1564735) (lf 1144050654995529848) (lf 1564735) (lf 1564735)) (node (lf 1558297154224209946) (lf 9371864833728054919240) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3383707) (lf 7453205266386399789082) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335429) (lf 3227927) (lf 7453340374375221149722) (lf 1335429)) (node (lf 55528894341157) (lf 954865384912748602) (lf 55528894341157) (lf 55528894341157)) (node (lf 1144019871287689390) (lf 7527109346167288709164) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 1810645) (lf 9150593976835685220424) (lf 1810645) (lf 1810645))) (node (node (lf 1663115) (lf 3227975) (lf 101166478917674) (lf 1663115)) (node (lf 6862972516324592599178) (lf 1035940073810214988) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 125907840311429) (lf 7527136372163099492404) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731139018789) (lf 9372062999808240975958) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 14161240211) (lf 126452897726475) (lf 14161240211) (lf 14161240211)) (node (lf 12953460881) (lf 1144039658134208523) (lf 12953460881) (lf 12953460881)) (node (lf 14698537163) (lf 8265096208204882935862) (lf 14698537163) (lf 14698537163)) (node (lf 1958063) (lf 882780300735184904) (lf 1958063) (lf 1958063))) (node (node (lf 10805797005) (lf 1026915282369413164) (lf 10805797005) (lf 10805797005)) (node (lf 136901614297269) (lf 1116998270905679936) (lf 136901614297269) (lf 136901614297269)) (node (lf 1531270608053633044) (lf 7822320312737077985344) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 140754200461496) (lf 8191210129628363997196) (lf 140754200461496) (lf 140754200461496)))) (node (node (node (lf 2483101701) (lf 3227941) (lf 8191210140623480274976) (lf 2483101701)) (node (lf 125906229502117) (lf 918839882200645643) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197744801) (lf 7527172396562072010796) (lf 141300197744801) (lf 141300197744801)) (node (lf 105785658223678075989245982) (lf 8412679180088710447180) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 253963) (lf 3359067) (lf 909823888732012592) (lf 253963)) (node (lf 97318390243469) (lf 1035944469373550603) (lf 97318390243469) (lf 97318390243469)) (node (lf 98531217821735768226848774) (lf 8412634130898297126964) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 56631493189671) (lf 9372063008604333998182) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 12147925125) (lf 109961364463688) (lf 12147925125) (lf 12147925125)) (node (lf 6863008549520194945170) (lf 981879286968041516) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 990904631520952460) (lf 9150611981338590085174) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 974947) (lf 828743704692031500) (lf 974947) (lf 974947))) (node (node (lf 990895282450497676) (lf 954862082686615563) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1531963) (lf 1117004867975446604) (lf 1531963) (lf 1531963)) (node (lf 122609976631447) (lf 8412670166292385923136) (lf 122609976631447) (lf 122609976631447)) (node (lf 140204310388959) (lf 7453250299084138692628) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 13221666949) (lf 3211569) (lf 7010555471708161441828) (lf 13221666949)) (node (lf 15503581351) (lf 1144019866924613643) (lf 15503581351) (lf 15503581351)) (node (lf 97322144410151951708749891) (lf 9371864818334892130348) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1843297) (lf 9372062994310682837068) (lf 1843297) (lf 1843297))) (node (node (lf 927837190414745734) (lf 3457383) (lf 12348883024) (lf 927837190414745734)) (node (lf 7449468967) (lf 1035945568885194763) (lf 7449468967) (lf 7449468967)) (node (lf 44535120453701) (lf 9371954894725486215220) (lf 44535120453701) (lf 44535120453701)) (node (lf 1108016365720617126) (lf 7010393326728413020168) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 7896026202252887867526) (lf 136349643497592) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 34638307581975) (lf 1035926880543096884) (lf 34638307581975) (lf 34638307581975)) (node (lf 16040714443) (lf 8412616119798322495546) (lf 16040714443) (lf 16040714443)) (node (lf 1108019663920054450) (lf 6493947545257412608012) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1297089471455674384) (lf 864791188308672523) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 846779546229620890) (lf 1026940572009267290) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 8120967255) (lf 9150611986836148224064) (lf 8120967255) (lf 8120967255)) (node (lf 2105537) (lf 7453250300183650320406) (lf 2105537) (lf 2105537)))) (node (node (node (lf 9731907717) (lf 3391803) (lf 101166210678822) (lf 9731907717)) (node (lf 101166211170440) (lf 1117002668079775816) (lf 101166211170440) (lf 101166211170440)) (node (lf 55531042086981) (lf 8486484153190006341676) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913024067) (lf 9371972926716181774420) (lf 6913024067) (lf 6913024067))) (node (node (lf 11879456905) (lf 3252619) (lf 999906876395864132) (lf 11879456905)) (node (lf 1369129474381430828) (lf 1026943867054456843) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 7047094345) (lf 8412580088802280210486) (lf 7047094345) (lf 7047094345)) (node (lf 15168258218) (lf 7453232278088559411208) (lf 15168258218) (lf 15168258218))) (node (node (lf 828750302635278472) (lf 900814488306286603) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 105015642841255) (lf 918836588766134330) (lf 105015642841255) (lf 105015642841255)) (node (lf 6107619411) (lf 8412679170193105797178) (lf 6107619411) (lf 6107619411)) (node (lf 17114800375) (lf 6494019602851450667020) (lf 17114800375) (lf 17114800375))) (node (node (lf 3422871587) (lf 1035927978913873974) (lf 3422871587) (lf 3422871587)) (node (lf 69823350956079) (lf 8043591158634331406380) (lf 69823350956079) (lf 69823350956079)) (node (lf 122610245066955) (lf 8412670170690432434248) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260681) (lf 6272640667264605274138) (lf 3260681) (lf 3260681)))))) (node (node (node (node (node (lf 548869) (lf 3293453) (lf 7305676349792728727578) (lf 548869)) (node (lf 11476967587) (lf 1116992772475125814) (lf 11476967587) (lf 11476967587)) (node (lf 106115691405495) (lf 6863008545114027376684) (lf 106115691405495) (lf 106115691405495)) (node (lf 999920078253867162) (lf 8265105225299742343240) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 13490069641) (lf 3309887) (lf 909818389563260966) (lf 13490069641)) (node (lf 90067113590792198824411146) (lf 963882479503720524) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 117111747289283) (lf 9150593961442522431532) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369789603) (lf 8486484176279750525014) (lf 15369789603) (lf 15369789603))) (node (node (lf 1812111379) (lf 3473785) (lf 122052770775120) (lf 1812111379)) (node (lf 1450159) (lf 1117015860944044043) (lf 1450159) (lf 1450159)) (node (lf 13490503876) (lf 7896107283534492270646) (lf 13490503876) (lf 13490503876)) (node (lf 1957999) (lf 855785093397463048) (lf 1957999) (lf 1957999))) (node (node (lf 50031738707987) (lf 954857684640038923) (lf 50031738707987) (lf 50031738707987)) (node (lf 135802505322647) (lf 1026922979823222842) (lf 135802505322647) (lf 135802505322647)) (node (lf 14295916739) (lf 9150566947541339553850) (lf 14295916739) (lf 14295916739)) (node (lf 17114783959) (lf 8191120057635816423436) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1597575) (lf 3195163) (lf 909811794104107034) (lf 1597575)) (node (lf 15369281699) (lf 1008908580441292858) (lf 15369281699) (lf 15369281699)) (node (lf 175926223028272) (lf 9150422824656682041388) (lf 175926223028272) (lf 175926223028272)) (node (lf 69825498701915) (lf 9371981927318366765128) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 13758505101) (lf 3342667) (lf 909820588586516522) (lf 13758505101)) (node (lf 24741897609229) (lf 1144026463994478603) (lf 24741897609229) (lf 24741897609229)) (node (lf 8412670172895966150788) (lf 9150449850652492824628) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1099004218327990436) (lf 9150612001129799385178) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1243039678052057092) (lf 100065759780918) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 3959840803) (lf 1144050653854679160) (lf 3959840803) (lf 3959840803)) (node (lf 5436448843) (lf 8265105215404137693238) (lf 5436448843) (lf 5436448843)) (node (lf 17114718439) (lf 909801896888844296) (lf 17114718439) (lf 17114718439))) (node (node (lf 14832328845) (lf 1144008871808172043) (lf 14832328845) (lf 14832328845)) (node (lf 16711622839) (lf 1008916277895102536) (lf 16711622839) (lf 16711622839)) (node (lf 9003002017000365523092) (lf 9371846814931498893376) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140753864720572) (lf 909804095912099852) (lf 140753864720572) (lf 140753864720572)))) (node (node (node (lf 2483200005) (lf 3309863) (lf 87967910199328) (lf 2483200005)) (node (lf 56628540137507) (lf 963875879145439243) (lf 56628540137507) (lf 56628540137507)) (node (lf 7121298999747529801888) (lf 8412616112101741101100) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 140202833862871) (lf 8412697194487219961932) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 647215) (lf 3539291) (lf 999903583229689918) (lf 647215)) (node (lf 846771849111306380) (lf 1144030862645379156) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 127007486189767) (lf 8412670159695316156468) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407143526599) (lf 1103492970118201376) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10256632915856606773254) (lf 117657945858134) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1387137825643986964) (lf 1144008873553674284) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6376005711) (lf 7527136375461634375738) (lf 6376005711) (lf 6376005711)) (node (lf 1666396739890462770) (lf 666609716033650700) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 6375612447) (lf 1008905279020367883) (lf 6375612447) (lf 6375612447)) (node (lf 1414164371814563866) (lf 1026937273474383956) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 135804116066455) (lf 8265105220901695832128) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153061708849987774) (lf 909808495569223700) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 581639) (lf 3375413) (lf 7453340379872779288612) (lf 581639)) (node (lf 12416508069) (lf 963880280480464968) (lf 12416508069) (lf 12416508069)) (node (lf 13624729795) (lf 8486457131592242069548) (lf 13624729795) (lf 13624729795)) (node (lf 1585320401457250336) (lf 9150548947436481200212) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 5435957261) (lf 3244399) (lf 891817186803892286) (lf 5435957261)) (node (lf 16040468655) (lf 1144031962425442390) (lf 16040468655) (lf 16040468655)) (node (lf 57729796874311) (lf 7379535399074901999670) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500738633) (lf 675614716265152520) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 101715094462613) (lf 139648178413694) (lf 101715094462613) (lf 101715094462613)) (node (lf 11437512784544503578646) (lf 900819991233364022) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53331750395977) (lf 8043699252721969889338) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023543) (lf 8191048000041778364428) (lf 2023543) (lf 2023543))) (node (node (lf 12953329809) (lf 918834388870463542) (lf 12953329809) (lf 12953329809)) (node (lf 1548475) (lf 1117015863091724384) (lf 1548475) (lf 1548475)) (node (lf 8120967241) (lf 7822338331533634011208) (lf 8120967241) (lf 8120967241)) (node (lf 3252619) (lf 7453340372176197894166) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 286739) (lf 3260687) (lf 765696606027989018) (lf 286739)) (node (lf 12013854883) (lf 864793392365174842) (lf 12013854883) (lf 12013854883)) (node (lf 140200686117039) (lf 7822239236948668891180) (lf 140200686117039) (lf 140200686117039)) (node (lf 14832853205) (lf 9371909869724328706120) (lf 14832853205) (lf 14832853205))) (node (node (lf 106507) (lf 3440961) (lf 7010555475006696325162) (lf 106507)) (node (lf 102816082665643) (lf 1008918473160097799) (lf 102816082665643) (lf 102816082665643)) (node (lf 125907840344261) (lf 9150620983040286703660) (lf 125907840344261) (lf 125907840344261)) (node (lf 1859779) (lf 8486511197877514797142) (lf 1859779) (lf 1859779))) (node (node (lf 10403094675) (lf 3416479) (lf 10403094675) (lf 10403094675)) (node (lf 1450157) (lf 1144037459983581280) (lf 1450157) (lf 1450157)) (node (lf 1663051) (lf 9150485880549023481910) (lf 1663051) (lf 1663051)) (node (lf 1648378493358686254) (lf 101164197216264) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 85232590957989897410068490) (lf 981879282806915079) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9076653869361651925142) (lf 900825488791502912) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14430134419) (lf 9371954898024021098554) (lf 14430134419) (lf 14430134419)) (node (lf 16577650871) (lf 7453277316283856453644) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1335443) (lf 3326235) (lf 7453250305681208459296) (lf 1335443)) (node (lf 12148121765) (lf 1035930178205564986) (lf 12148121765) (lf 12148121765)) (node (lf 106115691421873) (lf 7822284272944942678060) (lf 106115691421873) (lf 106115691421873)) (node (lf 69825364451415) (lf 8265096220299510841420) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 112711552835717) (lf 3211601) (lf 855785096081817648) (lf 112711552835717)) (node (lf 3288703013) (lf 1008922871206674439) (lf 3288703013) (lf 3288703013)) (node (lf 56630687899719) (lf 8265042163909842763828) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731273482279) (lf 9150612004428334268512) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 14295408787) (lf 102264783069242) (lf 14295408787) (lf 14295408787)) (node (lf 12148170915) (lf 819749700382408748) (lf 12148170915) (lf 12148170915)) (node (lf 44535388872717) (lf 9371909859828724056118) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718383) (lf 5534689831825006821388) (lf 17114718383) (lf 17114718383))) (node (node (lf 14832377997) (lf 837768496066019380) (lf 14832377997) (lf 14832377997)) (node (lf 12416622745) (lf 1144024266716463176) (lf 12416622745) (lf 12416622745)) (node (lf 6376054855) (lf 8265060184905422045248) (lf 6376054855) (lf 6376054855)) (node (lf 1720444884563640382) (lf 8781650055176219508748) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 10000343173) (lf 3244331) (lf 6494019616045590200356) (lf 10000343173)) (node (lf 10847144912192639614982) (lf 1026926274868150283) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 9445602264933327044768) (lf 7822338316140471222316) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 140202699612367) (lf 8486511192379956658252) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 1433745) (lf 3342687) (lf 909835988728627270) (lf 1433745)) (node (lf 3288719399) (lf 1008923970718318599) (lf 3288719399) (lf 3288719399)) (node (lf 127008023109831) (lf 8486466143189543338036) (lf 127008023109831) (lf 127008023109831)) (node (lf 135805726941351) (lf 134703731900490) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 84023517546408279781031942) (lf 123155503964256) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9002857885867424759972) (lf 900818891721736244) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7449731147) (lf 8412580091001303466042) (lf 7449731147) (lf 7449731147)) (node (lf 2007219) (lf 6272568601973985820684) (lf 2007219) (lf 2007219))) (node (node (lf 4228112407) (lf 1035926877187244043) (lf 4228112407) (lf 4228112407)) (node (lf 105015911276715) (lf 981902376712224854) (lf 105015911276715) (lf 105015911276715)) (node (lf 1108003719927611542) (lf 9371909865326282195008) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2105599) (lf 8191075027137100775446) (lf 2105599) (lf 2105599)))) (node (node (node (lf 1630343) (lf 3506485) (lf 8781559996377811468324) (lf 1630343)) (node (lf 12416508041) (lf 1008916276754251848) (lf 12416508041) (lf 12416508041)) (node (lf 15235375299) (lf 8265105209906579554348) (lf 15235375299) (lf 15235375299)) (node (lf 123709958095008) (lf 9371927890719907987540) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 3288604689) (lf 3342703) (lf 8781560010671462629438) (lf 3288604689)) (node (lf 12819226791) (lf 1035947767908483083) (lf 12819226791) (lf 12819226791)) (node (lf 57729259986953) (lf 8412553067204515938358) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040878283) (lf 7010456377123196321800) (lf 16040878283) (lf 16040878283))) (node (node (lf 88520954912905) (lf 819749699509993516) (lf 88520954912905) (lf 88520954912905)) (node (lf 101717107957911) (lf 981884784526180406) (lf 101717107957911) (lf 101717107957911)) (node (lf 12396644407632502292496) (lf 9371864826031473524794) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8121147447) (lf 7453205258689818394636) (lf 8121147447) (lf 8121147447))) (node (node (lf 123708011454617) (lf 963870384875814966) (lf 123708011454617) (lf 123708011454617)) (node (lf 12685058221) (lf 1144039659879252068) (lf 12685058221) (lf 12685058221)) (node (lf 50033349713947) (lf 8412634141893413404744) (lf 50033349713947) (lf 50033349713947)) (node (lf 3350935) (lf 909809595080851478) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1106053) (lf 3227925) (lf 891813891624452122) (lf 1106053)) (node (lf 8338730055520019054755) (lf 918836587893719098) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 140200551833775) (lf 9371765739143089799212) (lf 140200551833775) (lf 140200551833775)) (node (lf 15101305037) (lf 9371927884122838220872) (lf 15101305037) (lf 15101305037))) (node (node (lf 1155211) (lf 3457347) (lf 8781442906086034505770) (lf 1155211)) (node (lf 12550774955) (lf 1026932874555457612) (lf 12550774955) (lf 12550774955)) (node (lf 125907571875973) (lf 7527109350565335220276) (lf 125907571875973) (lf 125907571875973)) (node (lf 6778806309) (lf 9150611998930776129622) (lf 6778806309) (lf 6778806309))) (node (node (lf 12013723795) (lf 3441023) (lf 12013723795) (lf 12013723795)) (node (lf 12953460881) (lf 1117018060974129252) (lf 12953460881) (lf 12953460881)) (node (lf 13893214411) (lf 9150503894947532996662) (lf 13893214411) (lf 13893214411)) (node (lf 1958119) (lf 7305793433487435923464) (lf 1958119) (lf 1958119))) (node (node (lf 120409073868947) (lf 1008900883859898412) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115288719541) (lf 1008911879848591424) (lf 106115288719541) (lf 106115288719541)) (node (lf 1744981) (lf 9371981919621785370682) (lf 1744981) (lf 1744981)) (node (lf 140754200477940) (lf 999900281742016524) (lf 140754200477940) (lf 140754200477940)))) (node (node (node (lf 1089541) (lf 3277089) (lf 101165808025632) (lf 1089541)) (node (lf 15369412773) (lf 1144016568389681163) (lf 15369412773) (lf 15369412773)) (node (lf 141300197744825) (lf 8412580083304722071596) (lf 141300197744825) (lf 141300197744825)) (node (lf 69825364418591) (lf 9371900864724097204300) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 253969) (lf 3391829) (lf 7453376415266868084784) (lf 253969)) (node (lf 97318390292621) (lf 1026937269984591879) (lf 97318390292621) (lf 97318390292621)) (node (lf 98530627489893313900199942) (lf 7896125296833490157620) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 65427989127207) (lf 9150621013826612281444) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 14295441557) (lf 109961363914759) (lf 14295441557) (lf 14295441557)) (node (lf 12282388627) (lf 918828892184739884) (lf 12282388627) (lf 12282388627)) (node (lf 120960038027460) (lf 8486511180285328752694) (lf 120960038027460) (lf 120960038027460)) (node (lf 1949872) (lf 6124985642184786214924) (lf 1949872) (lf 1949872))) (node (node (lf 990879889287708812) (lf 918833285130780683) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 136902151184537) (lf 1008918476918358092) (lf 136902151184537) (lf 136902151184537)) (node (lf 47834326425623) (lf 7896161332227578953792) (lf 47834326425623) (lf 47834326425623)) (node (lf 141304358953151) (lf 7453205263087864905748) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 11074117765) (lf 3391789) (lf 7453250307880231714852) (lf 11074117765)) (node (lf 12282290339) (lf 1116998268757737483) (lf 12282290339) (lf 12282290339)) (node (lf 5033730115) (lf 8412634126500250615852) (lf 5033730115) (lf 5033730115)) (node (lf 1144037465621479630) (lf 9371972922318135263308) (lf 1144037465621479630) (lf 1144037465621479630))) (node (node (lf 1433735) (lf 3391845) (lf 999910180299456586) (lf 1433735)) (node (lf 4228243499) (lf 1026938371845161046) (lf 4228243499) (lf 4228243499)) (node (lf 8486466157489772093574) (lf 8412724202890844700724) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1108016365720846502) (lf 5460866824533992112136) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 118209782145171) (lf 125354527252580) (lf 118209782145171) (lf 118209782145171)) (node (lf 1499191) (lf 981883685014552628) (lf 1499191) (lf 1499191)) (node (lf 100949364644900102929465414) (lf 7822320309438543102010) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1859795) (lf 6051225687487578062860) (lf 1859795) (lf 1859795))) (node (node (lf 53330676293663) (lf 1144013269854748683) (lf 53330676293663) (lf 53330676293663)) (node (lf 855787295844221098) (lf 1117010365533585494) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 5839167561) (lf 8486511185782886891584) (lf 5839167561) (lf 5839167561)) (node (lf 17249018081) (lf 7453232285785140805654) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 9740205138888510980100) (lf 3424567) (lf 855785095410728998) (lf 9740205138888510980100)) (node (lf 12416589961) (lf 1035937874518523976) (lf 12416589961) (lf 12416589961)) (node (lf 46734412161093) (lf 9371909854331165917228) (lf 46734412161093) (lf 46734412161093)) (node (lf 140752589652128) (lf 9371954912317672259668) (lf 140752589652128) (lf 140752589652128))) (node (node (lf 10805715085) (lf 3424627) (lf 8191246189211708604484) (lf 10805715085)) (node (lf 1450033) (lf 1144034160575987723) (lf 1450033) (lf 1450033)) (node (lf 7047028805) (lf 7527136373262611120182) (lf 7047028805) (lf 7047028805)) (node (lf 15973761226) (lf 6272631650169745866760) (lf 15973761226) (lf 15973761226))) (node (node (lf 720660063086346376) (lf 864785695783780396) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 101717107859607) (lf 1144014371111813174) (lf 101717107859607) (lf 101717107859607)) (node (lf 5839167571) (lf 8412670162993851039802) (lf 5839167571) (lf 5839167571)) (node (lf 7986798679) (lf 6272640659568023879692) (lf 7986798679) (lf 7986798679))) (node (node (lf 2617548835) (lf 1026920779659116598) (lf 2617548835) (lf 2617548835)) (node (lf 35738356244535) (lf 7379508371979579588652) (lf 35738356244535) (lf 35738356244535)) (node (lf 1558295504352788506) (lf 7896161336625625464904) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178761) (lf 6272631660065350516762) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1597573) (lf 3277079) (lf 8191210137324945391642) (lf 1597573)) (node (lf 55528894275589) (lf 963872583899070522) (lf 55528894275589) (lf 55528894275589)) (node (lf 1144019871287656622) (lf 7822257251347178405932) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1810637) (lf 9371954905720602493000) (lf 1810637) (lf 1810637))) (node (node (lf 9887652990688889487364) (lf 3260743) (lf 999900283755282474) (lf 9887652990688889487364)) (node (lf 1417261) (lf 1117004865827602439) (lf 1417261) (lf 1417261)) (node (lf 125908377182341) (lf 7822284277342989189172) (lf 125908377182341) (lf 125908377182341)) (node (lf 13134550210374361710628) (lf 8412724223781565628506) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 7748434236364146507923) (lf 94568200896523) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466419) (lf 1117019159478976523) (lf 1466419) (lf 1466419)) (node (lf 14698504387) (lf 8412670160794827784246) (lf 14698504387) (lf 14698504387)) (node (lf 17114718439) (lf 7453376393276635529224) (lf 17114718439) (lf 17114718439))) (node (node (lf 12684894363) (lf 1035922479140667403) (lf 12684894363) (lf 12684894363)) (node (lf 12953526455) (lf 1144019868669952064) (lf 12953526455) (lf 12953526455)) (node (lf 121510330671253) (lf 7896107289032050409536) (lf 121510330671253) (lf 121510330671253)) (node (lf 2105589) (lf 7453367388276404027404) (lf 2105589) (lf 2105589)))) (node (node (node (lf 4630585349) (lf 3162407) (lf 7453376406470775062560) (lf 4630585349)) (node (lf 125905692565637) (lf 954868683179196480) (lf 125905692565637) (lf 125905692565637)) (node (lf 106115557171377) (lf 7822320301741961707564) (lf 106115557171377) (lf 106115557171377)) (node (lf 123710025195735) (lf 8486466156383682871372) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 385035) (lf 3391835) (lf 8781560002974881234992) (lf 385035)) (node (lf 103915728511117) (lf 1035944471856726100) (lf 103915728511117) (lf 103915728511117)) (node (lf 98531217821735768159698950) (lf 9150503893848021368884) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61029808136231) (lf 1103492968507588616) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 14295408773) (lf 112160387203083) (lf 14295408773) (lf 14295408773)) (node (lf 1482805) (lf 1008900884732313644) (lf 1482805) (lf 1482805)) (node (lf 120960037978252) (lf 9371972910223507357750) (lf 120960037978252) (lf 120960037978252)) (node (lf 974931) (lf 7010429357724455305228) (lf 974931) (lf 974931))) (node (node (lf 990895282853150860) (lf 954862086377865268) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 34638576050203) (lf 1144026465739718732) (lf 34638576050203) (lf 34638576050203)) (node (lf 118211661586583) (lf 8486457142587358347328) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204310388927) (lf 7453277320681902964756) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 13221798021) (lf 3244337) (lf 7453277329477995986980) (lf 13221798021)) (node (lf 15503646887) (lf 918844280247222279) (lf 15503646887) (lf 15503646887)) (node (lf 13356277955) (lf 7896161321232462676012) (lf 13356277955) (lf 13356277955)) (node (lf 6510338129) (lf 8043744303011894837332) (lf 6510338129) (lf 6510338129))) (node (node (lf 1187857) (lf 3228009) (lf 122058139566174) (lf 1187857)) (node (lf 7449600047) (lf 1117010364392734806) (lf 7449600047) (lf 7449600047)) (node (lf 4899528773) (lf 9150611980239078457396) (lf 4899528773) (lf 4899528773)) (node (lf 9076870067985174806694) (lf 7453115184498247565320) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 963870386017198214) (lf 136349643374603) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 65425170161703) (lf 1116991673835913268) (lf 65425170161703) (lf 65425170161703)) (node (lf 14966972615) (lf 9150485882748046737466) (lf 14966972615) (lf 14966972615)) (node (lf 2040053) (lf 828747003226963980) (lf 2040053) (lf 2040053))) (node (node (lf 10625756967207516225552) (lf 900819990092513334) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 855786745484361882) (lf 1035947771264024666) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8120885321) (lf 9371972915721065496640) (lf 8120885321) (lf 8120885321)) (node (lf 17248821441) (lf 7453277321781414592534) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 110511187370117) (lf 3440955) (lf 7453340380972290916390) (lf 110511187370117)) (node (lf 101166882275464) (lf 1144024265575612488) (lf 101166882275464) (lf 101166882275464)) (node (lf 97926681079912863791333380) (lf 9150566939844758159404) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13060754226330580041762) (lf 9371981933915436531796) (lf 13060754226330580041762) (lf 13060754226330580041762))) (node (node (lf 11879587985) (lf 3375481) (lf 108858631127110) (lf 11879587985)) (node (lf 1369121227842879504) (lf 1026943869671735392) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 5436416009) (lf 8486367065097252634678) (lf 5436416009) (lf 5436416009)) (node (lf 130857051963562) (lf 6494019600652427411464) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 828750302635262088) (lf 918828891043889196) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 105015642841239) (lf 954865385785163834) (lf 105015642841239) (lf 105015642841239)) (node (lf 6107586627) (lf 8486466146488078221370) (lf 6107586627) (lf 6107586627)) (node (lf 16712130791) (lf 828755799320117260) (lf 16712130791) (lf 16712130791))) (node (node (lf 6644097059) (lf 1035927976698888203) (lf 6644097059) (lf 6644097059)) (node (lf 34638576148527) (lf 8264952087519248678956) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610245066907) (lf 8486457146985404858440) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293449) (lf 7453232287984164061210) (lf 3293449) (lf 3293449)))))))
set_option maxRecDepth 524288 in
private def p38310 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x204446688ed0e254ade921884ea56b03ac2a592a2a563150c030845925614ace03092b189d212e2409c81301914abe064880912161fdc03b52ad80c20522955c10303114aa61fb81daa54f198c89752a5a48622c2951c4ef2433018490c52a185420bea94fc8090191473e8e7824c91eb243c47a8746a52f018494b529da486217a94dc45f09a14a66030807aa52f00f4039529581d20b3c423529381d64a462128302a3b7198c2b8484780c2483446688470496003c00291daa41b01843ff88212419480e9018250a51f042c0e48093077e0d740c4927d251b481c414528b919a214a443c1cb0122221a944c8fd11314a1e10382c4a50b043492748a39112228a443c4050312221c466882ca507202c06451eb877e03248f58188a25f03242b8912f10114a061738732a4ff49140ed527d8216051a93dc6231d6149e6172841c850f024c143527787f2109a93ac1d1039e46d41e29273922a21f6487887c906b481c41a527191d62142937c2ef083949b6144926b813e49a642988cd100d499e481888e8fdf1fbc45a52658ed21e52931c915117f243c45f5193a40e213a43dd19310f5240e4828902a4c3204406448b7921e22da92fc3230689454e425915305f549760fd921fa43e473292dc4270feb1fd443d52598ee618a43d8483f86460d0a3f1c7e3107d495e18c8448a4ab0c9420183c49223244c48891b4a4a70bdc13f52518ac6195a927c06b06e6056291cc32324714936032880f108a03243848252a4970a248f4c0c923d22132924c90b1095491e47e8842a48b20d4921c8fd0ff5489e0329226a483018c0649205029d48fe06488090fc71f8c91ec85b060548ee07980c8a4730d0c8c283c4a46f244c43d47e790861f9c91ac8e70e1d48ce1528288a4630d0c8d8d1b10f2948a69148804a45f0a84916c28924572134914d20905fd05be027816ea44f00ec039522581de483a911c90d10094886049806503f6484490fc28910824876486884ca407480c42151ff80ca48423f7c0c90fde204a3f6c83f108e1f8c3f687f7114247fa90dc80d019148660648809101a1f8c3f387f7113a47fe8ff8076a42f23f444e5215907e4842909c847119a2282908c1fb0499483e06488090fc6216c17f520d80e6000c0a3520b813e0bec4029209921a2172900d2010191481e47e881ca40b2074901c8fd101948064079145028d218e3f68862a3ff001c25c481b9216206a8fec063007a03a48fdc073239303248e487f6a3f3108c18151f791d620aa8fac3570835475e8eb883ea3e707240a351f1921620fa8f7c90d104d226e485889aa3db03248f5c82723d3243440551e7887210728f2c7e323c720c40ee51e183b603248e48830a3bf04340ac51dd903e23ac42251db828e01cc8ecc81b23af242c3fb51d5906620564868814a3a70c6422851d18fda211a8e7c84701921fb44084199813206628e6c1fb0495066608a8198a3970bec064885b2393242c40451c7813206628e2c55f0cb5446e3b4911aa3871f3c38f87c490f31d8c246861b0b411fce3f98878a30b461443d51c18ec61e6a108c20f04221d728b3c3ed0c3e459a8dfc319237b1f7439d51bb8e8a17ca8dcc155072146de053853ea36b1da43d85171a2e221ea8d9c34523632404434c90f10d146a63b291a88fe3240c3f8888f084d46be17b8426a35b1f8c456856ca3570fc43d351a986560d428d3c7d5234b1e0c8b751a382420d121d1c7830ebe1f641d1879a8f331d7c3ea8798a3431e3c8cfc75f0faa1e5a8cec7450689466e10480348feb1fd444551958ebe160c8ca51998af217ca8cbc7750f6146560a085a2a3271fd44458428a32310a41b3918f911621ce4898872a31b1d7c1dc879aa31704dc0dc51898ec6160c30e81370b4521ae43584290fe2223a8c3c911230b244c43351838c3a1e9a8c0c321068945fe044850aa2fb18443d3517b8fb21d7c1da879a91ef23dc3a348b9920a22e28bcc77d0f8945de08e917582361d728b9c8c511a6220245ec913117945c648988fea2df1d7c3cb516d8fe221dc1b3516b920a21aa184c31d061203728b4c61f014e07a40dd516783ce029c0dd51278e96449a8b2c3ed0f4d458e175829ca2c3184428d85368d471d84351515f8eea0fec1b2515d803600c425042b9840e0ae414e515b8b8616ec08f45d188ce17423cec7d70f3945668a58f2d09d63c828abc2ff22ab20fc8a9c90b10b545461f283dca29f157c2e18652a29b0fac3d3514b89fa1394792514980de134c3c584d082df01a407d816f0115451e44f914591d6207a8a1c3e3065a0d3a105c0d501b200d2104c20904161d728a0c06f0ab2134289fc77d0f02195289ec7330e760b9c89dc56301b944e63a887570b9944de3ec879c8ccf189c33348c99216232289ac6170a7d44ce3af879ca2631d7c3be879aa25f242c45645d1813a156429045cb8ba21d4c2e546698cd21e9a116c241045a00d2896c61f22570fcc3d351298e9a449e1f691258c3e1e9a891c20d0539235e48788d6a243185c3d3511f8da2443a88ec113023a06e288dc7950f5e23fc88cc9131221445e3a9874d0fae0ea43cd51158b0e162401a51138e820d0a888c32507ee0f0a887c20d05d2098a886d10d0bba177c6d0510d9b3e179c6e3510ba216341c2f38d26a21717742ef8d08a21337346ec85db1b49) (ReplayFast.packedGroup 6 0x5620dbc44f05a222648109009239640bc212824d2416426a0dac1b70f4a06d2905c16d00d6477c7c28fbd008240bc80480ef0122482c156827520ad093681784252012072c168909b00d605b48ef804d00d605b413a905703ee42ac07a808b012e40bc077900901223ef40838047049a0a7c05992fb8c3e06e492ec7a30e75472e0e5809105a201ac07d816902be056400d8103022e043404591cb1f0a426c7de804101ca03ec765827520ae42ac0fb82ad049a108c92e83f106a5472e0d781ad00d605a40ac810d022e057c84d80fb1d9609d41a9925d088b11143d3424d80ca0bec8e5885f11fa1f9441e8843002a088412684b30d3a429428290a2a4bb07cc1dd87d70f2f1e043cb5021a042497297cc289109a243442e8300a5eb039415192a0a5bf040c7d852b984ea3dd2950c093077e0a3442988cd100e3ec4001809e86030b44180525da4ba487e80c81fb01260b4413a8ffb0542487c144525d83f60b447d88103020e49740358fc102ca056292ec06b02da0562180c0ef0601487e426890d10ba487c07980ef2081487e16882fea4130a8c1508f74a04301ac0b481590206057c0fd82d11f6248240e990250b86408480c82751ff6409c15086b924414826168901903f6024c03282751ff6409c150922105121ae44269021121a170c405902525be408a7d8c09303960efc7d8489985a241cc7ff81cb077e22648159089884a03bc1df82d1241241e2419c6632111209e0498837106623ac4868851104e4ae2904c09304ea41340fc82a122a60a32840d20910992266049806b02d2056401780290036040c08b810d1f7622647bc80e50546010492e489980d605a407d808b1057136c07d80931d9206b40c48829105623f4475889910a20a341458013000a07e414f904d016609d4291835104861a4c247847f2101113e227921f20fe42cc85092a120394b66150827520cd48b6167922ca5430244917d0c3245e03cc874522f83f60b3c13a922f20cd487e90f901320ea424c9478fde9f633ec4146521f85a2207c950921f1fba3e141ae92d925b7415c13a909aa5b3039496bc06503ee0ab48ab824aa43f0b4404981fb243e3f2c7a983bf051a2134486885d0546039417f521f86ba07ec049806505a24b5c7b282a3243d4b5e1ae81fb0126019416883bf25f14a8616890731ffe3f5c7bc809303960efc08582a325370a2c7d8d2db10a5207e90a8fb120123f741ae9233103e23ac42282d121364736032827525b2415a7d8c2d11f623f2c1ae81fb012601948e6884311fa213c14482a124fb3fec13a90189f6307ec049806505a20efc146884f109a214c47e890d119a210c42e882d1f6203cc96b8fec9f630efc0e5806505a24734977835d1f6209d47e68fd5084a4a82919c1cb00ca0d7493e52159ffe3f5c08581cb20e60efc04982d1031220ac4758851051a07e4826827520f10c062128300889f113c83f90b3203a428478a81fb059e019403d90e18122212e3fb890b109648ca03dc0eb00f613fc87444d980ca438426c87f70d56242c90a50e180e601ec01f84db253643822b7d2df0a8e198c404890b115a15ba227c44f20ea41cc77e8fff1fae024c1df81cb02164bd40c452f78ff623f442f9290a5eb03ac03083bf01260b44414882b11fa23ac3fd8851051a0014039481d80c201ca227c44f05b620741ae8fcb1fbe3b947ee809101d60efc0fd828d109e213447e890d0ff6217497a92911f993ec604881a90312041c7d852f581d606a49138fb0903b0b6c40e8ef120263f2c07581cf108d4bce0d48fb4903b0b6c032809125f6072c16d92f32125113e97a881d089e41d48398efd1ffe3de4168809324d70efc075803905464976935828a889f0d742278fca903b4bd492e92f50122072c97b907520e63bf47eb8f7905a20efc03082a30516213c47e881d24f94bde0e5809100ca0b6c97b8f0521263f7c7c783bf03f6042c0708039051a213c42688fd121a1f9440e8843101600540a7825301924c0622984b30b561aac2a092ffa16e4bf603784d8a5ef0b6c032809125ee4bee1df81fb25f30a3442788fd1086473297bc2db03964bce9798fdca5eb41fc859901d21423c547cd82cf012207ec07582a3245949767ff90131eca402403282db011e0a8c92e52f39e0603ac42352f18cae19642c5860a8f931c643e787c8a4e349c4415444f81220b6c1ae8fdf1dca3f747a980eb077e07ec151922b0519111e22787a3088d4bbe83c835d1fc131b63148c6c914f2224453523b921620928f2c0ef012a48ec33291e510114bb60828146a5d700c425352e980da0ddc0ac52e782a2047a972c4c90b9d47a68f4828ca5c70a8490752e180ca093296fc0f30a8e0322407c80f019148ee2a1923aa5bb041c0c4528f80ca4a3a96dc8cd105a062296cc1f7049520664758818a5af0d748e652d581264902969c31b25854b4644d87f6a35b03248d68808a59f0c1c06e418d81220632966c83503bd4b2e22c8512a407480c06452c985aa4732452c90d11494b1e04d82e101b901de03080c91012242c3fb8077000a473a962c31501b94afe291856ca40b037404b81ba913b03249028148901b0324404880d121623f43fb889d257e12da961c06d05c60372960c07b248a077a95fc00700ed4af632e8570a5770d7442352b9851a003c0c448118192)) (q (ReplayFast.packedGroup 6 0x3cc8534885a42612e23f1d09b059e1f8c8e6482b880a0b3c064835703f64654420921d051a0a24150882b077e49f2415c093245d10167ff907f20e641d41df82d7080a3de415180e524560a2a202cfff20fe072c83982d7077e41d4064835710563bf47d8902b084a1014442921d051a003c4434fb19f6242260d48fba9f6300ec7ff810701d6072c1df81891052490c40e482b812e3ffc83f81cb20e60b5c1df9075019203d490a9089009a40ac0b481a901163eec0838fb103ea20ac1b7907880f7018403d456f81e615ba436c06110d9202e166880aa2970b5c950510d80ca473a884c0652405244e16e924c921f025495a490d839249d23f6c0670fd9242e0e191fc920b0b5c7d848fd8a8e476a47dc2d1252123e604a92ca91ef443488448f383864bb2478c1c3255923be0e1929491db151495948eb85aa4882472c4ff229501e6030807880eb018403a418981220622125c06504950a260498288831702440c5418f8122063a25dc067097512e603384b8813f023c04f44b780ce12da25fc067097d12f603384bc849f0194127425380ca094a128c06504a1053e031814e8293018c0a4414b80c6052a0a6c0630299051e03181468a23025428840a1811e0282146c0930519144e04a85128517024c14547978ebe1e5a471c16b25d1238648288f691b7241446d4877920a21da42bc90f10ad19fe47e867e8fcb23f43f248df91fa237a41ec8fd1079205e47e881691a7242c94f47e192161f8244ac90b11c9224e44a8892910722544414871912a21c2468c8d311a1231646988c49177234c45d445d91e2117246ec8f111b922a647888a88fd7244c3f548d992262362444c88911dd235644488e2919f222446748b5911222d2466c8cd11d9232e46688e0915723ac465483791d620da41dc90d10751d1e47d8746912f23e43a347eb91e61d1a33fc8d50cfd155e455855688bb225c22e40158fd600523f4c7e900291f963f280148fc31f8400a407381d2018403951c180c20704075803b00e5465603292c8a2c7042c03191f2849b070412651538c3a46528a1c7812381450604d91628f3b1d7c3ce42b981360ae289bc75f226d148604e85208167025c05946a58ec21a921a9c76506a5447e036911e84c701b4131429d81360a72891c09b2245168e3b185a289a701bc269415f80d6057a0b0c06b02c1022e034808a82bb01ac0ae415b80d6056a354c7610d511a9e3b086a68b531d8c2d445a58ec616922d0c7630b41169e3b185a686a31d941a843558eca0d521a7c765069d1e6e3af879a89ab01bc26a44d780de135a268c06f09a1443e0b3928490a71dfc8cf484b8eca450a402c4672281113e036910e82b31f443d340c9889e032483f90b302b240e480e90a1100a3c540db8fc3104a059c861480ba2a60a220dbc0ef036d20160ac9039214242cc17a901d01de07ec048922c85eb4b64861415982c63f0c80e81591e2a42cc85080eb036f07ec04882cf1096489a0acc091214248bc85940c9889e01ac0db80c905ea404c83a90930122072c16d83bf03f60a3442988cd105a202c858824d1f7e059c0ac47fb80d605ac0ac42f585a20bd43fd8fff1eca40247fa808f054607ec97c47fb8396201403287fb1e063e1481780eb00721094039d27f00e51fee032809105a20efc0fd828d109e23f43fd91cb01d63ec40018072a3970b4497a8ede900b024416890731dfa49ac7bc42f585ea40247c290731e06058c7de80eb012200ec91387f9121a20140508705013d0bd60b182d101260bd47da8fff1de23d9401d81fb01d60a8c93642f58126058c168806b03960efc17a81fb051a213c47e91df02b205ac8e551df85a207ec96f42f581263de47dd82a3020e4a6a0b1c06b02c6477a064c44f0192404c83a90930122072c1df82db03f60a3442988cd105a42c41268fbf02ce09344128fbe849b024496e40c9836e113c126900920e63c0c0e580c9205e109417a8fbd104a059c84d486d8cca13fc96048598d1e00d2412c10d101301ac0ac42f581d649fc91340c9819205ac84d40c981ee41cc04b806b02b2040c0868fbd10b203ac03281cb01220b4491387f71216202441280c9031215041fb83f901ba2ddc39782f490b301ac0ac810d1f7a03ac1689227109b1fec47e885f0605111643688f110b109360db844f049a482c222884d1de23fd49498fb502ce4062426c1fb01260b441df9211051a2134486885d25ee059c9559034a5ef3edc955c2a50601482e035844524163bc47fa929323be3ed2949c0eb05a24bdc913520b80d648448ef920aa4230b440fd81071f61482e168809303f60efc146884d121a217477092931f6d11161688efd1ffe40ac07581cb077e109441381da849b024c16881b7089e09340fd844502d6058c8e588fd109e0a341df9018a3971fec7868fc11d8b03ac913444583f60b44035815902063ec480c8ec5035a06bc07b8445217707cc810c7db0e7522663ed866c849b06dc2278efd1ffe09340b59078849b0efc0e5806b02b2040c0868fbb007603ac0308093031220a447e87fb00e506de22781b72026093483a484380d605a40ac480b81224aaa126d09305b602440fd83bf051a2134486880b109e23f442181cb049a40c4858806500d605b490890bd0d7242dc85c80f10192151c85d85c302bd0936035816925be) (q (ReplayFast.packedGroup 6 0x3c9c12685470a92076c1de8f291e56108c93f456f83f60b34427924704960d5c8ff885123ee03bc0e081d500ca024c026880b04ea438414f82a101663ee483690690a460934359856f077a41bc835927f8f82106a93ec45f25f949d614f80b2a4db207401c8f94a4d707ec8f8924924d3092c146924d86ae48be1de8418a45b03ac8ed522b8b864bf200ac0c9002a48a607582a523b5480e35592fca39b06c40d987a72416436e1de90d9831249c414650cf877a062285dd24300e93e9e22f84d29e33049478c81269d8f07ec03282cd01263b1c1508fb9020e3b1401d87f70ff247c492487e1102a092c8ff828d0cfa0494093877907823c6641f857b0fd6219a763c0eb03f60b3490182891f72213c9218ec4900f0a8c07290e08fdf1f0420e47bba1b21ae4867404586e6473200ac015008a03940798fa6808b0054079904101e6011479342fd83523b82022c0f3008a0a84834827521a9011603d80c903f60b344758289109e4874923885d04960d5c0228275035a0bf421181af1d9e43643d386b32396436a25ac7870f850116079804502ea4352022c0df04f210d485d4015819207ec3dd8015244e3dba00ac1fb00ca0b340498ec71dbe0a8c47582890d56213c9459207248e201c12583570fde058c77281c90216052493085ab096a150478f92fd08a6117c00a80451e311fbe76f87ef1dc13b1e763827503f63e54913c2a321c1482617990298ac20372763c1fb1057482487047ef8082027a3ddc0c900f61fbc0d48ec71de606c40d9902903f60b34150882b0512108c42792470f4e1bec37e824b0f761d641ab83dd083548860b990348fdf03243f78ef3243e40a681482752069487e0fd920d859a47d615086b69017013407a80930846202c14f80b30c3e0fb40dc47ef819201ec3f78f0d1dc2041c75f8435035a06bc8fa816b1dca484c1ab921ea3eb3afc07b81fb00ca0b3404981f30f4e3c9c3e8866b1e5207342a3880f243647dc923818904960ef48fa51fd8f820bcc20f47ef80f603248fe920d0fde078c0b481ad035e3f8490983571d9e487e3d39215a3961bea3f7c07b0192013407b829f016606b40d7920d00ca03dc026808b09b6148c16680931d9e1e9c21e81f30cba19ac86a90d70ae607342a387eea42746548ee9162a4230bcc06e520d809a03dc14f80b30a460a840fd82cd086a09d40ba906d03e6022c32e84db20d215cc45888af248e487412591ff051a0d5c35983bd20de0bcc20c51fd8192476e0fd90e1859a1ada845c81b22c510161de820388461062064c0c9205601ec2028efd040641e2145c1c1007601ca101c0ef059a0fd48fe8fbb221e3f5c10182850515080e0e091db04061fdc145d08b2531080e085881b249223c414582890ef616b41e0820306ca1fcc3a342858216070416687f72476062414290e0a117140c845520b886e0eec3e6841aa40707e401e8289256e20728fec0ef059a00ec40e87ff10c60a9417f4405819210128f9c04303f2413604f926905111016202902a9057024c15081f9101510160779079059a09d4415904c81930324202481f86ae0dcc8b18fd6880b41e47bc8405209a09d477e803901ca0a8c16682f4880b039415182cd103d0326202807b019241e28efc46508c61d728edd20d22c64a2c8a282890ffa001440e40c986ae0dcc0d48fd71f76032477e80eb0076473e40e91d922c510162029078a3970bcc3dd841ea1131f348984405880a3bf4075807b216642241fa91cf02d6472c7eb51cf886a03dc1fa81f3035a472c7eb91cda49e057c08b83dd0832106c17987d10f0e191c3e151cb8076041c0e4881d0fee1fe440d8815028e052409283210ef60d0c1b291c990e6219a859c0eb1f630b34415c2a1103f07e435bd22b05111016064907887271f5489940c9859a09d482682a103f20a2490e885d05fe03cc843407b8192101403d9013212642cc0fd82d7077e07fe1ab881e80f7032420281ff00f63e141ab83930d6e3c0a3f1d1c91d891ade01c80e5056320743fc92230562027a1c9d2db01ca0b3c96b42f5a452027a0ffc40503f60b3c03d80c906ae07fc7b282a30512213c923919483ff07ec1678393051a0a241df82a31f3501ee20280c906ae20ac17a8405019201ec80490a11e06072c0ff902f06ae428421282cf0d6e092c00280728d6f428421280eb108a20dc0ed41ff86ae06a47de87e303fe07f40fb803b020e42840e582cf1d8a1fdc3fc923b23e220540c4818b04a2049c09285790d6e219c41f46b78fd61adc85547e3859e092c8e887ff1d8a06a47de407b880a0bd406483570fc63ec478a919523a21ffc03d4fb183f60b3c1ab91951082211490e8837051a0efc7788ff501d610940e281da8fc70d5c3f18f15232a47443ff81a91d8a3f0a3f1c35703f60b3c8ca884123a248743ff828d077e3bc40d48ec51f690bd620280c906ae20ac3f1840501920d5c17a902f2142426c07782cf04ea415c0fb824b23e2216c47d42f585ea487c80e4887820e241217ac1fb059e4654420921d051a0a241df82f48fc7101406483570fc620ae859901321260b5c1df81fb103f0a341c9c84f248e092a1c5c38b0eaa0e4a3f1c04d01ea10140648357059e20ac850881f02d2022c26d88870fc6108c84d81f3239a197442491f1116a216c85382ff0ae60a7c29180b2910f) (ReplayFast.packedGroup 6 0x42b48fe90a885eb0394142c2cf04ea415c156804305e903267ff80c920e505c603d856902e241d480990931e0a0d84818828521711f961a18869111a109a2d6c09102160b540fd8065103a1fdc40d91f111a61f840a4930123fd0a1607481c1012e16b47ef910f050a3efa145c66503b90a1601d80e90382024416a828b103a108c3fb8285019e49aa2d6c10b012216b401f90b50fca1fdc94c850121791f9616a8065103647c4469814923fe15042a285ab0d5649f485b45ad85aa07ec032881d0fee206c8f888d30fc205248ff85410a8a114c2d585ac86c3424c0d48fbf00760d823f1c149228a1fa21b0c43506c242f22d6c6ab25fd0d8607b82d5012e140c03c87f723e249ac8ff80d723f10a1607682d500ca20743fb926b11a6035c85f41718ad201ec0b890731e06019416780eb06c23ef48878fdd035240bc4778357214e443c7ee90090392024404b856f050a15242a380cf215a42a43e0841f084621b22b7c8d30fee155e27f929886c3429c075900901220b3c032809706c240bc0e091c11d8a108c3fb923b11a6093414285490a8e0ef406790ad0fde42a21b0c0eb201202441678065012e03dc142835b1fba07243f1435b886a03dc0b581f3035a0112142d2110a8a01bc85241b7909e49fc903835722c505ce152856e82e305c43f2856900f605cc77890231d8e409a0b9c17101ee0a1406f87e5059a01ec0b981c1036e443c1ad80df019e41a21adc1c1059a3fb408588ef06c20d6c88280650126140c94c87f7103647c446988f123fe16cc2da85ad0d661abc4708556a0d321b427f842325323fbe93587f69f7300cc25141b7836e4a6c763c0df019e0b3428092990fee3ee43ff4285802a3fd20b8cfef0fca15a403d83f502e203bc1428ef1204641a47da910f1f96070c27f866525321ff441b81dc850b3fbc0b887e500f605cc76390b3221e15bc14f80b30a4603bc1428fed09fe199494c92a50ae50a16077828509fe4aaa142c0ef220a0a1495050b381de07540fd929321c106de0db8fc482e31f940fd82cd0ad201ec1fa80151de23fd4859817102d63ed47e5803b1d8a04148fa4fef8fca15a403d83f525223fbc77890691f6a443c7e581c321663fec0d881b32416409a834c1fb059a00ec76290b30fee1fe48f89249102a092c8ff828d0ef248e419283c510fe049443b810506cd3fbe94887e500f605cc7f78ec780aa015c7634fef838207ec1669295221e41a476a8fef021623bc859835720da0d2c8e65069a21e070407790b3245a0a7c059861f0362482c8348fd50a024aae1429298a41703bc1a5920b2543140c94c520b81de07ec16687f70ffa47c4924883704960a340ed8357077a108c1dd920b253f1d7c3d3529b836e3f1a94ac1d5245a4a4e14f92fb01654a463f281fb059a15a403d83f5002a3bc47fa843503e606a40d68fb5008a00ec7e5810521663b148fac7f70ff2492440a828d2472049241ac6610b66077441a8148a2af0b3c35988eba2ae4b823f2c0c91ffd15a607a8069012e01ec3f290752026424c85c806505aa024485f856902ea40c40e080f123e915a604b806901ea42fc809809121260b540fd90bd0ad240c40e080f123f244322b4c0f5009a42f404584db21260b540348097086a07cc32e91f911d647fc14f8849016622d429190bf0ad148362dc814ea17f15042a480dd05e642fa8fcc6b30d7242fc90490b68fcb03d4034809700f647e48399009214e0194167809101e648443f28175205e07048fa47e581e6402404882cf00ca013407a8069012e022c13a84db2156415c906829f0166148c3f2902f038246b4908c5410a92037417990ac8fcb07dc079900901220b3c032843503e606a40d6865d008a3ef42b98fdd020e011c45888af116607243f2924723de218c0c4824b25c2062c18183250ef21abc2bf911111061d1a906c1f7059e0bfc42f883d248e4b8435c90a50a0a428c025869d044147e68fc8fff204607ec0798275241a3fea8fcc07102e5476e0968225006920c62cd81268adf03bc8ed4173802a032403d856f02e6033c07a88311e4d436e1d9841e906303bc0e081fb00ca0b34049883124c24744945886304960a341ab83bd23f21062418d10f1dca042c0e081fb059a151c2a48f291e561f0441c90db084105ce03d80c9002a15bc07781c100ca0b340b98f27012e024c41891f58cca478e46991e2906315042a28549252105ce887805502e609d404580ef23ea136c04b81c103f601944189210a3eb07ec166810b23ea3f52908c0ef059a024c93088d3251622b4144829f054202cc95f9068906301a40fd82cd0a8220c414482a120d21524908906e906303bc0e0884f10a2481c8fb883710614a467958f1f05e601bc06e528582924a340c5527f8382213c428921d240e47dc41b9283031607740ed85410bd2189432e84231e52106c3e086531e5616ac2a981491e3e170c7725103919a1c42418c1dd031617a4312865d0a8219947f69103029216ac329456f838207ec166856f01ea3b8408390d9077a033c07781c110721064211883103b541ae2a38f2b0f823ca241cc35706e6484c7724831819e0b3441c88311f73218c8fc926a8adf07ec166856f054a0a22405c6fd0d061a44121456f83f60b34427924704960d5c03280ef0126070490e928310a220dc8fb856f1dc2)))) (q (q (ReplayFast.packedGroup 6 0xd5c3bc81711f86058c81c80a103ba15948744171a47605c2256c2d501260194427921d2486491c941881d253247fc2a0803f0072136c25686ab1f3e3e9c7d044b1802a01040ae82fd1e0a12c486144b38e621e9a258cf05096640e40a282f709b212c416a81fb252e1fdc8f89249232a47fc146877907820d9c8c7842689b301cc138803d20cd12ce04b806b05aa07ec049806503523f0c083803b103a1fdc8f888d30fc247fc2a084530966037487182e709b243bc2e1855521d505c608387e103160284093867d096615fc23a817085fb0bf47828fe685fb0b5440f884706ba430c08582fd096309c483342fd85aa211c1ae81fb0126019401e92970fee206c8f888d30fc205248ff854108a616ac25886ab25fa438a0aec041002a057417e86249ef31cb43e142fd85aa07ec17e80fd01fe3bcc79381c11ef23b94786910f1e563b841de810721b13de60e082e505aa07ec0498065021643641de8f79083210741ab9163228a203c2a4906a9ef310cc78648398866106217ec2d503f60bf441c8efd9dca3c34022c433221e3cac77083bd051a21448fb824d1de605ac0f983e7008920e678684330216072417282d503f60d6e86c83bd1072106217ec2fd06b53b1634186a286b70d6c7628efc9e570b94219837308313b161ad8ec51f753ca638c86fa9d8b01a4172809701ba150416a8ec50382073482181250abe411481f86bf1e3f1f9c8ff4ec580d20b9404b80dd0a82013416a81fb0126019490d92611d96491c945842f1d8a46541448357053e02cc30f81b9021a48844044efd9f7609dc04b86b700d20b9481a8ec585aa024c03280dd0a823b2c21191e08d6f07040e48fcc86b71adc1ad8fba91e7107420f83e71d890d6e21c816903e6197403482e505aa01341ad808b09b649ac45688f29de31064421811707b93b2e16a81fb0126019490d9261248e4a2c93448f385ca025c06e85410ae2435235bc6b7104f10e417282d503f6072408590d9077a200e20c83572425057602082d503f6024c032801502ba03f407c80ff1de23c547798edf013e3c9c1df882721b20a3476581dd0006487440192830aca02820aec01502ba18963128ef08f770194479882123a24652312c2772031057602081fb002a057417e8f150556452a17ec2d5056209cc13b9064831b09dc977919482bb010416a81fb0126019400a82fd013e057478a8edf1de60efc9478097104e0a3477281dd10a24874035865d23ee4a0c0c685410bd21894794914f01ba3c7c17385531e5505760208015013e3de416a81fb012601941df8905251e0a340818107109e487492392830d6e09dc7e08165232a47fc1ab87bb02ba170c77e46b784ee3f8217ec04103f61adc78a8edf120a041c17e46b780820b540fd8fd51f360efc482928f051a040c7a9884f1086491c35b4fd5802a09dc02081a91f7f430c0fd8905020e3f027ddc2771f293de613b90c29dfb09dc86b854721a93b2603580dc903f072c0e48fe6813f072c0e09038808341cc0208efd103e3de40708039103a1fe491182ab013d20ce01c881c903f005407c809700823bf40308fff012241cc764881f205607040748f0520fe0b94419803b1f7606cc0d887a7210e13fc3989299211a1fdc16c854911a520ce07481c100c20244039881d08461fdc3fe9243103648ec41b81dd10663f5c08591631f1f49340c4483380d603742a0921b05b242340928833210d3c6630d87a69e0b3b2c3fb881d000600144824ecb877e0b5c91d92491d96003c146481f903e41e2763c43905ca06b40d787a70f9e3b1a40fc0411dfa00540d48fbb0076207c3fb881d01da421a40fcfff020e1104839881b24763b2c83f82e506b6207c7eb84190392433a765c3bf03960622763c41d083e3b1619983dc91df0fcc1634041808241e2415c6890df9201e2c188788fdf1c6c06e404184ee0056020801521611bb644488488d6f0d5c8ca40158082005484d45ada5c2004c25c45698abe48aa0b9c2cf0d661c3a0b8c45d112d0496179913a81931a0c37e407ba3ba094200ac041203203240b98014808301ec0b88041024a41d2158c2a723e5049684990131f1e049478280e100720ac47df910f1fbe07242d642b1820e00e407081fb01220b54032881d0fee1fe48f892490fc220548ca91ff05120a343bc867d054e0f0478c4125a1260b547c7827520be0a9c8f980e7217101060b8807b0192049402080ef201207ec1678f6505461ada020c04124523e1401c80ef05610a1619183c2808303bc0208f85050a3c0a1b0c83f230a0f0a17ac357083106de30d85a2808307ec16781b705ea0d8476f8ee50082443c770436181de0d848878f53054647cc13a8fd486c303bc1b041b783f60b3c03285690216070404880ef1dbe0a8c14490d9077a06da2b4c1fb01de09d4415436186c215a402092b88ad303bc9138f4486c30a848f980471e890bd60fd80ef059e0bd476f921f25710bd607782a3209904960648171024a40247b281fb100d0496064817100f600547c2902f05ea3c0c01c843501ca3b2c167881d0ff21ffc911881511960d847ee837302d6443c3fd815f1f7a00bc00d81030232045c092809f067e0a7c15683bb20ae1e4c3c0824321561d7434986a1214613ec3764361807220743fb8435012201940e491cf11a60d5c85385490a8e) (q (ReplayFast.packedGroup 6 0x486c00592e08cdf02542a788d28c4b025c07b80dc8ad3187c8b383ed24091596308860a89b3116427784b1887e12e2256c55f0b7617fc0f4865288eb1a2437b44698c3206fa21fd2d100e910ee08a88428873192c2c58604885f1ac4387435f8cea1e84337435b82ce2022039c425038a01ca1acc1cf06ba051a158c1ad0f4d093601e807483071a4442c41658d8e1b343ae415d8e321cca04fc46b08d21d7203cc09305ae47aa022c3f1069d00ee04982d7077e47a201cd21d0519005601c803b002a3c0c07690a68083475c9704015802a057401dc039008a03b48118039008a038407480b90082005404f8f6f007601e47cd8f95221e209c7a9407983f60efc146884f240e491c91981831ea500ee7a2810702ca3e6c21c82e5007649ac3fb80790a063eaa0b2c1fb1209027e04f8039008a03b407481a92081027e01c80450082005404f80e9016e02e40b28fb7206a041c17281fb086643641de8f2b10063f320b2c0ed087d039e8ef84a0813f00e402280ed008207ec87488871f89011600a86250072010400a809f008a05940738edf01c63bcc786910f104e3b920d9c1430c3a06ea073c27701cd05c62c185a081cf3e5407390d482cb01140b28f0d221e3b9408582e5086607ec05b80b906b5059602a81fb0172037c13b81b102e204340b2815b04e62024045835706fe46541a78841028648742c1828910f249d20b8c0b9016e09dc0d9824d03f63f84085921321b20d5c1de841b03621f3c0b8424d885e10ec0b8cecf0f4d01160fd80b901be01140b88edf01c63bcc4138efc82e309dc0b88f9501c640d20b8c27705ca07ec05d80b901be10e40b8816904e607cc47986190f5206f41f3841906ae46544208849243a222414487110e323eb4153906e82e3209c7f0404582e23b8478680df017202dc1268ef3020e07ec86c83bd05ca10cc0228ee505ea1eea126cebf1d8d07fe47088c10be105c606f8171104e06b421c82e511e601a404b80dd04ee3f840b48ef103e60e1c0c6c6490fa23de204fc09f007200540b88ef301e23c9a0b8c277206a03c486a409f82e2005402080390352027c78680b9031a3e6c07390e8831b07ec1df828d109e491c0c68183a32a0d5c0b1409f83f602e413b8f15013e0efc0ff816282e301047df804103f6005413b8f15110e3b8204fc1fb1e2a3b941df923323260a3201cc015013e060c01c909b201205c47de910f1fba042c0e4843305ca09c482b803d252e473c3fb8357247648bc0c4417188660b94804803b103a1fdc91d824d02e23f72126c10708660b941b98f2b083e0ef41268189205e073407f816b215207cc323815e82e300ec40e87f72476041c0e48f8f239d00e604f909b013e01040c18015201242841588f85007220743fc88152446072c032809105b61fdc46991f125763f74138905703ee1174970835706b20d7c0b88fbd02ce2092158d0a10562402222ec1f7252e475c12542b181f2025c16d81cb25763f74035809100ca09c482b90ab03ee4a5c3fb91f111a64b842a086b3215a0b9c06e42ab8ea21e6a101c32b069d060e04f80151e06057613b909a813f010400a815d013e060c80c843304e23fec17282d51fde4a5a0c1c203039a070417282d503f6024c03282b105561adc7b79043007220743fb91f1249246548ff828d06ae1aac1de818308421f843e08453208a1afc2b4903e8803157c97e42ab85620aac17282d508721172158c20305ca0b541588400887f3b4c763440181f2025c0e681c1018a0b9416a86b7208601ac76481250abe4114820903f0d7e13a43f691fe85570b9416a843324d61fdc94b843f2531080e10181fb05aa12b4144840105563e5222ed26b0fee49b2200c2e5086609c416a8fef252e207401c8f748407100416a845d0fee07ec924828d077a1ff441b91f1232a0d5c23a903505ca080c0ed447588ba1fdc8f8919506ae0b540fd9249051a0ef4172883888bb4a5c40e9299006e000c01d843f01f20b9416a81fb20ca0af405990d90c3e0ef422e81b108ea10ec3e7841c88eb11d476a87a688eb140486a445d9f8e14047e2443f84e2140c836440185ca0b54158c4391fde207401d8ec703523b0a04fc15d0082005404f901d056210fc22e84010fed11764198f64887f057404f801500820ac47b282d503f612b414482a71ff609c480c42b1a03a0ac40e28ff508021fdc40e803b25e5100616a81fb23e249248ca840105190ac680e82b11fea406416a81fb087e1fdc3fe91f1249220dc8ca92a9051910fe94b82711ff50bf621f87a68563406422080f9203a0b540fd92bb1f9605ac0f981a91f6a00ec40e87f723e249248ca828d06ae0fdc201815f173e02863c387d10c8e1f1a04fc15d0082005405080f901fe027c7cd82d50562419c13890c2813f027c16a81fb077e12b414640a182ba010416a81fb0126019400a82fd028a12c40e5809f09b23e6c01c881d0fee1fe48f89249244620548ca91ff051a0d5c3bc83c10306058c05087e11f8619f4093857b08ea225c22e86b921d913660e5809f05aa07ec049806503523f0c083803b103a1fdc3fc91f124921f8440a919523fe0a3433e87790782049c2bd87470fe60d9a258c0150082057417e82d503f6024c03284b1095a0a341df83c11f3600e440e87f70ff21ff48f888d32446205441b919523fe) (ReplayFast.packedGroup 6 0x20240b08097013243b40b38163014228d487587a10f4606ea050c029101243b40b181612312287404b8099014206ec30c85e3144d0286014880921da04d44d789db0ede0c840908161231228740a280d307da0d1420c8a0f10ce21cc1b383fb0bc60282876c029101205848c48a1d012e02640da87fb03ca289c87787a321d943be04b8099037a1e84876c5e3146a43ae3c0879aa1d3238448b50e38e321ce2050ca27014228e286cd1d9028d435e02c80b2a1ab084c10a875ca19f024c1669260a17f1afc25e50bd8216227285cc0950a9a234a85bc65f0c750ade07c82b7016542d63b887aea16703fc06e50b18ac2135a852c2e1056a41b6103829c8cd341b40f990a50cd242c43c3906aa163107c17290ad8fb61cd2855ceb721531c0c647466987760fc43b286689223244447f50a78b1a1704235875ca10301ac8404f8f8b163e3a852d06d077607cc30c83f10eca472c3d350a3889e09ea23dc2b101ba02641ee447788ee298423d8a9288ef11f423b8a728a5314a42928f40a0db07cc30c875f0f021f5c83690a187ce1e9a846c43f096d421e93185f2a10301bc2e5436981ee3d1a1b1c3630e820da242ac88910a941fe02d8142a0f31b4413150758fae1e9a836c41920da033c0f950738f9a45ba418c2e50831012602488308563026c17580dc835f06bc15848199032049a335c11b238d19a63358668913b018c44e4189839206249468148a0df017c01a506d8832106c179864720d71f443e150698f02419e3eb916ea0cb0b3417d9081050d417e2a986b10971413608a8160a08b157c26b45318ab214c2821c32b07e20d42820c3d305d6106281fc3d3228140e63c1839d0f3540d607c80b2a06345ac447502f880e0ccc1eb502b8c3e02c40df50278c3219c2811c3b5226d3f5e09a8350963f08bc1a743ad82760eb41a84b138fb21e9a580c6150f4d2b7630a85a0957b1e0c3cc499f8b16181a48ec683076f123c35141a38346247458041a383462c7c1db8abd0faa068c58f87970baa2b721dbc61d076e267c58943b7876e124c591c5a115371d5c351499f8e06267a53cc58510f122a6175841e85730bb415c43b783462c7c3ea83b68a63119c26943b794f20edc298861d15790ede1db8a79164622a455e85a10ea62a6a591c1a3253e2c7a54dc1a322de2c7a1dbcb23157a0edc2cf8a9b133f267c0d18b1f0ebe44ac0d187d5163d3b1e05882c896472a6c4cf8b2314f12a6e53c8a9b1d8e12647eb4a9b95361c14380899f16263ffe119881e96470fcc5914fd78e062c4a1dbca79076e3b1e55e88a9164714c40d18b1f15df1d7c528c7d50f4d27fe02c853512b3118425048c38432207a454c7a303462c7c8b787810bae2b72298c5e10c322c021dbc15d1646024404a808f20262bbc1db861b0c2a2a6c58085670bea230c45485310e0211cc7628b12876f404c577815d1646168c2c18ec715ba2314317891902ba2c8c3b9875303462c7c2ed8b0112b21f5c88b879b13fe0edc52883fb0f61068e0d18fff157a3f5c2d190270b0629e42ef8adc9faf3ffc55e8fd71626186c811502783463ffc55e8fd7162616a424690238e022a6a809c60f0b0a168a7ffcfd716261c0454d85e3160225647fdc6171fdf07947df4fed865a0f722fcc62f0bf13f9e2c285a69fc30fe41e34fd79fae29e448e85e716013f7e3c7838e9fbb1f7418c87349faf247458081a30bc6177455e8add1fab124c2c185a4923b18647df8619123a02343ed873b01fe3f3689e866c9f7f1f6c33b4f9f86420fec1b344638eae1a94351805f08c61282516c615139f160c2d148b98c4246d21cbc4990d4d068e0908f9f1602068c5778fbf139e22e451683971f8f21fc8b5925e917318641f388b9157a1d8c76948b982ba2c8c3b48091012a1eec2bc88c122d6240c45c83490f2a167410c869b08e61aa45894fc38f1e05541c74fbf826a2562779c29722a1068e0d185850b162af42ec8adc9da71f6c3d341a39f3e2c0430681211da6181c3028ef316261d843ed81a30f4d3bce3808fbe9da718340ae8b230ed2188431f8add1da624543d88ef3145a0fe452887df22ca1d8c2ec8abc9de7057459186210ed23b4c48a8ef30f613f0634186f69f7f146c54d4ef387ea18340ae8b2307ce06541ec874f06661e9c4ff87df07f62942769c6410c1a21a443e8397145a0654769439782ba2c8c0488093079249541e3832313fe0fd41fc89cf14a20e5c1f887df03d6112a769c91d011a0f9c77983d907ba0bac06e889722d206ec54d80a51da53bce18f832d1de53eee1fa83d89f3f3e7c2f18abc9f6f184428d86049f6b184c7c74fa78f1e05542e64f9f826e25627c7c1950c0d3dd63418f6f89261a8a795c7a30e653c9e30e85a08beb189c2fa4ec7812202542ba85851d8d3c36044850c9e0b1f748e94f0385d6107277ec7dd0f4d05763e7815c9de70d144e74ef1827e169a772c6870d0a00d2770c5850c093b7e3b087a69dab0c149624ed38e0a267a767c3e50f4d3b1e2fb8aee9d871c9439188970ce53afe39280dc920b499c214489783d20372443c14106a5216609b85a29087124c2d0483387ea10a2413c2970df1207e34186a4902b0a5c1eb480386460f223fcc30b08911f861f387cb8c261e9a3ddc5790bed1d1e17583d308411ade3c387ca8ceb0194450921723a2))) (q (ReplayFast.packedGroup 6 0x41ee035806f0b961e6c1dc89449fc71df4839479b8f3601ac03785cb00da43447f1907b0b6a1e643bf8adb0d72437a3cdc0d900de01ac3cd87cd0cb2195c3c0922f8b16173a3cdc0d90f3643ac916c77d0cb148ae12991dd029d48a61fd9197244f109c911c893123540ae1f9902aa443184c0ca81b8a43f086417b827aa42701bc036871f0db944961f89124a4231a0436d489f8ffa227c274920b896e001c03a52058de61bd436a51f9859e44323f6c7ed25c147d619983e507b147ce22a84df096d47ae0fb91e985ba4b828f0cf27028542ee85d88b0a3a7013407a808aa39b082c26951c38ac2134a8e0c7cf1ef1464e34486d4a32314d48b3c4610a41458e3c487c48bff17fc8e3514f881619348e3514d8166452e1f39124a27b17b40c7513b8392042c0a751378b1a44c6237875ca22f0334065846100ba00d2887c6010ba1441616a8252a1df04642df81608a2b184428a8438a187072484bc10b250942561f981bb08d2043c8e350938c8e1f44336502f87c240ba848c06b02b600a406e507187c21e9a82ec71f20b71e143e150598b0641563c7875ca09f1f7c8a650498b0e128a1cdc39b20850ae634180c905721bda801c51b0a79400634086a292b31a94351805f12b13ff63c785c89ff31e8428b853a9fef0cc409883529fb700d488a812f0b453f4631385f09f930fcc05882c49f1b029c29d4f5d890a125c01a4aeb80364baa490c3fb085120ae04e809b1055039604b809b047a0b1a020c04100e9010e02180e512e5110604e809b0ea21bf2021c4411242010c4b7c96f134926363c291c292df027404d80c90fb31c0c58d404380861f6487587d912de0fb43af898d224a27b24b7c0430fb225bc3108b0f22622baa587c09d0132184c304496f80861f644b7913107da16ac02187d901aa034c21086590896078c863840312cd2bae5878aeb0c522be2587c6230c5e2c3a77fc61721d924864908eff1eb93df60f784509ebb11047ab870315fd3d5e04e809b01913bfe4908eff0cdf18741f6866e9dff178c04e809b0e06032455d4ef78c3e14ea4f6c70513d93b6638387ae93131c5c39a4921924226224cbc2370d4926264cb89889457183486149978882178c4cb4921924228ac04b809907da04dc0de4a2b8c36204629689828087010c4fa83b3124119be3b18efc8a5b027404d870101922672070c2330585010e02180e088830fb404b809920910ffe3c592e481cb027404d8703019228aa070c3b3125d010e0508097013602641d983ab07da06cc22084351eae14b47c683b307560fb40d98441086a3d5c069809d012e023404d802b01ca038402183ff055a3d3c1ae8f7687ff3f6c1ae90708087098c137804281c3025c04d908f055a3e02021c6ab03960ffc20180431f0a3d3c7be8f891db2018c48780eb1f061b443378f8a80871aac15680431fb63bfc84a909300c6038426c90910da2425c337c54f102103961d983ab07da06cc22084351eae108c069809d012e026c0158f5d20a63fe47e88f7120ae413c0e583ff04c609bc03180e520b21aac77b890f20aa1b4482d866f24793d7614f809d0032026c0158fc89eaf0a7c04e80970032026c0158f57077e0a9c7e482a29eaf0a7c04e8019013600ac7ae8f571f9303241214f8d9eb63f24800900306ba0ab47fe82671fed0a9e15382a11f193dce4808869107d3d7604b8099054e0a847ae42a39ee60a8c82e50ed813a025c29d50c3813a02643218608a09318640f581ba93db027404d870313d93fe68298fd106ba41227c8c09d0132183c50e41b3812e00a400c8099036606d27abc097013602647ab8ff705463fe254bc09701360b1250ec5850c1526be1f789ae93f71f5487549f587d627d226cc54b09b121be1b3886f0f2927d604b809b137125be296896e93db032454b49e7813a026c79449b986160b124d7c22f058d25ae8b6891690df1fcc48445698c8e19c2296c09d01361c0c4dc41638c4e17ca050c0a1005220240b08145012e02644d7886f0ad214b43d087a302c515a64378029101205848c480a1028a03540698021013a025c04d809907ea10641f681e30ad241840da8121026a25ac4f38701137303244fd496b917626fc2f189c891771dbc192834523920d9a296c52d07da078c22541638376058c0de452d813a026c29683f1026a0d443ac86fc8a5b02748c48097013622ec1f982c5058e418417b8219143a43b47c890c31d9a1e9c213861f111a21a4296883f137122ee8c4896b20c243b445d89ed0bc627d2876ca430bc62932830c097013218640f281ba92d746243d290611176290c2f18fef149922ee3b78325012e026c04c83f7117642647c8836703aa21d443b81b510d2223c0908427068a0a8c4b550618f4a46244f685e31fde27d250eca1d0bc6290c1fb89ec943b29341fb89f491771dbc19283f7232121be0148809135e02840b080d310de1e8c1f983ed07e2106445d49af812e02640b58167036922ee04e80970032026c8758a0714b226941fb90991f220a9c405906090df00a440481610142034c04e8097013221bc0f181630ff610640de87a10c3e43ac5528a0714b20fdc7c8852d218521be014880902c2462404b8099036a06ec090813502ce1e8430f861321d62a945798ac513aa15e404e809b24be21bc45d859d08fa032458d40a18052) (q (ReplayFast.packedGroup 6 0xc3c7e453c98bc634d29e3c6290f59236646c88fea78b075441953c386361cea9e0c5e319b14efe1fa91aea77b36f49ddc703185d4ee617b873aa76f1c1c9d45281a5021cea9dac6792767086435253b18f02467a9d7c3e715dd4e761f3819527394eb60ea842aa59f0c6c96753ab8efa1f0a9c7c76b271d4ea617b8736a74f08749d2c321068544c62369130a7471f5439953a1a49a1b641328736a73f17642f18e8ca73b181c9cdc74d0f4d4e4e1909392a73315549075397861e0b029cac2f705814e161879384a72708641a153918aba1ce29c7c6e10f294e3620987890f8d46768ce859ca7170c3c39d53898f161b529c3c50700a6142a9c2c23305811a9e23086a6a7071da43b88eb6a7032394537537fa22a16829bec7870eb94dee3c586dea6f3027488a85a10b4611840978034a6d7186c9b5537797c64dd62f38ba8a6e71cfc3d853718c523a12778c61b09363bc29b7c7cd26214db64728a7ea6d712642d0536991ca29ea9b3c8e514754d96090925e900706044015363830206ea9b0c7450bed41d63af9074a6bf1d5c36a535d8b1a00d29adc1d503754d6618782c8a6af1dd41fd87aea6ab04840c081bca6a71f6c3995351918a24643d6534f8fb64cea9a6ced50e7146168c28284a697185c44c534987f249948b88284a2e745cc3dd446f88de11843515347842a081c3525323a646245a9a2c1550b954d0e8c387aea683123c800533f8f02172299ec77f0da9397e31386291cbd4cee1878738a67317742f38df6a66f15e47e85335806a0cec999c58f0eb94cc63138910a65f4604818842aa65b189c914532ba2324c028d6c0f323592c4e3af8b12a653200c8c2883ea64f0fe46c84efd87d63bf2992c05f0a7d4c8e4819264a6430c4c96246a784661a9a98fc3f9247126ce47289b2a63b08cc354531b8bc2178c71053198bc61754948531784661a9298ac8e514c54c4e0448176a6231df43e3530f8bc2178c2ea8e0ca61b17842ea8ba4a61717745e05309861a0b22983d2730f5d4c162f085e319654b6e2f18b5ea12b186484a51db846a476a41ac1c7106901e60e580788077072c01d486d81da21b244fc0ed25b50a9e076889e85470a9c151530381e60c0a85bc547216d10be2a9842ea27b073489e50038c22400a82cc76320b1409e0f29026a17f154c85f52f785ca42ca2b4c7d10ad1062608581888bf315f42fc48fd81e223f247dc0ef11f5434630992f69faf0fc47eb48cb945a232a1f4c61f21a10eb61f483aca0f30bc483c530187f6465a7c7c6131f1d4bfe35f81a281cb0fbc072452d8e0a14b21cdc135073541763e7905ca2f31f348bc512385d2448a97dd2f314514be635f87eca5ef065430452f58c0e1d6c1ee52f38122024c40152ef8ac64bb617680dca5d70ccc1c652e98ea645ba258c4b1049d4b963ac86daa5bf1d6c1c84669886a19a2180c2a106011fb625887eca5bb158c3e08656a20b07ec882526b8c2a168a8acd15909da49aa8e2c5bb238917fe08e85fea5b713fc3328570a5b347740a652d783ee0b6c12552d18b0a181a965c75d23be4b263468034a58b1f7439c52c18842107c1f083dc8c07047430191c6a29f0f4c1758373022a058420c8747238e162c8a787870b9111fe02584f30d3a11fa95fc55b0c02195a95cc115249d4ade34785190ded4ad630c83f31da50d6e086836f06b54ace1028262a4d30a5c160444b83c60fb43e9844a95a31c142b64ab195a22ac42ee8aaa95a3178c2ec8ad0a3d319ec774c6e124d21e524a7c94f00de01ac2ea85e3128a257477485ca9fd31afc8f444e38c3e06fa26ec06b09ba138c2748fe8a55b0d5c82048cb80d601bc2e580d92026232c32b52ab84e21a92954c6110a754a9607481dca523420456f52858c3a273a792c027002e18549484f218ea6168a773c7570b4d3b8e79084f31e491386270928489bb01ac0348ee309ba3b9a270c4e709c14a7e3ed867288870d5c88442fd88860bf294dc0eb059e234c44e87f700062072946c06f00d24a3427584f71e2d4a4e27c850321f12396037806911ca4a6c9498f20a53713ac2768f2ca52b07ec88651ff85aa47fa949c06f24d524464889264a523185c250528f9e161394787483b90762172946c06f00d23c94942c4df1e3949fe92392e0a4eb070c0ef526d832a0ccc1ec526b89fe140c87f52698fd623fa270c4e11e35493634086a4a47b1d5c3a885cea24b1d94892523b85b64aea838c7dd20e11b7643483488db31b743a886d8a467140c27690d2a45f003425f522d8f9e3b7a910c81b028d484e3b487aca1cb146c37b50df8fba4592868c0b10a7d42f60fb91f8a1431e14909508587f246d283dc1c92179232e3c388caa0e721a41a144b1802600142584ff187ce48827f5c3ed23053f663fb889b096d092694b87f70492234a7e7c3b907251f9619087e49e473c8c2ea85e114cd3c8e53785d715a11bae3758ee98f3641cc06c806f00d619649178656919701bc03585830b9d1e6e06c878124591bae83d879b1e4642141dc8ee900d601bc7f584ed019a07cc7e780e900d601bc7f5806d1fb21e4c94c8ff10ffe1ae446586eaa10b0ed43cd4f238f360ed483d85b50f363c8c4a785d512820e9c037861d00da42143af80d7124e0d74872841f08321f348504f2387721e6a774c06f00d601a477485b51e45) (ReplayFast.packedGroup 6 0x1a1c1a99529825a00d2a93cc450bc630faa92c32f066200d2a8fc3352a3d53b603680d729d9548e6258c870bc231a2a90c58b29ed547e19b8034a8c72e8c2f18ba6a5371eb43d987711b2a0fe46f0503380ca4a6a744cd530806340272fd0c50cca40ca585c6291d112bd672f9462944b0fe43d89273078d287e5858af50c462b8a50cca19144a175450f4ac7958e1754571551d958e2c9c2f18b0aaa371e3c2c783370eb93f6e30e8fdaaa2b186476954438c424c8a740ce812a2a510a8dcc78f237154660588ef6aa2f04d41aa53078eb60e3269cc3f9260e0f1a691cd391a4533ae2f18ceaa87f50fc6d28dc10bc23762a1fd43f0bca178c6d04e819c523a042f08eb4aa2b17942f18e1eaa2707941af551187f20f0aa87c3f71719518e730862f1cd52f3e5e78bdb0c5e2f42986d30d28c554365f0862317b1542e6a4840319f154261fd83f919e5541e1fc83c324e61ecaa82cdd30c4e3762a81c877122d540630c9074a9ff0444089875ca9fb03440f954fb83c20372a7cc61f0a7953de3098604a9eb20fc1fc9184a9e70c8c1908ceca9e307cc0da4f739ee6499201dc1fb007553b6035841d071550f605281baa12b225c06e80a521294bd62c9860699c71e549328ce28d4f0fcc34182970df250f435381950c264bd41ed82f30f8223ca353d4ed0d4d53be1fd8162a9db0a5c1f980b104660b1aa75c57d0bed4c8e9919212a96f0294162543d8ec252dca1e86a7852e1a0c37e86f90aba1a9c290440988120372827c619209d53a61f980a506220b12a73c55f0a15175e2eb8bcaa9cb2ce42f28b34978317945e054cb8052532aa71cb390bb22ceaa70c78b0dad175e5d685d717ad537e40485cea9bb23944bd54db832a182aa6cc0cf083d535e33686770c92225aa6ac45f09a9534e3c686d6a9a30fec21351378b1a44dc2384dc58af215dc6e254cf8c8e4172a66c3e720e9532e00c81432839532648b9356a98f488c3d750678efe419a843c7730c5e15f484387aca98b034432d54c3882a1c943e24ec38fa2186476187c2a9831c0c63f54bf8c3a168aa5ec5dd17a552ee9cf94b98bba398aa5bc61320e1314e3808c52a96b1c0465c4c5d8e023172a59c78b0eba4b2634592c8a963176474954af8c5e3eeaa56c3e72957078ca4e54a98af23eee48088ff117e44647dd85f2a4af0e7c3ee9256a94f17742f18c5ea94b0f9ca51c1951151528611282350069527e190877511c152761d98f04a937132428341638c4e058c9319196a9331f3c38f8732a92f0c6c39b54958e46194aa49c5d917a152461fa948ca91f132436c548d8ee615f431790870f61522e3178e3a89c702b42715489830206e2a43c61d02e152160c085f2a9070ec43cc548187721e62636c62718d951fe980918727492f3e3138629179d51f68188344a8f71234a025479898a172aa3bc55b0ca551d60379028943b18740ca8a1ca8e70ec48445471813e4bf2a37c5cd0b9e157c32b5463a8c62e8aa32d465174d51b62c6937ca8d716342608470a8d30ebc7eb54678b1a1d72a32c5d717a1518e2ed8bc0848304f41208352a8c3512ca2fc059037951763098aeea8b73d7435148a987ba22a41ec54598ee2382aa2bc61f15dd5156264850aa8a713249c4545186420d9aa27c78d09921b6aa26c3b302fd1f1e3c387c688970ecc225544b837206f407b80b28b7b16f43ae41638af2058aa24c2390d51511e3268f8ea88b178c2f28ba6a88739dc2f38e029a7334e42f08d0ea8830c843b78364a87f50fc6dd4ce38ed6338a982d3051966336c2f08ccaa60b510498285e71955510665785e5198950fe2f38d9ca67334742f28d08a61f2f9c5d685e117953a462ad86589273239449c402181320084a144e679d224c3c99c8e66a87b187c3b09070a877507c1eb54399d224c3ca128bca9d2350eca1c8e90a877398473a85df1bf550e62ec85e51c0d50de26886d89d2338742eb8e909ccf399c2ed8e00a86b1da43b7876b1a8150ce2f38b4ea8631774656542f8ab615749d5542d969e176c5aa53af8c3a4ebaa15cb590bba2d52a0cc3e7283150a61ec83db0136507aa13c09901360f6aa12c5dd0bce2e92a11c0cb03e606caa10cba70bbe2f4281dd03b21e2199481e503b8cc2197c81d541f86720cec01a541d8132025c0de541b83e606eaa0cc1b9037a03dc0f954178eda1dbc69354158de21d720eec12723aa07723e3c7d308161f1aa02c61d2809504e3c6825f0d021b5a8d1c5750e8a468a913d2270f5d47363438681239950463179212a81f1584268540d8ec2452a800c4932001468e8d185a6a8170ccc20983d8a8130ccc20983d6a80f160c99f53ab8f9a4eaaa02c1370b5117e60c085f8a807126435153718c4e4dc2a00c3fb24b14ffe13686d8a7fb1e34346875ca7f718bc3138e90a7f3186c9fbc0ad093614fa9fad1891c114fce30d849916454fc61999058a7df13f427b84eb21e94fb63178e8ca7d71d641eb53e98bbe3a329f3c8db0d814f9630785850b42404c23093e380ba128a9f0c687044e1a929efc5850c1e168272dc7690ed6396a9eec78b0eb93eee8da81811f754f6e3af83330f061d723f8c7f10f294f6620f83d6a7af1c1c17b8738a7ab0ccc1ef53d387f61f929afd35f0b914eb617b93aca36f187c8db53d18c3219b29e7c30f20414f3630f9070a797))))) (q (q (q (ReplayFast.packedGroup 6 0x536e30994da84830fc4120555b8faa1cea934c3e524d1409e3eb9026a6231f34988552f8c1a562a97ac61325e953761f19566a4031854849424980ca0922846c0632401221635f88851fd123c60e1955a908b13d401f8074854f21143fe881d000a4b82008c2a709d2451447880110006423283dc09120f551f6028919aa6231df43e182f32621506e1f99500963f0fbc58f53158d464f847ae51cd87de1e9a7e6c13b24d5241648287949d7f1c8c75f4f2385ce42ca207c40f01b9265ea3e95448d031a044cb46df811205540bd46858c4e465a1d5c6f922461b7a041c76101060fc411b952f0d4a0eac1d783990eae1d643a886852a2a09041a9812d02824734ab994df0c3e0f54791952a87ab026404b941a8107039c041839587e602c411993588107039c3b080830fb6561cab6873b0e660bdc383839526ce4da44728a7f14221da41fc9226872b039c30f80831dfe1f6c39d831b0fb63f32041c0e713fe187c9f094dd2ada020c24c936d0d521a8c10c87570eb21d442d3812f0db600d403580d7083a0e541ea46db812e027429e408381061b6c98a944526d11b6e36d8ec4ab3f026404e860a8db71a0c36d508f82ae173caa685cc9d434c14a1f8e8128fe348a1cac38f04ce0e5236dc6a504324f8407389ff29ba55b404184891d4200a43b0908f2a8214c47338e81261e1da436d94f1aa3e4cca750c0351d42026404b80cb29e12c3e04c809d25e22c3a390c3070e421cdaa76c7530eaa047a041c0e70d06500c04149ff893a5122041c0e729ba55b434186a30d4a0864aa089ff0a2e565404183d5074a53b2041c09d01ba53ec18d8082ab2b0c1c38e8736aadb187cab1c76121bd537607386830d46122424e84990ec24f34a6e893900421a0c1f393e10ec2507c01a81911cce4ccc45454dd81ce1d849e686830d46127424486a5043212649f08e67004250e403683d5074a564a010c3e70132026c06988f3004150e6a0f8035025206442c7959481cf3ffc073536d8d0a122c3514f0587da07ac78244638c26118a073c0e729ba4082073d4dd24ba039c3b094390c3a437cacd936caaaf127ca24536d8c3a1a0c35186a50916127c10c82272aae16149b68fdaaabf1a1c1138257066a085aaa3c7590ea20e3aa9ec257042d216630e8858a9bb0c64a1c861d01ce1a0c35186a50916127c10c82272aae1614a6e936d93664d9c472936d2abe2842a6ecf911fb550e60739562a7031b3c3ae53398c4219c28aec3f916c541fe3c781550b9d1b6e982943f1d02348ca3f91c90c420514aa344638872037207bc78d0db5039e3b083e72b0e1a0c35186a50472089c073861d091641c4acd80f71fb50f564d9936711ca29fc4ef9381056f0feca3f83210cc221aa07bd4dd11ca1c1453040e78ec2561c34186a504721a8c4ac84a12a7a1bf41ea80b3056e03d439d87dd01ce567cad140e78ec21a0c4ac86a504720f5405986a30dfa0adc07a80f708c60e94199827f02fa0e2407344638ec2561c34189591f821c6c352823907aa118c35186fd056e1cec3d094db0cae1f74250845f04324c14a1f8e811a46551c3ba814523910f563b095870d06256437e8fc105da1c6c35186a504721284013802d2a7a45741f391bf267255b4ad0907f1d42512c1ea81f301f650e4ad1c44f077609faad0d4fb01ba020e0418100ab3f0ccca1cd46728714ce637e84a1004e1e8439d831b258d348e99c8d22ab3b0c6439d4f239e464c52acdc61d283a04dca1155998d0e08ac352507f837e06ec087907e9d4301740a14b0ba7f62c2c7505549aa923792acbc035032250a2acac153023d564e19991b8a8cf1e3ca3352e782524b9a9a1c3f9268620faac8d31511ca178c537558f8e3a1be2ac6c19f0ce1562e31f899eab134754093558787ce5452ac2c1372025560e2578e9cab030a84213557f89a6195c2e9557d8e2e1be2abdc7410f6155e61508284aabf0fe4a7a931f107e0a0c0c088670df2181c88c87070c421ecaaabd5412ab2555c103955eaae755cc34286a4a11f1a0c92687172a821be4829d1232ae10ab604c809b07b90a8e151908f1f020ab4829541b8196506aab0c09d2ac1301e1fd83f9180d55de1fc83c4a0ab547c82a5575826a07caab9c3f10d4a1aa43ac8241094155c636c94e110094bd60c992f4a0ab162c82a5437a9c250daab7c683249a1c5c85286f8aadb1a0c3b0956d0f4e1cc44ac8fc0aadb0f9cab1d563103d55ae170829caad3017c3515567865a0d42ab2c1151011558e34189592a81558623080349aaf355c6ad85e51ae9355e2f18d56aabf036c14e555d82920024469555b820a0522aacc6830df21bf438d955788de1482aaac5e316fd11b62368520a6734ce42f38d0490d721ac1a145eb90fa23d42f583c4aaa704d40bd555187e21d6491e8fd706a204b4404554f9d22182aaa6c55f09a53e7e3ba8f9eaa9716e483d55499b320fdc6a155478b96399aaa2c3f90851550e8c3883eaa831a0c7e086fd040e54b2a9fc32b20a947269d291c91f3d54f638b8fc09a0b341468485e31a1d54263c6951f0eb93a26a848e88aa770fe467355399b1a18a46c05425aa5a3f02a10d4252841355e2f38d56aa6f37041fc8d78aa6b0e4408c875caa67033c20e5531aa3e0e32999c78f266554be3528759069d54b637e871d053954ae35287590d0a) (q (ReplayFast.packedGroup 6 0x4b340a353e78fae19da145c0f105154e6608a815aa6333ab473c85e31d6d4b2e2ac846725f9235635991eb1092235437452af8cea12e48f9c00d21d3004c8865029859a4e627e6c5550e29315e1f5830b0581159628d856493071834321860692ff05540be47218c3a16a2340c1e307da5272073c0e718a23f3462d85d9189e177462a8615166e177c61e897f130602243ed8fbf0a1a19b428581ed0abe0374390927c81cf3f3462d897f1306039c3a8878b18b21b843728c57187a1a8c2498c4f0bc6315459b87db204202249408733063640a428540e7a1d21a047e68c5b187a1b9c62b86e518b2526407350e99f9a316c4bf898321d231643708c5723e613149658c55255e3f54968c5e3189d4b2e3ed902125020c6c06e52af966e47cc2608fcd18b643a462c86e118ae4f844bf8983255e51240948034a55f3f3462d90e918b21b8462b876127c225fc4c18f5d0d0653fa952c5430ad947ce7e68c5b21d231643708c5727c225fc4c18b37011214247ae858f254943a634484c90e2e1b527f5c05f04853f361c983b9166d1a063408c5b0faa1a0462d83b122650aae1d882371f9a0d3c3d182ab0d493f363ac86a48d0347cc3408c570dce30f47e68225046a1c5c4bf8983166e02241d7850d1e56142c22f9525006a129c09583509f9b3f349578b3721d23faa7fbc3e306a53f367e687570eb21d447fb92afa55e313a7fbc76512fe260c24a92cb1fee04c45554fcda55e313c96887530f1631442ee8c551f9a2cda968c495130625fc24195250e2e1b5c39b8f2b04d60d3a44cc61511314abe2ec8c51166e0224a2a52a582a6173a948c621245147ce8f98c58a41b1a243ae51f38dc2315c8d9c237103d43a63ad94689fd704ec2d24b278282410a588d0e90f612c162ad852095c705048094adf967e178c59c4acba9c62d12563c61b0a7d2b0634486d695634e4438d86f695571e942d14aa18a3e181252dc58f0b9d29569f38916948b0fac18987dd089928fe02f956094631dd48e4496b8eea25ac8cb4a198b8216ec86a4a0380c24aba4f4c5450b6a47ca4e8c54b08b212da10ac29d042a1bda21ec661038e4a92218c43d08621e9a4e5c1d1241926ee34186f8936b3fac44649998e321be24b1c60f25a125763e9894f87da25163b19182928303ac03a4931843209f2493c689104d232e537806b00d2232c493817b1262257453086ea926301ac034817b0bba2512493c92714de239403780690bba2ac45338b110a11249e5378931128218a42ea86eb12ba2b049b49405091a249a4a0c8cb15be1bac50f901315560ee44a7493192c624c41dc8b269263248c57148cb9262232c09b89629263232c5638a6e919729bc46589310c521bac58249318046005c465814314de1e6c55589310bc652044e5493194de036432c86eb2631232e46581371289232e4658a1f12461bac09b895c9247177453748cb9196248c2c293df14de1774375936910f2249e24989991541248e3758585124e2b7a465ca6f0c5216149ef88e5141221e4565479b94de1d4c49186eb0efa1e043cd885914c11e6e49187810efa1bac50f87530f36184c30381811f6a29bc3c189410cc2232c3c98a45158e286492a887d111a5512491ca6f13a2178c4658753124e24c43c38922926328fc8c48930924f29bc2ee8ab110b22512491ca6f13a2178c3c790810c42280c4938a311376248c4da9404924f27a48c48926946301b40348a54940754748c4896293a3232c3aa875314de03640358069148a2744ad681d50cc225748d98a5b02ee2c9c9488adf0242195c3c794a5140628c498095afa30e497aad6c8cb148a1d543a980d923662c9c52d929115be188432b878f294a280c5189301243f488caa251b38ea61e1c56f8a5b92ba21645824a55a452487ca3f4a4594de2954375877d0f02296c3148a44953306541f383d893df143c37b48cb91962a644f74feb90fa2c5a77ec61322c92a6653785dd11ca299c3a9806f00d22ac443c8a870a122394533849315312c5e19183c496231234565c493150e2a663808ad693df232c4f79023160a2b7a549c18124a9287e5378a1f0c52189c5654a6192c618a44a24a0994ce18a453f49ef8e921f747f549cb964e18a456f494193de18a450448cb9282232c3c0878701b24da440390811542195c9ef849313331c0458b48cb92821e1c3c580d911ca232c53b880721022a6432b93df09261c0458848cb8ea61e1c4a089cb1332232c4fbc61b0b41232e4a08787139623944658a610e0a25ec4f1c7dd06261cea4ccc78711961e043a48999004e005c04184a29333239424c861b14e61c0c77e897a91971e1c3c780d9100e4204465865702424f7c24989e30642266454991b3271d266630787490e021c1477e899893c7278c38089f693970364840865727be26d64d98807092626d438089ca928329bcad6806b00d256bcad8817d128156c61d98940ab5f078c4a0c5e3128156b63c095ad12ba01ac03481e302ed56b603580690046005c0a181e3076605f2ad5c627295129be4728a6f2b5301bc034850aab4f0c8c3f555a58c1e1e9aad1c5b9002156863e79162ab170c941fb8364aae7086414182c0902b0f9440a556d904e0a5c9f54b058b562ac456085d51609559e3d1873105914c0e1699302a9871f3ca6154f9816253e2a8bc3f12a2d) (ReplayFast.packedGroup 6 0x2bbc303860d2b19005e0378027002e3f8c53786eb12ce1dfc3c0879b12c2282415584a3251a4a4c23c85b909b911e656d8a870ace2b5c23c86e321f5259e375862114de01bc03588e514fe282431385d30b1629b24b0c6eb0c421d4c3c08fb7143d00567ab80148747160c9ee4015802a258437083a312cd25be30c8fee92cf026c381957d134125360a0894c92c30e8c04e8097133a3bdc4f6494d87e21874a0e4947826a5072021c30f008524f604b809b135d24d630d84990db524ae24981708287050c3ac95f891df025c04d88ee8143006401580a08d3b0fc43b295148547570c98040158d3a00544b040a1861e090a00ac9e7002901c604e8097091e14e200ac0710d3a005406a809d01323d5c58d80a125e2195c30882a281430354069802d013602643ec95f90eb21d4434492fd0b9a055405092c107bd1f663ab95f88d6b0354587469d802a0354016885327624bf2296c7a10f460f520d9c5050b4101c600a80d5005a01c4834906725f9050e1f082ac80e33bfc55283a30a5900560a1801507320cac58f91a712dd00560a1869d002a0ebc4b0401581a6050c415802b04c60054038827d046e08bc0d9469d8762588a2f7c7550eb21b520a1c14307470c3c1f98a9685471c0455241439eae050c0d9c7d91349050e0a183b92c45050e15180970052006404c83a3036606d43d183e70242050c8d28f911fc6589ca03893512ce24bc492894d1256251c92f862f2656219a1d1c2a3019607cc3eb844122dd0b0e19189968547034c04d8099074645ec4dc87550efa4b02071c333055900567ab801481c347dc0c54043812e026c070401581a6032c00c802b002a038c2f78a070586022c4158b2104c61ad402189b914b20a8c1fb8a351e16464c34e42a3812e026cae382750545010e069893d083227d4021493d812e006404d802b1e1624f412183e5058924f678582792bae10d41f081b28d6b17bc4158b2101a600ac131802905862024503827306320c3c13b8a590d6a571c20c8f0b2b82418c35c904a8d6b0fdc51a8f0b2b823f4c1ae904a8d3b090caeb404381a6010a161c5ef16361a744158b208087010c20c42a385860a8c4d246ad8eaa4b9234ec6e3011229f22f7c441233d11f679a869d1e810f0632c860d0c15038e8d380151636026cabe8b210dc629f40448960802b279c00a882b01c6469c59040e381c6005449e86b50d621ab44ed91a7078227d438189a487832cac51a80d3013a00b400c809b0132107452c83f91e023c5477790b507822454afc88f50eae17bc5798f910aca2b142538aa508fa3c4a4edd1a71635038e00a80d3013602649ea902f11e50056415893d13ce276c35c9629164a28043ba80d30056098c04e8097011a026c04c87072bf200543ac854b258226e41ef8a53145e0feca638edd1dde3c040e080e305aa4a524edc0d30056098c04d80991df23bacafc875925823bec4dc83df077e283c4ed83fb147158a604e809b0df5589e06a865720d2196a4dcc0970136589c02183eb1371589e04d80991fd958961f587f8a327026c04c83e507b53fb61f083da9e17026c04c83e31fd924f6415893c92af1e1438f9192927b3c2cb12962312ae1b8c1dc850b1279255eb1183b912ad589658d86e30a1629f2b11c4410f313c2e5908f0b0772256a19ec03300620cf2b10c22f2a2d3b9e30d84991dce0e5ab0fc2e501b9587601a81972851586e3418031052e0cec41380c922a215740cb85208d0f1a1c1158396ac330fbc11782c0896b193425a54c787f2531caa2561785e61be2b0ac63f0cd9584e8ec814aa0e7235c83987430d3d584626285ceac1f10d48fe41fd83ee07f41a1424f83ee093ab06c76f23624e92b05c69f0e860d0ab04c79f0e75581e14b82c4ac0b170c965484581da2112ac7c74b2b1d580e38c87c4ac031dbc48255ff8ca24702afece7b26363abaafbc5e52bed57ee70c931b1bf957e604d809d0df957de2f38e70abeb1c046f955f38bc62f92af8c7011cb151360f1944cabdf1c9439a46df874a1b7aaf6c71d0e6957ae183825b04fd57a60f28676abcf1c5c39955e59e461ccaaf1c75f17e154360f68676979f2f3ca868be8abc3133c2e5523f81e648fa83ec6890df13f9683e8fe506ba43229cac3f72222109c1419394abbf029416455dd8a1e11d28c1c76307e6460a1b0c32306c1576ea7f8034a7131a2426487272711576614991509f7300747dc54f1a9e200d2791c5631e45434628d90d0abaf09e413d8089077557562b1855b08e9574e3c287270dad3bd607580ef01e63bd217dc2fb252d57462c1907eab4b1d8cad241dd8c4e484a082c105038607729bfc61d26fd3e9e2c18fa6ab9f28b430a95cd80ba1682ae5c403064a0f0aabec6892af9080e1cc8202ab931c5c23a55c7a1821ae483b530785b60942807c753260d378e35c92ae9aa3024c048900e99ff378c6a8840319fd4be62a992f8a4b744441fb925aab8b186c2d455c3a4462482442c1fb0aa62212ae0cb1b134a08744ea55bf82160522adec10b031556ee86a829cab73156c8b355b78c2a19c2adac46509454a7686a914085f74a7417d54e38036538aad9c325078956c643188faab5b017c01a848b1fd5547604980911eb548fe169923ea0cb07e41509064a9c700c4251549d81fa1ceaa2ac03300620cf48ef52cd8386))) (q (ReplayFast.packedGroup 6 0x98a972c02f05de1b248268262a577226c826911f089e3d0c35584ed09793c5628180eb1e294a9e2e18f48a54b151c95352958f821bcc8bac3c10cb520e61e9806f0abe0ac406f82eb22ea3cec07e90a51dae3cd494a8f3708ba0d5c41c8f3ca52b0c3489151e59e7a099c79a517587a617fc76091e51e8a201430085c1238e1bd48ba51e580c64792949c6b31e954a3677c8f34915b22c445692072ab94a06274917b096148d603480fd01b947e604982d7243505ae03f91f9010b05ac79e407f9e8e05b40aa806b0a8a150c2a48f431e8a3d3404e846725962014042878d0da201fca9851f982fe0ddc8fc8f36a41715142a185491e863d147a68717259547e676b815506ae02ec2a08ec102fe0dec1b783731e7e3d1c2a284ff1e864a64a3887f70d5647c498340858a8202742a285470a923d0c7a48f4d08ce13440428124a3bf3cf41bb8f36a0df477c83751a59e7a0ddc7975193897245ee35c8f4aa2bb139479d80f3007a01d43fb889b19fe3d342b1855d1e923d142d789d0a1ef00f426c509182c23cba791c5491e992286076807482eb05d479e4169802a03ec03490f7001a004c22c8f4522ba22842ae81690d723cdc17880dc82d303ec27280690a8a12f42d585b50b5e3cbc7a481692732424479181251e620bc479d8f3f03963cdc07991f8a1ef43dc8aecf4d085e453a87bc0fb09ca151445084b9096e1ae42d585b50b5e3cdc7978f4905e205a42b190909143005407d80691142474487b9217116213942a285631e92197c87e914f9e7609dc79e50fd81e615c287bc0dd05960bb41788f391e6e07ec35c92e0a17f10bc7a550bb85420bfa841c3771e79215616c828910aa1c3a831d4711e8541361b88f3ca0970194409910d114e004c289470d8f521cb43868f4ca05f024c94a502d9e723fbe8208f309df73f1477d4fd380263fa27e2c0f305ba13a497c4f25802a3d2a78fc5451e8d3c563fb92988fcf1acc1678f1300161f9c9704f13859e01949308f01919a1c3a77dced71df309d479e4eef8d6603141678f47085e3d0c03785591df23bec79f8eef05623c7c79c4efb83a6072c7a486011e613be62e885230ada05cc46688b29ddf3d1c2178f4308ce156403782f7002a09147608eef1e6207040e481cd1e663cbc7a485c30bfa4b2c77c815b02be006c34495089df303ec0b5827e9ddf18047a481d1038e3cbc79980cf002a53ec95c8f3c9dd73ccc08081c5024a3cfa020c0010016010276ec0950a8601da744d2991dad377e0b090ef022e05926c9d2bb1e5d22be2918ec1115e3cfc0e581cf1e623cbc3008115238e07a48a587b9257d22be05b80c31d821f04218841d0de60ef42b68f39007222ba6a7c7a90cb11bb637692e09a83197c2b84d3f884a3cfa217c2d30d62151491a82d301e610bc17f86b109ce237c38186e8885f0b4c217885a99ff3cec16980f309d24be479b8cff04ce3cf267fcf3b1e9613a416980f31e6a00f403a87f7085f225421744eb89d63d2a442cf3d109f05b4334c4ed1dad191e17987c112c110fe21f8f330ff605ac0188117022a057c79885ab039a072c7a48f3f22b610d43348f4323fa033c068836929b213947a684190f52191c32694190c3e14847a289d12206228221fc1c1038e07147988f491e7e5594826816d0b56170c76b8f4309da10fc90b9243241510fe82685c3229e3ce4ab2884f10be10fc79b82ef04ce09ac1d98f351e7610640fc82a1077a0a1a21fd04d0b86453c79c8f432aca05b476b84ed0b5610fc7a691fd084610cc1818f3a887f221485f8007087d33f67f48f4291d30b7c2a484d109a616ac2e186ab1e921eac0e98713216e22ac4744cf19f8e2c5a1e5c3cb07e64502675c3f3014a06fa62ec7890f9e104cb014c17a61e518ca2285e71789303e331902c81031244040850c973f2e7c604cb410e0a2ee2603c70318b92e7e3818b778e022cda5b2c30f2c312cae6ea85e31b792c3e2f18c0e95e74c9c6ee4adb9b7a0fe46bb4ac194c62b043818ac495af33fc6cb83f71a812b1669f8ddf07ee364a560c703150f2a1c67e84031a9d2a1e1fd83f919dd29b667f83fb07f233c2531ca63181230642018c3a94c7301c60b83f71851294e2dd85c1042128ee07990e09473259ca878b9e945f4acc140496792ce2dda50fce892a91283e50783f909ba0fec6754a0faa16178c67d84031a9928266498c890bc631aa0edc0e903b5281e3808c5a940330bc61a85e31871276e56f8b448a5f171c3ae452b8c3e14da292c5251f8a14ac7a345258a5e14947a2499d81da42ec4ce49b981de3ec24d7c6a5094d26862a2866509ca15c24cec5252549028605082c6932f1c5c5604967a2ba2d924b0c7590de24b023cdc30f043249a226ec3f907f633b223cc6570d6a037223bc703182511061fd953a85fb1c1462642ab84e2207a00bc0172a021f548b787810e661c6c7f18658802f005c3ea87330e364a0439d916f088242cc3c08fe30f4a4f9c32c40d98ee65162013c7030e0230f200bc8e50faa1ccc38b8027002e41a406c806f00da3f8c53b82fd20ea3c9430686150c2e3b1432d82ab14c50bf67f18a7f0faa1cec01387a505ee1d7c8b791330f060bf44ef922914750aae23b90fd21061ae487b40278faa45bc310801720d23f8c01388e514fe299c3178a6c804f1d4c00b87d50c1a) (q (ReplayFast.packedGroup 6 0x3d1416d8f3f01720f4c79883bd059e3cec01482cb134248d476b802325ee3ccc7a380c70186040c01886630bda44f4414882f2486229c46785130c72001c22c85ab1e86503c26d80e881733cdc1678f3b00520b2c4d092351dae0b6c79f802325ee3ccc06e8f4705aa3ce416e8f4d018e02e4018802f1d824504378831108323c0c19b93330f8223b43938f4902320b6479795a31e85268679b8f4705aa3ce41678f3b05b63cfc16e8f4d01720b2c0818ec10ac63d244d08d3f0842479c20e8357066e3ccc21184330de2198ca9a8387259a3cba69fc2dd1e9a15747a285611e8611642b18f491e8e0b5479c82db1e7e031c08183bd07a63cc489e8829242e13948c949a185ba1cb47a648ed8f7e505246fc0c303a610fc1b98f3e89631acc16e92e1109222d444484b0804b1a343838033005e3b040128f2f02c243bc267878b09920844a1b40258d56009412c8f36804b009407681f500560b7446f8093012a3ce47a282e1040e156479a92351dae4b848f887f7252d237e16e854901da07d48864025805600940e881c3039e3d247998f3f0abe4bda430c5491e8d20e60e7806301da1fdc00488d305b60b4477c8f368e571aac36888ed1e851ba601e857384ca3cd216fc54905be486a2b5c0ed0a7226847a1453989b611f4292c8fd1e9111f6233855900de136c33280ed0a1a43f42b985490a463d3437785d108fa1bcc76285fd1e6a3ce429282d90e56021c06e452580a201bc76085c120aa51f4104875d20f20cc41218f37053e07ec51d447f81da3d1429285430ad511f60ea806f05ee3d2c00a847d1dd611fa23ecf4b002a086426d806f0a0a3d0423e85391e7e021c09245398cca03b421288fb10be218443288df106e22d437492750ae61aac79796050a4911fe0ea82f71dae04040928d3f10d9114e2b082e71e4a48d2074c0e900e903c604992e280f73d2c03d84671e8a117c7a084531e8e14e429285431e8e13cc076804b1e6619946f6856b11624a2423f8f3504e6408203dc55f00963cccaa684d10b56170c797807b1e6e1b447a68f4b002a03c47a3807d8a9201f2078c2cb05a603c203ec1c300c603b433284fd115a15c203dcf4b00f63d1c2af804b1e66005403e82cb059e03c691a8f3a80fb5534355855f09a216ac2e18f2f038603c479f80ed205e41ec79c88391e6101ee7a3804b1e66157c26885c31e5e070c2dd85ab2a9a1aac0348ec1018e15242a18f4d1e8a059404e80f11e7e04943e082f300f60d5c210807d283d03c61ae92d9260d03b607680f124114f763798f38a7ab024c04a92bd1e714cae03a800709714c9e2da8f2ea5db476494c52bd8de63d12075c0ef01d64826799804b1dad475e8268f3ea17f16e425e50bb81e63b5a77ccf3b1d9309ac79e483b80de005406e82b105960bbc1728f391e6e3cec0fd91d725c22124444817289630b742a0855f0ab21c4c7a48f471e8a14040768edd0c5a15c216cc56125f9004616c8f4d059a3cec44f801084db13bc06380b9059601b400a845904da1aac227826325663ce40178f35059a00f479d80750fee226c25b85ab02c23cbc2dc8011024a3d22136c0b909b200f48f2417589de1ae4258416981fe3b2207dc26d217e3cea025c04b01e709bc79e404b9e8e05d495e8f4b002a03ec03481691e8615849048f3901ba4af479b8f4b05ce3cec0798ef903f60b547a08f3508fa012c15090bb1076088295ed2bd02eb05d40298f4b01f6022c2828f4702d23d0a95ecf4b1e6e3d347a084f71df23cd423e88d480f701ec0a6522b89b613ec269845f1e8148262b080fb00d2026c97651d7802a1ae43598f4324123d32474cf4d0a9203cc35582cb01b616ac26488e91e5e018c0e7915d1e6e0ba479c8f01219d45760e7806306ba455490d9241248e003c12951558012002c9154efb81e60b2c17782eb1e6e3ce477d8f3523fe455485d48e9899a23a26efcf2f07063cfa44fc6d11e86037c06880cf0196227c76b80fb246a3d1c7998f3b059a0a8417f8865116a268244fc6d11e863d2c06f803d09de01d43ff889f10c63cec485c2cd2175227e7a3889f0a8a15247a186d11e99227e07f8f331e8e00f47a585011142200445a889e81fb03f476b803d1e8e037c76080c70a8615142a385491e8a3d0c7a48f4d08ce170ca0792cb09b6377c36883571e6e092c126d1d700e9004607e8ed7007a03fc7998f4701be033c0e1915d1e6e00442a18545261e3d147a1826325960d5c2d5881d23b20532008c0df01fa3b5c7a380ff1e66457479b81c3007a024c06880cf1d8200447a1932704c60d5c40e890b0fee0b5c40d8f3f029a0df41c285ab28e1004607f8f3301fa3b5c0e1809300c23d1c06f80d109d200442dc824d0b563d243fb88012486234c45a91f905b23cfc7a687c1257a1962993c0df01fa3b5c7a380ff1e66457479b8033038601840688ec109a64bf426d85ab14a609347a486650fee1ff4921881b119220dc8fc814d0c7649d479f83570f52108ca6c530f9d82150c2a285471e8a3d0c7a48a532595457604981c305aa1174485923b06ae151c2a48f3d1e7e3d247a68405886647f217dc5ab1e6605dc33285c31e92151c0e3863a850f0b3415082fb080a0a1a848c5ab0b72424221dc1d1039a071c7978f311e6610ec8ae8ed6a5cb0bbc760802f02364b943ae93330f16) (ReplayFast.packedGroup 6 0xee08a8f310062008c01482cb1e6e057c06e80df05b23d3401d8f45070e3d0c1e08f3302d23cec22b81cd1e92170c26884db1dde3d2a22bc0290046057c06e83c11e660da416c8f4d02d23cec2a480df05963cdc08a8f310122115c78943c185b23d3443083c088af0b647a682cb25263cda1e0c1151e6207041658f3705b23d3494982cb1e6e019408a8f310122001c014802302be037406f9261119a0b643878f4c870f0b647a680290046057c06e80df05963cdc08a8f31000e1afc2a9838680770b647a680290046057c06e80df05963cdc08a8f31000e153c01d8f430d7e0e1e1c38f33038214421c3c0df00960da4184c4e525f23b5a01dc03b02be046408b80311d820c2497e878524190c2601d87a905b23d342a780290046057c06e80df05963cdc03281151e62024408b80070b56456c7a481cd0bda203c455863c80770b647a6854f0052008c0af80dd01be00ec79f82cb1e6e019408a8f310122045c003810306123d0c1c3815722b610847a483bd039a47b489e438786123d0c16c8f4d0a9e143c014802302be037406f803b1e7e0b2c79b81151e620464003810300624bf435584b922ea3d22184c2d91e9a0b2c79b86bf0a250b66014802302be037406f803b1e7e0b2c79b8065022a3cc40488119022e001c0188ec108ae1ef47a287bf06121b4c3ae86f112c23ce41ab815703f646544209247243a229490d828d030a0b62184c45702be3b0408a8117023200ec79f87bd1e8a00a401180dd01be3cc40038103070e0f04210841f077a108c1848f3b060621748f7913d1e92171418847bf9d82045408b811900763cfc3de8f450d5605942898f428f7b1bbc37983c10eb9144e014802302be037406f82cb1e6e045479880070a9614440e08f3300960da427287ed1dad144627592ae8973019404881cd2212203c1ab91f708420ef489e44578052008c0af80dd01be00ec79f82cb1e6e019408a8f310122046408b800700623b043d487bf0f821d747a481cd0dde3d142a685ed101e204c45588a70c7a16ac16cc6890a260b6422c8f42887f0dcc79e43c18f7e0e1c960415f9dd6150401d8f3f000e057c79e8373087d057e2a082cb1e6e019408a8f310122001c930921b1026474490b88a702be3d341e085591e863d1c35f8fd30a82139425c43c1822a3cc404880070a820b2c79b80651026229c0af8f451e9a1504048800700ca204c453921b248649844668fc1078217b47a4855f1e861afc38743c18a8200c400d85130a22116422b85231e863d0425184db0a0a3a220afc5410ac2158c2ae8f431e920f047a2403b85963cdc03281151e62024400381cb02be3bac01d85410ac2158c2ae88131e863d247a288a7078317b447c403b82be3bac08a8f3103960b2c79b80910232045c0038ec100761aac0b28f430e2a3ce41e086f31e923d142a885ed20951c5600381fb077e47fc200c03910810f0637886f30e4e1d743c583c10f7900ee0af8eeb022a3cc41658f370232045c01886d300761c547a2403b8062057c20084431e863bac08a8f310122001c0e582cb1e6e019408b81190da6204c453845900ca3b0428985e90f7a1d74378803a8f7b1ef42e2865a8803057c77581151e62024400381cb05963cdc0328031022e04643698813114e10048fb81031d823d244178f450bda44f41df8f390de21d7428984591e86171c16c482f9e621c5603286f3007700ec79c46d39d821b4c7a485510a9a3d0c7a2852f85b21bbc29746d388861b2e78f8f428887170c16c440182be3bac08a8f3103960b2c79b80650122046408b80071d82203c0ef8f491e8e15142a18f431e8a170c0b292ca83bf151c7a3415f9dd63d3408a8f3103960b2c79b80650122001c0ef81ed101e486c455921702be16ac2008f430d7e43a425f44018b56045479881cb0b863d243d590b71e8d057e08a8f310122001c0e582cb1e6e01940f69261119a057c7a492930f56001c7e6415f83da00c42008f431e7a0b2c79b86bf00ca04547988091000e072c90d9243242e110c0af816d109e4cac76b444385963cdc35f81151e62024400381cb088507b608b81150aaa154c2a78f491e863d148ad92ca83bf3d341658f3700ca0454365878b0f0a1e340af88610d563d3479881cb0122001c930880f119a47dc41b87150f563d24aea81cb0206008c01480dd0cb619642f4865d03da063c79983f903bd1b2e08c81171d824832165d0830232045c0178ec104c60b2c7a184a98d961b4c3ae42cb9d82046408b802f04c602e47a681151e62001c25482cb01e63b5c775882f039a3d242ad8f451e8e34fc67f4eeb81da3d1a417cec1017203cc76b8f4d0aa61aac048882e85973b0408c8117005e098c05c8f4d05963b5c07d8f46859700a401180dd01be3b0408c8117005e098c05c8f4d0aa61aac08a8f310122001c165882f89da4862165c029004603740e08f3306d242cc67f4007859620bc7a6802f000e3bac38b82629dd7001c7648f3b05a2475a69fcf4304c6099435593ff1e6a3b5c87b8f4a905f20bc00349a187a63cc2417c2d31df11b2689e8f448c73053c8a389d081731b249c040079e6e0b5479c82db1e7e02e41e980310052008c00d941f13420b747a6802f1d821bc40038f490622163c99a85c5023d0c463e092950b26196a003cf3705aa3ce416e8f4d0de6)))) (q (q (ReplayFast.packedGroup 6 0x1dc7a180310036008c01485510a963d247a287c10de6045e210941f258102ee03b8f431e3e3cec07580ba807703ac05b8f4d00fa3cdc01c818129da3cbc0e480771e86001c08180db05e60bb479f8f3906ba0efc01d80bb031e15442f48f490e5e296c32d40b79dd601dc7a1855300fa3cdc01c8f2f03920244031800724c2474405b8f3b05b23fa476b800523f502de01c8f2f00fa3cdc79e80771e86154c0e480070122018c93091d10d7e09c48f58f3480fb3bac08b80391e5e072404880771e86001c03e8f4d1e7a09bc7a58ed70d624a8a03ec09100723cbc0e4800700fa045c03b8f43020600bc178826306ae02da08bc0770d9501f603e8f4a817701dc7a180391e5e02440e48103000e02de2da924080fb01dc7a18f1f1dd61aac01c8f2f0392024403b8f43000e3cf413792a31dad01de01c8f2f00c602ec760807d00ee3cdc05b8f310392001c0488eeb24c2233436881171e9902de08d811d095101de17f8ed700fa1aac0a5835700723cbc1ae80771e7e3cf405b81c303923ccc798843520823ce48ff91f10fee059203bc0310052008c00d80391e5e052c1ae8f3f000e01f435580bb05fe3b5c1c383571e7a0a9c79d84330832507c7a380ed083e018c8178f3920823cc408f80910b1e01dc93084db119a1c3426842a780723cbc17f8ed7017601f43558007020600c407583df0ac20a9c8a281490b56134426d804100ed0f7e00380eb017601f4355902f1e7200e4797814b06ba3cfc1ab8f4d1e260f7c04884231fdd0f7e0758f130606002c93f885e870f0b941758f3b1e7203ac81742ff81e601f405d80391e5e012c79981c31e8e03b43558ec11e7a09dc13a8f3b1e6a3d2c85e87e701223d3479886cd0d8e45da05dc0bb1dae052c01c8f2f05fe3cfc1ae80f381e63cda17fc0bb1dae150403e802300520bfc06e82b105e641f217fc08700f607b67a385471e9102ee0f680bb02c907b606280391e5e040c3fb881b029216ac9058f4680fb3d1c01881ed09a600e47978007004600a403e8387018a070c0e78f331e7e4bdc17f8f3a878300fc076899d0ada3d14291910e85ff3b5c07684db25321ffc4008863116a2b4417f4387806207b497e803900fa3b5c07684d309b616ac797810325da052203ec03103da4bf426984db0b5600e47978007020600a402585051e663d2c7a081c30cca01f40a48f4d1046114c45a8f3b0a7211fa12ec3d31e71094e003844f1e72024c50141ed80723cbc00381030a82157c2ac8f491e8a3d1c0e8809501da227401c8f2f0abe16cc7a4414b80723cbc0038103029615042af85591e923d147a381d1012a03b42d992408297052c7a34165a5423d2a0a5c03102ca134c35584d1000e03b40f68f4900f63b5c1c3814b09fe3cec410914504ba47443fe8f3700ea0014129438780620594268814b228a13fc3fe835883db03b4018816509a61aac268858f0b5600e4797800702063b040e88547248202448aa8f311e6e046c254416589b605948a287fd070e3b5c0f68f3704ba3cec1acc0eb2531097601492d283db0e1c76b8165228a1ff441091d109b6001c1ac81ed1e7602ec12e438782ca208c45a84db0052012c2828f331e8e3d04332847f0ad63cec12e84531e4507b626d800703da01d21acc94103db0014125416589b600e479780311d820d6479f8387016e03140e881c303923d247998f31023604740f68f3702964bf41e0816506d2057e0af8f4c829700e479781030b56052a1e0c00700623b0497e86ab02ca09447a68849116a22242b887130cba353a0f6c0b705de07b21c3c0391e5e040c0a3435980723cbc08181cf028d0b86020910884bb00e4797810304ba0b9c17182e505c23d3479b8f3f1e723d2c359910523a220841ac425d80723cbc0038103004600a406e923501be03fc7a38ed71e66070c0a3908d228a00043fe84ff00e907b6014802301ba00e4797810300623b040e881c303923d247998f31009612b408d8ed709524bf426985ab09b6584c94c41cb9d923cda0b4cf3d04ce3ec479a41198abe15647a485ed1e89045e355870e80f3098c97e83570b5644ea01dc829248e07ec1ae824a8073001c08180311d82045408b81191e62024401d816900723d3417382f305da0bc479d8f3f1e723cdc07583bf00ca01e40e58f4308863d242978f45227a15348f641cb807600e47a682f11e6e0bb479c81fb000e072c8bd92e0839700ec01c8f4d05e23cdc08a8f3105e63cfc1768f39077e07ec003840080f300ec01c8f4d05e23cdc1768f3905e63cfc08a8f310d561c5201cc03b00f23cec17082e31e723cdc01c884103961aac8ff41cb8072210401d80791e760b8c79b82e11e7207ec67e803b00f23cec1718f37022a3cc41728f3f05c23ce41df811707be1c1c06d803125fa456c35b8f491e961eac3598d9680730454798803b00f23cec1728f3f05c23ce41df82e31e6e07ec003803880f3072c79b83871dae018408a8f3100760bbc79f82e91e7203ac081825d03da01e21c3c1151e6200ec0e58f3705de3cfc1748f39077e3cfc0258f33084a03ac83282691e690b6607586bf217a4a32165c5031e95072e430816901d61f9c7a541698076036c06781151e62001c0118029016e03140e681c103963d247998f3f024a012c1778f4d1dae3cdc0af8f4309da4be20afc83b1e95) (q (ReplayFast.packedGroup 6 0x83c9638f391dd647fc8f887f72532012c2818ed6804b01fc0798f4d002a4b0c0128f431e8e03b40b68572804b1504003855f09963d1c7a482a7006e082c1308024854f012c76b8f470a0203b4129c8a1100222d46a0407f80fe072a0b6c04b1dae13bc01e8541000e136403a8f450fee156c44d8f49097a42fc8d2909080ff03cc7a6804b1dae0b7410792c71e723bac8ff91f10fee01fc7a1855302d901fe0258ed7245601fa107c2dd00963b5c2a08eeb02da3d0c2af85591e8e3d247a285011dba12c40e681d303f63cc479f8f3907a642940fb8f3482db13bc3f640f3802a012c76b82e71e8e037407685010ac215747a18f452562228c400807f80963a2203dd2a71e5d012e8a78f4701e63d2c0258f33000e01ec797820f04a63d0c0b68865116a13f487e88fd1e92170c0b0807f02b505b60258f33000e23ec79f8f3d02da493a129c2cf0a8a139c35c90fd1162485c92385ac80f70b3c0758f4b00963ccc0e1807b1e8615142738de280f7083c129804b1e66070c16780651e9603ac00a806909fa4a947a4807b010e141415385490a863d347a2812508fa3cfcad888b2854f0b3c032912e84a7012c79981c3059e01940758f4b012a03040058f4508ce156427e90fd116222b492385ab24064b82107c04b0cca3cca078c2f71e9a158c7a4806701da1504102820d1e6a3ce416680f102ca10ea0f8cf3b01d607c4102820d1e6a3ec479c41f18ab23d142af8f490ac23d34075800704c6059485d811b8a02046a0b2c1d103a6377a08dc061012a0b4c2a091ad140614a401b845f041501e676484ff0abe01b40308ec11e76059497e85c314a63cbc1ac87f72486206c0f880791e62026408d80dc83e303b417782e905e23cfc79c8f4d039e024c16f416588be3d0401f84671e8a052e27f899c8237046c79d8f3d00ef099c79a87ff10c61fdc924800702963cfc0b28f2f06ee238c03b81c51e6505963fb924902963cfc1338f350ffe218c40d80d11d82073c03b835706f20db40a685ab0b6a418a03bc0df019e01dc131844f261e3ce41b483011e65052e06782671e6a037c1b88263089e07d41438f388237479401e80df00e9045e107838104c503ee00385ab0b6a3cbc1c18160817747c444d8fe90026417a05cc0eb24864a6205bc0eb0ae101f679781cf1b2501de030844f25663ce479a809305ae00f48fd403ba07e0f2c1644039a4763cda003c0771e863c7c7a38eeb022e02dc79b80771e8600e4797800700763ccc0e1917b00f900ee77580771e86012c2728ed70076228c4009298807701dc7a184e50052008c07d8f4d01763d240258ed700723cbc0038063022e02e477593d5101a158c06e803b1e6200c44e884b71e8a004c22a86010a423d0429988ae81f73d1c03b8f43016e3cdc35f8eeb022e00e4797800700fa070c799804b061102e608b80b71e6e01dc7a180391e5e001c77580b91e9a1afc8ae8f3f05ca3cec77d8f468173045c05b8f3700723cbc003810305e60bb479f8f39039e0d7496a40b780723cbc03b8f430b6a02e41718f3b01d600e479782ef1e7e073c1748f39012602da05cc0bb1e9200ec798811d023600e479780070206008c014802f1d823bac08b80fb1e9a02e49ea856304c603741ab92410386073c7998f3f0f824b94a628659032e07c420e40fb9e8e03ec76b80771e863b2467f411780ee3d0c01c932681f701dc07d8f428177045c79b80bb01d63be205dc03b1e6218840a5816506ae00bc08b8f3705de098c760811d023602e41298f39012602ea129d0410e8e1f4c82d4165822e3cdc0a582ef00723cbc0e880771e8616e401d8f31023a046c0038103005e3b044e5882311463bac9208093012a003479c8f45097e1aac13186f5070a1d720a5ceeb1e7e052c03b8f43020600e479781651396208c4519207022e3cdc0e885b900763cc408d8063000e00bc92091f9001a3ce425f82e90d564f541318f4d071e3f7c3c487ab15c9052e0b280771e86040c01c8f2f1396208c45181171e6e07442dc800704d6052c79d84b701d600349204165822e3cdc01c8f2f03a201dc7a185b9000e0d5c7648f3b1e7a03ac137826702963b5c79a803d00ea20041298a0311461aac917414b84de19a208bceeb022d02de00380b6822f00e479781d100ee3d0c2dc800700fa1afc7a693d5017700e4797800703a201dc7a185b9016f040c44e407d8cea47cc25f403b807602dc7a6807d1e6e00e479781c9012201dc7a1800702063bac7a385451e7a552c8468f4906ae0d742028f3e807702dc7a680391e5e072404880771e86018c0038f3b01d6052c40988a3007615742b18f451e923d1c22c85b909ca12da01dcf3b01d600e479781c9000e0244031814b1026233c941921d00fa3cdc05d8f3d06ba3cfc1ab803b016e3d340c094ed0062006c01180291d8205947a482a71e72045c03e8f3703f601dc7a180391e5e16e40e480070f5218ec14683bd083210d479986631e8d0a9e03b8f4300723cbc760818129da02dc7a68f3b007602ec1ab807d1e6e0d7479f8f3d02ca3d242dc80eb0392001c04880630296204c467928323de040c15387a90c7a17b495e42a788421bcc1de86c882cb00a40118031003600bc3e091fd0c8e1084216941f266a0c441ee414b80723cbc03e8f3701760d7479f83571e7600ec05b8f4d0302) (ReplayFast.packedGroup 6 0x4c79781cf00963b5c01280df019a032c0038ec11e7a0db41bc807f1e6a00f427f8a0280ff0814837404180263cbc79f81cf004a037c025923b1dad004e06b807f23e200940098f470082037c0258ed71d8202141ab878f016e3cdc18b919501723ce419980eb05ba3d34378875d250216fc7a140eb816e3cdc03f91f1010a0d5c8ca8f39004a004c18b80b900821e3c06b80ff1e66037c0258ed700c211741258f35001609c446992eb0382268206bcf47008215142a392a71e8502e605b8f3700fe47c40428357232a3ce44648025002603fc7998f47008216ac06f804b1dae429479a81f708ba4b5c07e80c305ba3cfc7a695330f821ea47a486630c7502de84180858026072c003880900fe2324012801301fe3ccc7a380410b56037c067804b1dae02147a185c302fe3d240e390b70f520ecc138841f10da3cd479f83fd07f61172042c07f11363d1c02085ab00963b5c274854522f612f203fc7f7004a3d1c03bc0df0096155c76b401380963b5c165804100263d0c2e18f4900963b5c79d802501be02e44588f470a8e3502009cf3b00ee3cdc16780410b5601fc3fb889b23e213ac8bd92e1002612ea03fc04b1dae009406f808480ef001c03b9083101101de79d8041004a037c06780cd0196012c76b80071d82055403b8f430b7e171c2e182111e92098c83c86ab099a3d3401a8f4b0aaa0b4c01b8f15112a1c4c03f87a90f560da479f90db02fd01de01280df00963b5c03b87f7010b13b494c407780823cec2d5802501be012c76b889b1e7a213c13389d11e6a3d1494b80770d5612f42a98f4d113e4f72020c00702c2477c0208f4322f6021479d82cf00963b5c0208f43000e05840ad816b004a037c44287ec810b001c0b08085087e3cfa042c0411e86001c0b0815b02d60d5c0428f3722f6009406f804b1dae0b6c07f8f33038a3d1c27482e0810b001c841816080833d1c003816102b605ac1ab802501be03440258ed71d8213fc0208f3b01fe3ccc0bf826b06e60dec1b78f371e7e51c416d81c50d560b8203dc5dd0bc636da020c04b000e056c01282f7010a0402012c02501d603c47a180f3008201ec2af80ed1e9101ee0788f43008201ec79781cf1e7e03cc0e48f31013201bc0e881191e9101ee03d8f4701e23d0c01280d71e6e0b3c0258ed7000e05841ab80b70fee47c41258251000a1aac965927d1e8a052c7a040b780f63d1c0788f4300963b5c01280eb108a4a647a084db08be134203dc07b1e7e010407980f11e8601bc05b8f2f039207447988f4901320466092815e816f3d1c07980f11e8600940258ed70b863d2427f865f017222c405b407b808203c47a181cf03a601ea020cf4701e603c47a1806f004a035c79b82cf00963b5c075800702d23ce404d81191e8200fc27a8845140601043fb87ff012a002c35591f11192218c7a292cb049615641ab82b101ba3cfc176835d1e9a3cf4797930310121fec1fd82fa823305a479c809b1e8e03cc0788f4300de009406b8f37059e012c76b80eb00c2117c08c921b012a3d142ac82b101ba3cfc1768f4d02ca1aac474804109b620120b2c0d71e6e4a4c0d1411982d23ce404d8f4701e23d0c037802502ca046426982b101ba134479f82ed11d104660b2924701e603c47a1802501ae3cdc07585610ab23d347a28095023213543558f128233012c76b8061004a03ac07980d71e6e0b3c0788f430ab23d1404a928323de157c7a490b910b60c0c21180db02d23ce42d5816d1e7e077c3d4841f1e060d5c1de83d304963cc40078119031d077e2d5802501ae3cdc16780eb00963b5c03080f301e23d0c2ac8f45012a204c4678f470abe42dc7a4416d804a035c79b82cf01d6012c76b806101e603c47a185591e8a025440988cf0abe3d247a385611e9a1eac85b41699e8e03cc0788f43004a035c79b82cf00963b5c0758061012607ec81790cf24361aac94588cd248621147a0845f02ca470c2698f4d01b648fc146871108460fe47658f3e82cb012c76b802509b602e208dc1c31e6503ce7a381df1e92009406b8f37059e03ac0258ed701e601f479f80f11e8601bc2a485431e9a3d1404e812481e703c47a18007023603cc0ad411b81e23d0c003816b02c203ce2e181ec81e33d1c01280d71e6e0b3c0258ed701d613a42a2917b0fd9035e06b82e91e720094075816881af035c7a340ed81da3cf206bc06d004a0bdc0258ed71e96005428080dd01ae07c47a1842f1e9a03c42b1855d04c63d247a2835702ca46942dc863913a2000c45188010175035e0258ed71e960094075800701e63d0c368855f0ab2133c7a68f491e8a097c12c816101ae046a079c025085e1ca47a640ed91be035e0e88f2e804b009479d40bb89d22282012c0251e9501fe27f8252804b072c01280150d661ae47a68f4305ce51d2012c04b1dae0094035806d00de3cbc7758f371e8613bc03f80d713fa0d7479f8f3d04e23cd40fb803d00ea1fdc44d91f101764b847a680c7080a42fc7a440d7804a012c76b806f1e8613bc0368f371dd60d5c06b8f3504e23cf203fc04b1dae00940378f4309de01b479b806b1dd61ab403f83570f1a0e441388f3501af093c01e824c80ff3cf4012807f00de01b436c80d7080a10cc82e841e80ff012c76b806d1e6e01ac7758f3f05b601f2012c0f31e9a012c76b80251e6e))) (q (ReplayFast.packedGroup 6 0x1e143c5804b00ea1c0c03b803680ff17640398d7a80ef1e2ca494037917e21a47308c6300ee39ac57a857d00fe35d41f987510eaa0a5c01b407f8ece1d541928403162224445e28695107e51a4662407790fa1d4c30980731aea100c5e28077198a2c5c0c0807daa9e181a03bc75528d101d63c6807d1a6a11dc3c6878b1a4e01dc3c6804b00ea4994480887d0f16349c8c187dd19f655f4141829719da13747f089110302188431789631a6101f63c2877f01061e343c58d270ea6176468e861d108501d63c687850efe1d4c03e861d00ea34d4421808280eb1e3403a87011a2901d603e878d00ea34d43738d0928f62dc203ec78d0f1601e669380778bb2347203ac7850efe4d0404140739f6a3a44a6d404b8f0a1d4c3c5804b1d2501863818c888097176473b885917d1010600d812d289500f614b86fc80770dd421b87b7083d00e624385a4806f1bf41ee850f0bf100961f38944802708cc926401192ce28e41fd840316f1001e1f6844c8007000c01d8f37000e3cfc1688ef8800f00ec79b8ec9000e0d5c01d8f3700963b5c0018f3b05a60b3401b8f4d1e723d0c7a5844f04da1b3c9028f44800f00ec79b80131e5e012c76b80390006009406f800700223cec16682d1006e3ce479f8f431e9608342779299007a1fdc8458f30802300ec79b800300263cbc01280411e7200442b9404180823cfc01d8f3700263cbc0258ed70072009406f8007041a00f479886e9239d01060128f4700763cdc0098f2f00963b5c00180c70186037c374881d0fee20e4910403d87a640fc8e3861319d500ee79e800305b63cfc16e8f4d004a3d1c1678f3b00963b5c01c8f3301be00ec79a9297100222d47a58501007a1014292403d80063d2c0098f2f00963b5c01280df00763cd494b87f723e2206c16d8f3f018e030c0688ec106ae0dd41b5814d049e05d42d586ab20c500ee00182cf04e23cea01cc003004a03fc79d82d11e7e0b3479c82d31e9a0b3c79b80c700963b5c01b8f4300721fdc07d92ba807301dc012403780060b4479f82cd1e720b4c7a682cf1e6e413488f40038026009406f804b1dae000c01c803b06d2151c2a480371e923d3479b807d1e7a583c79f403b809600ec0808024807700e400180c500263cbc01280df00963b5c4308f471e9a151c01b8f491e6e3cf4202923b1e7d00e6001835700723cdc06280131e5e009406f804b108e3b5a01ccf47006f3c7c7a1804b1dae151c2a48f491e9a1b4403c4005865a3fda001c0131e5e000c08d8003010a1ffc43187f71136004c79781c91e6200e40028f3700e6010479d803706fa0e1401e8f4300c23cd403a8f39041a00ea03ac02501be242a030c02506d2004c79780cd0196001c760807f13d23d0201ec02506d2004c79781d11e920724798804b1dae3b0403c84ad095100de0128003010a1fdc92480131e5e07247988039000a3cdc03980411e76037c067804b1dae00f479c803723c900f60f39040806f07e414340038072001479b807300823cec0098f2f004a037c0258ed700c247ec01b8003007e00f48468f411e6a0d5c05b407380263cbc01280df019e012c76b80071d82024c04a8091017a00040048f391e8a3cc440e820d07a61fdc81f91c7103617ec0a38ceb08620bd2002c03900263cbc0258ed7000a1ff441b8f3d00e6108c21a8f330386076a039c04b1dae02e479a81f7004a037c0678039000a1fdc8f8824b06ae49240398f3b050e3ce497080131e5e01d4820824903923cc205cc02501be01cc79d80b908462134002c02501be012c76b881d010a000400240b980e63cec01c80131e5e0094067804b1dae01d400281c903a2070c7988f491e660da404287f7100247c445a80b91e863f147a691fd0f820d5c20e919504b902e601280131e5e070c799836903a23d240e48f3101a20334065804b1dae001c76084ad0172035c1e08f4081af017c22f803503ea082497085c10d5649f205cc02500263cbc0e18f3306d2012c27f8ed6810b00940098f2f03863ccc03bc07706d100160398f3b00263cbc01280df01a2012c76b806111a6486c8fd90330fee491c00285ab25324b8426d84af0d56135c7a1407580263cbc01280df00963b5c0498091017a3ce479892ad108d01ce01c80131e5e009406f804b1dae03fc79981c3108e3cf41ab84330082024c048902c8083004c797802501fe3ccc0e18f4701be012c76b80610add00e60098f2f004a037c0258ed71e7e073c01c8ef9004a037c0258ed700263cbc79f81cf007201040098f2f1e7e073c0258ed700c2009406f807311a61fdc03a8f41010a00dc01e8f35016f081401280cf019a032c0258ed7000e098c35580352ac2117c7a28f43121e3d2a042c0131e5e3cfc0e7804b1dae018401280df00e647ea03ac04b1dae00fc01280df0096207476b407380263cfc01280df00963b5c039807d1e6d01ce0128f3f008201cc799836900963b5c0498f39001a000417b80df089e3d2c28080750fee226c395873680e7012c76b800100e5010679f80411e6e021405b8f41000e024c79c820d012a3d1401280cd147e3cd4004835700263cbc0e780df00963b5c0a391d9252d02de042800900020d5c0098f2f039e009406f804b1dae3d1c27a90d900e902160098f2f039e009406f804b1dae018446987f71e8e02144228f40810b) (q (ReplayFast.packedGroup 6 0x2df43808b868a8b11046b04543aa3e00d434890588a831c04654453987f21442299c9b5085114963d287a30cda19dc31085248a5f157429044d38f4a1e8c44689150852134c8424529a6e617ca292c1d50545144e179841c8a2310a4933926489d713ac351450585221bea277c157023d13ae772823f0d511386acc945a89bb01bc285936689b3088c118803489af160c56e44d383aa4ce2268d08524e612a2267c3f92af655da266d2391abd132e1fb95b2897f0e9c87544bd95b639f2149c3f7064a0a4c98042f1889e098c17889ba89770dac20d44b9ab5e421225bc219263d12d63b8934289632a1c56244ad8e3212d2254c3f9162d0e26ad983c3071247748ff447f8806496223ec403232d11de5858eaa81d304ac09c8034807f00fc07444658ee64f1a1d1c7630745118e4a6959a849b1f74126445d87522af222cc7cf2c0505363c5814c88af0ebcb10402d8d12574a010c02d004111563078ee088a71e1caff444d811e5472222c5832b9d110e1f8952a887f484c94d443d8ab6195a21dc3e72b2d10de3b591e8886b511ca5244338c3a4de2010c019004110c63b2953e85f70bec2eb442f8c2e19da216c33527f91096309939c8843381470b86291c211016517827e88031804a3b43fd80b6466a1c4c1c92b7d027e1c4809e87bf0164230853509450f063a992de877f0efc27684e0877f0efc27c8ee2877f43d427f8f16871f18543eb866c870f059c8a1438190f21d4c8cf437d8c9e47021bdc1450ba50de6286927d0a150dde1f98aee86eb098410b43738ee60fe493b92230f610dc630b815886df0484a44436d8f1613249af436989921e2c2c185c886bb0ee43ce435b8fb64f420e2c76303890d663ed86170ce50d1e1f587dd0ff10c5e3c585ce8623118c28e80dc86131c9c23a430387ce184c0ca944a86030f9ca2e42ff8d060edc04142fb85f6177c5e042fb974617645d242f5abca1cea177d30d28ca2f12174c093249507ce07f81f2821b173c08694de85cb1e04a4042e3848a457a170c29b042d059e2c189cf0b420174251803108ca117c2e7816710120d6c82c42dfa31e0d9216ec40706663f0a16dc403184d0b6619288f485af1934168c58b1f6d0b3e3308428859730448d38c74854f19e439e8ed90df10a4e4b5891510fa430cabb428d875243aa143c3f924b109b67148e1f0bba383a135c1830df9099e3ea933a84bb5274045425987ee100c6d340e989f210f492280e880930a2c8ea8048817702ec2a28fd884a706ec02a81b884a3016c02b81bc849f095c8dc411382264d72126c3eb2b49092e38c82498f0e1f3c3e242118e0a1c0463d420f9c921c1463f420b8dfa0b1c2ae919083eb2c2c75a41f180660a7417692b683db146c79441df87a617fa0edc3af2a2d074e14b83e5058d073e30d8aee83971f6c89041c58fb62c020c7c81f00be3b120bfc23126b105d6ae4957d0ba248120b6c7cf060e57ba0b5d31527c23b947ae944882d34e948c3935682cb1c5c49341618e3a1fba0afc3f30371053634584cd0da9052e2649210828f0fbc1178202823757cc5e4410382062f9c5e585d517ad046638281008207040ca498bc48207178c985410197622edc2f18bbc81fb1d4c3ad838e81f73f04ada86f681e71f440c6950d01b903c62c1936a81db0acc222834281bf1d948e640cd891a571203ac49315361692025c7511edd00de3a9803701be01d402540b78e0e26ea03ac859016e1c0c5f1404b8ea600dc0258859167d012e02587530eaa1e2c01b80750f0a01cc06f83e7055a187453780cd10b21684241849517b63f6c14983dd07ae0604a4840eb8afa52ba06fc78b0ea600dc30e80de80eb00dc30e878b0ea601d406fc0cd0b4221e42498e3b0e023a3206bc61d1e41033642c9420818b0fc4443407580ea03145c240c78e0235a2062c0370ea62162061c7011b1102e628f86f680eb00dc03a804b0f161e143a980b910b2100c30e8bcf232e245443485a30242050492f8b58817301d40258403006e18743c587530172465c48a886910b2168c5719365285502e603a804b080600dc30e878b0ea616cc42c85a315c650ac09088ba816f18742ef88590b42124c5d3407f91860d0a01bc0370f1601fc042d39f1ce101fe03f878b0efe399c2ec93411c5e004c3828c6280ff00dc3c58e8d103e086403a804b00fe371c1fd8ad514de1dfc3b38751046e333419091c928fe21ac9e980ef1cce20d4081931480ff1e2c1f694ab17a100de03a804b0f161e143b387550ea61aac01b8875111a245403f8ad31cc2524ca348ccd064202146bd840306ce0d943d79197121a0b742aa80b70d02371a05bd2772a8a03bc85e902f29e90216a348ccd06422b4c56783e700e63a0ca558dc707f64c048af93570852109c318863305ba1c0c912407f8ece1d542ec8bc528d23314190807708060fec6ba94ad1b7501de1b385b3232d00de03a804b0f161e1438180370bb201d4025807708060c943c2878b0e0600dc43e87670ea631bc03f8e830c2649540c08607010a18844b54085921a425a03fd4930af222fc04240778f0a1e2c02580750e0600dc45f876700ee01fc2ec8c6f1d0615e4042c0b7010a1c0471d40b7916e21a409081350b3a333419088f50d320d1a042c0b10c3e0fcc0de81810f76143ca8c407f8f161e143a9807e80ef) (ReplayFast.packedGroup 6 0x11644cc83d30fdd221e0f788870f0e1f3ca238569004d221e3c387cf1bde511c3828c470ad31c6414b856890f71c643e78827052e1d643a88f2922a210043e147498f9e1e24209938d0dd652543e240f39cce3f8c079456986121f0a079c56900d207bc1f390610c32561c3a494c301e515a60f785690c3221ec1f394cb110a01a41f381cb0e921d2ca61818d08b2266406e83d322d122163808ba08ad3388430c8ba903ca15a42ec8e0890f718643e78812903b1a3ca3646438306209a207c0690fa2535a18ed1a71a0d07be7f181ee83db1c6428d81ed21ca08543a882eb08b107be0f7881d00d20fb430987cf0e32279c3d3874906fa1164207831d0e7105661f686130c86056242fc705188d190e0348a2b0c861d24761481d83de1f3c25687c91ccd204e3b291aa8f931c643218813103a1f243a98789133241044c1485b884e0a0c17b8fc88e271c046cd42498e0235520f7cfe303dd07fe8d38d0a83df21040f7885b1bf907be034871303fe07bc733845310be178c53e824890bf01a40f78e6708a629c4124c249063a217a0f7c7cf0c2e424c33b81ef05f521b63408c1690cb355c6af48638e062fda197c7550eb20cbc22c9141133121863818c4a8fa71f4c6ae485f8e324b12389c71310bb37f4420885b8e0630fa427c50f2b911c4e420884f0e261c0c98d8e18909f07fc418c0691dfe1f3c38c87391062192496743ab8d120eaa418c7190f9e1f243e18789106121363e7912490930fb430f8b12908f02c4163402d84be00b2421c0b1037920ee03487cf031a4d32406c2eb042a20ec94e41ff9fc607fa184cf29101a26620ffc8431bce37ac6aa83091be637bc2bc8df1108e340c3c4876b0cf61f3c38c8703187a458c3e183f50c4207fc1918147195107fe47081ff10fe143c1e182831e51211e3b5867b064a3ba2422c7191fb9210e3808705188e210618785c28613255c2e8830890771d4c23686ff1ef11fb639693aa879b01a4341851b0dfa0a6c1e689ff0d710f36034851b0d061bf414d8565014645841e6849d09125872092c3e50fd9028e0348565032e3edc28d83d304d61bec09280a3255120e614b93eb007920de03483e7032a287428f9428905f158c978482380d21ae45508034903b183432187570ea21814377881290371d740c1c0690305204e321906a901b1a3c5824715890e27da1e0c069027a54a2036c069016205f418283150c3e06f438a85172a3101ae13094d280d301ac18c95a900d201ac1d9893880d301b4034827e86a70f041a940c5828203143ad85a29013183c7f348018f421ce2375c3e724d9137604a80911f950f063ad85a6871708bc06242ab87ee5604888406f861e05f2035c06b00de01a4285893880d701ac1d2806b11ca56a415583b914f50aae03595a9071656a447289df064213743b7806d00d20aac13d8219274a219c88c88730b8629fc1fd930100ee18848408a66855701acad488e513be0aac4728a7307821c0c4bd830f0ede13743ca890110fa583410c88e524d228441fb91110fe226e4b0043c191ca1374037806d00d21b8453b90a10db229fc38381690432087413d830f12f50e2e1d789b282fb0fcc763406bab5201aa09dc14107e216943ad835080d71374375936911ca01bc036806b10020e2c1e083f502fa24e440495d114ce248c0ea806d00d249ac090813b136610a4446886912620d22404c9390dd605f4404936882fb01ac034817c900301ac034880102fb05f449c48019272075447289df0dd64da4035806902f62004404c1e52b21200609084dd00da01a409d89b324a64cba375d0890f3a27ec53786eb14c2200403580692aa520063ce89fb2112232a3ffc6150cd91ff687287571f6d1fee30a8fbe89bb01a426e47f983ce50f23fbc29b07b91fbe02e945e8fdb0a5c77983db0e9e1d6419987a72396209a1d6c13b075a1d6c2d187a12b390bb637b86fd05da56ea3f3c7011acd1f666b5870518491f4e3818c1a8f7f030c6b447bd864a0c8c64a47b7892645bc3d08b228f0b1c1c0b442499d7e103c1244747864621a441f93b511e91cf6a538c6f0bb2318a011c031004616fc8ed82028e571e7c399472987e60b0238ac09901b91c4e32395228e233a9c3138eae8e1b023c04a8f648dff17f42ad846c8dd33abc74b85d51cf51b4e785841c8da30f941eb46cf8f1e173c91e875b0d951b3688a85a68d97519ca7844c3898617ba364c57d1b711ae62c986b88d8f079430c815e8d73164401a46b78b96162c32b46ad807a1574413428983f60b5414446998d220a5437c468b87ca581a33ac593023d19ce89c94e08cd3026c977465fa7da3ac2327c7631e31191e2f285e3188918f6330865f208d18ee034804f2bb518e609481b48bf71f64acf45f981aa1474304860b024a1d5c37f45ed8eae1bda2ebc093059a486a2e3d42117591716049808f1f05170e3e790e289d713acacc8f5c8b830a5c4dd45bf8732410a2dac75b0b0e1624a5080c48b5b16b472a8705191516b63818a068b3b1c0c38080e68ae757543294571843220fa2b7c55d22cd15b614a86912a790e5e9b58757072d14ce0c085328ad71a4410b45578ee2189c3d842df85be10a22a9cb4f16b217845a9455185060f1a2a7c3f710f6132a2a6c08912fd152e0aa83a51fbd15262c189cf2ba203a422f85a08a8f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d2c17a81788947111425184d690271c0c57e44a58c3212947df46cf97b217745f4450984be1e344cb425b890600d208bd3c51fe1027e00a825b04ae045c01a8483013e1422363c4c522fd1a560ab86ce8cef09fc97582f707ea109c91191b48ceb120c07445b5907e40c493b426188261baa07bc26101ed153e0c986748a8b04bc01a44d184be513a25cc4c92ba110861f2956c876704842d2438b876620321b0c2d324490d4e383821902d107be0b181051a1e357c1a98e1d01e638a4710838b1966218418980f31c52100c0f78fc902fa0a0c10c836087171f741c5885d1c010e2e192840307163854309881287171dd434286270af2245458888bf0cf64cdc4278e2486a704d40b1c105084238740798e291b4a357c6878e2102c632cc38087031be6312c25c84030d0a189c48a82a3245251fc43e81d91f6244420b1c105084238740798e291b4a357c7108d0f14fa058c700861d02821c043818df318960d4c24d848711460e2a0b1c3f108061c043818df31896187c058816309733854217c51b2a31058e0b1862703024d6c1514421884204140798e291abe106c6878e2108061c043818df3189610bc76692b4885f3fec1dd4421820a38843ed87010e0637cc2a28c4a8587189c1908685122223f448a426d8e06313212cc7db2b6d05e63ed842e820b0414337817910da04120bcc105026b1f7430c81eb0ced001e18c8006820b03cc12c8941020a04d40bc826d058636842ee8d9f23122e3a161c3250ede03cc26882c3026e462442c90130aea12e447d84210d2a2442210c4210c4e18bc70344b990b225342da42c38c3a171c4e7812102822e9c5a784b90cc20b0a268ce19088317741c4d3f5175109b64a08179020a04d43ed88e9171e1f6c30e8ba904da460c1c48a2d024219b431084b9169d0e265a78b35174a087451885b328fd09b60a0894d0b6a49aa0bcc10502f2356c2ee8d5923122dea0bcc7db11d22dea09ac0f3026a09b48c48bae826b1f6c4748bae820b25040798259129e219408295fb287e0c941c48dfb0bba2e8c6fb8441122225ac151814503aa04d434d8ea0826b04d40bc44418c421984313854f1bf20604309899e8713178c60b8e67088232bc268891511720e22268c86910fa4e9c41f95cb188a086414183f3272d110619283f1026a11044b582a3028a07540bcc3af02f111062f183250ede18841c4887d2b960a0cabe84411c36184c33d85eb1c21110643e957703021c043818ded108631121c4c3250ede21d448089152b160d9c9c787af048a05142208e1a820b2194079841b04b225044a787db0c32134408295e9171d041634e86190fb61974192838919562e8c0f286710c4225ac91482a3097251fc077821f02090e2630c87db064a1dbc36381e50bb219c431089110f6225ac3708915122e21f443b83892b151b1e34e861907763b3476992b529ca134c5a78869274d134630c87db1b461a746588ba903ca19c431084b909a251fc914812103020abc3638c4692f71884149486590ca1f6c30c95e916f5253e079894f1d01259e1f989618162187c0dd494f8fb61864af48bae928325044a78d090bba2d9c8c48d06929f25043ed88e916cd250668287db0c3257a45b3469596221a54a3f4939929a050430e8940800f1f7c0f58006901b1f7c7be46cd88ce172a2a2c61701bd1106383867284b3110467a844104b23512220c54507ee110468840f39fc61b343e7894f01e51b363668e210f9e03cc381918318951b3636687cf004a03ca366c93901e625843668703101a20c40138bf7183607b41918c43231231042b9857d086e3122418c7cf230515ce2b9905c901b1b34420880c8d9b25840798967188e1c146f7883123121b324b3c7cf230603ca4b0c7cf01e625848c18b3492c31c0c5d449578e062cd24a0c5b50b4515a63e78568927303cc3e7885c92631c0c620480d9062009a184c4590f86203418448df8b06237a493c2ad0b450d4e1f785a706a616242c3823b045200d2328c65101b9248e8e381bc921f18743e895e8921b0504a6e490ba74a460410c812111f123f6434869b068523eea188cae91f340ac9d6817c908f0fcc42346cd8d9a3882474c61d2bd1217630e876323551b3670c85dd1c11103e30c840e81e721747f180f280d301a4366466980d219a2367c0690d9d1ae603486b88d9701a4365454980d215222a1c0690a850ff603483fc8b6b01a42da44d980d21362074c06901d113ae03484ea8bf301a42fc44e180d21382188c06906210bd603482f491cb01a4967426b80d209aa089c0690225238e03492c891bf01a4a59416180d20582469c069147d233e034961e919701a4772447980d211e2464c069266922ee03495ac916b01a49bf48b380d250ea458c0691d7d05ae034816a887701a421d48af80d250e2456c06929f5110e0348442915701a4ab048a780d24152204c069081122960348fda914701a4a9248a180d2547a44fc0692129227603494a0913701a4a0f489780d250a2219c069086522560348f5c911301a496342b180d20ac223dc06908f5221e03492f68f0f01a476a462580d21892252c069112d08b6034822c81bb01a406e403580d200d2156c069222907beafa8e2081e707bc079888700d21e1ca6184530f9e0f9c8a5861f0e9e1d2c15680dd014e46dc29d8461094a) (ReplayFast.packedGroup 6 0x4332692ce971d4e18bc75d4bd797ce176c5eb4d21a4664a3a27dd0dd1e1e13ec8654d1b8c263b7a465c8cb1142416246cc8d90f29342686b94c506bd341656e8899238a141a0dfc5df17a504e609b81be825704ac09c88ca982746246944b0f961e304a681d3c91a3d1a1e77384990d0e08fc03440a18136025c05082c491df23bc3c395df01b906a60bc81a9226933fe73e85d91d3133f671785dd1c550e2e1c58cc30bba331267dc8e50e7103a69b680e88d93371436448e981a20de2390c7a311d106fe0f2861907e606fc055902b10b241243904cef9726178c5cb4cc996a6178c5ac4cab827e04bc4654c8d87d222aca8c49fb93f6337206fc7cf01bd09063e78ece81cb03941204c378f9e1ce260dc0f31c0530465cc870316651b563c586d4820b1e4c082406d87e601b23fcc3eb0ff1008e1f880228ceb3e4433a406b8d1a01aa41cc3e51071031630e80c4895b1f3c25648cf81e6388a386c0910e1900e62c3803880ef1dcc03b420b84161be21c3c781070d13a604b88ce817713a405d404187e20102604c6472a4522cea1388b2979712341f44bc18ec618545d8c7db1d9d191ea9386470bce318a5d3c0af02fd2e9602e84a695832b048644ba38f26260c5b5c70313b51b4e06986d2882b105423d46c98d9236da591c2ad24d52c4e09b861d02bd2c06a5e8be295c71e8c16042bd857a40d256bcb710bc62daa03cc0790bc6177468d438b8bc61764666430b87d60c2c1c54ad589264c72568cbef16e60fec5cc4acf89261aa245ac8a5090622d247dd37111f52b1641f93a519dd277e4ef85e329612af60c884d895430fcc055817e94db29b456b4a9b82a64c4a432d39f10c9046e3ed811a950f39f42f18eb094ff39fc2f18eb294f74f046644a779a6e178c6904a739b6a0fdc6b748a386aa08d4112835086631d6c19894de888734ec2f18d2486ab0fc40228355027a228a1a8c3f10782228c1a8414b8f16052a120c4430d4a1d641204a7187de2d94117830f089e0b2413d8279075e474a537d22d0105076e11b81da91bf1d8c46f4a6787e64e524d0c9a11905298697a816a94b7219c439915e94a7071c91248e38bca2f1a36bc8e30dad02160ae8084947f0cac0224a3987e64e12517c0a90a75016e02b805b037d28b645681be8e4b1f3c22984172786037220bc4170e4a5682515c1510a9f04a42a749cb8c321f7c8b2417b846e080a0b5d3e1047200d2074c2ad01d10216042902106364d4c00a816081d303a49354085810a00544e593e102d6006c0bd8493055a04bc2d2417182e2183ca37428181120e94140417b82f61e4c081808513960054508c16b140f1d84341951a82f702144e5801502d602241d28151025205ea501cda90e0a30ba4fec5e30bb238ea4fdcc9907f232924fbc89511961a8a4f4cd710bba35d24efce770bba39a24e8c07b1b8e17646dd49cb810a26d63c9808293671e3c84742fd85fa37d24bfc03511961224351485f8dca2faa3ffc85f1bdd046e3ff82f50ff5027e3ed88e8810b027c08d8084929b32343828e56810b02144b793cf181119de63287051c61197e61b87051b61167609081168237210c04240fd9f7e0bd4336409f810a4f3c421859c810b057408d80fd17c646fc08d80fd1baa02144a686e51c323ac43b18509074a46240448137280a2164ac295eb02f612543a985891d3e027c32f900f0cee107233ad0130cea4f7a07ec11b01fa2fbc08d80fd010a46242ee8e9887130c3c93440fd81fa046ca5e8085129a1b9408d80150b56160c30e8389139e05c442e812f0906150a07ec085129a1b9408d8015074a03f44bf9189026e177442c90130e4238243a9858726e21254044867704ae22924bfc0fd074a02144a686e5023646fc4bf81370bba404c6be8e090caa4dc41fc8089218e57ac20e497fa312021207ec3a5010a2534372811b237e368ca3d8db1011200543828c37061e0a041118231055a2162042c11b01fa25fc04249a18e0a39324bfc11b01fa52ea08bc1170dd5253e3828e3c81fb2534372811b01fa253c70c897f17c5253e08d894f01fa2534372811b12fe1e4cafd40fd929a1b9408d91bf0f2657ec07e898397c6253e2f18bc681fb0e9404495eb01f9253608d894d0a123ab45f585dd23123a524a6c11b0a121e4c98c411b929e1b842848be5129e253408d86e10a1217745ea88070e022eea08dc94f0dc2142408d494f8a1225344a7897f0dc2268474785d9130526862ee85e31cca51ec4cec7011c7d260e739870128f6393a4bfc333074a00543c7815523121b7cac98fc304ae45fc78684c100ba129c08980a328dd25ae18782971f91253e8df894d074a0224af580fd0dc214244b58e8f0bb2253c739496b874a0224af586e1237e14242ee85e31cca253e3b18137280a21640bd84950ea61d6c2c4809f083a0e3207ec089074a00543c7815512fe107407e85cf098a22b24a6c5090dc21b9c5d585090dce1b8470d86e70dc214242ee8e0b0bc646246ff4941852e0fd436844078f0e1cea1f0c3e1080e495a47ec70318cd23ee32f8e9e842b085437d486d8ec616143ae404f892a143402785a490cb52e47384861882e03722d4c41101b9168630d85a90b46168424380e88b53186c2c382ad01d2126c2d446d58eae16ec36a485dab9a168a427c7db2772109a421c7db002a)) (q (ReplayFast.packedGroup 6 0x46cc2d6426585d608d637c86fb0d1e1482011c023028e037e00280df0e320c3c4004023a3660fbc01194990a12021a098c39b0205008e16783ef164e04c41f794dd07c63c2c4128235044a008c167832b0eca0bec281838d030609944a6413184e6209401182cf07de04c40f8c38d04ca40840f8413184e624344128235044a008c16783ef237e0bec69f815b02621e420adc15b02c50bee139890d104a0b3c1f787930eca410c1a681cb020509ce16783ef164e1e4c1f782cf0046209449e838d121a0bec1f782cf0046209449e838d094e53744868793128e089413989e9174a2bac469868f0dee1c6c1bc438d846a089419591bf0eca1e3c2818391071a1a3c0ab86d31139129e4868793104a089411a84a7128e0bec4f4c2730a1924f616783ef164e209413282cf121a08d4112832b07de1e4c3b2893d1e160f8ca6e89470a06060c4a6c10f07ba1bc439b4947a042040a49ec765104a08d4167832b044a24f4281868f07de2044451493d904a089411a84a704d224343c9850d05f524e60b086f8921b0e6c16749038b520f62238c6b908e1129e57584a711a63552454cc071299058e0c1816300691cbe01a851f04d502e627d809b030602e401a4023859e0cac3b28c5d0f12279c4128225046a008c397482587de28fc16747ff82da41b20adc6d32bf2056caa34791955646a2397c183006a44c437b86fd0e5e0a7232dcf910cb507c61f891bf0c3e0d3c0f8467393d217642f18d7a8a8f1dac3b78a7687df0e6416743af8e023072184c7cf0e320c22167c15d0009095647285c2800b46cc34e8004845f14940e54005810e46fc00283af0022021c1d883af045e2f9c1178087075e2fa48df8087075e09545b28283045e2e5c167876917c62dc4888832510fe220c481887712364e3cac58367236a4d5c03b8be5048a051431087070ce62f42167c005010e0ebc5c2422f810e0ec4002822f04aa2d9414191bf075e0fbc5fa8b8b16ea1dd4167911087df37746808de51aa61dd4ae5888312361a143d887af1ba6188438387fd0e0236ca117c25516ca0a0c187822f07de021c00283af0162178c3c8854712722f322a3c769059e151c8888d3116e50b3e441887d1236223416787b08f23021c1d791bf127233ba27ec7170d12514a22bc7010e06315212ac08707620ebc12a845717d911ae30f851b1f1a0c4212ac08707620ebc12a845792722daa12ac087075e24e44c1400592721d941f19515237e11ac04383af065a115c1d880050d1e305c08184c109fa172a002c25500091b363818b368423084472346778e021c0c61645318a621154aa690a72089196e0c1886c8bdf123456344df8e12483a261c6210e0e1ff212ac32d07c63c2c04391bf069604f409683c103060952235c32d07c6528a002c005065a0f8c78591bf113a0644454425585c20a6c12a93d888af559445444058e062b7a1f7c3ef05910f562b1865a8663201423a4279a1621cca131c16119f509763818c08810f0fc4043405380a609720a6c14d08060fec6a3414d99d20fe467b40878eca545404340b38e022fb2043c76501663c2c196890d11463f5c34780870dee44c40a6826307261e42131c0b3065a3c2c4518fd729ba209434780870dee08dc21e86cc829b119c0a6933d020508de0ca86130b22147c305413b81b6107a043c13b01663c2c38b871d02c2021c18d840482770e4c059832d121a3f5c60b40b3a37e02cc451834f0c3e0f52059c13b0662525c00f8031006646fc95b868f0dee13ec28f80b3163e08bc18782910986098c13c40b3816655ac11b4331827646fc34783310dee2c7c53884670bdd0cc600f803100664adc6aa84fb0a3e0a74ab580cf016608de40091c7124655d40dd413ba37e04ec11b83310c3e0d3c451845f0a6d0cc619888a307ab24f4408434f928e0f52198c13b046e00cc235907917ae08bc1878278846f027423388a283e3228c0edc68f02c707c427f413b8276058c3cc87550ea22c7c022822517ad058e0b1813b1fae1d6c22b87590eca1d54176416382c608bc1878b650e2e113c13c4163827624e40b18225020655445eb41638eca0d3c3ad87550eb20bb209dc1630276353c7eb41638276076c04e88a308c246fc0b1413b813a228c3b2813b226208dc1c987170f2108de3b286ef013a228c09d8045046e11848df833102c7141c26f8162866311846b8413b813a228c230813b0eaa0cc4a41810289cb57ecafb95fc89bf4fbc26f90fb09ca43e21dfc3bf004d13c633b87010e06313a013c0270ffd137e27884df21fd35c63c0913688e3147c2384d618e2e4d4a6aac68f17ad27b611b85ac902327b44084d4f8eaa1e626a2cbed1a831c0c5a24d3f8eae57e41564ac188362b0269bd5f902c213ea698c70116d134a630b90749a4f55f434495c90e2e414a273d0c92182139c8624bd7aa5a1bda585c5e31cf9171e93d8ea88a0757e436544ff8a321bf227ed251087a1bda23bc7011d5d09fe043827e8873147421c43558e0a39620facb0b03ea11dc3118e9c86a31c0c753422986aa08a411d835089f3553441285cc89ef13e428184f709fa3c6a1d1c689074513e627f84f909e23cb227fcf1d09fe43ea1d5c717075514f62e3942117ad140630d853c89f71be437d809d030513d63828ba089e713ec27a850109e63c2227acf1109ea) (q (ReplayFast.packedGroup 6 0x243ca0281372312190220fc01b032604a4a25407980f2103e1878fc92a321016379873687630f9c9fc871508750c1e28c84810a55098e1f3861f16d501e603c884304c505e60bc81ad83d206b2131c793237e01e4131800507760c1c768958715810c1e77f87db21c60c1c207438b9dfe4d4c38e871b0949098e7fd8078828f1d4c43c4079a37e01e438a93f90d26098c0ae8147100e110c08295950585098e002918928f621641d8910b04c615d43818321086e31242ef8c7285870f9c010889b07de4f62131c82b2afa0fbc6934079880a46fc30f807903c206b416180152b2a22b40b0815d0a2e4adc131853a858721bc03c800502ba2b7caca890110d20e2c3638625115a027477b40798f26097420f801500f23cac92e871b11c901e6044841f0a1a120428591bf01020574aca86e1002a01e4002861f098e13f454d846b14f600d42fd87070586226c5e842c394fe29dc8df8a0f05861ebc48a863390d221f41b745fba37e060c53f8a770e6e1cac27d8ac705ee0a0c50c8a0f08360b0c81d925b1bad131e8df84c6883f21bc002861f02ba022456f9595120223fc48488692232224c1c5841f0bf611aa20fd1bf0f261c0c5878b711412280498094d126ae0fec31e85550c663bd41698429132a264c8f14263815a107a0d6c7a3035a3bdc04e851704c5131e240808102ba23a438b84c711ca1cda474d59511d24b2c20fc161083e10ec10a4c018c3e02b49924be78d220cba5ebc2911f912f4614d93d895831a4c560480b8486081c4054ba583220f7254dc1291535151e28c80348887179c3818b3e8407080c41740798f261da43b7854700f2348c9c4844296e33184555c5e318f10e2e1c58079274e1cf2417caab0eae20ba101c61f07ce080c9cd8aaa96d7138c5798ac68407065410145f98c264bd42fc4b658a321204347946a87230e445e64b278b1626ca58fc71511492bce0c8812903712bae28b852a95bf49943ca876f08852b1e95b86f9053600d2271c13309c52aae28d94da859f1bdc14c82ce905f187c28d90e521a2065441749239196248c15d86fd0df2157423641018f260402516d55517090dbe92f836f162d10ee516843a906f18740ca8837027e1fbc4044a71852e53a2425c84b01b927b63818c1e888734ec22185e70bba34444038d2e87d71f741f589ec882b11cc34f42c39b2e36141618d8a815f0f9414b81d3015e02a427f8097113622cc20a88b10d6b145c37d40f987ca0a5c93481d309fe02bc459813b01f114560e98947015e226a282c51b0c221ad42c585151f6e14ec054847902c21412261d35709864c0251fc29727b10afe77f87db0c2e146c4f6853b01520afc0b08738945b0a6c45949ef8c421ff24f6c6110a3645f43a590e5145e0582406c1dd101a3f42051c51b007a20e43ab80a293d316144d9d0e51f6e1c1ca2149778e2e4c824b9c50f1fa10b8619c82e090c3446443980768fa323fc484911911261ebc9eb84268f871b7c27246758666251a324c7d10f1222c43e191630c922182216c7630b0a10b433a494fa2e24e3a41dc7890e32279c41d494d81e637d24a3c815277e49a249ec3f505ee1fc2268c68909a124362f485d09207091c870484b85d624e20a3c703028d153600287030e022fe21e6cf5707990fc61d2854c869f0fc41a742e18d220b823dbc7db10950dd6346837481cb08f407244ff8d1e13fa38ac5870e29012e02587b682e3160c0b844d387f2134a426c0052bad208ea0e8a2c8bf3213441144e981a217e207cc0f909d1232e01e86ad0a4123263ee8024914730043828cbc913b4f7c682486f8f260972426c099013a1822108c2110e06314a425c60d2c2920961f98d1a904326a44b983f912ed19060f28d0908d105461f39408823f0f9c19981910252054488e811e88ab190428e8454901b1c1c4f7480184ae0b822b7c6830dfa15bc4dd47ff8f1211623c8c3ed0742078c228425f8eae32ac2d2414b84be052a1a3c39f068d1e2e2f38be88ecb160c24589b3093f127c24588ca8b7b16f42ee85e71c1d16f62de8e1e8da7187400d813f12450dd619a83748b7f0e8440645bd8bbe3a4a2b4c78f0b7a3f7a253c3b1231250cc5ac4497892e121421d44718c26558a1f7c29b11490f8e38c89ba87630ec42f3943084170f9414b820a876333342ef8cae87331e2c46443918bc62fa21bcd1031041056e0ad8c70865f0a5410542fb8e3202e2167c51701b90af614b82fb0ad10946128944a8573015c15e42738ede0c9443741f183e22e12112cc6918ea1754643413d827a3942101c51b0c22159430487570f7243920f8c5dd1701056e381894e828f2cfc2ee8b3a827b175472040238a360ae2002c00507c60b3c1cc91a9065a3c2c01188a3256e146438d8ef70342029c481400584e600141cc8147027a07c4011413d80460fc48df8273000a051c1cc839b0b7e080c09e812d044a056a139c84d004507c60f88a3e82f7560c71440df8f9e1c644f38cfa80a70c6c856404580a609ea011c0df00460fbca3980238046037c1d88044810f539c1bc404587e2037c0118045010e051c0bd8390808b0fc406f87650f9e1f2c420832f04e601121f7d1a7010d0ec61968b1f13da212a1c8d1a70b590e365798eba869b11c401a427386121ffc17d40df84e60e6406f42fb8ea22662139c3b10046) (ReplayFast.packedGroup 6 0x160c3c09487297e122c27c810c841b487c14340d9841a08f406c88451b3d08f606c8d9f13c608f470480d91b3e020c134c76107da1f743e5881f10923b14138856e81b303647078719047a38244dd868301b2383c3e78269262e08f47048b6b103d09a611e8e09137617040fdc271103d036611e8e090f52036438393a3010503663d4823d1c12020c06c8169063903661348d5903f6036410c82f1244e0bdc93482af18810bc61fd8d070f5208f470482dba34e020a134c1fb01b20c8c1fc826926861ebc10c8915123621f4449951124ee0a0c17b82a10e523102134c23d1c121c1c34189bb05064ecca7a423d83f6382c5348a650d2603cc70780d9047a3564134827f1c1a1f5416d821d26864f5c2da42db9882299453481fb1c161a4c0798e0f01b208f46ac826904fe38348d382671a0e1c1c0b493570432245448d887d0573224c533427f87f21b8429c93490e06446c48887f101de071c81442699b3e1c0c4f18c40847b07ec34980f31c1e03647058a6b047a3834370870318820a5c1c4830f04321a2c91887012c1a0c7c6f48d07102a02a40b086b50b5108f634980f31c1e46fc6cf91a70faa341c1fd822d188208740b493d70fc908b61c4835304cd08360028cac83f71c5cae48805274206cc3448e090a1207bc413893083671a24198933c818b56e4336405f9c5236941fc8d5e808311bc02085211d8a207c2ae856f0e6e0ad401d404188de02743b081b30e6e1bbc35186a50e2e017c020820504d20bc445392cb0796142c250404183661cec3d087d524ba1cdc37786a305b605740a381b3237a1cdc23786f30e761f5437786a30d4a497402f88b3041a027415c8041018a1e8498b841f02d503161dd8ad704fe0314857909920ee43140fd82a514750106352873b0f4208f4020822c841b0ae40d987370dde1a94351805f08de157439d87a1028e057404e8761114e08341c243cb83661cec92e87370dde1f5435187a105b50e1632c8606820714f47b7810285b7124c53742b983661cdc237815d0dde051c95f809d25ea05ac35241b3903e06cc0a3815d257e11bc04e8a608427309c3828d6c840f18a41b941b38d061a94237809d040e1e940d98212818b100c51680c484ff0e445fa427d85b63052103c2070e62346a103c46f040d084e303820d8b2605aa103c6831d8a1be402f8897214906ce2ad809d11c9051e04e87db0e761ccc2ae88e4827b04f471a40d7a14a1cd2062cbf508062e2a01bc6930f26007400a80850dce1a24abe8037132e0834062807902e9031643680c503de0f9c1e78836818b16142d240378d26007438b8793010a46fcae4957d0c3a1d4c06b8141027e04bc09b83bb00f200dc05c93e5040e083436c81b304f900de00e8717010a035c03c813f2b9255f42e880370db10076284801c806f0834219401da37e1a24afc87172b9255f43c99499003a051c219802f040e084c106829b018a237c4cb86d9083635843a980370ba221642ee887907763f945b641478c3a04fc42e90130ea605d200ec61d10860074017820d0dae051cab84271803e00ec600891d048507ce88c855680a3171c47d8e98807700ec121805100be143400f411989e2178c279403b8ec200ec3ed958716d500ee00f8ec5040e026c01d8497214a286439b403b803e026c1038ec5112a097c175903f22820f2c0f9871b00761e8439d82b9110e18e413883930232276a01dcec5112a1a0c3b087a720e2094425994ff2396058401d838504fd07ce39987370f421f7415c8251037604a40f949a18e02253200fcb0f003e264e0ae808289e7115c4d043bf81a2264a00fc207000a090c028801f1fd62dc4279871723860efa279c20704860144002873704e23fac279802696e32c3c600815d05fe090a5b5c207053a4294af64b0f8faa1cec13883928487081c002824295bf3bcc3ac803c95bb123c0414469826e1c840f2846895af2b5c5ba4ac1819e1062406c90111fe22fc88c880c87a30f4433545c791f6171a54dd1310a4129ee8d88348940f021488d42d583f60b54174425f8926097c3514a018ebe1f34896452b866e14aa30ac49315b904ae30a854880eb3dbc095807493ff4f843b086831402281a4bfd3e113fe25fa503d3e1103e281caa088d31d8929de3c4845907c6104c8a04a198de21bcca124a0f8e2a150a504c68321c9280619986a30d4a017c365449d919e189c7094489891212744504443a8f61c84ac2844293fb143c135499382c21cca3f7c91b24b11e363c6957d2246265a228c3f328b91126a3d832e881b0fb4228844903ce10343f7492386660c3c3458ef3052e029449c88e98d1e06440c184d90156074a3f7c0dd02c24e4410a45a5809e22d2111c335044515ae30e813f0fde1692248c491015a400a12bc33504ae082486a856a90f34e6403e434d901204fc0978183069921be77888a490871c549fb88a490570ccc40a407d8c1e01f22b6c33308262052111c2230ad90b3e49c8161059d05ee0bd8ebc900317448bf407d8b0a01f2369c9fd19f9190628b82148c7b145c2d444c182aa1e3c36f8129026600d408984c10b9d093e19a824e8c4b0ccc40043abab9220141d545fb852a17e2295c58f09dd12560948822865f187409b83f3280a561442c849509061d5c2c482ad12460cba263c0ab0da512063a795148887)))) (q (q (ReplayFast.packedGroup 6 0x5660ac87c8899b1334659450b9162190a27ccbb317222da4a008bbf10621b32253c70116f90e3e00282f486ab51549f142f585ea0e3c1aa8b5b007613e42a9835516b60f863ea91330d064aac39d435586aa142c253435589f20f841aa8b5e871f0bd41c7850d0076200a1c7cb5116be0f845ad881f0e0a1f8217ac2f516a225dc1c78b5f07c23dd45ad438f96a2012c31e42f5871e0e0417a438f96be0f849f98b5a83671c5c0d942f592ee2d4417a896116b10bd630d892500761f6c5ad83e116be0e3c17a93e692ef148c4b08b59007614324b0c9612859200e9d884f88aa7154c5ad815d1006020a2a9c3e112ed129e40184a70c36154a253c3e116be1f543af87a707e6129a4b0c803169e25844bbd3b116bd25861f085e716b600ec5ac4803a7622d7c1f08b5b00763dd466444f996a613e45aa463d8e022d6a285c3e120d22d7a1f0c4a707c205745b043e1a37e2d3431e83e112221444401862103aa2d5c3138b5906b2142a1f0c6e107c1200e8df8793169a18f440189110e0e18843fe850a91b3400c2c28809034215921f0c3e116b9200e5af8b4d0c7a446a3f0c23316591e360028cb289db55a435241ada18213b478341478ee2489a01dc1470076185c3b087db035a1e9a0a3c68300760edc1ac815d002e0bfa01dd021028e1a0c40f86fd056a00ec40f40d781ae26ea3a6d56f13111ce66138c9307f230e2212c4250fb6080a212c51b0fc21d34a6d4241832a184c120940b0f9e1d3c1878425153247f439c477b8c963e3a391c683007a08ac11f961b0a3e00d2361c57910190dc62c2859313d23bc40c1435586aa469c5a44355a6a61d7c49286c316c20dc439183548d8741a45aa877b20420bdc9a9870712620c645a6463d87ea0fec1fc8b4910562d2a1f0c6890e2e35845ac85dd16aa514ca1943cd8c3e0fcc0588803108d0d863b588d90d850d4e17b8707244d01fe03f8c6306a60d847f1897f231a2f121b0c7d506a70d4c738807f1ffe318a1a9ce75015201e43808e2e868f0fe450340a99cea0d1c6dd807f18c602a44208e76815302140548d750a720fe431581c7140e49944848893084e2abc03f855515660d82054c07f18c6021455a856d052e20ac73b83f524ca281c48487071126170437d84271ce20bdc380868b1c5e02a431e4347868e0f846ba434780fe318c1a389771ce50d1e73a876b010a1e54480878d10fa21a403f8c63064620fc10c8c5705060f0c1fa834680ff01fc8df8dba80ff0d4c03f815d1ced01fe0028cc500fe39d468e87031ce21a0c40f8961043239cc9e9871727510d4e03f8d1d000a33147f18e770e0639c440f8353274501fe8d3807f1aea317473b807f1aea1c0c73887051c5e265c73a8085053e2ad499183cd13fe2bd24cbc7031ce21a0c3828e2f076e01fc6ba829f0e0e26ec14d8a77010501fe8d38e7500fe1e360028cc480ff02141de829f06461c0c738878d1ce61dac3ca890110d201fa3d2c6130f4925fe4f18751262e39c43c18d1d000a331473b8dbb04ce1c1c9ab891512361c044348893121638ba4b0c005198a1a9410c960d0dca37ec38283b71c5d24c61fd92268c731dac31c4695805200bc34a48fb8642296c8c048df97722ef43708bba912f17a48b347c58f9a1df420c87c4910f2b0415848798ebe1f348a5485ba8ae0bfa42ad3d327ae05a2401c1bd0506200a3d2c195024915461f992650a720fe4480890903aa21f44498961084e0bdc0c085511f911cce0028cc68db30fdc14e462b810a24422c9c1930b2615922fdc3f305920b0405585fa86ab239492e416d82da323c1aa8271103e1b621aac16d191e18ac1aa86d90e630bfcaac416d82da365435387308a674b7421e86fa86ab05b46ca87a50c2606541aa8125191d0d56299816d1b2a080c1aa47319d6e05b46ca8297061e21e2315c7cf02da36543158eb7281a396435387328c571f3c0b68d950c5605b46ca87190e96209c854462ba29657c22a5c3330a9514ce30c816d1b2a0f9c44387db1dbe42aa25bc2f705061ca214ec29d0242497c4338869246e223442d8284853b187c05883f3205606f40ea853282db05b425b88411d7905b664786d9191e0d5425b8ebd077a2c844bf802f02da0a741f144b7896e1cc22b8c62b10a912de2b8883f10d212da2b8c7a51bc20fe42b8828510fa12de44684b68ae308642b882f705060a843948c8e8ae31e946f083f9084e16d4446821910fa0a1414182a9191e211c72c8701112d12de3d28de124ee15c4a7a8219055e323c1f984b71cb21c0440f8eb68ae31e946f0927705ee0cfc14182a5191e0fcc25b82c10ae239643d28de107f233844338869246e22341429277054a1c0464788979ffe3ada44ac3f9016212dc446886910fa497c9aa8b16896f551493b81d505ee25840be8181096d221e95a896f2bc521e67e495f090db1d8c95a484994e21022147c28f0589065e0cb872e908b187412f8a6e906f1f7477e47e58ec2272a3d2c68117e11cce3828c8e8e63001467046d98e063ada36bc2712af91ad650f8079096118e63bc87711a85171e72e8d6d197e53d46d9450d96b6142e3808b5089f317545ac44a78e062cb2250c5e90ca9125e1cf8f0483cf079c06e43cf84e21a921e5c13f05590e163c984a726090cc6abc87f0863b461492f42f18eea0d94a819196847b) (q (ReplayFast.packedGroup 6 0xe2413391a716f600443838b6706461dd4a6380e1244e03bc870950685c70fa4171838f0d2603cc5d792651212224c10c8703166a0e245bd83ef8a7249dc4dc934887d31e4c34980850dc207bc5d5816512ad0b8e34980f3175e499448088d710d2001417a8703166a1c041a18ba10e861a7c11ec47307d101163ba832102d24d5c4988219122e0bdc354887705c601120c7c6591f6d012e0259487031e08f2092c3e70c3a0654101812528c10fae3b794508743006c34a43599eae2842198c3f3098d0cb630e8842863327d41f5430387ce2bca16ec6910c490b6e19b92e6855757e449c428f8ec614c20f6c42503d903de34680f683930724ade4269926a1a1a127c3a5049d07fe1d082dc839f026c1f7418f89261d920b8c4d702e104561f988ee803f033c16d80cf1a22020c3ea93e10ec2063c40f8fff002e3b141348219003e1b5c2fc8cf5137634342b787070ee2452c9a18ce681b3048418140cf8662073c6fe82ab1aba233c0678d0b0666045421280d91c2607fc710822d07ce52a20ffc0cf03fd08b6042926481b318841558d5d084a12749a58e18819f033c1558d5d14ea0a3c1168621004e03641ac874b03d20b3a147c0cf0556357470c822d093a1094013422d919e033c6239229055e0014a3f8cb0839f0aac6ae8763022a0f9cac381cf1c32110471041978ec6561a08ac027019f033c4f18da281b3561c3188e18819f0c641558d5d14ea03cc211822d1c42059414b85c11c32177406c832d103a3bcc06780db0e3a0c1414789390d3249a402b87570ea21a3c3218197022a55fa196c2ab1aba0c644678d0b0eb20cb44138cb10e0e1e6c0b445c181e6108c2d2d2b5073f0a5c3a7958f103908b618c8d0b055635744678005045a32c218cd1a7055635741998e2112821692155c5c1063207fc1558331a37e368a155c31905560cc45d442ab919e0d5c1de8915123621a443e8893158a444493b821905561942198c8cf260218848138e1908fe4ec406c4319919e38843b483bd03de02143ca890110fa3dcc10c8a750662368c18c87dd18ae0a0c14283f5073d0cc64678e210ed20ef40f780850f2a2424449890110fa3dcc10c83f9269249dc198865185060bdc3948c4686a73cac1a9873a8c63233c31480d90c423e3c24e45c1800a32c22d2c085119e0f9488d862b0e0e169470c95150e96209a2d2c6210bba12747c780d8873f0e7cb12457381ae207a1f1d1bf0217042c66c83e3139216942e0885319b615cc04286308ae71a2438b90e52afa0a4482e8c370ae60c543284631821633642d2885319b60f8c0b280c3194a154466e45c18b4a042c66c871707c6004c66b807904ce336a2d2ccbb07c6042c66c80131005042e2d2810b010a469c66d410b87c621042d283e30216073466d82d5861e556a0e6c3e30dc20a5c0e6410b99ba329406185c10215073651c8cd6821732549ab891710ee245443e91110ef20f8c14f89312b16531c077890281c34d5c48a887d09960734888891710ee0fec498958b298e0d9c077828902160b54428863101c1170606187bd194a325466e83fb0ef216941f189c5138e1c2438586b305e20fec14f958b05be21dc0e3888f244a49da2d2c6ab194a0f8c14f89c50b4a33743b8885519b6338c48088ff121221f488c8873112622c464a935726021c1c38486210b82030caa292772222562c0e380ef05a917061f182970b8210844138cd702761d5c03c8fb5046922c635588550b4a336c6718909112623fc88c8cdd0ee232941f1829f138a271c4588a07236a241421387090e16294a458c3e307ea20ac4fd48559f9e2d6240ec3e5147d16967f185a490071c0466b45a587c6169465d87011ffe335a3fcc31f0eb9169666d876b0f2a240446b83e313920e541f9861f0162335c18782c90cf608642d247e188b24efc2e145a58d3e11cc2e185370a2e1e1a1f1c3e319b63f3c17a43e38b4a2ffc3818cd703f707ec1f1467384be007c1f145a597fe1694339479f84be020a393cf75010519ce3818cd68c7b1c9ca0945a58f26169417f8cba8b4b1c145ff43198fba0c6223bc5830b490a3e1f28305051d044658481110eaa1d6c3cf8e5108ee0ff43ac87010d4a3aba23bc63d1ca2122c23b463d8c7a394423b87a30f421214537463d80ba2c2408887590eaa1d6c3cf83fd135d10363b08683079e3bf43984319873e0c64206450d99d61fe4090818119e1031e19e881c8187030c31e881f0466215461140c38a1a030c063807f0fc2176427e8d7a8187030c611870310aa3622061c0851b161dac3ca890110d2235c06380051932030c10c83430e860c7c4018d890ec208ac11f86830a0619ca061c0051932031c03f80c3116e21a403683e9024211cc8ce40c39ad2207c06140c7800a32648d38d8d116224946c4896112021b743818c23061e08640be80c692c302149c792651b1652646c749258fc2469c6c68085000a32648008acf1b1608643b58a7a91631f8451388b104be3622458c1210fc2033406348558fc21c1448e8d6890071a7c380847307d235a23f0c8030fc2355c6c648039f9e2e12343c61b0d0d1f865c287e11f9e36323f0cd5b0bbe2e148c48d7a8c7b3624063863d204635343ea8005193233b47f18d8f0f92308c10e88548f931f543af912c8c7b01e46c64553a726207a286d1a71b19) (ReplayFast.packedGroup 6 0x39c1f38463035a01e438185dd0499039e380824b035a01e438180e7051e072450b8c1d065e2df20e4d38f11fe21cc88c89010dc219ec3b580790e0607246068d1523060a1c3e78d18839321f41fb91110996562c16c8273051215f493881c881cf092c0d680790e06039c147ca8b049b31441978bb281cf039c3b6879511fe446412581ad00f246fc381803718b2393c54e832f09f1039e12580790e061a4c3c9801501ce0cbc01b88de84971c040d680790da506b638091bf00f21c0c0d68daf185a0c442f18da883770fcc3d28dad0c4e1b0c3ac94a8835b01e438181ad2312022c59b41ad835a057403c870309fa06ec2f18e36837746fc03c92d10bc638cc68986e1271e0fec480891110fa18843138e2d0c261e944cf8a931ac506b60ae80791ca613f403c8d1507f61c0c5478a911c9e1b849c78911223624242aa870b1126109c529851082df1c6422984ad049608d415e888682cf226c1ee40738b0a01ca092c1251011050606d8640821b1d8c60b40f5871e0f8a00fc01f1965022e94285831e4e0fcc188861d231209342b5808b028204bc025883100be1d8c5378111038a07741f980a101ea07bc20d810d27c612144b381ad091253f48a48386821b117c69040f583060dfc0b3408b82de022c07a81ba8097521c8c4861d139e017c2c18781021a117c097902322a60fcc126856b06221d8c19b87d70a5a12140b383fd21aa211c1aa924d009509361879285025e068409f83f305920b141268099006a0a5c28f91c6849b4a140a081a107e604fc0978099059200d4162824d00be41044a287d50622462430e8a6f03ba20c414b95c9067a07bc8e3828f0022139a126c61d0ec6093483891c6870f08245f340c7800a031a1bfc46100790cde1f9864f06223b7c1c342c9a50e0b22188d487092600141f980a1100e1d8c30e8477052a1a6438e817f096652dc18843358e023a9a0bfc0330d2205fa15ac09b094905fe14a84a482cf00d444d95d882231f748c1405f8b0600142208335066e4a140bf805f013a22ac01a84672ba2478202fc00508821d6419a8337250a05fc24383330f1e0fcc2c187630dee1bf404d8291006a129c24f859f08be120c83f81670f4e3ff42e7856306fe19a4052811126121d6437b86fd05060ad402f41118c7e227a02fc2190ac61ee4310870706664bc40c0819b088e1e64088805f010a4c8c81b90dd0cca387a088c33302220214991878a822304442e3849d1cbd129e8c4800508820cdc942817f0b064782243c4a70dfa026c01a848729f1129e04e854682ff4a1402a817e894b1be429786fc82ff0fcc0bf449d8e020e3202fc05f0999122616b8504888311049424485a84600d2220c78f025e0c3c1f985830ec62a5c09f881a881b1d8424486a10d9501c62298f5704a9010e39280710086204218ec2f5063a035a1f4d15929aa13da0d6c1ef0d6a06b21ddc0cf0bce4fa4067438fa4be030a1b8c00507c506360c684a484cb45e413287c486b71f548964279907e030a0f8c19109fe452c0c188b323961be20d9c7dd0819035e0f880c303662e3406b81030faa45bc3c0878317022d8c314827916f2004420d82a30cca43ca13cd023020507c60819023000a2de408181b3171a0bd401d8b87234e0d6c5b18621279e51fc10e8b3083673f8c08140d7820606cc06b8b868367040c3ea879703e206cc02241f1820607c41c084a683e307c45c38b7f020609e45c081b3008a0afc2ea80c2857f40843ce906704ee021c1ad41b38206136c37181b3171109e69d8810283e3040c06bd1a7000a0bd45b1881f0432040c3ea8fe3237e035c5c6878516f1077600283ba820707745c08b8b020600ec13c410383ba2e2c0f88b8702060dc447f911903ba2e040ae8b8d17161c0c59884a7057e2e0ca088707269d040e0ee8b811716040c5c386e11712358413cc5dd0185040e0ee803b020507760ae8b8b03ba2e1c13c83e9010a00ec1c7871717121b940228f7514590fa61f481dd13262e1a1f4c37111fe44640ee8b87171609e440f876102ba2e343b4892f0076030c3418f751d8a13b45bf84850d862e0c453838f0e0e1ebc1fa80411ffe55021c7c5731f821f7420d804086e305745c69265171509e60ee8b8717161a0c13c83b7008a1b945c480131a4d09e60ee8b870d060dc45bf815d171a2e2c932827901861b0c5938b8284f3077413c437183ba03c45c341dd800a2e2c1c7815d171a0bd43818b3124ca240445b886911ae129c0ee8b7f047a4674090806d0432582a0eecb8b071e129c0ae8b8d0e062cc41f9926511fe446449781c506e2030c5c181dd0e0e1a6419643b588a6105c06e438f8dc21b9c5c484fd00890d4e3a082e3810a1e5213cc03b170d099e8b58552820707c45c540e1808a506c07087d720d22cec4298b4304f21b8c25790d315de469c1da81031fc62d1a081cb33165e2cec3bb83fb06a5038630b8b76808b03840678683262e2cd4022803b0206305c07884f4808b46fc07080cf1fc62ebc3ea8b8f000a469c17a8b67008a1c1c9d140e181c246fc5c740e1800a255c07082e3175a1a4c0798baf053e099c5bd888507ca515a133c2f5127624dc19183f90b6a20fca7a931f10d6219c14182cd038203bc88c957d1756137c85a40e185c62eb4211869301e62ebc49b8219000a0bd410e821b166a))) (q (ReplayFast.packedGroup 6 0x13741dc924e823b1df422c40db8f9a1d7c063c1a5034e1e9a025c77d0ebe025404780931f0a1c34025936f22f217fc37882ec8097023c04a80931f0a1c34241904080631d7c04a808f012609042288471018e00c47c2870d00964dbc9d591c707a20474476404b80960904018808f012a024c7c2847101b63e6ca9982b081b70254018808f0482036c7d6845108e21c340cc8f53018e3ea400480c1017a02fc13287ab0b56297451b83f706f2053a06dd3b10482023c04a803108e21c342898f9b08a206647a980c71f5216cc1fe404b88a211c41208031018e0fcc3f69457011e02540498f8501b61c348e3811d0cd606647a98fa90ebe10747cd804b0ac21bc47d0875d0b721e041fe404b812a023c7d48fad1f821eac58e8701154d00c6063847108a209043af808f0062036ca17855d0ab21074146804b033219ac30185170dea1d7422f87830efe0dac0d1844f08ee0eb2018c0c708e21144120875f0062113414682c50efa28049b783d115350b161f9808f0126144c7c094570126023c22681991e9e3e1c2e8845f0b8a16e41fe428d8482031c23883f327560a3493c82c4851b023c12080931f16031c9d58f87089a11c422883f31f020994a2b845e8063031c23884510482023c37993ab00621e043c1877f0836068c965844f00960eb40cc828c8097031c9d5847108a209040488095011e3d9c7b48f6104ca1eac0258a5d146e2bdc56483f70f76282c46388831ebe4bcc1ce89d680631bcc3e48030851b11dc1b5403188e211443af846d0ba2148454d8031238e0a3223bc3fd011e09947d285b91ea90dae0478f9d1f323d442dc8ad315ca189c566428d818e4eac2388451048202440478f671ed24cfc1328f6109763d7a132c7ab07fa2c343118af6818f114489f847104821d7c048808f0126121c132855b160a194c32b80312262031c8e38f5b1ebe1bcc1b5917884cb44fc3af8095011e024c7c2870d0cd617fc3ae849d0ca6195c41880050f9a11dc34186f104ca0a344aa449d811e02542b1855f0d123eb47d081a30d623eaa243ca010cae156c77b4485811e024c1d48f7e89070e9c7ca4471848211c404682970d5a23a42264471811a1e1c34543fd948e2b941fc8a2084830fcc3af83fd0f9a1f2c12083fd0f9a00140588471230611de24184770e022a3223bc091012a11dc3dd44838e022a0a23bc4770e0226da23bc8c711064bcc3808a1488e309041fe87cd000a024404a8fff14522bb44e692f31102460c46287bb1571090612083fc88173bcc19d850a848302c41f9824105790ff61fe80b107e6024404a87d52306517423884770d4e102c5488a3d151a17d431388c512324c044f283331de5102e3808afd149e3bcc199840a88ef2a9c38086a7163911c61f9945d0faa460c0588091012a11c451b8af7154e2b243dd88c70e02220c58e92f301ca275a238c3f328ba1f548c180b108e211dc54687011ffe2bb223bc7d5012202542fa8627118e2314441891908ee2834979847d136240e44ee4477812202542fa88c51232231c441862701263f8498091a713b111c604880950126292c57480c300fe45cc7f04467800a26c21fec7d507f9118644187ee88bf06642e887810c06174a225c7011479102e04889f9157253bc57643fd834e1d7c8954331a8360cc21d6cf7b1f5e1afc7d1435d899626aa198c35d06610e3e4b6837f8eea2892198c91f0e0600ec4aa4007a046001a0ffc70303d700ec58c4007866207fc827874b000a274c00383f50c3207ac3ef808d06262ac44248a330a1a212a198c9a303fe1f941c74007800e07fe811895f08be28cc0ff840b089507fe8118355012a02441bf833120462bc41d68ac30f76231448c8b2907fa257c22f8a3308c22b840ff8a050eea1eb434283f5118215e4a4f81e308ce2914006800b13461c0c238867f11cd11c606080bf0e1d119e1bf83312046024404a8af1075a2b0c3dd8b2912be117c519846115c207fc50288c10af2527c462891907fa1dd43d687070d0a0fd433d8b19084206ca230c33120460eb42ea8ac288bf0254048837f20462bc41d68ac30f76231c4418447a5e60d521fec09501220dfc198902315e20eb456187bb118e220c31086230c4e2b8459487c7000a28cc97989d2875b408c1fe837f0662408c4af83ad13a62bc404880950bea231c44192f3119228ca1fec95d16510e3e3818b18870f3f1c979437fa04611c458c870313460c643808aa286ab00144e9433d9466109455187010d4e2c6219bc21d26510cc68118b06851f09c44dd424b8e02396a0e4c7010e0601e40e480e7187a179c62a41c9849618743b180e700f246fc349879307e644ac23182891e4e538c7dc828f039207ba147c28f07be234c0e9428f852e485441c41c9849646fc03c83f308c60a2479384730bce0722144c7570b1216142c3817f11960cc401a41c9a37e092c37380790d26022ca0b87951202235c71d8daf051219ec0e4869f0f361efa144c24b00f200dc727424b81ce01e4125807f0e0217946f6424b8bc6092a139cc9717f21e9465c424b81ce01e438085e71bcd039e8df81ad01ce092c4e8424d800a327a125c24b01ce01e48df87030bba30d4526832f172d092e8df81ad01ce01e43808daa81cf1c0412691bf0496039c1f3846300f21c0c62a832f176d093638091bf0496) (q (ReplayFast.packedGroup 6 0x23c04980b1052e074c7ad84ff157900360008a33088e2204462800d15e200c42178aa280630004003870103d500360008091012a1eec561808b29d62b82003c001160e00344d1800513a6001c5788049118e220c01892f3146500c60008b07000e2bc400689a300622814047809300962ca431386a7052e20ac58c85330e023e1c0588aa2809700040188a05001a15b44d14049812202543dd85f5158620c45944007800200344d1833d000e000452b800513a600344d1809101264bcc1c3932910fa048410c888d11f22a8c3808048801b00041aa829f00022c1c0188a05001a2bc40258a33012202542848c5d03462ca43b885f50c4e231448c87030f5a2c64383828f103d012e0488093009500360008091012600144e9800d1466012e9948219043a012640f8b18801b0004101800c806300041aa8001160e00c44d18001009228cc0038a570f4a2bc4026884116510126000800714ae1b6401fcaa30e023ffc58c4031800e000452b8091012600c4519925b055e4ca2018c3e700022c1c0038a57011a024404a80310406187c578804d165200fc43388bd0e061eec58c8845158500fe9d3922d163100c6000800d8e0a2a8a000c0070662012401f8031009600041c981730f9a00941dc800c807f0e4c01f83b912a100fe018804b02e600041c9805700921d7c3ea914b007e01344d3805d8e0a2a9a02bc3b9129501361fd8091012a17d49318684807f25b438289e480371c0c58e400d923e003443c8705127d00360488929129625444a194ef12c9000600d875f00920ccc3c18001226201740b980570dea4f6c8d08594800302540478483009200041f381988003024404a80c7007e0124199878302e60f9c3af8091011e00040de8f5f036a187c1d494fd1535000600d875f00920ccc3c1913100ba05cc02b86f527b6165414d808d006a013405685d1074e16ac006800101223bb480b80bb2035006e01f804900ae0ccc3c1817300620f9c3af8091012a0644295940b00360ea40a79018803719540c88091012a50643d0861f00362a6c5e790248037064400d80d129fa45340da405da75e012201fc03f074e024404a808f203206847ca403f8092015c14d83330f0605cc3af808d0122023c89886f527b618eca7f83cb006a165402a805d074e3b6c7af8f9307a6066c2b48f6d007e3e5a02bc049006205cc00283a706660f9c1ee819102a20254047809321363dfc21e819d213e015c828819f00b21aa406d8afd132a087442a419f81261d7c1998783012a426c898808d05ba00d202bc0930ebe0ccc3c18095213644c40478f7f011a015c01a80db040a2c34574862f15a6564c4a8417386020122025ca4b00924ebc520893305ca175452340498092012c1d38091012a023c7ca81732031031e1d390188093012c0248091012a023c20d80c7034a28dc4ec83fb033d0696024804b018e106c3af8091012a023c0d78a0b07ee40747cd81a5034e29420d7c0490096031c20d8091012a023c1fc819fa03a05cc7cd4199834e2bba063c091012a283452e8a4b13ba100c92a88811106231448d85f5232e11fc52486212a42291a025c0910096188406391a7033228344ee925524e611f20ccc005234e031c02586210122024c0cc89ad06fe26aa0ccc0310096188406391a70332012420d92bf0122067c4ec83fb202a0ee4496419f8122024c51293290ee21dd410c821d034649344fc41998122024c1c78970818f012402592bf234e28dc52e841b14160fdc4b2809107724052025c093029e031c025808f02e63e1a063c14f018e55f40d140c7809605cc06340db981e4272063c04b029e036c0cc87810092023c04980c71f02106c24286031efe4ae42e640c7835e031c0cf41af87f6100c506419f93ba0fe44ec40c7811e024c06341998092023c0498173033e06bc7c080c7033106be0478093018e106a0cfca3714ba023c0498f8b0a263e041fb80c71415036e355814f00960124965819f01b606bc57281730b5e17120d7c091012618a43b88a211a72291a0cfc14f0096012435592cb033e05ce0d38172833f023c04985c50d7e3ddc0cf926f1f01067e047809307fa06642dc848527323d3a0ccc7ab14ba28dc1fb8a0a82e70694577404b8096053e37993a2823b05cc35986ec80970244049900d023a402c4dd80310ebe1f540a7844d0122024c025414f9026265208ec091012640343ea8707089a01243af8091012606bc7f9866101b702440498a4b161a030c69c877110a6068a025c663035e3fca024c0490e324eaa024c77d08b2012c01880db023a1f0404980912022012437c809101261a240d192cb200e1ac46a84049823a1134a1787cd0ebe002405e8091012619348c89005035e08d47f9861f0f4e06c480580491f650476a17877d0ebe024404791230dea1bcc8bc929d05621bfc2fe80a70ca63d647b485bb26f64bfc7b140db80961df4018875f01b61bcc9d5917903be4a7206dc04b01b650bc3e6877d0f521d7c06080bf011e024c08e8601080217fc0cc91c70cd62a6c2d5937d1e9e043c30f87a70dde000c0cf8f8b1ed60de4478411d811e024c9b793110832031e1d38f7e80971f34018875f0096031c08e803101220254049900905d6085404a809101264024018811d228200bc3e6804b0ebe02d400487c1204a06bc7fa9019106a) (ReplayFast.packedGroup 6 0x5440a7881e80930124001833f001a21f405d821900aa0e5c0a84055801a000c024887d25e6000403c805f1442015424685df1425015643e92f30c3622fc4348091012a23648d180548177148c43e92f300020cfc2cb88bf10d2235c048809506920d0c9d281210e861d144ec80d1010a054434f847311b201562fb8a228093000c43e92f3067e285438289710e023ffc0a84003801a22fc4348091012a02ec0018055009208641a4834302421d14404810f0e0a17dc54641a187ce2112087c091012a043a024c055000602ec00688bf10d2207c30e91a3034206dc02441a187ce02344048195046e04fc097889b0fee00d202ac003017600340d0881f00aa06de381870113010686239821903420154000879302ba1c9a0d0c00110d20d0c3a193a511ae1c0c34f808512d901564cd87051529000e05d8001067e0034434808f0126000c10c93a500aa126c24c848d1016090c03483df010a3e2202ac00d10d2000c10c8349024200e41a18745011a186c05d85a7101216240b581a08007003430d80bb10d2000c24d86a92346015428d81a1917e024404a81a080ab186c434849b234622fc04880950a02015440481a180921c0c087c5f71321000e0068715001a0684087861b011a000c14d8926821f0234001829b0a89000e1908743011a000c0f581df089a043c01a881f036e01a20f5c08d0122025404990090dfa043c0c141df811a14d43548069036e1512034c1eb0001000e19087430c3600040468ee70006077c29a8069036e07ae03c89f883bf0254049905706823ef2001c08f01263dc41a08002836f0004042808d005e0b843488375158e09140d1870706c1068600688ff223221a4046834502423b9c0d087570b120ab4563829b0e0e0b74026800100f227e49ab8999163906860068869068a04840db40bb809a24244498869011a0a5c05d84ff0a2a013410c83490686048418f881507ea10a40ea902a8177013421187a5009a0034484889310d202ec10c89470eb60c7c3ac834504160eca05dc869001a0004353808b07ca22fc1a1874500921c0454485dd038a2a42024c091012a17dc576400d90fa02340d080bb001a2a0c0248a1b0146077c1ca8ab880934bcc02441df801a068454180bb1212224c5568049117e21a4048809503be08649b08342801b068405d8909112622fc0008091012a023c04987bb001a07ac0ff821515da001406d829700f202140588f88842b086404680a3042a069600281a4842b0234051851b10fa21a446b8001067e0d0c0a880790e8653e4042841483ff025404888bf0f7621f4026842303fd081697987a5142907ae04a8091117e1eec43e804d084607ac0ffca8d0f4a28549798005136d07ae04a8091117e1eec0da8aed03be001406341df8002013419f80db0cea01e20dac87d0002023404a808f0a36028c002815100f202c40428faa834b21f40268091012626b47f084cb078e275c4d583f50ffd003605d887d072a001434989b725e6003205dc19f103e08640d780bb01b321f404a8091117e1eec047885701260864159800505ee21a411c81a5136e2a34979814f01b20d220d2c68300021e4c0d241af833e1a0c42b80010f26023c0498a83130e0acc17b81a58d46170c56e419f834a067c0d287030177260405d8095012222fc3dd899110fa4bcc2128970834b22fc43e804d012202540498ab9152a1eec57681ed084a2c747f08a28834324244498701034206940d7881f03631c144cd41af812a024445f87bb10fa21a402682190e0a26440028969274a4bcc1a4896d0b3a25c20d2c095012222fc0d087bb10fa069c10c81a4834f0134211881f15da1e940028150834b148c43e8869034a00140d393a525e627e435389d8834f22fc43e804d011a024c4e689ab018e444439189ac834b069400288bf10fa013404680910126273406387610d0608fc11586a70d7226b47f089d707921e243fc41a58342025404888bf0f7621f4434804d08460cfc9798343063e069457687a502a106960008793011a08fc11586a70206036c51589f705f6020a0d0c87d15721c144c38005137a4bcc3538a1a833f1c0c4c3404b809a108c14b84210f4a012a0cec001268203c454085e51591066e00289aa8333024404a85f713e101368df804c82e727e49d289cc82a34bec4e640db917e21f40488095018e054497980da82a322fc43e8a1b25e6031a0a7c971117e21a4048809504320d0c3828745142a17dcaa0851b1445036e3dd8a22818f024404a80c681a328541348a1a818f26f43dd89c2809b0004063803b149e013403c844a809b0014063803b149e1f6c30c8001011a034452e8703045a25d448083f3225621f4240874b061e0134558868b102a02942d440d1800a26c4063803b149e02440498c5d1076283419b8974818f000406888c3149e07243818975000a230c5278001011a248c28480c681a3292c00080910126034452781c90e0625d400289b1265228341998c5d0f4a205452e8a4907ea189c31540d188ce00045258793011a02440499329141a0f9c42285e31481031e0d1894f009902ee0028968815b1fd493b40578e06033a026c9b125e62832025c13b0469012600289bc807f00144eb40318e0227e2006ca150d4e2a52003c4250b590006000800d134607fc003400d800200fc006808d0122))))) (q (q (q (ReplayFast.packedGroup 6 0x2be00090bc814700043f440958002203a049c001250502460009260811f0004489408d8002483a034c58b098a192c2e4405d88c20a1202acfe3004501363818c328097057401140498e0236b201fc005296900f663087031cd900c620b87890c3e43b40c6402d91ca1cea011c02d00463aaa016c0311d5200b464087930e0a0bfc7254031805a1c0c640402d805a3ffc754402d8f2600c470b802d1cde1c045e58e4a80632f840188eab07720b943ce8e8b0bb63a8a018c0311d522be42f285e70bbe39bc7518e8b103e111411380e880632f8401e8fcf006100f601e845d1d5500f657c85e50bce177c7378ea31d16093c095403189b600c473786931d561c0c0e48139190100c6011802d9d5600b42f18ea2805b1f6c381938b1901008e7e78be0801b00348df8b9c801b00345de80b30d0600345de8705262e2d12006c0230d060edc0418023001a1c643e7857280472fb40118bf510823502011c00d01ae0fe45f6800505ea0a746a0400d87ce006c5f6800d052e350200dc61f245a216a006d3cb1a89002e09083cc80130f9c0ca82370d0613b41e781668007155c0b640018002000c480800905c61dac0d1800b0c7a002c00680010006240400482e30ed6068c3b6822d15ca067402e400b801a00040018901001208b4005801a801b0004001890100120b8c3b581a30eda08b400689a71316533c4ca85e30bce261c48f84b912f90036000800312020024171876b034600b4000800312020024171876b03461db41168ae500be2b242f284d11501002e000800900062404171876b2932068a004c00900460024000803b13e6179c2f189e11eea27aa004c003122a24044468875000201343b7879500620fec9ab93010c420024359944112420754330835f001a000400281cc8013000c43a800b0012030405e80bf0e1e239c903924725c20d8c2d981488063000400189010ede1e5401881a3271e1b9401e815d163900f600686a7007e00f40ae89a6807f057401f403d903e0864341808f01260c84076870505ee170c54083b7154d00c6344800d02ca55f4a4c89a70e060f3c58e400d8002013400680310006240451b888d007a109c1fa87cf0e3226342b981a3271e28a201ec2f70b8500c602680930062496c17b803d0b8600fa01ec093009a00c4888887f22d6000492d800312021dbc43a958b016a002c05f803d271e4e9c475403d81260134018911110fe099c92d82f70b862c72018c0051356024c04893290432207c011c06913f21c044f2400d801a008c0488093009a00043b48d390e0e000c48a9085111a49dcaa282f70cc242b44f940238122024c02680010ed234e4001890110ea002c06080bf2b16496c08e9264801b000c48a804d13b24c0431093570e0e000401181c9001a28a2011c003122a01344ec93570e0e4d4a006c6831f8226ec276846f268e00043c9808d114a286c2f180c32a26040a001c0050092000c000800d0432036401180310ada08b4171833315921db42208ae48063003410c80490046074c93480d9009a108c01887a5015602ec15e804d08461e940bf82f707ca0a5c025870705ce4f643ac803d086627ac4988ac88063013421180af01f1008e43e804d0122008c018835d135900c6011800d04320364024887d10d2000404692f3143627648c08121103e054403c8289297d008e006821901b20124001887d000208b4171876d00464bcc51b88311435008e4de805f138100360018001012a003402480b9004627943538030804721a401180b901464e9402488bf00a9028e4de93a513d5003601180490002028c05c86a7001a01e455c400d814602e4024829710d2013421180010f26023c04986a70162003423481dd1efd02ee45f80010e7e1dbc0cc40b98092000c43480010ada08b4171911313ad028e0018001012b02ec43e8869009a024406840238092036401180950146085438c8a08812b008c04a8091117e1eec2cb804910d2036c063856d274a27c2051c02301b2012405187610d0608fc11583f3104a184c2fc87b90f6a26ec7e080b905761804a7f81bc8147028c0118159000621a4000800d017702ec17140a38046056406c804910d202342b687230019008e024804d0846042c3d280d9004621f405181510e0226dc9798a148147036411980488047012404680a3042a008c50486110ec208fc115871b1da61ae4244818e8217025404888bf0f76165c00188690002031c57b93a5045a27c206cc095012222fc3dd85970092000c02684230002207c08581b501b2036c57b822d01f1042e04a8091117e1eec024887d009a108c0d38701136e081454640d9903e165c02480af036a036a024c049000a043c0858705033e06bc06c881e821f086440f8049033e1c040d8410b800621a40008969274a0d0c1a9896c81a3034426592f3033503464d693a513b102ee43e88690122024c3a083c9068626b2024c0050ec6000c43e800100920344ac380bb02a10346001800101a22bf42ee8ad923122552068c00101774e3c01b81a2809300043c9808d0e4e19cc40f400d800207240b94003800a02ec0248003001a25a40008793011a1c0c0d089cc81770124001800d009a108c00080051782042c04585dd1381015602684230122025404587a5138253ac4e14049834a000e43e833f25e6000c02489710e06) (q (ReplayFast.packedGroup 6 0x1cac3a595f902c100763138026802f005c429801c802f005c05580cf0e06015c6244017802e015e16a801c804f15e45884017803a0f84067813d04da033c08280f3003a015c4bc80270faa469c00b8c0b02121c1c39a93530ffa0bdc622932d188504261fd83210ee219ec85a8169122a245c48d821f04361a6c43488f510ee236c44986c1230204247cf842908b616dc0e18000820b001443140f3803a408c615805701570f8400e40a5814a02ac41583330b523bcc35681910305007e29c81d5025500764c980cf01e6007c00e91bf03de04141cf8079004d01163b4802d11fe44644808869010a20fc8429349068e02d410d8570803b007c4c9805701e6043c022801d021a052c4b58085287e3a042a88d568297191c00f410d8c3e007c01680850fba449c89483ed0f4e052c18987910219052e6268c3f188a26cc3618c42803b19bc00f80f30296021400e8005029e0fcc0b3c0a102cd05ce1828bd682cf4fe41118b1e82a304dc411414f800a033c079801f12f22fdc6268c490fa630ac3b480b48297021400e802d11fe44648df820300420ec41fa871527f2073c9e58c4d188a31242ab8c42808b007c4c9810f005a23fc88c80cf004e1c044a68ded008a052c12491bf105605943d283f51be2155c6f5414b803e1da452f8005195214243408df1016a366a087c02d120200140678619008a0794087802707e60c3c2df81491342033c124887d10d21504095871282930fcc050892282570fe41b7410f9ff6011200fc10f003e04ac6258c5d0106015a095c10f003e29f4491410f8f1a043c3408044821f343c4c980f31c523694095801f021e38540a48e1d0c4e1e6ca3f41498256264c07985a5003f007c4c981ee803f264c06795f5003e312c0798e2907e6357c0028cb30c3e22546d287dd06261e44022401f80ae05241ab8005053e1a4c00f4149853e07bc0fd8082821f043c095cc4b1326015a00fc1fb003d043e0958df30c260fcc537810e825704ac09ec07101e504ae18c8da5084a357c3088e29000a32cc08ec3f31129043e38080ce820b033c08295870391042e39e870501d103e619c87f681330a5c1f3810b058e1a2c186823101322b7c04e840a81330a5c1f3810b058e08c4345830d013203e2085c097014a02ac20580f98322142a07bc72d0c81014e2f2805281e3001445140ed85ee08642fd40e98da604f206dc3cf0e61036620d80412a81034638384b4818f035432c40c191ee017ca1f40bd84f20f8a05cc83103f501ee05c8e9500f608cc05e40bf8d06586c14b80c909c2256205ec0b9103e3a5205cc0b9017a05b4016890110d20014667807b061e1c0471f817d0162086441f868b1afd02f68d380b9933a02f474d80b9039205b4500807a817302f474d807b017e02e471f40bf940201e40b640bd9a5646fc6e58005199e01ec05e8e8f017e38fc03c861702da1d7c3eb8ecf0db235fa05fc0b91d1d02be9ab93010aaa0fec190889310e21fcc2138429274a457c07781c7015d02f6695899d000a333c05e91bf1b9601ec48a891b10d2224c48540bda37e372c1fd84c30d0a3a1a03dcc73017a2f546398fcf00f605b205ec7031d2902e6380803b1d2901ee03d87051c7d01ee3c9829f03f60bfa03ac3e7087501ae03d8dbd00ea01ac0028c9f043a2104617407b80d601c67ff81fa80d701c40358dbf1b8601ec6e080b9185e4ef434180bd000a207c9f082390d46327c05f86e51b3a123c3828da8817f08646dc868300fe290c932960d101a280c67c840d0d9102f605e80b9277a207caa0851b140502f605c8425140502e6187807b1b8201c405c943f1ffe36f403a81c904320a0205cc07b1b8201c4677407b9f9e2e4a03ac07500e207246e087d50ebe1c0c3808c2f225a36a203ac075234e370203ac693277a00b4380890111fe36a4434911900ea352441f824c80eb01c403f806b1b7e317441584251b860fd42ab8db880e34f3c01d93bc80d701ac01d8dbd277601ac3ed830f131101ae03f8a432afa572434488531b8201ac0b2829b185e1c0c6de876108de13b41cc807a80d71c5c6e0806b1b7a55bc39b406b8a120722029c5e700fd013e5858060805b014c04282e30ed61db4932802d0a123a6a016c053009e0b8c042926500d61dac592803b1d721f6c125934b0c8a00b2035cd61009d014e029804f82ba021402782e30ed61db43b392650b7a277c3678ae71d3610b438b817500d61682027c08524ca01c405c805f009e03c403a85e719121c14729407580e2013c05c82e30ed602149328075010a01c405c804f01e2017c932814b05f901d65f98e27164a01d2027c0b900be0214171876b24ca01842f380bd009e32443818eb8817b09b4067406180c23ac2027c76306d2132407b83a1009e03547c88656809f160c027825b293502e604282e30ed649943c98e81072229fc0aa84c907fe4d142c592510da901c6171876b0f9e01c405c80bd00fe179407980bf1d5a2c0c38183b5190a0c5439d40bd88a601c43e7808505c61dac93285e30bce306c05f8abf080e02f205fc71f131a4174264948f0daa0e0c18b40bd8f2623f498c40bb93da35da05cc07100be02e42f380f3100e46245cf40b980be01c4171876b0172526475640b98e0600dc64240538e32279c0298648800300043f140b5800209fa059c00123c5) (ReplayFast.packedGroup 6 0xbfc6d5419d8f2602e605c879e83373ffc6184199810a1b840738d6100f5009e013912a831f009c12b418d804e206a0bac0270611059e0138502829f009c3e54147804e2ec209ec027039504ee0138ed28247009c259410f804e44b2084c0272b0d03ce013951481af009c9e640cd804e452a05ac0270411025e01387a6806733c4061402b8702123401581a9019900ae53c880702ba195404b802b091a501401980b504be035c8df841b01e5025e04b85ee81af035c0fa40f383ba1ad48634097812e0cb206bc0e700a100ce0198027091a46dc30d86db229602d42d380390eae16240408aeb00ea2b1c20491ca8067186c24686db065a009c09f848d236e186c36d83e7016a00cc5758075053603e420481f0816b186c24688070a6e145c28c850925fa141a057c5a90a95027e2458f570c3a22ec09782510326051a047c0591ffe01640fd89b480b301640268017011e024e01392b50391023e03c85e509e1016602681c900b204dc02a4059804e01340e492b50e0201e436640558c32216423481e5280a1c84830875707be01640dc86fd16460d7c14d85fe809b46fc02a804d002e177c6e491891731015602a804d011e4ddc02ac01700aa0134900890f037d0156026801700aa177c5f791891d31015602a9377009a0154047d18907750156047800500aa013400b809f16820bd432e89530126358442f926481270fec47f8909223221cc44980af26ae4c041f594d108521c2438581d105f202ca047c017009a177c6098b7280ab01340458017037e04e41dd404da37e005c026800500aa1794035405580aa1794663405580aa0f9c013951500a50156013805502ba12c42f280531a3e39f46328d770c32079404784d31da5023e30c886910fa18cc56291110f460a84948867080ef15540594055804e4ad4029404d91c6005a01fc15d17dd003e01388368003003c7e78001172a408c0074001807e0004007800507c2334a025c2970da24f6409d804985e608d201fc027001e01243ea912d000200fa024c0010e0600145fe400180023f3c007403786420fec4354001801e01540258b3d00021c145da400180962cf4007861f000234a4a6680d7006e08742da82f724b900de087800e8003012401b8bdd16de1a0ca0180008097003c025861d06ed012e007941b0096000401b8b6e8093009c00787030e022cf41ad8bb480030fec5ed8bc30002223448a84290cc24c02000c3fb10d221f49d29181000208640918049084e0bdc1578b3d07e60b049ca829701ad01260ec888f111621dc88c8f9f106a4c02000d18102464e94023821912920fec3ba832105460b7c2ea84290c5a07f444788771f3e00042bd949f0d2e19f45ee924d17bd00de8d3800e80471e243f0400f809646fc01187a9001e00dc024829f01b6374469983fb011e053c93280771d4a0014669804d01e6042474f4077806e46fc0078049053e1ea406d808f1a66360c1928dd107f655f438b84750d120a0c89183c300ee55c2047c0270f52012414f80db006e561c74f804d8f52008c024829f01b600dc2ee8e850422178c736880723124dd2024c027006e008c02492b5009a3a7c2ee8e85011604f2026cfff009300dc3d480db18f500f610c84b6806f009c007802300f21a4c0e492b50421003e011802d1212224c47f9119120e2374480887d010a0d5c3b491bf009200dc01e8c33131e308429c9277068e42140e382d301de1554047809305d247bc0078201031655da01ec023005a012401b87a901b61c0c0a74037804e00dc02480230f52561c06d803d009a1c0c2f18e9e812b0fd42a5404d804e008cac38aaa806f009c02480230f5218743938095006e0f9c0718ed30e0631e410883b107ea18ac6369189167900de04a8049237e01340118095006e01243b48167131e308463e80b517fa0e6c59e41678e0602563d48727004600b404a814f920221a48df8dd1000a360c669814b907e0c8c086409580921ea41f380e30f3e31ec04a93f10b061a44347886f0e0a391a04ac0270f521e7c30e83e71da63a7c01185dd1d090126013802307e63ffc04a861d011601247428ed30bba3a7a024c0951ffe01240a4c3f3000a059a024cfff009200140a44049804e025430e83f31da6012404a808b0046052c3808e44829700b447f91190e02359c1438e38809346fc0244095804e025495a814b12d6008c06185e31ae5052e00280951ffe052c0a487e682970fcc05089231b0502567ff814f000a052a047c3f92a220f1c3a18329064e062c41691f7119a023c04a870f00ce1b120a7c3f3004600b44808869107e497c10c812100da46fc011814f009237420a7c02d120221f443480850ed20fe400f87a10fa1052e7ff8023010a46fc6698ca30aa252d20a3c683079e129209ec5e31cd9008e0118e49066a3ffc011820e81b71a0c06d402380461ea409e82ff1d4d04f6013861f21be051c6c380231ba60fe43818c7f053a04f20a3c0230f520bfc753896b298104f60028cd48047008c420802318fe01c41a8412b804e08ba087c3e117b904364848893120221f4aa292771372544203bc403064a21fc4418877123611f403b862106da3a12084c2f72041041619083fb0ede0b7c33082f081e7051c21386b3111e21dca2040cf82ba2d1a055c053002d009e013960880af219437440278636))) (q (ReplayFast.packedGroup 6 0x1a24348868f009212c405a80ed165602cc08c40ed82a6153a05ac06900b207940d6918902ba078c258879303c20754000946f1656054c21480b311164c6427981f3115101260f1806902ba008421a88af016a22b414c804907ad037e06f81e30f2601a402c81e109fa57e415588ad089e222414882711099037e0348059098a45fc02c40b580d201642629386815f078c03481e5231207843ab858b015e016427e95f905560584227827101121bdc13d88010a2e2392057c1d500b206b4595858d0b1e1d6c0ae80af016701640d68d032c0200540b08aa10d3200d2057c3f5102a12c2034c1e303ca46240ae81e103aa00b41cd8909112602cc05a80530bc6005c0358069085210ac25e82f70e06011454b807c808b01ac0ae8bfb130a31ac02289ec80fb093c2604069a31201ac029801702ba01f438180af066600b44848893120222fc0aa878f02ba5844a3c80690aea188400085f31f76060407b8c6a80fb0ccc8c4806b00a6005c0168901117e0554042815d1cfa144403e83f501da57841ff86eb07b218842ba9485000102d68c481e500fe037c05a8113098a051e2f28016816b07948c4839b005a240443480b48227037c0f2918900fe02cc0aa815d03c607543bd80010af2044c31085ca82270ccc01689091126240445f85f31f7606046ed806101ef20cc8fa40ed82ba014c00b83ff09921ada06fc1e523120e6c016890110d2078c0ae81e1015e02d607a812100a61b7c00b40af804202ba059c1e523120fcc0d580b30e061e4c36f8c0881671e4c3e1407d8f264c643b58b2b010a057448283f50a9612f42f18eb10a72030a001c00d00061a046ee40078afa11948438915030222fc4b98ade8007067c001815d1d76001c0848112800f000c1f3815d000e000475d8e971a4a1dcc03e87b11236224c21481d501e606c4006407d82ba000c1f38ebb01e60692001c15d000e108c75d8d91071a0c8c0018e971a4a1dcc1b987b105ee2454434887d107e544410c828305421ca4645400382ba001c03e8eaf1b220c8c211838d00023aec0768003191614240b68557122a21a443e883f0552544203ec61900fa0fcc09d407d8c3216b40bc813a80b703dc06f400f8bb6005a003c0070b16001466f800f00b616b416b8425034615946c8838d030206ba02dc007001e37741f9814f0f9e3aec9e78002800f001c75d87cf029e0fcc0d040079d2e016c03e80071b2101f63b9800f1bba001466f83bd07f20c8c03e87b1122a246c43e8893078a10a40ea815e80fb001466f8323001e37741fc86130bd2188431b807d10d221f41a283432a220f14083804703f206040c58609105220f4110829f0a3616b203ec6370c6a003c6ee83f90cba1dcc58a888d122a10a421387af01de0b4c059405b9d2e003c6ee800519be3abc0d2807d24b218a469e891506420a8c434887d03aa46040908ff11b22057c1e240078c1a051c00340038226364407681a51d5e2c6c0458e7b02fa06a40ea8bed0736337c1f9878f0006109c17b817f0c26162c0a78439022a086405a805b263e53d40c0828305b61cba08acae3052204520bfc17f0bc2130400b4003911a222c43e863322320a143098283000255f400141a982fa39540458e7b0226364407681a51d5e55144468891117e23440d480010e2215e42f885270ccd06a643e83f31636184c21c878717da0e6c66f832310d655cc142417d8226364407681a5053a337c1cd8bec822703b40d28eaf163606a40c485ad1d5e06a40d284250002044c214888d111622fc88c87b30f621c1c39f93832bba17c2089c61f01da0ccc1f3878f034a108c58d81d517da0e6c08f84e302fa06340dc80f90225062619981a71de6029400081810d1606d48d740ed9a7a03b46c8818917d903b600281a51d5e337c07686270d0a48a4a3f891512360864157887d0572322a076ccdf0b56069421180010526184c2c586210c0e06040be80ad247203b42d641899a7a462473d85ab034a3abc1de81a9232e0a8c48a891703aa21a445f8877000a337c7cf9181031204848cc8ff1000101f65f68eaf034a3a5c92c891b1126245443e88690736337c213842903aa01f46c884a9050a20fc0af82a10002322c1f981b080fb3abc0d28e9724b2246c449842903aa0f9c03e800103633a5ca4681810dd218748c5407d8f52065403e86e8834b108c3d4838d07f634f41fa8b1b034a16b41d88bed0a96015a0d2c4230f5206941c6417d9d5e377466f861f030206bc6c883e7032a06440d48001036a109c17b81b1191602c40be853f0592234c29d41b5911a222c45f91190a5106c66ee82af28fe34f4284816d0aae245443488bf23760d0a0d7cddd015a0a7491c82af191506a632e86210c521c447c78e96834f065430982970f4a3fb4a7484e9081106961fa83fb105634f2056c0ad0951057e6c8886924be20fc30981210302057c645887d06460aa4a8881a39d7606860f685ac833f001466f41998332066c3ea819f1b921c0c0878c30833f0f840ccc19902ba067c0418dc8833f066c0cf890110fa21a40028ca10e060684618419b9b561c04382819b1b91067e0cc8dcd005a023a0cccdcd033e37240cc8005194205746e7870324ca30c4480886910fa1c046d581a1801625ac6a5400b907e497c10c800a833f067c0ae8dce833f1ea47ff8c310e0a) (q (ReplayFast.packedGroup 6 0x1bc0168909112624044348b4117de2e1c608883f055e49da02bc1090091013e4b78049803e1e4c052804902ba007c0378059009e178c6418eb11a6a37548c088fb10ce21a488c888d0166039a027c01f0bc61a045f14049815201640908793003e01bc2f18983009e015c6818c8301120124a268177165605147cf8a3110ee223c059c2af29a102a600f8793014b178c4c184e500ae2bfc03e4097803e197a04ac01f0fb1024e48088690295020e14d955e80df02cc00280930d023322004c7690f26020c40f93e11ffe247406d8f57001201ba049c00507c60bd42ee85e302ba001400f87930e6626fc6618fff010601f402940718f0e0452027c15d003e013a037d54100820fd48a080b70f5d016e168800080a71a0c3c98071011e0edc06c40238b0a161c3ab82b50511007e3808053003e016c01183f3011604446d581c50bba36ba029c05300b6007c011808b00de390c9e785dd1ca501be0118831003d014e029805b003e008c045926511fe242488c889300de42143108093012a00141f18287196d0256aa281d504b1024e9328323021a3dca037c023279e01bc061805b003e008c04585dd1ac901e6077809480df108c029805b003e008c045806f10560fd43158bc100e60004998948a80df008c1f281c50391014e00f8015010a046c0e4401f8046024c002801f279e008a00fc02d1202007c10c806f10d2057402d802300a61c0403c8db5193a36bc41f809680f3016c00f8219010a00b4480870102ba21a401180791552330441f83431ade1d04052882b127a1a2a03cc06f003e014c0168901043221a403c85e3017901e601183f3005a1c0402d829f077a0ccc03c83e32b5609ca03cc085005a2404839859b0db9014e3c9801f0432008c02d80a90e0200b44808869010a05745428cb51c6e20fc6b1882b07ea4cc40d38000803f01e400b805300de00b44808079002e1794035815d000a008c02d83f310fa21a4042861902121c0465a8e37003e358a04bc1bb1a8d01e60118097279e016c380810080df278c011405b804601e40168901010a016c0378219047a41ca057c4d5100a5722053c84700da0a540948133191901be0378022812f0c3c140406184520d2c1e095670d31016e01180b1021e0fcc30f80790446001434993cf02e63fe40a4805b092a332202dcaa11919011601688ff2232021450391b526621c1c057402380461f7402280230d261a045cf404587da187c04b40398c0a0002018c9630001008e0ae80230e0600e41d780230cee031401680a7019e1532011c703018a00b448488930072011402d80311852008c60c405b93ce26a2018c0450e06031401c80311876105c02d40318d2603140188703008a018430f802d1212224c01c802301c603ac000851b2b923244002867b0ed6164c381802d11fe1e4c60295a70aea063c0b18ef109223022075cb47073630141918509192210dc2ba85790afa063c635854918ed038e3c785dd18ed01860168909112630d40118060808b00e40188703018a00b4484889301c600ac0758045186a0d1c9db9276808b00e434987031746178c1cd804481d71c0c06185e3183d038e0188039002e038c2f380c281c700140188385002e00c438180c5005a029c4348323107e04342f38c34819f21a43498323107e04344544031818a00e4067815900621e240ba40cf8716186401c80c5005a242444987030cee033c94f862111fe44649a987072426301a067c1d503d210ac21482f71042058439b40c5807207244b78d610c321f6c0ae870314c6031447f9119019e22e433640c58fb64e3c4ad80fc814f00e44808915005a07244b78d610c321f6c0ae94350cda4e3c3108bf314da1ec203ac6190fb6025c44e87fb113206ac809926b139e03143ab83d50ded01ce199812504c201cc097813f0f1e196a01cc1090e0600e403a8b3e812b0b4c046407580ea000408481c907ce038c199802d010a1c0c01c8693173e31745a38627266252a41fa83b1167101d608480390d26080c5cf4039807201d41f380f302ba0f9c349879303921c0c0548085005a0ccc63584f1105e00040759331012a317a01cc3e7026e462430e941d00aa072409280f7021600e41d8841127f222940e7802f0d2209ac69b8517014e208a085c1c9005a00041998703180e1c040758c5081ef46243a44055826e1a4c221805480eb0f9c03a86190c3e184c07b800080eb01d41f3813a80eb057401083e70d260724381802d1212224c03a80f70002065420f823701f200d40998253022e012461a85dd033503de0e48333005a057460395ab08ad01d60e4802d120222fc0ae802107ce109400085e5002e0204183807501ee03e401a82db023e1d5c0f082ce81ef06040c883d313fa1eea076c357029a29ca06cc81f1eae02d406c40e786ae039c0ae87932c1a219427e93190d664d5c54340b58012036a051c793021501963b7916b048a01943c98321274a460410c80470242099c05a815d0146037c2f18599293e33fc3db8eb081bf108c1ab8e7d12620bdc42640a3800223842bf85790b02206405140b5a97e15d447040b392de1a7417a406987e201260f2918900920fcc08c806901660162024c06900b20124059c61f21da1b1caca88ac815f27bc0004049815e078c034805903ca06b48c4815d03c2075406f87590ea2) (ReplayFast.packedGroup 6 0x178400b416d8bd2195a000c607000105ae304800082c7182c00041618a3600020afc51d0001056e28f800082b3192c0004155832a00020a9c5910001054630980008267183c000411d8b16000206fc61f0239031630e8150812b03541df409387c21c9a047c15d05fd01261f38132804757e4131401b803602540ae804902aa000c3818701004602a49e7817312d60fcc08780b10c3e10bc1f180931ff2000406280df011e054400640df8c3e02c406f857925b6054c456936282ab057434182ff01521c1498b80228037278c1f680230e061c14001801b0151054e2f988c7118a220c48c84ce818b1884313862900020b4406240eb81721884075862905a206620a7c7010145052e38087030155051e1f48016828b1c0c03b413b8e02029205fc32306420142019c03307c5012e054821d0155001e025883112d60a5c025810907ca0c3c51c838904622a5c001808b0266069c38080a509f6000404f80730e0e001a025c96b0212278c025841302de21ea025c00512d60a5c08483f500963d5c05f404b93c655f408283e50006028433d87010146027c03980b70ee2069c000801d0c4e0c7c0c4804a82670cec5d2412b8e0201ca092c1930001002e434887d001500f607980730152027c0518057014a02cc314947f040e00f402e411f8e06000a08dc701000500263b885570e8e2452001c009000504660048224822f0024a9c400d80120032089c009168904460048738821b0024109410b801209f2082c00902d90406004817a81fb00242d640f780120b2a079c009143d03c6004953681d70024a8240e780124fea071c0091549037e00489d481b7002452c40d9801234b2067c0091b0103160048cd0817700246a940b98012376205bc0091c6902ce0048d168157002462d40a9801232fa052c0091c81028e0048db2813f0024728409780122a7a04ac009194d024e0048c9a811f00246654089801231a2042c009190d020e0048c3880f3002464940778012269203ac0091bc901ce0048e5c80df00246cc406980123a72032c0091d6901660048d4280af00246b640538012309a028c00919e5013e0048d78809b002451a40498012339201fc009182900b60048c7480470024601401f8dc6005a004c03f011e008c3c78009003d008e0168009804600240bc81c4805b00240248583003f00fc016801f07750126004803f011e008c0c7832d0046002430e90ec808b1614000402d804600243c989350171008e0048023106200fc04780230f1200b40ba89e706fa0952016c023007e31740474023801200fc047802d0092008c04580450099008e004861d004604ec0118045001200fc00b8721003e06fa022c0090f261c9a011c049001200fc047802d0f26008c1f987270099008e004803f011e012401688ff2232021400b8045003e1e4c0278509009a2a8401182231e4e538c45580fb0e0e1c6c32c94f700a210fc8838e570ace3ac2026c01f008a013404a88a90126197a027c0450012118c0ce4049801200fc047802d008a0f9c19980211246012402985750b12161c2c1804f00ae05ac40f40578002007c0288fbb1151014e004803f011e007c029918927e21a0c34784a326ed014e004803f003e013c79383bb001200fc04780450042248c1f38005103e020c04f404f832e0022024c009007e023c19983e7008a01cc3758a1d032a54bc8098455082211ec40280f9025e445c1a6403f807e4f3c022801f001200fc56a83f308c60c44015832f160100fe004802b007e007c02484f30bba2e7c8c4815a809b007c0784049801200ac0ae8074807f00240158811007d01163378008807f0674004c03f1ffe002201fc03f003e00249e78982807f00247ff803f008a007c2f285e30bb2005c034896f1d19011600493cf0d020164044803f0012007c022821910ca0c3c27e90a30e510116037815d003e178c6818b2b1d622bec01b816927a651fc0e380ef05a601da01fc0091ffe00fc004815d003e39f455b804d008a36f402480850ed2002414f8a070c5624143f88555038e01e2024c3f510562b6a022c03f00120c2c055403f8012278c00493cf00123ffc00f8dbd00fe011401f807e808b007c0048fff00d252e201fc01f00123ffc68f806f02ba007c0048fff1cfa041412283fb0ed2136c3c982b7043200fcb0088d501bd00fe037815d003e00247ff8e7d020a0adc0fb8219048a0fec3b4829f0f2619840ec89112452455c06f4009807e0124022800906b2247405140098092051c0ae800918d600fc3c9870505fe38da004c03f02ba00240164049807e05743c981b300a5002647f91190011011601d803f82ba007c01f8e7d237e36f40228d1f00921864292813a809300fc00f91bf1b7a057473e80451a3e0fec02c806f157601fc08285dd09e2398c27e8e792b2a091c23580010d0a4cc448b86b30d5e0192022c03f003e46fc6de815d1cfa01bc016804900fe13c4049804501760fd41998bc7074a3f0c4324049805a00fc00f91bf1b7a057473e806f0126042405d403f80ae012400f8097007e013c5b98b9902562e7a01fc01f009225bc01f4097826a012202bc049092e012405280571ff6025a02bc0a50092015c00f80a9184a1c147fd8d6a81530294037804902ba02a47fd88a8815300b44808869107e2424449808507dd029600f815d00ae)))) (q (q (ReplayFast.packedGroup 6 0xfe401c81050ee200ec00d8323247221aca7a85b5268607040ec82cd0e12023201dc78f023a0cac11d818d025a049427740398d1255f4218828329ea006a000c005000100d608e803502b201c201ac1510072057c038400187ee0d5c1f9801d02ba278c003800900363ffc00180a10e0201cc0a893cf007a009c2d5811d0526188401c800102be060491c878704320452004c9e3003a001c004802f8026015a004c01d02ba002403980138e023ffc0014009803a00bc2bc800902ba001c1ab841b0eea100c192803508fa1ebc317870700760a0cae5887f10ee23841b28679048a1aec37b8105121a004c9bd813b000500ee20187750f5e1c1c23e862f0c420c9437c86fb054e26ec3ab8751121a17ac00188750e020d9c1bd80a4806b1dd42018325122a245c43e82d910ee572c33c8365050655f437e8105121a1abc35e90e6805f007400380b701e21c0401f8003003600ec009881f00fe041410c95430aad002600e8009006a1c04001803b005d00d69e7809e8013002400d8035007f1c040728002806b02cc1cd800c80130c8c00480030e02028c1fc85d5014a012408284fd02dd002600683f300120fd41fc804101b600d44c984eb103e3f04064812905761c6c38e8822801315e4009800902090076002801b00b201844f1803f003a037c035401d807e001400d805900c2278c027801d01be02e200ec01d02dd016603089e3007e057403b8059000a016c03a4077809e057400e8e81010201dc2848104810300fc00e806113c6013c1de80f107f205bc05c40778ee2001400d806113c6013c01f80770f62002c48a407781be03aa030c04f003a023c12e8002809f3fec006403f807e04f41f9808f00061c0c027403f811e000c381803f009f0084029403f803a001c027816f0185007600e808f000600fc030870312de2b2a030c03f011e000c3818089003a00b42ea8084807f01dc9e783f3007e278c30f810f016205cc1a7830704523fe4030882303b900fe047803e80fb066436c80d8807f0fcc01f4077a79e007404783f3026200fe00680a10c3e043c0588173060e029c7fc849509b1007603b815d003a278c003803f00ea01bc02c800500b71b6400d403f811e000c00e83f3027a01dc0ae89e3000e03cc27e81050c7219ec002830f2716565400d87370f4202fc38390b5122a23d401f85790016013a01fc16100b628bc0be401d82ba01dc047800309fa041431c867b0b561c0c010808900a601e4085803f064a46fc0418095010a00744bd805a80ef46fc3c7808f00062d94381815d09fa041433d807d004201dc0448053022201e43b8808b00360c8c30f808111420254042801d023a05840b18125031902564b781128117023c001870307361a744ed407d800a0fcc0478b6501420c3c5d3822311421cdc0b386ef2a31017ea7a82a50b69012e119800280872c4c00640158116017c02593b10086007c00a8583074601f430d871510ba226c6934043a762017c0219189001e057433781dd01e6106c864407d80be4ec40bc405f80964ec44c9404b9eea4ec4015831101f9010e8d3804b2aae012c4c9804b0b06185449580430266017c7d395d10abe05b202fc5830096010c7ea8493000a1e3c8f0815702e1012e02f87a1097e017c30d804a80bf46844e78003001e04bc09f804b00be076c0a285428097017c07e403582ba00d438080030d06187c01081510f421a943518095112e4c5caa040358c3e1864010861d02a21e8402b80b70146027c03983f9000a006c1918035000603f41878989020a01263b8867b003900d6010861f00ae0fe40a8861d016e15e430c809f0f4200243a68104805f1c0438280031ffe0212010c00702ba008405a800f823e003a011c0a900960d0a007c109000e003c06b802e801f001c03b83e702ba01e401a80b50006003c1ab8333004601f49fc83b10e2a0fd40e7804907ba283c0c0948d01ed01f6003802f80ee057404e402380fa0262007c00f000e02140ae8079006a189c041803f0cca0a8a007c00700ee057406580b5010a01e401a86270f42020c1f380fd001e00fc980891911a2199c0ea800d09c60c0c0c180230e3a01f438a82c2801f001c03b815d016a03f4042807d27f21c5401588a5005e003c507802c8197001c0ae8077019a027600380b501f90266003814a80fb035c003815d004202d40018099000e057401080b5000605ec01a809d0196020c03c862700fa00fc3ba83fb064251fc34b801c80fb05740038021001a05bc03e81188197001c0ae8021016a047a04ec0070e06022204cc703010900d60aa80348043050c010403582ba054401a809d0196034c06a802102d604d423c4035821205440ae8099006a057c0b581630ac617b204cc3e705320f741ed87592c2d00d60a8809907ce03e406e8253006a0c0c00640dd82a20374978816a81bb079c06e80ff07ce04ac20288f2825710141ed409982a6056c0b1400781324f3c095815507ce001a095c3e70256001e14b800707b504ae0c0812b12d605fc04f8627000e059441c84211056041428787070c724d442fa417f8d4e046a095c6a7000625ac095417d82b211e20b5c15502a205aa0bdc005003505e604580fc82ef04cc01c40e7824201a602281330b45007e082801f0005019607380650c4601a200bc4ab002d05d6257801682df) (q (ReplayFast.packedGroup 5 0x2010c3b90001007e3ea8000803b0e4c000401b95de000200cc00107c23ac43ea87032306322200bcfcf0001003e15f8000801b0e9c000400ba7620002004d1a70001001e16a800080070f84000c0030002057404940038006002c00080fd00120032001c00f001605740018017000e0064380807307f2015a00cc017003600640ae80070016003c0018001002a1c04052807300ae027ca46820d030207540214019802e002c00080450036005479394e31f72057455088ab003203ec38d865880371f6c0058001230603f200bc00b01f9003e001801b029e002e0bd80210016003c0ae8001002e007438d8140802f00040158015001e00840ed80af0016005c0ae84a100ca14f442c87530756007c880402180160004015861b002a0fcc058802702e63fe4062853c8017057400193cf00161c0c03c400b8002002c0108015279e047c016802305ee1dcc1fc802b002e000c6b090ad020a007c383867b14aa1eba010c003279e003c381805280170004005886d00360084001400b8036000c00580218e06020a005c01b001e02ec0ae800b0292000200bc15d00360004007817b002e008401780350056002c060815d001e05ec00b8021005e00d400580010056005406f85090201002e00589150036000400a80f300fa0a7403a9259017100d60018701006a00bc00b801b001e05ec19f815d0002005401e4035802e000401a83f3003600bc231800d8892003201ac5090002000c00a810502ea04ea017c01710da0002010c003001e00bc2848001002a033c082817500560082017c15d001e006c05d8001002a01bc00b817b000601440818137005e045ca3f82190e0201b402b402f801e013400b8001089204e200bc0030e06005a014c7730f6218843178030802f006c007817b02ba000c00080150222020c029802d00f2005c04280550019008e1b980ad0c4218bc0c08030802f0c8c19f80670002165c1068207050e01740eb80ef122a21a443e8701107e497c58b8023008e041c0158127002e205c2eb40218e02015a00ec0150cb2058400c401b8cde000200cc04502ed004e2bb87730fd50006002801d000203f4009870502ba006c03c8683004206cc1e786a500a6020cabe89bb043203440824013803a000407e868302ba01cc0558005003600840d986a5021a028c10c805e800300740038001005d00260718f57023500064f18009003a00640008013014500661f9809b003200a454b84fb02a2048a000c009003a000440f80030e0205449e78027006a03a2000c001001200749e78039007603a201cc03900771c040254039823a4f3c10c829f02ba025c03980b3013e) (ReplayFast.packedGroup 4 0x6401480070032004400a865d094201a400b81210c3a011442e80c7003e579c002831d0092009c14187550ea2008400e8217116900a601580508023001c01d80112075006600f8015009201040a3805d0e75001e0038011802e0042003c01b002a00643fd80031d1a1c0c0038c6e8033006c3fd83710ff6030c01d8597067e53cc02b80310066013c0c28187003218bc014903d21e2245443480bd01ea011cac4828a809f407c58b862f0b6216cc43f916d1a7500ce30e87fb003e06040198121009e168a018c7fb006201a40c081210065015e00a84a10c420cfc02b87730f62245443480e701e9015e00b8be880a33dd402b870100a100ce81d8032809b1c1c026405f800a012e00b82f48037006c30e85a30ea6012a00dc61d0356006a00ec26f0039017613b801c804309d400e400d803a0034381805d00422cba02ec701003a0084006840f16d101560a8805480b7007c9c58b3a80af016c02b8d1880b746fc076400181c2000202cd1bf15a1015e8df814c80ab0ddc00040538f2e0002028d1bf096100468df8010809f4ba4000404da7460002025d19f000101268b7800080871f5c00040418efe000201fd1bf033100f68df806a807746fc20d4039a37e2e6201ad1bf172d00be8df8b9a805b46fc599402780021e5c043402390a6))) (q (ReplayFast.packedGroup 3 0x2fca003c0071c6500560038bc88027001c633400f800e39e2004c0230002005c01740018012003c38180170002001c00582ee801f002400a804b0032002433d804b002a0c8400b801d0aee175400780130036219c01a93a7279e00b2007c01f00a6057400b800f17d100760038009002a057400b804b179a001c01e867b009a05a400d821d0afa015459c401b809a527ca644019803e014c0ae801717b200fc0268169043a016a004c015003e000c00480170096014c003832102ba2f1c5f7803900b22f4c2ea886117c6222c4274015801a0024001801716e500460218053001d001e003801f0049001e0ae80090036) (q (ReplayFast.packedGroup 2 0x40038023001d001e19f80010e021c0c0118007081e004a006c01717c9001600280008013001400180230002002400b80148013057400b800117d6003400c804b0012000400d947f27a605a401b8a31038e155416980ef00c63c04048401b8096005c000821d1686005c00093cf02de2f9200cc0170002) (ReplayFast.packedGroup 0 0x1180050012004400680010baa008c005800500f5000602f8003067e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38310 : (runProg 6 (evenMask 217) (s38310,get4 s38310 0) p38310).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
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
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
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
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h44 h46 h54 h64 h78 h79 h84 h104 h108 h116 h117 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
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
  have good : Claims4 f s38310 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3359,Z7332,(R u1 Z4 1)⟩,⟨(R u1 Z828 1),Z4352,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1565,Z5202,Z1565,Z1565⟩,⟨Z2336,Z5670,Z2336,Z2336⟩⟩,⟨⟨(R u84 Z183 84),Z3595,Z7606,(R u84 Z183 84)⟩,⟨(R (R u84 Z1022 84) u116 116),Z4511,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1739,Z5291,Z1739,Z1739⟩,⟨(R u121 Z2535 121),Z5788,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R Z386 u104 104),Z3859,(R Z7830 u116 116),(R Z386 u104 104)⟩,⟨(R Z1206 u56 56),Z4655,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z1837,Z5441,Z1837,Z1837⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6820,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z599,Z4211,Z599,Z599⟩,⟨Z1381,(R Z4817 u12 12),Z1381,Z1381⟩,⟨(R u57 Z2102 57),Z5557,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3047 121),Z6973,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3428,Z7377,(R u65 Z24 65)⟩,⟨(R Z887 u20 20),Z4387,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1605 u79 79),Z5227,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2401,Z5696,Z2401,Z2401⟩⟩,⟨⟨(R Z269 u14 14),Z3649,Z7654,(R Z269 u14 14)⟩,⟨Z1077,Z4546,Z1077,Z1077⟩,⟨Z1760,Z5343,Z1760,Z1760⟩,⟨Z2596,Z5821,Z2596,Z2596⟩⟩,⟨⟨Z440,(R Z3984 u12 12),Z440,Z440⟩,⟨(R u57 Z1239 57),Z4704,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1919,Z5468,Z1919,Z1919⟩,⟨(R u120 Z2858 120),(R Z6864 u104 104),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u78 Z683 78),Z4236,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1426,(R Z4838 u12 12),Z1426,Z1426⟩,⟨(R Z2183 u108 108),Z5591,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z3202 126),Z7016,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3500,(R Z7474 u104 104),(R u1 Z40 1)⟩,⟨Z910,Z4431,Z910,Z910⟩,⟨Z1649,Z5249,Z1649,Z1649⟩,⟨Z2429,Z5723,Z2429,Z2429⟩⟩,⟨⟨(R u7 Z310 7),Z3737,(R Z7734 u28 28),(R u7 Z310 7)⟩,⟨(R Z1124 u118 118),Z4582,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1793,Z5372,Z1793,Z1793⟩,⟨Z2634,Z6030,Z2634,Z2634⟩⟩,⟨⟨(R u78 Z485 78),(R Z4010 u12 12),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1296,(R Z4778 u12 12),Z1296,Z1296⟩,⟨Z1977,Z5502,Z1977,Z1977⟩,⟨(R u57 Z2941 57),Z6893,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z707 7),Z4279,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1464,(R Z4859 u12 12),Z1464,Z1464⟩,⟨Z2232,Z5615,Z2232,Z2232⟩,⟨Z3257,(R Z7131 u28 28),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3548,(R Z7522 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z958,Z4470,Z958,Z958⟩,⟨(R u65 Z1692 65),Z5269,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u44 Z2461 44),Z5754,(R u44 Z2461 44),(R u44 Z2461 44)⟩⟩,⟨⟨(R u7 Z335 7),Z3799,Z7770,(R u7 Z335 7)⟩,⟨(R u71 Z1158 71),Z4615,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1821,Z5410,Z1821,Z1821⟩,⟨Z2668,Z6742,Z2668,Z2668⟩⟩,⟨⟨(R Z545 u79 79),(R Z4044 u12 12),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1361,(R Z4798 u12 12),Z1361,Z1361⟩,⟨(R u71 Z2022 71),Z5531,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6923,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u78 Z795 78),Z4323,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R u126 Z1530 126),(R Z4882 u12 12),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u44 Z2253 44),Z5645,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3317,(R Z7251 u28 28),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3382,Z7337,(R u1 Z12 1)⟩,⟨(R u65 Z845 65),Z4366,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1581,Z5209,Z1581,Z1581⟩,⟨(R Z2345 u125 125),Z5674,(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨(R u84 Z187 84),Z3613,Z7620,(R u84 Z187 84)⟩,⟨(R Z1046 u53 53),Z4519,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1744,Z5297,Z1744,Z1744⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5794,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u1 Z396 1),Z3864,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u120 Z1217 120),Z4668,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5447,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2842,(R Z6840 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R Z620 u14 14),Z4216,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1387,(R Z4821 u12 12),Z1387,Z1387⟩,⟨(R u121 Z2119 121),Z5566,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3057 121),(R Z6980 u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3445,Z7405,(R u65 Z28 65)⟩,⟨Z895,Z4399,Z895,Z895⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5234,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2407,Z5707,Z2407,Z2407⟩⟩,⟨⟨Z289,Z3675,Z7675,Z289⟩,⟨(R u54 Z1083 54),Z4552,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z1765,Z5352,Z1765,Z1765⟩,⟨(R (R Z2612 u116 116) u118 118),Z5827,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u78 Z467 78),(R Z3991 u12 12),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u57 Z1254 57),Z4731,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z1928,Z5475,Z1928,Z1928⟩,⟨(R u117 Z2863 117),Z6871,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u78 Z689 78),Z4252,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1430,(R Z4843 u12 12),Z1430,Z1430⟩,⟨(R Z2188 u108 108),Z5598,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3211,Z7024,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3506,Z7489,(R u1 Z44 1)⟩,⟨Z935,Z4439,Z935,Z935⟩,⟨Z1654,Z5253,Z1654,Z1654⟩,⟨Z2435,Z5730,Z2435,Z2435⟩⟩,⟨⟨(R u7 Z317 7),Z3750,(R (R Z7739 u28 28) u116 116),(R u7 Z317 7)⟩,⟨(R Z1128 u118 118),Z4587,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1799,Z5377,Z1799,Z1799⟩,⟨Z2652,Z6426,Z2652,Z2652⟩⟩,⟨⟨(R Z515 u12 12),(R Z4017 u12 12),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z4784 u12 12),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u7 Z1987 7),Z5511,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2949 121),Z6898,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z716 7),Z4288,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z4863 u12 12),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2236 u108 108),Z5619,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3261 u125 125),Z7176,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3564,(R Z7552 u104 104),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z999 84),Z4479,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u65 Z1700 65),Z5275,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2484,Z5760,Z2484,Z2484⟩⟩,⟨⟨(R u7 Z339 7),Z3822,(R Z7782 u104 104),(R u7 Z339 7)⟩,⟨(R u71 Z1167 71),Z4623,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1825,Z5420,Z1825,Z1825⟩,⟨(R (R Z2689 u20 20) u56 56),Z6761,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨Z577,Z4191,Z577,Z577⟩,⟨(R Z1366 u28 28),(R Z4802 u12 12),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2051 u56 56),Z5535,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u57 Z3019 57),Z6931,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u78 Z799 78),Z4330,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u126 Z1539 126),(R Z4888 u12 12),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2295,Z5654,Z2295,Z2295⟩,⟨Z3323,(R Z7267 u104 104),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3388,Z7342,(R u1 Z16 1)⟩,⟨(R u65 Z853 65),Z4374,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1590,Z5213,Z1590,Z1590⟩,⟨(R u126 Z2382 126),Z5680,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3618,Z7636,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u117 Z1053 117),Z4527,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1751,Z5306,Z1751,Z1751⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5800,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z421 65),Z3880,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1222,Z4674,Z1222,Z1222⟩,⟨(R Z1895 u53 53),Z5453,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R (R Z2849 u53 53) u56 56),(R (R Z6846 u28 28) u116 116),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u78 Z631 78),Z4223,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1391,(R Z4827 u12 12),Z1391,Z1391⟩,⟨(R u121 Z2126 121),Z5575,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3069,(R Z6992 u28 28),Z3069,Z3069⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3469,Z7438,(R u65 Z32 65)⟩,⟨(R u84 Z902 84),Z4414,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1635,Z5238,Z1635,Z1635⟩,⟨Z2415,Z5711,Z2415,Z2415⟩⟩,⟨⟨(R u78 Z293 78),Z3691,(R Z7691 u28 28),(R u78 Z293 78)⟩,⟨(R u54 Z1092 54),Z4562,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1776,Z5357,Z1776,Z1776⟩,⟨Z2619,Z5842,Z2619,Z2619⟩⟩,⟨⟨Z476,(R Z3998 u12 12),Z476,Z476⟩,⟨(R u121 Z1271 121),(R Z4770 u12 12),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z1946 u46 46),Z5481,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u120 Z2913 120),Z6885,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u78 Z695 78),Z4263,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u84 Z1435 84),(R Z4849 u12 12),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u44 Z2195 44),Z5602,(R u44 Z2195 44),(R u44 Z2195 44)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7047,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3522,(R Z7502 u28 28),(R u65 Z64 65)⟩,⟨(R Z942 u20 20),Z4451,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1658,Z5259,Z1658,Z1658⟩,⟨Z2444,Z5736,Z2444,Z2444⟩⟩,⟨⟨(R u71 Z322 71),Z3762,(R Z7751 u28 28),(R u71 Z322 71)⟩,⟨(R u7 Z1137 7),Z4594,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1813,Z5388,Z1813,Z1813⟩,⟨Z2658,(R (R Z6562 u28 28) u116 116),Z2658,Z2658⟩⟩,⟨⟨Z522,(R Z4023 u12 12),Z522,Z522⟩,⟨Z1337,(R Z4788 u12 12),Z1337,Z1337⟩,⟨(R u7 Z1995 7),Z5516,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2955 121),Z6908,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z723 7),Z4306,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1485,(R Z4869 u12 12),Z1485,Z1485⟩,⟨(R Z2240 u108 108),Z5626,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u126 Z3293 126),Z7203,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨Z141,Z3570,Z7567,Z141⟩,⟨(R u84 Z1007 84),Z4488,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1706,Z5279,Z1706,Z1706⟩,⟨(R Z2503 u108 108),Z5768,(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R u7 Z343 7),Z3830,(R Z7788 u104 104),(R u7 Z343 7)⟩,⟨(R u71 Z1174 71),Z4643,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u44 Z1829 44),Z5426,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u117 Z2758 117),Z6773,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z584,Z4199,Z584,Z584⟩,⟨Z1372,(R Z4806 u12 12),Z1372,Z1372⟩,⟨(R Z2055 u56 56),Z5542,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3029 57),Z6947,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z804,Z4339,Z804,Z804⟩,⟨(R u126 (R u78 Z1545 78) 126),(R Z4896 u12 12),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5658,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3333,(R Z7290 u116 116),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3417,(R Z7356 u28 28),(R u65 Z20 65)⟩,⟨Z864,Z4382,Z864,Z864⟩,⟨(R Z1600 u79 79),Z5222,(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z5687,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3635,(R Z7643 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u117 Z1064 117),Z4534,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1755,Z5333,Z1755,Z1755⟩,⟨Z2570,Z5806,Z2570,Z2570⟩⟩,⟨⟨(R u65 Z428 65),Z3885,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z4687,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u117 Z1903 117),Z5463,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 (R u117 Z2853 117) 120),Z6857,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨(R Z651 u79 79),Z4230,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u84 Z1422 84),(R Z4832 u12 12),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u44 Z2140 44),Z5586,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R Z3119 u116 116),Z7002,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3473,Z7455,(R u1 Z36 1)⟩,⟨(R u84 Z906 84),Z4420,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1640,Z5245,Z1640,Z1640⟩,⟨Z2423,Z5717,Z2423,Z2423⟩⟩,⟨⟨(R u7 Z305 7),Z3710,(R Z7718 u104 104),(R u7 Z305 7)⟩,⟨Z1107,Z4567,Z1107,Z1107⟩,⟨Z1788,Z5365,Z1788,Z1788⟩,⟨Z2623,Z5856,Z2623,Z2623⟩⟩,⟨⟨Z481,(R Z4002 u12 12),Z481,Z481⟩,⟨(R u121 Z1279 121),(R Z4774 u12 12),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z1973 u104 104) u118 118),Z5492,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),Z6889,(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩⟩,⟨⟨(R u78 Z701 78),Z4272,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u84 Z1440 84),(R Z4853 u12 12),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2207,Z5609,Z2207,Z2207⟩,⟨Z3245,Z7089,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3531,(R Z7510 u116 116),(R u65 Z68 65)⟩,⟨(R u84 Z947 84),Z4464,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u1 Z1672 1),Z5263,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2452 u79 79),Z5745,(R Z2452 u79 79),(R Z2452 u79 79)⟩⟩,⟨⟨(R u71 Z329 71),Z3784,(R (R Z7757 u28 28) u116 116),(R u71 Z329 71)⟩,⟨(R u7 Z1145 7),Z4599,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1817,Z5398,Z1817,Z1817⟩,⟨(R Z2662 u116 116),Z6719,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4031 u12 12),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1352,(R Z4792 u12 12),Z1352,Z1352⟩,⟨(R u71 Z2016 71),Z5523,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2962 121),Z6919,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z778,Z4315,Z778,Z778⟩,⟨(R Z1496 u125 125),(R Z4875 u12 12),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u44 Z2245 44),Z5636,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u126 Z3303 126),Z7224,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3579,(R Z7591 u28 28),(R (R Z165 u12 12) u20 20)⟩,⟨(R (R u84 Z1018 84) u116 116),Z4495,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1724,Z5285,Z1724,Z1724⟩,⟨Z2507,Z5774,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z363 71),Z3839,(R Z7801 u116 116),(R u71 Z363 71)⟩,⟨Z1196,Z4648,Z1196,Z1196⟩,⟨(R u44 Z1833 44),Z5433,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6806,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z595 u108 108),Z4205,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1376,(R Z4813 u12 12),Z1376,Z1376⟩,⟨(R u57 Z2089 57),Z5549,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3033 57),Z6965,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z817 1),Z4347,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1557,Z5197,Z1557,Z1557⟩,⟨(R Z2321 u61 61),Z5664,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3352,Z7309,Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3372,Z7334,(R u1 Z5 1)⟩,⟨(R u1 Z830 1),Z4362,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1566,Z5206,Z1566,Z1566⟩,⟨Z2339,Z5671,Z2339,Z2339⟩⟩,⟨⟨(R u84 Z184 84),Z3596,Z7609,(R u84 Z184 84)⟩,⟨Z1023,Z4515,Z1023,Z1023⟩,⟨Z1740,Z5292,Z1740,Z1740⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5789,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z387,Z3860,(R Z7834 u104 104),Z387⟩,⟨(R (R Z1207 u20 20) u56 56),Z4656,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u44 Z1838 44),Z5443,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6823,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z611,Z4212,Z611,Z611⟩,⟨Z1384,(R Z4818 u12 12),Z1384,Z1384⟩,⟨(R u121 Z2112 121),Z5560,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3048 121),Z6975,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3430,(R Z7383 u104 104),(R u65 Z25 65)⟩,⟨(R u84 Z891 84),Z4391,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1606,Z5228,Z1606,Z1606⟩,⟨Z2402,Z5697,Z2402,Z2402⟩⟩,⟨⟨Z286,Z3651,Z7661,Z286⟩,⟨Z1079,Z4547,Z1079,Z1079⟩,⟨Z1761,Z5344,Z1761,Z1761⟩,⟨(R (R Z2607 u116 116) u118 118),Z5822,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨Z450,(R Z3986 u12 12),Z450,Z450⟩,⟨(R u57 Z1242 57),Z4707,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1924,Z5471,Z1924,Z1924⟩,⟨(R u120 Z2859 120),Z6866,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u78 Z684 78),Z4247,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1427,(R Z4839 u12 12),Z1427,Z1427⟩,⟨(R Z2185 u108 108),Z5592,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 Z3203 126),Z7019,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3501,Z7476,(R u1 Z41 1)⟩,⟨Z915,Z4432,Z915,Z915⟩,⟨Z1650,Z5250,Z1650,Z1650⟩,⟨Z2430,Z5724,Z2430,Z2430⟩⟩,⟨⟨(R u7 Z314 7),Z3738,(R Z7735 u28 28),(R u7 Z314 7)⟩,⟨(R Z1125 u118 118),Z4583,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1794,Z5373,Z1794,Z1794⟩,⟨Z2635,Z6146,Z2635,Z2635⟩⟩,⟨⟨Z490,(R Z4011 u12 12),Z490,Z490⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z4779 u12 12),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u7 Z1981 7),Z5508,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2946 57),Z6894,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z710 7),Z4283,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z4860 u12 12),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2233,Z5616,Z2233,Z2233⟩,⟨(R Z3258 u125 125),Z7139,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3550,(R Z7524 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z969,Z4474,Z969,Z969⟩,⟨(R u65 Z1694 65),Z5270,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2463,Z5755,Z2463,Z2463⟩⟩,⟨⟨(R u7 Z336 7),Z3800,Z7776,(R u7 Z336 7)⟩,⟨(R u71 Z1161 71),Z4618,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1822,Z5411,Z1822,Z1822⟩,⟨Z2669,Z6756,Z2669,Z2669⟩⟩,⟨⟨Z573,(R Z4046 u12 12),Z573,Z573⟩,⟨(R Z1362 u28 28),(R Z4799 u12 12),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u71 Z2023 71),Z5532,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6925,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u78 Z796 78),Z4326,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R u126 Z1533 126),(R Z4883 u12 12),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u44 Z2254 44),Z5646,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3318,(R Z7254 u28 28),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3384,(R Z7338 u104 104),(R u1 Z13 1)⟩,⟨(R u65 Z847 65),Z4367,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1583,Z5210,Z1583,Z1583⟩,⟨(R Z2346 u125 125),Z5675,(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨Z189,Z3614,(R Z7621 u116 116),Z189⟩,⟨(R Z1047 u53 53),Z4520,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1746,Z5301,Z1746,Z1746⟩,⟨(R u121 Z2547 121),Z5795,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u1 Z398 1),Z3866,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1219 84),Z4670,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),Z5448,(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨Z2843,(R Z6841 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R Z621 u14 14),Z4219,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1388,(R Z4824 u12 12),Z1388,Z1388⟩,⟨(R u121 Z2121 121),Z5567,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3058 121),Z6981,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3446,Z7417,(R u65 Z29 65)⟩,⟨Z897,Z4400,Z897,Z897⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5235,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2409,Z5708,Z2409,Z2409⟩⟩,⟨⟨(R u78 Z290 78),Z3683,(R Z7676 u116 116),(R u78 Z290 78)⟩,⟨(R u54 Z1086 54),Z4554,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z1770,Z5353,Z1770,Z1770⟩,⟨Z2613,Z5837,Z2613,Z2613⟩⟩,⟨⟨Z470,(R Z3992 u12 12),Z470,Z470⟩,⟨(R u121 Z1265 121),Z4732,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1931,Z5476,Z1931,Z1931⟩,⟨(R u117 Z2864 117),Z6873,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u78 Z690 78),Z4255,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u84 Z1431 84),(R Z4844 u12 12),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2189,Z5599,Z2189,Z2189⟩,⟨Z3231,(R Z7025 u116 116),Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3517,(R Z7491 u28 28),(R u1 Z45 1)⟩,⟨(R Z938 u20 20),Z4443,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1655,Z5256,Z1655,Z1655⟩,⟨Z2438,Z5731,Z2438,Z2438⟩⟩,⟨⟨(R u71 Z318 71),Z3754,(R (R Z7743 u28 28) u104 104),(R u71 Z318 71)⟩,⟨Z1129,Z4590,Z1129,Z1129⟩,⟨Z1803,Z5380,Z1803,Z1803⟩,⟨Z2655,Z6470,Z2655,Z2655⟩⟩,⟨⟨(R Z517 u12 12),(R Z4019 u12 12),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1328,(R Z4785 u12 12),Z1328,Z1328⟩,⟨(R u7 Z1990 7),Z5512,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2951 121),(R Z6899 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z719 7),Z4290,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1475,(R Z4866 u12 12),Z1475,Z1475⟩,⟨(R Z2237 u108 108),Z5620,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3263 u125 125),Z7182,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3566,Z7554,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1001 84),Z4480,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u65 Z1701 65),Z5276,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2490,Z5761,Z2490,Z2490⟩⟩,⟨⟨(R u7 Z340 7),Z3823,Z7784,(R u7 Z340 7)⟩,⟨(R u71 Z1169 71),Z4624,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u44 Z1826 44),Z5421,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R (R Z2691 u20 20) u56 56),Z6766,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨Z578,Z4192,Z578,Z578⟩,⟨Z1368,(R Z4803 u12 12),Z1368,Z1368⟩,⟨Z2052,Z5536,Z2052,Z2052⟩,⟨(R u57 Z3020 57),Z6934,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u78 Z800 78),Z4331,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u126 Z1541 126),(R Z4889 u12 12),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2308,Z5655,Z2308,Z2308⟩,⟨Z3325,Z7275,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3390,Z7347,(R u1 Z17 1)⟩,⟨(R u65 Z854 65),Z4375,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1592,Z5215,Z1592,Z1592⟩,⟨(R u126 (R u78 Z2384 78) 126),Z5681,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3619,Z7637,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1054,Z4530,Z1054,Z1054⟩,⟨Z1752,Z5312,Z1752,Z1752⟩,⟨Z2560,Z5801,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z422 65),Z3881,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u120 Z1223 120),Z4675,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z1897 u53 53),Z5454,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R Z2850 u56 56),Z6848,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u78 Z632 78),Z4225,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1392,(R Z4828 u12 12),Z1392,Z1392⟩,⟨(R u121 Z2128 121),Z5576,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3071,(R Z6993 u28 28),Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3470,(R Z7444 u28 28),(R u65 Z33 65)⟩,⟨(R u84 Z903 84),Z4415,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1637,Z5239,Z1637,Z1637⟩,⟨Z2417,Z5712,Z2417,Z2417⟩⟩,⟨⟨Z296,Z3694,Z7699,Z296⟩,⟨(R Z1097 u30 30),Z4563,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1777,Z5361,Z1777,Z1777⟩,⟨Z2620,Z5846,Z2620,Z2620⟩⟩,⟨⟨(R u78 Z477 78),(R Z3999 u12 12),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u121 Z1274 121),(R Z4771 u12 12),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1955,Z5482,Z1955,Z1955⟩,⟨(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),Z6886,(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u78 Z696 78),Z4266,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u84 Z1437 84),(R Z4850 u12 12),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u44 Z2196 44),Z5606,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7056,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3524,Z7503,(R u65 Z65 65)⟩,⟨Z943,Z4452,Z943,Z943⟩,⟨Z1659,Z5260,Z1659,Z1659⟩,⟨(R Z2449 u79 79),Z5737,(R Z2449 u79 79),(R Z2449 u79 79)⟩⟩,⟨⟨(R u71 Z325 71),Z3763,(R (R Z7752 u28 28) u116 116),(R u71 Z325 71)⟩,⟨(R u7 Z1139 7),Z4595,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1814,Z5391,Z1814,Z1814⟩,⟨Z2659,(R Z6654 u104 104),Z2659,Z2659⟩⟩,⟨⟨Z523,(R Z4025 u12 12),Z523,Z523⟩,⟨Z1339,(R Z4789 u12 12),Z1339,Z1339⟩,⟨(R u7 Z1996 7),Z5519,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2956 121),Z6911,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z725 7),Z4307,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1487,(R Z4870 u12 12),Z1487,Z1487⟩,⟨Z2241,Z5630,Z2241,Z2241⟩,⟨(R u126 Z3294 126),(R Z7205 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3572,Z7572,(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z1008 84),Z4490,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1712,Z5280,Z1712,Z1712⟩,⟨(R Z2504 u104 104),Z5769,(R Z2504 u104 104),(R Z2504 u104 104)⟩⟩,⟨⟨(R u7 Z344 7),Z3833,(R (R Z7789 u104 104) u116 116),(R u7 Z344 7)⟩,⟨(R u71 Z1175 71),Z4644,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1830,Z5429,Z1830,Z1830⟩,⟨(R u117 Z2761 117),Z6787,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z586,Z4200,Z586,Z586⟩,⟨Z1373,(R Z4807 u12 12),Z1373,Z1373⟩,⟨(R Z2056 u56 56),Z5543,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z3030 57),Z6950,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z809 u79 79),Z4343,(R Z809 u79 79),(R Z809 u79 79)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z4897 u12 12),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5661,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3339,Z7295,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3422,(R (R Z7357 u28 28) u104 104),(R u65 Z21 65)⟩,⟨Z873,Z4383,Z873,Z873⟩,⟨(R Z1602 u79 79),Z5223,(R Z1602 u79 79),(R Z1602 u79 79)⟩,⟨(R u126 Z2391 126),Z5688,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3642,(R Z7646 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u117 Z1067 117),Z4535,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1756,Z5338,Z1756,Z1756⟩,⟨(R u54 Z2573 54),Z5810,(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R u65 Z430 65),Z3886,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u120 (R u84 Z1227 84) 120),Z4688,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u117 Z1905 117),Z5464,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u120 (R u117 Z2854 117) 120),(R Z6858 u104 104),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u78 Z679 78),Z4231,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1423,(R Z4833 u12 12),Z1423,Z1423⟩,⟨(R u44 Z2151 44),Z5587,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z3120 u108 108),Z7003,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3489,(R Z7456 u104 104),(R u1 Z37 1)⟩,⟨Z907,Z4422,Z907,Z907⟩,⟨Z1641,Z5246,Z1641,Z1641⟩,⟨Z2426,Z5718,Z2426,Z2426⟩⟩,⟨⟨(R u7 Z306 7),Z3713,Z7720,(R u7 Z306 7)⟩,⟨Z1108,Z4568,Z1108,Z1108⟩,⟨Z1789,Z5366,Z1789,Z1789⟩,⟨Z2626,Z5862,Z2626,Z2626⟩⟩,⟨⟨Z482,(R Z4003 u12 12),Z482,Z482⟩,⟨(R u121 Z1280 121),(R Z4775 u12 12),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z1974 u104 104) u118 118),Z5493,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),Z6890,(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u78 Z702 78),Z4274,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1443,(R Z4854 u12 12),Z1443,Z1443⟩,⟨Z2226,Z5610,Z2226,Z2226⟩,⟨Z3246,Z7101,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3545,Z7511,(R u65 Z69 65)⟩,⟨(R u84 Z948 84),Z4466,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u1 Z1674 1),Z5266,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2453 u79 79),Z5746,(R Z2453 u79 79),(R Z2453 u79 79)⟩⟩,⟨⟨(R u71 Z332 71),Z3787,(R Z7758 u28 28),(R u71 Z332 71)⟩,⟨(R u7 Z1146 7),Z4602,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1818,Z5401,Z1818,Z1818⟩,⟨(R Z2663 u116 116),(R Z6721 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4032 u12 12),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1355,(R Z4793 u12 12),Z1355,Z1355⟩,⟨(R u71 Z2018 71),Z5525,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2963 121),Z6920,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z779 u12 12) u14 14),Z4316,(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨(R Z1497 u125 125),(R Z4876 u12 12),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u44 Z2247 44),Z5637,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z7227,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3589,(R Z7594 u28 28),(R (R Z166 u12 12) u20 20)⟩,⟨(R (R u84 Z1019 84) u116 116),Z4506,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1726,Z5286,Z1726,Z1726⟩,⟨(R u57 Z2509 57),Z5777,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z365 71),Z3841,(R (R Z7810 u104 104) u116 116),(R u71 Z365 71)⟩,⟨(R Z1203 u20 20),Z4649,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1834,Z5436,Z1834,Z1834⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6809,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z596 u108 108),Z4206,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1377,(R Z4814 u12 12),Z1377,Z1377⟩,⟨(R u57 Z2091 57),Z5552,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3034 57),Z6968,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z823 1),Z4348,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1560,Z5198,Z1560,Z1560⟩,⟨Z2330,Z5665,Z2330,Z2330⟩,⟨Z3353,Z7314,Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3373,Z7335,(R u1 Z6 1)⟩,⟨(R u65 Z840 65),Z4363,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1574,Z5207,Z1574,Z1574⟩,⟨(R Z2342 u125 125),Z5672,(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨Z185,Z3608,Z7615,Z185⟩,⟨Z1028,Z4516,Z1028,Z1028⟩,⟨Z1741,Z5293,Z1741,Z1741⟩,⟨(R u121 Z2541 121),Z5790,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u1 Z389 1),Z3861,(R (R Z7835 u104 104) u116 116),(R u1 Z389 1)⟩,⟨(R u120 Z1212 120),Z4666,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z1848,Z5444,Z1848,Z1848⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6833,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z615,Z4213,Z615,Z615⟩,⟨Z1385,(R Z4819 u12 12),Z1385,Z1385⟩,⟨(R u121 Z2115 121),Z5561,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3055 121),Z6976,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3441,Z7385,(R u65 Z26 65)⟩,⟨(R u84 Z892 84),Z4394,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1614,Z5229,Z1614,Z1614⟩,⟨Z2403,Z5700,Z2403,Z2403⟩⟩,⟨⟨(R u78 Z287 78),Z3663,Z7667,(R u78 Z287 78)⟩,⟨(R u54 Z1080 54),Z4548,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1762,Z5345,Z1762,Z1762⟩,⟨(R (R Z2608 u116 116) u118 118),Z5823,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R (R Z461 u12 12) u14 14),(R Z3988 u12 12),(R (R Z461 u12 12) u14 14),(R (R Z461 u12 12) u14 14)⟩,⟨(R u57 Z1248 57),Z4708,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1925,Z5472,Z1925,Z1925⟩,⟨(R u120 Z2860 120),(R Z6867 u116 116),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u78 Z686 78),Z4248,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u84 Z1428 84),(R Z4840 u12 12),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2186 u108 108),Z5596,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 Z3209 126),Z7021,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3503,Z7478,(R u1 Z42 1)⟩,⟨Z917,Z4434,Z917,Z917⟩,⟨Z1651,Z5251,Z1651,Z1651⟩,⟨Z2432,Z5725,Z2432,Z2432⟩⟩,⟨⟨(R u7 Z315 7),Z3739,(R (R Z7736 u28 28) u104 104),(R u7 Z315 7)⟩,⟨(R Z1126 u118 118),Z4584,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1796,Z5375,Z1796,Z1796⟩,⟨Z2637,Z6270,Z2637,Z2637⟩⟩,⟨⟨Z493,(R Z4014 u12 12),Z493,Z493⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z4782 u12 12),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u7 Z1984 7),Z5509,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2947 57),Z6895,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z713 7),Z4285,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z4861 u12 12),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2234,Z5617,Z2234,Z2234⟩,⟨(R Z3259 u125 125),(R Z7158 u104 104),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3551,(R Z7525 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z997 84),Z4477,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u65 Z1695 65),Z5271,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u44 Z2472 44),Z5756,(R u44 Z2472 44),(R u44 Z2472 44)⟩⟩,⟨⟨(R u7 Z337 7),Z3818,Z7779,(R u7 Z337 7)⟩,⟨(R u71 Z1163 71),Z4619,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u44 Z1823 44),Z5417,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2674,Z6758,Z2674,Z2674⟩⟩,⟨⟨Z574,(R Z4047 u12 12),Z574,Z574⟩,⟨(R Z1363 u28 28),(R Z4800 u12 12),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2032,Z5533,Z2032,Z2032⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6926,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u78 Z797 78),Z4327,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u126 Z1535 126),(R Z4884 u12 12),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u44 Z2256 44),Z5652,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3321,(R (R Z7255 u28 28) u116 116),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3385,Z7340,(R u1 Z14 1)⟩,⟨(R u65 Z849 65),Z4371,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1584,Z5211,Z1584,Z1584⟩,⟨(R u126 Z2377 126),Z5678,(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨Z194,Z3615,Z7622,Z194⟩,⟨(R Z1049 u53 53),Z4523,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1749,Z5302,Z1749,Z1749⟩,⟨(R u121 Z2548 121),Z5796,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u65 Z415 65),Z3868,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1220 84),Z4671,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),Z5449,(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨(R (R Z2847 u53 53) u56 56),(R Z6842 u28 28),(R (R Z2847 u53 53) u56 56),(R (R Z2847 u53 53) u56 56)⟩⟩,⟨⟨(R Z623 u14 14),Z4220,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1389,(R Z4825 u12 12),Z1389,Z1389⟩,⟨(R u121 Z2123 121),Z5570,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3059 121),Z6983,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3447,(R Z7424 u28 28),(R u65 Z30 65)⟩,⟨Z899,Z4403,Z899,Z899⟩,⟨Z1633,Z5236,Z1633,Z1633⟩,⟨Z2411,Z5709,Z2411,Z2411⟩⟩,⟨⟨(R u78 Z291 78),Z3689,Z7677,(R u78 Z291 78)⟩,⟨Z1088,Z4559,Z1088,Z1088⟩,⟨Z1771,Z5354,Z1771,Z1771⟩,⟨Z2616,Z5838,Z2616,Z2616⟩⟩,⟨⟨(R u78 Z472 78),(R Z3995 u12 12),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u121 Z1268 121),(R Z4768 u12 12),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u54 Z1934 54),Z5479,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u117 Z2865 117),(R (R Z6876 u104 104) u116 116),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u78 Z692 78),Z4259,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1432,(R Z4847 u12 12),Z1432,Z1432⟩,⟨(R u44 Z2193 44),Z5600,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7026,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3519,Z7495,(R u65 Z62 65)⟩,⟨(R Z940 u20 20),Z4444,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1656,Z5257,Z1656,Z1656⟩,⟨Z2439,Z5732,Z2439,Z2439⟩⟩,⟨⟨(R u71 Z319 71),Z3756,(R (R Z7746 u28 28) u116 116),(R u71 Z319 71)⟩,⟨(R u7 Z1132 7),Z4591,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1805,Z5383,Z1805,Z1805⟩,⟨Z2656,(R Z6534 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R Z518 u12 12),(R Z4020 u12 12),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1331,(R Z4786 u12 12),Z1331,Z1331⟩,⟨(R u7 Z1992 7),Z5514,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2952 121),Z6900,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z720 7),Z4291,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1481,(R Z4867 u12 12),Z1481,Z1481⟩,⟨(R Z2238 u108 108),Z5623,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u126 Z3291 126),Z7196,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3568,(R Z7555 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1002 84),Z4482,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u65 Z1703 65),Z5277,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2501 u104 104) u108 108),Z5762,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩⟩,⟨⟨(R u7 Z341 7),Z3824,(R Z7785 u116 116),(R u7 Z341 7)⟩,⟨(R u71 Z1171 71),Z4627,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u44 Z1827 44),Z5424,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R (R Z2692 u20 20) u56 56),(R Z6769 u28 28),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨Z580,Z4195,Z580,Z580⟩,⟨Z1369,(R Z4804 u12 12),Z1369,Z1369⟩,⟨(R Z2053 u56 56),Z5540,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3021 57),(R Z6936 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z802,Z4332,Z802,Z802⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z4892 u12 12),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2310,Z5656,Z2310,Z2310⟩,⟨Z3326,(R Z7278 u104 104),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3413,(R Z7353 u28 28),(R u1 Z18 1)⟩,⟨(R u65 Z856 65),Z4379,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1594,Z5220,Z1594,Z1594⟩,⟨(R u126 Z2386 126),Z5685,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3620,(R Z7641 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u117 Z1056 117),Z4531,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1753,Z5320,Z1753,Z1753⟩,⟨Z2564,Z5802,Z2564,Z2564⟩⟩,⟨⟨(R u65 Z424 65),Z3882,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u120 Z1224 120),Z4685,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z1899,Z5457,Z1899,Z1899⟩,⟨(R Z2851 u53 53),Z6850,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u78 Z635 78),Z4227,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1393,(R Z4830 u12 12),Z1393,Z1393⟩,⟨Z2131,Z5579,Z2131,Z2131⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6995 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3471,(R Z7447 u28 28),(R u65 Z34 65)⟩,⟨(R u84 Z904 84),Z4416,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1638,Z5240,Z1638,Z1638⟩,⟨Z2418,Z5715,Z2418,Z2418⟩⟩,⟨⟨(R u7 Z302 7),Z3696,Z7706,(R u7 Z302 7)⟩,⟨Z1103,Z4564,Z1103,Z1103⟩,⟨Z1782,Z5363,Z1782,Z1782⟩,⟨Z2621,Z5852,Z2621,Z2621⟩⟩,⟨⟨(R u78 Z478 78),(R Z4000 u12 12),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u121 Z1276 121),(R Z4772 u12 12),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1957,Z5488,Z1957,Z1957⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z6887,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u78 Z699 78),Z4270,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u84 Z1438 84),(R Z4851 u12 12),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u44 Z2198 44),Z5607,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3243,Z7062,Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3525,Z7505,(R u65 Z66 65)⟩,⟨(R u84 Z944 84),Z4462,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u1 Z1663 1),Z5261,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2450 u79 79),Z5741,(R Z2450 u79 79),(R Z2450 u79 79)⟩⟩,⟨⟨(R u71 Z326 71),Z3769,(R (R Z7754 u28 28) u104 104),(R u71 Z326 71)⟩,⟨(R u7 Z1141 7),Z4596,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1815,Z5395,Z1815,Z1815⟩,⟨(R Z2660 u116 116),(R Z6666 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z529,(R Z4027 u12 12),Z529,Z529⟩,⟨Z1340,(R Z4790 u12 12),Z1340,Z1340⟩,⟨(R u7 Z1997 7),Z5521,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2957 121),Z6916,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z758,Z4308,Z758,Z758⟩,⟨Z1490,(R Z4871 u12 12),Z1490,Z1490⟩,⟨(R u44 Z2243 44),Z5632,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7209,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3574,Z7582,(R Z163 u12 12)⟩,⟨(R u84 Z1010 84),Z4492,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1717,Z5283,Z1717,Z1717⟩,⟨(R (R Z2505 u104 104) u108 108),Z5772,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩⟩,⟨⟨(R u71 Z361 71),Z3835,(R Z7798 u104 104),(R u71 Z361 71)⟩,⟨Z1177,Z4646,Z1177,Z1177⟩,⟨Z1831,Z5431,Z1831,Z1831⟩,⟨(R u117 Z2764 117),(R Z6788 u104 104),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z589,Z4203,Z589,Z589⟩,⟨Z1374,(R Z4811 u12 12),Z1374,Z1374⟩,⟨Z2083,Z5544,Z2083,Z2083⟩,⟨(R u57 Z3031 57),Z6953,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z811,Z4344,Z811,Z811⟩,⟨Z1553,(R Z4903 u12 12),Z1553,Z1553⟩,⟨(R (R Z2319 u46 46) u61 61),Z5662,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3341,Z7301,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3425,Z7364,(R u65 Z22 65)⟩,⟨Z882,Z4384,Z882,Z882⟩,⟨(R Z1603 u79 79),Z5224,(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z5691,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3645,(R (R Z7647 u28 28) u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1070,Z4536,Z1070,Z1070⟩,⟨Z1757,Z5341,Z1757,Z1757⟩,⟨Z2576,Z5816,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z431 65),Z3955,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u120 Z1228 120),Z4691,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u117 Z1911 117),Z5466,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u120 (R u117 Z2855 117) 120),(R Z6861 u116 116),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u78 Z680 78),Z4232,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1424,(R Z4836 u12 12),Z1424,Z1424⟩,⟨(R (R Z2161 u46 46) u58 58),Z5588,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z3123 u108 108) u116 116),Z7006,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3491,Z7458,(R u1 Z38 1)⟩,⟨Z908,Z4427,Z908,Z908⟩,⟨Z1642,Z5247,Z1642,Z1642⟩,⟨Z2427,Z5719,Z2427,Z2427⟩⟩,⟨⟨(R u7 Z308 7),Z3733,(R Z7721 u116 116),(R u7 Z308 7)⟩,⟨Z1114,Z4571,Z1114,Z1114⟩,⟨Z1790,Z5367,Z1790,Z1790⟩,⟨Z2629,Z5868,Z2629,Z2629⟩⟩,⟨⟨(R u78 Z483 78),(R Z4004 u12 12),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1282,(R Z4776 u12 12),Z1282,Z1282⟩,⟨(R Z1975 u118 118),Z5497,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z2939 57),(R Z6891 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u78 Z703 78),Z4275,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1447,(R Z4857 u12 12),Z1447,Z1447⟩,⟨Z2228,Z5611,Z2228,Z2228⟩,⟨Z3254,Z7112,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3546,Z7513,(R u65 Z70 65)⟩,⟨(R u84 Z950 84),Z4467,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1680,Z5267,Z1680,Z1680⟩,⟨Z2454,Z5752,Z2454,Z2454⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z3789,(R (R (R Z7761 u28 28) u104 104) u116 116),(R (R u71 Z333 71) u79 79)⟩,⟨(R u7 Z1148 7),Z4603,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1819,Z5402,Z1819,Z1819⟩,⟨(R Z2664 u116 116),Z6722,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z543,(R Z4042 u12 12),Z543,Z543⟩,⟨Z1358,(R Z4794 u12 12),Z1358,Z1358⟩,⟨(R u71 Z2019 71),Z5526,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6921,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R (R Z780 u12 12) u14 14),Z4319,(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨(R Z1498 u125 125),(R Z4877 u12 12),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u44 Z2248 44),Z5641,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7232,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3591,(R (R Z7595 u28 28) u116 116),(R u84 Z179 84)⟩,⟨(R (R u84 Z1020 84) u116 116),Z4508,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1729,Z5287,Z1729,Z1729⟩,⟨(R u57 Z2521 57),Z5778,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 Z366 71),Z3854,(R Z7815 u116 116),(R u71 Z366 71)⟩,⟨(R (R Z1204 u20 20) u56 56),Z4651,(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R u44 Z1835 44),Z5437,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6812,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z597 u108 108),Z4207,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1378,(R Z4815 u12 12),Z1378,Z1378⟩,⟨(R u57 Z2095 57),Z5553,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3045 121),Z6971,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u1 Z825 1),Z4350,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1562,Z5200,Z1562,Z1562⟩,⟨Z2332,Z5666,Z2332,Z2332⟩,⟨Z3355,Z7320,Z3355,Z3355⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3378,Z7336,(R u1 Z7 1)⟩,⟨(R u65 Z843 65),Z4364,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1580,Z5208,Z1580,Z1580⟩,⟨(R Z2344 u125 125),Z5673,(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨(R u84 Z186 84),Z3611,(R Z7618 u104 104),(R u84 Z186 84)⟩,⟨Z1044,Z4518,Z1044,Z1044⟩,⟨Z1743,Z5296,Z1743,Z1743⟩,⟨(R u121 Z2542 121),Z5791,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u1 Z392 1),Z3862,(R (R Z7846 u104 104) u116 116),(R u1 Z392 1)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z4667,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),Z5445,(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨Z2825,(R Z6839 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z618,Z4215,Z618,Z618⟩,⟨Z1386,(R Z4820 u12 12),Z1386,Z1386⟩,⟨(R u121 Z2117 121),Z5564,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3056 121),Z6979,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3443,(R Z7386 u116 116),(R u65 Z27 65)⟩,⟨(R u84 Z894 84),Z4396,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5233,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2404,Z5701,Z2404,Z2404⟩⟩,⟨⟨(R u78 Z288 78),Z3670,(R Z7673 u104 104),(R u78 Z288 78)⟩,⟨Z1082,Z4551,Z1082,Z1082⟩,⟨Z1763,Z5350,Z1763,Z1763⟩,⟨(R Z2611 u118 118),Z5826,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R Z3990 u12 12),(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨(R u57 Z1253 57),Z4730,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u54 Z1927 54),Z5474,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u117 Z2862 117),(R Z6869 u104 104),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u78 Z687 78),Z4251,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u84 Z1429 84),(R Z4842 u12 12),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2187,Z5597,Z2187,Z2187⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z7022 u104 104),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3505,(R (R Z7481 u104 104) u116 116),(R u1 Z43 1)⟩,⟨Z932,Z4435,Z932,Z932⟩,⟨Z1653,Z5252,Z1653,Z1653⟩,⟨Z2433,Z5726,Z2433,Z2433⟩⟩,⟨⟨(R u7 Z316 7),Z3741,(R Z7738 u28 28),(R u7 Z316 7)⟩,⟨(R Z1127 u118 118),Z4586,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1797,Z5376,Z1797,Z1797⟩,⟨Z2651,Z6326,Z2651,Z2651⟩⟩,⟨⟨(R Z514 u12 12),(R Z4016 u12 12),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z4783 u12 12),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u7 Z1986 7),Z5510,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6896 u104 104),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z714 7),Z4287,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z4862 u12 12),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2235,Z5618,Z2235,Z2235⟩,⟨(R Z3260 u125 125),(R Z7161 u116 116),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3563,Z7533,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z998 84),Z4478,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u65 Z1698 65),Z5272,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2478 u46 46) u64 64),Z5759,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z3821,(R Z7780 u116 116),(R u7 Z338 7)⟩,⟨(R u71 Z1165 71),Z4620,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1824,Z5419,Z1824,Z1824⟩,⟨Z2680,(R Z6759 u104 104),Z2680,Z2680⟩⟩,⟨⟨Z575,(R Z4048 u12 12),Z575,Z575⟩,⟨(R Z1364 u28 28),(R Z4801 u12 12),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2041,Z5534,Z2041,Z2041⟩,⟨Z3018,Z6929,Z3018,Z3018⟩⟩,⟨⟨(R u78 Z798 78),Z4328,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u126 (R u78 Z1536 78) 126),(R Z4887 u12 12),(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R u44 Z2259 44),Z5653,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3322,Z7259,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3386,(R Z7341 u116 116),(R u1 Z15 1)⟩,⟨(R u65 Z851 65),Z4372,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1588,Z5212,Z1588,Z1588⟩,⟨(R u126 Z2380 126),Z5679,(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3616,Z7634,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1051,Z4525,Z1051,Z1051⟩,⟨Z1750,Z5305,Z1750,Z1750⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5797,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z418 65),Z3875,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z4672,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z1871,Z5452,Z1871,Z1871⟩,⟨(R (R Z2848 u53 53) u56 56),(R (R Z6843 u28 28) u104 104),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨Z625,Z4221,Z625,Z625⟩,⟨Z1390,(R Z4826 u12 12),Z1390,Z1390⟩,⟨(R u121 Z2125 121),Z5571,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3060 121),Z6986,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3449,Z7428,(R u65 Z31 65)⟩,⟨(R u84 Z901 84),Z4404,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1634,Z5237,Z1634,Z1634⟩,⟨Z2413,Z5710,Z2413,Z2413⟩⟩,⟨⟨Z292,Z3690,(R Z7688 u28 28),Z292⟩,⟨(R u54 Z1089 54),Z4561,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1773,Z5356,Z1773,Z1773⟩,⟨Z2617,Z5841,Z2617,Z2617⟩⟩,⟨⟨(R u78 Z473 78),(R Z3996 u12 12),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u121 Z1270 121),(R Z4769 u12 12),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1937,Z5480,Z1937,Z1937⟩,⟨(R u117 Z2866 117),Z6884,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u78 Z693 78),Z4260,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u84 Z1434 84),(R Z4848 u12 12),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u44 Z2194 44),Z5601,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7035,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3521,Z7501,(R u65 Z63 65)⟩,⟨(R Z941 u20 20),Z4447,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1657,Z5258,Z1657,Z1657⟩,⟨Z2441,Z5733,Z2441,Z2441⟩⟩,⟨⟨(R u71 Z321 71),Z3757,(R Z7748 u28 28),(R u71 Z321 71)⟩,⟨(R u7 Z1135 7),Z4593,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1808,Z5385,Z1808,Z1808⟩,⟨Z2657,(R Z6546 u28 28),Z2657,Z2657⟩⟩,⟨⟨Z519,(R Z4022 u12 12),Z519,Z519⟩,⟨Z1336,(R Z4787 u12 12),Z1336,Z1336⟩,⟨(R u7 Z1993 7),Z5515,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2953 121),Z6905,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z722 7),Z4295,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1484,(R Z4868 u12 12),Z1484,Z1484⟩,⟨(R Z2239 u108 108),Z5624,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z7199,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3569,Z7556,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1004 84),Z4486,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u65 Z1704 65),Z5278,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2502 u104 104) u108 108),Z5767,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩⟩,⟨⟨(R u7 Z342 7),Z3825,Z7786,(R u7 Z342 7)⟩,⟨(R u71 Z1172 71),Z4631,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1828,Z5425,Z1828,Z1828⟩,⟨(R u117 Z2757 117),Z6770,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z583,Z4196,Z583,Z583⟩,⟨Z1370,(R Z4805 u12 12),Z1370,Z1370⟩,⟨(R Z2054 u56 56),Z5541,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z3022 57),Z6940,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z803,Z4334,Z803,Z803⟩,⟨(R u126 Z1544 126),(R Z4893 u12 12),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2313,Z5657,Z2313,Z2313⟩,⟨Z3328,(R Z7281 u116 116),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3415,(R Z7355 u28 28),(R u65 Z19 65)⟩,⟨Z859,Z4380,Z859,Z859⟩,⟨Z1597,Z5221,Z1597,Z1597⟩,⟨(R u126 Z2388 126),Z5686,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3627,Z7642,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u117 Z1058 117),Z4532,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1754,Z5329,Z1754,Z1754⟩,⟨(R u54 Z2567 54),Z5805,(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨(R u65 Z427 65),Z3883,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1225 84),Z4686,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u117 Z1900 117),Z5462,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 (R u117 Z2852 117) 120),Z6856,(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨Z644,Z4228,Z644,Z644⟩,⟨Z1421,(R Z4831 u12 12),Z1421,Z1421⟩,⟨Z2136,Z5580,Z2136,Z2136⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z6998 u28 28),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩⟩,⟨⟨⟨Z35,Z3472,(R (R Z7451 u28 28) u116 116),Z35⟩,⟨(R u84 Z905 84),Z4419,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1639,Z5241,Z1639,Z1639⟩,⟨Z2420,Z5716,Z2420,Z2420⟩⟩,⟨⟨(R u7 Z304 7),Z3708,Z7712,(R u7 Z304 7)⟩,⟨Z1105,Z4565,Z1105,Z1105⟩,⟨Z1787,Z5364,Z1787,Z1787⟩,⟨Z2622,Z5855,Z2622,Z2622⟩⟩,⟨⟨(R u78 Z479 78),(R Z4001 u12 12),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u121 Z1277 121),(R Z4773 u12 12),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5489,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),Z6888,(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u78 Z700 78),Z4271,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1439,(R Z4852 u12 12),Z1439,Z1439⟩,⟨Z2204,Z5608,Z2204,Z2204⟩,⟨Z3244,Z7076,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3528,Z7506,(R u65 Z67 65)⟩,⟨(R u84 Z945 84),Z4463,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u1 Z1666 1),Z5262,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2451 u79 79),Z5742,(R Z2451 u79 79),(R Z2451 u79 79)⟩⟩,⟨⟨(R u71 Z328 71),Z3776,(R Z7756 u28 28),(R u71 Z328 71)⟩,⟨(R u7 Z1143 7),Z4598,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1816,Z5397,Z1816,Z1816⟩,⟨(R Z2661 u116 116),Z6713,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z535,(R Z4028 u12 12),Z535,Z535⟩,⟨Z1341,(R Z4791 u12 12),Z1341,Z1341⟩,⟨Z1998,Z5522,Z1998,Z1998⟩,⟨(R u121 Z2961 121),Z6918,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z768,Z4311,Z768,Z768⟩,⟨(R Z1495 u125 125),(R Z4874 u12 12),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u44 Z2244 44),Z5633,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u126 Z3302 126),Z7221,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3575,(R Z7588 u28 28),(R Z164 u20 20)⟩,⟨(R u84 Z1013 84),Z4494,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1723,Z5284,Z1723,Z1723⟩,⟨(R (R Z2506 u104 104) u108 108),Z5773,(R (R Z2506 u104 104) u108 108),(R (R Z2506 u104 104) u108 108)⟩⟩,⟨⟨(R u71 Z362 71),Z3837,Z7800,(R u71 Z362 71)⟩,⟨Z1182,Z4647,Z1182,Z1182⟩,⟨(R u44 Z1832 44),Z5432,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6794,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z594 u108 108),Z4204,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1375,(R Z4812 u12 12),Z1375,Z1375⟩,⟨(R u57 Z2086 57),Z5545,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3032 57),Z6959,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4346,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1554,Z5196,Z1554,Z1554⟩,⟨(R (R Z2320 u46 46) u61 61),Z5663,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3351,Z7308,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3427,Z7367,(R u65 Z23 65)⟩,⟨Z884,Z4386,Z884,Z884⟩,⟨(R Z1604 u79 79),Z5225,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z5692,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩⟩,⟨⟨(R Z268 u14 14),Z3647,(R Z7649 u28 28),(R Z268 u14 14)⟩,⟨Z1076,Z4545,Z1076,Z1076⟩,⟨Z1758,Z5342,Z1758,Z1758⟩,⟨(R Z2584 u58 58),Z5817,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨Z436,(R Z3983 u12 12),Z436,Z436⟩,⟨Z1235,Z4703,Z1235,Z1235⟩,⟨(R u117 Z1914 117),Z5467,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 Z2856 120),Z6863,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u78 Z681 78),Z4235,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u84 Z1425 84),(R Z4837 u12 12),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2180,Z5589,Z2180,Z2180⟩,⟨(R u126 Z3200 126),Z7010,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3498,Z7468,(R u1 Z39 1)⟩,⟨Z909,Z4430,Z909,Z909⟩,⟨Z1643,Z5248,Z1643,Z1643⟩,⟨Z2428,Z5720,Z2428,Z2428⟩⟩,⟨⟨(R u7 Z309 7),Z3735,Z7722,(R u7 Z309 7)⟩,⟨Z1116,Z4572,Z1116,Z1116⟩,⟨Z1791,Z5371,Z1791,Z1791⟩,⟨Z2632,Z6006,Z2632,Z2632⟩⟩,⟨⟨(R u78 Z484 78),(R Z4007 u12 12),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1288,(R Z4777 u12 12),Z1288,Z1288⟩,⟨(R (R Z1976 u104 104) u118 118),Z5498,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u57 Z2940 57),Z6892,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u78 Z704 78),Z4276,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1461,(R Z4858 u12 12),Z1461,Z1461⟩,⟨Z2230,Z5612,Z2230,Z2230⟩,⟨Z3255,Z7122,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3547,Z7516,(R u65 Z71 65)⟩,⟨(R u84 Z952 84),Z4469,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u65 Z1689 65),Z5268,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u44 Z2459 44),Z5753,(R u44 Z2459 44),(R u44 Z2459 44)⟩⟩,⟨⟨Z334,Z3795,(R (R Z7766 u28 28) u116 116),Z334⟩,⟨(R u7 Z1149 7),Z4614,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u44 Z1820 44),Z5406,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2665,Z6725,Z2665,Z2665⟩⟩,⟨⟨(R Z544 u79 79),(R Z4043 u12 12),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1359,(R Z4797 u12 12),Z1359,Z1359⟩,⟨(R u71 Z2021 71),Z5530,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6922 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z783 u12 12),Z4322,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1499 u125 125),(R Z4878 u12 12),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u44 Z2250 44),Z5642,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u126 Z3306 126),Z7242,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨Z182,Z3593,Z7599,Z182⟩,⟨(R (R u84 Z1021 84) u116 116),Z4510,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1735,Z5290,Z1735,Z1735⟩,⟨(R Z2530 u53 53),Z5782,(R Z2530 u53 53),(R Z2530 u53 53)⟩⟩,⟨⟨(R u71 Z368 71),Z3858,(R (R Z7825 u104 104) u116 116),(R u71 Z368 71)⟩,⟨(R (R Z1205 u20 20) u56 56),Z4652,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u44 Z1836 44),Z5438,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6818,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R Z598 u108 108),Z4210,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1379,(R Z4816 u12 12),Z1379,Z1379⟩,⟨(R u57 Z2100 57),Z5554,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3046 121),(R Z6972 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z827 1),Z4351,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1564,Z5201,Z1564,Z1564⟩,⟨Z2334,Z5667,Z2334,Z2334⟩,⟨Z3357,Z7326,Z3357,Z3357⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38310 ok38310)
