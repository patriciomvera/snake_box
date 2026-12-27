import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s24582 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8855301930079440338968) (lf 155653) (lf 155653)) (node (lf 7449468971) (lf 117656200593466) (lf 7449468971) (lf 7449468971)) (node (lf 745501) (lf 1103503964831989786) (lf 745501) (lf 745501)) (node (lf 3227943) (lf 114355115524144) (lf 3227943) (lf 3227943))) (node (node (lf 702640716170477700) (lf 1035913684658733084) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12953559213) (lf 1053952271081635912) (lf 12953559213) (lf 12953559213)) (node (lf 16175128805) (lf 16845045808) (lf 16175128805) (lf 16175128805)) (lf 3457381)) (node (node (lf 810731505810817156) (lf 1080958477025542188) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 40136939708425) (lf 136355146301546) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175194321) (lf 84668301131784) (lf 16175194321) (lf 16175194321)) (lf 94566456066055)) (node (node (lf 12953297041) (lf 8855301946572114755638) (lf 12953297041) (lf 12953297041)) (node (lf 123709085524113) (lf 1103463281961631756) (lf 123709085524113) (lf 123709085524113)) (node (lf 1720444884563640382) (lf 936825694213242892) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 14362001415))) (node (node (node (lf 1335431) (lf 1026904286380720152) (lf 1335431) (lf 1335431)) (node (lf 11216124835161333678096) (lf 1117024657037197370) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 123710025195727) (lf 138002265882660) (lf 123710025195727) (lf 123710025195727)) (node (lf 3473717) (lf 1071964470836396100) (lf 3473717) (lf 3473717))) (node (node (lf 1695889) (lf 94563100737580) (lf 1695889) (lf 1695889)) (node (lf 96111964126363120197550110) (lf 15033172044) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1974473) (lf 134703328313412) (lf 1974473) (lf 1974473)) (lf 3457393)) (node (node (lf 963853893275631750) (lf 7379562419573154644020) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 58829979639883) (lf 8855491117547673960538) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023603) (lf 5906153480) (lf 2023603) (lf 2023603)) (lf 1053942377423388726)) (node (node (lf 124256760709283) (lf 128655075131446) (lf 124256760709283) (lf 124256760709283)) (node (lf 14698569923) (lf 1130534357749841932) (lf 14698569923) (lf 14698569923)) (node (lf 3260675) (lf 7674728321559367811092) (lf 3260675) (lf 3260675)) (lf 1106046))) (node (node (node (lf 4630683653) (lf 900805692213379100) (lf 4630683653) (lf 4630683653)) (node (lf 169328347856916) (lf 1080969471202000960) (lf 169328347856916) (lf 169328347856916)) (node (lf 140752589668560) (lf 134703730999334) (lf 140752589668560) (lf 140752589668560)) (lf 3547567)) (node (node (lf 1712273) (lf 9150485875051465343020) (lf 1712273) (lf 1712273)) (node (lf 5033730115) (lf 131949851967564) (lf 5033730115) (lf 5033730115)) (node (lf 15906726061) (lf 1130517869235929162) (lf 15906726061) (lf 15906726061)) (lf 3359103)) (node (node (lf 50031738724379) (lf 128654940913716) (lf 50031738724379) (lf 50031738724379)) (node (lf 5167996997) (lf 9150666053121420951658) (lf 5167996997) (lf 5167996997)) (node (lf 8523800663) (lf 666609716570521612) (lf 8523800663) (lf 8523800663)) (lf 136348770959418)) (node (node (lf 32438747504683) (lf 9150666024534118629430) (lf 32438747504683) (lf 32438747504683)) (node (lf 135254360342678) (lf 1103512760522489876) (lf 135254360342678) (lf 135254360342678)) (node (lf 3326217) (lf 7231889373497756303386) (lf 3326217) (lf 3326217)) (lf 1080990363466727526))) (node (node (node (lf 9740205143287027277830) (lf 1116978477548535836) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 16711688375) (lf 8634103152771341254720) (lf 16711688375) (lf 16711688375)) (node (lf 1876069) (lf 1130517867088445482) (lf 1876069) (lf 1876069)) (lf 3342675)) (node (node (lf 14161240211) (lf 9150548925446248644652) (lf 14161240211) (lf 14161240211)) (node (lf 125357748953282) (lf 125359358771296) (lf 125357748953282) (lf 125357748953282)) (node (lf 132507192058031) (lf 76970511663112) (lf 132507192058031) (lf 132507192058031)) (lf 83571944439832)) (node (node (lf 10537361557) (lf 1008906378532044854) (lf 10537361557) (lf 10537361557)) (node (lf 14966989007) (lf 16844718088) (lf 14966989007) (lf 14966989007)) (node (lf 2040055) (lf 76971719835660) (lf 2040055) (lf 2040055)) (lf 963880280480464968)) (node (node (lf 24741897609229) (lf 622650) (lf 24741897609229) (lf 24741897609229)) (node (lf 1794139) (lf 1130525562327777302) (lf 1794139) (lf 1794139)) (node (lf 3277079) (lf 1071961172301299750) (lf 3277079) (lf 3277079)) (lf 774702707247513624)))) (node (node (node (node (lf 286731) (lf 1080947480969445400) (lf 286731) (lf 286731)) (node (lf 12819226795) (lf 1053962166686400570) (lf 12819226795) (lf 12819226795)) (node (lf 1826911) (lf 16844636196) (lf 1826911) (lf 1826911)) (node (lf 3162411) (lf 882809986475393086) (lf 3162411) (lf 3162411))) (node (node (lf 253969) (lf 8633886968994110799916) (lf 253969) (lf 253969)) (node (lf 12684992669) (lf 123158724870216) (lf 12684992669) (lf 12684992669)) (node (lf 16175128777) (lf 138004682096688) (lf 16175128777) (lf 16175128777)) (lf 3424615)) (node (node (lf 47830433718291) (lf 100067638165556) (lf 47830433718291) (lf 47830433718291)) (node (lf 48933703852101) (lf 16644030584) (lf 48933703852101) (lf 48933703852101)) (node (lf 974947) (lf 122052099227656) (lf 974947) (lf 974947)) (lf 12080021515)) (node (node (lf 15100747921) (lf 109963377180726) (lf 15100747921) (lf 15100747921)) (node (lf 1080978823360086160) (lf 134699569938444) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 17249018081) (lf 675621312663830548) (lf 17249018081) (lf 17249018081)) (lf 15033171975))) (node (node (node (lf 1597587) (lf 810733699934355484) (lf 1597587) (lf 1597587)) (node (lf 3959857203) (lf 109964048269376) (lf 3959857203) (lf 3959857203)) (node (lf 123160269373646) (lf 134705073340452) (lf 123160269373646) (lf 123160269373646)) (node (lf 3522871) (lf 999913472794493008) (lf 3522871) (lf 3522871))) (node (node (lf 1695879) (lf 1053936877918699564) (lf 1695879) (lf 1695879)) (node (lf 105565935550638) (lf 16107044940) (lf 105565935550638) (lf 105565935550638)) (node (lf 61030076604459) (lf 1130525565414785092) (lf 61030076604459) (lf 61030076604459)) (lf 3391859)) (node (node (lf 1253401) (lf 900818886621462580) (lf 1253401) (lf 1253401)) (node (lf 99740291233317385788735498) (lf 1117012562812010586) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1859795) (lf 122052099637256) (lf 1859795) (lf 1859795)) (lf 5100748811)) (node (node (lf 10773132750418740527108) (lf 963870384271835190) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 52232775720983) (lf 134700106825748) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326211) (lf 936830092259754004) (lf 3326211) (lf 3326211)) (lf 1026938369496236043))) (node (node (node (lf 13221666949) (lf 1008892084880883740) (lf 13221666949) (lf 13221666949)) (node (lf 1499191) (lf 119859653066816) (lf 1499191) (lf 1499191)) (node (lf 6778806339) (lf 16442392614) (lf 6778806339) (lf 6778806339)) (lf 3211591)) (node (node (lf 5570207763) (lf 1008900880974053420) (lf 5570207763) (lf 5570207763)) (node (lf 5570650179) (lf 126458199326806) (lf 5570650179) (lf 5570650179)) (node (lf 1080994218402152620) (lf 1130534361910591562) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3473791)) (node (node (lf 85232590957989897477251082) (lf 9150566944242804670516) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1695823) (lf 137998104625160) (lf 1695823) (lf 1695823)) (node (lf 7986667575) (lf 6272568601973985820684) (lf 7986667575) (lf 7986667575)) (lf 12885426187)) (node (node (lf 90068884478223274941366282) (lf 12885426234) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 66526963769431) (lf 137998775926806) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162383) (lf 765696604954247194) (lf 3162383) (lf 3162383)) (lf 1117021359777448042))) (node (node (node (lf 614411) (lf 123155772080156) (lf 614411) (lf 614411)) (node (lf 1581237) (lf 8855473088855513284672) (lf 1581237) (lf 1581237)) (node (lf 195719848296484) (lf 1103512761998884906) (lf 195719848296484) (lf 195719848296484)) (lf 3227993)) (node (node (lf 29138736029715) (lf 8486484153190006341676) (lf 29138736029715) (lf 29138736029715)) (node (lf 125357547602052) (lf 136354475212896) (lf 125357547602052) (lf 125357547602052)) (node (lf 1080995317913796782) (lf 882786895388639240) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 10470088732)) (node (node (lf 10537312397) (lf 1080963973643714614) (lf 10537312397) (lf 10537312397)) (node (lf 16040845519) (lf 16442245128) (lf 16040845519) (lf 16040845519)) (node (lf 2105595) (lf 765688908372852748) (lf 2105595) (lf 2105595)) (lf 1053952273028038728)) (node (node (lf 129754989961386) (lf 8456339514) (lf 129754989961386) (lf 129754989961386)) (node (lf 6107586587) (lf 137999044345882) (lf 6107586587) (lf 6107586587)) (node (lf 3162395) (lf 5906153510) (lf 3162395) (lf 3162395)) (lf 7084369463003828371480)))) (node (node (node (node (lf 548899) (lf 125354526933016) (lf 548899) (lf 548899)) (node (lf 62126769446959) (lf 1053967664244621370) (lf 62126769446959) (lf 62126769446959)) (node (lf 69825364451415) (lf 16844718116) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309867) (lf 1071961172301365310) (lf 3309867) (lf 3309867))) (node (node (lf 647179) (lf 7379517379178834346028) (lf 647179) (lf 647179)) (node (lf 69823350956091) (lf 131954818023496) (lf 69823350956091) (lf 69823350956091)) (node (lf 1892553) (lf 138001460543550) (lf 1892553) (lf 1892553)) (lf 3441003)) (node (node (lf 47832447049751) (lf 864790088797077556) (lf 47832447049751) (lf 47832447049751)) (node (lf 12101460473106039095364) (lf 9150639020528540401750) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 679987) (lf 104458302767112) (lf 679987) (lf 679987)) (lf 864791188308672519)) (node (node (lf 123158188458128) (lf 1026920777310109750) (lf 123158188458128) (lf 123158188458128)) (node (lf 1728595) (lf 1130496974353940492) (lf 1728595) (lf 1728595)) (node (lf 17248821441) (lf 81369766330388) (lf 17248821441) (lf 17248821441)) (lf 15301640203))) (node (node (node (lf 872488965) (lf 810733703289798684) (lf 872488965) (lf 872488965)) (node (lf 12148170915) (lf 8855337980866691924032) (lf 12148170915) (lf 12148170915)) (node (lf 6510338137) (lf 134701583253542) (lf 6510338137) (lf 6510338137)) (lf 3522875)) (node (node (lf 1140957193) (lf 105564659515436) (lf 1140957193) (lf 1140957193)) (node (lf 21475369022) (lf 1117010363385823308) (lf 21475369022) (lf 21475369022)) (node (lf 131407411962059) (lf 138002265882694) (lf 131407411962059) (lf 131407411962059)) (lf 3424633)) (node (node (lf 48929945329673) (lf 12080218164) (lf 48929945329673) (lf 48929945329673)) (node (lf 981897982089117834) (lf 9150666049822886068324) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2040053) (lf 666609713215078412) (lf 2040053) (lf 2040053)) (lf 117653516009483)) (node (node (lf 56628540137507) (lf 981884782781349942) (lf 56628540137507) (lf 56628540137507)) (node (lf 65427317907527) (lf 137998641790996) (lf 65427317907527) (lf 65427317907527)) (node (lf 3514795) (lf 82469278056470) (lf 3514795) (lf 3514795)) (lf 1080981565829988363))) (node (node (node (lf 319495) (lf 8043645193033766928412) (lf 319495) (lf 319495)) (node (lf 11437512784544503578662) (lf 128655746220096) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6913024035) (lf 134706147213350) (lf 6913024035) (lf 6913024035)) (lf 3342663)) (node (node (lf 3422773267) (lf 125355869110316) (lf 3422773267) (lf 3422773267)) (node (lf 15235375299) (lf 14362329174) (lf 15235375299) (lf 15235375299)) (node (lf 62129856929871) (lf 1130534362313244752) (lf 62129856929871) (lf 62129856929871)) (lf 900803497418096664)) (node (node (lf 119857237680266) (lf 1053941277307781172) (lf 119857237680266) (lf 119857237680266)) (node (lf 7449747535) (lf 137998775795720) (lf 7449747535) (lf 7449747535)) (node (lf 16577781943) (lf 693631310979350540) (lf 16577781943) (lf 16577781943)) (lf 1053947875249963072)) (node (node (lf 129204227498147) (lf 1035933474257109050) (lf 129204227498147) (lf 129204227498147)) (node (lf 66526426882073) (lf 1130507970141470742) (lf 66526426882073) (lf 66526426882073)) (node (lf 3293455) (lf 93464394285092) (lf 3293455) (lf 3293455)) (lf 1117024658043895920))) (node (node (node (lf 1663115) (lf 131951865233436) (lf 1663115) (lf 1663115)) (node (lf 2040001) (lf 9150639008433912496192) (lf 2040001) (lf 2040001)) (node (lf 61029808365607) (lf 134703328297008) (lf 61029808365607) (lf 61029808365607)) (lf 3318163)) (node (node (lf 29138736029701) (lf 9150593961442522431532) (lf 29138736029701) (lf 29138736029701)) (node (lf 98530627489893313900199942) (lf 131956697071716) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1076488969238724782) (lf 1071938082556772360) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 1116978478823964700)) (node (node (lf 2080595991) (lf 864791189114060854) (lf 2080595991) (lf 2080595991)) (node (lf 62127843418185) (lf 134704133701640) (lf 62127843418185) (lf 62127843418185)) (node (lf 2105581) (lf 76971719917580) (lf 2105581) (lf 2105581)) (lf 622599)) (node (node (lf 129754989961356) (lf 15301640250) (lf 129754989961356) (lf 129754989961356)) (node (lf 122610245001371) (lf 134700509560858) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293467) (lf 93464394334250) (lf 3293467) (lf 3293467)) (lf 10201022488)))) (node (node (node (node (lf 1204357) (lf 136349643374616) (lf 1204357) (lf 1204357)) (node (lf 62126769446929) (lf 1117019159478976570) (lf 62126769446929) (lf 62126769446929)) (node (lf 105784551419033653416149022) (lf 138001863180324) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309873) (lf 999906875724578884) (lf 3309873) (lf 3309873))) (node (node (lf 647215) (lf 9150404810258172526636) (lf 647215) (lf 647215)) (node (lf 69823216705591) (lf 981894678385999944) (lf 69823216705591) (lf 69823216705591)) (node (lf 2040037) (lf 1103503967247908926) (lf 2040037) (lf 2040037)) (lf 3309935)) (node (node (lf 84023517546408279781031942) (lf 1035926877187293236) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 50033081294923) (lf 8855464095949909688410) (lf 50033081294923) (lf 50033081294923)) (node (lf 2007251) (lf 107756837699592) (lf 2007251) (lf 2007251)) (lf 12214919222)) (node (node (lf 2886000675) (lf 119858981978166) (lf 2886000675) (lf 2886000675)) (node (lf 12470404365078690807826) (lf 1130507969470382092) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 3195139) (lf 81368558469140) (lf 3195139) (lf 3195139)) (lf 16107044875))) (node (node (node (lf 1409392645) (lf 819740899189112860) (lf 1409392645) (lf 1409392645)) (node (lf 819754100241744018) (lf 963875879145537600) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 141302345490641) (lf 138001460477990) (lf 141302345490641) (lf 141302345490641)) (lf 3408193)) (node (node (lf 5435957257) (lf 864785694911365164) (lf 5435957257) (lf 5435957257)) (node (lf 1581245) (lf 1053965465221333068) (lf 1581245) (lf 1581245)) (node (lf 9224444023324234498218) (lf 134705073340486) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3539321)) (node (node (lf 1253527) (lf 119858847760436) (lf 1253527) (lf 1253527)) (node (lf 8634058124478159274122) (lf 9150639029324633423974) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8121147495) (lf 7231790286609372577804) (lf 8121147495) (lf 8121147495)) (lf 128651921014842)) (node (node (lf 10847144912192639614982) (lf 9150620988537844842550) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 135804653068439) (lf 1130514567077117972) (lf 135804653068439) (lf 135804653068439)) (node (lf 3211529) (lf 936831191234428950) (lf 3211529) (lf 3211529)) (lf 1035951068658057312))) (node (node (node (lf 9739988966106397196292) (lf 8043681221830785957916) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 135802505322647) (lf 963875881829974080) (lf 135802505322647) (lf 135802505322647)) (node (lf 15369789603) (lf 1130507971483648042) (lf 15369789603) (lf 15369789603)) (lf 3342667)) (node (node (lf 14161191059) (lf 136350985551916) (lf 14161191059) (lf 14161191059)) (node (lf 55530505183301) (lf 128657491050586) (lf 55530505183301) (lf 55530505183301)) (node (lf 69826438291535) (lf 138004682096728) (lf 69826438291535) (lf 69826438291535)) (lf 963853892201398296)) (node (node (lf 15944730714125) (lf 100060658876470) (lf 15944730714125) (lf 15944730714125)) (node (lf 6375989319) (lf 16441982984) (lf 6375989319) (lf 6375989319)) (node (lf 206716307161176) (lf 693631314334793740) (lf 206716307161176) (lf 206716307161176)) (lf 109960223096904)) (node (node (lf 1053937981793255562) (lf 105561572507706) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 66526426767385) (lf 1130514567211335702) (lf 66526426767385) (lf 66526426767385)) (node (lf 3277077) (lf 5906153508) (lf 3277077) (lf 3277077)) (lf 774702703892070424))) (node (node (node (lf 81000834017446539126980612) (lf 8412724189696705167388) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1414164371814629418) (lf 1116998269160849472) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 65427854647335) (lf 138002265882672) (lf 65427854647335) (lf 65427854647335)) (lf 3539297)) (node (node (lf 99516339626117) (lf 1035922480751755308) (lf 99516339626117) (lf 99516339626117)) (node (lf 98531217821735768159698950) (lf 131956831289446) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 202317723713584) (lf 82469277843464) (lf 202317723713584) (lf 202317723713584)) (lf 963864887317676076)) (node (node (lf 6375596055) (lf 8265006136212335362102) (lf 6375596055) (lf 6375596055)) (node (lf 101553901350691461298454544) (lf 134705073340424) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1941693) (lf 7674755338759085572108) (lf 1941693) (lf 1941693)) (lf 123151745384459)) (node (node (lf 4228259887) (lf 16643981370) (lf 4228259887) (lf 4228259887)) (node (lf 1126021967331803290) (lf 137999044624410) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3260709) (lf 107758045659184) (lf 3260709) (lf 3260709)) (lf 864774696439644184))))) (node (node (node (node (node (lf 286725) (lf 864774699795087384) (lf 286725) (lf 286725)) (node (lf 4228243495) (lf 1008926169741606970) (lf 4228243495) (lf 4228243495)) (node (lf 794701) (lf 1130525562596212762) (lf 794701) (lf 794701)) (node (lf 3260711) (lf 122052099637296) (lf 3260711) (lf 3260711))) (node (node (lf 774698310208405636) (lf 1116978477951549468) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12953559197) (lf 109959619117128) (lf 12953559197) (lf 12953559197)) (node (lf 16711999717) (lf 134705073340464) (lf 16711999717) (lf 16711999717)) (lf 3539301)) (node (node (lf 810733705035423876) (lf 1116987274044571692) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 48933703852103) (lf 15704506474) (lf 48933703852103) (lf 48933703852103)) (node (lf 16175177937) (lf 5905874952) (lf 16175177937) (lf 16175177937)) (lf 98965106819124)) (node (node (lf 15100780689) (lf 9150449851752004452406) (lf 15100780689) (lf 15100780689)) (node (lf 132506252353681) (lf 1130484879725854732) (lf 132506252353681) (lf 132506252353681)) (node (lf 1720444884563509310) (lf 1071933684510818316) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 14362402902))) (node (node (node (lf 1597575) (lf 94568469331996) (lf 1597575) (lf 1597575)) (node (lf 11216124835161333661712) (lf 131949851967546) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 123710025162959) (lf 134704133701668) (lf 123710025162959) (lf 123710025162959)) (node (lf 3522869) (lf 114355115524166) (lf 3522869) (lf 3522869))) (node (node (lf 1433739) (lf 11543199788) (lf 1433739) (lf 1433739)) (node (lf 105565935550638) (lf 15301640268) (lf 105565935550638) (lf 105565935550638)) (node (lf 2040009) (lf 1103496271069052996) (lf 2040009) (lf 2040009)) (lf 3482023)) (node (node (lf 7896026202252887867526) (lf 105565196386356) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 58829979607107) (lf 1053962168028708954) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056419) (lf 122052099489800) (lf 2056419) (lf 2056419)) (lf 1053942375476805643)) (node (node (lf 55528894275619) (lf 131953610063926) (lf 55528894275619) (lf 55528894275619)) (node (lf 14698569875) (lf 1130485979774369812) (lf 14698569875) (lf 14698569875)) (node (lf 3285391) (lf 882786896731209748) (lf 3285391) (lf 3285391)) (lf 1032203))) (node (node (node (lf 4630814725) (lf 85767007715356) (lf 4630814725) (lf 4630814725)) (node (lf 12148170901) (lf 1116998268757835840) (lf 12148170901) (lf 12148170901)) (node (lf 1859683) (lf 138002265882662) (lf 1859683) (lf 1859683)) (lf 3178821)) (node (node (lf 1204243) (lf 900814491930394668) (lf 1204243) (lf 1204243)) (node (lf 5570601027) (lf 119861129461846) (lf 5570601027) (lf 5570601027)) (node (lf 16175177957) (lf 138002265997386) (lf 16175177957) (lf 16175177957)) (lf 3383707)) (node (node (lf 50031738740763) (lf 131953475846196) (lf 50031738740763) (lf 50031738740763)) (node (lf 5436448837) (lf 1117021358905032810) (lf 5436448837) (lf 5436448837)) (node (lf 8523800631) (lf 8191020978444014092300) (lf 8523800631) (lf 8523800631)) (lf 105558217064459)) (node (node (lf 58827831877675) (lf 1080963974583681078) (lf 58827831877675) (lf 58827831877675)) (node (lf 135254830145686) (lf 1130534358286712852) (lf 135254830145686) (lf 135254830145686)) (node (lf 3178765) (lf 765696603746287642) (lf 3178765) (lf 3178765)) (lf 1117019160485757030))) (node (node (node (lf 106507) (lf 85770363306012) (lf 106507) (lf 106507)) (node (lf 1499289) (lf 8855464081656258527296) (lf 1499289) (lf 1499289)) (node (lf 55531981545509) (lf 138000118513706) (lf 55531981545509) (lf 55531981545509)) (lf 3359063)) (node (node (lf 7748434236364146507923) (lf 963864886713696300) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 109964384813188) (lf 126458870415456) (lf 109964384813188) (lf 109964384813188)) (node (lf 131407411994831) (lf 76971719622664) (lf 131407411994831) (lf 131407411994831)) (lf 810733703893778460)) (node (node (lf 10537361549) (lf 1026920777309962294) (lf 10537361549) (lf 10537361549)) (node (lf 16040730831) (lf 134702925594632) (lf 16040730831) (lf 16040730831)) (node (lf 2105593) (lf 999876089398738956) (lf 2105593) (lf 2105593)) (lf 1008916276754251848)) (node (node (lf 26941055082509) (lf 123151745384506) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376087627) (lf 1103512760656707606) (lf 6376087627) (lf 6376087627)) (node (lf 3293463) (lf 107756837699622) (lf 3293463) (lf 3293463)) (lf 7084360455804573614104)))) (node (node (node (node (lf 548875) (lf 117657945423896) (lf 548875) (lf 548875)) (node (lf 16040452267) (lf 1080983764853276730) (lf 16040452267) (lf 16040452267)) (node (lf 69825498701915) (lf 134701583253540) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195179) (lf 936853181466984510) (lf 3195179) (lf 3195179))) (node (node (lf 385041) (lf 810742499382820908) (lf 385041) (lf 385041)) (node (lf 1564735) (lf 125357748158536) (lf 1564735) (lf 1564735)) (node (lf 1974503) (lf 1103489673596534846) (lf 1974503) (lf 1974503)) (lf 3457383)) (node (node (lf 30238650343447) (lf 8043600170231632674868) (lf 30238650343447) (lf 30238650343447)) (node (lf 44535120437257) (lf 9150566962934502342742) (lf 44535120437257) (lf 44535120437257)) (node (lf 974899) (lf 104457765781512) (lf 974899) (lf 974899)) (lf 12080734260)) (node (node (lf 15101075609) (lf 8043681236124437119030) (lf 15101075609) (lf 15101075609)) (node (lf 1080987069898670224) (lf 137998104821772) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 17249018049) (lf 675621313871790100) (lf 17249018049) (lf 17249018049)) (lf 15033491552))) (node (node (node (lf 1597603) (lf 98966515908636) (lf 1597603) (lf 1597603)) (node (lf 3557187619) (lf 7896107289032050409536) (lf 3557187619) (lf 3557187619)) (node (lf 123160269340878) (lf 138003608223780) (lf 123160269340878) (lf 123160269340878)) (node (lf 3359035) (lf 1071971067906162768) (lf 3359035) (lf 3359035))) (node (node (lf 1695919) (lf 1116987273641410604) (lf 1695919) (lf 1695919)) (node (lf 12819284142) (lf 16643981388) (lf 12819284142) (lf 12819284142)) (node (lf 1630363545429098570) (lf 1103512763743715396) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3252619)) (node (node (lf 13745439023113) (lf 109963242962996) (lf 13745439023113) (lf 13745439023113)) (node (lf 129207314800843) (lf 1053965466563592288) (lf 129207314800843) (lf 129207314800843)) (node (lf 1859763) (lf 5534689831825006821388) (lf 1859763) (lf 1859763)) (lf 475143)) (node (node (lf 10773348927599370608674) (lf 8412697182392592056374) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 48934106488855) (lf 137998641709076) (lf 48934106488855) (lf 48934106488855)) (node (lf 3350935) (lf 6272586621870053474326) (lf 3350935) (lf 3350935)) (lf 1035945571099918422))) (node (node (node (lf 1105927) (lf 864776895462899740) (lf 1105927) (lf 1105927)) (node (lf 30239992635415) (lf 123158187999296) (lf 30239992635415) (lf 30239992635415)) (node (lf 6778806307) (lf 16845045798) (lf 6778806307) (lf 6778806307)) (lf 3227975)) (node (node (lf 1812127763) (lf 117659287601196) (lf 1812127763) (lf 1812127763)) (node (lf 13624713411) (lf 128657222615126) (lf 13624713411) (lf 13624713411)) (node (lf 1957999) (lf 134704133767248) (lf 1957999) (lf 1957999)) (lf 3539327)) (node (node (lf 85232590957989897410068490) (lf 981883683269722164) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5436465227) (lf 134700106678280) (lf 5436465227) (lf 5436465227)) (node (lf 16712130791) (lf 675616914617319436) (lf 16712130791) (lf 16712130791)) (lf 12886040640)) (node (node (lf 90068884532267570048622602) (lf 981890277923356730) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 53332287348761) (lf 1130496975025029142) (lf 53332287348761) (lf 53332287348761)) (node (lf 3211535) (lf 8781415875692177211418) (lf 3211535) (lf 3211535)) (lf 128651921178730))) (node (node (node (lf 1155211) (lf 125354795368476) (lf 1155211) (lf 1155211)) (node (lf 1482905) (lf 9150620994035402981440) (lf 1482905) (lf 1482905)) (node (lf 15906676933) (lf 1130534359763107882) (lf 15906676933) (lf 15906676933)) (lf 3277145)) (node (node (lf 29139004465171) (lf 8855419034664868462636) (lf 29139004465171) (lf 29139004465171)) (node (lf 125357748953220) (lf 15033417824) (lf 125357748953220) (lf 125357748953220)) (node (lf 8855513644349823500462) (lf 81368558239752) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 10470121500)) (node (node (lf 12684861589) (lf 1116992771199549494) (lf 12684861589) (lf 12684861589)) (node (lf 1071978771065200842) (lf 16844898312) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 2056429) (lf 8191120057635816423436) (lf 2056429) (lf 2056429)) (lf 1080973870792310856)) (node (node (lf 129753983303820) (lf 14362001466) (lf 129753983303820) (lf 129753983303820)) (node (lf 6107521051) (lf 134700509478938) (lf 6107521051) (lf 6107521051)) (node (lf 3195163) (lf 122052099489830) (lf 3195163) (lf 3195163)) (lf 100065759117336)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126454038577176) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 35737416605713) (lf 125352782102586) (lf 35737416605713) (lf 35737416605713)) (node (lf 69825364451359) (lf 134702925594660) (lf 69825364451359) (lf 69825364451359)) (node (lf 3178801) (lf 936853182003937342) (lf 3178801) (lf 3178801))) (node (node (lf 253959) (lf 100067101294636) (lf 253959) (lf 253959)) (node (lf 35738356211759) (lf 136352864600136) (lf 35738356211759) (lf 35738356211759)) (node (lf 16175112393) (lf 1130514569895690302) (lf 16175112393) (lf 16175112393)) (lf 3457387)) (node (node (lf 84022336846697872777953286) (lf 900818886352912436) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 14027399365) (lf 9150666042126304673878) (lf 14027399365) (lf 14027399365)) (node (lf 1666396739890462770) (lf 104459510726664) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 864791188308672523)) (node (node (lf 1335331) (lf 1053942375476985910) (lf 1335331) (lf 1335331)) (node (lf 6107619411) (lf 134699570036748) (lf 6107619411) (lf 6107619411)) (node (lf 1157561459784024256) (lf 81368558387220) (lf 1157561459784024256) (lf 1157561459784024256)) (lf 15435874315))) (node (node (node (lf 1409359877) (lf 819740897981153308) (lf 1409359877) (lf 1409359877)) (node (lf 12148170899) (lf 9150485886046581620800) (lf 12148170899) (lf 12148170899)) (node (lf 6510338129) (lf 138000118136870) (lf 6510338129) (lf 6510338129)) (lf 3211583)) (node (node (lf 3288473613) (lf 8486367059599694495788) (lf 3288473613) (lf 3288473613)) (node (lf 175926223028272) (lf 1026940568519524428) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407411962027) (lf 134704133701702) (lf 131407411962027) (lf 131407411962027)) (lf 3449251)) (node (node (lf 1261056275853262868) (lf 1008905279020564532) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1053955576127045770) (lf 1080989263351119972) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 2007269) (lf 6272559594774731063308) (lf 2007269) (lf 2007269)) (lf 119855827861562)) (node (node (lf 56628540203047) (lf 9150611981338590085174) (lf 56628540203047) (lf 56628540203047)) (node (lf 52232641372183) (lf 1130507970007253012) (lf 52232641372183) (lf 52232641372183)) (node (lf 3547567) (lf 855766398478565398) (lf 3547567) (lf 3547567)) (lf 1117010364392734806))) (node (node (node (lf 581639) (lf 8265006121918684200988) (lf 581639) (lf 581639)) (node (lf 11437512784544503578646) (lf 131954281152576) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 7181459523) (lf 138004682096678) (lf 7181459523) (lf 7181459523)) (lf 3457353)) (node (node (lf 5570256915) (lf 126455380754476) (lf 5570256915) (lf 5570256915)) (node (lf 1017928978064244931) (lf 123159932829786) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 69826572574823) (lf 134705073340504) (lf 69826572574823) (lf 69826572574823)) (lf 900803493189845003)) (node (node (lf 981870491076804746) (lf 1080962875072053300) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 5302214727) (lf 137999044263944) (lf 5302214727) (lf 5302214727)) (node (lf 16577650871) (lf 6272586616372495335436) (lf 16577650871) (lf 16577650871)) (lf 1080969471201902599)) (node (node (lf 783720904639398026) (lf 1053947873035026490) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 66526963769417) (lf 1130511268676403222) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326223) (lf 5905973284) (lf 3326223) (lf 3326223)) (lf 85772107743256))) (node (node (node (lf 42334217805837) (lf 136349911810076) (lf 42334217805837) (lf 42334217805837)) (node (lf 2039961) (lf 1053947874377547840) (lf 2039961) (lf 2039961)) (node (lf 56631493189671) (lf 16442245168) (lf 56631493189671) (lf 56631493189671)) (lf 3342687)) (node (node (lf 29139004465157) (lf 9150611975841031946284) (lf 29139004465157) (lf 29139004465157)) (node (lf 98531217785703672605851654) (lf 136354743648356) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1974385) (lf 82465922400264) (lf 1974385) (lf 1974385)) (lf 85770362912779)) (node (node (lf 4228112411) (lf 105565330604086) (lf 4228112411) (lf 4228112411)) (node (lf 62128917192777) (lf 138002668584968) (lf 62128917192777) (lf 62128917192777)) (node (lf 2105533) (lf 909804095509413900) (lf 2105533) (lf 2105533)) (lf 1105996)) (node (node (lf 1433647) (lf 15435874362) (lf 1433647) (lf 1433647)) (node (lf 120410684874907) (lf 137999044444186) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178789) (lf 104458302767152) (lf 3178789) (lf 3178789)) (lf 981868287690752024)))) (node (node (node (node (lf 1335429) (lf 10201579544) (lf 1335429) (lf 1335429)) (node (lf 11215908654132681342992) (lf 126452293746746) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 105785658228184424664121374) (lf 16442245156) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3375413) (lf 936856480538820676) (lf 3375413) (lf 3375413))) (node (node (lf 81605370723245044590002182) (lf 819749698637578284) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 69823216705567) (lf 8855473093253559795784) (lf 69823216705567) (lf 69823216705567)) (node (lf 1876169) (lf 1130525565012131902) (lf 1876169) (lf 1876169)) (lf 3375473)) (node (node (lf 118209782161559) (lf 1053941275965210676) (lf 118209782161559) (lf 118209782161559)) (node (lf 58829174317131) (lf 8634112174264247173210) (lf 58829174317131) (lf 58829174317131)) (node (lf 2056439) (lf 936856480001851400) (lf 2056439) (lf 2056439)) (lf 963870384875814966)) (node (node (lf 6644097059) (lf 123157516910646) (lf 6644097059) (lf 6644097059)) (node (lf 14698602707) (lf 1130514566540247052) (lf 14698602707) (lf 14698602707)) (node (lf 3219847) (lf 936830091722620948) (lf 3219847) (lf 3219847)) (lf 16643981319))) (node (node (node (lf 2483134469) (lf 100066027552796) (lf 2483134469) (lf 2483134469)) (node (lf 1482805) (lf 981890277923455040) (lf 1482805) (lf 1482805)) (node (lf 15101321425) (lf 134703328296998) (lf 15101321425) (lf 15101321425)) (lf 3440961)) (node (node (lf 5436219409) (lf 900814488574951468) (lf 5436219409) (lf 5436219409)) (node (lf 2105537) (lf 1117015860944044108) (lf 2105537) (lf 2105537)) (node (lf 9224435015574619766954) (lf 138003608223814) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3187075)) (node (node (lf 1253525) (lf 123157382692916) (lf 1253525) (lf 1253525)) (node (lf 44535388921925) (lf 9150666050922397696102) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121147479) (lf 666609715362562060) (lf 8121147479) (lf 8121147479)) (lf 128649974464523)) (node (node (lf 10847144912193109417990) (lf 1035927978309894198) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 135254830145746) (lf 1103496267847827476) (lf 135254830145746) (lf 135254830145746)) (node (lf 3227913) (lf 82469278236694) (lf 3227913) (lf 3227913)) (lf 1117015861950873696))) (node (node (node (lf 79791760533807327459983364) (lf 8265042150715703230492) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1107989974220161174) (lf 8265123235300205346880) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15772475619) (lf 134701583482922) (lf 15772475619) (lf 15772475619)) (lf 3178833)) (node (node (lf 10403111059) (lf 11543756844) (lf 10403111059) (lf 10403111059)) (node (lf 11953832472922519257092) (lf 131956025983066) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 69826438291503) (lf 1103512765488545886) (lf 69826438291503) (lf 69826438291503)) (lf 1008889888475185176)) (node (node (lf 1946378261) (lf 12214288438) (lf 1946378261) (lf 1946378261)) (node (lf 7449731143) (lf 16844636168) (lf 7449731143) (lf 7449731143)) (node (lf 25233924214) (lf 8781343810401557757964) (lf 25233924214) (lf 25233924214)) (lf 13422362631)) (node (node (lf 1417261) (lf 109956263641146) (lf 1417261) (lf 1417261)) (node (lf 12691900407449987498056) (lf 1130517865746268182) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3162391) (lf 114355115524132) (lf 3162391) (lf 3162391)) (lf 94568200896536))) (node (node (node (lf 95118293082253) (lf 9150593952646429409308) (lf 95118293082253) (lf 95118293082253)) (node (lf 1414164371814629402) (lf 13422395464) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 13208400242012121219142) (lf 134704133701680) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3375461)) (node (node (lf 6641530511650192507012) (lf 9150638997438796218412) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1646665) (lf 136354877866086) (lf 1646665) (lf 1646665)) (node (lf 202317723467824) (lf 999881586956746760) (lf 202317723467824) (lf 202317723467824)) (lf 1035922481355735084)) (node (node (lf 6375858207) (lf 8412580088802280210486) (lf 6375858207) (lf 6375858207)) (node (lf 123709085573321) (lf 138003608223752) (lf 123709085573321) (lf 123709085573321)) (node (lf 1153058959936815292) (lf 909804096448970764) (lf 1153058959936815292) (lf 1153058959936815292)) (lf 131950455947340)) (node (node (lf 7449485359) (lf 1032250) (lf 7449485359) (lf 7449485359)) (node (lf 1126020317460381850) (lf 1130514567479771162) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3309861) (lf 114354578571312) (lf 3309861) (lf 3309861)) (lf 105563317338136))))) (node (node (node (node (node (lf 548869) (lf 109961363914776) (lf 548869) (lf 548869)) (node (lf 7449468967) (lf 1026940568519524410) (lf 7449468967) (lf 7449468967)) (node (lf 794653) (lf 1130534358689366042) (lf 794653) (lf 794653)) (node (lf 3309863) (lf 130849266401328) (lf 3309863) (lf 3309863))) (node (node (lf 774704907479523466) (lf 7379508371979579588652) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12685058221) (lf 117661166649416) (lf 12685058221) (lf 12685058221)) (node (lf 1892581) (lf 138003608223792) (lf 1892581) (lf 1892581)) (lf 3359079)) (node (node (lf 1237015) (lf 819754092120686644) (lf 1237015) (lf 1237015)) (node (lf 44535120453641) (lf 136355548954736) (lf 44535120453641) (lf 44535120453641)) (node (lf 17248952529) (lf 4697931784) (lf 17248952529) (lf 17248952529)) (lf 12080021511)) (node (node (lf 15101075613) (lf 864791192469504054) (lf 15101075613) (lf 15101075613)) (node (lf 1080987069898670280) (lf 1103464381473275916) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1720444884026638398) (lf 8781650055176219508748) (lf 1720444884026638398) (lf 1720444884026638398)) (lf 14362001419))) (node (node (node (lf 1204363) (lf 8043555121041219354652) (lf 1204363) (lf 1204363)) (node (lf 1466419) (lf 136347898544186) (lf 1466419) (lf 1466419)) (node (lf 122610245099727) (lf 138002668584996) (lf 122610245099727) (lf 122610245099727)) (node (lf 3359031) (lf 999913472794427462) (lf 3359031) (lf 3359031))) (node (node (lf 1695883) (lf 981879282807029804) (lf 1695883) (lf 1695883)) (node (lf 12886466742) (lf 15435874380) (lf 12886466742) (lf 12886466742)) (node (lf 1117024664420122824) (lf 134703328460868) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3539313)) (node (node (lf 963870386017198214) (lf 8633941016587685855284) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 99739700883462732043010058) (lf 9150666044325327929434) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056403) (lf 114355115524104) (lf 2056403) (lf 2056403)) (lf 1116992772206690358)) (node (node (lf 55528894341157) (lf 136351656640566) (lf 55528894341157) (lf 55528894341157)) (node (lf 1761367) (lf 1130488178797658132) (lf 1761367) (lf 1761367)) (node (lf 3293443) (lf 936830091722801172) (lf 3293443) (lf 3293443)) (lf 981902375571374166))) (node (node (node (lf 10000375941) (lf 10469457948) (lf 10000375941) (lf 10000375941)) (node (lf 12685058197) (lf 105561572606016) (lf 12685058197) (lf 12685058197)) (node (lf 6913040483) (lf 134704133701670) (lf 6913040483) (lf 6913040483)) (lf 3342661)) (node (node (lf 1543675923) (lf 11543347244) (lf 1543675923) (lf 1543675923)) (node (lf 5033746499) (lf 123159664394326) (lf 5033746499) (lf 5033746499)) (node (lf 16175177901) (lf 1103503968053215306) (lf 16175177901) (lf 16175177901)) (lf 3408255)) (node (node (lf 85231410240267290920763402) (lf 136351522422836) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 44535388872717) (lf 1117024657439916144) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986798679) (lf 8781316788803793485836) (lf 7986798679) (lf 7986798679)) (lf 12885426183)) (node (node (lf 58827831894059) (lf 1116992771602710582) (lf 58827831894059) (lf 58827831894059)) (node (lf 1108007568553951382) (lf 1130488178931875862) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3195149) (lf 7453250302382673575962) (lf 3195149) (lf 3195149)) (lf 126452897923174))) (node (node (node (lf 221195) (lf 117658213859356) (lf 221195) (lf 221195)) (node (lf 2039991) (lf 9150611986836148224064) (lf 2039991) (lf 2039991)) (node (lf 195719848542276) (lf 1103503965905731626) (lf 195719848542276) (lf 195719848542276)) (lf 3178841)) (node (node (lf 1220629) (lf 8265123224305089069100) (lf 1220629) (lf 1220629)) (node (lf 1026930679425286276) (lf 128657893703776) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407411994799) (lf 675621309442588680) (lf 131407411994799) (lf 131407411994799)) (lf 85765799510027)) (node (node (lf 12684861595) (lf 1035927976698921014) (lf 12684861595) (lf 12684861595)) (node (lf 14966972619) (lf 138001460477960) (lf 14966972619) (lf 14966972619)) (node (lf 2056427) (lf 765688907164893196) (lf 2056427) (lf 2056427)) (lf 1026930675263766600)) (node (node (lf 130303739125901) (lf 128649974612026) (lf 130303739125901) (lf 130303739125901)) (node (lf 6376087579) (lf 1130534358420930582) (lf 6376087579) (lf 6376087579)) (node (lf 3326231) (lf 107758045659174) (lf 3326231) (lf 3326231)) (lf 98966247473176)))) (node (node (node (node (lf 286739) (lf 119856968712216) (lf 286739) (lf 286739)) (node (lf 16040583343) (lf 119855223881786) (lf 16040583343) (lf 16040583343)) (node (lf 69825498701911) (lf 138000118136868) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244331) (lf 104459510792254) (lf 3244331) (lf 3244331))) (node (node (lf 253963) (lf 819749694074175532) (lf 253963) (lf 253963)) (node (lf 35738356244535) (lf 126457259802696) (lf 35738356244535) (lf 35738356244535)) (node (lf 16711999689) (lf 1130511271360757822) (lf 16711999689) (lf 16711999689)) (lf 3359083)) (node (node (lf 47830836387863) (lf 8633895980591412068404) (lf 47830836387863) (lf 47830836387863)) (node (lf 48933166948361) (lf 8855464093750886432854) (lf 48933166948361) (lf 48933166948361)) (node (lf 811091) (lf 5905973256) (lf 811091) (lf 811091)) (lf 963869285364187188)) (node (node (lf 105563586494608) (lf 12214435894) (lf 105563586494608) (lf 105563586494608)) (node (lf 8855446076609906933904) (lf 134699569954828) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 17248952545) (lf 7010456383720266088468) (lf 17248952545) (lf 17248952545)) (lf 15033171979))) (node (node (node (lf 7158066364012550996100) (lf 8264952078723155656732) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3557187603) (lf 8043681241621995257920) (lf 3557187603) (lf 3557187603)) (node (lf 122610177982670) (lf 134706147213348) (lf 122610177982670) (lf 122610177982670)) (lf 3391803)) (node (node (lf 927837190414745734) (lf 94566456180780) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 1581121) (lf 1032268) (lf 1581121) (lf 1581121)) (node (lf 1630363545429098538) (lf 1130534361507938372) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3375481)) (node (node (lf 48929945346069) (lf 8486403092794760036404) (lf 48929945346069) (lf 48929945346069)) (node (lf 129207314768067) (lf 8855473108646722584676) (lf 129207314768067) (lf 129207314768067)) (node (lf 1728691) (lf 5682263784414951669772) (lf 1728691) (lf 1728691)) (lf 1105978)) (node (node (lf 10773348923200854310916) (lf 8634058111277509328950) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 52232641470487) (lf 1130496974890811412) (lf 52232641470487) (lf 52232641470487)) (node (lf 3449251) (lf 82469277958166) (lf 3449251) (lf 3449251)) (lf 1035945568885194763))) (node (node (node (lf 73735) (lf 105563585773596) (lf 73735) (lf 73735)) (node (lf 34638307581975) (lf 125357211287616) (lf 34638307581975) (lf 34638307581975)) (node (lf 7181492323) (lf 134705073340454) (lf 7181492323) (lf 7181492323)) (lf 3260743)) (node (node (lf 3422740499) (lf 119858310889516) (lf 3422740499) (lf 3422740499)) (node (lf 14161584323) (lf 131955757547606) (lf 14161584323) (lf 14161584323)) (node (lf 62129856929895) (lf 138002668650576) (lf 62129856929895) (lf 62129856929895)) (lf 109960223064075)) (node (node (lf 120407060603027) (lf 1026919679543509044) (lf 120407060603027) (lf 120407060603027)) (node (lf 5436465223) (lf 137998641561608) (lf 5436465223) (lf 5436465223)) (node (lf 16712130775) (lf 675616915825278988) (lf 16712130775) (lf 16712130775)) (lf 963875879145439243)) (node (node (lf 90068884532267569981440010) (lf 1008911876090232890) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 66526426882121) (lf 134700241125398) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244303) (lf 882790194058133530) (lf 3244303) (lf 3244303)) (lf 128651317035019))) (node (node (node (lf 1269899) (lf 126454307012636) (lf 1269899) (lf 1269899)) (node (lf 2039989) (lf 1035933475868033088) (lf 2039989) (lf 2039989)) (node (lf 1099008066820260036) (lf 134702925594672) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3211615)) (node (node (lf 15944596496389) (lf 9150566939844758159404) (lf 15944596496389) (lf 15944596496389)) (node (lf 56629748359235) (lf 126459138850916) (lf 56629748359235) (lf 56629748359235)) (node (lf 1080995317913600174) (lf 936830091722391560) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 963856091224653852)) (node (node (lf 12684861581) (lf 100064014319670) (lf 12684861581) (lf 12684861581)) (node (lf 1712209) (lf 134703730999304) (lf 1712209) (lf 1712209)) (node (lf 2056381) (lf 909804095509233676) (lf 2056381) (lf 2056381)) (lf 1117002667811340360)) (node (node (lf 1062952877763674252) (lf 14630469690) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 52232909905947) (lf 137999044362266) (lf 52232909905947) (lf 52232909905947)) (node (lf 3244315) (lf 114355115524134) (lf 3244315) (lf 3244315)) (lf 819738703521300504)))) (node (node (node (node (lf 1106053) (lf 128653061865496) (lf 1106053) (lf 1106053)) (node (lf 62126769446957) (lf 1053968763756265530) (lf 62126769446957) (lf 62126769446957)) (node (lf 69825364418639) (lf 138001460477988) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211569) (lf 936856480001867844) (lf 3211569) (lf 3211569))) (node (node (lf 385055) (lf 8486322023603420708908) (lf 385055) (lf 385055)) (node (lf 35738356211743) (lf 13422805064) (lf 35738356211743) (lf 35738356211743)) (node (lf 1974501) (lf 1130517868430622782) (lf 1974501) (lf 1974501)) (lf 3244399)) (node (node (lf 84023517438318590189256710) (lf 12080070708) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 13960290500) (lf 8634085152666482901082) (lf 13960290500) (lf 13960290500)) (node (lf 2023669) (lf 999903577189629960) (lf 2023669) (lf 2023669)) (lf 900819990092513334)) (node (node (lf 2617548835) (lf 100064014467126) (lf 2617548835) (lf 2617548835)) (node (lf 5839151171) (lf 137998104920076) (lf 5839151171) (lf 5839151171)) (node (lf 3162371) (lf 936830091722539028) (lf 3162371) (lf 3162371)) (lf 16107044871))) (node (node (node (lf 2483101701) (lf 7084369465202851627036) (lf 2483101701) (lf 2483101701)) (node (lf 12282388643) (lf 900825487046672448) (lf 12282388643) (lf 12282388643)) (node (lf 53332690018385) (lf 16442064934) (lf 53332690018385) (lf 53332690018385)) (lf 3350935)) (node (node (lf 5435957261) (lf 8855301941074556616748) (lf 5435957261) (lf 5435957261)) (node (lf 21475369008) (lf 1053962166686400588) (lf 21475369008) (lf 21475369008)) (node (lf 131407411765419) (lf 138002668585030) (lf 131407411765419) (lf 131407411765419)) (lf 3473785)) (node (node (lf 1261056275853262856) (lf 98964502839348) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1053962173398212746) (lf 1117018060370149476) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 2007221) (lf 666609713886167052) (lf 2007221) (lf 2007221)) (lf 119856096297018)) (node (node (lf 10846928735012479320070) (lf 1026920779055136822) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 65426780905495) (lf 1103489670777962516) (lf 65426780905495) (lf 65426780905495)) (node (lf 3383707) (lf 882787995034877974) (lf 3383707) (lf 3383707)) (lf 117656200593419))) (node (node (node (lf 1237127) (lf 900805692481929244) (lf 1237127) (lf 1237127)) (node (lf 11437512780695877238806) (lf 136352327729216) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15772459235) (lf 134701583302698) (lf 15772459235) (lf 15772459235)) (lf 3195211)) (node (node (lf 10134659219) (lf 128654404042796) (lf 10134659219) (lf 10134659219)) (node (lf 1613893) (lf 125358956118106) (lf 1613893) (lf 1613893)) (node (lf 69826438324327) (lf 138003608223832) (lf 69826438324327) (lf 69826438324327)) (lf 10201653272)) (node (node (lf 119857170497674) (lf 864791188308705334) (lf 119857170497674) (lf 119857170497674)) (node (lf 6375989323) (lf 16441966600) (lf 6375989323) (lf 6375989323)) (node (lf 1117028512710705334) (lf 7231817308207136849932) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 1080969471201902603)) (node (node (lf 1053937981860438154) (lf 1080969471201902650) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 53332287234073) (lf 134700241305622) (lf 53332287234073) (lf 53332287234073)) (node (lf 3178773) (lf 1071961172301299748) (lf 3178773) (lf 3178773)) (lf 702645113209454616))) (node (node (node (lf 80999653353768227677749252) (lf 10470015004) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1116998272919437464) (lf 9150666030031676768320) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 65428391780391) (lf 16844898352) (lf 65428391780391) (lf 65428391780391)) (lf 3490145)) (node (node (lf 10182728842672787832836) (lf 1026915281496997932) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 98531217821732469624815622) (lf 15301853284) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129856716849) (lf 882787994900283400) (lf 62129856716849) (lf 62129856716849)) (lf 94567060308012)) (node (node (lf 6375596059) (lf 7896071254737473241142) (lf 6375596059) (lf 6375596059)) (node (lf 101553310987325458780586000) (lf 16442392584) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007277) (lf 76971720097804) (lf 2007277) (lf 2007277)) (lf 1138764)) (node (node (lf 3288719403) (lf 15704342586) (lf 3288719403) (lf 3288719403)) (node (lf 1126021967331868874) (lf 1130507970409906202) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3195173) (lf 1071961172301299760) (lf 3195173) (lf 3195173)) (lf 1053925882802421784)))) (node (node (node (node (lf 1597573) (lf 8855401009271242670104) (lf 1597573) (lf 1597573)) (node (lf 11216124826914795126800) (lf 1080992560946430010) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 105785658223678075989245982) (lf 16844898340) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3391797) (lf 8781587035567761784900) (lf 3391797) (lf 3391797))) (node (node (lf 1187975) (lf 864785690750566444) (lf 1187975) (lf 1187975)) (node (lf 69823216672815) (lf 14362001484) (lf 69823216672815) (lf 69823216672815)) (node (lf 16712081609) (lf 1103512763341062206) (lf 16712081609) (lf 16712081609)) (lf 3408241)) (node (node (lf 118209782145171) (lf 1080962874132086836) (lf 118209782145171) (lf 118209782145171)) (node (lf 50032947060803) (lf 8855473103149164445786) (lf 50032947060803) (lf 50032947060803)) (node (lf 2023651) (lf 107758045659144) (lf 2023651) (lf 2023651)) (lf 1008906381149601846)) (node (node (lf 12013887651) (lf 125356540198966) (lf 12013887651) (lf 12013887651)) (node (lf 14430134467) (lf 1103496267310956556) (lf 14430134467) (lf 14430134467)) (node (lf 3227907) (lf 81369766428692) (lf 3227907) (lf 3227907)) (lf 16644104312))) (node (node (node (lf 4630618117) (lf 8043600157037493141532) (lf 4630618117) (lf 4630618117)) (node (lf 29140480991253) (lf 1008911876090331200) (lf 29140480991253) (lf 29140480991253)) (node (lf 17248821471) (lf 16442245158) (lf 17248821471) (lf 17248821471)) (lf 3473729)) (node (node (lf 1187981) (lf 109962706092076) (lf 1187981) (lf 1187981)) (node (lf 1597507) (lf 123153758814284) (lf 1597507) (lf 1597507)) (node (lf 16175177963) (lf 134706147213382) (lf 16175177963) (lf 16175177963)) (lf 3219847)) (node (node (lf 1269787) (lf 125356405981236) (lf 1269787) (lf 1269787)) (node (lf 5436448843) (lf 1080990362862747750) (lf 5436448843) (lf 5436448843)) (node (lf 8121147447) (lf 7453151215494289850380) (lf 8121147447) (lf 8121147447)) (lf 128652189450298)) (node (node (lf 88859811120685952352403462) (lf 9150639002936354357302) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 122060220809366) (lf 1130517865612050452) (lf 122060220809366) (lf 122060220809366)) (node (lf 3260681) (lf 999881586957139990) (lf 3260681) (lf 3260681)) (lf 1035953267681312868))) (node (node (node (lf 9740205138888510980100) (lf 10469605404) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1499317) (lf 981890280339488832) (lf 1499317) (lf 1499317)) (node (lf 15504007363) (lf 138000118366250) (lf 15504007363) (lf 15504007363)) (lf 3342673)) (node (node (lf 12013723795) (lf 8265105209906579554348) (lf 12013723795) (lf 12013723795)) (node (lf 125907571876035) (lf 136354072559706) (lf 125907571876035) (lf 125907571876035)) (node (lf 110620845065368920025317422) (lf 1130534363252768862) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1035911486239457304)) (node (node (lf 1946378253) (lf 963870381587251254) (lf 1946378253) (lf 1946378253)) (node (lf 7449862223) (lf 138000118136840) (lf 7449862223) (lf 7449862223)) (node (lf 206716307161176) (lf 76971719819276) (lf 206716307161176) (lf 206716307161176)) (lf 13422878792)) (node (node (lf 26941055131685) (lf 13422362682) (lf 26941055131685) (lf 26941055131685)) (node (lf 12691792317210438467608) (lf 134700241453078) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3211543) (lf 104457765781542) (lf 3211543) (lf 3211543)) (lf 8043555118842196099096))) (node (node (node (lf 95118293049477) (lf 1008892086894460956) (lf 95118293049477) (lf 95118293049477)) (node (lf 1414164371814563866) (lf 981894675969966152) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 13208400242012121219110) (lf 138002668585008) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3391845)) (node (node (lf 702645114753925252) (lf 1053936879261270060) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 44535120453701) (lf 15436071014) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175194349) (lf 765696601867108360) (lf 16175194349) (lf 16175194349)) (lf 1053936880133685292)) (node (node (lf 12953297049) (lf 8486367065097252634678) (lf 12953297049) (lf 12953297049)) (node (lf 132506252353743) (lf 134706147213320) (lf 132506252353743) (lf 132506252353743)) (node (lf 69826438225983) (lf 8191264172823892541452) (lf 69826438225983) (lf 69826438225983)) (lf 136348770959436)) (node (node (lf 3154468903) (lf 981902372551442490) (lf 3154468903) (lf 3154468903)) (node (lf 794715) (lf 1130517866014703642) (lf 794715) (lf 794715)) (node (lf 3162407) (lf 5906153520) (lf 3162407) (lf 3162407)) (lf 8265006119719660945432))))) (node (node (node (node (node (lf 155659) (lf 10201169944) (lf 155659) (lf 155659)) (node (lf 7449600047) (lf 1035947767908483130) (lf 7449600047) (lf 7449600047)) (node (lf 630813) (lf 16441983012) (lf 630813) (lf 630813)) (node (lf 3326247) (lf 882809985267433534) (lf 3326247) (lf 3326247))) (node (node (lf 139275) (lf 98967589650476) (lf 139275) (lf 139275)) (node (lf 12685058205) (lf 119860189937736) (lf 12685058205) (lf 12685058205)) (node (lf 16712081639) (lf 134706147213360) (lf 16712081639) (lf 16712081639)) (lf 3408231)) (node (node (lf 30238247673875) (lf 7379517383576880857140) (lf 30238247673875) (lf 30238247673875)) (node (lf 48933166964745) (lf 16107159664) (lf 48933166964745) (lf 48933166964745)) (node (lf 1153054011731837136) (lf 5905891336) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 12080701492)) (node (node (lf 12953264273) (lf 900819986133090358) (lf 12953264273) (lf 12953264273)) (node (lf 1008921229322158224) (lf 1130488178260787212) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17249018097) (lf 675621310516346900) (lf 17249018097) (lf 17249018097)) (lf 14630871130))) (node (node (node (lf 1335443) (lf 6715425576528734748700) (lf 1335443) (lf 1335443)) (node (lf 3691421747) (lf 900825483691229248) (lf 3691421747) (lf 3691421747)) (node (lf 123160269373654) (lf 16442392612) (lf 123160269373654) (lf 123160269373654)) (node (lf 3424567) (lf 122052099637318) (lf 3424567) (lf 3424567))) (node (node (lf 1433735) (lf 1035922479140782124) (lf 1433735) (lf 1433735)) (node (lf 12886466734) (lf 15704342604) (lf 12886466734) (lf 12886466734)) (node (lf 1925227) (lf 138001863344196) (lf 1925227) (lf 1925227)) (lf 3359091)) (node (node (lf 963870385950048390) (lf 864790092957876276) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 99740291179273090748661770) (lf 1080983765792981082) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056371) (lf 999913472794427400) (lf 2056371) (lf 2056371)) (lf 109960223064122)) (node (node (lf 55528894275589) (lf 12214845494) (lf 55528894275589) (lf 55528894275589)) (node (lf 52232775721031) (lf 134700106809364) (lf 52232775721031) (lf 52232775721031)) (node (lf 3318163) (lf 81369766608916) (lf 3318163) (lf 3318163)) (lf 1008923973335646294))) (node (node (node (lf 13221601413) (lf 981870486714007580) (lf 13221601413) (lf 13221601413)) (node (lf 1098981675319574676) (lf 117660629778496) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 7181475939) (lf 138002668584998) (lf 7181475939) (lf 7181475939)) (lf 3162439)) (node (node (lf 1812111379) (lf 981879282807177260) (lf 1812111379) (lf 1812111379)) (node (lf 5570617411) (lf 125358687682646) (lf 5570617411) (lf 5570617411)) (node (lf 15906676909) (lf 1130525565817438282) (lf 15906676909) (lf 15906676909)) (lf 3441023)) (node (node (lf 85232590831888008332066826) (lf 12080627764) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5436448781) (lf 134699569741832) (lf 5436448781) (lf 5436448781)) (node (lf 7986798647) (lf 675616912469835788) (lf 7986798647) (lf 7986798647)) (lf 12886007872)) (node (node (lf 90067113590792198824411146) (lf 105558217064506) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 53332287348809) (lf 137998775910422) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244301) (lf 7674611231267590848538) (lf 3244301) (lf 3244301)) (lf 126452293746699))) (node (node (node (lf 352267) (lf 119857237147676) (lf 352267) (lf 352267)) (node (lf 16711606425) (lf 1026926276613275712) (lf 16711606425) (lf 16711606425)) (node (lf 195719848542244) (lf 1130525563669954602) (lf 195719848542244) (lf 195719848542244)) (lf 3211609)) (node (node (lf 15944596496403) (lf 8412697176895033917484) (lf 15944596496403) (lf 15944596496403)) (node (lf 1026930679425286276) (lf 131956428636256) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1080995317913796814) (lf 81366410756104) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 864776894657298443)) (node (node (lf 86322065875085) (lf 1053942375476838454) (lf 86322065875085) (lf 86322065875085)) (node (lf 16040714443) (lf 134703328296968) (lf 16040714443) (lf 16040714443)) (node (lf 2056411) (lf 7453250294686092181516) (lf 2056411) (lf 2056411)) (lf 1035937874518523976)) (node (node (lf 103365704237196) (lf 131948912148538) (lf 103365704237196) (lf 103365704237196)) (node (lf 6107586635) (lf 134700509462554) (lf 6107586635) (lf 6107586635)) (node (lf 3490073) (lf 114354578571302) (lf 3490073) (lf 3490073)) (lf 819738698957897752)))) (node (node (node (node (lf 548883) (lf 123155503644696) (lf 548883) (lf 548883)) (node (lf 130854635823274) (lf 1026943867054456890) (lf 130854635823274) (lf 130854635823274)) (node (lf 69825498701903) (lf 16442064932) (lf 69825498701903) (lf 69825498701903)) (node (lf 3260715) (lf 999903577189695550) (lf 3260715) (lf 3260715))) (node (node (lf 385035) (lf 7084369473998944649260) (lf 385035) (lf 385035)) (node (lf 35738356244511) (lf 128656283091016) (lf 35738356244511) (lf 35738356244511)) (node (lf 2040039) (lf 134702925660222) (lf 2040039) (lf 2040039)) (lf 3391851)) (node (node (lf 47832447000599) (lf 819754096684089396) (lf 47832447000599) (lf 47832447000599)) (node (lf 48933703852041) (lf 1035945570495938646) (lf 48933703852041) (lf 48933703852041)) (node (lf 811059) (lf 882809985133166600) (lf 811059) (lf 811059)) (lf 1116991672695062580)) (node (node (lf 123155772539024) (lf 981884780365316150) (lf 123155772539024) (lf 123155772539024)) (node (lf 1080987069898621072) (lf 137998104838156) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 17248952513) (lf 936830091722522644) (lf 17248952513) (lf 17248952513)) (lf 15301927012))) (node (node (node (lf 1089541) (lf 9150395794262824747036) (lf 1089541) (lf 1089541)) (node (lf 3959873587) (lf 8265042170506912530496) (lf 3959873587) (lf 3959873587)) (node (lf 1843297) (lf 138004682096676) (lf 1843297) (lf 1843297)) (lf 3473723)) (node (node (lf 1187857) (lf 7379562415175108132908) (lf 1187857) (lf 1187857)) (node (lf 175926223028272) (lf 1053959967663112268) (lf 175926223028272) (lf 175926223028272)) (node (lf 1630361895557480490) (lf 134703730999366) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3408249)) (node (node (lf 48929945346057) (lf 900818889976905780) (lf 48929945346057) (lf 48929945346057)) (node (lf 1053962173398212802) (lf 9150639028225121796196) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 9224480056518695862450) (lf 666609713080860684) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 475147)) (node (node (lf 10773348927599370608644) (lf 8855419040162426601526) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 47834326425623) (lf 134700106907668) (lf 47834326425623) (lf 47834326425623)) (node (lf 3482023) (lf 82469277974550) (lf 3482023) (lf 3482023)) (lf 1053959967663112203))) (node (node (node (lf 188423) (lf 7896071240443822080028) (lf 188423) (lf 188423)) (node (lf 65424633159703) (lf 126456722931776) (lf 65424633159703) (lf 65424633159703)) (node (lf 6913024067) (lf 138003608223782) (lf 6913024067) (lf 6913024067)) (lf 3293511)) (node (node (lf 5570224147) (lf 123156845821996) (lf 5570224147) (lf 5570224147)) (node (lf 15235326147) (lf 136353804124246) (lf 15235326147) (lf 15235326147)) (node (lf 69826572574827) (lf 1130525566220091472) (lf 69826572574827) (lf 69826572574827)) (lf 117656804573195)) (node (node (lf 85772310036618) (lf 1035926878798266420) (lf 85772310036618) (lf 85772310036618)) (node (lf 6376005711) (lf 134700240912392) (lf 6376005711) (lf 6376005711)) (node (lf 16577781975) (lf 8781325796003048243212) (lf 16577781975) (lf 16577781975)) (lf 1053947873035026443)) (node (node (lf 129204361732267) (lf 1026926274868150330) (lf 129204361732267) (lf 129204361732267)) (node (lf 48934106505241) (lf 137998776008726) (lf 48934106505241) (lf 48934106505241)) (node (lf 3260687) (lf 84668301492250) (lf 3260687) (lf 3260687)) (lf 128652189614186))) (node (node (node (lf 1400971) (lf 128653330300956) (lf 1400971) (lf 1400971)) (node (lf 1581209) (lf 8855491103254022799424) (lf 1581209) (lf 1581209)) (node (lf 1892455) (lf 138001460478000) (lf 1892455) (lf 1892455)) (lf 3277151)) (node (node (lf 29139004497941) (lf 981879285223211052) (lf 29139004497941) (lf 29139004497941)) (node (lf 56630687899719) (lf 128658162139236) (lf 56630687899719) (lf 56630687899719)) (node (lf 1080995317645164718) (lf 81369766199304) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1116978478555529244)) (node (node (lf 846763051944411276) (lf 7379562420672666271798) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 53331750395977) (lf 138002265882632) (lf 53331750395977) (lf 53331750395977)) (node (lf 2105589) (lf 936825693676109836) (lf 2105589) (lf 2105589)) (lf 109960223506504)) (node (node (lf 1062952877763674252) (lf 15033172026) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 52232909840411) (lf 1130496975293464602) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277083) (lf 122052099637286) (lf 3277083) (lf 3277083)) (lf 864774695634288664)))) (node (node (node (node (lf 1138821) (lf 131951596797976) (lf 1138821) (lf 1138821)) (node (lf 62125695672337) (lf 1080990361923141690) (lf 62125695672337) (lf 62125695672337)) (node (lf 69825364418591) (lf 134703328296996) (lf 69825364418591) (lf 69825364418591)) (node (lf 3244337) (lf 107758045675588) (lf 3244337) (lf 3244337))) (node (node (lf 647199) (lf 8633895976193365557292) (lf 647199) (lf 647199)) (node (lf 69823350956087) (lf 9150566955237920948296) (lf 69823350956087) (lf 69823350956087)) (node (lf 16711983305) (lf 134702925807678) (lf 16711983305) (lf 16711983305)) (lf 3285391)) (node (node (lf 84023517546404981246148614) (lf 981883680853540916) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1663051) (lf 8634103167064992415834) (lf 1663051) (lf 1663051)) (node (lf 2007267) (lf 1071961172301299720) (lf 2007267) (lf 2007267)) (lf 100064618446902)) (node (node (lf 2885984291) (lf 117659958689846) (lf 2885984291) (lf 2885984291)) (node (lf 5839151123) (lf 1103486371706159116) (lf 5839151123) (lf 5839151123)) (node (lf 3187075) (lf 81369766346772) (lf 3187075) (lf 3187075)) (lf 16107233392))) (node (node (node (lf 4630585349) (lf 7379517370382741323804) (lf 4630585349) (lf 4630585349)) (node (lf 12282388627) (lf 12885524544) (lf 12282388627) (lf 12282388627)) (node (lf 1585320401457315920) (lf 16844718118) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3375425)) (node (node (lf 3288473609) (lf 9150449846254446313516) (lf 3288473609) (lf 3288473609)) (node (lf 1581247) (lf 1026943867054456908) (lf 1581247) (lf 1581247)) (node (lf 9224444023324234498250) (lf 16442392646) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3506553)) (node (node (lf 10268893333) (lf 117659824472116) (lf 10268893333) (lf 10268893333)) (node (lf 1053962173196812426) (lf 8855491124144743727206) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8523817079) (lf 7010429357724455305228) (lf 8523817079) (lf 8523817079)) (lf 126452897726522)) (node (node (lf 10847144907794593103878) (lf 8855473083357955145782) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 103367511432038939215151174) (lf 137998641971220) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3178761) (lf 882787996242837526) (lf 3178761) (lf 3178761)) (lf 1117012563684425818))) (node (node (node (lf 40133852209157) (lf 109961632350236) (lf 40133852209157) (lf 40133852209157)) (node (lf 12819292311) (lf 12885934144) (lf 12819292311) (lf 12819292311)) (node (lf 15369789635) (lf 138000118186026) (lf 15369789635) (lf 15369789635)) (lf 3244363)) (node (node (lf 10403094675) (lf 131952938975276) (lf 10403094675) (lf 10403094675)) (node (lf 55530505150531) (lf 126458467762266) (lf 55530505150531) (lf 55530505150531)) (node (lf 61030076833839) (lf 134706147213400) (lf 61030076833839) (lf 61030076833839)) (lf 10201686040)) (node (node (lf 1286173) (lf 900819985864540214) (lf 1286173) (lf 1286173)) (node (lf 7449731147) (lf 16844619784) (lf 7449731147) (lf 7449731147)) (node (lf 2039929) (lf 693631313126834188) (lf 2039929) (lf 2039929)) (lf 1116998269764829248)) (node (node (lf 1053936882281627786) (lf 1116998268757737530) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 66526963769369) (lf 137998776188950) (lf 66526963769369) (lf 66526963769369)) (node (lf 3195157) (lf 114354578571300) (lf 3195157) (lf 3195157)) (lf 7084324427007554584600))) (node (node (node (lf 81000833945388945089052676) (lf 9150566931048665137180) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 34638576050203) (lf 1080969472141819968) (lf 34638576050203) (lf 34638576050203)) (node (lf 61029808136231) (lf 134703730999344) (lf 61029808136231) (lf 61029808136231)) (lf 3514795)) (node (node (lf 99516339626131) (lf 9150620983040286703660) (lf 99516339626131) (lf 99516339626131)) (node (lf 98531217821735768226848774) (lf 128658296356966) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 202317723713616) (lf 82468069883912) (lf 202317723713616) (lf 202317723713616)) (lf 11543085067)) (node (node (lf 4228112407) (lf 8043645207327418089526) (lf 4228112407) (lf 4228112407)) (node (lf 101553901283135817486237712) (lf 16845045768) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007229) (lf 999876089399001100) (lf 2007229) (lf 2007229)) (lf 123151745384455)) (node (node (lf 3288719399) (lf 16107044922) (lf 3288719399) (lf 3288719399)) (node (lf 1126021967331868826) (lf 1130511268944838682) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3227941) (lf 107756837699632) (lf 3227941) (lf 3227941)) (lf 83571339903000)))) (node (node (node (node (lf 1204359) (lf 8855464059666025971736) (lf 1204359) (lf 1204359)) (node (lf 91882494649641645491191824) (lf 128651317035066) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 123710025195735) (lf 134703730999332) (lf 123710025195735) (lf 123710025195735)) (node (lf 3424565) (lf 999906875724726340) (lf 3424565) (lf 3424565))) (node (node (lf 1433745) (lf 900814488306401324) (lf 1433745) (lf 1433745)) (node (lf 69823216672799) (lf 14630469708) (lf 69823216672799) (lf 69823216672799)) (node (lf 2040049) (lf 1130534361105285182) (lf 2040049) (lf 2040049)) (lf 3441009)) (node (node (lf 819738705199775878) (lf 98964502691892) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 58829979623499) (lf 1035947769519194202) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023635) (lf 114354578571272) (lf 2023635) (lf 2023635)) (lf 1035927978913873974)) (node (node (lf 15235113123) (lf 126456051843126) (lf 15235113123) (lf 15235113123)) (node (lf 14430134419) (lf 1130525561656688652) (lf 14430134419) (lf 14430134419)) (node (lf 3252619) (lf 882786895523250196) (lf 3252619) (lf 3252619)) (lf 16643981323))) (node (node (node (lf 2483200005) (lf 819740902544556060) (lf 2483200005) (lf 2483200005)) (node (lf 169328347856932) (lf 1035933474257207360) (lf 169328347856932) (lf 169328347856932)) (node (lf 17248821457) (lf 16844898342) (lf 17248821457) (lf 17248821457)) (lf 3522881)) (node (node (lf 14026940557) (lf 8043681230626878980140) (lf 14026940557) (lf 14026940557)) (node (lf 4765294659) (lf 1053968763756265548) (lf 4765294659) (lf 4765294659)) (node (lf 15906726117) (lf 138004682096710) (lf 15906726117) (lf 15906726117)) (lf 3416479)) (node (node (lf 32437673631771) (lf 126455917625396) (lf 32437673631771) (lf 32437673631771)) (node (lf 44535388921869) (lf 1117019159881777254) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523800679) (lf 7674512144379207122956) (lf 8523800679) (lf 8523800679)) (lf 136348502523962)) (node (node (lf 1400875) (lf 1053942376819408950) (lf 1400875) (lf 1400875)) (node (lf 1108007568553951382) (lf 1130525562193559572) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3293449) (lf 936831191771381782) (lf 3293449) (lf 3293449)) (lf 1053968765702455398))) (node (node (node (lf 9740205143286557491204) (lf 1026906483658948636) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1581239) (lf 1008911878103760960) (lf 1581239) (lf 1581239)) (node (lf 15504007331) (lf 1130514568553513002) (lf 15504007331) (lf 15504007331)) (lf 3277139)) (node (node (lf 14161207443) (lf 8412679162496524402732) (lf 14161207443) (lf 14161207443)) (node (lf 125907571875973) (lf 14630764634) (lf 125907571875973) (lf 125907571875973)) (node (lf 132507192090831) (lf 666609712007053320) (lf 132507192090831) (lf 132507192090831)) (lf 1116976279532273688)) (node (node (lf 1946329101) (lf 981884780365168694) (lf 1946329101) (lf 1946329101)) (node (lf 14027448523) (lf 16442064904) (lf 14027448523) (lf 14027448523)) (node (lf 25233924184) (lf 909804095509151756) (lf 25233924184) (lf 25233924184)) (lf 13422362635)) (node (node (lf 26941055131661) (lf 1008916274136809530) (lf 26941055131661) (lf 26941055131661)) (node (lf 12691900407449987383320) (lf 1103503964563554326) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3227927) (lf 5905973286) (lf 3227927) (lf 3227927)) (lf 8633850929201975492632))) (node (node (node (lf 6346382602072256233604) (lf 1026906485403975708) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1414162721943142426) (lf 1008916274136842312) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 135255904018658) (lf 16442392624) (lf 135255904018658) (lf 135255904018658)) (lf 3424613)) (node (node (lf 810733705035423890) (lf 9150666019036560490540) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 48933166964805) (lf 131957099724906) (lf 48933166964805) (lf 48933166964805)) (node (lf 17248952559) (lf 84667093172232) (lf 17248952559) (lf 17248952559)) (lf 1116987274916986924)) (node (node (lf 15100780697) (lf 8633941017687197483062) (lf 15100780697) (lf 15100780697)) (node (lf 132506252353737) (lf 138004682096648) (lf 132506252353737) (lf 132506252353737)) (node (lf 1720444884563640414) (lf 8781559983183671934988) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 8456339467)) (node (node (lf 4228243499) (lf 1080981565829988410) (lf 4228243499) (lf 4228243499)) (node (lf 745549) (lf 137999044771866) (lf 745549) (lf 745549)) (node (lf 3211559) (lf 122052099489840) (lf 3211559) (lf 3211559)) (lf 8412580072309605793816))))))
set_option maxRecDepth 524288 in
private def p24582 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18a40498ed718fa30dc47788c118ae06641028051049206d430185a30bc218042cf85cd172a018c76c8117013602c45b04ed986b631d208bc567022e3a7c5f981751c96321276bcc3711de230462b8199040a014412481b50c06168c2f086010b3e17345ca8063016a0d4404d81171d3e2fcc0ba8ed719093a7e0368e9e9daf018c1a886050b4e193c2ff859b0caa23b41b28c7918ea12a419f82c5064d23b61a880510ace10b41d28c8118ea0c0c23b82f6822f092461b8051179e3af40bc8e9311ba321406180d711da2ec41d28117025a320276ac0c301963a4c5f74ed380b200040894ec981760d44764421f843e026a768c07504361714767c6bd0c293b362ef8ecb8d56173272bce5702253b2604d84f5043f174410f86198b4e1862763c17102ea2f82762c00505e53b0e032806717dd3b0605d80b716e53afe03580829d7b2fcc0b88bce9d772fbc0b88bca9d731aec2ed4eb780b2026c47fc8ff0b6d3ad634b85ee983330645ab83011839024e0498eb38ada15ac0f48eb184121f72757c1f700a2026c74b85cd055a167c1528601049206d2754c13f055a09241524ea780d602020e2c1c50bf93a860b881129d37058c46e4e998436396c0da4e958d7617f2720c6bd0bd523be2b6856b03e123b62b3842d1d52109a470c6bb0c8d237e35e85ca91bb159c3f0c06d02a11f7615b82a68e03035408f4093918231ac0498c8903ba30ba2ebc5e10d2e180a24bc11300b2176c0e2c6bb0b6d028e35e85d681270adc15282570ace028c47782b7054a024c4608c6b05162f9474a826504c6150447687dd0b0238ec71b40a3838a0a9412b88c118d6028c152856511fa22b4049849711be2f9474a826504ba098c1c9890311161f8429d8e370452390435686c30d4d07164608c6b01460ab44608c6b115a159447e81c50e02019c0498e9b191123062b2806f1181028e75082ad0126159c03380a319ba23740f98c531912014447048dd855a0aac1248c5300a206640fe81b50bfa165c3098c891d32086a051c06711ba024c35080a3055609246298051033207f40da86010b3e173404d8e999d323222051c5670aca028c0558e9f1d4d3a8675088dd8126159c5f288dd19ba3ac415380ab041210b463583a51d2b3abc06180cb1d293ac646e8cdd17ca013c0498567055a3acc0f98209191231ac03388e191c23a767258cd09ca701c472948dd97ca013c04985670d42104446e806907de301403681551d3a030c6358eaf055a3ac4759c25f05553ac6036856702a2024c0f98c891d2e02cc0b18ba09d5f013c15282a7049207cc08c8c531d5b178c0cc81b51d57169c30248dd8816104420485670aca149428d8cc900e20f1446e83e5180a05440aa802906723aa60558185054d3a9e60283ef066a3322752c6c50d1f1afc3474ea38c0a026c2d385d09d43095c1524e9f8ace3a7a74ec565118308240ea48259c963372049c093180a05c47468be481270234044856700da05440b0815702c62f0c5d0803900ea17142cd8615012a022404982a7055a086c644413f833206d2049c0950126159c05180ab04123a846298c8918d633740cc842d08520e9409f82a5049206d430185a30bc2209460281550186036c06b8be51786045c0968cd8904b05c412b8be4827f025404680890ace0ab4751821b180a184c2cb8609030a071c0a1813f1049125e2b38497054a0ab446080a3015607cc1048c53191231ac028819900ce3a74044821b0c26165c30481c71d4233742148ea3180a050c09f818510493a8e2b3818502a13a862b3817902ea2f946028e9f81b6055274ec2ad1d37159c4708cd11c9633743508e971d3302dc5bf4e9784363a3e04d8e818c2623fe35d85c891c302ec10d86130b2e172404d834d197d230624b82aa8d430d6465f45af8b5e1a822dac5371d02160224bce8f0aca126447d8e8f092e125447f44978ace3a3c47689030516125c292851b118213dc34d85b50d1a1b042c285810812104428488e109560efc1f7811d1d2b3a4c60248c1918233641818cbe892f125c46c4e938ace3a4603681549d1f0a2c46d8e3d8a6e38f246fc8df1d1b095c31448df97ca3364292851b078232fc1d588de8c530adc15245b38b6618a2737ce6f0c553a2e73c8e819d021b02744c5390ab13a1e29b85829cd739ac3154e8584823a0e357861d8d7e18722d6c6b10b5a18ec1574e818b6a1ab42ae4e7f8a8a0bbc1db4e7d8a6e157273dc5b50c6d39e62a185829cef16d431b82b09ceb0ac41298e738c6e189636186248c3f187c15885ad0c7539c63608e6f8d86186a736c2270481179e08782528b6316c42f34e6b8d861ab2734c5ad0c4e094a331c6c30cc5399e359861e9ccb08240e94e6384320ad2730c57f09ee0e3e36086c30d350e161c280a1071d397e2a1829704a1397600c802905c5396e2fe86bb0c253966140857a9caf1a5c2f04e55814a02a40164e5386ca0ce2728c3690159393e2b28a1e8787191c35d865a877b0f0c28f83bc887f10fc2bd4e4d96de0fbc5bd4e4980e20b2c7244e4b88760d842144e4986be0cc2723c2830af539162ad84671c871abc33ec6bf0cf9390622385129c7f0dec1c080ac9c7b156c2c08e3b8d5a38e636186c09c6f14ec1e8855c9c6b2b9c1e48acc9c6714f42ae4e31842a13ea717c22f051a09e2716c2ef0621) (q (ReplayFast.packedGroup 6 0x75c0138e929e3b2f2c1268c32937b243431586c30d5a3c7414889bc9e3b2cac1458f1f1d3e3c8a4dec565137a097c1328a73124a29c24dec565137e25fc13889bd124b14dc2ad490d9e3a0a2c595827f045e08a47918e9f1e3e0a442b2890d0aca249412e897e9e47076c2b28bef00de075c0ea801b013e2fa45f981e301062e1a595cb2b17d207745f94b2b8aca3c8c14c828d165629ca792c1bf1d3622245ca81e118212cae2b38565164601b40a8818507fa2caa791c28b1d3e3c842b289a09e43149c28d825a9e3f149c28d856504b626fa78ec27b04fa08bc11481c11e2b3c546068b649e2b159c78a8bf500da3a7c5e881551d36035c5cc8bb3016204ac78d804d00b216dc35d85fd027e30e20b3c06d0ace059a78dc06d0ace00c40198b991766059e06b816702a53c5678482a70aca243612f826912193c2610681169de708bc14c827a9dab159410683631d77140427646c18d861b047434eb3845209ec758c62b0d861ab42ad4e4d9c9a2d4a209c34906ce0d8c1b484131d2e02ec6678cc107de2ff2209c1430826300a757c5650c053aa61b180ac9caf07d40fb8c329987085c6584c1986b230fa606c117041a1f72301c4f1091613b210fc56509d213c42798349043d136672b80510b9e180c04d84d9037923ee04d88df0c15222644488fb17212f4e03782090aca07540ec81db03263aba5c5c051027e3c240dd4b2d9d9604fa54dc6ab0c0129be5e58bad16ba254609581129113078c0ef8c0c8fbf1aac2dd459f80a222222cdc4a91885084e027809b1d9a04620cdc5670b35045e04985670aca045c0fd8e8d0426066c6218bc91e2a01c40278c3f06b63ac46198067056e0a9412487dd01560ce40148e9317da05c4065809b0b9a167c2ef81190b370e941d9842d189d165e05d809a88eb1b0c315419b80a2084c7468093022e07ec2b585690a46146c23f84750b36308460e8b570b2e0d6c23b87df0a0e309427a83051536169c24d84a3036e06ec5968b3b0336093c72247df96ae307402885670b4639245c58c191de5166e0498117042601440fd81950b362dbc78c8ec5196202dc0db85a70d2b0c1c661459b80e2159c2b287dd01560cd22cbc0b701663b042d18b4888eb01440fd856717b22f1c5a88bd7032a02dc1ad8477036e169c182830117b639245e942178ace159477e4213856e11d43ef8eb30332024c254805106ae01a408b81fb0aca0a941248265027e17fc300859b0b3e182c34a81c903ba084c10b8a7114e629bc26e8537092a11c47228a6088eb024c75984a91e361f7c1ab8069022e07ec23a81710b2e07740ef8be91d362e2a2cbc19900a20724304860b0b2e166c30985ff1d52086a23ac19900a207ec2b28eaf013607742e485cd0b2e167c30986011d7a04fc23a824904960a94156827104d208842698951168608fc741ce830ab53ace04981171d1a01a41ab87df1e363acc78f8f1d11823b5402881fb0fba0adc04f80ab054a0924131818d02ae3aec74d8b9103c6303275dc0690ace3aec5f7809b0b9617342cd859f0bd6177c0a3811907de0e942168c669e3f230405b8b5c9e3b230478f8f1d1d753c7e757819518193c764608e9301ae2eb446e815700a207ec2b282b71d360a945c88249007201d42e185c50b2e166c2fe86150376087426684d311f93c6e3ef80931d1a045c78d8eb117953c6e03481fb0ada15ac2b281bf095206645a88bc703d202dc0ee8f07039223f4269860b1d9e087247dc1dd1715222601980588fbf024c08b8e8d1d6230cc2548bc90ada15ac2b282b7054a098c132825d16b607a460481dd11fa23ec45487df111214dc09582291d0b3a142ad4f19988611dc6584f178d7a1712747ce8f04393c5605d80b3188e168c5c74f1383ba3022788c1dd18413c3e124813e9e1b2fb423b8bf89e1738e433d4f0988ee3172783c06700a2066475e8f05839217fc781c6bd0c153b2e76586009e03014475e4eff899e2c7a77ec07106693bee04d80771df3172435d85c29def011c0414ef58aca286c2678a149de700c42d3805d036e16dc00885970c8e0bca778c0711ddf0d7c19a4eed816e02cc5a445a386be168a762c35706b632c22d5c651013616ac2e945a78bfa18142cb85a70b6e193c7624eeb8b9a026a774c25705553b9e76081fb0ace3b0c5f78c5d18c22d741ad84f5163a285c0a18ee5813617242e685970b3e16dc3258ec59d8a0172771c6ab0c953b8630286710c9d3b7e0288053187d2cde03381fb0ace159476f835109ea2cdc58e8a170386087430985970b9217f404d8ebd02862fb276fc567188e32d475e835b0c0a169c32782f305ee0b141d28cc106ca10b276dc1b71db3064c0ec4ebd833206da08bce8d022d23be1d38c8091db076c04145a380d6159c2b28334822f23b40578089022e024c61b820500a22f3c7588c5703322d8474d8ebd17e606d406586030b461784089812902562ec415b8169031923b608b806b186e024c76f8eb118ae1f7405588ed11de3b6a476c199040a014447681b708ee31d2476ce9f17e63b6410280510ace1804302859f0b4e1734327809b02ea321472588ed18f93b7e2b2806500ce2fcc62b8e9304123b7601381d89db73b641028051013617342cf86011d7a3b5e0288565036a04fc0c98c570412076275ec2490c5123be74d8ebc822f) (ReplayFast.packedGroup 6 0x159c1b4842d074a01342b28ee5058a0be4178846f060e13c41058c629dcb317c7978c209d8f093410945a39e5a0f947a18cbb1e92168c6548c9b1dca3a347634ee599ba313c100835b00ca01340cc84771c9d32a62d1806502e609dc65445a3816202e42d14ca999ba080465485650ace32ec1ad8071190a3b947a68eef199d3d362b4856b0aca0db427a85071446135450e4f4b825204927a4cf2d07ca33747a18cbb06b601946338c4f040a11dc7a68f49193605cc7a54f4d87ca02dc6424f4b99523b9465d4ca98ace32ec1808305195239246674f49809a159403782091182313c0ec82ab054e076c102819304920ab40da85fd0d76184c10d8c849e2b01c42b385651e820af419b4c9f8126327a656c04d197e3c546564f47809a04fa796c5670aca3cb47a14f458fbe18327a1c3e507d6331a79fc34b009a0b1479f4f41809a3cfe18282f29e7b04fc2fe85a71e6f1aec23786131e6e13a277bc1db1ded30ae0268c4f04063c946154b95816e02c45ca4f3b8cb60dda79ac56500de0764010856d0ad6159403781d51e6a02b279cc3a50252048279bc4f304411f363e680749e6b02fc0f84f3380de159410581d90056159c1b383389e6311bc7274c21809a330405c8c209e5f0d8c75dc56504163aea796c07106ce0cd2610c3051886080c6108f25813600d47924f2b99ba0ecc5f245a3973e168c6674f2997ca327c06582770295174e2e9809a9e4f026c792c5c90d7616dc02e4f2382560452790c4a90651178e0ff85e29e2b00dc180805c864707fc13b800f0022052c19181cc9dcb01347724f058766084a762cec5197e0d4c6644ef98b92026a76cc9d303f23162769ce8101353b2e0cc8e4e9d033a041104ec986b23242751cea3040a081c61c4ea398a6080c64f4e7b8ace316462f857d07de2c7a73bc4771d79393e75181b68d7f06ec72d82208d531afc35485129237159c48d8a5d851a0a5c50649cb8ace25dc52e829913952e1e0268b86854309dc1504bc58fbe185a5d2c04d00c12e3e1d2842f084d2e1e01a8058965711bc27849d383fe07d46374167806200cc5c781671755178e1038c6a892f01342f186710c0a06d40068003092d178e02685bf0bc63b4a350c35d0d4126fe76581ba9237159c4d888ff8522257a46fc35917ad22a6637824d179d1fd6009809b11be1662308c6710c211f3e602827718d5194631a86508f9b3be404d47cb8b96026a3a8cc5704ee31ba3a7c60905691cee3ef85c68e73019c0e3472385220aba390c17902ee3a1c13d86b18d8a18b635f862c8c571a5c3074609851e18ea2e1c6710b49104e04d88ff00b50c7673b862a851f1acc35841cb8ba2026a0e0cbf51d3e2f420a8c2290481020e0418c0d03820c740e58e9f17a2013c63785670aca05540a88e9b004e00a406b815717322ecc03180b3007201d42e285c30d7a1aec2e586150c120a3c0ec80ab03e6082c19c821d193e324c27a8357192a026c725817919350a3e5cc806318de31640fa81c9033230e20e5ce9f0ada15ac790828f1d3607c20e0cc0d0aca2fd420981cb055a2cac0e08e4e8397020c6068bf508260a3c2b6856b03d230345fa841303962fcc041856504162fb460280510e422c0c0fc85670aca0a6414d857d0e46300c76486fd9c962ff2209c1cb17e630345fa81f9010609245f6805104be104c1058c0517e607e42b385650e421bf4539829b0afa300c7258bfd0e9e3b22390cc0517e6159c2b4856b0aca393c2be8c031c962ff428384f514391bf62b282911605104e0288bef1d860664782813e8397072c5f6428f8aca2e1c45441cb81060c740e582ad04be09bc147431d8ada15ac2b2806f00d607b437e428f80a22fcc6068bf503f2020c2b38565063a0a3c39089bf0e4626b476c85fd0d76184c10d80af017602b45fe84131c9630142be8c02851f0c746068bf5010615b42b585650532093447e87cb051d0c766068bf5010615b42b5856511521ce44b3824d051f2f1408f802703b207a20e5cbed00a22fcc6068bf503f2020c2b685670ad615941478e4f141222a439e873b13a60a5c4b38ed90c0a180412e82630ce21aac48d87f50b4a18340e58bef03b200ac0c981f1017a06340b48ba5066e279407880e917f60c74009428f981a39ec02a8bed17e62fd4041828f016e2d4a147cb2b049201440fc85650ea20a4414787cf1db218142fe86710d761744309821d09e63c543e6809a9e2b15941a480ad09da0304602835117f93b6602885651db11d4602885650ea2086c30b86ab0c023b6609f81b51db22fba73dcbed17ea149c28d8565178a096c1268b2b12cd2e1e47e8299112d2cae2b28b2b051a0a645394b2b8aca26fc148897e91130abc73d862a83830a5c4b34083810607040ed8f1f1e4a315a0e0c1db1e3e3a6c444408397e607042b2873d03b62cac04f8be903ba078c5f78b8703ae006c0414b2b8aca070439e81db03aa2fbc0ee8be8937b13cc274490d8a8210342c141c1981a26f46378b2b137a2fd40ed8f1f18b20704486862b0d86186c0ee8f151e3b08a411f4b2b937a3c741248b2b03b63c7c62c8c1503c23a6c5cc4f1f80da159478f4f1d849226f45fa8b2b9e120aaa4dec1db0aca2cac4de824905320a343e787cb14e63c745f781d7004e2fb4126826f023e2f1278ec5650f9e076c74f8f1d1e3f))) (q (ReplayFast.packedGroup 6 0x11bc1d284e9043e13cc0e18379085e3da22ddc0ab009a31e416282f107663ba45e742238156127415382ad06ce02941828065009a159434681d503b6305447781f71886302401a805d0b6e16ec35d86ab0c8e185c79f8223137b11bc4de48ef809a31e460882c5006a01742db86bb0c8e23bc1784c158aca02ac0528305054e0ab434681d503b6013404d85cd0d56180474b89e581560aac12480a51dae30da346c04d0aca315c61981f701363b9479b85c8893b0da41828065093a30ac64d449d86ce02ac1828065009a32341d88c3918de30540fb8f248763132c182836d041e019402685670aca3cb4610809b058a17242e585a313ca1aec35e846f07620e9c32d865509d20ca4279844d06f212b4206868d15321b0c24e86ad0ab22ca2646c367014202ac052830500ca01342b289d3013617242d186bb08de196c27484f306f20ddc7b08c9318de0cfc19d8e8f17323bdc6464cc386920d341a58cc2994f329c62e8f6d192232ec7b7c56704ee15f45064f6d997e0d8c65a4f6b86d20d8c6674f21878210b2654c20f00ca33746338ca9198e0b147904f698ace2834501840d13f93d9e0b98c909ecb052c000805c9ec705cc0ba8c9a9ec3083c2b389e504ee103450645a38b9a1aac32585cb0d7a17ac79f8f410b46324a4dfc9bf01353d7e0fe813e9ebb333464d4f5b8ace0d242b28efd1d890c8e13b83230292101c19246498c923d6635e8654966f01341828b369dcb013404d85c90d7616dc02e80031c9d10762be841c966f0bc417b82bd058a3d4478c8cc893cb01342e585cd0d7a1aac2f5864b05e2168e0b9820f00ca003c162814b04ee3b92107c5a313ca083a197c5671c95083e59b8117065e083c6484f5781363b3408a4b37865e2cdc63a8f3183ee30fa59bc20f166e0cbc64886bf809a159410682a7055613b427882ad049213cc2378c750d7e30fa197c32f041e168c7988117199b159c6664f538aca07cc2768501188e07dc63e4f31865e2cdc7984cd9813617242e686bb0d5616dc3258cd905e13cc610785a30ace3abc1068ccd9c963252197c305069a159c2d18b37085210bc21683a5041e019402683c3193e3b9c66681430136109c1974ccd8a36148c23f8f3119990f0e182834d009a0f0c0f9820d0416316461c819918960bc415e82c51ea2324a625c5650c8e193c35d86710cb618141bc81b709e611bc27343c3869a159427684f109e611bc1e1469586b6159c21683a5009a312c15e82c51ea23c6434a82f69ea3159c2b28f4d80e20ce2625c35b0ace10b41d2804d05e20be41838477189533361ad8ef507870bdc1e18378865f0d6c2b385650b9a1aac32582f105ee0af41978f18966f083c2d18369166e045c6484b37841e168c1b48361166e045c64a4b378b460da41b085690ad6141c1078c9f1e9a080418283650692019409e804d0a46146c2b2847f166e12a4213809b0286285c50f84d314392cde0268c791e322cda213c5cd0d56192c2e486bb0cb60c140268567058a3cfc1788477074a30dc21384f519993d362d1836906c215a42b58507060a083c64f8365069202ac052813d0a46146c2b2847f1d3a07540ed8f110286285c798c4771e9a30da50bcef5142d3c467738065009a3d4c63c84f51d1d3b9e0fd8205186d3a760268c57186611dc7734ca786c232d2107c5a3041e279605c80b70643159c7258c7c841f168c2b38565066a083a18cc3070602329a107c5a3041e3c446588e9d041e09dc2b2831906422792788c56706a60d347a8420f841e3d5a765c04d1e613366002805c999b10bc1bc420f841e3a740ff806502e601341f58c4306eb3c64765420f9d3a07fc0328173009a026c2e586bd0c1609dc1078c4318f2066478881c6841f3a740ff806502e6013404d85cd0d56192c2e586bd0c1617ac2e486bb0cb609dc0df828b0b46159c2b2832306ea2e3c66c842d041e0e9417882f9060e11bc273850119990dd60268567060a0dd4178831f074a0734216819906d2314a66cc04d0ace15945c7842d074a0bc417c830708de13c466c4b8f86c20da46684375809a159c18282f1171e0dd274ec5a30ace159474e833580e20cd27a5c0710ace159419ac36506693a762d185671d3a3d2c1a883571ea3392c6604f4b9d3a168c7a88f4b1eaf0fac6584c1d80de173435586010b921aec30985b7040e01342b28c751eae076c0eb8027032606d460e8249049a2e1c5eb8129023d3d5e1038567043a13d47258cb49e9701bc103806502e6013404d85cd0d56180432585c90d7616dc2b28f5318863c640db81bb032600440018249049a076417c805917b2029c1d28f4a9ea70194026809b1ea63d562e486bb0b6e0134604803500ba0c1c6254f53858a01bc026809b0b9a1aac32585670aca11dc17c83a5085a02ac0ec81931c9d3d46103806502e6013404d85cd0d56192c62f8c3318ba01342b382c508ee0be479f83a518c20d842164e9d8b46318c2b38cc91ea20d2c74e4f5185163a8c0b98065009a026c2e486bb0b6e32fc617cc2f060e3362617c04d00ba00d46174c639e5a3d246314f4f849a125a7a4cf43196231741a58f2f19693d0e1a9834d18be3cbc6604f2d83f2080c61b4c6386d205cc032804d0aca026c2e686ab0c9618046318c5d1ddf3b6c1058b2a9db701342b28c3f18ba01bc1058eda98c7) (q (ReplayFast.packedGroup 6 0x25603f8c9100fe30fc03f8061084e019402683b11d46026c007820f03ae025406980a7013e106c65f40938ace159426a84d30126282220dc5cf0d2e19bc2e486bb0c26159c293851b0aca307465d857d1646106c266842f04420ab448d825b027206420ebc07f18b9034e037809b0b921aec3098565137e393c12481931236075c0ed821a812b01bc007856501a501fe030842700ca01341d88ea30136173435586010b961af430585eb0b921aec2db800f041e168c04a807f04ee30e473b8c9e80ff146c291847f041e01942b385651412283439a814b0292281c00680c702ae13540e38bc3195a076c0ef8049174202fc03f40958a360ec4291847f1d460184213800f041e019402685670aca025461c8c59193e01bc23b8b1b1c9e2c7c0c984cf03ae076c747409580c20ec42138065009a3a8c04d8f55041e01841d885a30a36148c23f842700ca0134751809b0b9a1aac30085c90d76184c00785650c8e1a340378f35013e02542798e8f0442076c48d81d70492064c0da40958a36148c23f820f0ace159434a8477012a16ea34ac20f00c2168c032804d0136172435d85b7195a0c4c1c4468d8ace31ac5c58477140e0a6458f4647841e01841d885a30a36148c23f842700ca0134751809b0b961af432a800f0aca0294055836106be191c069c1d901a60752323cc6b195211dc73d45a38a36148c23f85670ad215ac2b28c470a0e334423b809516390ec603083b1084f05cc6668f628763109c1d889d3001e083c032804d0136172c35e85eb0c16168c61c82770296003478981c68b471734355860106c601342b28ebd08de121e28084e68763274c0078061188e32540cc8173076207746124427801e01842b2842706c63cbc7a98c5902e6191c17d850109da027c1c44427801e01842b28c4718c23254101806f041607640ea817301a7064c0ed83b0801f003c08b800f00c23b5463e400f98ea31bc0b98065009a003c644820701361734355864b00c2083c6448c7d07860d8434a400f98ea31bc0b9806118fa3cbc62b800f060e3202030ccc300c1034613b824d12bd024e148822080c303441b685690ad6024c2838061041e034a1d8c065009a026c2e686ab0c02083c74b81b50492246a069c5230a3632fc23f842681a3018463a409380c2024c63a80d11e621afa068c20d05560924032804d06d230fc65d81f702ea2f4c04d8b2d18b9024e0308f6700c232440308c750996083c032804d0ace15940fc809b0b961af42f5809304ee2824506814b001a034c06883b1140e113429f847b0d521a1a1d8cecb187d024e032804d00c231d40fc809b0b9a1aac300809318ba15947774093841e01940268565014a02ac1b48f63187e3244101809b0b92173435d86ab0c261804049846f09d213cc747822103b6246c0ea8249027e3172049cc3f009a3af476d406186da083c2b385230a3615a42b585650762141c030809308fe109c2dd8c3708ee025677f8b1a80c30db42b4856b0762141c04a820f00ca0134291851b1d4611fc030809b02e6327c2138c6e80c3146c291847f1d460db42b4856b0a0e0c142b385c90b9a1aec35585b70c96180459b83a5085a0f0c2138f2b00aa0182213c4f50b7501861d2804d18a63cac02e8061000604a40da824902490f0e28d852308fe159c6378c37191232142be8477163d0ec604a8305041e159c2b284cb07620a2c10684ed09e212242438a991c7a2a5a1d8c0950ace0ec40b98f63085a10a41d2842f07850ec604a830500ca01342b283b113a6026c2e485cb0b9a1aec35e86ab0b6e17ac3258601084e09dc61c8ee5027e0174030846f0492001409484f105e2029c1d2810f024a2f42007c065009a274c04d85cd0d56192c2e586bd0bd6172435d85b7037e083c2b387510e66052c061800f0002032c178805b1e722f3a1d8c3b10b463cb40fb8c388b470ec404a830500ca01342b2809b0c8e3ccc1058b2b0b45191e032804d0136173435586010b961af42f585c90d76184c2db820f0aca30cc62c8ee500ba11bc000800309ce052c0da84f3051a08821d8cc6f18ae3ccc1058c630762321224ec37908060dda213c20f00ca01347b24223990a0ecc5e74095860a0db410785230a3615a42b580950a0e11fc24e822302e6327c2dd84f5084e31ba2ddc5670aca2c9c59084d51639109e0268c3713ca11dc2d34223812a045c04a849d044606fc032804d0136146c291847f06da15a42b58507060a191c2dd8c4f1872314c1b28277084e3c6450b4647837e127410785bb18723dbc62945bb80ca013404d85cb0d7a17ac2e486bb0b6e083c09e8ee500ba11dc0008c9f0f9e052a24ecea31dce024a111c5650156029409e836d060a025411181d503b2076c0158065009a026c2e486bb0b6e12741b58f11185d12762b38565066d088e28d852308fe15a42b585071d3a31aa04ac0ab060a01342b28369044602540ba8f63189e321415382ab055a092424e8f3d18cd127605580a50aca07640ea819303b63a62111c36901560194026849d055609241118c4f190a07dc04d8b2d1829088e11181bf0b76395c0fe8c368b77088c055849d0556092415382ad06ce0c14032804d01361734355864b0c0216ec3238f471885191e032804d01361734355864b0b961af432a85c90d76196c182820f0aca0b1479f832905e2) (ReplayFast.packedGroup 6 0x141c5fe8a1709ea0a6c59e408b88ee01a40078bf3016e0134727819517d10186030808b082601b474f80a50ace055406b8f2d187e066c107cbd7041e2eda045c06101163a7c0cd80a50ace01b40aa80d71e5a3abc1058095042f310c5ec8bb9041f093409584968337003c2b3851b0a4a3c840a440a59d362e5204ac2c506a601a4796856700da055406b80c31d3e013404d85c90b96173435d86bd0d5616dc2cc85df0c020254052813f97922eac0cd8f22814b159c036815501ae030c74f804d0332004c0198ba3049a04fa04ac56700da055406b8e9f175a2f2c1078c32811701840078bfb058a0d4c0078bf303f202dc5f68eaf04162fbc0cc808b17fe159c214842f085a0e94007804d060e0bc462586fc8117003c5f68eaf04162fbc0cc835300d207e405b8083009a159c2b281490136393c2e485cd08de1aec35584e70c26196c30084f30a02087411081b517fa070c14b830506ee0c7c5064061801e01342b38565014a02ac1a4836306d201840a4808b1d3e055401380d703b2085c04a8cb117ae2edc034803302563ada10bc9d31db2315a04ac0ab0aca02942b3808b02aa009c0ec80d701863a7c007836902920d8c0308349009a3cb410b80670136172435d85b7043e02546218bd9041e2ee210fc061188e2f6c5de820f8256167a04ac2c506923cb4007836902920d8c030804d0156159405285670116055401381d91d3e030c06b821700ce026c2e686ab0c96149c28d825b0a4a0f1446e8083060a0dac107809505e211bc48d8193067e088c10f81c31d3606147b48b9e8117003c1b4814906c601841a480ab009a15945f98bfb17fa300c5fc81f900d2022c182809b08de172427486bb09e6196c1bc843517fd178e2ed86bb0baa03d22f0c04d17ca31ac6298177049a3ab421345d18ace01b40aa80d701863a7c0078083009a01a41ab84a918662eb45e5812b049a044c2f086970b9e026c0588e9b1721136600781490ace01b40aa80d701863a7c0268c6b19ba109c03386a10bc21a5c2e784d9013516ee2b3806d02aa030c74f800f02922f947958c53049a084c26cc0b109b116ae0338212882b02ac052800f0106159c2b28361171e0d945fe8cc102aa12a401381d918c1103e28d852308fe319c20a840e8b470d240078083009a085c033809b0b9a1aac2ef84270952310c5ec859b1771109e0268be51786166c6294217869202ac052804d042e30cc5e58069049a026c7668a6e8827003c5fc436b860a02e41a480ab014a0134045821717b22ee403380330256104a0ebc0ab0aca02942b38155004e076406b80c31d3e003c04185270a36096c1b5836503ae05dc5f28bd909522f2a0ebc5e301720d240078083009a109c20a80670136173435585df03ae013423b8be51786166e1268950884f146c291847f01720d2405580a5009a022c6648c43042e2f645dc819900ce109a1b5c565014a159c0aa802906da0cdc1b544d99d362e82213c24d025613644dd441598d611dc619440f98d630cc5e5857d049a26ea1e1c00f180a2fb423b851b0a4611fc10380b906da0d24026814906d6300c2be87c701361734355864b1e290ec60958058841f003c1b4814906ce0d240528567041e2fec6638c431d3e05545ec80c3049a3c12190c2f1056723842db4217801e159c2b28bfb18be3b740aa420f801e020c18f8094829305dc0bd8be11d3e300a04ac069060a01342b2808b013611bc2e484e90d7613cc79d408b809a01a42d58f3e801f3034007407f856618fc32086a51c61003e107800f016e02e403f8321078631d203fc00f017202dc1078567012a0d8c03f8c6f04ee1ccc61b808b0326257c454826f0fe6047c06a8c8102622ec2045c09506c6003c05c80b700fe31bc13b820f015e30dc044808b00ca0134293851b0492096c09f825f0272109a04ac00f00c302e405b8c7c801f018408b800f00c215941a4820d0c0501860078061012a3b247ae40958762159c72582170ace083c04a82770e660ec40078c4f0292257c0c9824d17c209bc3f9811f01aa33540988bbe829309dc1078c4f012e0264032804d049204fc12f82630c0a19c42f881490182055c0c64217801e0d241d88217012a09dc1078567141a003c2078a03082a27f41aa8c190e6603042cd895f032609340c2818b04d2237c42387f3122e047c07780d51771166e10780970132019402685270a36092412d813f0236097c213c6050ce206342f881570291106e0ef88a48763018465a800f00c20d4c1ac8cc11e96333a0c9c91b1395025604a8192865f159c41241939eb6003a04ac00f012631741ac8f431e96319a049cf331e9101fe63e8ebb18ad003e03f81170aca01fc1068061001e024c0fa8095188e0d8c27684f3054e0ab4032804d065e313c0ba8ed2812b003c04981f500fe08341558249054e0ab40308065009a159409f86050bfa19c435d85d10c26026c110817509e63dac276409380fe083400780611daa0aac12482a7055a01342b28c6100de23040ec8c4703b6064c0fb8e9880ff0184213800f00ca01341d88ea3013617242e585cd0d761af435585b70c2617ac300807f012a32441078061037e329c75185670aca09dc50482170126075e2cd8c52812701842138065041e09dc0a580010186159c3998a0d009a04fc75e80590492024c094811f1e51)))) (q (q (ReplayFast.packedGroup 6 0x165e0b887208b2b014c2d3441d86ba10722bec34d1e8115a60fe8f0680bb013402e4059809a016202fc04d00bd016e026805a828b01940a241b580a206d203cc06300f1072603381c8828f01940a3414b80ca052a17ac05305e90bce02982f280eb018c03a432780d20c9a178c05305e10be602982f885ef014c17b41b980a206e20dec051037904660278118822b013c08a4113809e044a192c069064901de0318076839b019c0e6432980d20ca2293c6b30d11144e359862689b31acc33f432f8d560cba25dc6ab0cd112e635585f6896f1aec77c43218d760c82243c6410c7d11b63208630884f1904311441b8cee19d220ac6a30d25104e351868a881f1a8c32943fb8d461a021b5c6c306d50fe63618684867318d419c43f78c6a19ca1fac6350cb90f0e31a8644876319c434c43998ce217ea19bc697066d0de634b866e86ef1a5c33543238d7a0c8a1bac6bd0be90dae3538512867319841cc43378cbe0e62009c5a900250cce2d2801286631684009432f8b3a004a191c59900250c862ca8012863301447af42bd8196013c75042a180de399214dc0710661091e29a824684b701c419942238aca12e20ecc06f03b1074e03781d28443159c1fb421f8aca12ea10bc56707f1083e2b383fa83af159c1fa411f80aa047a092c0550249049e02a8126810b01ac042412380aa048a090c05502410756299846c838f159425b414f80da053a0a9c06d02a507060078b7a8377003c5bb41b7801e2daa040c1690101066e1068ea88327015409c811e826f015409b870082cf02dc2cf4161850207a20aacecf0c15020603580bd0101052631585ee827f18d432c409b8d7617a2010c021001e026c5b740d380c602cc0f1803b00e9034600985c30c09026e0078b6500d223740b081571d363a7c007856716c22d447768b49169a07e402781770072034c03a85c50d7a172c068809b16e60d547258b7a81a7003c0ed81df1e3e2d72049c02b05d1022e47d81cc804300840078b52804300840078b648043003c5b7800f16b601940b98f2d0042024c045814900a20d5c2b38e4b1d82026c2e686ab0c96003c2b38e4b16e601441ab8b6b058a11dc179830316ed029604d84f51d01024e010808b001e39345bd857d0ace2b7a045c00f16fd020e02881b6804315ac2b68565010601bc10581d503b207c405e8021037e3cb40b98065012602b41b183691dbe0524105856500de07540ed800f16b6393476080d3137a3a3a041c00f16de159c0528e4b027e05240aa80c10ace392c796817300ca003c5ad808b1c9a2dec028819906aa020c09c86bd0bfe18cc0b38f0f0325059e02a806b04ee05cc03282ad0542092408f80190186052c2f786970c1e23b40e3415584ee15b42b581ed001e159c726841b169105260078b60827f003c5ae40d78b9e026a068c34b0b2d0296796817300ca003c5ad8b7316ba2d8402880bb069609dc0cc809b0b961af430581c703ba2d5a04bc361015902562b3851b0a4a3c82045c5270a36096c007856716b62d445b28e4d01a1020e32a860b0bd60fbc007832316c9018634b85d8801f003c78487dd001f003c2b3856500c22fd403681550052020c19b8c928107018461c8069001e01840e08bf50ace01b40aa80d7176604ac46e8157014a3c6c2cf85b90d7a171404181791936333474d8b99067e01da041c06118de003c0e08bf50ace01b40aa80d7176604ac052859f0b6e1aec2ed85c903ee01a4061804d013604541a48355074a10b464d40618ace0184007804d0106022404b814906ca10b47a8819b074a0af41658e9f17ee2fe418c803706420172041cf2d0ace0184038800f010631d45fc8c3f016e3a7c0aa80d7041d020e0308f2d010615942b380710a4e146c292808b1d3e055412d80290672075c1af836517b6311c6688ccf078a09342be83b31351022e7968083001e01346028bf317da3c341ad80b701163d441658bf706023b942d38009036d022e007835f06ca0f0c5fe40838aca003c02683671e663d4401482cb1d262fdc5f98bf917da3b0c5f78037060202dc02e85b70d7617242fe809b1d7a0d34237848717f9018604584131d3e01840bb8bd680c301840458ea30826159c036815501ae029474f821700c23a8c0458413012a020c1aa835706960cbc66840839e3e01a42b3806d02aa035c06180a51d3e013404d85c90b9a1aec35585b70bbe109c09f808302ce2f241d88baa810701a4026809b0b9a1aac30085c90d76184c0ed800f010608742668e4f037606541268bc6827f01345e78bb10b3630da04ac56700da055406b80c31d3e17442f0408b80c2003c751808b1d3e02540a4819b03ae105204ac0611d46022c2b3806d02aa035c06180270a363a7c0528525043e3c840308ea3011601b474f80a50ace055401380c301ae087c762804d0536026c2e686ab0bbe04fc0308ea301163a7c14d856700da055406185270a36096c0528ec5012a088478f81db04450a6e292851b078a148c23f806919922f646638f1907661eb2111c51b0a4611fc02685bb1d2e3a3c23b8ef5051a26fa110cc7911522f3c111806904250256045806d1d3e02942b38155004e030c06b821f1d8a013404a840f09b2019c1ba421f8aca02ac0ec85a28117146c291847f1d8a003c2b385690ad630145f98bfb17da11dc04581491c96) (q (ReplayFast.packedGroup 6 0x147617d851d06020c1c3e547f58b9e0e223e5c023002a0b8c6d1451d99de0bfc674847985f611ce011801505c510a61b586ac871b33bc1818cec86df10bc1c68b5306de2e7c17d8b4d1a49033e294851d078103360fb804b0f96072c59583231d5611e423980cd019e06d41b587f50d5a156436f438d86de10a41838b7707191bd604182490b450e3621483070dea0dbc17d8b530152027446f838d1bda376c01a81951c0202dc0fb8b510dbe01642fb826f04c616dc2d18e9501052d466f681f7013a04a40c7819102ae05a415680811b01237e214830706020dbc17d8b530046005424587c316a22dcc70d88df1c412d4618382fb0152027423b83871bd910a65a98b9f0dea0dbc17d8429015202747118cb7071a04ec5a885ce96ef157c35b841b086d1bd61b782fb0152027437a83871b491bd61b782fb004600541808b4d1b420b946ca809d08c2363c01a81950dea076c0d684b906ea185c2dc8d9b016e07dc10d8059055a04a40c846f5813a005475f8d3f0dea078c6cd46f588061bd23bdc2fb16990dbe5cc830b061e2ddc1b7837305f6385c011801516e61dea5d0c5370afd2e665a98b99173f0f4c3ce4b9996ee34825cac2b703212e3e0ca8b2a96ef0dcc5bb836f0ef52e2e011801509860b925c3c2911d0d2dde17e830506062ddc68e4b7f858a0c925bdc01f1d212dde011801505f62dce24a82e6885302a42b3842903812dbe30e823e96d711142324b65834a11a2235c46b05c9187e30f81508c4f004400186268feb042c08387f496c3131c2bd45d1844e17425aec303061e34125a9c27316a52d6e213867496af2f1410e45a380aa36fc711824d08ee384c2d18e2a96a709c404e81908ec701543b18cf30262361a3b1c12f025a339a1e5cb5307961e9c1ea876087970f2c1e7876296a71b6c36883c70db12cde02a8d2919f60eac691471b84c21c6c15b8b368baf14fc2698e60823306f42eb811896a302740c88283031d2d36054809d070d2d262e7838c966f015467d824d1a292cb61578707890e1b2a36ac7070da9237e054809d11bd2cae0fb859c8b2b16540414b2782e205cc73a4b23857e0bfc1784b21840a020a58fc2f30132020a58ec2cb05352c6e1f7814a9533013c0bc81ca952f192c2af4a6f88821aac71f4a1786ce12c4168825a941b2b6c1ff8aa8941304f413d4a07927a21ac07788108e0f1ba4077870694071abc33e846493fb154c29749e58b2239624e9c44708c9272e1cd83c4937f0b6423249bd8aa60eea2c3c4470b0e12aa4a8c4cd089a12aa48dc2dd05be00b234fc297056117be038806f0bdd136626c869e922f111c2338427884e1a0a47dc37109ed23be038806d042d23b616287f491bf14041c648dd9c721602460c1a51e3922a62658580914b01ac03781e6908f119c412c3fb0c411fce357855a8e17089c07782408dd701ac036816e8daf0a6471e45e78dd61b5c077870a8a9315242f347dd8b5e13da317c4150c5d16ce12985b30ab51f3e22384668ea314f43a847c79cd21b1a3d6c5b304a51d46129855d0b6716cc35c473b80e201b41cd820e8e6b14f4117828d1ce914360128192876f144c31d82b0833f142428683b6833b06740cf852e8e67019c0fa81ca8e430d4c16282f90c920ca2380c051032a0c8237ec357058a11dc17c435580d20d5425b46c3840605ec77546c1832a06a235fc53f0b011af636086ac8d7711a4359ce430ab51aae02a83bc8d4f0ffc55346a58c7e12b2351c4f90d4316bc35a46998c9638ca34bcd41025e34aa19fc0c1017a34fa03bc031067e01da34ac4771a951a4e39d80748d23010407a468d80de0824056468b864616e2344c04f1ead05560fa821b02aa1ce2342c1f5032e07740e4468181b6049a33fce670c7519de14c8e8a8ceb1114233467388fa0fe433d41038736088207fc103003203fa338c4cf0b0119be25e857a8b0f119426c869085d7161c2bd42e185c20074175466b808e0b2c1714427884e08fa13ec29104f919a62c6857a8cc3089c14b82528cbf1024743465d8812088232dc455038d1966357855c8cab163c2bd465388b2115c016464b8c120ac2323c18301591916114827e8c8301a403384ae8c7f0a3c3484635851e1572257c447095d18ce028864f1dc63aac7758009010518c60238ea68c5702e405880b71add189e17986238566017204bc0c1012d184e3078dfd061a37da307c301060e37e2305cd7f08ee35ca212c4250c0b0e6c0eb460381b6053a089c177049a044a300c39b083e075a2efc4bf0bbd03860a787e101c2075a2fec0471d7d07fe32882f08117019c0ff8277011517ee1d481148bef06545c381c5036917d621d8190868b00c4185834500b61cec03b45f180aa02b20a2c27702e605122f7c45b043d17ae15f82f0833701540cd45e986d2172a2f0c20d1ca1177e22a821e8bb708a413c45d9868a01da2eac15901e9174611f861d0c720aba2e7c5050a0615ea153c09f054d173608a8eb90ba9172e10684ee8b9303d42e2c0610661170e0cc8e95036a0a8e12482a28b7714d4298827483d713040f441e783d615e40f345a986b20e9c17845a79e8a01722d2c48705610b3e16782cd0a5d168e10682a88b3f07dc040c0b30076078c2cf4045808a02022d0cee105e5167e0318ed08b3b0144727459b80a226fa2ccc53d1d65) (ReplayFast.packedGroup 6 0xbec0118015014e0bbc1d983b50ab21adc20d82e7086e12143dc40a780ae054c0958039060a00cc18380c50f4e157c35b841b086e029c20285e282a700e40a982ff0606056423c8d1a82b3015c0a9812d00720eac0ac82ed087605fc35586ed06de10043d2419184e61eca0acc0550db20ef421d86db16a60f4c36f41538072054c69282fd08f234720a9c2fb0152027402b803903220e1c062809d003e0054217843b0d5634a40bc83590766029c36c85e502fe0fdc376841907c2054c68081591d4e338a0c8c03900ae0bec04e812908f2347417e8d25036e064421d86ab1a520ecc3c141b7836e2d320b6c3990359029e0bc83b3022900e623c80388103078c0ca81f70102029c15685c709722a6c36081b50476092413a40a783c601d201cc03900ae029c0b641c1842a0ad2053c2fb015202745cc80a6836f062c0c282690da9029e3bd81b7038214740db82fb014e015430981c105ca36ec6f4812b018a059c2db8eb9022638345a6843f029e373c15182bc85cb0bec054809d00aa04c41868db51bc603140b385b71d720e1c02a8db5036e10fc21d814f1c3237340ba85fa82db05b4187830d1c2905b670b830b1c4505960b6857a8073015c1728d2100aa33dc096801f06de00e4670816519fe058c0a9416580aa33dc096836f0072338417d809d002a3a9c02a8cf7025a03140b881150bba028c0ab80f50082059201cc05519ee03145bd8cff02e2173401c436f80aa1e0c1de841f05db2d4c5cf878a85cb0bec1728d1f1a420c240b2c4731a3100e601c85d4829f007c0b2814e85cb0b9402a8cf70876348c1d48d2085cb34841e383cd05532d4c3dd407983c601e2127c41907ee1792125c2490b3505ae0ca81b4822f070c71740cd89a611ea04ac4d3052e1afa02bc09508121aac02a8117071a015c0b58359019a34346928cf91a0e02ec0fb83b30d9e2a646818eab032a06d4124824d1a26092c15484408497027409d8b94819b05ac20486ab05f60e9c066813b0795033635580cc82d7102435580551a3e348467b843507521e9c066c4410ac604ec3d983d90db1015e20486ab00aa015c066830f1b7204bc1d4813b0db103365ae840900aa388c6fe8dbb01720d3c0fb817916e600d42cf809d009611042c8813b031a055c0b48d7500c6078c3e6405788121aac02a8359060e0c146f68dbf1c0205e41d980b70002376c367812900ae06545a88b2b08820bb42b180cc822f0bec054809d00aa045c007816b06020c1c38d824b0872362a125c09502d60ecc17d8117001e1dec180830704961c6c20486ab013a093c6ce8da300022e2c094851d031a364421f828902da1be40f18d40849f0bec18383010e36003c054809d0871092e38d80a9013a10e46cb416b822e003c17d80a9013a05ac6c98c3d087105ae08b800f05f602a404e805502d62f5421c8d8882d7045c00782fb015202741258d990c2631cc0b58b8b0af614141c4424b822e003c17d80a9013a092c0978da7196e10e2125c1f7022e02dc04a81790ef6102435584971e9e0924127824b05ca0ea436c827304d61ecc742870c85cb003c17d8da7196e38340b582a90af6140c5d942a9814e1644154400186b2012c0bc83b30d9e02dc0fb84b70d1216dc0008058822f0b940b580a900462edc280813b1746173c7a8811700410b9604a84090d560bec054809d00aa33ac6728cef07660bfc674838919ce33ac01180150a020b94678848106dd14762c882b90af50e361c687cb11bd0e361c68cea86df11dc3d541c1996e0c3465040958a3a0dbc04a86e102d60702235c1990b3911a6412846883830bec18083070e3607043fa846a8e371c6c65247f5801e0bec054809d0fe911ae1838301060a003c17d8023002a332c2358e1a8dc314741b780950382003c17d8023002a1b845df830d061e38546598bb0977f003c17d8023002a388c65b830b1762385a5dec1fd1e012e2e054809d17160e22370c09506de147421d86e0976702745d94bb7813a0bec5d9c0a907112eb60df8e2e8dc3003c17d80a9013a389c65c830f1c4a10e60b587f4838307043708bad087237fa5d6cdfb061e37f2370c305060e380c21c8e008383163417d80a9013a07041828307087a0e2471441c1838237ac21c8b5c83832eb40fb8bb3016e3764097830f038205dc7a741c18b12164405381c105521b845dc82630dbd1b8613186e0975b07dc5d980b70b22029c5d6812f061e17dc124824d055207025d9c0551b7636f418784391b712eb621e8e268383382c21c8e0e812b0dbc28e82fb038202545d68bb71a42347c1848d19087a2da45d94bb78382025417d8023002a2edc5ba8d2505fa347421e8bb0976f070404a82fb06060bfc68d843d176d2ee635e8924976f2dc45d9c023002a2ec60b5846b88d615ea0b5c13b003e0054122816b01f52eb628e836f0876070230ac3750c292eae262857a812b02a402a8094966f3a0c736471b8046005429982e68383348c69483031a4e2cdc3558d0903822de417d80a9013a04ec36c83d90f661c6c0c6816b0fe92e8e00f80150a6a04023b9c77305b21e3a0cfc19f08f52e66281838886df0dbc3c5459f813a04ec0c7819102ae05a4156859f1ae92d766f48b5d1bcd2dce6ec830f1bad237e6d2830f1b4d147628e8ceb05f6369c18684731b3d1f2e18383051b51))) (q (q (ReplayFast.packedGroup 6 0x22ec1ff88be9833111c4df4c158a6e14f44e14c11888e12aa558c31f156130365ca855898130a5c1574ad9899e1a8c73e4017802e040437544eb899a13aa353c6a715b1301610a8b648b031c1c2c04c03852e19e42ec47cd8f9a2b725ffc3c9158d2ff619a8ab897f7100c4c64427884e119a22ec54f0a5e0ad622e82b489db14dc276490d83f202ec74b4635921a18d43634bf988062ab2007c1f5001d196629e865886af0d5c1924bf78ab2390c3e74bf58806201a46ec2b114a91a6e46e869a8e9f0a5c267874e965b08545964bf3899e139a5f4c1a517d123361fe88cc89cf139c5f7c4470959245e11381a5122d01fe10a807e97db19fc1204aa388062a8a5f4c22716b52f964ce8811021e2b1a264c4c90af51b4629d86d087ab0f545494be18b5e18f25edc39d0a5d2f662678b5097af011c0b74bd5899e17625e9c21509f12f462018930979f2f245744bcb899e0a3e1478ba09793100c5554bc786ca096a5e2c403154d2d762678b5c97871ad4209847c977f133c27b4bb7803600ac1714bb394f6100c54446a58d4a156a5d8caeb07a62a525d5caeb07ae206a0c7c543031d2e8e113853d04a12e665cc8a4a929f14e44a74b9f928a24ec1e9892a97330f4c51446d1889a13343c5454180021b421e3cb990a820f1a5cccac515d20f3454443c7959e0f1c5494b958a6e14f429c89ba97170d945b94b7b889a133425649758a7a14ec4ba4b77842a0aba5b9c2cb04b52dbe2678ba096cb2cb42c047dd8d6a0dc43ee4b5d842a2d425a9c41117412d463518924969b134c27b4b4983ba13e2472c8e507fe2322206c3730a7e134c2068e60962b069429b8b148ba308540d285d0962b249455ece450d5e143c5b74abb834a1aec5b284278a16109a55cc11f07892ade55b840307fa2ad255bcb1507fe2ae252dcab7147a0ffc52d4ab787fa100c51d487b9c86156243cc54f0a5d218643c8861080621ea43cc407080a2aea42fc8790806101442f487d90fa28f4203885290fb100c202884a90f32adc203887890c7218c55e840710f9218e201840510c52c8641489339266101c4164829880610144144b1b89aa1bb475286be953326641fe899a90bb0ffc42e4a5d931a0ffc4cc42a9898a0aa2434ca5d07fa10044344a5d95a6101443345ad8b5a156a501ca4911bf0ffc51b484795ae0ffc552482595be0ffc55647f5852e1742359c6b313a51f361ff8aaa8f971f2c1ff83fd15411f2e54f840315a51eee49c83ff12611ee63618efc8f67135429f857e8cb3089c35486588f4f24c4203882a8f170bbc1e6878b0ab91e961fc86ac8f171ad4209847a8ef706943b4c4450a7239123abc2270a8e0daa3a7cb2d0bb11cfe1cd89bc8e67153c1dd471d908e1bd238dc40715451c3629c855a8df3069437ac227047d1bb622684d509551b8636d885d080621a236dc405080e2a8236cc873080e2aaa367ca37080e2132361c35f08811b0609e81028d7b0d7c1b385068d330d7c12d469389aa1afa33cc5a50d9519de52e89988a97152c23f46738a9e11fa32dc28103e118d629b86348c4f0a3434c461380021db2307c2970d3117ee00087688bef009c01481d901563d3200ec029003a04022f2c5310b1215ea2f1c39d005917763a7855c8bb3150c14b85808bab1644220836d09ed029e2268539014d173e14889251cd6176a2e6c5a3051f0a3c36345c78d1e1a7427b45a38a7e134c2bf45958b2a2bfa2cfc54d077516562698af68ac7133c26a8af88a830f241e98a848a3b0e7c297451b8c12156a175c53105d514163228e6f1e39140e2668afc89db1af42ae44eb85de11ea274c4cf0b69139e20a86c90b010a3e1478924892f134c35f448180021d7223cc2991de611ce358858088bf082c27644398a8619da045c1730115033629f80cc80f30144361403b807601e221bc175163510d601a86c0883b02d42ec4345816a0d121a5c17b08390a8e1a582a288530a5c73c438d80ca01a45fd8bf900ce2fbc5f68f33180a148c28d838c883712fc32d43f788ee0b9a1e5c06500ce19121dac369041602b21c6c47708fe1e4a1b7c2bf05e90bb61b3820b096a13aa173c6270b290b962a2853b0a822cfa160c80d08021f4a02cc03100b10af60ca820303690ad622f802c8553163c28342a385820cec192405981621a4c02c41b7851216345d5419189ce02ac274418f89a6160436385130a4e0944287847c82cf111433a84d30ce505661ba85fe82a7063c4f2818c822714e42228a030ab5029e214855a807311dc5904001800200e402a80a7060e0c0423c8db6814f015417d8cf905fe11cc67a405784423d32007c7390c221cca000c03902a60c14183800100ae38046f6812b018a02dc0b381f70b6e3ae474a81131bb6384c2fb8195056e1bd2000c479001e10ec355805702a604ac01c8301060e379470f80010c1d003e02b8153025600e4053800f08120ecc35581910db1003e01c80a70552054c183805702560c140628b530dbe10dc33c848702b2003c6f6826f0eae38040b385b71d72044c158400f85f60c1c180871b001e02a404e8b4882b30ae43ab82b10e7e0a341318724814f0bec054809d070e015c0a9812b00720c14180830705f6015470d80a7077a10245bb86db1bda008c00a82e704de098c242871d0b461ee2053c03902a60c1418383011c36) (ReplayFast.packedGroup 6 0x1f4c098883b0c522d8c43a829910890f7602080ef080e201a17bc53510162194077893685970b2c1744187861a0c3c651404187ba141c6c58187008204a4299853117b6017c2db88e11d2a129423782f7187a306c6398783832a15fe0fb808285ef0dbc17b82f51876026400880828a1b0c1c1708ca08a0f0f742838b55030e14cc29884a508de2d645af81f7032a020c303865116ce2da45ed836e8a0f0f746c540418a6600cc0208d8689c3068c5ad43dd8a2a146427083dc886314cc2bb82cb163a0ba41f88bd687bb0f740c3853116262b14567849115921c343568e3915a210c42d143dd87ba10ec18a82d50a6612442838ac91762044c56345078a2a1464270c13907810f760bf842f05f604a429985150a6214d428c83dd0cca0ddc47085bd09220eec5648acf158e24dc43280f300be044c5b48b2316f10df66918782830f1f1c0c584a10f8e061c28a85191b1e348c286837d015a13841dd437d8ade108c1be844089c3363c3e3841f0812098c28384cb09c205fc6c885311b2615fc36584870a6235bc46e4d938a622c226c8cd91051e100456f4d91851e21d2283c56f0aea141c21d87c69b1f14cc1708bdb1509362e29982e097b72f6c650830716cd2f6e17f830d16d12ec62988ace8f8f1454298851909420f1c3e383c0973f14f464947c78a621f1c1378b988f8f146429883c70a2a0eec204811b17b604141568531173214d45cf82270f8e2ec2286c5150a320f0408d850c99bb348c28a851919b9061e0c484a1030e15bc298857504c62f6c0608507099614c45cc8c031761361e1708b669adf14c44d28b09053227e26b4c42314dd357629885350dd7251440c80ef10e5179e07285770a6a1bac2f34d4b88062a92693caa315c11f1e14b87c69a47145428c805507812c4e2988e351625029605d80a49a2b130422d82228d4b113426686a499ef170c71748b5834a109a11ac235005918560268614916722e4459849711691856027805319ed06a605b81f5032e00d40ee821b0c2a06a2684c5670af5341614c822f04f100ee203803a995b01bc1058cac9a0329b44e8829912f90fde1ad83f6911338bc14688888e0f1c1c34f46a1818211022d0c35b057e0bfc2d044fb8d4213ea67fc0cb028d06760ce81d296e70b141a982f2907b0d7c5b942cf862e075a13dc22f04f508e603380651aa502960fd80a482ab065c0ee8154805700ac0148239059d20e641e83ff107133ee14484c10bc933d606d81208017002c679c0110b3933c60838418999f12fc6674abd809e014412a42a389ee0a8c6084161898a058206ac0d502451b0e21086c303ad109e55e8509084d2af655e855a96af02dc5ab805c99df061413a4635879218d2336cc2f11b1106620c81471c8219b2676c4d30dad33a61b882d909b313dc26c84648d7b133c3598c11067613da26fc6bd09be071a486c34f02f62432673c4130d910cb619681d6873f0e7c1e04ce5892e3c2c33a4ce181760d3c74b4cb3882a32ca2e3c5c709551f1e2a187c71cf1337604b83ba99ab01347934b2386b22c8a668c353058a0bc222fc4b508bd333e22a8222997f32fc31c4ccd816e0172664c429198f1c1c6444a09845e2822661c1b308f933061ad81950b4132fe3168cbb845209ea350c6a10ab532d61ac80788d171a2c02e4cb397de170e0df81e881a3065406882bc82cf14fc0b3403b816600ea040c0b1010107f60fe85c28b4311dc2d0803881fb012472e80fc99630a142bd4cad81823aa2649c64b0ab52fb65f68c8896cb01ec0f8451f85222d9228ec06d00e2083a08ec11d078108d611a851c81c7147c29080e2991b0a4448947e785221f9a212c42501592f6e64989a482030124080439d991a29e2169c39d05a52c3e2a98bda85cb0b945874ca9883e040a63acc750041329e0ee82ae97f32fe45754c9580e2325220ec5670839326e64d8df11ae207846e94c9b993607740f18d68993735740ef8dd098af0a5c148888c883b08d420e4b11880628da4fec28d121d05360a68c56883b0e6c4fe403d807a1072585c0db023d2ac65858ab116213256165802c990332044f74115818a0452649c99b07a626221f6c62d0d520fb413d44f1841a13c263ccc79120532462a18660991b289414689c499130a441584bc7874605346448bc7041d32260eb822104b6053472a4c758d7a3bf23d6c5370f5a39f24b5c96b18e932161468a1e99030f4c4ee4c7d94aa0a444fc4c799686070c512451d8aa6147211bc231046600b211ac235046e00b22c2c80507ae2a222bfc57f0b0a14fc50c829114d531d64eb829913050f5640c83d515d1311e6238a548823154c1cf82370a5d0e4e1c984111cfd2ec65d88b0892bb0a4414b895c97332e6452a4c6f86e238b2635c29104f11fde14687f698cf272414c897292d70a5c148896a98c7144c3634c6185221c9a62fc229044e258262ec4c1051207a2045c19901153166148849698af0e8c1104b0f8a722c3a4a7c55b124a253a629c2911c79313e1ff880698970f4440b4c47948e0f443fd4c43899e30fe14b8e3c987319f44e94c37917a0f643ed4a8f951e0f6440a4c3387b2202a00bc025002d30be46583d10fb530ae56583d11029309646583cd1179308654783cd1595307651483cd148d0f3e5678819079e2a4a234c469047d22fe08f83c09177)) (q (ReplayFast.packedGroup 6 0x12cc04543b9877210b202bc05b0232036c696806510f605cc69880510052037406f8025003e02b41c185d3027e1fb475a80c3004e350c02b8d3d07de10dc13b8d3303b222b6253889d86520b1469d40579a5a015c215c051094e12d4045c08b1a650e0e1c18d4306b234ea1c1cb83170234ec1a68d3f07060d4c69e438389de0e0c50b852f077210aa3f6c05b0232036c69681731a620144032887b01ae1fb402d80db1a5a05cc032887b1a62014408c80d7004a007c1a48789867e02b21a5c4b503b1046600f8025015e1fdc05683631a7d016e06d8d2d1a62007c0128d4500b602bc3fb80ad1a7e0d841af8d3b1a8634f41f787890231092e25381d91a65046637e81190695016e6a280db1a5a05cc698805100ca21ec4448eeb1dc6016c1d28d3b08ee33cc17c405b911234ec698847700a2036c696806510f605cc77587df1dc6092c09281290eae016c66f424b9a6211dc06d8d2d00ca21ec0b9824a91130d6c69d47e98fd20ca243dcd3110cb07dc69a482382720482103c351040e3baa3fbc0b919bd016e02d800505e5193612682bc86f302dc66f41bd86de34e208cc3790c99003613b814a800f05dc027824d000e3bac1098a9b001a06f2003c007001204623cac4f5017607cc1048d311a6634bc5de8e5b0f2907160e2805c8fdb0d3469d41fb83f6337a3f4c4a703b107ee3cd8d35017600d402e85b711c207ec6a2836906ce350c69e878919a11f9e1d58d408fa702e402e479b860635023cac1dd04391e261d38d408b3b01442e9859d027e0044194446b80ce11aa3c3c47706b63b8c54d82f30eeb004401c475f8176081418283f68eb734ac34b8f4e83f734d40fd80bb060a0fdc698475799be1cf61838d408c53064c06d8d2d02e618a469b470788ee0afc1ad82f88b0b161468e83051c35161617e83011a490f561ea858507b20f4c4074705898a0b02343ca4d052227c2341cd0114360a344dd467b936a299c1468a128ccf199c4bd8299139d199e14b829112c51996680829705222592330c643111e227414c88b88c87315c44d828d115917e62c087f7100516062c087ec873b25ac1ce42cb8fb6208c077888680c301842fc4093808e14cc165401b8a66006c04945df80822d2a2c0c7e70fd115c6148829712c1141e4d389fb051a295a270ca0113520a3452c44bb880e2a92231c21511110c7e7198e6b1c5d01ce0e1807100d601bc03680731ace354c18f81410e7910a63c383ff0ee90f76383842883df01ac03785710ae607ba1edc22917d90df61a988ec85d71314175432190f6274a17bc9ed0802211216bc403080e2122163c06f00e2177a160c28503d108b61488581191103ae11680eb048108f61488cbf191108ae2988b0482cf02e405b8c7a81db06540dc40e78a7a3a0c37a40d18a1e08fa05fc0bf06be0e22020c0410a6214d406887e5126e25141ec892b094212444a3894301da24fa068c0d100822fd406883d70a622f24068c37d01a201042988ae9101e0f642c2849115c603c4074870d0d5e14cc5708aa1088a14c457485390f121e340898e4505ae08f40d183310d520ffc19b40d181a201040738167103614c440c89250d72121c0c287fb19121fc20b3c0d1008214c4096813104562c245a7816704be095c63e8b62845703c4074813107b22a542998a8b0eb61d7c1708b6716aa118c17b41678a6214d467740e7808214c425080e71016206440b84911026206c076c0ed1249039e07480f101ce059c2488ac882cf14cc5638531159e1c34357862d0ed2068c11e8113088a14e402088b5185e1e143c085770aea07a40df8a9d05ae004c4f586450d520fa419c40e78082179c25080d10a6614c424880e7160e2bd457e822b161222d40b388da8457060c28341678a7215dc2ba81e9037e073c3528b0281cf124409684a105f6034407381670a6e249435686250456267c33083dc845724943568e390a6608ac578899d012a0614526422b924a03c4074844501da1e543cc82f682cf03c407485330a621e7c5798b0507b62bec4d2879b0cca08ac19081a30362059a115c4450a7e134c16084650cf60fe43ab82c708f5039e2508531092203c407482fb0a66039c3cf8af3160a0f6c57d879b09a6199c25d853f088a08ac19182c108ca097c33d868314aa38e41fc84871cc60ac42d1847b196a11f2160c4450a7e0afc16180cd0d0e19f4354823d0ce908ae298853315e608ac27040e78922128429985150a3224943568e3905822bb40738af0858301042f384a1092203442bb8575162a0b0446981e9037e27cc2e783dd830a293a17bc9250d5e19f4356853708ca391411e81a306d60b0c19080130c860ce41ff82da8583249407688d7124a1ab471c85170a2a15d428c83bb0812108c14787b309962bfc11181cf0c8d03b63568e390a2a1464073c0e70b45034602085150a320bdc1ee82c11aba0f6406880ef10ae1244250886d10ea21c4269828f01cf10241dd40d19aba092429a8533140e1c244158705125603b40738491127e097c4a3894f0a72111449186af0d6a1ae433e8413090e0ac4250894309a619d4066811308fa0afc06842c180821f4c1608405101d0b0602082f70a2a14641dd841f05811f1e4df88068a0f15bc6b480ac87bb010429a850707ba1f9409885310a6a09d448482b716c6251c14c89148a0f) (ReplayFast.packedGroup 6 0x37e1068b83170205c40bc8d2d1a8601b42f480ad09fe13f40a7857a81bb34c40cc8067069a337c1828d3503ee0de40268007096e3bac66c85b715360e945d281b50252043c06e40059a620664033834d19be0c1469a81f706f201340038005096e3bac66c85b715360e945d281b50252093406ec1211a5500161a68cdf060a34d469881f706f2001c0bb8d2b01ba06d43038e950b6e33345d28005025204841d281fe81bb05dc69582490c51036e18287d281af0e642df409781da00d40e2408b9a7607ec697405b806a02bc02e404f83ee0de400387df15362e9406b81290d2e092408f40399a5605dc3ad402588aa0752006cd351a820de400680391a6616dc0128d308073337c01c805d006a34ba01cc3071a7500960038e95063209240c98d2b049a34dc10682b703f9003666f80c10a020d8c037820b195a17c40008d2b1a76350434b83ab174a0acc6688d3d05da12d4237883d0379001e0148d3b007234b4003834906b20d4c04b8d42800f007c012808b1a86001c02d8d4506d202b419f800700b6351406d808b1a8603740718d311a760034695804f10f61e6c66f8d3519b2037c32786511d56170406b810b1749037e69d879b00b635140458d4301c60da401c8d2d0052334404bc0df1a79016e69a8d3b1a62022c6a18007003e009404b8cdf0ebe34fa003c0e31a6234ec0068d2b10f6046402d814b1a8a11dc0038d37041234d46998795177a34fc30386510dfa1c1c69e8e491a71052e0718d31001a34ac43d80c3041a082c69b8d3302ee09342d5411981c634c40458d43007234b40068d2b10f6030c1f88d3d00d2016c08c8d45041a34dc0bb8ec68233016c01c8d2d0116350c1f88d3d07c2038c6988d3b001a34ac43d8477000e1c8469b84a9041234ca071cd3b001a1f9c69540df87e20a6a06ec01f004a02bc3fb80ad06c234fa045cd31011634d206dc02700ce01a4699834b1a79022e66f8379001a34ac0bc8d3b076621ec013800b08ee3514045806700d234cc69e820b0695022e0068d2b10f605e469d83b301861a5c344400b8c66002c17c4039801a34ac698808b049a34dc1248d3500720aaa045cd35007234ec00f8025011634d41bc80da81170d241a6878880730de401c8d451a62003409e80e31a5605c469d887b018602ac106820b1a6e34cc12682770116036c0a5835907c2350c1cf842c8073016c69d835b1a6211dc0068d2b02e20194027887b0396174c755865101ba00e466f801100060be40878eb681bb34ec1ad800d1a5605c443d80651a6211dc2cd40db9a760034695806502e2030c43d87e70425035e66680030369022e2f68a9b0332022612681b4801b34ec006808b1a8a34c4044820b1a6634d41068d370632092406d8d2d04ee0de469781e703ba190c0aa4089801a022c6a28d3100a2036c696820d1a6e082c6998277033234d41bc80890156019443d80c3005217fc54d8f031c823bac0e6814b06a6129c06b408b811634d206bc3e11e9a34f2045cd3111120de466f808900a2036c696806510f63bac69d873d0f0d0226006809f01b634b443d801f004a02240ba81731a8634dc2f08d4519be34c469d80578e7a0fda006cd3b001a3514012801f00ae02b4698887b015e0cfc3cd83f719bd0036012801f00ae02b4057800d1a6e34c402880db1a5a019406f80dd10f62e0c5c08119094e066c69e80d701160e0c29784b3055634cc1248199063217fc54d8f031eb23bac0e681431159022e006808b1a6d035e5c08b8301ba037c0068d370232066c69e846f01ae34ea0cdc4b1011614ba08cc057001a34dc01484f108de34ec06b825b1a79035e012801f00ae02b40578d3110f60d4c19f879b05ce337a045c2590555015e69d81191a7e34c402d80571a660d2402880db1a5a019443d80c3011635141b483671a8634f40ba83ef058a035c2e98eb5027e051c2038324811706641a480db1a5a21ec01c84770c0e11ac32881750116350c16283651a79046602d80571a660d24050800d1a6e34c406d8d2d10f600940cd83611a7635146a1847702ea11aa02dccdf016e34d202bc00d1a6e015c12b862880af0d24698805101b634b4032887b03963bac2e98eab1dc604fc02b8d4500b60d7c69d8d3f08ee1dd4045c3490f360bca02dc0db1a5a019443d83491a6201442e9813f00ae009c0ec8d3d1a8a0d24032887b00a2174c09f8eeb1dc6072c1d884a700b60fbc6a183611a7634fc23b82c509ba0bcc1b8832680b70d2444e40578692009c1b483671a76350c69e83ef058a1fa2006cd3100a2036c696806510f6030c013817300b604643f68eb5001a0d241b483670ba634ec6a18d3d027e0fbc21b82c504ee092c194400d8fda3ad402d811901b634b40b98d3100ca037c06e887b004e2e0c5c0800d08de34ec0458d3303b2015c25384b51a8634f41ac83ef0b39022e0b9887b018600a40cc827708d62ef40a583530bfe0f8469e8f031e9a129c0e6405783b212cc25a852f041e0ee2006c025003e02b43f68eb500b6046406d8d2d02e634c406f80dd018600a4013838300ae022c69e842b03b2394c69983e10019022e02d80571a76046406d8d2d00ca21ec0b98d3100a2037406f8025003e02b41c185d3027e1fb475a80c3004e0b1404581d91a6609dc1f5814a811701445c18b81094e0ca41f083b90a5e))))) (q (q (q (ReplayFast.packedGroup 6 0xf444d242e78842085a162ca2908d2141a15ac2c5056908f603380631ac908de1d8864919a107ee33c849682a711144df4149846e0ac20a0c28d063a10da08ac11503f60a24434411583f60e941448285085e1364178815309660a34173823d028213f4316827b022a219c14684fd0c5a09ec1f283dc828308f443a853d051a12dc3f94115845e14f45938141029208b41ee81150e6908f626f8b09047a0f7427783e510ed0b9e0a984d909660a3411782f103f60a2414282f709be090430d847504f60f6c17342f782a613640cd84b282a713641428153051207ec254846b09e220ec4cc814104790bc60a981fb05120bdc23582f709b207ec1448285079e09cc247849908ce13fc3ea888105e221fa27fc28d096e13f631c82b0896f18b413d814115bd0f3e4fd82f785120a042b982f7081212da17bc4d907ba054c26c82f70522256a17bc15309b207ec1448285079e0bdc13980fe879f256c1e784f19216100441343cf879e20ea17bc1fb05120bdc0a981fb051220e40a98281054a07ec14487e11b1a1364142814107b6242a277c14115b9137614884b185621824492415384c607ec0a98824831b206c43a80ef128d054e142828909b212cc132818d0dd6054c20484b0831b12cc26c828505120a040fd82650ae61374204818c89bb0f6c26e882a89bf2524200882e89bb0a442008949198e3a1a233c46710611366140828903f621342008407147512de1de84b582720632259c1fb05120bda254c95f080220ca235c9b1080220fa233c40112950636350818c88bf100456e442b90ba219a0a9c2890aee15b42b985790d42054a0fdc1fb051232a4301841f0779109614b829112090f3e0ad823c85af27f448f41fb884a0a04144828505ae218c414840510c221140fd884c85af0a14144893305120b5c1e7855305021094144886314962ba44cd857108561024081813d0b310f3e22f8467079e0a04144887c879f0f3c144828516410f3e14483cf080a11aa1e7c39b079e088420484a90963331c5c344a985120b5e16b89e288d30a444ee43cf827a11a4204846708be0a0414482850952101420384b1079e292a258c28512750f3e1e789e2895312a4416884910a60f3e5c386b1079d12a6201884b105611ae20181fb108511a614486031395119e212828910c1117e1448862886f0a3413d4425851210dc2a6839b1952107c212443785121b82216ca4f09aa294208ac35d022910ae5758cc91335109630183be85f3107c36182f887f3199c33d43cf852232ea044c2030111009e25e84de8033009c00c43b985062d921d8c35316fd0e7e2b28cfa86cf0d9c22f4399874e2c8a172c55705c908e60318238803300645e342e58a6e0b92127c259079d045612781148287050c181c585060e0c0c17f8d1a8287050c1cc830d0612347a1ccce15061e34620a1c1431c2d0e0e146834a8267043c099419f85de067a1bec28905d50de6265828e869708bc2a442678242099c09343498d46156a19fc4d31c790c9617e83248653134c29f8276864f14cc5b04325888a11ea0a1c1431c450be6350838908810bd60d28b5a85e308a42bb856d0af22d6c0d288db13ca0a2452b887501de090430e86390562099428342e79652050444142c5858a2cec26a8b40858b133c2698b38856b2cfc5a284cd168500ee2ff8f170076034a159c425065602b2153cce701990a6e10f81c7041613ba13bc69b09ed0466269811884b309641e68c3284b320141e88a848497098445742379ce60942109c4d316a1083620188c4804b12fc0124209845e1aa2068c1a50cfa1874068846683ff110c28488a9044507f60fe86b883f70a4429b81fb198e160a0fec487191107ee2048103027a08f20f3c0010c2638f43b741d9845211a20cfc5450cc60fe40cf41d581f203dc15a41cd90da204c077893e810b02f404241cb899e2fba0e4c95d148d0716034837c837b070c5bd40d981b2178a0dac4ad0c5e09e20ccc58d0331066e1468b9e8333159433741938dea39c42ec4155850a08dc12341338abe04cc2d886b6829f0a14123414b90e203bc4a1414990ce03bc49c41438b0a0c2c6904119888a1362076c13d04ee083c18b8b1a81c714d465840df899a13da06ec4c703a902be2658cce8117341477981c90292051a038c299045e043c1e887ac80db3bcc14c813d0cba13b202dc1c31a09015e1a7817b096d00e61418654802316042fc829705321fba006c0471929001e0c884ef06ce087a002cd3110ca001c15b8007054e0012003c0071a6e00140578cdf007234c2003cd3b1a6a34c40fb8057074a016c2db88e11d2a1d5c003800d0106004417a400780ae0e9402d85b711c21d5c69a8d3103ee3a540038d3f069a0bc400881b50492064a02dccdf000a3504183805b1a5d015e0038822800b001469d404f806e0c2c3e9400d88ee0032002c0051a7e013c006c00d1a89013e66f8d351a6207dc1bc8056800b34d469881f719be0de43af808b060a0d346a282e708de0014699806f041602b402a8d2b009e01b403486cd1a7a1284176406d809a12dc7758cd519b216dc54d8003174a043c0da404f82ee037c69b40059a62337c69a81f7069a0de418282e708de1d7c6a2808b0332001469b820d01ba037c69585f100da01c46968d3d058a13c402784a70c1a195c0e681430651) (q (ReplayFast.packedGroup 6 0x1a0e58189fb14ae045c46d467f900e0f4454e467b88121cca339caff160e235c02d89f68cdf13541d84633883e18ca334c60f160d187e30f8a568ccf0e6c20f87328ccb312c566465d93360f5c3f5442b8856101c2008a9e8cab21bc2038aa68ca707dc5ab464f8cca1a0a261c99d15de234408b8a4c8073130c29980388c932f4449d4647930a29644ec834b100518fe5fd899a8c670e6c0a68ab88c5f14b411988be8c530bdc43a461f9162272402d8a508c372634203883a8c2726441ff89aa88d311a44384609852e19c2301c29709cd17ee0e1831e8bf3189c50845f587b220422f8c289064d178e46688e48bc3164472345dd9a962b8a167c409059d16ae26381f08b3b0f4c573459b850e19a2208c5330aca1154208411d8aa6047227fc4ff158d166638d886a8b2f2b241e88812897712ec43642e980920ba22c2cbff15c11606627880c8afb1f941e889368ae32b441e8881a8ad3100c522455195ce100c5544421884202b22a0c41f0e7d13fe1e8881089fb3c7433f872289f70a442da44f194c219c453340d981b221e2275ca9308170cec2058bb2877b0ef4081440b830a262429e82c5152a277427584f1173228bc21c855d0c6a102420586af145628b43168a09020513c65448635150a0f74204840b02821b0454344eb93ba262454a815702fe28a440283dd00e210bc117853d14f608b439a814107fe0d742cb8cf0877b2c2c1de44e5899e138e0e184e689bf15a45d144d189c61394056421f843e13421f5c3eb095d134642c83ff10a912de41b8401131512d625a8407080a29fa25ac85b08062152240c841080e276a0b7ce9102dd11fe25a89de876b289c2018a2e869308541a4400180020ed21d1c001074508d600082348567000415941558002055206cc00101b11176000845c83ab00040ea400d8002003223ac0010ca511960008cac8897000464a441d80021072224c0011235110e000868c8717000432340ad800202b2016c00100590cee42b840714f503be077861e842f034434e40e181c2085a196c28d05610bce0df8222843f101c2008a7c826729ec1ff8a8682131a745e940fb80020e8c196802c815f07045f08bd2815306fc057409d898215ea02ac7dd0ab1000624084a30001012e22684ea80471a546a3401f857e330200ac3d10265000600080230902012c054809d094206141c540018676008c1b6804b00aa007c00a82f30dde1c3c22180fb0dbe03bc12f80010c26087c392810909421c2c3e187d10c4216bc27b847719d6369c0978d8885e70cec02584430daa120412f82f309fa012c12f86e90ab61abc30e8e6d09bd110e137804a867709a402542f38a7a14e4248871e8047120417983150046005417442f389361202085c10b02f61d4210fc7631b2d084609e843683cf13345e9410d9d2a16dc6664097883e272a025c0010152027425b858103ce025c3b381090712012a04bc747000212dc2c081e709e2027425184910dba1f0c025836d021a1eac29d8e3707a213ec35a8211043216bc27b80970bea087a04bc055012e34841d98cf8812f01541798de91b763764087809685e701541fb83b31b5d087e6948def07ee389a086c6ab08121f14086874683cf1dac24887c08213123c248876c8097000425b81090096079c179821f09221dba179c4910ec1087e02a86ab019e102410f41e78e8e1eac35584090f8a04365dc82910e6d0426242849b0ecd012e3a3855700020bcc02581e718c21dba025c2f3062a0b54248853b0ab61ad42d786af0cfa12dc278800100aa1b743c987bd09fe0f4423284f909ee112c22480bb009634846838cf9069a04345c7404b80aa012c01a87d30d1616dc08488e10afa36ea179c2f30a76156c35c8487096e13c4265833b062a0b5424886dd07a215c423a84cb0e8e156c357862d0cfa12dc0008055009612443c987bd0df613fc3df84650982110c287844b0892088c39b8cc1037e09fc6838daf09b2032c01a868a8677155c2c084f10002150425285fb08b61dbc23f85510e4e01c438a42f38a76156c357867d096e13c400085850a821d941e887cf0d660cec2688475057e0bcc66086511a0e37b42e0804e8677156c35a85af067613da2c2c31505aa1acc24887bc8677156c357868f00021d9422386b306761d6221fc533098e10fa2c0c4b70002122c2508766896f12dc3ce84a3090114be19e8586896f14bc3cb84b7000214e43a3855b0d5a38e43938c590edd12de24d84b70f1d15c60e087468a5f12dc00084a1092a1d9225bc52f096d15b61468ca71c5d12de38686af0cfa111423084650f2e128425b452f89e611842ab846f094a1c34357867d088a119416a86b50b5e0c541b68b4d0f4113c613184f08a0314e4266834889ff1aec3de44fd8dc6101c38144f18e3209cc3ce8747173e0a3439644ef8512131c2f244df880e1c5a26cc0b70bb9038e2c680e2896f1dcc3ae40e3898a038a1bcc4451785087e1bc8672833b071c10f820b033912d620189da89671334254c33b09ed0d462b78440814b0d4405244759c4613d46fe446b80ce018c0348d66846b2c3c11a43a387460e840164469880e2aa2233c4b5077d0f6e33e868f13a60d044a843cf8a721a921dac06f07690cee19d84aa876338cc71d85d886573a2431f8b7a85cf0cac17342f7880e2ab2178c7eb132e) (ReplayFast.packedGroup 6 0x1ad433e868f0b5e274c51b8c19145212842598a5281e31be4074c0430c82111c29e82271cda068c32c8abd0586032419983310c220cdc1f383e9182212bc21b82010e71005600a89a1002a157c356862514a22054565838313e9020e0df82c0809713544d34015809600540418485092a26244cb899f0da2268a053c8b51125020e00a804b0abe1abc33e8989133a30644c6404b809638cc35686250d6a16bc357868f0cfa155c00a8159002203c407480a7021e0e0c252808313e638cc356862507061ad42d7853d026a27da041c23b03b6131c16081bf024a36b46d88daf19f206540fb8435016e17cc25c8e950c2e020c1e7821c81e312540e2804b1c661abc316801501e2130c4f840f18a7a03c419041c582b2004438281bf0376071407186e0838b13140dd8e330d5e1a3c1fc85dd089a12b426a8bf882b3155c13a4135889a079c26688bd0f16232a078ce330d5a1894357862d0aae13ac34d811709c90396203898c802b00544cb853b002a12844d180e509362672072c55f0d5e1a3c190898d0682304426789a6802b0054405804b1c661abc33e868f0d6a16bc00a80e500221284074cacd159211340f383cf119606fc1608a9d098e12cc4e98ac681cb005471986af0c3a24dc37a8e6d01e203a4072849b158d03963c287810a7a111c19081a30cb20b0c0098a9d07fe0ce200ac04b1c661ad42d786af0d1e19f40ac8011002a1284053c813102e11340f383cf0fb606fc1608807098e12cc4e98810802b012c0ac801105f6128424d8e330d6a16bc35686250706029c09a8014814f0a1445189f703ce27ca00ace330d5a18941c189f3014e089412380e5002904d671986ad0c4a14f42888397157a04d43c98aed17ee0c8c19041358a7a043c71986ad0c4a144412a8395072e1adc2d8813503621e64578836517ee00d426c827e82b312440258e330d6a104c357868f0c3a14f417d84a102b2204c40b87e5089a0f4426689510a02089c37a8e6d0cb211f423d8219032a00fc1cb83af038a0a543a841599c661ab4312853d07ee04d43c98159127d04d60878e330d5a18941c186b70b621ad42d784130a7a11341e881e7079e133406f847d03621ce43068015026a1f7c01987d287ef043c4a18c91160d012e2ab804b002209d2025ca4712ea15641fb86b50826102c5278a53009628a2205c495149a293c51484470f16135452b43f789221284527849b12ea156435a85af0d5e19f452980df06da0fdc18a43f98a6a166a1fbc2d513a6293219ec4cd12a20cf427b43d1889a135c66141598d5e187435686f502b239b21dec40712e10d9654b824d02690c96266832501bd00a62ab840a803300a400c42d380a6336213fc04d0d1502060188080838b014c0e2424382ea1062102c59715f5075610283f683430d94218412382462362025c5450095056601f8625044e2af4229415586e238c2091c8bd07a6233a07cc7fb07b228a206cc7f107a227aa008c26b04d2004206ac5210c5d004613f84850916097424880d50a9e155c275867300220f541ec86330b01004633982a505c2153c2ab84eb050a14d42af86af0cfa1a3c008824701f203dc22e8825140610a434b81d5024603640d081bf02aa0564278861282b30b640e58aa682ab0a9470483f9052e146a091c52517fa0082008c67305c2153c2ab84eb0a5a14ac11982430c4e048c31983bd023e154431f8bf90812004421c84e509e1048e2a7828517fa05bc03e82d302a9035613f848504ba124423781db050a155c2758557049e0b8411d82a50abe1abc33e8123048e03540ac868d17ca38246f289d3049a178c4c946978c1e268a091c2a5047608cc121812300221a340accdb31b5a36c46d78cf903f206540ac843480230a947048da31b6e3474095801082b30564041468d8abe2f9435682d90c4a28dc54e89e1100e0e0c4c6427f890a09fa339c68d08d1189e28e842884ff122c13f45f9951e17d41ec84470f8d178e16c851b93a62682272c2d913c109fe12e827f182a156c357862d0ce6268a191c0430645138e1ec881684ff097413f43eb87d62a5222ec5670e760e6c22e44c987b2206a1f5c3cd15a109fe13f83eb0316132429b84e3133a256c44989a112e60a4427244e38a6e138c52888d50a361a8a271c537099e178c61f89c91162319c27145e387f238f2264c9fb1606236c4d381c308c6062c52b43eb8922155c27583eb04d21a5c73e86b9090e178c26489670d56225a2f1c6971cfa1abc2f1862689e339f43568e390a6e0fe427884e90bf11a5e4d3853d0ab21abc35c85e3090e23f43518a728993132444945e38c5a1a821f5c3d9186e17d454787eb0fe2206c0e1853d05322fca13fc26b04d21b8414384910aae0f5429a859307d609fa1fec999080220ea13fc6971532178c29e85590d5e1ae4316868f090e0ff455b827f038227221feca4d063e283c1fe8a048d5725fc352c2150e451a8e10a82af18123212313c9f50c4e2942350c6830762187a264c97316ba269a1f5c567099109fe1178117038609fc1f58a488d3722c445188cb07061f6a34bc5e3156e070c4f683fd13dd1a562678bd28d1b186c32a86cf188618a2278c3f909e117fe631867088a703a4191436b87622bd2191c625021e152412a81950406020c2ff832308a60e541b543b1899e0ec2344cbc515c9))) (q (q (ReplayFast.packedGroup 6 0x256a192c011056a2cfc53585d913710c8e16c8aaa86431b3c28382970c350c7e68983011c19074e59a84cf165d001e0e9800685e32cf433a8b3285b70b6446242ab85b22a8214fc137078109fe13f8d80852b2c7414d42939a1a38041828dfc84ff0c3c1828d74843b130432d40d781ae10d2003c00704450286050829a8423340c6ed83051bb108066838de5060237a20f6c195007615fa0f3c45f10e5045e05582aa822b167454840f18ace0c9a074c7a50ab5004e29c853715f90046008801301d205fc30d40e9802618fa030c299092d004e03080130ca90186008817f0d12004e009811500c203a40784013892a0044135801281d314f42ad86ad1c721abc31680e902b22092074cca90422079a009c11501e200440bf81290b321e9c00980e880df1314037806b03d90456367821d01e303c429e80e30ab61abc3168115119e045c4f741158a7a156c357862d08060802078c01104d6004403080f10252038c1498295098e14f42ad86af0c5a04542ab8aa107fe2b4c67b827f19010a56008812901e20184149855707a6100c53d827f0f950a4e149864900262b82149c64900262a8a078c6e1002209ac008815701c604a407884950aa20ec45fc40f18c9203c4693427f898e045429985670af6124c2c94201918a045c4f041e793ee2f544fd4061802209ac03041ad93ba0f344f54061835a0184100801102fe079a12acacd079a2a420f3c55709360f1a030c061035b06b433941c586261102030c21d0dc206b41008461038a0044094815703ce19242a88061090a17720f3c2890402131c0d684850aa217742e1832a80c314f42ad86b50b5e079c03088a2835b125410040e788062782030c0e70a7a156c357861d1cda00fc11386ad0c4a18b42fd828d086e0c7c12980cb032e06b403080f48403004410082550f4e05fc49b83c91275095609480130b0a05fc2cc4201838a004410087a701d304a42cc853d0ab61abc30e8e6d01ce00fc3568625044e2af435c84870d1e18b422383210c8203c448b81a30cb2101c075840101d20e541968a97065e0a4c30686570e722fbc1ab84ae8403080410ec17f002108061008b2104020714008812910be1b6c07842019a4e055c0e2801102521924078c53d17ee0c84021855b0d5e1a3c32084470d5a1894316861d044e39b40d18659157a03c41ca83970b910716367801102fe038a0dec29909d1038e5888a4a8023004407189a082b30a5c5cf40e3802229440cd89f4802305640088557037a0bc44b9865d07fa107c1cd89a70e66038c4cf41bd802205642ab897305e219744d380e3133e153c3198a5c81c724943568e390d5e1a3c26a86ed0f6638f418b83e30c0219da009c53d0ab61abc30e8e6d01ce00fc3568625044e2af434784470c821acc0d180e30d5203ac203840105860cc4009833707860f3416d41598a7a05642ad86ad1c7206f410084950389080629e855b0d5e19f400882010bf200a2100c1bd02b214f42ad86ad1c7212840e2c81b0c12205a0dec53d02b200440cd83d90ab61ab471c855709d627ec14b85d90ce213544fb848913e505662ab8011188e03e40ac849b1499056629e855b0d5e295c22389c918ce082436b8bb9072219ec21640e3807e156c357868f088e190435981a30d52032416185c50d2100562b380e28023005400889a080970ef441a4011802a186c00a81590022012c1008c0d0d5e1ad4356868f0b5e38e40e2827f04aa0a540de821504390a5644d866109d109fe13f8968838b223c4c0897d038a2552100c04b02b2004400a820084ff26dc4e182910d2508060ed8c0d0d6a16bc3568e390402268c4cf895b18b2269a100c7110e26260408789848097125400a8159040209fc0088893133e26744ad855f03861abc347804b17dd09fe2c68535036e13142b382a518e90956446869512d908fe0e08642843b2b644dd4201802a18fa09ac5390b59043e2678ad909d22dbc48684f6802b00540878654802b14f408785590d5e04d410080150d5a38e431686890d4e32a4319813d0a9e10dc50f8a1d012a2852100c495021e080410e813515de004429e85590d72121c357862d0cfa235457b89f50ada19d210ec2010a7a043c2ac86b9090e1abc316861d1282089c11f8a5111aa15b44fa4201826a005408a84c50a7a043c2ac86af0c5a33dc4fa413594a2043e0ac8011021e04d425d866f0c51052e0a58816821f043c29e82010ab21ad42d7813502b2004413f8255021e080409a8159002209fc10e8a230bf6240213fc2870a7a156435a85af0d5e18b4263849b19ee0a541d8827e852b183c511427f95fa2a5426688fb155909561d888db03ce2bf210ec66f15f104d610081590022087409a42259162294c52781bd1391087629e85590d5a38e435a85af0826076c29e8a5714a61d143a48a4f15b213a45b7829f07a2338406f4201892a043a0e2c1c30655043e0ac8011021e04d471986af0c5a07143378682838b234c08b89f2826b14f42ac86af0c5a187a087c1590022043c09a81c504022bb43378af4840338cc35a85af08261abc33e82850a7a0c8460c8aa5064a2aa42628cb309aa2ab20e2ca8d0cde2a5209ac1590022043c09a84a106d62bc209ace330d6a16bc357868f002214f42238321094219a41d88aad09662bf2087c53d149a293c22385590d5e) (ReplayFast.packedGroup 6 0x9b452a401584d2295c13480030092012c00a8a028097000c02482690022159425e83f9009609a4001804904d600442b284bd07f227243fd806d00e209ec09e8083109e32a442883e51771020e1348003009200442b284bd13920fe4036827b0a6a056c0ae8199048a01fe042800480db14dc758404984d20c9c1368bcf04da000c135804909420f52024c6e1009209ac1348157172a157435786ad0c4a192c316806d147a297c4e687fd12f20ffc27685b500e208bc13d835d0f5a032c121406d8c5a01fc2b48a5b08060e6c4b8806d138d01fe3238635080628e202dc26d0db10126245800384da09a406b80490022000c53a89c1168a150c5108485056a08b2001c26904da0124008839d01ae01fc15a8003144a2d0c19689c5167e08bc22684c7010606d2001c269054a035c136804900220e7403f82b503223754230823b00b6076c00185f306ea37d46f08d171d2a16e40fb816b006a150c13b80db1c21016e008839d00b607ec052405b802229c44c1805b099e150c23940a5802226e419288f7052e2cb2050c26d161101fe24280d68093035c134826d090a012403f8b3b14ea27045a28a210a7e32241168639099618b45d68cce80ff0124134807f144629dc0cd89c280ff09a406b8485172a0124152849b004a0b54135807f072a12c203fc55b0d5a189471c86b5081e28c4534898113aa1d4c40087550dae0a6473c822f07b2042c1288477062202946f9404984d20a941368049073a02845128a79138a08bc03f8903058206fc18e8278814309a4136804901ae126c242802501420e741528455097e035414380b90b5619ac03e82e308360a6c1668356817301fc0fd88f680ff085403f82af1bba342c6f9863d01720c142d781d517a50356050839d054a115425f80d5050a16ac335841b05360da407081e681ab035410a807f1bba342c6f980b9060a07541d740d591ee134c1d840a1873a28cc53584d3092e1b242d788fb1485012613480d7093612140128455097e012405080d5050e03b42d5866b00fa0b8c20d829b059a0da40eb882481ef08fc15840ed972a156c35c848711b6085428382ae81ab012413480d7090a2e542ad86b9090e0c8415840a1809209a413680d7090a2e542ad86b9090e1ab471c86b50b5e1abc316849b004a09ac050828701aa03b42d5866b0836132c71e82c511f60caa076c66101da02a471e40ed8cc2125c4538e2f1129035610a8bd30e463024269896481432e542ad86b9090e03f4050824f01da03540a740ed81ee30da050c455097e03b414280a10b5503b65ca855b0d72121c07680f7842a0c8415740ed8cc22a5a024c04904d2295a024c26901ae12145ca855b0d5a38e435a85af0d5e18b424d802508aa12fc135853500920d94143824701f214b42908231046603b42d5866b08360a6c26583691c7a047c1e281d7058a0c7c0e440ed88aa12fc2b281a9033a003464d81bf0356125c5a682c506e20caa050c66b014218c2024c26901ae1214012849b04d6012407e80f7176e03b20d5c9d11a0a25f20d4c661116503b61638455097e112c016841b05360b341b481d71405035e134826d066e06ac00882b5073a035c5a08b3b166229d44e08b451442113458d853f0d7e139c362862d041210dc1c883e701da2c9206bc26904da06ac008839d054a0cdc15a819106620bec11d81c303b637540d480d714f106a619b82690356004413682b5054a0e740c88331038637540ed82fb047606a406bcdf51bc2345c10c803501ae01720d4c26d04d208ec5388a6b14ca14fc2738df50352345a0e1c011073a0ad40e9832d07060bc41cb88f71672070c4dc8b390a86180a1d8c3b1015e22621d8c29703f50ebe05788d8872f286445584d3092e0e3e1c78bd2870729ac5328983116e275c269849719ca08bc36286c90c5a16bc5a4827883570cdc134826d03560e0c57d8b09073a13041428b05092e1b143168a5513f233dc4d2438383561304142833704d22e541c1855b0d5e18b452b89fb19ee269a1c1c337172a09a41c1839709a60c9c71e439784d20cdc32784b1149d0e0e1348a530ab61ae42438382872b0a4414b8968870732244fb41ab84da0cdc13481ab16120e7457d8b0505e3125c26986c90b5e13e452a821511b106ae19b8269172a06ac2ad86af0d7219f4316848707060bc4283839485e30bc44808a2314ee15b44e143958c5a0e543b489fb11b6269c2b68a56872b299c5bb88f4870729b447c8b3d0c9e2dda0d5c327172a156c3568e391c7a0e0c24b81ab0ed21ae424386af0c5a27dc52989a30ada235a1c1caf90ab61ae42438a4f055e0854469436b8c520d965ca855b0d5a38e425d84690d9e025430d435786d2075c3e6405b802229c44c188b700b6275a196c011120628945a28a79138a31e423141d38022074c1968b3111e626cc59a8a65165a176219cc66516090cde248833085831304160431f86562d4c02a831f0532282a198c2e104d209b427582a5064e0c1a196ca6513660a5c59a431f91fe25da0e9c1d3166109fe13f8ce2860f0c1c196831e860f381c68783071c110cb618682ff1a210cae1958299052e271a195c959052225c218bc3170b0d06be19585630b2906ae5768af509a62bc2001c1ab000606ba0e4c1c909c10cae583850316050c8e1918af2864f141c6338291052e)) (q (ReplayFast.packedGroup 6 0x22d4001861b0a7a156c59b86af059618b414081eb037e00546828628805700ac60a818b0006052c4d18b37128500ae215848b005612840c58567098a279428a802d04b2025c20f8b0b020500ae245802a8073151c1e8402f91de03ea016cb950ab21abc30e802b094209bc26282810006001406a80ff05c200bc016818d176a001c556402f805605840df8b950ab21abc316861b1a0a0052016c82110fe253438589b4805712840028029000616643d384bb116a0b6c08940258a7a269a009c2990195003626784a8800f0b6454a4005890a126c01c8557000a03b424a85930026155c002803901da12542c9802b004a2edc25f84550aae001401c800d07aa157c3568e390d6a16bc24a8385000e027c2a885dd17f22ecc2fe8539092e134c108827f01c60a440424013802600ae14480f10f95004e0248557024604545cc81af00260d22006c2630019001624d8039092a001401582e50ab61ab471c802d1842095460e83eb0ce20a440d6402d81da00b41448005005e011c06e8523087e050c0994047892a00ac076802d0512131c002802f05ca156c35686630d6a103c16a81e9037e2834423882502360f3c083402f8512131c00c80f103de00bc5db81f100fa19ac1d1843d03ad00be14484c7008d00b601c849500560b942ad86b50b5e00140248255183a06bc5e98c24805700e424a800501da00340168541005e131c144817f151e012c0f4802b108d00be0bf802e805b003424a800501da00e40018049098e0a2402a80dd0a52116422b80a903e2005c03e811d005901562a082890aa639740bf810102de01f417182cd03760eec21e85f0808f03740238474805f2a3c07c804b01ae2d7461b40058aae03b424a812b004a0b1c01c800d0006001402a8c5d01c206fc01784490822311c06c85710b9e15f2017c5650be2009472e824f020210f4017405588aa0b1c25f853300e2104408081830bfa015416e82df083a0a540b780ab084615cc5374055976e15040574005893603b400280390aca17c421e80e10256009424a855f0d72121c35a840f05aa00340018e5d020200bc02a88251406211c644811b13c1015614482c7097e03ec023c07d03e100be1448455058e15942a089bd02de14b402340058936009407681830bfa00e422a8495097e000c16a812b0abe1ad42d78157001a2edc72e80af000e040405581f305360e24225802f0a820b9409086150142029402d855f0d72121c35a85af081e38f40bd80550106001403180cf09f213dc059834f1df50156067811f00aa32245e9889e819f27dc6448a52814b157c35c84870d5a38e435a840f1742033c58381c101ed02862ab84cb014a02840a084f5068e2aa20a0cddb1a4a02046f6412b82fe03b208fca47149e31bc514411b87fe28340998c6f1585041e5408abf156a0e4c55740f7833229da076c03901da0b9424a855b0d5a38e431486cf08d212ec62c8014808f14cc06e8047046903b600686e10a8210aa067c8e311f2067c46140a98236033a01cc25f001b00340ae863e805706fc1e7400d82ba1f2c24d803901da00ac00c8011051203c40f7812b01ba131c5db865b001a01f41d18163041d00ae0aa803902ba00ac2ab80ed051212542c980f08057155c0768039004a0b1c2b284c7000614cc08f849b043a12145db8e5d005500e60aa800302ba02a407684850022159c01c853d0ab61abc35a861d0d1e16bc32486f50aa21a242ee8501079e03dc0ee820c81ef14041e7833d020d02a60ae8495028202a429e855b0d5e187437a814f0d72121c07b80e2829f27dc29e855b0d72121c357862d029d05060a0815582ba1f2a0a0c0ed050612fc29982bb1a1102a629e855b0d5a38e435a85af0d5e18b4001849b090a06740a080a9124e222c49a8155125d06764a980a9123900ae03e8555005600b20aec0ed02ba066e0c28010833329b45228a3518de29620aec0ed0aae000c29984bf0aca17840bf8274829f02a453b856d120102a636b80a91a09050648f8919012a2442095c4c708ea01f432d411f87720a2415981cf03d103f65568d0513c103b637080fd01da131c299828101aa10aa07ec4950dc211a407e80ed0c5219542678925051e1ad420485af0ba9042e00187a6820f077446440fd8dc203b425f853301fa0ae406a40fd892a12fc22a849b004a2edc24280ae81db121424a836a81c3074462e405b94ae2c1c46d8aad02aa2a52025c4e3152101262af86ad1c721ad42d786af0d1e012c024805a81b7163468440d789922a5206ac5911a11032e29e822f0b65000e12e800281730c8c54940af800e02ac14a40738f921bc43a086ff0efa01cc3db40a59c0a34346fe82931bbe18ac0ea40a19b0635c46718d811aea1d7c6b0400599c635340958004810b13e402a81e31141020e40487d9015e1fe2038c5570ae20364623866d0cca081462c84d3071d01b62698bd280b72c1c0d784fb13ed012e1128a50809306bc5e988a311a6316446d4015908a101c4f0400384d20054001804904da0e7400884bd0aca0fe4190401580960284025801504da269200ac04900b6055c0368015085e01c41178543056205041ee822d0c760f941ae85130696094c083824280e309b402589f880b7012c02d406d84d609b440c804b80060054245804b173e26ec325870c809712c400ac01504d2) (ReplayFast.packedGroup 6 0x25cc29e855b0d5a38e435a85af0e8a2d342d1849704260d3c05d817b053a000c032877b1245045e2508a29093e295424a8a4d0916293c0178112822b249408a855b0a762b4208ac55b0a72249457e8925022a157c4928263175504563338824821f156c29c892515f9015602a89148013002416940578012015a078c009040d02fe0048cd481230024670408f80122caa046c0090e0101e60048078810f0024775406980120cca033c009065d01960048e9680c7069438e4023804607840f18c548047302c0ef8c0e8033150c23c40098032002449287a280331abc001862d0e5e0f2c384400980320024203877e8013006400486f28033002408a80190012018c01186e480c7018c032806704fa11b43658c590f26123c3cf40638f32127c3cf4023880e1ca200cc6e7080e1d0a004c79f005a0454032806900ce045c1cf8289021e179400481e50032058c6e24019873e162408d839f021e0a242f281e506fa0194033801900460fc45c5841f04ce36ac6e1806700ca3704031848d032206bc6e5406380ca019c05f817f1b8e0bf467e86d3025e3722011c589073e058c08e4009873e043c1be84ef00c6019c004823908d608f401183f307e2167c0bf8d6b19ea35241d9874d0f521cc43da87b10f5e0a4426780f0804711ac005c58902350026004806900c616246bd80231afa11042328d73074e357c03480631ae6021c048808d011e182c005402380c601a4004839f021e35b41be8183087600046bc8d7f09ea1e62004c39f0012019403180231aae060c6a8811f00022e2c6ac8d5b0b42355208fc39f0b1204762208ef10d320e84110411b866a1ee2011c39f02360fcc1f8859f02fe33d41cf8589021e167c1be83670d86018c12d82d10a961e4c08e8785023e008c6a7411f80c60ea41d98d74823b358c6c284771aed046e2fb8e90821f01a403180670ace0e3408d8b91021e2e6a08dce9b0719045e001870900ca019c37b872f0a0a069424c8790822b09c43cf410f8bee3a4a086c0031245042e001893082132eec5d784f51781041e0168185067503660c2802c801b00b400a817f005a00542ab8c2b0cfe15c400684ff092a19942678185188e314c06c400d8ae2249435a85af0d5e1a3c29b8557049e30ac22386b30682003437683390912165a081c0d10c720702025c28900950406001827481cf039c24b40b5852e19e45ea4077816a01da07ec17119fd03ee1cd858905f100ae148802a81f303b454540f7806a043405240ed893203a60028a9281cf111426986c50d8e1b2433e85270b5e2dac06682fd09ed038e2a384d3052e3012056c0150dd5027e22d82f2810b14e4074847c80fb02dc34280350b4d01c61f7814680b70da4056403984be0492016c02d0072000c32488b500b500e604f80850072349a037c4cf04f206d423685090d9619c201ccbcf005a069401c862107f619d424785dc807300e4460802d805a09c45e7825f0026016a016c02d01c62f3c01c84dd17f1001e248800680b70014693402d80b61f2c076802c8073039c4f7402d8aa201f4344848f0bba1134132863f17f206bc1f0806f1766126c69380f700e20fec20984150b5e2dac066803909560a8c06f84f9067a0d3411b813f086602ec20b802c80e3150c364867105320a5c4e4406f85f6123c03e8191035e09943448bf90bba0e14226806f0736126469380f700e210241b9860505560c5a037c5dd09320bec69382e100de33a470e8373154101f61328499091e1b8407c802789820a240f881eb00fa009a07cc40901ef349c2a8863f17f217742eb85a30d8a1b2c33e848716d60d0c34f8a3681e3111c273850b036903b602d86e106fa159c3e540e18bde134206ec3610159035629c83790e19033e1db85488197034408440af8a8617fc12840ab991a2482054c05300d20d4c77540a583ee05aa050c0130021027e00186488057143c01581fe80430a94010409d8fae1f8c3ff8b151005025e0f882ca810b12645e74083888e133c6744071888a175c16785c680df0b641558aad081a2a72013c1d1004d012e2b2809c805f0b6451b40138006004a013c14d005d004e0248bf9009601c40138049002a05f4037865d00260f5c5fa4013924a1abc30e8e6d101e27bc096801280df249435686250d5e18b40ed82ad00de154431f840301fa278414c81bd19da137a037c9250d5a189471c86b50b5e1abc31685371336317c55e85510f1a27bc087829919da137c682404b80921922013c4a1009200540be855707aa11841708071050601bc0148027134e050c0be81810376163c26283870156045c183865b0402059466e824d024a2f72013c0710092118400a818100520b84013804b0c7e0a6436b84cb05520e1c08b8306804f00540388185094200540be855708c20b841ea80290302163c26285650cb6009c0b240718092192445a805b841a233a02ac8b51145012e29b89f509ca1aca024c1850029009e28b8cb7004e0e1c181402d8ef21ddc2e94015805a00543678629008f249435c848719122782016c02d080e18a426e8844805b0054367402b837e31aa00ac6e104be062c002802b002a166400187a7084e068c0d3861b0caa14f411384470ab62cdc21586b30d5e1ad435683e10d1e1aa42d786250c8203241618abd065e195c15184cf0c51005600285990216)))) (q (q (ReplayFast.packedGroup 6 0x360498b7316d90026004803f06f600b2004c08f007e0bec004800d184e0c4c6528061189200d463f8ccd0b6e238465b82bf0fbe02dc02685150a3207dc07b801f011a092466b80c30bd2334c1dd8359024e021c2f5811117b90036047803f05f600240218313005e019c02f85770aea07a44708e950152014c298878300e630ec618836f073201f40ee83a5189a129c106843b001a23c2054cc07177a302a029cc73186a31c415f805280cf0304221405f8b6e0bec666805e808700b4004803f011e0c4c237802f01520bec145836d0a2e14542ba85190702019c2218223008603740f980af078202ac12b819b002902be0f985750a2e088c145800d015715d428b82230aee07a42378531056a321c6168c6903ba2d5c194890280cf00fc1c0808f0012145c28a85310aea14641dd84430446019c00680b7056a321a054c46f0b95023e0478b6916ea145c28a85310aea14641af836306c22db40e38b790776075c00683a71561023e01f831300120bec24885cb011e2df2039cc730f0630f2004c009092200fa02fc2fb00ba017c0398131008a2eba030c2fb08de2dd463f8cb7062600d405b8ca500ba0afc2db88e11d2a3124029c195163d00fe2998019007e2dd465b830105c2329201fc0190a6600fc5b482ff1b0d00fe00c8533061a1432004c03f005a15bc28a85330a62146425282fb038a0eec017805300c200246148c83197207e4054817702e62f7c600868104c633d2054cc83016e01743ef80bf01520d6c6628cdb05da06440588c64801305ec0558c711942329405b81f906b20e9c004406198da018405b8622815705ec0558c7f196e02dc0fc8359017d02ae0bd804d015e01742db88e1073231cc60d81f901560d5465e8caf05da064462d80b1894e01f2057c0b700e631cc02283a700822eba029cb5f16ce2d8c5ba8b6916f207e41d3805306b20e640bd80411dc6021c5a580b3008a2d1a055c17b06ba02fa047cb6716d22d5400f8b5880e702dc0588b9280cf0bec0c885150a621464189802f077601742db88e100ce0ad40068cb703aa3122033ccbd19ae32ac66d82bf0b5101866458c8f192e0e6464c40438aee229428c851d0a6214d400b801500e500be0178b6700862d5201fc43b005900de17d82e0805f00dc01a8c1680532d645b4847716f9006600c848f005100665468a95003200a4001849f152209c449080ab03f50066014849f015e02d414c8227049200bc29f846f1522134c03080190d8a1b1c30e862d0d1e144c37a81510bb62af41288253007e056c0638197036605c4016808f07c203f404585ed089a254403382c90411023e10f808f117502d601788bd015e120405a8a9109a60924237847f011f0a2404780290a62162402585e5032209c41628c9e815f02bc05a8a90815f00bc01480af1122092c01780af021a227a057c4d309e611bc04780290a6202bc0748289009615ec0c88c9f04ca00a413882c481d3023c0148531096a03a44ab84b7021a159c4f2896e815f00a42c5858908fe04341da402f815e00bc01480f905ea08a41328956815f000c05a8a9109a600bc29f8029120e244c0578261124102be10a851e805f00bc0768a8b000600a45f480ae816b127c014402f8052038c01740af84e22482047c0b5020e15e42b5802902060bac26084c715222a2c0018921122624bc4a0892901f603a4483874f0432133c1488543045e2f5400c84e7015e1b1459381970d1e0f6c047831b182103ee08184c7016a000c49781071242244c1488579005215ac1758a8b1522339407d4103816a00a40018913110a24bc24f8107016a000c490829100522a4410a82af0c6e38e462c80fb891e24b205ac029016a126454540b5805200bc05a80fb1186041c0818a34821b331c62c40fb805200bc07d802904ca0432065c4d30195043605a88bd042a06943fa898881f7041c51440b5805a02d4074c265005102d62bc80290ad60bac54884c1020e03a44c38a83150202d451340e981d205fc19d40e9952a20142bc80290ad60bac4c4810700520434113802901d20ffc54280fb150d03a614b80ce805f127c5484029952600a412f8a95152603a401784dd13b9045e05981e30435005e0bf801680d31144227816d00d102ee14b85a480cb01945278485005f1b3c0168a4d146e00bc0868a55022a1ad42d786af0d1e045c0328a4f14a60464523853b000602ec52886b30d7a001a05dc92301760a24017810d14aa0454357862d0e96237c52489c903d606fc0e78645027a0b9c1c5411980ca293c3338a02821b01942478a4e81770194527848f017629344588a55116a043205dc065090a293a032c06501762952032c065023d02ee03284991499019652b802f022e294c0428a5500ca128c514408589a611141248115010a173410987691c7a1ad405284130b5e2a6c0668b4d069a02ec03c4065888a045c52984d3023900be08d8a4f024629340328a29022e294c51b802f06e2046452b41238242126452a412180ca28a408d8a4f12e6151c2ad86af0cfa28dc0a9811f800a293208dc0651452123c52a811f149a00bc08d88b11576043208dc48f14aa25cc29e801514ae156c3568e390022046c20480271405047e247800514a904766748a3680cb126c032411b864e3a1a032c4a314aa293452b80650922293a032c11714a6) (q (ReplayFast.packedGroup 6 0x84016801707fe002435a85af02260d0c012808501be2c0c014c4c103e207ac013807b039e1082012c9f709ba2c1a010c25f0042002403283ff008e2ab2010c00b002a0a2426280210059002e0168049004a22d40058028804b22c40158003004900ae26e88a2801f14dc5ec8bcb177e19c40e5821902f60d3c007400b802a00bc451800b022a00bc0158064805f00c4068802e805707f446d400b8062118400580a1005a0dfc2b284bd091216341fc802b01a2198408786ad1c72236c32f84408063118435786c5022a002c016837f091216345ca84410e1a102457e864f0b0500be001802b928e019426e8914805300a408a86b9090e000c4a1894700ca01543528886805311840058003128600a4193833f092224fa014c9270046243a012c8db116a251a011c1590a7a27ec1468c928003000402540218002036a00ec001036d004649280250ab5002e0018019003a008c49286ad1c721abc316867d0016007c00880290042263426089bf0056256a014c02302b2007a011c01d00a6002c00f80150022035c2af86af0c5a269c4a388b511b613041448cf713f500860538908803f002c032401d80a6002c00c85f515ea267430780648017036400a4009803a09c450180030f76002c004849515a90026004800b003a120c56a4009804600244128adb15ae038c4cc400b803e002c004882515b6032c56b4009805a00bc00488e7003a209400588e9003e23ac01484d3088a33a4463400b891e0072004c02f00460024251801c8013000400c800b003a1624004804b093e00644128021052e26bc4c780831359008600c801d104a123c56d80e7108d002e000801d0b1200240258825162e26ac5598543052e002c2628b19099e0dc413b400b800200742c4800900960a2415685e500160082017c499003900a625180188047099400e401f893e007600e8a030f9a209426e89ec801b2494357862d0dae0034682401d805a0614004401b86e20062006c4cb013d002654f840710cd000601f84a1005a007c0bf8015003600a4004801d001a007c0948023085e14c401784f506a2062410a8167174a16f41bb88d907be15dc2ba800119ad00be0b38ba50b7a0ddc1ef8cca8047007c1378064803f003400d80090a6214d400f8c4500462eec07f815702d2308c0408b9c8047006c004801f188a003400e85310a6a308c07b824902020364056401f803a0064248801b005213d4004800d02ce0074298802f00ba16dc2df8e950c32007c6288c2d03ee065407b824902020ab415b8117193a00cc326810917c600e41d2804119ad007e0b3805d0b723c5c2db809b0a6a008c603801f00622ea4069815701fd007e60385e7006a055c0698b8d017a058c5f580c7006e30c400f807c806f082c176805b188231340ba8070806b14cc2988535140e1bac06a81cc8047059c02e85bf0c3216dc02685330a6214d40fb8035004600dc5c48ba70076281c3758769039900ee05e806b1d2a026c0ab816317ce031c01d8c0b04160bb402d8c1f185205d41aa403b8a620c640a2824918260adc080403783ee059c29880f704920404156821b03b603642988535015a01fa011c1f700ba16fc30c85b91e2e14c401180f7022e0924156810080472e9c0af8022806b01742dc8f170b6e3a54298853501fe055c01a8081004701d4011807705da307a01ac53501fe05a42988b89032a03dc1248101056e00ce29a80ff026e05a45c28089172d00c629a8b8d00862ea2014c009001a059c00e801b005200bc02e865316ae1704622809907ea1272017c033006200d45d38045171100a61158535128614cc5838b1515e1003600e801900120c5400d853116ea2da40068029005e00dc01e83a5075600ec19c8b4f042a00e4623403d96ea01040228b4a807715dc2988575074a0e9c3368b79017a000600081e8806f2dd45aa8b59003614542bb85310aea14640f88b4703c600ec33680a5074a092414f85de805f2da45ba802f008204ec5a5402f96ea0eac09c8b4e801b00745b48b5916aa065400d857f03da181c5a386510019007629982fb003a361c004801d16e20c245ba401d80120074017818719950076187830b05f6362c652401b801231ec5af801b060a31ca00dc00918f62d7c0b380370b6e3a5461a85330aee14c42ba8535003a006c02b813b1032303c0ca802d030a16ec0b4824903e206e415e81350139006e0048c7b16be30d40b3801d0a6615dc29885750a6a2ebc01e801b009e281c37587e5116a025a00dcb93006e16e478b87df02ae01641a2807703b631c463b801b0342320c011834f00f20a84636404f809e015e00a800918f62d7c0b3801d006e16f41bb853100ad00f60048c7b16be30d40b38019003a00dc2de83770a6200f4029804f00af21cc20283df18fd014e00a804f82fe00b201ecbaf003a14c429a8819007a052c0c682130922073201ecbaf006600dc2dc80a30b6e1f7c0268157007a2f3406280f4807b2ebc01e8cf5074a010463f403d82ae2ebc04d8bf1018e02f47468c6d040605cc02b814501e2320c62a8001190d007601b85b91e2e00745d7813118fd007609485330a6a007407f8157009e2e4c01e82e918e1013e0948535008705a407f40378a6614d40278c71006e01745d2803302522ebc00e82e8806f013c638802f8a6600da00fc4a70321) (ReplayFast.packedGroup 5 0x186c00089a1099e00d44c6401784e6001200ac007084a0192004c2f7002603940028009093e11a2004c007000a002400980030932127c251848f002a019425d82970032025426980e3031e1b14363819300a218742938e6d01d60334079844500d1005600380651212250c49f893d0032025422282a6802709940024009880e00b42008a9d000a001c2a6858900520024233401189460012007c4990009003624780048017127c002c005000f00ac0164005803e002c0018027001a001c00e8013001e00042c98015000a0434011829100220084260862d0bb6060c0df80e11a29004e00b8025000a133c01a8012802f009c0028011000e003400b82290512131c2e1806e804f005400282150066001c35284fd0c7a06942d7802f0049001600e8004804318e4644401d8042003400e801e8043000c0088495004a00840d281d9000d0086250849500410076009802d07fe009c00e4035888e00d427b85c70d3a0d0461c4035868614ba019c003002100c61138543029100be242806d004500ae0c28271003d006617780188013107c004402987360022013c567001100160028b04804b00145794023800a2bea010c0050171007e00286d8802f001463e4015800a2952009c005155500460028944801f0014580400d800a2362005c0051611001e4fc8005800a001c57a800b000e293434384b0801703642cc8007801e001c00a800b014200b42b2801d0026003460a8ac11482156c35c84871912279a006c00f000e004c0088971148a002c05084c1138e33b40068a3e8023003c00380150016028426082890022265429e855b0d5e18b467b89e88023249435c8487001e001c05d8c8912b1003e00780070026048400886ad1c720ffc00480170046269a00bc015001602845c38409004d003e00380130242256c0ac89fa800f008408a86ad1c721ad42d786af0d1e002c0ed800715521dc4556853713c2005c5538bd917962efc2678671039607d4629800e802f007c2658016803f001c0108aa9155a0214552800b13c20454357862d1a2a06fc00f85db0215007e00389e1155a0a4400f40178016001c0108aa913c22ab43b881150d5a38e435a85af03b6314c71e8ba109ee2d440fc800f82f60242003c00b002a0a2401081150d5a38e435a85af0d5e1a3c0ed800307fe00240168185002e01940178427004a068c003872b13f6003c01489f4800f0054001800b005a06140328289002e0ffc004802b09ba00a408a86af0cfa2c0c00389d280530a24014402f802a0454016818500ca000c35c8487128e322448a402b802a0364032802b13e6137457e402b802a000c0058289022a))) (q (q (ReplayFast.packedGroup 3 0x14fc1138017088a00940108297076e324408283dd0562102431c86a907220eb41df8006802f134c00b800f0016007a00bc4d3002e00740118297044e14fc1db8e5f192211c408283dd08120ac431c86a907220efa00bc22709a6002c0078017052e033c40f401d8016003c5864007800e14fc26d84d3052e2fa400e83b7192206c4222822709aa0ac41ee863902f2187431686a904820324005801713fe20741f680ef0115007614b8030802b005416b801c800b00b42c48004804b158400240238a9a0012003c007148d00860038064803f001c531401d800e249a00cc007000a162403289a30032224c10b8e308033) (ReplayFast.packedGroup 2 0x4458380071805004600c8007001600440078013002a00840168c03002d00660058005001e005457a8013088a006403189a6803311bc31488db00022ab458181af006900564a3800d127e004c00a8021000e19e435f4017931a267400d8018800f004c00384d30016268a003c0070006134c0058942800f)) (q (ReplayFast.packedGroup 1 0x240038afd0042004c4cf8c03001600840038afd133e0a5c576801515f206bc2e888d3000a0002004c009001a21b4003c013001600444d180210016) (ReplayFast.packedGroup 0 0x1800f001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24582 : (runProg 6 (evenMask 217) (s24582,get4 s24582 0) p24582).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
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
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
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
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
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
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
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
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h64 h79 h80 h84 h92 h93 h99 h102 h106 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u92 (R u84 Z1005 84) 92) 116)
  have u82 := (R u116 (R u92 (R u84 Z1011 84) 92) 116)
  have u88 := (R u116 (R u92 (R u84 Z1014 84) 92) 116)
  have u68 := (R u116 (R u92 (R u84 Z1016 84) 92) 116)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s24582 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4835,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1145 7),(R (R Z5558 u93 93) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6282,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3501,(R (R Z7723 u88 88) u108 108),Z3501,Z3501⟩⟩,⟨⟨(R Z295 u102 102),(R Z5050 u127 127),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u126 Z1541 126),(R Z5659 u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u116 Z2693 116),(R (R Z6520 u88 88) u108 108),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3780⟩,⟨⟨(R Z490 u106 106),(R Z5311 u127 127),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1822,(R (R Z5784 u42 42) u106 106),Z1822,Z1822⟩,⟨(R u116 Z2910 116),(R (R Z6775 u68 68) u108 108),(R u116 Z2910 116),(R u116 Z2910 116)⟩,(R Z4249 u127 127)⟩,⟨⟨(R u80 Z798 80),Z5440,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z2074,Z6030,Z2074,Z2074⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7027 u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R (R Z4553 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4893 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1207 u20 20),(R Z5584 u93 93),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2429,(R Z6380 u82 82),Z2429,Z2429⟩,⟨Z3568,(R Z7814 u108 108),Z3568,Z3568⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z5224 u93 93) u102 102),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1574,(R (R (R Z5710 u42 42) u102 102) u106 106),Z1574,Z1574⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z6602 u99 99),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,Z3829⟩,⟨⟨(R Z541 u79 79),Z5340,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1885,Z5832,Z1885,Z1885⟩,⟨(R u121 Z2957 121),(R (R (R Z6865 u68 68) u99 99) u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4354⟩,⟨⟨(R (R Z859 u82 82) u83 83),(R (R Z5469 u42 42) u106 106),(R (R Z859 u82 82) u83 83),(R (R Z859 u82 82) u83 83)⟩,⟨(R u121 Z2126 121),Z6100,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3323,Z7147,Z3323,Z3323⟩,(R (R (R Z4586 u42 42) u106 106) u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4967 u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5605 u102 102),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z6426 u83 83),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3620⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z5256,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u1 Z1666 1),(R (R Z5751 u102 102) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2807 126),Z6656,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3880⟩,⟨⟨Z609,(R (R Z5378 u42 42) u106 106),Z609,Z609⟩,⟨(R u46 Z1929 46),Z5869,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u57 Z3030 57),(R Z6897 u108 108),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4416 u93 93)⟩,⟨⟨Z1025,Z5506,Z1025,Z1025⟩,⟨(R (R Z2239 u99 99) u108 108),Z6166,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3359,Z7335,Z3359,Z3359⟩,Z4698⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z5010 u102 102),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u92 Z1427 92),Z5639,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2560,Z6476,Z2560,Z2560⟩,Z3706⟩,⟨⟨(R u65 Z431 65),Z5283,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z5768 u42 42) u106 106),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2858,(R (R Z6724 u68 68) u99 99),Z2858,Z2858⟩,(R Z4046 u127 127)⟩,⟨⟨(R u80 Z679 80),(R Z5424 u93 93),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u71 Z2012 71),(R (R Z5988 u68 68) u88 88),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u116 (R u92 Z3106 92) 116),(R (R Z6967 u83 83) u108 108),(R u116 (R u92 Z3106 92) 116),(R u116 (R u92 Z3106 92) 116)⟩,Z4478⟩,⟨⟨Z1082,(R (R (R (R Z5532 u42 42) u93 93) u102 102) u106 106),Z1082,Z1082⟩,⟨Z2295,Z6224,Z2295,Z2295⟩,⟨Z3427,(R Z7604 u83 83),Z3427,Z3427⟩,(R Z4783 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4856 u102 102),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z1169 71),(R Z5562 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2401,(R (R Z6352 u82 82) u83 83),Z2401,Z2401⟩,⟨Z3517,(R Z7772 u108 108),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z304 7),Z5204,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u126 Z1546 126),(R (R Z5665 u42 42) u106 106),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u116 Z2698 116),(R Z6532 u88 88),(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3787⟩,⟨⟨Z497,(R (R Z5317 u42 42) u106 106),Z497,Z497⟩,⟨Z1829,(R (R (R Z5788 u42 42) u106 106) u127 127),Z1829,Z1829⟩,⟨(R u57 Z2939 57),(R (R Z6815 u68 68) u83 83),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4275 u42 42) u106 106)⟩,⟨⟨(R u80 Z802 80),(R (R Z5444 u42 42) u106 106),(R u80 Z802 80),(R u80 Z802 80)⟩,⟨(R Z2079 u102 102),(R Z6046 u82 82),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u126 Z3302 126),(R Z7046 u99 99),(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R (R Z4561 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4941 u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 Z1242 57),(R (R Z5588 u42 42) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z6390 u82 82),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3579,(R Z7843 u108 108),Z3579,Z3579⟩⟩,⟨⟨(R u71 Z329 71),(R Z5231 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1604 u79 79) u127 127),(R (R (R Z5714 u42 42) u102 102) u106 106),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2735,Z6620,Z2735,Z2735⟩,Z3835⟩,⟨⟨Z546,(R Z5352 u102 102),Z546,Z546⟩,⟨Z1897,(R Z5837 u127 127),Z1897,Z1897⟩,⟨(R u121 Z2961 121),(R (R Z6878 u68 68) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4379 u93 93) u102 102)⟩,⟨⟨(R Z885 u20 20),(R Z5480 u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z2196,(R Z6118 u83 83),Z2196,Z2196⟩,⟨Z3327,(R Z7163 u108 108),Z3327,Z3327⟩,Z4599⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4972 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1341,(R (R Z5609 u42 42) u106 106),Z1341,Z1341⟩,⟨(R u57 Z2515 57),(R (R Z6434 u83 83) u108 108),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3644⟩,⟨⟨(R u1 Z396 1),(R Z5261 u102 102),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u1 Z1677 1),(R (R Z5756 u42 42) u106 106),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2821 u102 102),Z6672,(R Z2821 u102 102),(R Z2821 u102 102)⟩,Z3884⟩,⟨⟨Z623,Z5395,Z623,Z623⟩,⟨Z1977,(R Z5956 u68 68),Z1977,Z1977⟩,⟨(R u57 Z3034 57),Z6905,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4431 u42 42) u106 106)⟩,⟨⟨Z1046,(R (R (R Z5511 u42 42) u93 93) u106 106),Z1046,Z1046⟩,⟨Z2248,(R Z6184 u83 83),Z2248,Z2248⟩,⟨Z3382,(R Z7339 u108 108),Z3382,Z3382⟩,Z4716⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5014 u42 42) u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u92 (R u84 Z1431 84) 92),Z5644,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6490,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3727⟩,⟨⟨Z443,Z5287,Z443,Z443⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5772 u42 42) u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R Z2873 u127 127),(R Z6740 u68 68),(R Z2873 u127 127),(R Z2873 u127 127)⟩,(R (R Z4082 u42 42) u106 106)⟩,⟨⟨(R u80 Z689 80),(R Z5428 u93 93),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u71 Z2023 71),(R (R Z6002 u68 68) u99 99),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3195 126),(R Z6978 u108 108),(R u126 Z3195 126),(R u126 Z3195 126)⟩,Z4498⟩,⟨⟨(R (R Z1124 u82 82) u88 88),(R (R (R Z5541 u93 93) u102 102) u127 127),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R u46 Z2302 46),(R Z6240 u82 82),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3441,(R (R (R Z7614 u83 83) u99 99) u108 108),Z3441,Z3441⟩,Z4800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4862 u42 42) u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1191,(R Z5573 u93 93),Z1191,Z1191⟩,⟨Z2413,(R (R Z6360 u82 82) u88 88),Z2413,Z2413⟩,⟨Z3524,(R Z7781 u99 99),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z310 7),Z5210,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1557,(R (R Z5669 u42 42) u106 106),Z1557,Z1557⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z6576 u99 99),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,Z3805⟩,⟨⟨Z512,(R Z5327 u93 93),Z512,Z512⟩,⟨(R Z1839 u52 52),Z5812,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u57 Z2947 57),(R (R Z6849 u68 68) u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4317⟩,⟨⟨(R u80 (R Z809 u79 79) 80),(R Z5458 u102 102),(R u80 (R Z809 u79 79) 80),(R u80 (R Z809 u79 79) 80)⟩,⟨Z2083,Z6056,Z2083,Z2083⟩,⟨(R u126 Z3306 126),(R (R Z7091 u82 82) u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩,(R (R Z4567 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4951 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u121 Z1270 121),Z5595,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u46 Z2455 46),(R Z6402 u83 83),(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3596⟩,⟨⟨(R u7 Z335 7),(R (R Z5237 u42 42) u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5723 u102 102),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2757,(R Z6632 u99 99),Z2757,Z2757⟩,Z3860⟩,⟨⟨Z561,(R (R (R Z5363 u42 42) u102 102) u106 106),Z561,Z561⟩,⟨(R Z1919 u102 102),Z5860,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6888 u83 83),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4387 u93 93)⟩,⟨⟨Z932,(R Z5487 u127 127),Z932,Z932⟩,⟨Z2206,(R Z6128 u88 88),Z2206,Z2206⟩,⟨Z3337,(R (R Z7244 u88 88) u108 108),Z3337,Z3337⟩,Z4611⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4983,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1363 u28 28),(R (R Z5613 u42 42) u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2522 57),(R Z6446 u83 83),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3651⟩,⟨⟨(R u1 Z404 1),(R (R Z5271 u42 42) u106 106),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u65 Z1704 65),(R (R (R Z5760 u42 42) u106 106) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2828,Z6688,Z2828,Z2828⟩,Z4002⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R Z5414 u127 127),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨(R u7 Z1987 7),(R Z5964 u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3059 121),(R Z6919 u83 83),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4456⟩,⟨⟨Z1056,(R Z5516 u93 93),Z1056,Z1056⟩,⟨Z2252,Z6200,Z2252,Z2252⟩,⟨Z3388,(R (R Z7508 u82 82) u108 108),Z3388,Z3388⟩,Z4722⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5018 u42 42) u106 106),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u92 (R u84 Z1438 84) 92),Z5648,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨Z2626,(R Z6502 u88 88),Z2626,Z2626⟩,Z3756⟩,⟨⟨Z454,Z5296,Z454,Z454⟩,⟨Z1787,(R (R Z5776 u42 42) u106 106),Z1787,Z1787⟩,⟨(R Z2877 u127 127),(R Z6747 u68 68),(R Z2877 u127 127),(R Z2877 u127 127)⟩,Z4116⟩,⟨⟨(R u7 Z716 7),(R Z5432 u102 102),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z2042,(R Z6010 u68 68),Z2042,Z2042⟩,⟨(R u126 Z3201 126),(R (R Z6988 u88 88) u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R (R (R Z4513 u42 42) u102 102) u106 106)⟩,⟨⟨(R (R Z1128 u82 82) u88 88),(R (R (R Z5545 u42 42) u93 93) u106 106),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2336,(R Z6250 u88 88),Z2336,Z2336⟩,⟨Z3447,(R (R Z7639 u88 88) u108 108),Z3447,Z3447⟩,(R (R (R Z4816 u42 42) u93 93) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4866 u42 42) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1202,(R Z5579 u93 93),Z1202,Z1202⟩,⟨Z2423,(R Z6372 u82 82),Z2423,Z2423⟩,⟨Z3550,(R Z7800 u99 99),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z316 7),Z5220,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1566,(R Z5686 u127 127),Z1566,Z1566⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6590,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,Z3824⟩,⟨⟨Z519,(R Z5335 u93 93),Z519,Z519⟩,⟨Z1873,Z5825,Z1873,Z1873⟩,⟨(R u121 Z2952 121),(R (R Z6856 u68 68) u99 99),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4330 u42 42) u106 106)⟩,⟨⟨(R u1 Z823 1),(R (R Z5465 u42 42) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z2105 u42 42),Z6068,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3319,(R (R Z7121 u88 88) u99 99),Z3319,Z3319⟩,(R (R Z4579 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4955 u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1282 u93 93),(R Z5599 u102 102),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2488,(R Z6416 u83 83),Z2488,Z2488⟩,Z3615⟩,⟨⟨(R u7 Z341 7),(R Z5246 u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u92 (R u80 Z1644 80) 92),(R Z5734 u102 102),(R u92 (R u80 Z1644 80) 92),(R u92 (R u80 Z1644 80) 92)⟩,⟨Z2767,(R Z6642 u99 99),Z2767,Z2767⟩,Z3864⟩,⟨⟨(R u92 (R u80 Z578 80) 92),(R (R Z5374 u42 42) u106 106),(R u92 (R u80 Z578 80) 92),(R u92 (R u80 Z578 80) 92)⟩,⟨Z1923,Z5864,Z1923,Z1923⟩,⟨(R u57 Z3020 57),Z6893,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4406 u93 93)⟩,⟨⟨(R Z941 u20 20),Z5501,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2234,Z6148,Z2234,Z2234⟩,⟨Z3352,(R Z7273 u99 99),Z3352,Z3352⟩,Z4654⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4994,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1386,(R Z5624 u127 127),Z1386,Z1386⟩,⟨(R u121 Z2542 121),Z6460,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3670⟩,⟨⟨(R u65 Z422 65),(R (R Z5275 u42 42) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1724,(R (R Z5764 u42 42) u106 106),Z1724,Z1724⟩,⟨Z2842,(R Z6700 u108 108),Z2842,Z2842⟩,Z4014⟩,⟨⟨Z657,(R (R Z5420 u93 93) u102 102),Z657,Z657⟩,⟨(R u7 Z1995 7),(R (R Z5978 u68 68) u83 83),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6928 u108 108),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,(R Z4470 u102 102)⟩,⟨⟨(R Z1075 u93 93),(R (R Z5520 u93 93) u127 127),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2262,Z6212,Z2262,Z2262⟩,⟨Z3417,(R (R (R Z7548 u82 82) u99 99) u108 108),Z3417,Z3417⟩,(R Z4773 u102 102)⟩⟩,⟨⟨⟨Z270,Z5036,Z270,Z270⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5652 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2633,(R Z6512 u88 88),Z2633,Z2633⟩,Z3764⟩,⟨⟨Z483,(R Z5306 u127 127),Z483,Z483⟩,⟨Z1791,(R (R Z5780 u42 42) u106 106),Z1791,Z1791⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z6760 u68 68) u108 108),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,Z4218⟩,⟨⟨(R u7 Z723 7),Z5436,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z2055,(R Z6018 u68 68),Z2055,Z2055⟩,⟨(R u126 Z3208 126),Z7022,(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z4527 u102 102)⟩,⟨⟨(R u7 Z1137 7),(R (R (R Z5549 u42 42) u93 93) u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2345 u110 110),(R Z6268 u99 99),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3493,(R (R Z7708 u88 88) u108 108),Z3493,Z3493⟩,(R Z4827 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4837 u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1146 7),(R Z5559 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6284,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3503,(R (R Z7727 u88 88) u108 108),Z3503,Z3503⟩⟩,⟨⟨(R Z296 u102 102),(R Z5056 u127 127),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u126 Z1542 126),(R (R Z5662 u102 102) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u116 Z2694 116),(R Z6522 u88 88),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3783⟩,⟨⟨(R Z492 u106 106),(R Z5312 u127 127),(R Z492 u106 106),(R Z492 u106 106)⟩,⟨Z1823,(R (R (R Z5785 u42 42) u106 106) u127 127),Z1823,Z1823⟩,⟨(R u116 Z2916 116),(R (R (R Z6802 u68 68) u82 82) u108 108),(R u116 Z2916 116),(R u116 Z2916 116)⟩,(R Z4270 u102 102)⟩,⟨⟨(R u80 Z799 80),Z5441,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z2076,Z6032,Z2076,Z2076⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7033 u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R (R Z4554 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4927 u42 42) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1208 u20 20),(R (R Z5585 u93 93) u127 127),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2432,(R Z6382 u82 82),Z2432,Z2432⟩,⟨Z3570,(R (R Z7823 u99 99) u108 108),Z3570,Z3570⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5225 u42 42) u93 93) u106 106),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1600 u79 79) u93 93),(R (R (R Z5711 u42 42) u102 102) u106 106),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R u116 (R u84 Z2712 84) 116),Z6610,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,Z3830⟩,⟨⟨Z543,(R (R Z5342 u42 42) u106 106),Z543,Z543⟩,⟨Z1888,(R Z5834 u127 127),Z1888,Z1888⟩,⟨(R u121 Z2958 121),(R (R Z6866 u68 68) u99 99),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4355⟩,⟨⟨Z873,(R (R Z5470 u42 42) u106 106),Z873,Z873⟩,⟨(R u121 Z2128 121),Z6104,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3324,(R Z7148 u108 108),Z3324,Z3324⟩,(R (R (R Z4587 u42 42) u106 106) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4968 u93 93) u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u92 Z1317 92),(R Z5606 u102 102),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2507,(R Z6428 u83 83),Z2507,Z2507⟩,Z3632⟩,⟨⟨Z387,(R Z5257 u127 127),Z387,Z387⟩,⟨(R u1 Z1668 1),(R (R Z5753 u42 42) u106 106),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u126 Z2809 126),(R Z6660 u108 108),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3881⟩,⟨⟨Z615,(R (R Z5379 u42 42) u106 106),Z615,Z615⟩,⟨(R u46 Z1935 46),(R Z5871 u127 127),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u57 Z3031 57),Z6898,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4427 u102 102)⟩,⟨⟨Z1032,(R Z5507 u127 127),Z1032,Z1032⟩,⟨(R (R Z2240 u99 99) u108 108),Z6168,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3372,(R Z7336 u99 99),Z3372,Z3372⟩,Z4702⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5011 u102 102) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u92 (R u84 Z1428 84) 92),Z5640,(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨Z2570,(R Z6480 u108 108),Z2570,Z2570⟩,Z3716⟩,⟨⟨Z436,(R Z5284 u127 127),Z436,Z436⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z5769 u42 42) u106 106),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2863,(R (R Z6727 u68 68) u108 108),Z2863,Z2863⟩,Z4058⟩,⟨⟨(R u80 Z680 80),(R Z5425 u93 93),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u71 Z2013 71),(R Z5994 u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u116 (R u92 Z3115 92) 116),(R Z6968 u83 83),(R u116 (R u92 Z3115 92) 116),(R u116 (R u92 Z3115 92) 116)⟩,Z4486⟩,⟨⟨Z1088,(R (R Z5535 u93 93) u102 102),Z1088,Z1088⟩,⟨(R u46 Z2297 46),Z6230,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3428,(R (R Z7605 u83 83) u99 99),Z3428,Z3428⟩,Z4786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4859 u42 42) u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z1171 71),(R Z5563 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2404,(R Z6354 u82 82),Z2404,Z2404⟩,⟨Z3519,(R Z7777 u99 99),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z305 7),(R Z5207 u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1553,(R (R Z5666 u42 42) u106 106),Z1553,Z1553⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6570,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z3789⟩,⟨⟨Z499,Z5319,Z499,Z499⟩,⟨Z1831,Z5794,Z1831,Z1831⟩,⟨(R u57 Z2941 57),(R (R Z6830 u68 68) u88 88),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4276 u42 42) u106 106)⟩,⟨⟨(R u80 Z803 80),Z5446,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R Z2080 u102 102),(R Z6048 u82 82),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u126 Z3303 126),(R Z7049 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩,(R (R Z4562 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4942 u42 42) u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 Z1244 57),Z5589,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z6392 u82 82),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3589,(R Z7845 u108 108),Z3589,Z3589⟩⟩,⟨⟨(R u71 Z332 71),(R Z5233 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z5715 u42 42) u102 102) u106 106),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6626,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3854⟩,⟨⟨Z548,(R (R Z5353 u42 42) u106 106),Z548,Z548⟩,⟨Z1911,(R Z5849 u127 127),Z1911,Z1911⟩,⟨(R u121 Z2962 121),Z6884,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R (R Z4381 u42 42) u93 93) u106 106)⟩,⟨⟨(R Z886 u20 20),Z5482,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z2198,(R Z6120 u83 83),Z2198,Z2198⟩,⟨Z3328,Z7176,Z3328,Z3328⟩,Z4602⟩⟩,⟨⟨⟨Z88,(R Z4980 u102 102),Z88,Z88⟩,⟨Z1355,(R (R Z5610 u42 42) u106 106),Z1355,Z1355⟩,⟨(R u57 Z2516 57),(R (R Z6436 u83 83) u108 108),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3645⟩,⟨⟨(R u1 Z398 1),(R (R Z5268 u42 42) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1692 65),(R (R Z5757 u42 42) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2825,(R Z6674 u108 108),Z2825,Z2825⟩,Z3886⟩,⟨⟨Z625,(R Z5396 u127 127),Z625,Z625⟩,⟨(R u7 Z1981 7),(R Z5958 u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3046 121),(R Z6910 u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4432 u42 42) u106 106)⟩,⟨⟨Z1047,(R Z5513 u93 93),Z1047,Z1047⟩,⟨Z2249,Z6188,Z2249,Z2249⟩,⟨Z3384,Z7342,Z3384,Z3384⟩,(R Z4718 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5015 u42 42) u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u92 (R u84 Z1434 84) 92),Z5645,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R u116 Z2598 116),Z6492,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3729⟩,⟨⟨Z446,Z5289,Z446,Z446⟩,⟨(R (R Z1764 u102 102) u106 106),(R (R (R Z5773 u42 42) u106 106) u127 127),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2874,(R (R Z6741 u68 68) u99 99),Z2874,Z2874⟩,(R (R Z4084 u42 42) u106 106)⟩,⟨⟨(R u80 Z690 80),(R Z5429 u93 93),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R Z2024 u99 99),(R (R Z6004 u68 68) u99 99),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u126 Z3197 126),Z6979,(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z4502⟩,⟨⟨(R (R Z1125 u82 82) u88 88),(R (R (R Z5542 u42 42) u93 93) u106 106),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R u46 Z2304 46),(R Z6242 u83 83),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3443,(R (R Z7615 u83 83) u99 99),Z3443,Z3443⟩,(R (R Z4803 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4863 u42 42) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1196,(R (R Z5576 u93 93) u127 127),Z1196,Z1196⟩,⟨Z2417,(R Z6366 u82 82),Z2417,Z2417⟩,⟨Z3545,(R Z7787 u108 108),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z5212 u42 42) u106 106),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1558,(R (R Z5670 u42 42) u106 106),Z1558,Z1558⟩,⟨(R u116 Z2704 116),Z6580,(R u116 Z2704 116),(R u116 Z2704 116)⟩,Z3806⟩,⟨⟨Z514,(R Z5328 u93 93),Z514,Z514⟩,⟨(R u116 Z1856 116),Z5814,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6852 u68 68) u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4319⟩,⟨⟨Z811,(R Z5460 u102 102),Z811,Z811⟩,⟨(R u57 Z2095 57),(R Z6058 u88 88),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3315 u127 127),(R (R Z7100 u83 83) u99 99),(R Z3315 u127 127),(R Z3315 u127 127)⟩,(R (R Z4571 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4952 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u121 Z1271 121),Z5596,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u46 Z2456 46),(R Z6404 u83 83),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3608⟩,⟨⟨(R u7 Z337 7),Z5242,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R Z5726 u102 102),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2758,(R Z6634 u99 99),Z2758,Z2758⟩,Z3861⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z5366 u102 102),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R Z1920 u102 102),(R Z5861 u127 127),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6889,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4390 u93 93)⟩,⟨⟨Z935,Z5497,Z935,Z935⟩,⟨Z2207,Z6136,Z2207,Z2207⟩,⟨Z3339,(R Z7261 u108 108),Z3339,Z3339⟩,Z4614⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4984,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1364 u28 28),(R (R Z5614 u42 42) u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2524 57),(R Z6448 u83 83),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3656⟩,⟨⟨(R u1 Z405 1),(R (R Z5272 u42 42) u106 106),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1706 u99 99),(R (R Z5761 u42 42) u106 106),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2830,(R Z6690 u108 108),Z2830,Z2830⟩,Z4003⟩,⟨⟨(R Z650 u93 93),(R Z5416 u127 127),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u7 Z1990 7),(R Z5968 u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3060 121),Z6920,(R u121 Z3060 121),(R u121 Z3060 121)⟩,Z4457⟩,⟨⟨(R Z1070 u93 93),(R Z5517 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2259,Z6204,Z2259,Z2259⟩,⟨Z3390,(R (R (R Z7518 u82 82) u88 88) u108 108),Z3390,Z3390⟩,(R (R Z4741 u42 42) u106 106)⟩⟩,⟨⟨⟨Z267,(R (R Z5019 u42 42) u106 106),Z267,Z267⟩,⟨(R u92 (R u84 Z1440 84) 92),(R Z5649 u127 127),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨Z2629,(R (R Z6506 u88 88) u99 99),Z2629,Z2629⟩,Z3757⟩,⟨⟨Z457,Z5301,Z457,Z457⟩,⟨Z1788,(R (R Z5777 u42 42) u106 106),Z1788,Z1788⟩,⟨Z2878,(R (R Z6751 u68 68) u83 83),Z2878,Z2878⟩,(R Z4119 u127 127)⟩,⟨⟨(R u7 Z719 7),(R (R Z5433 u42 42) u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z2047,(R Z6012 u68 68),Z2047,Z2047⟩,⟨(R u126 Z3203 126),(R Z7016 u99 99),(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R (R (R Z4514 u42 42) u102 102) u106 106)⟩,⟨⟨Z1129,(R (R (R Z5546 u42 42) u93 93) u106 106),Z1129,Z1129⟩,⟨Z2339,(R Z6252 u88 88),Z2339,Z2339⟩,⟨Z3488,(R (R Z7698 u88 88) u99 99),Z3488,Z3488⟩,(R Z4818 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4867 u42 42) u106 106) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1203 u20 20),(R (R Z5580 u93 93) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2425,(R (R Z6374 u82 82) u99 99),Z2425,Z2425⟩,⟨Z3563,(R Z7808 u108 108),Z3563,Z3563⟩⟩,⟨⟨(R u7 Z317 7),(R Z5221 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1569,Z5699,Z1569,Z1569⟩,⟨(R u116 (R u84 Z2708 84) 116),Z6592,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,Z3826⟩,⟨⟨Z529,(R Z5336 u93 93),Z529,Z529⟩,⟨Z1874,Z5828,Z1874,Z1874⟩,⟨(R u121 Z2954 121),(R Z6858 u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4334⟩,⟨⟨(R u1 Z827 1),(R (R Z5466 u42 42) u106 106),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u121 Z2121 121),Z6080,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3320,(R Z7123 u88 88),Z3320,Z3320⟩,(R (R Z4581 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4956 u42 42) u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1288,(R Z5600 u102 102),Z1288,Z1288⟩,⟨(R u80 Z2489 80),(R Z6418 u83 83),(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3616⟩,⟨⟨(R u7 Z344 7),(R Z5247 u102 102),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u92 (R u80 Z1651 80) 92),(R Z5736 u102 102),(R u92 (R u80 Z1651 80) 92),(R u92 (R u80 Z1651 80) 92)⟩,⟨Z2770,(R Z6644 u99 99),Z2770,Z2770⟩,Z3866⟩,⟨⟨(R u92 (R u80 Z584 80) 92),(R (R Z5375 u42 42) u106 106),(R u92 (R u80 Z584 80) 92),(R u92 (R u80 Z584 80) 92)⟩,⟨Z1925,Z5866,Z1925,Z1925⟩,⟨(R u57 Z3021 57),(R Z6894 u99 99),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4407 u93 93)⟩,⟨⟨(R Z942 u20 20),(R Z5502 u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z2236 u99 99) u108 108),Z6150,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3353,(R (R Z7274 u99 99) u108 108),Z3353,Z3353⟩,Z4666⟩⟩,⟨⟨⟨Z163,Z4995,Z163,Z163⟩,⟨(R Z1393 u83 83),Z5625,(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨(R u121 Z2544 121),(R Z6466 u99 99),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3689⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5276 u42 42) u106 106) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1734 u42 42),(R (R Z5765 u42 42) u106 106),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2843,Z6706,Z2843,Z2843⟩,Z4022⟩,⟨⟨(R u46 Z659 46),(R (R (R Z5421 u42 42) u93 93) u106 106),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u7 Z1996 7),(R (R Z5980 u68 68) u83 83),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6931,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R (R Z4473 u42 42) u106 106)⟩,⟨⟨Z1076,(R (R Z5521 u93 93) u102 102),Z1076,Z1076⟩,⟨(R Z2263 u42 42),Z6216,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3422,(R (R Z7557 u82 82) u108 108),Z3422,Z3422⟩,(R (R Z4774 u42 42) u106 106)⟩⟩,⟨⟨⟨Z287,Z5040,Z287,Z287⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R Z5653 u42 42) u102 102) u106 106),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2634 u52 52),(R Z6514 u88 88),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3775⟩,⟨⟨Z487,Z5308,Z487,Z487⟩,⟨Z1818,(R (R Z5781 u42 42) u106 106),Z1818,Z1818⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6761 u68 68),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,Z4234⟩,⟨⟨(R u7 Z725 7),Z5437,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z2061,(R Z6020 u68 68),Z2061,Z2061⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z7023 u108 108),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩,(R Z4542 u102 102)⟩,⟨⟨(R u7 Z1139 7),(R (R (R (R Z5550 u42 42) u93 93) u106 106) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2346 u110 110),Z6272,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3495,(R (R Z7713 u88 88) u99 99),Z3495,Z3495⟩,(R (R Z4828 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4839 u42 42) u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1148 7),(R Z5560 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6292,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3505,(R (R Z7729 u88 88) u108 108),Z3505,Z3505⟩⟩,⟨⟨(R Z297 u102 102),Z5196,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u126 Z1544 126),(R (R Z5663 u42 42) u106 106),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6524 u88 88),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z3784⟩,⟨⟨Z493,(R Z5313 u93 93),Z493,Z493⟩,⟨Z1825,(R (R Z5786 u42 42) u106 106),Z1825,Z1825⟩,⟨(R u116 Z2921 116),(R (R (R Z6811 u68 68) u83 83) u99 99),(R u116 Z2921 116),(R u116 Z2921 116)⟩,(R (R Z4273 u42 42) u106 106)⟩,⟨⟨(R u80 Z800 80),(R Z5442 u127 127),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R Z2077 u102 102),Z6034,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7035,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,(R (R Z4555 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4929,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1235,(R (R Z5586 u93 93) u127 127),Z1235,Z1235⟩,⟨Z2438,(R Z6384 u82 82),Z2438,Z2438⟩,⟨Z3572,(R Z7824 u99 99),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z326 71),(R Z5227 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z5712 u42 42) u102 102) u106 106),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R u116 Z2713 116),(R Z6614 u108 108),(R u116 Z2713 116),(R u116 Z2713 116)⟩,Z3832⟩,⟨⟨(R Z544 u79 79),Z5348,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1893,Z5835,Z1893,Z1893⟩,⟨(R u121 Z2959 121),(R (R Z6874 u68 68) u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4362⟩,⟨⟨Z882,(R (R Z5471 u42 42) u106 106),Z882,Z882⟩,⟨Z2189,Z6108,Z2189,Z2189⟩,⟨Z3325,(R Z7153 u99 99),Z3325,Z3325⟩,Z4590⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4969 u42 42) u93 93) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u92 Z1326 92),(R (R Z5607 u102 102) u127 127),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R u57 Z2509 57),(R Z6430 u83 83),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3641⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5258 u42 42) u102 102) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u1 Z1672 1),(R (R Z5754 u42 42) u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2813 126),Z6662,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3882⟩,⟨⟨Z620,(R (R Z5380 u42 42) u106 106),Z620,Z620⟩,⟨Z1937,(R Z5872 u127 127),Z1937,Z1937⟩,⟨(R u57 Z3032 57),Z6900,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4429 u42 42) u106 106)⟩,⟨⟨Z1038,(R Z5508 u127 127),Z1038,Z1038⟩,⟨(R Z2241 u99 99),Z6172,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3373,Z7337,Z3373,Z3373⟩,(R Z4706 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5012 u42 42) u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u92 (R u84 Z1429 84) 92),Z5641,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6482,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3725⟩,⟨⟨Z440,Z5285,Z440,Z440⟩,⟨(R Z1761 u102 102),(R (R Z5770 u42 42) u106 106),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2864,(R Z6731 u68 68),Z2864,Z2864⟩,(R Z4067 u93 93)⟩,⟨⟨(R u80 Z681 80),(R Z5426 u93 93),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R u71 Z2018 71),(R Z5996 u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6975 u99 99),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,Z4490⟩,⟨⟨Z1112,(R (R Z5538 u93 93) u102 102),Z1112,Z1112⟩,⟨(R u46 Z2299 46),Z6232,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3430,(R (R Z7608 u83 83) u108 108),Z3430,Z3430⟩,(R (R Z4789 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4860 u42 42) u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z1175 71),(R (R Z5565 u93 93) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2407,(R Z6356 u82 82),Z2407,Z2407⟩,⟨Z3521,(R (R Z7778 u99 99) u108 108),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z308 7),(R Z5208 u93 93),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1554,(R (R Z5667 u42 42) u106 106),Z1554,Z1554⟩,⟨(R u116 Z2700 116),Z6572,(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3801⟩,⟨⟨Z500,Z5323,Z500,Z500⟩,⟨Z1833,Z5804,Z1833,Z1833⟩,⟨(R u57 Z2945 57),(R (R (R Z6835 u68 68) u88 88) u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4278⟩,⟨⟨(R u80 (R Z805 u79 79) 80),(R (R (R Z5454 u42 42) u102 102) u106 106),(R u80 (R Z805 u79 79) 80),(R u80 (R Z805 u79 79) 80)⟩,⟨Z2081,(R Z6050 u83 83),Z2081,Z2081⟩,⟨(R u126 Z3304 126),Z7059,(R u126 Z3304 126),(R u126 Z3304 126)⟩,(R (R Z4563 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4945,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u57 Z1245 57),Z5590,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z6398 u82 82),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z3591⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z5234 u93 93) u127 127),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1606,(R (R (R (R Z5716 u42 42) u102 102) u106 106) u127 127),Z1606,Z1606⟩,⟨(R (R Z2741 u54 54) u61 61),Z6628,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3858⟩,⟨⟨Z550,Z5358,Z550,Z550⟩,⟨Z1914,Z5854,Z1914,Z1914⟩,⟨(R u121 Z2963 121),Z6885,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R (R Z4382 u42 42) u93 93) u106 106)⟩,⟨⟨(R Z887 u20 20),Z5484,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2202,Z6124,Z2202,Z2202⟩,⟨Z3333,(R (R Z7211 u82 82) u108 108),Z3333,Z3333⟩,Z4603⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4981 u42 42) u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1358,(R (R Z5611 u42 42) u106 106),Z1358,Z1358⟩,⟨(R u57 Z2518 57),(R Z6438 u83 83),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3647⟩,⟨⟨(R u1 Z401 1),(R (R Z5269 u42 42) u106 106),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u65 Z1694 65),(R (R Z5758 u42 42) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2826,(R Z6676 u108 108),Z2826,Z2826⟩,Z3927⟩,⟨⟨Z632,(R Z5407 u127 127),Z632,Z632⟩,⟨(R u7 Z1984 7),(R Z5960 u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3047 121),(R Z6913 u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z4435⟩,⟨⟨Z1049,(R Z5514 u93 93),Z1049,Z1049⟩,⟨Z2250,(R Z6190 u88 88),Z2250,Z2250⟩,⟨Z3385,(R Z7370 u99 99),Z3385,Z3385⟩,(R Z4719 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5016 u42 42) u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u92 (R u84 Z1435 84) 92),(R Z5646 u127 127),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R Z2611 u82 82),(R Z6498 u88 88),(R Z2611 u82 82),(R Z2611 u82 82)⟩,Z3752⟩,⟨⟨Z451,Z5290,Z451,Z451⟩,⟨Z1768,(R (R Z5774 u42 42) u106 106),Z1768,Z1768⟩,⟨(R Z2875 u127 127),(R Z6743 u68 68),(R Z2875 u127 127),(R Z2875 u127 127)⟩,Z4086⟩,⟨⟨(R u80 Z692 80),(R (R Z5430 u93 93) u127 127),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z2030,(R Z6006 u68 68),Z2030,Z2030⟩,⟨(R u126 Z3199 126),(R Z6986 u88 88),(R u126 Z3199 126),(R u126 Z3199 126)⟩,Z4506⟩,⟨⟨(R Z1126 u88 88),(R (R (R Z5543 u42 42) u93 93) u106 106),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2308,(R Z6244 u83 83),Z2308,Z2308⟩,⟨Z3445,(R (R Z7623 u83 83) u108 108),Z3445,Z3445⟩,(R Z4812 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4864 u42 42) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1197,(R Z5577 u93 93),Z1197,Z1197⟩,⟨Z2418,(R Z6368 u82 82),Z2418,Z2418⟩,⟨Z3546,(R Z7798 u99 99),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z314 7),Z5217,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1559,(R (R (R Z5671 u42 42) u106 106) u127 127),Z1559,Z1559⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6584,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z3821⟩,⟨⟨Z515,(R (R (R Z5330 u42 42) u93 93) u106 106),Z515,Z515⟩,⟨(R (R (R Z1866 u68 68) u99 99) u108 108),Z5819,(R (R (R Z1866 u68 68) u99 99) u108 108),(R (R (R Z1866 u68 68) u99 99) u108 108)⟩,⟨(R u121 Z2949 121),(R Z6853 u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4322⟩,⟨⟨(R u1 Z814 1),(R (R Z5463 u102 102) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u57 Z2097 57),(R Z6060 u88 88),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3317,(R Z7102 u83 83),Z3317,Z3317⟩,(R (R Z4577 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4953,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u121 Z1276 121),(R Z5597 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2459,(R (R Z6406 u83 83) u88 88),Z2459,Z2459⟩,Z3613⟩,⟨⟨(R u7 Z338 7),Z5244,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5728 u102 102),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2761,(R Z6636 u99 99),Z2761,Z2761⟩,Z3862⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R (R Z5372 u102 102) u127 127),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R Z1921 u102 102),(R Z5862 u127 127),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6890 u88 88),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z4392 u93 93)⟩,⟨⟨(R Z938 u20 20),(R Z5498 u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2209,Z6138,Z2209,Z2209⟩,⟨Z3341,(R Z7265 u99 99),Z3341,Z3341⟩,(R Z4619 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4991 u102 102),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1365 u28 28),(R (R Z5615 u42 42) u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2538 121),(R Z6450 u88 88),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3663⟩,⟨⟨(R u65 Z415 65),(R (R Z5273 u42 42) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1712,(R (R Z5762 u42 42) u106 106),Z1712,Z1712⟩,⟨Z2836,(R Z6692 u108 108),Z2836,Z2836⟩,(R (R Z4010 u42 42) u106 106)⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z5418 u93 93),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R u7 Z1992 7),(R (R Z5974 u68 68) u82 82),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z3069 u127 127),Z6924,(R Z3069 u127 127),(R Z3069 u127 127)⟩,Z4459⟩,⟨⟨(R Z1073 u93 93),(R Z5518 u93 93),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2260,(R Z6206 u99 99),Z2260,Z2260⟩,⟨Z3412,(R Z7538 u82 82),Z3412,Z3412⟩,(R Z4750 u127 127)⟩⟩,⟨⟨⟨Z268,(R (R (R Z5020 u42 42) u106 106) u127 127),Z268,Z268⟩,⟨(R u92 Z1443 92),Z5650,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2631,(R (R Z6508 u88 88) u99 99),Z2631,Z2631⟩,Z3762⟩,⟨⟨(R Z462 u42 42),(R Z5302 u127 127),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1789,(R (R (R Z5778 u42 42) u106 106) u127 127),Z1789,Z1789⟩,⟨Z2888,(R Z6756 u68 68),Z2888,Z2888⟩,(R Z4210 u102 102)⟩,⟨⟨(R u7 Z720 7),Z5434,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z2052,(R (R Z6014 u68 68) u108 108),Z2052,Z2052⟩,⟨(R u126 Z3204 126),(R (R Z7018 u99 99) u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R (R (R Z4516 u42 42) u102 102) u106 106)⟩,⟨⟨(R u7 Z1132 7),(R (R (R Z5547 u42 42) u93 93) u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2342 u110 110),Z6260,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3489,(R Z7704 u88 88),Z3489,Z3489⟩,(R Z4822 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4873,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1205 u20 20),(R Z5581 u93 93),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2427,(R (R Z6376 u82 82) u99 99),Z2427,Z2427⟩,⟨Z3564,Z7811,Z3564,Z3564⟩⟩,⟨⟨(R u71 Z319 71),(R Z5222 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1571,(R (R (R Z5708 u42 42) u102 102) u106 106),Z1571,Z1571⟩,⟨(R u116 Z2709 116),Z6598,(R u116 Z2709 116),(R u116 Z2709 116)⟩,Z3827⟩,⟨⟨Z535,(R Z5337 u93 93),Z535,Z535⟩,⟨Z1876,Z5829,Z1876,Z1876⟩,⟨(R u121 Z2955 121),(R (R Z6859 u68 68) u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4342⟩,⟨⟨(R u65 Z854 65),(R (R Z5467 u42 42) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u121 Z2123 121),Z6082,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3321,(R (R Z7124 u88 88) u108 108),Z3321,Z3321⟩,(R (R Z4582 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4958,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1296,(R Z5601 u102 102),Z1296,Z1296⟩,⟨(R u80 Z2490 80),(R (R Z6422 u83 83) u99 99),(R u80 Z2490 80),(R u80 Z2490 80)⟩,Z3617⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z5248 u42 42) u106 106),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1659,(R (R Z5737 u102 102) u127 127),Z1659,Z1659⟩,⟨(R u126 Z2800 126),(R Z6650 u99 99),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3868⟩,⟨⟨Z599,(R (R Z5376 u42 42) u106 106),Z599,Z599⟩,⟨(R u46 Z1926 46),(R Z5867 u127 127),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u57 Z3022 57),Z6895,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4408 u93 93)⟩,⟨⟨Z943,Z5504,Z943,Z943⟩,⟨(R (R Z2237 u99 99) u108 108),Z6152,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3355,(R Z7275 u99 99),Z3355,Z3355⟩,Z4674⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z5002 u42 42) u102 102) u106 106),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u92 (R u84 Z1422 84) 92),(R Z5631 u127 127),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R u121 Z2547 121),(R Z6468 u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3696⟩,⟨⟨(R u65 Z427 65),Z5278,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1741,(R (R Z5766 u42 42) u106 106),Z1741,Z1741⟩,⟨Z2848,Z6708,Z2848,Z2848⟩,Z4030⟩,⟨⟨(R u46 Z661 46),(R Z5422 u93 93),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u7 Z1997 7),(R Z5984 u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z6955 u82 82) u108 108),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R (R Z4474 u42 42) u106 106)⟩,⟨⟨Z1077,(R (R (R Z5522 u42 42) u93 93) u106 106),Z1077,Z1077⟩,⟨(R Z2264 u42 42),(R Z6218 u108 108),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3424,(R (R Z7579 u83 83) u88 88),Z3424,Z3424⟩,Z4776⟩⟩,⟨⟨⟨Z290,(R Z5041 u127 127),Z290,Z290⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5655 u102 102),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2635 u52 52),(R Z6516 u88 88),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3776⟩,⟨⟨(R Z488 u106 106),(R Z5309 u127 127),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨Z1819,(R (R (R Z5782 u42 42) u106 106) u127 127),Z1819,Z1819⟩,⟨(R u116 Z2905 116),(R Z6767 u68 68),(R u116 Z2905 116),(R u116 Z2905 116)⟩,Z4240⟩,⟨⟨(R u80 Z796 80),Z5438,(R u80 Z796 80),(R u80 Z796 80)⟩,⟨Z2064,(R Z6026 u68 68),Z2064,Z2064⟩,⟨Z3231,Z7024,Z3231,Z3231⟩,(R Z4548 u102 102)⟩,⟨⟨(R u7 Z1141 7),(R Z5551 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6276,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3498,(R (R (R Z7714 u88 88) u99 99) u108 108),Z3498,Z3498⟩,Z4831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4849 u42 42) u102 102) u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z1149 7),(R Z5561 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R (R Z6350 u82 82) u83 83),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3506,(R Z7769 u99 99),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z5198 u42 42) u106 106),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u126 Z1545 126),(R (R Z5664 u42 42) u106 106),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u116 Z2697 116),(R Z6530 u88 88),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3786⟩,⟨⟨Z496,Z5315,Z496,Z496⟩,⟨Z1827,(R (R (R Z5787 u42 42) u106 106) u127 127),Z1827,Z1827⟩,⟨(R Z2928 u88 88),(R (R (R Z6814 u68 68) u83 83) u108 108),(R Z2928 u88 88),(R Z2928 u88 88)⟩,(R (R Z4274 u42 42) u106 106)⟩,⟨⟨(R u80 Z801 80),(R Z5443 u102 102),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨(R Z2078 u102 102),Z6040,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u126 Z3301 126),(R Z7040 u83 83),(R u126 Z3301 126),(R u126 Z3301 126)⟩,(R (R Z4560 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4937,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 Z1239 57),(R Z5587 u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2450 u79 79) u127 127),(R (R Z6386 u82 82) u108 108),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3575,(R (R Z7827 u99 99) u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z328 71),(R Z5230 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z5713 u42 42) u102 102) u106 106),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨Z2719,(R Z6616 u108 108),Z2719,Z2719⟩,Z3833⟩,⟨⟨(R Z545 u79 79),(R Z5351 u127 127),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1894,(R Z5836 u127 127),Z1894,Z1894⟩,⟨(R u121 Z2960 121),(R Z6875 u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4374 u93 93)⟩,⟨⟨Z884,(R (R (R Z5472 u42 42) u106 106) u127 127),Z884,Z884⟩,⟨Z2194,(R Z6114 u82 82),Z2194,Z2194⟩,⟨Z3326,(R (R Z7154 u99 99) u108 108),Z3326,Z3326⟩,Z4594⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4971 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1339 u82 82),(R (R Z5608 u42 42) u106 106),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u57 Z2512 57),(R Z6432 u83 83),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3642⟩,⟨⟨(R u1 Z392 1),(R Z5260 u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u1 Z1674 1),(R (R Z5755 u42 42) u106 106),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u126 Z2816 126),Z6664,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3883⟩,⟨⟨Z621,(R (R (R Z5381 u42 42) u106 106) u127 127),Z621,Z621⟩,⟨(R u46 Z1939 46),(R Z5954 u68 68),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u57 Z3033 57),(R Z6904 u83 83),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4430 u42 42) u106 106)⟩,⟨⟨Z1044,(R (R Z5510 u93 93) u102 102),Z1044,Z1044⟩,⟨Z2247,(R Z6180 u82 82),Z2247,Z2247⟩,⟨Z3375,Z7338,Z3375,Z3375⟩,(R Z4707 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5013 u42 42) u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u92 Z1430 92),(R Z5642 u127 127),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6484,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3726⟩,⟨⟨Z441,Z5286,Z441,Z441⟩,⟨(R Z1762 u106 106),(R (R Z5771 u42 42) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2872 u127 127),(R (R Z6735 u68 68) u83 83),(R Z2872 u127 127),(R Z2872 u127 127)⟩,Z4071⟩,⟨⟨Z683,(R Z5427 u93 93),Z683,Z683⟩,⟨(R u71 Z2019 71),(R Z5998 u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6976,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4494⟩,⟨⟨(R (R Z1123 u82 82) u88 88),(R (R Z5539 u93 93) u102 102),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R u46 Z2300 46),(R Z6238 u82 82),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3437,(R (R Z7613 u83 83) u99 99),Z3437,Z3437⟩,(R Z4799 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4861 u42 42) u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1177 u83 83) u88 88),(R Z5566 u93 93),(R (R Z1177 u83 83) u88 88),(R (R Z1177 u83 83) u88 88)⟩,⟨Z2409,(R (R Z6358 u82 82) u88 88),Z2409,Z2409⟩,⟨Z3522,(R Z7779 u99 99),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z309 7),Z5209,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1556,(R (R Z5668 u42 42) u106 106),Z1556,Z1556⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z6574 u99 99),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z3803⟩,⟨⟨Z503,(R Z5326 u127 127),Z503,Z503⟩,⟨Z1836,(R Z5810 u127 127),Z1836,Z1836⟩,⟨(R u57 Z2946 57),(R Z6848 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4306⟩,⟨⟨(R u80 (R Z806 u79 79) 80),(R Z5456 u102 102),(R u80 (R Z806 u79 79) 80),(R u80 (R Z806 u79 79) 80)⟩,⟨(R Z2082 u102 102),(R Z6052 u83 83),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u126 Z3305 126),(R Z7090 u82 82),(R u126 Z3305 126),(R u126 Z3305 126)⟩,(R (R Z4566 u42 42) u106 106)⟩⟩,⟨⟨⟨Z35,Z4950,Z35,Z35⟩,⟨(R u57 Z1248 57),Z5591,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2454,(R Z6400 u82 82),Z2454,Z2454⟩,Z3594⟩,⟨⟨Z334,Z5235,Z334,Z334⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5721 u102 102),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6630 u99 99),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3859⟩,⟨⟨Z555,(R Z5362 u127 127),Z555,Z555⟩,⟨(R Z1918 u102 102),Z5858,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u121 Z2964 121),(R Z6887 u82 82),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R (R Z4383 u42 42) u93 93) u106 106)⟩,⟨⟨(R Z890 u20 20),Z5485,(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z2204,(R Z6126 u88 88),Z2204,Z2204⟩,⟨Z3335,(R (R Z7223 u83 83) u108 108),Z3335,Z3335⟩,Z4607⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4982,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1361,(R (R Z5612 u42 42) u106 106),Z1361,Z1361⟩,⟨(R u57 Z2521 57),(R Z6440 u83 83),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3649⟩,⟨⟨(R u1 Z402 1),(R (R Z5270 u42 42) u106 106),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u65 Z1695 65),(R (R Z5759 u42 42) u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2827,Z6680,Z2827,Z2827⟩,Z3939⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R Z5411 u127 127),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R u7 Z1986 7),(R Z5962 u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3058 121),Z6916,(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z4455⟩,⟨⟨Z1053,(R Z5515 u93 93),Z1053,Z1053⟩,⟨Z2251,(R Z6192 u88 88),Z2251,Z2251⟩,⟨Z3386,(R (R Z7379 u99 99) u108 108),Z3386,Z3386⟩,(R Z4720 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5017 u42 42) u106 106),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u92 (R u84 Z1437 84) 92),Z5647,(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨Z2613,(R Z6500 u88 88),Z2613,Z2613⟩,Z3754⟩,⟨⟨Z452,(R Z5291 u127 127),Z452,Z452⟩,⟨Z1773,(R (R Z5775 u42 42) u106 106),Z1773,Z1773⟩,⟨(R Z2876 u127 127),(R (R Z6744 u68 68) u108 108),(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z4114⟩,⟨⟨(R Z703 u110 110),Z5431,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z2041,(R Z6008 u68 68),Z2041,Z2041⟩,⟨(R u126 Z3200 126),(R Z6987 u88 88),(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R Z4510 u127 127)⟩,⟨⟨(R Z1127 u82 82),(R (R (R Z5544 u42 42) u93 93) u106 106),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2310,Z6248,Z2310,Z2310⟩,⟨Z3446,(R (R Z7627 u83 83) u108 108),Z3446,Z3446⟩,(R Z4813 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4865 u42 42) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1198,(R Z5578 u93 93),Z1198,Z1198⟩,⟨Z2420,(R Z6370 u82 82),Z2420,Z2420⟩,⟨Z3547,(R (R Z7799 u99 99) u108 108),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z315 7),Z5218,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1560,Z5685,Z1560,Z1560⟩,⟨(R u116 Z2706 116),(R Z6586 u108 108),(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3823⟩,⟨⟨Z517,(R Z5332 u93 93),Z517,Z517⟩,⟨Z1871,Z5824,Z1871,Z1871⟩,⟨(R u121 Z2951 121),(R Z6855 u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4326 u102 102)⟩,⟨⟨(R u1 Z817 1),(R (R Z5464 u42 42) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u57 Z2099 57),Z6066,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3318,(R (R Z7103 u83 83) u108 108),Z3318,Z3318⟩,(R (R Z4578 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4954,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u121 Z1277 121),(R (R (R Z5598 u42 42) u102 102) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2479 u16 16) u64 64),(R (R Z6408 u83 83) u88 88),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3614⟩,⟨⟨(R u7 Z340 7),Z5245,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u92 (R u80 Z1638 80) 92),(R Z5732 u102 102),(R u92 (R u80 Z1638 80) 92),(R u92 (R u80 Z1638 80) 92)⟩,⟨Z2766,(R (R Z6638 u99 99) u108 108),Z2766,Z2766⟩,Z3863⟩,⟨⟨(R u80 Z573 80),(R (R Z5373 u42 42) u106 106),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R Z1922 u102 102),Z5863,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u57 Z3019 57),Z6892,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4402 u93 93)⟩,⟨⟨(R Z940 u20 20),Z5500,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2210,(R Z6144 u99 99),Z2210,Z2210⟩,⟨Z3351,(R Z7268 u108 108),Z3351,Z3351⟩,Z4644⟩⟩,⟨⟨⟨Z156,(R (R Z4992 u42 42) u106 106),Z156,Z156⟩,⟨(R u92 Z1373 92),(R (R (R Z5616 u42 42) u106 106) u127 127),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R u121 Z2541 121),(R Z6452 u88 88),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3665⟩,⟨⟨(R u65 Z418 65),(R (R Z5274 u42 42) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1718,(R (R Z5763 u42 42) u106 106),Z1718,Z1718⟩,⟨Z2838,(R Z6698 u108 108),Z2838,Z2838⟩,(R (R Z4012 u42 42) u106 106)⟩,⟨⟨Z652,(R Z5419 u93 93),Z652,Z652⟩,⟨(R u7 Z1993 7),(R (R Z5976 u68 68) u82 82),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3071,(R Z6925 u99 99),Z3071,Z3071⟩,Z4462⟩,⟨⟨(R Z1074 u93 93),(R Z5519 u93 93),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2261,(R Z6208 u99 99),Z2261,Z2261⟩,⟨Z3413,(R (R Z7547 u82 82) u99 99),Z3413,Z3413⟩,Z4771⟩⟩,⟨⟨⟨Z269,Z5034,Z269,Z269⟩,⟨Z1461,(R Z5651 u127 127),Z1461,Z1461⟩,⟨Z2632,(R Z6510 u88 88),Z2632,Z2632⟩,Z3763⟩,⟨⟨Z472,Z5305,Z472,Z472⟩,⟨Z1790,(R (R Z5779 u42 42) u106 106),Z1790,Z1790⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z6757 u68 68) u99 99),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R (R Z4215 u42 42) u106 106)⟩,⟨⟨(R u7 Z722 7),Z5435,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z2053,(R (R Z6016 u68 68) u108 108),Z2053,Z2053⟩,⟨(R u126 Z3206 126),(R Z7019 u99 99),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4525 u102 102)⟩,⟨⟨(R u7 Z1135 7),(R (R (R Z5548 u42 42) u93 93) u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2344 u110 110),Z6264,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3491,(R (R Z7705 u88 88) u99 99),Z3491,Z3491⟩,(R (R Z4825 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4891,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1206,(R (R Z5583 u93 93) u127 127),Z1206,Z1206⟩,⟨Z2428,(R Z6378 u82 82),Z2428,Z2428⟩,⟨Z3566,(R Z7812 u108 108),Z3566,Z3566⟩⟩,⟨⟨(R u71 Z321 71),(R Z5223 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1572,(R (R (R Z5709 u42 42) u102 102) u106 106),Z1572,Z1572⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6600,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,Z3828⟩,⟨⟨(R Z540 u79 79),(R (R Z5339 u93 93) u127 127),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1879,(R Z5831 u127 127),Z1879,Z1879⟩,⟨(R u121 Z2956 121),(R (R Z6864 u68 68) u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4350⟩,⟨⟨(R u65 Z856 65),(R (R Z5468 u42 42) u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u121 Z2125 121),Z6092,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3322,(R Z7145 u99 99),Z3322,Z3322⟩,(R (R Z4583 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4965 u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5603 u102 102),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u80 Z2500 80),(R (R Z6424 u83 83) u99 99),(R u80 Z2500 80),(R u80 Z2500 80)⟩,Z3619⟩,⟨⟨(R u71 Z364 71),Z5250,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u1 Z1663 1),(R Z5743 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2803 126),(R Z6652 u99 99),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3875⟩,⟨⟨Z602,(R (R Z5377 u42 42) u106 106),Z602,Z602⟩,⟨Z1928,(R Z5868 u127 127),Z1928,Z1928⟩,⟨(R u57 Z3029 57),Z6896,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4414 u93 93)⟩,⟨⟨Z1023,(R Z5505 u127 127),Z1023,Z1023⟩,⟨(R Z2238 u108 108),Z6160,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3357,(R Z7283 u108 108),Z3357,Z3357⟩,Z4694⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z5006 u102 102),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R Z5637 u127 127),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R u121 Z2548 121),Z6472,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3703⟩,⟨⟨(R u65 Z428 65),Z5279,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1754,(R (R (R Z5767 u42 42) u106 106) u127 127),Z1754,Z1754⟩,⟨Z2854,(R Z6713 u68 68),Z2854,Z2854⟩,Z4042⟩,⟨⟨(R u46 Z670 46),(R Z5423 u93 93),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u71 Z2007 71),(R (R Z5986 u68 68) u88 88),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6965 u83 83),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,(R (R Z4475 u42 42) u106 106)⟩,⟨⟨Z1079,(R Z5525 u93 93),Z1079,Z1079⟩,⟨(R Z2268 u42 42),Z6222,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3425,(R (R (R Z7584 u83 83) u88 88) u108 108),Z3425,Z3425⟩,Z4780⟩⟩,⟨⟨⟨Z294,(R Z5046 u127 127),Z294,Z294⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5656 u102 102),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2665 u83 83) u99 99),(R (R Z6518 u88 88) u108 108),(R (R Z2665 u83 83) u99 99),(R (R Z2665 u83 83) u99 99)⟩,Z3778⟩,⟨⟨(R Z489 u106 106),Z5310,(R Z489 u106 106),(R Z489 u106 106)⟩,⟨Z1820,(R (R Z5783 u42 42) u106 106),Z1820,Z1820⟩,⟨(R u116 Z2909 116),(R (R Z6772 u68 68) u99 99),(R u116 Z2909 116),(R u116 Z2909 116)⟩,Z4248⟩,⟨⟨(R u80 Z797 80),Z5439,(R u80 Z797 80),(R u80 Z797 80)⟩,⟨Z2073,(R Z6028 u68 68),Z2073,Z2073⟩,⟨(R (R Z3232 u61 61) u64 64),Z7026,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R (R Z4551 u102 102) u127 127)⟩,⟨⟨(R u7 Z1143 7),(R Z5556 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z6280 u108 108),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3500,(R (R Z7715 u88 88) u99 99),Z3500,Z3500⟩,Z4832⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24582 ok24582)
