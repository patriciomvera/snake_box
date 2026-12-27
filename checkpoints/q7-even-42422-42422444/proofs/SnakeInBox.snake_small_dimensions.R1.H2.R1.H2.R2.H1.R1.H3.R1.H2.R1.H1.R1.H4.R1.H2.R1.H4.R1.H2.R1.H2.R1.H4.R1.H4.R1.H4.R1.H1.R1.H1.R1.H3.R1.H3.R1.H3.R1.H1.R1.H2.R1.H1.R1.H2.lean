import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s36982 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3449251) (lf 6051225687487578062860) (lf 90117)) (node (lf 11208532131) (lf 1008892084881096732) (lf 11208532131) (lf 11208532131)) (node (lf 126457663258818) (lf 109956263641146) (lf 126457663258818) (lf 126457663258818)) (node (lf 16175177901) (lf 1103489669972656136) (lf 16175177901) (lf 16175177901))) (node (node (lf 1155085) (lf 128655075131403) (lf 7010528450110397169700) (lf 1155085)) (node (lf 10994736881380117200906) (lf 8855337969871575646252) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1712209) (lf 105561572606016) (lf 1712209) (lf 1712209)) (node (lf 2056371) (lf 1130493676490096662) (lf 2056371) (lf 2056371))) (node (node (lf 7748434236364146507923) (lf 7379400274593406222360) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16174817457) (lf 900818887158333492) (lf 16174817457) (lf 16174817457)) (node (lf 1117015867253129368) (lf 123151745450060) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 3178761) (lf 1130534359360454692) (lf 3178761) (lf 3178761))) (node (node (lf 85232590831888008332066826) (lf 8486529178191163850776) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 864795044384964764) (lf 1116998272918945856) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15772475619) (lf 126452293746772) (lf 15772475619) (lf 15772475619)) (node (lf 3473723) (lf 1103512764549021776) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597579) (lf 83572212318232) (lf 675621314945531924) (lf 1597579)) (node (lf 10773132750418740527108) (lf 9150638988642703196188) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14027399365) (lf 119852807913530) (lf 14027399365) (lf 14027399365)) (node (lf 13503584176538450182222) (lf 1130488178260787212) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 647185) (lf 128649974464519) (lf 8191210149419573297200) (lf 647185)) (node (lf 1351106279510458380) (lf 1080958476085788716) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 123709085524113) (lf 981890280339488832) (lf 123709085524113) (lf 123709085524113)) (node (lf 16577781975) (lf 1130491477735243802) (lf 16577781975) (lf 16577781975))) (node (node (lf 810733705035423890) (lf 810731500911099928) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1482805) (lf 98964502839348) (lf 1482805) (lf 1482805)) (node (lf 794715) (lf 1117012562409111628) (lf 794715) (lf 794715)) (node (lf 3326223) (lf 1130500274902138922) (lf 3326223) (lf 3326223))) (node (node (lf 1946329101) (lf 774704902915325980) (lf 1946329101) (lf 1946329101)) (node (lf 175926223028272) (lf 117659958689876) (lf 175926223028272) (lf 175926223028272)) (node (lf 1099008066820260004) (lf 8855473103149164445786) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3195211) (lf 666607518621007880) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9463472261) (lf 94561892663303) (lf 7674755343157132083220) (lf 9463472261)) (node (lf 125905692565637) (lf 100067101540396) (lf 125905692565637) (lf 125905692565637)) (node (lf 129207314768067) (lf 1026943867054456890) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129856913457) (lf 1130517865075179532) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 2214731785) (lf 126450682920971) (lf 2214731785) (lf 2214731785)) (node (lf 11879702695) (lf 8855491092258906521644) (lf 11879702695) (lf 11879702695)) (node (lf 14698569875) (lf 1035937872303718472) (lf 14698569875) (lf 14698569875)) (node (lf 2105581) (lf 1103473178908606496) (lf 2105581) (lf 2105581))) (node (node (lf 117659959230615) (lf 83567984459800) (lf 117659959230615) (lf 117659959230615)) (node (lf 16577388711) (lf 8855446060660679245876) (lf 16577388711) (lf 16577388711)) (node (lf 69825364451407) (lf 126452293746764) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178789) (lf 1103496269726875696) (lf 3178789) (lf 3178789))) (node (node (lf 4228112411) (lf 1035927980323160092) (lf 4228112411) (lf 4228112411)) (node (lf 14161584323) (lf 1026940574022533210) (lf 14161584323) (lf 14161584323)) (node (lf 66527500755045) (lf 1053967665586847844) (lf 66527500755045) (lf 66527500755045)) (node (lf 3342687) (lf 855758702970912776) (lf 3342687) (lf 3342687)))) (node (node (node (lf 79791760533807327459983364) (lf 98961684070411) (lf 7674755344256643710998) (lf 79791760533807327459983364)) (node (lf 11879637157) (lf 1053936877918699564) (lf 11879637157) (lf 11879637157)) (node (lf 5436465227) (lf 136347898544186) (lf 5436465227) (lf 5436465227)) (node (lf 1153054011597390000) (lf 1130500273425743892) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 7674638256168252833928) (lf 1008926172627337306) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1369155862660481040) (lf 100067638755380) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 14967038163) (lf 8855446071655795523656) (lf 14967038163) (lf 14967038163)) (node (lf 1157561459784024256) (lf 1103473179177041956) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 10268893321) (lf 981868287690899480) (lf 10268893321) (lf 10268893321)) (node (lf 2039989) (lf 123157516910650) (lf 2039989) (lf 2039989)) (node (lf 15101321425) (lf 1117012562409111636) (lf 15101321425) (lf 15101321425)) (node (lf 3440941) (lf 1130534361105285182) (lf 3440941) (lf 3440941))) (node (node (lf 88521223381137) (lf 900805692481929244) (lf 88521223381137) (lf 88521223381137)) (node (lf 97926681079912863791333380) (lf 1080992565644099690) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1630363545429098538) (lf 1130484879457419272) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3162479) (lf 6493920523659648335884) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 155659) (lf 3187075) (lf 7010501415318493364236) (lf 155659)) (node (lf 11476983971) (lf 1080949679992766492) (lf 11476983971) (lf 11476983971)) (node (lf 1646665) (lf 1035937872303685690) (lf 1646665) (lf 1646665)) (node (lf 62129856929895) (lf 1103496267042521096) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 81000833945388945089052676) (lf 131953610285168) (lf 7231979450987862016036) (lf 81000833945388945089052676)) (node (lf 129204361715875) (lf 963864884029259820) (lf 129204361715875) (lf 129204361715875)) (node (lf 53331750395977) (lf 1026926274868314176) (lf 53331750395977) (lf 53331750395977)) (node (lf 9224480056518695862450) (lf 1130496975025029142) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 29139004497941) (lf 8486204919017992585240) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466419) (lf 8486403092794760036404) (lf 1466419) (lf 1466419)) (node (lf 6376087579) (lf 131948912214092) (lf 6376087579) (lf 6376087579)) (node (lf 3293449) (lf 1103486373450989606) (lf 3293449) (lf 3293449))) (node (node (lf 85772310036618) (lf 8855473066865280729112) (lf 85772310036618) (lf 85772310036618)) (node (lf 69823350956063) (lf 1035937877672640584) (lf 69823350956063) (lf 69823350956063)) (node (lf 15772442787) (lf 1117024657037197396) (lf 15772442787) (lf 15772442787)) (node (lf 3309887) (lf 1130534363252768862) (lf 3309887) (lf 3309887)))) (node (node (node (lf 873787397950750852) (lf 774704907143184412) (lf 6272613642368306118676) (lf 873787397950750852)) (node (lf 12148056227) (lf 810742494819418156) (lf 12148056227) (lf 12148056227)) (node (lf 1663051) (lf 128649974677562) (lf 1663051) (lf 1663051)) (node (lf 132507192058063) (lf 1130493675819008012) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1187979) (lf 105558753935367) (lf 8781532989073698357310) (lf 1187979)) (node (lf 103915460059301) (lf 8412697176895033917484) (lf 103915460059301) (lf 103915460059301)) (node (lf 1008921229322158224) (lf 1026926276613275712) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2039929) (lf 1103478676064174106) (lf 2039929) (lf 2039929))) (node (node (lf 47830433718291) (lf 8855247886883911794712) (lf 47830433718291) (lf 47830433718291)) (node (lf 169328347742228) (lf 1035926877187506228) (lf 169328347742228) (lf 169328347742228)) (node (lf 794709) (lf 1053965465221333068) (lf 794709) (lf 794709)) (node (lf 3227927) (lf 1103496269324222506) (lf 3227927) (lf 3227927))) (node (node (lf 86322065875085) (lf 7379508363183486566428) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953575601) (lf 126456051843156) (lf 12953575601) (lf 12953575601)) (node (lf 1892455) (lf 9150666044325327929434) (lf 1892455) (lf 1892455)) (node (lf 3244369) (lf 7231817306008113594376) (lf 3244369) (lf 3244369)))) (node (node (node (lf 10000375941) (lf 981879286095626284) (lf 7231844335302459260950) (lf 10000375941)) (node (lf 161630826807302) (lf 1035927981396901932) (lf 161630826807302) (lf 161630826807302)) (node (lf 1053962173196812426) (lf 123153758814266) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1657386792662138928) (lf 1130534357749841932) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 5436088337) (lf 136348770959436) (lf 5436088337) (lf 5436088337)) (node (lf 12819226795) (lf 1080958477025542188) (lf 12819226795) (lf 12819226795)) (node (lf 5704818709) (lf 109959619117128) (lf 5704818709) (lf 5704818709)) (node (lf 1941693) (lf 1103478676466827296) (lf 1941693) (lf 1941693))) (node (node (lf 13745439023113) (lf 1080947480969297944) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802505322663) (lf 1026919679543509044) (lf 135802505322663) (lf 135802505322663)) (node (lf 105785658228184424664121374) (lf 1117024657037197388) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3162407) (lf 134701986414640) (lf 3162407) (lf 3162407))) (node (node (lf 6375858207) (lf 85767544586268) (lf 6375858207) (lf 6375858207)) (node (lf 1859779) (lf 119858982273114) (lf 1859779) (lf 1859779)) (node (lf 66527500755017) (lf 9150639029324633423974) (lf 66527500755017) (lf 66527500755017)) (node (lf 3424613) (lf 882780300735184904) (lf 3424613) (lf 3424613)))) (node (node (node (lf 13490004101) (lf 12214288391) (lf 6493974574551758274586) (lf 13490004101)) (node (lf 11879637129) (lf 864785691555921964) (lf 11879637129) (lf 11879637129)) (node (lf 7449731147) (lf 8412616123096857378880) (lf 7449731147) (lf 7449731147)) (node (lf 679987) (lf 1103496267847827476) (lf 679987) (lf 679987))) (node (node (lf 1812127763) (lf 1117015862219309152) (lf 1812127763) (lf 1812127763)) (node (lf 106114751783085) (lf 981883680853540916) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101255881) (lf 9150611991234194735176) (lf 15101255881) (lf 15101255881)) (node (lf 3219847) (lf 1103478676735262756) (lf 3219847) (lf 3219847))) (node (node (lf 10805780629) (lf 1116976278525280280) (lf 10805780629) (lf 10805780629)) (node (lf 34638576115755) (lf 131953610063930) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101206689) (lf 1053965465221333076) (lf 15101206689) (lf 15101206689)) (node (lf 3260721) (lf 1103503967650562116) (lf 3260721) (lf 3260721))) (node (node (lf 123708011454621) (lf 900805695837372444) (lf 123708011454621) (lf 123708011454621)) (node (lf 109964384813188) (lf 131953610178672) (lf 109964384813188) (lf 109964384813188)) (node (lf 131407411962059) (lf 1130488177992351752) (lf 131407411962059) (lf 131407411962059)) (node (lf 3342703) (lf 7674512144379207122956) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 548899) (lf 3383707) (lf 7010555458514021908492) (lf 548899)) (node (lf 15235113123) (lf 8855401011470265925660) (lf 15235113123) (lf 15235113123)) (node (lf 57729796874249) (lf 119852807847994) (lf 57729796874249) (lf 57729796874249)) (node (lf 69826572574799) (lf 134699302060040) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 95118293082253) (lf 5100748811) (lf 765703203097755686) (lf 95118293082253)) (node (lf 1053936882281627786) (lf 1035922479140929580) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 101553310987325458780586000) (lf 1116998268757901376) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023543) (lf 1103489670912180246) (lf 2023543) (lf 2023543))) (node (node (lf 46732801187861) (lf 6641602569237720039448) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959840803) (lf 98961684267060) (lf 3959840803) (lf 3959840803)) (node (lf 122610245066955) (lf 1080981565829988428) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244301) (lf 1103496269055787046) (lf 3244301) (lf 3244301))) (node (node (lf 119857170497674) (lf 1053925884144992280) (lf 119857170497674) (lf 119857170497674)) (node (lf 106115691372719) (lf 119858981978188) (lf 106115691372719) (lf 106115691372719)) (node (lf 1603338648727339076) (lf 1035945570495938646) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3440961) (lf 6051162634893771505672) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483101701) (lf 85771235721244) (lf 6272631656766815633428) (lf 2483101701)) (node (lf 12148121765) (lf 810742496564248620) (lf 12148121765) (lf 12148121765)) (node (lf 58829979639883) (lf 981902372551442490) (lf 58829979639883) (lf 58829979639883)) (node (lf 1080995317913796814) (lf 1130496974353940492) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1695883) (lf 1053947873035026443) (lf 7674755369545411149892) (lf 1695883)) (node (lf 130303739076749) (lf 9150566939844758159404) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728595) (lf 8855491103254022799424) (lf 1728595) (lf 1728595)) (node (lf 25233924200) (lf 1130514567479771162) (lf 25233924200) (lf 25233924200))) (node (node (lf 10256777031044749778950) (lf 864791194214334488) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12685058197) (lf 98964502904884) (lf 12685058197) (lf 12685058197)) (node (lf 696349) (lf 1035953265466703948) (lf 696349) (lf 696349)) (node (lf 3162395) (lf 138000118644778) (lf 3162395) (lf 3162395))) (node (node (lf 846764701413228684) (lf 8486313007608072929308) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 106115557105825) (lf 12214845524) (lf 106115557105825) (lf 106115557105825)) (node (lf 13208400238713586335782) (lf 9150666047623862812768) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3490133) (lf 720650714149552136) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13221666949) (lf 1116987274916986924) (lf 6494019608349008805910) (lf 13221666949)) (node (lf 12282290339) (lf 100067101884460) (lf 12282290339) (lf 12282290339)) (node (lf 44535388921869) (lf 1117018059967332410) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507191877809) (lf 1103469879568367636) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11879456909) (lf 123154631229524) (lf 11879456909) (lf 11879456909)) (node (lf 16040583343) (lf 100067638345780) (lf 16040583343) (lf 16040583343)) (node (lf 12618104422856248672278) (lf 1035937872303784008) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1720444884563640382) (lf 1130511269347491872) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1261021641035644936) (lf 8412580072309605793816) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1499317) (lf 8855491096656953032756) (lf 1499317) (lf 1499317)) (node (lf 123710025195727) (lf 1080981565829988436) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309863) (lf 1103489673596534846) (lf 3309863) (lf 3309863))) (node (node (lf 35736342732825) (lf 864776895462899740) (lf 35736342732825) (lf 35736342732825)) (node (lf 46734143692867) (lf 1053967669344944228) (lf 46734143692867) (lf 46734143692867)) (node (lf 66528037642313) (lf 1117019159881777254) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359079) (lf 936823496263729160) (lf 3359079) (lf 3359079)))) (node (node (node (lf 106507) (lf 12214435851) (lf 882790196339834906) (lf 106507)) (node (lf 1351817) (lf 8486367059599694495788) (lf 1351817) (lf 1351817)) (node (lf 14966989007) (lf 963875879145537600) (lf 14966989007) (lf 14966989007)) (node (lf 2007267) (lf 137998642249748) (lf 2007267) (lf 2007267))) (node (node (lf 10403094675) (lf 1117021359777448042) (lf 10403094675) (lf 10403094675)) (node (lf 132504104607919) (lf 7379562419573154644020) (lf 132504104607919) (lf 132504104607919)) (node (lf 16711868569) (lf 1035937873914544200) (lf 16711868569) (lf 16711868569)) (node (lf 3285391) (lf 1103489671851704356) (lf 3285391) (lf 3285391))) (node (node (lf 10805780617) (lf 1035911484024717336) (lf 10805780617) (lf 10805780617)) (node (lf 1414164371814629402) (lf 105565330767936) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6913040483) (lf 1035953265466703956) (lf 6913040483) (lf 6913040483)) (node (lf 3391797) (lf 1130517869235929162) (lf 3391797) (lf 3391797))) (node (node (lf 1008911880453062808) (lf 1026906483658948636) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 125357748953220) (lf 105558753935418) (lf 125357748953220) (lf 125357748953220)) (node (lf 9224444023324234498218) (lf 1130493675550572552) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3482023) (lf 5682272791614206427148) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335429) (lf 3506559) (lf 7674701295563557027852) (lf 1335429)) (node (lf 55528894275619) (lf 981870489130188828) (lf 55528894275619) (lf 55528894275619)) (node (lf 13490495625) (lf 128649974612026) (lf 13490495625) (lf 13490495625)) (node (lf 69826438291535) (lf 1103463281961631756) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 774698310208405636) (lf 9328820282) (lf 792726999885283370) (lf 774698310208405636)) (node (lf 26941055131661) (lf 1008900880974118956) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085573321) (lf 8412697187890150195264) (lf 123709085573321) (lf 123709085573321)) (node (lf 8523800679) (lf 1130525562327777302) (lf 8523800679) (lf 8523800679))) (node (node (lf 99516339658901) (lf 8855211858086892765208) (lf 99516339658901) (lf 99516339658901)) (node (lf 12148170899) (lf 1035926877187440692) (lf 12148170899) (lf 12148170899)) (node (lf 1126021967331868874) (lf 1026940568519524428) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3211535) (lf 137999850209318) (lf 3211535) (lf 3211535))) (node (node (lf 2214830107) (lf 6641602571436743295004) (lf 2214830107) (lf 2214830107)) (node (lf 105565935550638) (lf 128655075131468) (lf 105565935550638) (lf 105565935550638)) (node (lf 1603338648727093284) (lf 1008926171754922074) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3178821) (lf 7453115184498247565320) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630618117) (lf 1008892087766876188) (lf 7674701299961603538964) (lf 4630618117)) (node (lf 15369412773) (lf 810742499382820908) (lf 15369412773) (lf 15369412773)) (node (lf 99740291233317385855918090) (lf 1026940568519524410) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1080995317645164718) (lf 1103489670241091596) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1140957193) (lf 117657073008716) (lf 999906876395864132) (lf 1140957193)) (node (lf 8707709976289488486540) (lf 8634112148975479734316) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698602707) (lf 1080969472141819968) (lf 14698602707) (lf 14698602707)) (node (lf 2105595) (lf 137999044902938) (lf 2105595) (lf 2105595))) (node (node (lf 118209782145171) (lf 1053942378564239384) (lf 118209782145171) (lf 118209782145171)) (node (lf 12282388631) (lf 8486484157588052852788) (lf 12282388631) (lf 12282388631)) (node (lf 69825498701915) (lf 125352782102604) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293467) (lf 1103489672657010736) (lf 3293467) (lf 3293467))) (node (node (lf 2214846487) (lf 864791194482769948) (lf 2214846487) (lf 2214846487)) (node (lf 1597507) (lf 1080981570527821910) (lf 1597507) (lf 1597507)) (node (lf 16040911015) (lf 9150621013826612281444) (lf 16040911015) (lf 16040911015)) (node (lf 3178845) (lf 6494019600652427411464) (lf 3178845) (lf 3178845)))) (node (node (node (lf 188423) (lf 900818886352863239) (lf 855766399552307222) (lf 188423)) (node (lf 15503646887) (lf 94563637608492) (lf 15503646887) (lf 15503646887)) (node (lf 44535388872717) (lf 1080992560946430010) (lf 44535388872717) (lf 44535388872717)) (node (lf 1153054011731837104) (lf 1103473178103300116) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 14026940553) (lf 131948912214023) (lf 14026940553) (lf 14026940553)) (node (lf 62126769446957) (lf 1035927981933772852) (lf 62126769446957) (lf 62126769446957)) (node (lf 16577716439) (lf 109959619182664) (lf 16577716439) (lf 16577716439)) (node (lf 17249018081) (lf 1130525562998865952) (lf 17249018081) (lf 17249018081))) (node (node (lf 10268893333) (lf 900803493995544600) (lf 10268893333) (lf 10268893333)) (node (lf 1499289) (lf 12214435898) (lf 1499289) (lf 1499289)) (node (lf 123160269340878) (lf 1026940568519524436) (lf 123160269340878) (lf 123160269340878)) (node (lf 3244331) (lf 1130517868430622782) (lf 3244331) (lf 3244331))) (node (node (lf 87045020344130017658339344) (lf 8412580074508629049372) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 55530505183301) (lf 1053968768856572006) (lf 55530505183301) (lf 55530505183301)) (node (lf 1925227) (lf 1117024657439916144) (lf 1925227) (lf 1925227)) (node (lf 3342697) (lf 5903624713299868942348) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1155211) (lf 125356540198919) (lf 7674701306558673305632) (lf 1155211)) (node (lf 58827831877675) (lf 900814489111822380) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040714443) (lf 1035933474257207360) (lf 16040714443) (lf 16040714443)) (node (lf 2023651) (lf 1130488178931875862) (lf 2023651) (lf 2023651))) (node (node (lf 12013723795) (lf 1117024658312331376) (lf 12013723795) (lf 12013723795)) (node (lf 106114751766673) (lf 8486367063997741006900) (lf 106114751766673) (lf 106114751766673)) (node (lf 16711753881) (lf 9150666034429723279432) (lf 16711753881) (lf 16711753881)) (node (lf 3449251) (lf 1130525563267301412) (lf 3449251) (lf 3449251))) (node (node (lf 32437673631771) (lf 8412679151501408124952) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953559197) (lf 1026926280371372096) (lf 12953559197) (lf 12953559197)) (node (lf 15504023779) (lf 125352782102612) (lf 15504023779) (lf 15504023779)) (node (lf 3522869) (lf 1130534361910591562) (lf 3522869) (lf 3522869))) (node (node (lf 2885984291) (lf 1116978477548535836) (lf 2885984291) (lf 2885984291)) (node (lf 15503843523) (lf 1035933474257109050) (lf 15503843523) (lf 15503843523)) (node (lf 16175177963) (lf 1103478674856214536) (lf 16175177963) (lf 16175177963)) (node (lf 3252619) (lf 7231799293808627335180) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 155653) (lf 3473785) (lf 6272586616372495335436) (lf 155653)) (node (lf 11476967587) (lf 1026906483659014172) (lf 11476967587) (lf 11476967587)) (node (lf 126458200129730) (lf 109956800512058) (lf 126458200129730) (lf 126458200129730)) (node (lf 15906676909) (lf 1130511267736879112) (lf 15906676909) (lf 15906676909))) (node (node (lf 24740152582149) (lf 128655075401834) (lf 765702103586127908) (lf 24740152582149)) (node (lf 96218878664867) (lf 9150485875051465343020) (lf 96218878664867) (lf 96218878664867)) (node (lf 44535523156041) (lf 963875879145603136) (lf 44535523156041) (lf 44535523156041)) (node (lf 1859795) (lf 1103473178237517846) (lf 1859795) (lf 1859795))) (node (node (lf 1220629) (lf 702645110390882328) (lf 1220629) (lf 1220629)) (node (lf 16174686353) (lf 8043681235024925491252) (lf 16174686353) (lf 16174686353)) (node (lf 136354475868312) (lf 125351037141068) (lf 136354475868312) (lf 136354475868312)) (node (lf 3211529) (lf 1130496976098770982) (lf 3211529) (lf 3211529))) (node (node (lf 85232590957989897477251082) (lf 8855464059666025971736) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1564735) (lf 105565331112000) (lf 1564735) (lf 1564735)) (node (lf 15504007363) (lf 1080992560946430036) (lf 15504007363) (lf 15504007363)) (node (lf 3522875) (lf 1130534362313244752) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335443) (lf 83567984181259) (lf 6051225691885624573972) (lf 1335443)) (node (lf 10773348923200854310916) (lf 9150666010240467468316) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 114912455598217) (lf 123151745450042) (lf 114912455598217) (lf 114912455598217)) (node (lf 132507192090855) (lf 1103469879031496716) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 253963) (lf 128649974464523) (lf 855780693203468336) (lf 253963)) (node (lf 1351104630041640972) (lf 1116987273641623596) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 132505178546321) (lf 8486529200181396406336) (lf 132505178546321) (lf 132505178546321)) (node (lf 16577781943) (lf 1130493676758532122) (lf 16577781943) (lf 16577781943))) (node (node (lf 810731505810817156) (lf 810731501447970840) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 29140480991253) (lf 981883680853753908) (lf 29140480991253) (lf 29140480991253)) (node (lf 745557) (lf 119855223881804) (lf 745557) (lf 745557)) (node (lf 3178773) (lf 1130507971483648042) (lf 3178773) (lf 3178773))) (node (node (lf 88521223397525) (lf 774704903452196892) (lf 88521223397525) (lf 88521223397525)) (node (lf 175926223028256) (lf 119858981978196) (lf 175926223028256) (lf 175926223028256)) (node (lf 1099004218327990436) (lf 1035947769519194202) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3342667) (lf 5903633718300100444168) (lf 3342667) (lf 3342667)))) (node (node (node (lf 10000343173) (lf 900814488306286599) (lf 1071938082557460500) (lf 10000343173)) (node (lf 125906229436549) (lf 963870387358842924) (lf 125906229436549) (lf 125906229436549)) (node (lf 981897982089117834) (lf 1035951066443415610) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129856716849) (lf 1130525561656688652) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3288473609) (lf 131948912148487) (lf 3288473609) (lf 3288473609)) (node (lf 12819243183) (lf 9150638997438796218412) (lf 12819243183) (lf 12819243183)) (node (lf 981902380672499858) (lf 1053952271081635912) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2105533) (lf 1130494776672829472) (lf 2105533) (lf 2105533))) (node (node (lf 117659959222418) (lf 83568521330712) (lf 117659959222418) (lf 117659959222418)) (node (lf 16577388695) (lf 8486529193584326639668) (lf 16577388695) (lf 16577388695)) (node (lf 69825364451359) (lf 1080992560946430028) (lf 69825364451359) (lf 69825364451359)) (node (lf 3195173) (lf 1130517867491098672) (lf 3195173) (lf 3195173))) (node (node (lf 6375596059) (lf 1080963976596946972) (lf 6375596059) (lf 6375596059)) (node (lf 15235326147) (lf 1035947773277290586) (lf 15235326147) (lf 15235326147)) (node (lf 57731273498697) (lf 9150666049822886068324) (lf 57731273498697) (lf 57731273498697)) (node (lf 3514795) (lf 7453367386077380771848) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9740205138888510980100) (lf 98965375320116) (lf 936831192845123606) (lf 9740205138888510980100)) (node (lf 1368229) (lf 1080958476085575724) (lf 1368229) (lf 1368229)) (node (lf 6376005711) (lf 900825483691229248) (lf 6376005711) (lf 6376005711)) (node (lf 974947) (lf 1130507970007253012) (lf 974947) (lf 974947))) (node (node (lf 1204243) (lf 1053962166686400519) (lf 1204243) (lf 1204243)) (node (lf 11216124835161333661712) (lf 900818886352912436) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 14430134423) (lf 8486529204579442917448) (lf 14430134423) (lf 14430134423)) (node (lf 3162371) (lf 1130494776941264932) (lf 3162371) (lf 3162371))) (node (node (lf 10268893321) (lf 1026904284635693080) (lf 10268893321) (lf 10268893321)) (node (lf 1581209) (lf 125356540198970) (lf 1581209) (lf 1581209)) (node (lf 15101321377) (lf 119855223881812) (lf 15101321377) (lf 15101321377)) (node (lf 3178801) (lf 1103492972534120516) (lf 3178801) (lf 3178801))) (node (node (lf 123705863938201) (lf 900805693018800156) (lf 123705863938201) (lf 123705863938201)) (node (lf 125907571876035) (lf 1117021362663129194) (lf 125907571876035) (lf 125907571876035)) (node (lf 1630363545428901930) (lf 1103464381204840456) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3244399) (lf 7010429357724455305228) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 286731) (lf 3219847) (lf 738667311682322444) (lf 286731)) (node (lf 12013854883) (lf 1116978477548601372) (lf 12013854883) (lf 12013854883)) (node (lf 57729796874309) (lf 1117002666804314170) (lf 57729796874309) (lf 57729796874309)) (node (lf 69826572574827) (lf 1130517864806744072) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 81000834017446539126980612) (lf 12214845447) (lf 7674701308757696561188) (lf 81000834017446539126980612)) (node (lf 783720904639398026) (lf 981879282807177260) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 62127843418185) (lf 1035933474257272896) (lf 62127843418185) (lf 62127843418185)) (node (lf 2040053) (lf 1103478675795738646) (lf 2040053) (lf 2040053))) (node (node (lf 46731190542357) (lf 8633778871607937433624) (lf 46731190542357) (lf 46731190542357)) (node (lf 3959857203) (lf 8855337974269622157364) (lf 3959857203) (lf 3959857203)) (node (lf 6107521051) (lf 136347495596108) (lf 6107521051) (lf 6107521051)) (node (lf 3326217) (lf 1130507971215212582) (lf 3326217) (lf 3326217))) (node (node (lf 981870491076804746) (lf 1035911485635477528) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 69823216705567) (lf 1117002670965456968) (lf 69823216705567) (lf 69823216705567)) (node (lf 1876069) (lf 131949851967572) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 134706147213416) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 100066028249116) (lf 7010483405318030360596) (lf 1089541)) (node (lf 15369281699) (lf 7084360466799689891884) (lf 15369281699) (lf 15369281699)) (node (lf 50032947060803) (lf 131948912214074) (lf 50032947060803) (lf 50032947060803)) (node (lf 132507192058031) (lf 1103473177566429196) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1433745) (lf 105562445086784) (lf 7674755366246876266558) (lf 1433745)) (node (lf 95119232770189) (lf 8486484153190006341676) (lf 95119232770189) (lf 95119232770189)) (node (lf 1080978823360086160) (lf 8634112159970596012096) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 206716307161192) (lf 1130500273828397082) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 47830836387863) (lf 9150395792063801491480) (lf 47830836387863) (lf 47830836387863)) (node (lf 12148170917) (lf 1053941275965423668) (lf 12148170917) (lf 12148170917)) (node (lf 794701) (lf 1080987063388209228) (lf 794701) (lf 794701)) (node (lf 3277079) (lf 1130517867088445482) (lf 3277079) (lf 3277079))) (node (node (lf 88521223348365) (lf 810733699934355484) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953575585) (lf 128655075131476) (lf 12953575585) (lf 12953575585)) (node (lf 61029942616103) (lf 1080983765792981082) (lf 61029942616103) (lf 61029942616103)) (node (lf 3293521) (lf 7674539163777948139528) (lf 3293521) (lf 3293521)))) (node (node (node (lf 11074117765) (lf 1035922481624170540) (lf 720658410730946582) (lf 11074117765)) (node (lf 1324114368157466630) (lf 1053942379906416684) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 8634058124478159274122) (lf 1035953265466703930) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1657386792661942320) (lf 1103464382010146836) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 5436219409) (lf 9329164364) (lf 5436219409) (lf 5436219409)) (node (lf 16040452267) (lf 1116987274044571692) (lf 16040452267) (lf 16040452267)) (node (lf 1531270608053633044) (lf 981894675970031688) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1153058959936815292) (lf 1130500274231050272) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 18143619768329) (lf 1116976278525132824) (lf 18143619768329) (lf 18143619768329)) (node (lf 135802505322647) (lf 8855473082258443518004) (lf 135802505322647) (lf 135802505322647)) (node (lf 105785658228184424395685918) (lf 131949851967564) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3211559) (lf 138000521297968) (lf 3211559) (lf 3211559))) (node (node (lf 1318945) (lf 981870486714007580) (lf 1318945) (lf 1318945)) (node (lf 14161633475) (lf 1053965470321688672) (lf 14161633475) (lf 14161633475)) (node (lf 66528037642341) (lf 1053968765098475622) (lf 66528037642341) (lf 66528037642341)) (node (lf 3457381) (lf 7674755336560062316552) (lf 3457381) (lf 3457381)))) (node (node (node (lf 13490069641) (lf 12214951994) (lf 7010555466210603302938) (lf 13490069641)) (node (lf 1368201) (lf 864785692092792876) (lf 1368201) (lf 1368201)) (node (lf 7449862223) (lf 8486403099391829803072) (lf 7449862223) (lf 7449862223)) (node (lf 1666396739890462770) (lf 1130517865612050452) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 3422740499) (lf 1080989262411497483) (lf 3422740499) (lf 3422740499)) (node (lf 132503030849709) (lf 1026919677798334516) (lf 132503030849709) (lf 132503030849709)) (node (lf 16711950551) (lf 1026930674659786824) (lf 16711950551) (lf 16711950551)) (node (lf 3227907) (lf 1130500274499485732) (lf 3227907) (lf 3227907))) (node (node (lf 10268876937) (lf 83571340050456) (lf 10268876937) (lf 10268876937)) (node (lf 34638576050203) (lf 136351656640570) (lf 34638576050203) (lf 34638576050203)) (node (lf 17248821409) (lf 1080987063388209236) (lf 17248821409) (lf 17248821409)) (node (lf 3309873) (lf 134703328591940) (lf 3309873) (lf 3309873))) (node (node (lf 123705863905425) (lf 85767544733724) (lf 123705863905425) (lf 123705863905425)) (node (lf 1026930679425286276) (lf 136351656689784) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407411962027) (lf 1103469878763061256) (lf 131407411962027) (lf 131407411962027)) (node (lf 3408241) (lf 8191020978444014092300) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408255) (lf 792710507210866700) (lf 77978150488493595035746308)) (node (lf 8338730055520019054755) (lf 963856090620674076) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1477237857751474184) (lf 123151745384506) (lf 1477237857751474184) (lf 1477237857751474184)) (node (lf 69826438324327) (lf 137997836943368) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 95118293049477) (lf 9328754746) (lf 7231979452087373643814) (lf 95118293049477)) (node (lf 1053937981793255562) (lf 1080958476085723180) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 101553901283135817486237712) (lf 105561572671552) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523817079) (lf 1130514567211335702) (lf 8523817079) (lf 8523817079))) (node (node (lf 83417800140907063963435012) (lf 7084324427007554584600) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3959840787) (lf 981883680853688372) (lf 3959840787) (lf 3959840787)) (node (lf 122610245066907) (lf 1117010363385823308) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293453) (lf 1130517866820010022) (lf 3293453) (lf 3293453))) (node (node (lf 1286173) (lf 9150666008041444212760) (lf 1286173) (lf 1286173)) (node (lf 105565935550638) (lf 123157516910668) (lf 105565935550638) (lf 105565935550638)) (node (lf 1603338648727339044) (lf 9150666042126304673878) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3473729) (lf 6272523563778688778248) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630585349) (lf 85767544340487) (lf 6493992585651732906004) (lf 4630585349)) (node (lf 11611185285) (lf 8043591158634331406380) (lf 11611185285) (lf 11611185285)) (node (lf 58829979607107) (lf 1026938369496236090) (lf 58829979607107) (lf 58829979607107)) (node (lf 1080995317913796782) (lf 1103478675124649996) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1695919) (lf 1053947875249963072) (lf 909834883848290372) (lf 1695919)) (node (lf 6936768500368374268044) (lf 981879285223211052) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839167571) (lf 9150639008433912496192) (lf 5839167571) (lf 5839167571)) (node (lf 2105593) (lf 1130517866014703642) (lf 2105593) (lf 2105593))) (node (node (lf 10256777031044682629126) (lf 100065759297560) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12148056213) (lf 8855401024664405458996) (lf 12148056213) (lf 12148056213)) (node (lf 630813) (lf 1053967664244621388) (lf 630813) (lf 630813)) (node (lf 3195163) (lf 1130534359763107882) (lf 3195163) (lf 3195163))) (node (node (lf 846763051944411276) (lf 9150395794262824747036) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953460897) (lf 1026938374999277654) (lf 12953460897) (lf 12953460897)) (node (lf 16040911075) (lf 1080987064327864416) (lf 16040911075) (lf 16040911075)) (node (lf 3539285) (lf 6272631650169745866760) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13221798021) (lf 94566456066055) (lf 7010528442413815775254) (lf 13221798021)) (node (lf 15503515811) (lf 864785690750566444) (lf 15503515811) (lf 15503515811)) (node (lf 5167996997) (lf 1053968763756265530) (lf 5167996997) (lf 5167996997)) (node (lf 132507057660081) (lf 1130491477332590612) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14026940557) (lf 125351037140999) (lf 14026940557) (lf 14026940557)) (node (lf 8781505959783715651750) (lf 100067638411316) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1540295949585891350) (lf 1053952271081701448) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 1720444884563509310) (lf 1130514567882424352) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1261025489527685128) (lf 8855301930079440338968) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12282405017) (lf 1053941277307781172) (lf 12282405017) (lf 12282405017)) (node (lf 122610245099727) (lf 1117010363385823316) (lf 122610245099727) (lf 122610245099727)) (node (lf 3326247) (lf 1130511271360757822) (lf 3326247) (lf 3326247))) (node (node (lf 53330676293661) (lf 864776895999770652) (lf 53330676293661) (lf 53330676293661)) (node (lf 55530236715075) (lf 1080989267109216356) (lf 55530236715075) (lf 55530236715075)) (node (lf 13282196226605860044900) (lf 9150666053121420951658) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3457383) (lf 999873891047030792) (lf 3457383) (lf 3457383)))) (node (node (node (lf 221195) (lf 12214952012) (lf 936833391868379162) (lf 221195)) (node (lf 1450121) (lf 8633941012189639344172) (lf 1450121) (lf 1450121)) (node (lf 16040730831) (lf 981890277923455040) (lf 16040730831) (lf 16040730831)) (node (lf 2007251) (lf 1103512760522489876) (lf 2007251) (lf 2007251))) (node (node (lf 12013707411) (lf 128651317035019) (lf 12013707411) (lf 12013707411)) (node (lf 12953460909) (lf 864790089602433076) (lf 12953460909) (lf 12953460909)) (node (lf 16711950537) (lf 8855491107652069310536) (lf 16711950537) (lf 16711950537)) (node (lf 3293443) (lf 1130514568150859812) (lf 3293443) (lf 3293443))) (node (node (lf 1319065) (lf 1080947480969510936) (lf 1319065) (lf 1319065)) (node (lf 1414164371814563866) (lf 963875885588070464) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 7181475939) (lf 1053967664244621396) (lf 7181475939) (lf 7181475939)) (node (lf 3424565) (lf 1130525565817438282) (lf 3424565) (lf 3424565))) (node (node (lf 1008911880453030032) (lf 1035913683047907356) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 15503794371) (lf 963875879145439290) (lf 15503794371) (lf 15503794371)) (node (lf 9224444023324234301610) (lf 1103473177297993736) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3539313) (lf 6051207673089068548108) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1597573) (lf 3539327) (lf 855760901994168332) (lf 1597573)) (node (lf 55528894341157) (lf 9150593952646429409308) (lf 55528894341157) (lf 55528894341157)) (node (lf 1712329) (lf 131948912148538) (lf 1712329) (lf 1712329)) (node (lf 13503521126143666995278) (lf 1130484879725854732) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 774704907479523466) (lf 119856096297018) (lf 855777394668585002) (lf 774704907479523466)) (node (lf 24741897609229) (lf 1026915279752036396) (lf 24741897609229) (lf 24741897609229)) (node (lf 132505178595529) (lf 8486484164185122619456) (lf 132505178595529) (lf 132505178595529)) (node (lf 8523800663) (lf 134700241584150) (lf 8523800663) (lf 8523800663))) (node (node (lf 99516339626117) (lf 9150359763266782461976) (lf 99516339626117) (lf 99516339626117)) (node (lf 12282388643) (lf 1053941275965358132) (lf 12282388643) (lf 12282388643)) (node (lf 1126021967331868826) (lf 1035947767908483148) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3244303) (lf 1103512761730449446) (lf 3244303) (lf 3244303))) (node (node (lf 15944730714125) (lf 819749700650762268) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819284142) (lf 131953610063948) (lf 12819284142) (lf 12819284142)) (node (lf 130307497681093) (lf 8634103167064992415834) (lf 130307497681093) (lf 130307497681093)) (node (lf 3195205) (lf 7674476113383164837896) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483200005) (lf 1116978478823964700) (lf 7453367392674450538516) (lf 2483200005)) (node (lf 15369281669) (lf 100067101327404) (lf 15369281669) (lf 15369281669)) (node (lf 99740291233317385788735498) (lf 1053962166686400570) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1076488969238724782) (lf 1130511268005314572) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 2214731789) (lf 119852807847943) (lf 936859780147445834) (lf 2214731789)) (node (lf 8707709974640019669132) (lf 8855473077860397006892) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430134467) (lf 109956800544840) (lf 14430134467) (lf 14430134467)) (node (lf 2056429) (lf 1130534358689366042) (lf 2056429) (lf 2056429))) (node (node (lf 100065759912082) (lf 1080963976328511512) (lf 100065759912082) (lf 100065759912082)) (node (lf 12819292327) (lf 8855419039062914973748) (lf 12819292327) (lf 12819292327)) (node (lf 69825498701911) (lf 1053968763756265548) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178785) (lf 1130511270421233712) (lf 3178785) (lf 3178785))) (node (node (lf 4228128799) (lf 100066027733020) (lf 4228128799) (lf 4228128799)) (node (lf 5033730115) (lf 1117010367546851414) (lf 5033730115) (lf 5033730115)) (node (lf 16577781927) (lf 1035953267077333092) (lf 16577781927) (lf 16577781927)) (node (lf 3277151) (lf 7010528434717234380808) (lf 3277151) (lf 3277151)))) (node (node (node (lf 319495) (lf 98961147199499) (lf 7453367393773962166294) (lf 319495)) (node (lf 127005875298467) (lf 963864884029112364) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436448781) (lf 1117021358502264890) (lf 5436448781) (lf 5436448781)) (node (lf 1085498367919390896) (lf 1130494775867523092) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 11879587985) (lf 131948912214027) (lf 11879587985) (lf 11879587985)) (node (lf 62125695672337) (lf 1053942380443287604) (lf 62125695672337) (lf 62125695672337)) (node (lf 14967038103) (lf 8855401035659521736776) (lf 14967038103) (lf 14967038103)) (node (lf 17248952545) (lf 134700912672800) (lf 17248952545) (lf 17248952545))) (node (node (lf 88520954929289) (lf 8412616101106624823320) (lf 88520954929289) (lf 88520954929289)) (node (lf 2039991) (lf 12214501434) (lf 2039991) (lf 2039991)) (node (lf 122610177982670) (lf 1035947767908483156) (lf 122610177982670) (lf 122610177982670)) (node (lf 3260715) (lf 1130525565012131902) (lf 3260715) (lf 3260715))) (node (node (lf 87046200935750735069642768) (lf 8633941003393546321948) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 55531042054213) (lf 1080990366620844134) (lf 55531042054213) (lf 55531042054213)) (node (lf 61030076604459) (lf 1103458883646619656) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391851) (lf 6051198665889813790732) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1269899) (lf 125356540198923) (lf 855771897110446112) (lf 1269899)) (node (lf 10994520700901422022666) (lf 8043681230626878980140) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1827023) (lf 1053947873035124800) (lf 1827023) (lf 1827023)) (node (lf 2023635) (lf 1103469879702585366) (lf 2023635) (lf 2023635))) (node (node (lf 14161207443) (lf 136348771008632) (lf 14161207443) (lf 14161207443)) (node (lf 132504104607917) (lf 8633941016587685855284) (lf 132504104607917) (lf 132504104607917)) (node (lf 136354475983048) (lf 1080973870188331080) (lf 136354475983048) (lf 136354475983048)) (node (lf 3482023) (lf 134701181108260) (lf 3482023) (lf 3482023))) (node (node (lf 50031738724379) (lf 8855401009271242670104) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685058221) (lf 1035933479626129472) (lf 12685058221) (lf 12685058221)) (node (lf 15772459235) (lf 1053968763756265556) (lf 15772459235) (lf 15772459235)) (node (lf 3359035) (lf 1130525566220091472) (lf 3359035) (lf 3359035))) (node (node (lf 3422855203) (lf 85770363306012) (lf 3422855203) (lf 3422855203)) (node (lf 15503909059) (lf 1053947873035026490) (lf 15503909059) (lf 15503909059)) (node (lf 15906726117) (lf 1130500272620437512) (lf 15906726117) (lf 15906726117)) (node (lf 3375481) (lf 7453160222693544607756) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 286725) (lf 3506553) (lf 6272613637970259607564) (lf 286725)) (node (lf 12013838499) (lf 1035913683047972892) (lf 12013838499) (lf 12013838499)) (node (lf 126458200178888) (lf 981894675969933370) (lf 126458200178888) (lf 126458200178888)) (node (lf 1080994218402152620) (lf 1103492968507588616) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 42334217805837) (lf 131953610063879) (lf 7010555471708161441828) (lf 42334217805837)) (node (lf 129204361732267) (lf 900814491930394668) (lf 129204361732267) (lf 129204361732267)) (node (lf 62127843434573) (lf 981890277923520576) (lf 62127843434573) (lf 62127843434573)) (node (lf 1859763) (lf 1130494776001740822) (lf 1859763) (lf 1859763))) (node (node (lf 29138736029715) (lf 7895909108658213191704) (lf 29138736029715) (lf 29138736029715)) (node (lf 132504104607889) (lf 8265042163909842763828) (lf 132504104607889) (lf 132504104607889)) (node (lf 1794139) (lf 126450682986572) (lf 1794139) (lf 1794139)) (node (lf 3227913) (lf 1103478676869480486) (lf 3227913) (lf 3227913))) (node (node (lf 85232590957989897410068490) (lf 9150611964845915668504) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356244511) (lf 109963377213512) (lf 35738356244511) (lf 35738356244511)) (node (lf 15504007331) (lf 1117021358502264916) (lf 15504007331) (lf 15504007331)) (node (lf 3244351) (lf 134705073422430) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1597587) (lf 1026904287253135384) (lf 6272586620770541846548) (lf 1597587)) (node (lf 88255274414894044026257412) (lf 1080949680932519964) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13490495625) (lf 125351037141050) (lf 13490495625) (lf 13490495625)) (node (lf 132507192090831) (lf 1130491476795719692) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 647199) (lf 128652189450298) (lf 7674728344649111994430) (lf 647199)) (node (lf 97318390292645) (lf 94566456393772) (lf 97318390292645) (lf 97318390292645)) (node (lf 132506252353681) (lf 8634103152771341254720) (lf 132506252353681) (lf 132506252353681)) (node (lf 16577650871) (lf 1130494776270176282) (lf 16577650871) (lf 16577650871))) (node (node (lf 810733705035423876) (lf 8412526029114077249560) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 169328347856932) (lf 1008905279020630068) (lf 169328347856932) (lf 169328347856932)) (node (lf 745549) (lf 1026943867054456908) (lf 745549) (lf 745549)) (node (lf 3195157) (lf 1130511270018580522) (lf 3195157) (lf 3195157))) (node (node (lf 88521223397517) (lf 8043555121041219354652) (lf 88521223397517) (lf 88521223397517)) (node (lf 1441187619047604256) (lf 123157516910676) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9003074083391570215076) (lf 8855491117547673960538) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391821) (lf 6493929528659879837704) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11074084997) (lf 94563637493767) (lf 7010456384819777716246) (lf 11074084997)) (node (lf 8412526040113556504708) (lf 981884785868357676) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1053955576127045770) (lf 1053965465221333050) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 62129454063665) (lf 134699570495500) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5435957257) (lf 136347495530503) (lf 5435957257) (lf 5435957257)) (node (lf 16040468655) (lf 1053936879261270060) (lf 16040468655) (lf 16040468655)) (node (lf 5704933445) (lf 1080973869248512072) (lf 5704933445) (lf 5704933445)) (node (lf 2007277) (lf 1103475377931894816) (lf 2007277) (lf 2007277))) (node (node (lf 1253401) (lf 1026904284635545624) (lf 1253401) (lf 1253401)) (node (lf 105015642841255) (lf 8855464075059188760628) (lf 105015642841255) (lf 105015642841255)) (node (lf 69825364418639) (lf 1117021358502264908) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227941) (lf 1103503966308384816) (lf 3227941) (lf 3227941))) (node (node (lf 4228112407) (lf 900805692213379100) (lf 4228112407) (lf 4228112407)) (node (lf 1663171) (lf 1053962171786805338) (lf 1663171) (lf 1663171)) (node (lf 66528037642343) (lf 1080989263351119972) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375461) (lf 7674728314962298044424) (lf 3375461) (lf 3375461)))) (node (node (node (lf 9740205143286557491204) (lf 1026919680415924276) (lf 6051252716781923729434) (lf 9740205143286557491204)) (node (lf 11208532105) (lf 94566456180780) (lf 11208532105) (lf 11208532105)) (node (lf 7449747535) (lf 900825484228100160) (lf 7449747535) (lf 7449747535)) (node (lf 974899) (lf 1103489670777962516) (lf 974899) (lf 974899))) (node (node (lf 1543675923) (lf 1053962168901124186) (lf 1543675923) (lf 1543675923)) (node (lf 1369155863667154960) (lf 98961147248692) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 14967038103) (lf 8634103157169387765832) (lf 14967038103) (lf 14967038103)) (node (lf 3187075) (lf 1103475378200330276) (lf 3187075) (lf 3187075))) (node (node (lf 1253527) (lf 1035911484024651800) (lf 1253527) (lf 1253527)) (node (lf 2040001) (lf 126456051843130) (lf 2040001) (lf 2040001)) (node (lf 123710025113761) (lf 1026943867054456916) (lf 123710025113761) (lf 123710025113761)) (node (lf 3211569) (lf 1130514570298343492) (lf 3211569) (lf 3211569))) (node (node (lf 106113677893777) (lf 8265042150715703230492) (lf 106113677893777) (lf 106113677893777)) (node (lf 125907571875973) (lf 128655075295338) (lf 125907571875973) (lf 125907571875973)) (node (lf 1630361895557480490) (lf 1130485978969063432) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3285391) (lf 7231790286609372577804) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 286739) (lf 3416479) (lf 7010528436916257636364) (lf 286739)) (node (lf 15235080355) (lf 85770363371548) (lf 15235080355) (lf 15235080355)) (node (lf 44535120437257) (lf 109959619084346) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856929871) (lf 1103503963624030216) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 81000834017453136196747268) (lf 105557411708935) (lf 855774096133701668) (lf 81000834017453136196747268)) (node (lf 8633859947400709554314) (lf 1008900880974053420) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 62128917192781) (lf 1053947873035190336) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007269) (lf 1130500273559961622) (lf 2007269) (lf 2007269))) (node (node (lf 29138736029701) (lf 9150287705672744402968) (lf 29138736029701) (lf 29138736029701)) (node (lf 3557187619) (lf 9150485879449511854132) (lf 3557187619) (lf 3557187619)) (node (lf 52232909905947) (lf 8456405068) (lf 52232909905947) (lf 52232909905947)) (node (lf 3178765) (lf 1103489671985922086) (lf 3178765) (lf 3178765))) (node (node (lf 119857237680266) (lf 8855491081263790243864) (lf 119857237680266) (lf 119857237680266)) (node (lf 1432179870104240158) (lf 12214501452) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 57731139264549) (lf 136347898544212) (lf 57731139264549) (lf 57731139264549)) (node (lf 3375425) (lf 138004682096744) (lf 3375425) (lf 3375425)))) (node (node (node (lf 872488965) (lf 85765799510023) (lf 7231844334202947633172) (lf 872488965)) (node (lf 99517413499043) (lf 7379508371979579588652) (lf 99517413499043) (lf 99517413499043)) (node (lf 58829979623499) (lf 136347495596090) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411994831) (lf 1130494775330652172) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1695889) (lf 981890277923356679) (lf 936853183077679166) (lf 1695889)) (node (lf 97318390243469) (lf 8634058105779951190060) (lf 97318390243469) (lf 97318390243469)) (node (lf 8855446076609906933904) (lf 8855473088855513284672) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 206716307161192) (lf 1130507970409906202) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10256524826167014998022) (lf 810731504266543128) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12148170901) (lf 1080962874132299828) (lf 12148170901) (lf 12148170901)) (node (lf 794653) (lf 1117015860944044108) (lf 794653) (lf 794653)) (node (lf 3293463) (lf 1130525563669954602) (lf 3293463) (lf 3293463))) (node (node (lf 720662262378037388) (lf 810733700471226396) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115691323553) (lf 131953610063956) (lf 106115691323553) (lf 106115691323553)) (node (lf 13208400242012188368994) (lf 8486529217773582450784) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3342673) (lf 693629116385280008) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13221601413) (lf 1053936880133685292) (lf 6272631657866327261206) (lf 13221601413)) (node (lf 161635054706694) (lf 1080963977670688812) (lf 161635054706694) (lf 161635054706694)) (node (lf 44535388921925) (lf 1053967664244621370) (lf 44535388921925) (lf 44535388921925)) (node (lf 1657386792259289136) (lf 1130485979774369812) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 9731940489) (lf 117657073008724) (lf 9731940489) (lf 9731940489)) (node (lf 12819226791) (lf 100067638198324) (lf 12819226791) (lf 12819226791)) (node (lf 1761367) (lf 1008916274136907848) (lf 1761367) (lf 1761367)) (node (lf 69826438225983) (lf 1130507970812559392) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 18143619751945) (lf 864774696976515096) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653868811560468630) (lf 9150620987438333214772) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 105785658223678075989245982) (lf 136347898544204) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3227943) (lf 1103512762401538096) (lf 3227943) (lf 3227943))) (node (node (lf 35736342749209) (lf 1116978477548388380) (lf 35736342749209) (lf 35736342749209)) (node (lf 15235375299) (lf 1080987068085960800) (lf 15235375299) (lf 15235375299)) (node (lf 62129454227529) (lf 9150666050922397696102) (lf 62129454227529) (lf 62129454227529)) (node (lf 3506533) (lf 909801898499457032) (lf 3506533) (lf 3506533)))) (node (node (node (lf 13490135177) (lf 105565330604039) (lf 8191210137324945391642) (lf 13490135177)) (node (lf 1450149) (lf 8043645201829859950636) (lf 1450149) (lf 1450149)) (node (lf 14027448523) (lf 900825487046672448) (lf 14027448523) (lf 14027448523)) (node (lf 2023669) (lf 1130525562193559572) (lf 2023669) (lf 2023669))) (node (node (lf 3422773267) (lf 1080992560946429959) (lf 3422773267) (lf 3422773267)) (node (lf 12953460911) (lf 1035926877187293236) (lf 12953460911) (lf 12953460911)) (node (lf 15101255833) (lf 8855473093253559795784) (lf 15101255833) (lf 15101255833)) (node (lf 3252619) (lf 1103486373316771876) (lf 3252619) (lf 3252619))) (node (node (lf 1253525) (lf 981868287690965016) (lf 1253525) (lf 1253525)) (node (lf 32439015923739) (lf 12214845498) (lf 32439015923739) (lf 32439015923739)) (node (lf 1153045214564843680) (lf 1117015860944044116) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3326257) (lf 1103512763743715396) (lf 3326257) (lf 3326257))) (node (node (lf 864779649611399312) (lf 981870486714155036) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 1026930679425286276) (lf 900825483422728250) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407411765419) (lf 1130491476527284232) (lf 131407411765419) (lf 131407411765419)) (node (lf 3441009) (lf 666609717644263436) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1138821) (lf 3441023) (lf 7231979437793722482700) (lf 1138821)) (node (lf 1351717) (lf 8265123215508996046876) (lf 1351717) (lf 1351717)) (node (lf 14027399365) (lf 125351037075514) (lf 14027399365) (lf 14027399365)) (node (lf 61030076833871) (lf 1103512759717183496) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 6346382602072256233604) (lf 5637619719) (lf 855775195645329446) (lf 6346382602072256233604)) (node (lf 1417261) (lf 1116987273641558060) (lf 1417261) (lf 1417261)) (node (lf 101553901350691461298487312) (lf 963875881829974080) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8121147495) (lf 1103496267982045206) (lf 8121147495) (lf 8121147495))) (node (node (lf 86321931657363) (lf 774702703892070424) (lf 86321931657363) (lf 86321931657363)) (node (lf 12282405043) (lf 1008905279020564532) (lf 12282405043) (lf 12282405043)) (node (lf 122610245001371) (lf 117656200593484) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326221) (lf 1130525563401519142) (lf 3326221) (lf 3326221))) (node (node (lf 18143888236565) (lf 1080947481909264408) (lf 18143888236565) (lf 18143888236565)) (node (lf 12886466742) (lf 125356540198988) (lf 12886466742) (lf 12886466742)) (node (lf 13134550210374361710628) (lf 1080981566769725526) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3522881) (lf 6493884492663606050824) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1409392645) (lf 85767544340491) (lf 6494019607249497178132) (lf 1409392645)) (node (lf 15369347237) (lf 8855247897879028072492) (lf 15369347237) (lf 15369347237)) (node (lf 99739700883462732043010058) (lf 1080981565829988410) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8855513644349823500462) (lf 1130500272888872972) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 113261375783050) (lf 5637767175) (lf 8191291225207982391364) (lf 113261375783050)) (node (lf 8707709976289488486564) (lf 8634103141776224976940) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107619411) (lf 1053947874377547840) (lf 6107619411) (lf 6107619411)) (node (lf 2056427) (lf 1130525562596212762) (lf 2056427) (lf 2056427))) (node (node (lf 100615582834835) (lf 100065759363096) (lf 100615582834835) (lf 100615582834835)) (node (lf 9002857884217955877012) (lf 8265123228703135580212) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12839366270349736509468) (lf 1080989262411497548) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3244315) (lf 1103486374122078256) (lf 3244315) (lf 3244315))) (node (node (lf 846764701413179532) (lf 810733703289798684) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 141300197630113) (lf 1035945574254035030) (lf 141300197630113) (lf 141300197630113)) (node (lf 15504007335) (lf 8634112179761805312100) (lf 15504007335) (lf 15504007335)) (node (lf 3359063) (lf 6493992579054663139336) (lf 3359063) (lf 3359063)))) (node (node (node (lf 7231862348606289805445) (lf 94567329153068) (lf 7674701301061115166742) (lf 7231862348606289805445)) (node (lf 12282355879) (lf 900814488306401324) (lf 12282355879) (lf 12282355879)) (node (lf 42336231399437) (lf 1080990361923141690) (lf 42336231399437) (lf 42336231399437)) (node (lf 141303419117745) (lf 1103472078591655956) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10805715081) (lf 126450682986503) (lf 10805715081) (lf 10805715081)) (node (lf 1450033) (lf 981884786405228596) (lf 1450033) (lf 1450033)) (node (lf 1761491) (lf 1080973869248577608) (lf 1761491) (lf 1761491)) (node (lf 1720444884026638398) (lf 1103496268653133856) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1261025489527668744) (lf 864774699795087384) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1581239) (lf 9150666023434607001652) (lf 1581239) (lf 1581239)) (node (lf 1008928926708973774) (lf 117656200593492) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3162411) (lf 1130514569895690302) (lf 3162411) (lf 3162411))) (node (node (lf 35736342700049) (lf 7896071240443822080028) (lf 35736342700049) (lf 35736342700049)) (node (lf 55531042021443) (lf 1117018064128245860) (lf 55531042021443) (lf 55531042021443)) (node (lf 13282160193960349040712) (lf 1080992561886003306) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3228009) (lf 5534689831825006821388) (lf 3228009) (lf 3228009)))) (node (node (node (lf 352267) (lf 12214501387) (lf 7010555469509138186272) (lf 352267)) (node (lf 96768164659336) (lf 864785694911365164) (lf 96768164659336) (lf 96768164659336)) (node (lf 1695947) (lf 1008911876090331200) (lf 1695947) (lf 1695947)) (node (lf 2007219) (lf 1130534358286712852) (lf 2007219) (lf 2007219))) (node (node (lf 14161191059) (lf 128652189614186) (lf 14161191059) (lf 14161191059)) (node (lf 11879686289) (lf 864790090139303988) (lf 11879686289) (lf 11879686289)) (node (lf 15101141145) (lf 9150639012831959007304) (lf 15101141145) (lf 15101141145)) (node (lf 3318163) (lf 1103496268921569316) (lf 3318163) (lf 3318163))) (node (node (lf 1253513) (lf 1116976278525345816) (lf 1253513) (lf 1253513)) (node (lf 1414162721943142426) (lf 981890284097585216) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6778806339) (lf 1080989262411497556) (lf 6778806339) (lf 6778806339)) (node (lf 3473717) (lf 134703731245130) (lf 3473717) (lf 3473717))) (node (node (lf 1335331) (lf 1053928081825824796) (lf 1335331) (lf 1335331)) (node (lf 15503843529) (lf 981890277923356730) (lf 15503843529) (lf 15503843529)) (node (lf 9224435015574619766954) (lf 1130494775062216712) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3359091) (lf 6272568601973985820684) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1204363) (lf 810731505138958360) (lf 6493929535256949604372) (lf 1204363)) (node (lf 55528357404677) (lf 1026906485403975708) (lf 55528357404677) (lf 55528357404677)) (node (lf 14027399305) (lf 136347495530554) (lf 14027399305) (lf 14027399305)) (node (lf 13503584177088541573198) (lf 1103464381473275916) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 139275) (lf 123154631229498) (lf 8781505956480817807402) (lf 139275)) (node (lf 26941055082509) (lf 1035922479140995116) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353743) (lf 8634058116775067467840) (lf 132506252353743) (lf 132506252353743)) (node (lf 7986798679) (lf 137998776467478) (lf 7986798679) (lf 7986798679))) (node (node (lf 6641530511650192507012) (lf 774702707247513624) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12282388627) (lf 1080962874132234292) (lf 12282388627) (lf 12282388627)) (node (lf 1126021967331803290) (lf 1053962166686400588) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3260687) (lf 1130534359494672422) (lf 3260687) (lf 3260687))) (node (node (lf 18143888187405) (lf 774704901707366428) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581121) (lf 136351656640588) (lf 1581121) (lf 1581121)) (node (lf 125909316706469) (lf 8855464095949909688410) (lf 125909316706469) (lf 125909316706469)) (node (lf 3490121) (lf 6493920521460625080328) (lf 3490121) (lf 3490121)))) (node (node (node (lf 4630683653) (lf 100067101212679) (lf 7674728321559367811092) (lf 4630683653)) (node (lf 99517413499013) (lf 864791195556511788) (lf 99517413499013) (lf 99517413499013)) (node (lf 120410416439491) (lf 1080983764853276730) (lf 120410416439491) (lf 120410416439491)) (node (lf 1974385) (lf 1130514566540247052) (lf 1974385) (lf 1974385))) (node (node (lf 3288473613) (lf 119856096297036) (lf 999913473465630800) (lf 3288473613)) (node (lf 8707709976289488437388) (lf 9150620983040286703660) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430134419) (lf 1008916274136842312) (lf 14430134419) (lf 14430134419)) (node (lf 2056381) (lf 1103472079396962336) (lf 2056381) (lf 2056381))) (node (node (lf 117657945956498) (lf 100065759707160) (lf 117657945956498) (lf 117657945956498)) (node (lf 12819292311) (lf 8412724202890844700724) (lf 12819292311) (lf 12819292311)) (node (lf 69825498701855) (lf 1080990361923141708) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244321) (lf 1103492971191943216) (lf 3244321) (lf 3244321))) (node (node (lf 6375612447) (lf 100066027798556) (lf 6375612447) (lf 6375612447)) (node (lf 1614019) (lf 117659959017558) (lf 1614019) (lf 1614019)) (node (lf 1108016365720846502) (lf 8855491123045232099428) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3293535) (lf 7231979435594699227144) (lf 3293535) (lf 3293535)))) (node (node (node (lf 1122313) (lf 98965375254580) (lf 7674728322658879438870) (lf 1122313)) (node (lf 127005875364007) (lf 981879282807029804) (lf 127005875364007) (lf 127005875364007)) (node (lf 12248998395249496195084) (lf 128651317035066) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 9445818464107209818288) (lf 1130496974890811412) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14027071633) (lf 136347495596043) (lf 14027071633) (lf 14027071633)) (node (lf 62126769446929) (lf 1080963978207559732) (lf 62126769446929) (lf 62126769446929)) (node (lf 2023639) (lf 981894678385999944) (lf 2023639) (lf 2023639)) (node (lf 17248952513) (lf 137999447556128) (lf 17248952513) (lf 17248952513))) (node (node (lf 10805780631) (lf 8855337958876459368472) (lf 10805780631) (lf 10805780631)) (node (lf 1581237) (lf 117659958689850) (lf 1581237) (lf 1581237)) (node (lf 1843297) (lf 1053962166686400596) (lf 1843297) (lf 1843297)) (node (lf 3309867) (lf 134702925938750) (lf 3309867) (lf 3309867))) (node (node (lf 87046201075363972919820304) (lf 9150449837458353291292) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 55531042086981) (lf 1117019163639873638) (lf 55531042086981) (lf 55531042086981)) (node (lf 58830516477995) (lf 1130480481410842632) (lf 58830516477995) (lf 58830516477995)) (node (lf 3441003) (lf 6124985642184786214924) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1400971) (lf 125356540518500) (lf 882793494874718240) (lf 1400971)) (node (lf 10994736873683535806474) (lf 8486403088396713525292) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1958095) (lf 1080969471202000960) (lf 1958095) (lf 1958095)) (node (lf 2023603) (lf 1130491477466808342) (lf 2023603) (lf 2023603))) (node (node (lf 12013756563) (lf 6346382606463792283672) (lf 12013756563) (lf 12013756563)) (node (lf 132503030833297) (lf 864790092957876276) (lf 132503030833297) (lf 132503030833297)) (node (lf 136354475983000) (lf 1117002667207360584) (lf 136354475983000) (lf 136354475983000)) (node (lf 3514795) (lf 137999715991588) (lf 3514795) (lf 3514795))) (node (node (lf 50031738740763) (lf 981868290106933272) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685058205) (lf 1053947878135644224) (lf 12685058205) (lf 12685058205)) (node (lf 15369789635) (lf 1080990361923141716) (lf 15369789635) (lf 15369789635)) (node (lf 3391803) (lf 134704133898320) (lf 3391803) (lf 3391803))) (node (node (lf 2886000675) (lf 963856087936303132) (lf 2886000675) (lf 2886000675)) (node (lf 15503909071) (lf 1080969471201902650) (lf 15503909071) (lf 15503909071)) (node (lf 15906726061) (lf 1103486371437723656) (lf 15906726061) (lf 15906726061)) (node (lf 3408249) (lf 7674521151578461880332) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 548869) (lf 3539321) (lf 7010483400919983849484) (lf 548869)) (node (lf 15235063971) (lf 1053928081825890332) (lf 15235063971) (lf 15235063971)) (node (lf 126458200178882) (lf 1026930672914726970) (lf 126458200178882) (lf 126458200178882)) (node (lf 1957999) (lf 1130514566271811592) (lf 1957999) (lf 1957999))) (node (node (lf 80999653353768227677749252) (lf 131953610063883) (lf 792723701350400036) (lf 80999653353768227677749252)) (node (lf 129204227498147) (lf 94563637755948) (lf 129204227498147) (lf 129204227498147)) (node (lf 62127843434569) (lf 1008911876090396736) (lf 62127843434569) (lf 62127843434569)) (node (lf 1728691) (lf 1103475377260806166) (lf 1728691) (lf 1728691))) (node (node (lf 46732801122323) (lf 8412417942723020161048) (lf 46732801122323) (lf 46732801122323)) (node (lf 8855301943827497320592) (lf 8412616116499787612212) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6376087627) (lf 128649974677580) (lf 6376087627) (lf 6376087627)) (node (lf 3260681) (lf 1130500274633703462) (lf 3260681) (lf 3260681))) (node (node (lf 120407060603027) (lf 1026904286380720152) (lf 120407060603027) (lf 120407060603027)) (node (lf 69823350956091) (lf 109963377279048) (lf 69823350956091) (lf 69823350956091)) (node (lf 15772442819) (lf 128651317035092) (lf 15772442819) (lf 15772442819)) (node (lf 3277119) (lf 138003608305758) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1597603) (lf 1053925885017407512) (lf 6493947549655459119124) (lf 1597603)) (node (lf 11611185315) (lf 1116978477951549468) (lf 11611185315) (lf 11611185315)) (node (lf 14027399305) (lf 126450682986554) (lf 14027399305) (lf 14027399305)) (node (lf 132507192090799) (lf 1103472078054785036) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 9961593097067841011718) (lf 136348770959418) (lf 882809987549134910) (lf 9961593097067841011718)) (node (lf 97318390292621) (lf 9150548925446248644652) (lf 97318390292621) (lf 97318390292621)) (node (lf 1080987069898670280) (lf 9150611986836148224064) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1117028512710705334) (lf 1130496975293464602) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1237015) (lf 8486313005409049673752) (lf 1237015) (lf 1237015)) (node (lf 169328347856916) (lf 1026919677798547508) (lf 169328347856916) (lf 169328347856916)) (node (lf 745501) (lf 1035951066443415628) (lf 745501) (lf 745501)) (node (lf 3162391) (lf 1130514568553513002) (lf 3162391) (lf 3162391))) (node (node (lf 103914654638235) (lf 9150359765465805717532) (lf 103914654638235) (lf 103914654638235)) (node (lf 175926222913568) (lf 125356540198996) (lf 175926222913568) (lf 175926222913568)) (node (lf 1099008066820014244) (lf 1053962168028708954) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3178833) (lf 675614717875765256) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13221568645) (lf 981879282806915079) (lf 8191048005539336503318) (lf 13221568645)) (node (lf 1368103) (lf 1026920782142144556) (lf 1368103) (lf 1368103)) (node (lf 1053962173398212746) (lf 1080987063388209210) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1657386792662138960) (lf 137998105378828) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 3288604689) (lf 136347495530507) (lf 3288604689) (lf 3288604689)) (node (lf 11745452199) (lf 9150666019036560490540) (lf 11745452199) (lf 11745452199)) (node (lf 5704933397) (lf 1117002666804346952) (lf 5704933397) (lf 5704933397)) (node (lf 2007229) (lf 1130496975696117792) (lf 2007229) (lf 2007229))) (node (node (lf 18143619768341) (lf 1053925882802421784) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015642742935) (lf 9150611980239078457396) (lf 105015642742935) (lf 105015642742935)) (node (lf 105784551419033653416149022) (lf 128651317035084) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309861) (lf 1130525564072607792) (lf 3309861) (lf 3309861))) (node (node (lf 6375596055) (lf 85767007715356) (lf 6375596055) (lf 6375596055)) (node (lf 1728707) (lf 1080983769551077466) (lf 1728707) (lf 1728707)) (node (lf 62129454243913) (lf 8855491124144743727206) (lf 62129454243913) (lf 62129454243913)) (node (lf 3391845) (lf 8191237149027105013768) (lf 3391845) (lf 3391845)))) (node (node (node (lf 9740205143287027277830) (lf 1053941278180196404) (lf 6272613645666841002010) (lf 9740205143287027277830)) (node (lf 1450151) (lf 7379562415175108132908) (lf 1450151) (lf 1450151)) (node (lf 6375989323) (lf 8043681241621995257920) (lf 6375989323) (lf 6375989323)) (node (lf 811059) (lf 1130514567077117972) (lf 811059) (lf 811059))) (node (node (lf 1812111379) (lf 119856096591962) (lf 1812111379) (lf 1812111379)) (node (lf 11879702701) (lf 98961684119604) (lf 11879702701) (lf 11879702701)) (node (lf 16577650839) (lf 8855464086054305038408) (lf 16577650839) (lf 16577650839)) (node (lf 3195139) (lf 1130496975964553252) (lf 3195139) (lf 3195139))) (node (node (lf 88520954912905) (lf 1080947480969445400) (lf 88520954912905) (lf 88520954912905)) (node (lf 1116998272919437464) (lf 128655075131450) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 17248821457) (lf 1035951066443415636) (lf 17248821457) (lf 17248821457)) (node (lf 3244337) (lf 1103496271069052996) (lf 3244337) (lf 3244337))) (node (node (lf 123705863938193) (lf 8486403079600620503068) (lf 123705863938193) (lf 123705863938193)) (node (lf 125357748953282) (lf 1117024661198012528) (lf 125357748953282) (lf 125357748953282)) (node (lf 131407546245347) (lf 1103466580228128776) (lf 131407546245347) (lf 131407546245347)) (node (lf 3309935) (lf 7453151215494289850380) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 548883) (lf 3359103) (lf 765688909446594572) (lf 548883)) (node (lf 12013887651) (lf 8412679153700431380508) (lf 12013887651) (lf 12013887651)) (node (lf 57729259970569) (lf 5637767226) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826572574823) (lf 1130525561388253192) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 86321394720901) (lf 5100748807) (lf 8781505953182282924068) (lf 86321394720901)) (node (lf 1053937981860438154) (lf 1026915279751970860) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 62128917192777) (lf 1080969471202066496) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007221) (lf 1130507970141470742) (lf 2007221) (lf 2007221))) (node (node (lf 46732801155093) (lf 702645113209454616) (lf 46732801155093) (lf 46732801155093)) (node (lf 3557187603) (lf 900818889976905780) (lf 3557187603) (lf 3557187603)) (node (lf 52232909840411) (lf 1035945568885194828) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195149) (lf 1130514568285077542) (lf 3195149) (lf 3195149))) (node (node (lf 981870491076804746) (lf 9150638986443679940632) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1432213954964701214) (lf 117659958689868) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 57731139018789) (lf 8855446079352376918102) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408193) (lf 5460866824533992112136) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409359877) (lf 864776894657298439) (lf 720657311219318804) (lf 1409359877)) (node (lf 125905692565667) (lf 810742496027377708) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829174300739) (lf 8456405050) (lf 58829174300739) (lf 58829174300739)) (node (lf 131407411994799) (lf 1103475376589717516) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1433739) (lf 1035933474257108999) (lf 1071961172301643838) (lf 1433739)) (node (lf 103915460010125) (lf 8855419034664868462636) (lf 103915460010125) (lf 103915460010125)) (node (lf 1080987069898621072) (lf 1035933475868033088) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 25233924214) (lf 1130511268944838682) (lf 25233924214) (lf 25233924214))) (node (node (lf 84023517438318590189256710) (lf 100065759150104) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12685058213) (lf 1116991671688134708) (lf 12685058213) (lf 12685058213)) (node (lf 696397) (lf 123153758814284) (lf 696397) (lf 696397)) (node (lf 3490073) (lf 134701583761450) (lf 3490073) (lf 3490073))) (node (node (lf 846764701413228692) (lf 8412526031313100505116) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12953559201) (lf 136351656640596) (lf 12953559201) (lf 12953559201)) (node (lf 108203214782563847118798886) (lf 8855473106447699329120) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391829) (lf 7231844327605877866504) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074183301) (lf 1080958477897957420) (lf 6493992586751244533782) (lf 11074183301)) (node (lf 1324114368157466630) (lf 1116992774689718316) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 5436448843) (lf 1080989262411497530) (lf 5436448843) (lf 5436448843)) (node (lf 141303419363505) (lf 1130488178797658132) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10805715085) (lf 119856096297044) (lf 10805715085) (lf 10805715085)) (node (lf 16040452263) (lf 864791196093382708) (lf 16040452263) (lf 16040452263)) (node (lf 1540295950055694418) (lf 1026930672914825288) (lf 1540295950055694418) (lf 1540295950055694418)) (node (lf 1720444884563640414) (lf 1103489671583268896) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1261025489527685140) (lf 8043645190834743672856) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12953510069) (lf 1035926878798266420) (lf 12953510069) (lf 12953510069)) (node (lf 123710025195735) (lf 1035945568885194836) (lf 123710025195735) (lf 123710025195735)) (node (lf 3260711) (lf 1130534360165761072) (lf 3260711) (lf 3260711))) (node (node (lf 53330676293663) (lf 7379562406379015110684) (lf 53330676293663) (lf 53330676293663)) (node (lf 1613893) (lf 1035953270835429476) (lf 1613893) (lf 1613893)) (node (lf 66527500738633) (lf 1080990362862747750) (lf 66527500738633) (lf 66527500738633)) (node (lf 3539301) (lf 8191291192222633558024) (lf 3539301) (lf 3539301)))) (node (node (node (lf 900803498022609028) (lf 105565330604043) (lf 7674728324857902694426) (lf 900803498022609028)) (node (lf 11879620745) (lf 8412580083304722071596) (lf 11879620745) (lf 11879620745)) (node (lf 1712335) (lf 105558754033728) (lf 1712335) (lf 1712335)) (node (lf 2056437) (lf 134700107366420) (lf 2056437) (lf 2056437))) (node (node (lf 10134659219) (lf 1080992560946429963) (lf 10134659219) (lf 10134659219)) (node (lf 16174686383) (lf 1053941275965210676) (lf 16174686383) (lf 16174686383)) (node (lf 14430052505) (lf 9150620998433449492552) (lf 14430052505) (lf 14430052505)) (node (lf 3260675) (lf 1130507971080994852) (lf 3260675) (lf 3260675))) (node (node (lf 10805780617) (lf 1026904284635758616) (lf 10805780617) (lf 10805780617)) (node (lf 1414164371814629418) (lf 105565330702400) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1859683) (lf 123153758814292) (lf 1859683) (lf 1859683)) (node (lf 3375413) (lf 1130534361507938372) (lf 3375413) (lf 3375413))) (node (node (lf 1008894837687255184) (lf 1008892084881031196) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 125357547602052) (lf 105558217064506) (lf 125357547602052) (lf 125357547602052)) (node (lf 9224444023324234498250) (lf 1103472077786349576) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3457393) (lf 8781316788803793485836) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1204357) (lf 3473791) (lf 7453340366678639755276) (lf 1204357)) (node (lf 55528357404707) (lf 9150566931048665137180) (lf 55528357404707) (lf 55528357404707)) (node (lf 1646789) (lf 126450682921018) (lf 1646789) (lf 1646789)) (node (lf 69826438324303) (lf 1130534357481406472) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 702640716170477700) (lf 5637619723) (lf 7010555475006696325162) (lf 702640716170477700)) (node (lf 26941055131685) (lf 94566456328236) (lf 26941055131685) (lf 26941055131685)) (node (lf 101553901350691461298454544) (lf 8265123235300205346880) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8121147479) (lf 1130517865746268182) (lf 8121147479) (lf 8121147479))) (node (node (lf 99516339626131) (lf 774702704428941336) (lf 99516339626131) (lf 99516339626131)) (node (lf 12148170915) (lf 1026919677798481972) (lf 12148170915) (lf 12148170915)) (node (lf 120410684874907) (lf 1008926169741606988) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162383) (lf 134701315325990) (lf 3162383) (lf 3162383))) (node (node (lf 18143888236557) (lf 1116976278928293912) (lf 18143888236557) (lf 18143888236557)) (node (lf 12886466734) (lf 126456051843148) (lf 12886466734) (lf 12886466734)) (node (lf 1603336999258325028) (lf 8634085152666482901082) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3547567) (lf 7231754255613330292744) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483134469) (lf 85771235786780) (lf 7231979442191768993812) (lf 2483134469)) (node (lf 12148056197) (lf 9150395803058917769260) (lf 12148056197) (lf 12148056197)) (node (lf 99740291179273090748661770) (lf 1008926169741606970) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1080995317913600174) (lf 1130507969470382092) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1187857) (lf 9328820300) (lf 936856481612562500) (lf 1187857)) (node (lf 8707655931444491223180) (lf 9150611975841031946284) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5839151171) (lf 9150666030031676768320) (lf 5839151171) (lf 5839151171)) (node (lf 2056411) (lf 134700510019610) (lf 2056411) (lf 2056411))) (node (node (lf 118207768879251) (lf 1026920780799967256) (lf 118207768879251) (lf 118207768879251)) (node (lf 12282388647) (lf 8412697181293080428596) (lf 12282388647) (lf 12282388647)) (node (lf 1826911) (lf 1117018059967332428) (lf 1826911) (lf 1826911)) (node (lf 3277083) (lf 1130507971886301232) (lf 3277083) (lf 3277083))) (node (node (lf 2214846491) (lf 100066027585564) (lf 2214846491) (lf 2214846491)) (node (lf 9445602264933595480224) (lf 1053959972763549782) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16577847527) (lf 8855473108646722584676) (lf 16577847527) (lf 16577847527)) (node (lf 3490135) (lf 747672311913824264) (lf 3490135) (lf 3490135)))) (node (node (node (lf 73735) (lf 100067638861876) (lf 8191210135125922136086) (lf 73735)) (node (lf 15503581351) (lf 94563100737580) (lf 15503581351) (lf 15503581351)) (node (lf 5436448837) (lf 126452293746746) (lf 5436448837) (lf 5436448837)) (node (lf 1153054011731837136) (lf 1130493676355878932) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 11879456905) (lf 126450682986507) (lf 11879456905) (lf 11879456905)) (node (lf 35737416605713) (lf 1026920782679015476) (lf 35737416605713) (lf 35737416605713)) (node (lf 1827031) (lf 1117002666804412488) (lf 1827031) (lf 1827031)) (node (lf 17249018097) (lf 1130517866417356832) (lf 17249018097) (lf 17249018097))) (node (node (lf 84122774184073) (lf 900803493458673688) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953510041) (lf 105565330604090) (lf 12953510041) (lf 12953510041)) (node (lf 123160269373646) (lf 1008926169741606996) (lf 123160269373646) (lf 123160269373646)) (node (lf 3195179) (lf 1103496270666399806) (lf 3195179) (lf 3195179))) (node (node (lf 53330676293657) (lf 8043645193033766928412) (lf 53330676293657) (lf 53330676293657)) (node (lf 46734412161093) (lf 125356540412004) (lf 46734412161093) (lf 46734412161093)) (node (lf 13282196226605860044872) (lf 1117021358905032810) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3309929) (lf 5682263784414951669772) (lf 3309929) (lf 3309929)))) (node (node (node (lf 614411) (lf 119858982379610) (lf 7231979448788838760480) (lf 614411)) (node (lf 1400875) (lf 900814488574951468) (lf 1400875) (lf 1400875)) (node (lf 14966972619) (lf 1026926274868248640) (lf 14966972619) (lf 14966972619)) (node (lf 2056439) (lf 1103466581167652886) (lf 2056439) (lf 2056439))) (node (node (lf 10403111059) (lf 1117024657037197319) (lf 10403111059) (lf 10403111059)) (node (lf 16174686381) (lf 8043645206227906461748) (lf 16174686381) (lf 16174686381)) (node (lf 16711950489) (lf 1053952272424058952) (lf 16711950489) (lf 16711950489)) (node (lf 3416479) (lf 1130517866685792292) (lf 3416479) (lf 3416479))) (node (node (lf 1269787) (lf 83571340115992) (lf 1269787) (lf 1269787)) (node (lf 12953559213) (lf 1008911881861857344) (lf 12953559213) (lf 12953559213)) (node (lf 7181492323) (lf 1117018059967332436) (lf 7181492323) (lf 7181492323)) (node (lf 3506485) (lf 138002266128458) (lf 3506485) (lf 3506485))) (node (node (lf 2617548835) (lf 1080949679992700956) (lf 2617548835) (lf 2617548835)) (node (lf 15503909065) (lf 1008911876090232890) (lf 15503909065) (lf 15503909065)) (node (lf 9224444022773874507946) (lf 1130496974085505032) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3391859) (lf 6493929530858903093260) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1335435) (lf 100065759813656) (lf 7674521155976508391444) (lf 1335435)) (node (lf 55528894275589) (lf 1035913684658733084) (lf 55528894275589) (lf 55528894275589)) (node (lf 1646729) (lf 8456339514) (lf 1646729) (lf 1646729)) (node (lf 13503584177088541540430) (lf 1130485979237498892) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 253969) (lf 125351036928011) (lf 7453340386469849055280) (lf 253969)) (node (lf 1351106279510458404) (lf 1053936877918912556) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 132506252353737) (lf 8855419045659984740416) (lf 132506252353737) (lf 132506252353737)) (node (lf 16712130791) (lf 1130534358420930582) (lf 16712130791) (lf 16712130791))) (node (node (lf 702645114753925252) (lf 7379508360984463310872) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 819754100241744018) (lf 1116991671688069172) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1126020317460381850) (lf 1080983764853276748) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3293455) (lf 1103478677137915946) (lf 3293455) (lf 3293455))) (node (node (lf 2214830101) (lf 7379472334386467536924) (lf 2214830101) (lf 2214830101)) (node (lf 35738356162593) (lf 12214845516) (lf 35738356162593) (lf 35738356162593)) (node (lf 1099008066820260036) (lf 8634112174264247173210) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3162443) (lf 7010429355525432049672) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630814725) (lf 100067101990956) (lf 882786897804951572) (lf 4630814725)) (node (lf 125906229502117) (lf 100067101474860) (lf 125906229502117) (lf 125906229502117)) (node (lf 129207314800843) (lf 119855223881786) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856913489) (lf 1103496267310956556) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5435957261) (lf 123154631229516) (lf 1071978764487688286) (lf 5435957261)) (node (lf 11879702699) (lf 1035922480751755308) (lf 11879702699) (lf 11879702699)) (node (lf 14698569923) (lf 1026930672914759752) (lf 14698569923) (lf 14698569923)) (node (lf 2105589) (lf 1130493677161185312) (lf 2105589) (lf 2105589))) (node (node (lf 963870386017198226) (lf 900803493190123544) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12282290327) (lf 8486511179185817124916) (lf 12282290327) (lf 12282290327)) (node (lf 69825364451415) (lf 1117019159478976588) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277089) (lf 1130514568956166192) (lf 3277089) (lf 3277089))) (node (node (lf 2080595991) (lf 1008906382558887964) (lf 2080595991) (lf 2080595991)) (node (lf 13624713411) (lf 1008926175513018458) (lf 13624713411) (lf 13624713411)) (node (lf 62129454243941) (lf 9150639028225121796196) (lf 62129454243941) (lf 62129454243941)) (node (lf 3318163) (lf 7674701293364533772296) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9739988966106397196292) (lf 98961684070407) (lf 882787997316579350) (lf 9739988966106397196292)) (node (lf 1035927981531652258) (lf 1035922479140782124) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1695823) (lf 1117024657037197370) (lf 1695823) (lf 1695823)) (node (lf 1153054011731607728) (lf 1103478675661520916) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 14027202705) (lf 136348770959444) (lf 14027202705) (lf 14027202705)) (node (lf 1369129474381414416) (lf 1116992775226589236) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1761431) (lf 8486511190180933402696) (lf 1761431) (lf 1761431)) (node (lf 17248821441) (lf 1130534359092019232) (lf 17248821441) (lf 17248821441))) (node (node (lf 10805780631) (lf 83568521478168) (lf 10805780631) (lf 10805780631)) (node (lf 1482905) (lf 119858981978170) (lf 1482905) (lf 1482905)) (node (lf 53332689952801) (lf 1080983764853276756) (lf 53332689952801) (lf 53332689952801)) (node (lf 3391789) (lf 138001460822078) (lf 3391789) (lf 3391789))) (node (node (lf 87046201075363972919787536) (lf 864776898818342940) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 55531042021381) (lf 126456052039782) (lf 55531042021381) (lf 55531042021381)) (node (lf 1630363545429098570) (lf 1103463281693196296) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3457387) (lf 6272559594774731063308) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1663115) (lf 126456051843079) (lf 1071944679627227168) (lf 1663115)) (node (lf 10994736881380184383498) (lf 8633977040986658373676) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 16040845519) (lf 1116998268757835840) (lf 16040845519) (lf 16040845519)) (node (lf 2056419) (lf 1103472078725873686) (lf 2056419) (lf 2056419))) (node (node (lf 14161240211) (lf 7084252369413516525592) (lf 14161240211) (lf 14161240211)) (node (lf 12953460881) (lf 900818886621462580) (lf 12953460881) (lf 12953460881)) (node (lf 136353804779672) (lf 119852807913548) (lf 136353804779672) (lf 136353804779672)) (node (lf 3383707) (lf 1103512761596231716) (lf 3383707) (lf 3383707))) (node (node (lf 85231410240267290920763402) (lf 8855446045267516456984) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12684992669) (lf 1080969475899916352) (lf 12684992669) (lf 12684992669)) (node (lf 15369789603) (lf 1117019159478976596) (lf 15369789603) (lf 15369789603)) (node (lf 3440955) (lf 138002668781648) (lf 3440955) (lf 3440955))) (node (node (lf 3422904355) (lf 981870486714220572) (lf 3422904355) (lf 3422904355)) (node (lf 117661570236610) (lf 105561572507706) (lf 117661570236610) (lf 117661570236610)) (node (lf 16175177957) (lf 1130507969201946632) (lf 16175177957) (lf 16175177957)) (node (lf 3424633) (lf 5903651734897633214476) (lf 3424633) (lf 3424633)))))))
set_option maxRecDepth 524288 in
private def p36982 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1286404870082f320a41ca833d0d6e12845598829072a05e48ae8f3307063a7c8b7835b0d362ac436890cb218d20a61ce915d1e661adc2508849108e05e403a9173015602cc1618f4f229645147c18edf21ce3e245419153017a030c7248e170fdf010488444a182f2457479980751052214c42a84a1073a45cc05580b305863d3c8a284b587563b7a250c395067a45747998829072a1ad45628a6502f21fbc54d8e9f22de0d6c1a884b5159628e434b90c7061612843fd88110fe9457635a807d22b920a68b0839d22be05e435b807522ca3e2441480ab015e02cc16682c31e3a3d3c02d9170905301d41ce839b068e3c7402d81fd04921d243a686e50dda1d8c38d88291e9e45e416f482982f20bfc1d68edf105202d422f8471014e03247c148299dbe1af403c807b1c9206c475d81971051459603a916122be05e4541916507360d1c78e805b03fa09243a686ed0e36029c05b9179075a3b7c05d80c91c923e0c03c9155016a3aec236850f1ef145e605b8f4f017a030c7248e1722ef01e48bac0410131459635b86b5015e02cc8aa9164a2c345848afc1790d6e3a7c8af8f8922ea0e5c05982c90ab63ccc266916fa2de452607180e9229145d68af8f891d3e01640bc86b7073a45cc05580af01660b0c1648f4f1e6601d48b8d14522963b7c8738f82a2bf3a7c02c81790d6e2a0c29f8a8100ee143c75d807b0322457c0718f3322de0e748b8917386aa0e6a8b8c07b0d6e06340bc80ab01660b0c7a7914522a63b7c05e81a51c9145be02c8397059a04cc78e916d8e5a07f48b5c24922d31bd43a84a818d6e1ad4540516783d215b28b2cebb0a1e111c7bc47db901a1f6a8b1c751014e1bd438f5161867a0e528aac6b722a9457e35a915d85920a3a0bcd1571dbe05e475d81bf1d3e456e19e915987560e520bcd1571dbe028c04f86b700f606340d18193034a39d47248035010e1c3c374876522ae3b7c04f8179072e0e741d682df1e9d455e35b81b703723aec74f914780f6455253dc1fd049105e635b80af01660b3416182c922ae3c747a78f331f1207f42ab8179072a29ec75d819101ee3a7c0dc85631dbd29ee0df89a5867a3a7a0bcc0a3013e1adc1ce915905be3aec3b181b70dca3b7c3aa81e904f605f40bc89a48fdf1adc3f78395073a212c8a380af01660b3416182c91e3a3d3c799805b03fa01d453d809f05be1d8c372875504f6455c7c4855722b23aec0be81b702f23b7c0f489a4a2b31adc0c6819103d203dc76f81b91d3d455e35b81c703863a7c75d915581ee064253dc39d0d6e451476f914b1f06439c7c48a8322a602f40618e491c2e29ec04c515385be4546053914f8ec645364048716a2971adc35a80cb05be1d8c3728717014e118454051458d6e031c16f87630ed21b9437887170e7e029c5418f890aae15740ee8193228a063475d51478fde0e6a8a2c193032a065c73a8e492247012404a4a838d6e1ad42338a81a23a3de2425c0ab07351fbe1ad884a8df71bec3f74a7f8a6e15b253dc6bb0cfe19bc02280470b49213e86586aa90971aec35c86b70d6a19fc337859f1506451c425884f0cae10848708a7b14fe3de42168a7690973e3433786bb0cfe167c33b85c5109616f420b9122909f1adc35a8a81109e2b0455783e3228a2a4a425c6b70d6a29f44258ab915560f8c8a28a90a28f3e3435d86b90b9217448a3865722962aea8a3c67f0cee453c8754a838cfe19bc35d859f228e4534541514f867616f28a6d14b2299451e42886b715621ad456183e3228d453655e8f8d0d761ae42e38ac721d6195a8a5c67f0cee09642de5149a2863aea8a3ca95228b11242168f78a2871adc8a0c07b0321433e34990ce95371adc5548523153544fe1688396a257196433084730c750836895877a8417082c10686888dfb1bf440246ff8dfe203a89ec6930da51ed63da877aa2770c2c89cc6af226f0c9c89ac7fd226720343b846f98ffe1be43c883a08dff1bfc3fd86aea2631a4c357512f83ae0e8a896c80f225720443b7472f8dfa1cba894c3a90cbd1ed640887fa8ee720443da430590021dca178c30505e202d2893c2c90515449616e81d5074d448e2e2825914f912be163828c894f129c05684aea243005c01283e88553080c154828aa23f13942708100a1df0f14877511d80fe11d41e2844aa237446c88e85bf0b9634fa88ecd490b8234f288dcd371a6a17146985119982a30742e58c1aa22f0b8488ac749222720243b1511186ee1b2a0b3c0d502ce01ba887c7e50e55081e0588028840b08141038688a21b11d41ff510b82e6140a884c0dd02e2441e213806ea20b03540ad81eca207195c3309101858a43fe23f80b4898703d4261449588c2125287ec0d502e243ee212806ea1f3141487390eca1ef159423884ac98bb1ad462e50f581b60c1a879c8090f4d43c61628638a1df01fc23a8442a1db381c2878e0ea1c301fc1df90e0a1d711bc20a90e9877a1002873c56508e2155a872c46f083a1002871c0d9084601ba870c46d0885437e237841d07fd43761bc86caa1b70b2c14750d984120a2a86bc6ad0b2643563fe87c7901a1f1a869c5b92185434607a80ff035d12862b9866a8933126425080b4a19f1ab4866c6d121971fec864c811101d431e34b86ae831703fc0c550c585b21932861c209058e097a860c2d9053d) (ReplayFast.packedGroup 6 0x1e40208094a3971ad462b860b18a5472635e91c700de056c0ab81aea38f1af402080430365471603f846d088d470623691c0a387093479691b58e9a070c37691a58e36029a8cfc2c9067a0e6a8aac1f505251bc60fe824a813b460c0b48f07233e455404e80b70de2469c8df8eab1e4247148da8f4301923b2c8d28f471e0e46cc35b86b50cfe19dc88e8f3f0b7a176c2878d9ea36b01040fe91b50e961ba48e151b580b646d28e2cdfb0182456c76551c380f21d5c23791c11e7e176c13e82950131470603c86b70d6a111a378d155016e027c8cf91831e0e016c74691bf1e4207f48e08dfb01823b2c8848eab049203a43a786f10e5604b40a281491cc20eac0d581eca383467c8df9155016e010403c91bd8d7a1aec8bcc27122f146de13c8c54a2f30ad404c5155a33e01e48c18f0702d246f48df8f2122fe02cc8aa9179236d45560fe805b22aa46d28d1c6b7237145568d38eab2362016c3a686ed0e36029c8aa81c31d96468c7a351bf859245fa8dec6b500e601d47558f2122860b248ddc023052546de8d8805b014e1c6c376874d00b61ad41248a7b03ea3c841648292a2f301e48aa917923534424765519f82d246c48c18f0700b61adc8b88e3522ba01c4790919f072a46a48db80a7073602bc05991551d9646ec7469179038e21547a381e90aad45560db81b91d56455474651bb8d6e469c75581c31e8e46e6272855aa36f07f402d871b0dda1d348dac24b236716ac7a551a9a33e0e5471a80bb07563b2a8cfd18302d246a47a18f0722e2457479081fd00b609243a686ed0e3638d403891b1233e029c05b80bb1d960d641aa91aaa3631adc35a8469235f447479f51ad81ba46ae2b481f2a33f1adc8cf91a71d56070c0db8f4721ce3b2a8d4cf0722e2457479081fd00b609243a686ed0e3638d403880bf08ca029c8cf91a71d56070c0db8f47234a3b2a8d3c07b22a9469623d91a38d6e46862b18556a33f3a341ac83550372071c1cb8ecb1e8e02ac8cec56303e53dfe32186411efd2aee35a8abb1582184c564519b81c603a48a18ea6a3334474758519780be000c09642e381961194171476b8ed611947055195810e0b7c8c9c70f2323202c3b2518f80fe11b405a5187a30e029a65cc7f90e5132b635a8cb91962184c656518d8d761ae432c518b8e521fe438d51878e3a443c096476ba30e382c171c0a70c861c7c17186f58dea1daa8c4c07300ea3a9a8c3c0cb0186382a8c2c0790131460e166833b073545e675581bf1d1945be75381bf1d11448e03c81ab2245457e4048726a2af016401880c10296453602f80a7229a1c0239bc6411e610eb63f2873682f31ad48ab41698d7a1aec35a817922f201e40b483ad059a45f415a915784120a4a8a4c41507d50eb60b48f011e3a07dc02d8179052a1af435d9149013e455c76f83ad1e9e0ad41648397073a460a88ad11505bd45260bc91491e9e0b0c1798396a29305a47808f1d03ee45e403c81790d7a1aec35a82d5056a0b24149802322863aec03991492196031c2438edea2930b248bc807922de117c05a50cb80b62b2e8af80a6896b1bb43a6824882d345e40b48193009645bc250c079012d0aae250874882d312d40a2917915963b7c8848ebb219609c470b805702f20aac79981690dca1c9c3a48a7b1e3a0d1c74f9149134b06fc0964169896a05148bc8179055a3d3c1388e170186015c5658edf0e02017c01781691ce912d6865917902f20ab47a782711c2e030c02b8acb1dbe0aac799916f096a0e5c0f682cd03563c7473a8a7b005e1d24372870100be05244d244b5959612d2884c1a510a9432e56591591dbd2b2e884917902f20aac799917f059a3c740fe82ad1e9e01d45658395073a432a565d17902f20ab47a782ab1e6607f456589a4a3070b7c88a8248a30320243a4517f87360d541cb517d85860ea41cb517b90161cca8bcc17922e20b0c1cb8179075245c635e86bb0d6a0ae415e807d059245c28b7c1790d7a1aec35a80a901560e5c17c916f057245ce15e917184060a4a8b7c17901560e5c17c8f4f073a02b405482950d6e1ad406980cf019a111c7c18edf1c2e3de48ab805700ee452a8b5c18122cb029c399916190161c621d6c2c3075a0e5a8afd16b0e3d4516053914d0e75215635b807b031905e68ae8f3310aa121c76f81791e9e0ea41ca833d06763a7c78e805903fa09b413982491e02385c3a480310182052c559c6e50e02017a243c3ab072d05e68ae8f3302f20a5c78082991c92012c03c88550d6e3b7c8ab82711c2e121c0c980951096063419e833b1d763a7c78e80e903fa2aca243c07507360e5c19e833b073a3a7c78e814b03fa121a42ac17922ba3ccc03a80ab015e0b341618f1d1e9e07f414b82991e0239240258095032621541ca839d07563b7c865910984e2385a865c487028a05340a58e751d3e03bc09d4487818e455c02d81d90e761cf439f86e50dda1bc438b87490e0a1da4053824b00ce017c17285a9090e00cc7c190eb1edd215605580af22ba3ccc0bc82c31e9e0a5c78082991c92012c04a82cd1e3a07f419e8e9f04e2385c5658edf034a06ac42a4acb80b609243a486e50e02030c8ab8ab30296000c02f4ab380b6052c0968ab184922a6e39587e50e9d215675d80e9037e016c73a82711c2e052401780c3109304b402f88298e4e)) (q (ReplayFast.packedGroup 6 0x462c099409da3061adc35a86e5013a2ae688e8f0e8fc7032c053409d80b61b943f18169013a460c35d86b90cfe19dc8bb8ab904e219642de91e91d26381c7bb86410b5626240a58ed3090e0b2479391b723a92aee408877a95731b9404e918302d21af435d86b90cfe19dc32c85bd15763bf48df86410b560ad477391b715712aee33f866f0d76168413a91770d6e1ad488e8f7722ba19042d58abb1b6e45c42c780cd008243ec7b2515d852a0a5c8ae8f269b8f0b241cb47378d6e1bde35a91d28dd3031c0618dec8dcb02748c181690dee1b942ed8737018e1ba41d5916e8dd31cdc37b86e503fa05a42ed805b00ee027435d86b90d6a29ec3a586e90eae09f416b82db0cb232c239bc1690dca176c8f686f708d201dc04e91830e6e06e40df91f5053245bc1d586bb0d721ad433f86770cb216f48fb82d91b8e16ac72391091d7147de35a8cab195a183c65a51f583fa016c8f9c27d233f1d5c8cdc6e90e9629ea8bbc36306b20e528b7c6bb0d721ad433f86770cb216f48cf8edc8e6f07f486546ed814e1c6c376874d14f51b968f686f700b605a42348077013a47cc8ae91770e6e3b1c0dc80a70e361bb43a686e51bee09c47988ee70b5607dc12546e580b606e4053871b0dda1d3438b86e50e02052c02f80051e6216ac125473782d202743f1807708d21bdc8f691f322ee1cdc8ae919b00b6460c35d86b90cfe19dc24383ab015602cc1ca835903da064c8b79109034638c472e829d1dce09c432c85bd1e6237dc32085ab029226228b7c0770d6e45bc75380a70e321c6c37486ed0e661ca40c081330a1e13342ad8f2ca2ef457405b80c3017a37dc8bb8e308e6f457439b81b922de47d4763473780b61cdc8a851f5a2ba450c0788e5d10aa064c02d86b5221238c401a80870e1a1c3c37286e90e921d9412682e10c12183c56251f3a3da1bdc02d816908d201dc3f1809d0d7a1aec14a917123e60ad41388f311bee19040619151037245bc8848ec6a3e745c403c91ed0dee05a42348077013a460c35d86b90d6e1ad433f867705920a4c243802303ea450c8f990cb018e19642de8edd0c8216ac6d08dc7085a34f28f9c1b9037e3a828f6c6f702d211a403b87e3013a460c35a91ed1d1201f41648293090e008c0fa8e7d2286031c73c81b7219547b62ed91eca3e31d5c8f7d19105c147b635d86b90d6a19fc33b86590b7a3a748cfc6410b56371a89bc19303012d4614b8e2882cf010c0b3498d8d6a2f945f0860f17b1238e017805e8def05a48c1809d0fc6238c78185db0706263476183ab072a0d6c1a886f68ee344dc35646f78d761ae435a867f0cee19bc32c85bd1e3219046e38c591ba62d4465685c106160e8c6de878f0b421bdc10a8771064926360b49183013a1f8c4718f030bb63a1402c846900ee1aec35c86b5018e06e405387170dca1d8c32c8f190c8245441728297073a3b8c1ca827106b237d40a5898c91c73a1402c846900ee1ad403e82c9051e0a4c14a802322863a940df84871d86031c8a886411e311f8e8cf918311c61f8c8f48f0ea3d7202c3875151a2a20b828f4c6b50d6e44723f1c1690fc6238c35b86b50b5644747bb48e3a34e1f8c8c1816911c63a942d58eb8a36b01e48ec48e382d2238c2ed87e30a161aec35c86b70d6a46d28f3d1a31ef5478e8d18e42a36b369c30786591b49238e8d391890fc605a404e91830d6e1ad47818ea700b644748d188e31e4e3cb423481c30a1e029c38c871b0dd21bb439987a10e9a46d48f18248a3cb183c3048da6a3c70a5435a86b7223a3c9c23486bb0d72003400881f7030210ec21a8ee70326182430980851b56239c718865d2387034c0258094a36b016c23480a70e321ba43d087170dca1d8c86582e10022182421d47e3a34e05a404e91830d6e1ad488e91a30fc6467c7818f2d1d4e3c9c235807711c6016c8d191c291db23b405348e3816e031c06580c3017a3b1c7958df711c638c2476c71b0dda1d3412647e3a346469c0b4809d23061f8c47685db23c23a948da8f14a3c301d402d81fd0de209f43a591db90161d5a8dac1692306027447685db0d6e1ad433f86770a1e367e2de8d9e91db01d48d186b50d6e44748d38eb11e1e3dcc0e181fd08d6432c05b80c70196030c05e8ed31ee2381c71e88e382b6010488347e380ea468c35a86b7223a469c14a8297053223b4321864105b20b6c3f18eb11e1e3dcc0e1805b0de211ac8b147e38d6e1ad42ed91e10fc6016c8ed88e28fc711a42ed91e100ea46d43f186ed0e9a1bc478c47e380f21adc35a871b0fc6029c31081c30a7a06f42a18ea31d66365c7508c9d0096034c0f48094a3c3390c77c8f7b23bf01e402591d981a60262476d1a3234e476423485db0c361f8c376874d11da3c548eec05b0de123b635d86b90cb21adc35a88ed1b4a1bc48edc50f1d49476614c8297052a01d48d186b50d6e44748d38e3d1d623c3c7798f7300b61bc4025846b03861d2c3a686e90dda1ccc38d87e3014e186c065827923b23dc28d1c47b2345476603c86b50d6e44748d38eb101a611bc04a91a303263dcc23581c3014e05fc06380e71da6448c73351d7809602628dbc6b5236e371a8eacf0f1c0e1bc40619116a3a701fc2234ab98d6a2ae455f860b157546d603a8e2d1c42390c8da86f0a3a31c5c404870ca39f02f414e82e0a39b) (q (ReplayFast.packedGroup 6 0x5f475248a59d5a10ac35a8179114622945308ac5070e0d5453948a58d7a1aec55a48a38d7a1aec55a827e909b2b045fd427f8d6a292a0bec1130e4610ac8bf86bd0d72091c13f839d076e0d540be442b8d7a1aec35a807d00f20ae4426417d80b61c8c755917f1d5a044c35b86b508562f944408bc519561d24404876305be02dc06580b51d6605f48738ebb0d9a3ad2215c6b516cd09fe752805b0e46044c35e86b70d761ad46528ea1116630ec53088a511462d9c65587510e9a0d441ac87bf0ff22bbc4a386f30eb209fc7538293004e07d410182bd019e07b40d58e4f0892306408681051d6210ac00948b3994a3a848bf8c4d1d4a1c8c7558ead02262b041ac88b3016e030c06580bd03da07cc6f48eb31c42472403c84989167016c35a88b3070e0e1447a8cab0ea21d243df88090e3e1d8c170863d196223cc0534cb18d6a117c05a863701ba3aec2328eb29957016c35a8caa9167016c35a88b305be1d9c3fc874d195729ec12491551d4d32968bf8c4d1d4a016c3918eab1d5a044c35b86b503760e7c06388b1193a32d48a9854118b7468c75a4c4d9d5a1a0433b86b5069a2b0e5608b66956b098c15a472382261c8c1d481130e461c9690383968e471c8c35a8ab51d5a2b0c17b82f315821c941c38dd50cde19fc35d86b504da0d6c75c85a11bae172c6e04725956a1c9475c4ac3956a3ab439186b5158a0e1c539835514952b0635a8be5070e2df255ad1a70d0219dc133834d0d6e1ad45e2852317551c9635a867f0cde09b435d85a10e4a099c33b8a73194a0bdc1738cb10b7e3134655472585e60d941808ac1156a172c56147238d6a298417b82f305ce31641cb87250e4531362de847d0c6d1c8e337867f0d761ad45b3826d06b63ae42d08c5b0b963132089d17f0e46044c337867f0d761ad4392826d1d461684626821b15de0d445b34725a34e1a0433b86b504ce0d345b34723822619bc340867f0cee1aec35a917f0e46469c3928b67069a0d441318aef1dd6168410d8c4c8e4b1ad43928bfb06aa2d9a450d13506491c968d386810cee1ae435d86b505b231645b3834d04b2095489547239d56044c35a88a5052a1c9405587231d460a5c14e8ea71c420a4400c80988e47044c35a88a5052a098c8ec8ea50d6a228c45087231d4d1c9635a8113114622944508295051e3a9c14b8ea304c63a94391c1fd233e0a02089d17f0e461c943bd88110f1a044c79b826d1dde0e8490c41138e463ab48d38e8f052a372c79187250ef620443b78297053238dc9068e6301ca044c90ac30b064948267aa84691ec1372e03d86b51b95476610182909b970a4456dc02322851c8e392877b10221dbc8ec8723070e4822391c7230706372c8d38adaa42307d414852098cde19fc35d86b524120d541a88afb064a08542d09216a41319bc33f86bb0d6a2df49048325042a48528ecc72307064762392c72507061c8c1ba91d986162b6c8d38dcb070e1ad490486b515f60d445be4adb852a1ad4753807d05220a3c00c820301560afc7518eab053a02647104723852a2b6c908838724361c8c131826d1bd23a9475c8eab00ae030c53d82990e923884404807900961d8c172864523b23aca90ec40f0066018a90dcea3243319bc33f86bb0d6a168490b8b7d17a2086c904521786aa0d4457d821b19494846337867f0d761ad45f292171d460d4490852178d6a23d414a826d06aa3aac65a8299073e388475080cf23ad48465a9821b0b42370256dd1a706d20e0c34086770d6a372c1c38adb042a098c1a68b7d24120d945f1832519671a4c9084adb8d6a2b6c1a8835d16f92b6e8d38dcb0cde19fc35d86b519662b6c5be836517c61a4c9099215843616845e85213864a48463bc8797100e1aba659c66f0d0219fc33b86bb0d6a0d341aa835b04b22bec65985a119561a4c9088ca49b9719bc340867f0cee1aec35a8be5069a0d6c1a8826304b2375c5a985a11b961a546e09211843615c4905c5c121ad1c961b8837306260c2c089c72522fe044a391c27304e23aac14b8ea282270a547568dff234e3a3c9058e37019a473490681a51cc63b340a391a71d1e03348e681a51d9a06e49068e6300b204b4393872b10121f94391874f022629ec01d8f0b04ca3bba905c29b05323bbc1378f368e4b1adc9058ead00f6469c74792111d9a064488480f11c6e398c05c81490e4948468d38e8f0182052c392d20f00ae017c38087031012202c3a4872514f63c2c0898e3705360a6477782611e6d044e03d86b7241a398c08981930319483603d86b72419483e03d86b7005a00bc71b8e63241b03c40d4818ea417481c1cb86b524130d541ae8adaa2ff45fc903c2d105860272891c0cf2245203e408880f227943b675385db1d61150e8768de882fb117c23c847308fe05f48a980cb1ef63dc42878eb282fb05f42a18eb4a40b198431b520388e602d2900c467157147fe07891429caf395c0a38e80a3fb0b448bf51fb85aa02728fcc33d027547de02d871d0e9e029c30c824ea3eb09f48f6c0a722c21d5a8b8c8090ea92d468b88b511c6147a635b86b5223a3c9a8eac39d05c946fe3fc874ca36f3a2472e8df7230705240965177818602f46ee5171853a0a64773516f8e7a1c163fc870491c7016c471515d8bb63c3a87dc14b03b13bf635b86b508d22ae2372c059014e) (ReplayFast.packedGroup 6 0x439c7638c5d1c494a767208c5d1e554a6e7998c5d1c914a661679204a52f10342485295873e2fea949d1e71d2d4a4602b9260a51f468c74f5273838201cc939526380ae1ad4931528d80ae001c031528b8aba125a944c47108fe3e0a936d28524d94a1e0fa9162a50b1adc941c47b24e949fe03981c10d6e468c23d927f1d114a06238855aa4ff156c07484cd0dc949f62b08556a3df1c6c3fc874d1e6601f44268f1d00ae47bc93dc1f70491476616791d8a4f31ae435d86b5059618dc9328660a4ef1adc23f927589ae156a939c0e90dc949b635b86b5223a49b262ec2bf18b949c603f846d01be02d27b0c1691ec146ae0ae91aaa43f015c35a807d109a0a4c787802703ea080c77980a700621c5c8b188090b52487a937c05714f549b6284850b1ee5493602b86b50526080c9268ef8a4d7030c05c8e34a4d31e9c249489d8abe2272933ce3d057248de14c9236a4cb1af435d86b500fa0a3c14980b50406034c15e52638c7649862d49162a49b029c018924ca4bf15a4254525d9e5a38c4795850f23823c9a92dce9f1ec203a41b58184a4b33a3c7499257a48249128e4c6cd23911c8639080a6a4ab47a42348f32a4a71adc35a8f5b223a143c7aa5251a3d2143c796524f814e493638b88090e02018a925cec7032a3972924c057029604ba923c11321da3aea922c5db0875286635b86cd0a1e2862626c55f1899490e38287a8a3b31ad48ec524186d6003c008818508660a0291fc6cd01d2143c0c0852d0a9148f62858c3a996b1ad430686111969228e0a588a2a4770a5c79152398e2e029a91bc39f06d6294a91ac0a722a21c5c4048763232a3c8c14b8eeea467462475381fd22c5466635b86b508ce46628a7c0a7073e453c172523186d630da917c6b70d6a119c916d11d1ea948ae18083b6a45344747b95227873e328290fc701243d48962de8404a447176c61d5163a2c6092a895c6b70d6a11a489552218bb63c8a90fc4010812018a90dc5ab1ebd486640687f70cd52dd635b8b74a42f0ef41f4520180ae4802906c36b0719481e382876680cf015c03352018062017a8f9c14b018221228f7cf3316a63c028f0c05722992ace02b8ab2a3b316e431d51c98bb63dca8cfc02d005e38b49068e5aa32f1adc35a9200a32b0e7c17251618abe125a424c05722aa1efc3a88249001a0014424515580ae1c243969196950711ac54151458d6e2f241c38b5ea257447476951138fca1e1a559cab30e2d43ce23380a6a17f004c05391610dcd393e38f827b0ebb1efc3ae4dd5858a18ea658ccb11d752d4e1018b5299630dac7994cab857e3c0a652c0ef23f1317603c86b5054e0a3a62dd1d1014d316638c80a6989b029c24b90f30e2d2f8e162865697b33c841b58f36979701f44264bc591020e9a5a9c6b500fa0a941484aefa2de0762561c7050e212ad61618396932301d413d49478f6e029a47ac6b517f6485457d48b3a28603c40da48b1870e0e82426c6b510992296406877c9147015c06081b903b204b465c873c8e2b1eb43c5871491031c8c3c8484d84120b1c14948198f7e1bca3ffd14503b91ede3f2871c8f5f194431b46fd8dfa1ec23aac6930d591c8e40087fe888f1c7c053442b9d5a469c747418d8f6e1f0c40c417d901a1eba0bcc30b064d044e089872322fe05f48d381791d1e1d5476681b900b23cdc21586bd0d6e1ad40c8818d0046009407881b5088e3c8c44088a31ec2213422f846908963d52426c075018e2132451c47d0d721aec35a80b50c6e034c33048819e6e3c8c03a80c708561adc35a80b308963d5444082cf1e1647840fe85a904fa18c43ab863d23dd220679b8f2300ea031c4408f60888f469c74781b9018e016435b86b5052602cc16584471ec23d5403b888188d221368a886411ebd1d562158179234e3a3c02c8f370d6e1ad40c8818d2212008c01280f1032638dc7318071017a00d4043870f0e1a202c40487190eca1d54426829301660b2c22582e11ec23d5432184691eb2029c87381c71eb5213671b80711e4609f40fe81f91e16098c777427f9e6e1af435b86b9073a0edc0c8818d221203c40c98e371cc601c405e8035232905e68d3842b0d7a1adc33f86770d721aec35a888102f209fc42683b706ca06440c69109004607a415c82bd0526098c11a80b3059616f42ab865917ca1adc35a8bc517c62f2c5e88bd9131a14e42e090be82f310ac35e86810cee1aec1a6825502f2098c1aa82b51165220621586bd0d0219dc35d839d11661dec1a6825502f22ad23bdc39d0d6a2b0a0bed17f0d6a3ab43bd817d073a2b0a0bec1130ef609fc3918eab0d7a1aec0be8ea72312228c15a8ea504e207f46f4827d01860b8e3aa911305bd05f635c86bd0e4645fc756877b109a0edc0be8eab02261ad416382cb1d4a3aec02d88f517ca1adc35a838b0d9a220475a82e321ce3aca426c6b510991dee0be87231d5645fc75681130d0219dc35a82551d4a0d3402d835506a20d64452827705963aec3bd8ea1073e32d43668c5a8ef73aec75586b70d6a23d43bd8cb507161b3475a90e71d6622c417148f59d763aac35b86b90d761ad462e86cd1d6a439c759865d11e7190c62c477b8d6a0e1c5a9899106160dd43bd88110ede0c9c0878d8691671ad45308ac5070e29ca452c05b1d4e46240fe91f282fb45fc3918113114a)))) (q (q (ReplayFast.packedGroup 6 0x36ac6d286131b4148fe79b92211e9d48963308632a4471cdc7b8521f8d6e3ccc7918f2b0d9a037c47380b4a3df11ec23e91ef243e1d048e492218d6e0dac3668c3ea43f11f42378f82a3df11bc79551c98d6e1ad47968f89223a0dac9118f72a26f114445e4cab8d6e30fc61b853b1861057e5e580730d6e1b342a68c3f0a9213341b5855d0abe47a491f8ec71d12057c09e81ef01c644da21cc1850006018a110c1c103863d6a003c26722fa1adc35a800704423d6421c845f0f5e286688e92088873001c1108f5900e6015c35b84391eb64abc23881b70ab61334053871b23461fe47478729256510e600382211eb2037c936807300ae1adc35a81c314321ebc7b080a70e32202c39987a1223a3d5447280b5057e3c8c2ed92450872003c299818091cb1adc35a807d244223923d7c6b5058a1eba50cc00704421d062378f588443001c35b822108be49d435b86b50e822a0c7c4846924511d0622f86b70d6a0b1431b911d0ca23dec2338f7084430884003847b0d6e155c2ad84cd0a6e49cc2b0929284430704003926d00e61adc110874114323c547898f1d0d9a037c61f88e7016a0dac6554a19838201cc02b800704421d04053871d0fca1eec93686b70d6a44748f78a1906d630ec8e48c3e94331ad435b911d038201cc66e8a1923d20afc90f4cdd9ef63cb406f925a943301cc0e0874124da1adc33f86770d9a153447384cd143202d415f8f2b19ba10249124cdda4da1adc20d8cdc943305dc35e80df01a2036c94e8ed70362065c50c51ef838201cc02b80a70e32202c3d087570e6649b435b8f8323de2a0406f836b03fa490421a889b030609ec0428193052a026c72447418d6a0b1431b865105fa3c4c79581fd24c508860e0800724da01cc02b86b70d6a02c4059847d014e1c5c404870d0e021d042378f7b1f061b3461f836b1e564a745a98293051e00b477b8019004607d414a92010442021c0a283210212064c08e8e6aa4c30dac925d241030614cc21a4007800e1adc9259274a4b701f415f80b4a49b0dac44d524b88f6001a792d28d0869001e936807300ae1adc35a924b0912001c7ad8f0b038644747aa925b1ec2029c38b87191012202c38087a1249a0ee4008928d08123c9292dc6b5058a18ec2d48f5f246310448b044898d6e1ad423184612451001e0e0924b24da01cc02b86b7000e029c38e87e50f76122478a8f1d0d9a30fc473854906d6157c7818ec3057e3c6606d80b489131ad435b911d00e6070402b80a70e32202c3d0926d1e324984244836b187e4ad40e0807324da1c64405873306d60614071923124b6057c95cc4df0279122638e87e50f761c6440587a1038249b4039848923dd498620480730382015c1dc80111e4b49842004f198d6a1adc88e871910161e84399871710121c040e0926d00e6015c95f8f1906d630fc0c181850326000c03081451e4a4ad692292b89e4b30149184f198d6a1adc88e871d0fca1eec38c880b0f420704936807323de4ad4366854919ba3c6415f921f05fa10d42468daa9e3347a421a8417089a3c92602c0db2579001e0e0926d00e6015c35b86b5058a18dc31d911d0c7a16a417e800725823c5478c8f0308220dac0538c3f180a1c5c1fb880918621e9c29d8496a5830704936807300ae1adc053871910161e848b084111eee3cc421a845106d6391c44d80d10169458602b80a70e2e20243808063000a458a003c1c100e6015c003800f25823c5478c841122c2029a17ec6b500fa0a3c17e80b4a2c349b403980570e2e1c64404880b0e021e9c3998061092e45840c081450aba3b0c0c980db03dd4b0600881c100e6015c8b1524ba4da01cc02b86b70d6a02c4059845f24963d6c0e1911d08fa3d547b080a70e2e1c64404880b0e1a1e84926800725823c8c2ed844f08714b0635a8c5d051e38dc14a84510115493692284351e46114462e8e36a497117c936807300ae1adc35a81c108fa029c38c871d10161f943d087bb223a4934960924b09120dac9228c3f25731b347b944898d6e4ad436685490912348a95acf731e5a10d462e84511c85492e02b926d08fa117c03981c1014e4b0438c880b0e661c743f287bb0d6a1adc88e92b5249a102438d87f90e9a0ee40078011030a0dac92584cd080616a4125524b8382117c05980b10d6a49cc2a68e991e5a0a4c26f92b924954b0638c880b0eae1ccc0e08073150247bc92092c0a56b070422f80731e2a3c3c78e86cd0a9215742af923f1d864ad4742524d8d6a1adc88e871910161e84240926d0d721aec95f92c1249a1b346d38cdd07ea368c30486571b5549360e0845f016602c4936807324994b0638c880b0f421ccc0e0845f015a02c49368073150247bc21a836b089a11440c18f6f1c92064c0268096a49b49347b992451e591536366854ca57f1c5c404870125194af61d981eca463120435c856d24da1adc7c48edf23de157c91852bb9c6e317479152b980464ade0af813ca56b057c05683b303e5492e92581650279492e0e080b3016201cc35a802301c603bc149818503020dac92552b381d24922958c0a7231604ba902c6b90d761ad41689204a55f1adc7ac90e71d994ab635b86b5089701fc22551cba3963152955c64322a14aa660c8c1f254f184c60b52a58bb62d9a951c2c101694a8635b8ecb21ce3d0a94fc6b7253a) (ReplayFast.packedGroup 6 0x1ccc3ab87a10e8232c439b8f591ec244747aa88e50bb649140078011030209f40c98295053238dc069809a8e6f47bc8e180730d6e0dac44d818503063bdc00680e701d2064c13d829505320a5c39b915d24b248848d191c8a2bb39d47248f01009e46aa77bc6b7187e1ad461d86b90d7619749318f8299631d040af91c300e6015c38f800708722f2c053871d0fca1eec93686b70d721aec7998f2323de32c42ad91c90d9a19647988dab8c8236aa658cf3324da133426b854d23911d060af91c300e6015c38f8439014e1c6440587570e6632c477b87411eb13bde0af800724da01cc35b836b113606140c1800d01ce064c13d829505320a5c3a08e6b1c823bdc94c804f015a0252658cbcb1e561d0623991d88873057c8e1926d00e6015c35b86b51962029c38c871b10161fe43d0874d08721d047ac8f0b1ec244747aa86f1248a16a41dd90eb1ea51d06936815f04ee47bc35b86b506d630ec39b926f22ba3c7221cc15f238601cc02b8cb1014e1c743f287bb0e2e2024380800724da10e47ac87411e4649940558ab921d63d4c01980630812101425484cd09ae15742a38f5a957319fc33b85bc887332c4003926d0d721aec21c8f1d250a46e478a443982be470c03980571962029c38b88090ec61c7c003926d0d6e1ae435d86b523ae479455c88ed016616a421c92051b4e182432c8daaa40b1adc35a86130c1e490461d443980e6015c053871710121c0421c80630812481420251e599621c7c0af800724da1af435b86b905a63ccc8f7927f23921b3447380b501ba0edc9138ec6a3af1adc35c86bb0d6a19747c188ed0b5247946d04ab980fa1ad455c51ab81a60252771c291052a454255ccab9052532c60af91c300e6015c65880a70e2e202438091ab1dc63c2c0fe929121d63d4c90e8f5e9dc701cc02b80a70e32202c3ab87330e3e49b435b836b113606140c1800d032609ec14a8299052e3b8c376c0570dd946ae0af91c300e6015c65880a70e361fe43a68a7b1e2532c623e8007196249e47914cb19962057c8e1847d0e3e001c936807300ae1a0433b80a70e2e20243b19279256610248eb863d05ca46541ce91451d8e0d3406e91aaa3af11f435a91d6a38707040db92af04413b8e71691c31dc5475e31b80ab095532c60af86b51e263cac7ac807d05960a4c0e08ab983ea32c238fc0070e3e02748fe871f82be001c7a1926d00e6015c79b81c115723d3c053871910161ccc3ab87a1086a1c7c5e592571e411c7e2378f371e9e49b435c86bb0e3e3d1c8dcc6cd0cb21adc35a8da70cfe19dc8d7cdab0c123dbe2de8da29573057c0038f4308e63cdc0e0926d00e6015c053871910161ccc3ab87a1086a49e47908bd92495057e0af8a8188ca118424492771501123e1b58b5e886b1adc35a91ae82bf001c55c809d0902001c35c86bb1572197493686b7091e057c7b78bcb23ae10d47929275239110d655c8f6f179601cc02b926d0902001c35c86bb0cba123c8eb81c1014e1c6440587a10eae1ccc38b88090e0205dc35b84349edf057c35b91b91572123c24080070d721aec32e926d00e6015c35a8f6f1ec23c2c8eb8643256a01f42d4915122c60a549084f6f957201cc02b80a70e2e20243b1848f0902001c35c86bb0cba49b435b8f6f0c8636ac61e9241870e0b927b7cab900e6015c053871710121c040af8f1d0872018c204840d1ede0ef41ff9205899a137c9398e9e88730014658415f891e120400386b90d762ae432e926d08722f2c8eb81c102bd475e35b86b51ec23c8c321911d2525057e0398057014e1c743f287bb0e32202c3d087570e661c5c4048701179602b424080070d721aec55c865d24da05dc35b847b2392057c21a443988f6088435a86b724da2ae424080070d721aec32e848f223a02cc058807300ae10e47b08f550c8636948a885db052a0a3c7914439a4da2ae424080070d721aec32e847b016602c435a8439052607d46588f1d1e4a3c52658c07300ae2b2a21cc07300ae029c38c880b0f421d5c399871710121c0424080070d721aec55c865d24da05dc35b91c91e4a10d65408f331962490421c8c3d091610d2792c6b70c861b346d5448f8902001c35c86bb1572197493686b70d6a3cdc7a7928d223a3cfc902871f1e8e1b348eb848e8e3f1adc93a448f838201cc02b80a70e3e1efc3f3871d0fca1eec38c880b0f421c5c404870124da1b342a4861f091e12347925205800e01f44268f07038249b403980570d6e1ad4059847b05263d1c0fa86cd22c6475e6d386091b552ae62408ab9000e11f49024ab98902001c55c847d25312ae635b847d157246e60e081bf044246e47474ab989024af423e800700e6015c35a8ab91e1649e479181fd252218ec31880af015618f48a8829505320a5c71b91d71ddd2ae624080070d721aec330807300ae029c38c880b0f421ccc38b88090e0211f493686b70d6a18c495f836b0872061461e800f001a122c948843515714afe23e86b50c6e0b2c95984111e614af600380730d721aec35a8f37038211f493c91d91e423c1c0fe92910cc218c295ac6431b414a6635c86bb0d6a4a62959c07300ae029c38d87f90e9a1c5c40487011e06018c0028248a5273d542ed8da4887349b4039805708714a3635b86b517b23d3c61d8c3f24c7182c61e40978326025a6d0c6b70d6a)) (q (ReplayFast.packedGroup 6 0x39ac0a488e285d7001c08986b70d6a121c1758f610e3e176c916471f85d61c7c15f8f2285d7121c35b86b519ba0bac5e582c10f5e474c6cf42eb8d6e1ad488e848719ba1adc340867721da469c3d7834d24ea0baa244c0571d3e3ccc78e81c522da232a175c2bf0d6e01ec0c880f101c6469c003811300ae026c244914523d232c47878e931cce07f4366814916da04b413c872b14a21f94175874f17d2182412751458d6e01ec0c880f101c6469c003811300ae01dc23485db1cba3a240a4812d0e561f9438e80a7018202e476391091c611226003809b0d6e01ec0c880f101c6469c02b8f331f12232c03a8a830e561f9438e8489014d43b635a8d9f00fa0afc1478f3185ea02d2244c0c1017212223d7c6bd0d6e1eba6cfc007248d33760038cdd1b3e026c05980b1090e1adc35a8f31234e064401180e301e20a4c88e818308de239a798c46f1d65367e05980b1000e044c35b86b508e24a2423b8eb31ee206442ed802305263caa66ec00708f6026c24380c5016602c435b86b519ba469c0c8802301c603c4149911d0307117c003811300ae060c03a80a70e361fe439488cb0bb63a4c8c18e669197015c465418388be02cc058805700ba060c03b80a7231646da66ec0c508be02cc05880070226015c35b86b51d7644748768eb116a6317414780771d46388414a80a7006211448e8808a9573071474f8e931503176c74448cb9d3e460c73a44899dbe44247244487800e1af435b82c509121d0416280070d7a1adc23e88cb08fa121c0038c3f15722a0466e4ab98d6a0b1455c863699bb1ad4162847d0c6e18ec2d484870e82239c00380570d0219dc94282fd05e2026c5ba834d234e48cc7524c3f8d6e01ec03c807f1c4244dc7584ab986064a8a243c2c5000e1af435b848709133ab403d8855032203c423e8488890f1d0416280070d7a1adc23e848711973acc3d7c07b10aa064407884898f5e02d2243c47d23b21ad4162874111ce11f431d85a9090e09dc003811300ae1adc88e848900f63a947588461085a224c465838b2465122635a86b70e82239c23e911d058a18dc31d85a9090e01d40038057250a02d404d848901b6029c38b88090f4e2ae478792311eed2ae631e874111ce001c089842d092a124c2088f870abe3b72473c007018202e40628ed71c824424759484d805e1fce0a4805e890f1d0400386bd0d6e121c5e58ea700f621540c880f108fa4a8c3d7c0d101b606d23a0c4730f5d1c7e00386b70d6a3ab4791815f80f6057a243c487058a001c35a847d0c7618dc2d482fd23d23cac7818f3100ee1184208928501364582243c0b9018a4a720c1c0070d6e1ad47588f2702bf46ec0c8409b838a072474c91a71d69001e00380c10186026c0af8ecb013a0b44243415fa2fa026e00380c501860304936809b0306057c950923f1e8d057e133818324da001c06180b9018a026c0af80b70d6e19fc33b86b50e3e38dc7b0807923823d542ed8da708de02d41778da50c1e367a38fc18304ee49b400380c30172031404d815f01821adc35a836b1876447438f92210bb647248738ed28e3f1adc00380b724da060c1b5889b0182031404d80c30172057c23780b505de0bb461e8bf50c961fcc3cb8795074d060e93680070186031404d80c10d6e060c93592a11e6e3d3c79080791e8e21343668f070e3e46cc6d1471f800e030c0c1809b24d601e4790884d1571060e9368007018602e4062809b02be030494f92bb03062f2c1608f2d08de487a0c1c00701720304062929f01364a6c93680b70d6e19fc33b86b5030633743668da711ce02d417791ae830749b400380c30172031404d846f02bf1adc35a8f431eb23e0c94e836b244230ec7bd85db1ee211dc911409b82be11cc3d7800701861adc93680c501363cdc1b58b5f02be11cc3d78007018a030c04d8f3706d649b405b926b00f202d41678f0701823b2c04f807300ae1a0433b834d14f60d540ae91ab0ea1057e00380c50172030c05b8f431c820b1403c800f88fa02d2003c007001e02748fe800f801e001c93686bd0d6e1ae435a871f02be2a0c39b874103060dac61d8c3f0c2e3e2487383b71dbe28661cf8bf48307003c0af86b70d6a28620afc00f08be4764007845f0d6e057c91792751eb5057e0af800724da1af435b86810cee1ae48a2818298632dd421ad1a30699060e61886b724da1c7c1b5815f086a003c5af836b24da1adc78a80a500e6015c53d835506b21d445fa87bf073e1ce476c818301ba064c0f64c318e3e0dac93686b7187e003c2a28c3116be1a0433b91b189be0d328d5c7bf03da1ce40c98182a2bb0a6452e415f8e3e003c22f815f000e49b435b86810cee1ad47ac929906d644747b8846723ce0d345af4435801e117c8ec80071e6e057c7a1800f24da1af435b86810cee1ae421a84671e8e451687391a3076e0d345bad14516e91c7e007845f000e49b435e86b70d0219dc35c86b50e3e2a0c39b874111ca11a492a807d109a32c487383b7225644748d1834d1eaa3bde1cf8b7499631adc35a922891cb1adc93e8f888e83003c0af86b70d6a3e0c234911d1ee11cde8d88f4e8e3f003c003843923d2119c93b8f2c8873117c93c409b9e863c84008c2cb24c9003e003800f013a47f4007c71f02be001c936807300ae1adc35a91c308722f2c05387191016) (q (ReplayFast.packedGroup 6 0x1c6f6839f24191c7e28792211139122635e81b109120dac17544899e563b1c7188451032e26ea17ece431db23dec0cb8451138d0bae35b86b516ce21dc5af40838106001c244408385d601cc17e80830d6a01f415f828f052a31745a981c10f5e09cc003871f1c0d1ebe06f873588de02d238fc0071c2e11a46fa805b0e3d1cae23880b485fb020c23e86b5057e0bf431b471f800e382c6f88ddd006e114405f8c5b0115020e041871f15023ab238fc1c1037e0884247d1a31d1d020e8c480070e3e123c92387f303061a0433b834d0d6e1ad41b580831e1e3a4c7bc805b03fa03a45b68b670d9a184c7b9824f08f6156c3a884cd0f7e1cb4099408386d61a0433b834d109a035c1b586b70d6a21a44358b5f16ce10c428787af0bb610cc0748f1d1f1211ec0fe855b099a49cc099872b0e521f943fc86ef0eb61cd4009827b02fe00ac041829503260254724484d800e1ad49528e168fe7123c92386810cee1c7c1a680070d6e37dc7918f031d123ccc02d80e90fe611ec2ad84cd02661cac3f2874f04de49ec77347f38d6e3cb492886cd1791123e34086770e3e0d3400382c50e82123c0898eb11bd23acc06b847d016a1fcc61f448f8e3e213423e92850e820b143408677069a1adc24780d7016a01e44728f5524a63d6489b8e3691cb0dac4354877885a2d62247c6810cee0d3400386b71bfe150c247484d858a1a0433b834d000e1adc35a8df71e4e035c23e80b5110621dc3f9c42d10e51c7e38f87f3109a491a471cf5b1d9a1adc35c86b50ada3d642af8d96913b3e2435c889c91c30bb405a48cb85de02d244ec56d113a3e0a426c2731099227635b836b244230dc2af8ede909b001c35b86b51bfe381c70b836b0bb630ec8d185428fe71c7c00382c50fe6036c23e80b5234609cc6f480070d6e150c9268dfe8f431e843ab87330a1e001c9308dfe8fe71d0416280070d721fcc0898eb11bd23acc75080d708fa02d48d18c3f0ada3ad4216855f117d1fce3a082c50e3e462435a847d0c76468c2d487f31e2a3dcc76c8f7b00b607f423080c922c51fce3a086b9234615b416280070fe6150c929850f01ae0dac7b88ed3113a02d23f9c7410d72468c2b682c5000e1adc3f9836b1bfe3d6476680d70abe238405a47f389be32aa393c0071bda0324705471f800e09cc6fb448984e637a2243c27b001a07f40c28f0f0a1e3c52175c007030709cc6ff409d88fe4a62003c183000e02748fe8006830745f4003c0070d6e1ad40c18ead00f6064401282eb08923d52175c007030610ac75686b700f606440788e6302920bac38f920f022601dc2438f0b17963c8c2ed8f61091247840e381b91eb63b3423f90e72531122622f91d8890f01dc003818308563ab435b807b032203c4731814910aa064c175871f241e238c381880b0e1e121c0e381b91eb63b3495791091c6e1144044448785d6060c003842b1d5a1adc03d819101e2398c0a4871f11c61c0440487270e2e01dc0718057014e04bc22f8467099a156c7ad41838d6a1adc88e80070226121c0c18bcb1b3e469c55c848703062f2c6cf86b700f6064407882eb0e3e469c02b84891d26399c793802f029201d455980a708be2a0c93a8f728913121c0c18bcb1b3e1adc03d819101e20bac38f91a700ae01dc24480a708be119c23492751f111226003811317961ebc02b871710121c0424485db109a3972244c71710121c0402b884d1ce9060e00386b703064a0c04d418385d6121c47386b700f60644078871f234e337424382eb11ce01ec8d3871f0d6e064401180e301e2060c24487f308ce11a423088e51f051fce6e580770d6e01ec0c880f101c61c7c8d38057014e1c5c38d88090ff21c0439488cb196239ac8cf8e850fe6396a735c07700ae029c38d87f90e9a1c5c4048763052a001c08982e10c120932658c0571d1a460c73044898d6e01ec0c880f101c6469c8a2848891cf001c75d8d9f1d563ac4752807708d2239c540c1c50136468c73c48e7818601f4003811300ae1ad4053871b0ff21d3447682490c1207d477147af95023a7a376cf3f1e42176c7a741838d6a02cc1498182890f11f48ec847d05d61bb48d387af05d611f4376807b234e215438f86b7032203c473582cb01c6015c658855b099a239c7818e851cb63c3c03a8149025e1c9c39588090fca1c0438e8487014d239e23e86b71962155c17586ed00f6064401286b90d761ad44738631080239b624f866091cf11f435b8cb10ab6133417586ed00f6469c42a871f032203c473582cb01c6015c2d488e70de201d40fe875125221efc384872d090e04cc74944878d0219dc1a682eb000e044c35e86b70d721184218848716ea439c1db4cb185d611f4376807b234e215438f86b7032203c473582cb00ae32c4781919f1d0a396c78a80750292465c8a64cb185d611f4376807b234e215438f86b7032203c473582cb004a239c74b8e6d19613a5e35a86310d721aec200841b0cc139b60fe807500ae16a494886f108ce1d4474c8e6d0f7e05248aa4e6b8d721aec35a8637016a198435e8e6a91cf39744738e888ddb001c35b8eb11d4a49d400392791d4e01dc75580c301363ad48cc86ec9cd7037406981b499bb3c3c658ce931cce239e0a488488f5f001c35b81c50376026c8d08e7c8e3f030406191a924d5121e4738f131d2e) (ReplayFast.packedGroup 6 0x9ee35c86bd076e001c35b8dfb1e0e3b2c39b8f4f00b605847a3827b0082033423d884c85fb016c125427b8d6e38d405d81d30166156c266927323463a320e9c07d0d7a1aec35a9173051d05860e080730d6e1a0433b850f0d9a2dd4650834d02c225f40eb81d50a92029c3db87ba81331ae435e8083076e025416982fd0132074c13d8079019a11ec05a427b8106025435c86bd076e0bf40d8827b06d61aec15c850b139509ee35b8f031d8e38c402d839f032e2a0429089d683a7001c35a8e171bee37b42ed836b2529026604180950d721af41db82fd0132074c43b836b0872121c13d443990ee074c3c3871f1e290bf635b86b50dda2f6491e409581061af435d86b5012a01f4165828f0526080c15e82fd019e003a17ec09505961ad403e828f052a020c0e0807305fa3c3c79f8ed300b60e7c063843922a50bf604180950d761af435a807d05960a3c1498203057a0a540e08073000e10e417e847f016a03343998dfa85fb1ae435e83b7038201cc17e8733019a003a399c0071bea37b4374805b073e454a17ec0070d6e1ae46fd8ecb1e8e033428780b508e615b47a1855f192e30dc1c38d9884f73c542878a1881331ae435e8083076e3c0c24382fc812b020c0e08073000e1af435d80951c0e3c3c793805b03fa0dac399809904f5150606a91068907032c23180a684f73c9c79f80071c0e1af435b86bb057238f414c80bd14ba09ec532875710161c6405385411ee6439c7b88a570906116452a84191ec91cce793836b000e381c79f86bd0d6e1ae41db8ed3073e12d4066804110d214e635b8bf517fe001c7038f730a7e14e45f987f317ed12d67938f3f0d7a1aec933409581061adc04a84b521ce1ccc44d889d0fde1adc87381c100e6001c6fa8e0f00b6119c8cd87a0913b0dac04181c100e61af435b86bb0d6a0ae44ce889d053202f452e884114c2143c2188f15014e07f4727499d800e1adc2a1915d1bb9226e1b580dd0d6e439c00386bd0d7637ec7a3850f113609c415a8eeb14ba0a6c8ba8e348e67037435b90e70382001c35e86bb1bee3c847818f2d00b6119c287873300f230c2399c0071bee05bc06e80731c6202f405387170e322024405870d0e6626742b481ee933b02f40398193030209c40018b51010d12d604186bd0d6e1ae435a83b7096a3c0c7838ec30ef70dac55944b58d721af404183b7012a11cc03986b700b6121c2ad84cd15820dac0fe899d17922d4c3bd8c3f15720b5c13d84b50eb11dee34086770d6a10c43bd4c3fa4e6468c73e4ab3873e2fec5598bf4933b020c04a84870d721af41db84730d6e155c2ae899d01a601e400386bb1bf630c6020917895731ad455c477b97f6468c1a6877a95831adc23985570aba1ae435e83b70d6a3c84763839f018e2f245608ab897931a0433b8c309583070403986810cee05ec0ee873f0fca1c740538431086a2b024cec05b038201cc35e86bb0d6a0ae40d88a8106d607f44ce89cb1792389414c80bd14c209ec21891ec97930dac4e58b538d6a0e7c55ccbfb156710b45f7499d86d6001c6fd8ecb1c6a065c4ce829b04e23baa540c1c100e61adc35a8f211c623b1c0cb80bd073e251e0ee89db13ae1cfc218894691cb1c74053448780b61ae435e8083076e070403986b503a621dc472836b150228642878ed9073e031c5fd8431014e1c6440587330eae121c14b82711df1286602086b90d7a0edc33786b70d0219fc33b86bb16ea2fd41a6839f02c2438c13885a51da23afc50c8edc9503010433786b70d0219fc33b86bb1e8e143c5ba834d02c2438c1388f3b0b4a3bac7a58a198b1e30e2472c0410102036435c86bd076e120434086771e423b1c92e8ef7069a058488348778d7a1aec15c81b110ee0dac47289cb0a1e3b6491b8e4293971adc5fa8a5d073e0a6471248e58d6e3b2c71a8f47032e143c4e548778d6e3c847188ec71e5a065c1cf850f13ad074e00386b71bee37ec6f6854306d6286204ac0830d7a1aec04a88771e060dac0e988e50133026413882b491cb3c1c7818f130d7a1aec15c8e2d08a20a6452b41d390ee3c0c1b580831e0e025435e86b70d720edc0e98ec3019a01041cf8bf50a1e21a478a48778106025435b887711ca239e23f91a08fc711843f14099808201e406a809891cb2394020807901aa46f2472c6bd0d6e1aec15c88e506d622744738f431ef60a642878a5c913b1af435d82b90d6e38d4721850f113a2972473c6b708a2295c60882990a1e3d1a472c6bd0d760ae435b8f211c623cb4795850f08a22a2c44ec27116a121de04180950d7a1adc35c83b703a60334020878710d311fc426c5570ab61fce27684e900dd1e1e02d81c100e60bf41b581fd0f0e1c64405875704f60a5424447878f0e3d0c76b8f7b018e43ca3c3c461014e032c0648eca89130104066918485fb1ae42b686b71e423b1c7968f2b073e143c2af8c9683a71ae435e8083076e1adc34086770362074c23f855b09b60d3424441d38d7a1aec15c86b70d7215b43c3836b05fa143c4e58c11186e2fd452e808503a638923c3c6b90ada3c847188ec71e5a3cac228839f0abe31d204ac1c100e6001c6fa8e0b1bee37ec02d80cb08c20dac0fe80a70e321c7440587e50e661d5c3c3827b052a0a6414b8ddd1be201e402587f32246033c6f0809501ce064c0bf47f38382))))) (q (q (q (ReplayFast.packedGroup 6 0xdb603e90da812f020c0088ead0d721af41db8ea51d563a840638eb100ee06ec02d8eb52332029c38b88090f4e1d8c1cf8097232a18f413d8ebb0c823ae213dc05b0d6a11cc31b8631059616a491940979d6a3a840638eb102261adc35c8eb30ada157c64b842d092a02563228eb88023020c03980951eaa3c2c79b80110396025c7b0920904f64abc065836d037e123a1b6c0071bfe09c477781f700b6486c8b1427b84f6025e35b88e7012d08860fb80cb08c2016c35a87e322c61c5c2d488090c6218ec3b1863d059648ec17040979e1601cc1108f5b08ce143c0038dff01aa19bc33f86bb0d6a05bc138809702f63d4c2d2836d00fa0b2c149841d090f0064037436d9dde3cdc35e86b70d763c8c15a82971552163c7af417b808e438a04bcf37000e37fc1388eef03ee016c35c86bb0d6a3d6406591630b52025c1659224812f3cdc0658eef1e460a5c04b9150802302540418f550022142c0bd427b9eb6143c0bdcf611e6e19fc33b86b90d7619642de8f5f0c823682008cf0b24ee004204cc2cb0c75025e3228f5e80233b340db80731eb6119c04b84730022001c6ff84731e6e031c02d80a70e361fe43a68f23013209c491a409980b61ad431e86310b521bc204bcecd036e01cc79b80c700b63d6c23380a70e3a1f943dd871b0ff21d3438b88090f72143c30386b90d6e3d642b688e30abe30dc6cc85470d361b44409880d0efa1fdc04b836f0622092204bc5dd06da19ac0cc844f096614d204ac0730106001c35b81c1012a025c0bd90e70132381c7878f3f1ef23dc402d84650196190c053871710121d8c3d3827b02de10e606a81ed03e6471c2ae843884f7475479f40998106025404b86b702f6439c35c86bb0cba0264243827b0e3e1ccc06a816f23391cce35b90e7000e1a0433b8e0b0c861ccc067876b069a2da41c38be88ed705748ce4733800e382c6ee845118360e1c6a5471f8cfe19dc2de8f7f19590bae1758387173d121e0e080731e9e3c747c1805b08c2032c053871710121e9c06580071c2e03540b781ed03e63e348e3855d0c8a10e60378409092d026635c86bb0d6e439c32e81c100e619fc33b809904f616f47bf835517d22f6c309898c84f71ae435d86b721ce19740e5867f0cee4a842de8f4b0c7e142c6d041d3800e1ad46fb8e0b06d6176c4794099873a1adc87380071c2e3d3c78e8f8301aa09c423080cb1e02074c04c8e49052a0a5c8e68f3303d2121c2ab417b812a020c0bd8f791ee61b347bc8f3f1e1e19fc33b86b90d761c7a0bdc27b012e0254041873302f610e478a867f0cee1ae435d86590b7a3e1c32085ab195a472c1c38dce887319fc33b86b90d7610e239bc0071bee150c9108e0e8e67070403980070d0219dc70b8f1d1f12035402d8a830a1e2dd40b78271069a3c0488281f703e6064c124855d0ea21efc39c87bd0302151c07184cd027909ee04a80830cfe19dc35c86bb04f63c3c79f8f791ee61b3438fc6590b7a3ddc32085ab1b9d09ee35c8083012a19fc33b86bb04f61c7c78a84398cb216f421c471f84f605ec33f86770d721aec1aa86590b7a10e47c386410b562f6a2a4c29d017a454a21cc6b70d6a143c3668da11b4e18246d1427b800e19bc35b867f0cee1ae435d8e171f1209c428783550cb216f42d08f8d17862f1c2df8bc083a73c0405e829d013105ee7a78f470a1e1b347a78f070d6e19fc33b91b31edd058614b8a5c81333c7402d9152812f1ae435e8083076e02540e08073000e1adc04c8e071e1e3cfc7bc8ed300b60e7c063816100fa05ec7b981d304f6155c04b873f0fca1c743b480a7196a465213dc45f0e3d074e79f8ed3018e01cc35e86b70d6a38f40d881d3032e02cc4ef89db0aae185c2ae87fe82f7001c7038ed31ef2070403986bd0d6e2a0c36680a719422ffc38b817b1012277c39d91c7036207740ec80cd0abe05148838f7082c33cfc769839f000e381c7bc86b90d7a0edc35d86b505a63c9c25a836b00f201040668bfb17fe14e405a860b08e219745fe40998d721af404183b7012a070403980070d6e026413d8161087215247618ded1dbe0104066884d00b644ac03e86b5016611c41478ed7052a1bb606592aa8a9301f40e08073000e1adc1cf80c70a923c746fa8efd08f6155c04b873f0fca1c74053805923463a122a4c0c7073e01f40e080730d6e016c2a48469014e1c5c404873b0dda1c7c04b85568e3f016c03e86b501660a3c14a91528ddb070403980c700b611a41cf80070d6e1bb42ad84cd24e6468c6f246ed80fa001c35a80b308e20a3c14a876a8a93016c063839f00fa070403980070d6e385c24385570ab6133404b873d0ff21ca494780e90265025e2ae80cd0082025c0ee448780b601f435a80b325120a3c14a914a887314dc35e86b70362074c05985570ab6157426684391dbe44ac71280bd187d10e60e08073073e031c2438e2d032e20bc21c4487838201cc02d8439032e3924234927323c6387a21cc6b70d6a251a0b0c6b90d7a020c1db80950d6e10e42a4839f090e3c7477e8f150a1e22b40b045498d721adc35d8edf1db2143c36686591b563b72243c6b90d7a0edc35b86b5073e121c2858c9d1942182c8c68c9e890f031c02d81c100e63e2454180a70e361fe43a68271049207dc7804439800e1adc70b8ded0a86383c1cf86cd1941) (ReplayFast.packedGroup 6 0x1a342d043358d1e0cd2222c07f0889112603f84488a931ad42f8429380fa0a4a145c07d05150a3603e828c851f01f4147454380fa4362148c07d0521146e35b851a8a831ad42fa451d8d6e147228fc6b70a3d146635b85188a731a342cf45358d1a169a285c68d0b4512d634685a4892b1ad42f9448f8d6a17da241c6b50bdd062e03d818a831301ec0c4418f80f6063a0acc159194910e61e2910c886b011c87e4007800e380a219c0071bf510c60038dfe885f001c70942e385c609f2216caef00bd10ae0ae813a871f161c014438b86ee0ad20adc15b02750bae063839f05bd09fe8c8875684f7010406684a0849f15a425641ef8ac607ba125c56903e108862ab85590972147a0e9c0dd095506463df8788822707041b58a7b071e1d343fc8784813b1e2c3d1409790121cc2046ca7b04f24452008c0970022469c003808d1c0e3cfc749826b04e201647878ef303ee09243a887bf0e26027488488551c7a064c053c071017a0a7401b8086813b004404b808d000e381c1358f0f04e23bcc0fb8f55234e3a4c02c82490e9220243b186810cee0d3479f817702261af435c83b71da6031c1cf8b5705be09e414a8dcb1e4d02360bb8113234e01ec35e866f0d6e1a0433b86bb00ee074c1358271069a0274053910901aa05bc42a8191057a064c0d180171b960cd40378221011a2d44125839d04fe01dc35b81c5049e454c2188a44849f19fc33786bb0b42032c05e8e411c8e38a40bd8a470b1e38ea125c1f309e60d9a046c6bb0d7a0af404e86810cee0d3403b86b71e0e398471a8eeb1e4200ec14d81f7049229143a8842d0f7e1c4c0464221813a3a147468e9d1d02387c7268b5103ee02f401a80870e221c3c3fc880b0e8a1d343b28223049616fc17040a7a34e02740e98177014e10ac7858ecd1e6e3d7c77781b9018e450c0fb807702ee044c01280e301e2398c01d822122c6092c2178264844301dc2d485ab1ec211f487282211eb1029e35c86bd076e469c3408677069a01dc0bb811316ea10c421991a7013a093c03d86b70322038c07880a71d863afc72981f700760924132c01310321d42053c6b700f606440788855032607148d3809d04ca031c1cf80a722a61c5c14a88091b961cec0ec81471cae0a5c72e4265813a3c1c7308eeb03ee2ac40c1424fa34e39f47468e810376031c1cf9153052a0a5c6e58e8883a7001c6ff81d300ee21540d181932212469c00386b71bf637948bb8ddd1bc201640e28035049e021c387880b0e321f8c0538e0b08ce439c707424f800e0a5414c8dcb1bed074e8d380071bf61ba46f28ded038a0e7c8ff8de101ca051c00391a71bca016403b86b710aa064c0ec873d0e7e1fe43f287290e3a04bc05384cd08be119c2ad8e0e830703940a3812c812f099c04b4161804a0fba04bc011234e001c3408677069a025c0c1817702260ecc1398b75000e05847034097800e060c0088273012d058621682eb16dd027602c805b1d09025e0bb811300f6001c35a8df51c0e37b40dd80971c2e176c6fb82bf15b60a4a04bc07700b6001c35a82c50e82382c3938461014e1c6c3fc874d012e093c0fa81fd052637da04bc2c50d6a16a4041c47d0c7500460038011010609ac6f440838022001c04b801104d609ec1b58265010600445e581d3013a098c0038dfb0d7a1adc35d8df1056a058204ec0070a8643e404e41d3800e37ec70386b70d721aec70b873721ce19740e9427b80222f2c003826b1bed099613380108137009c1f7408381060044003809784d637fa041c6b90d7a020c1db80111796001c35d86b5012e381c79f8ed31e4e12d41cf836b008203345ff8bfb0a72026c7bc860b0cb22ff204dc04117961af435d847f2532026c13282b484d304d4080409b81b2461204bc01101061ae435e83b704d62f2c00386b70d6a37dc6fd877b1bd9020e0088007013600440038097010600441348bcb000e1adc35a8e171bee176c1b5923c8107020c008409b84d237fa04bc2691c0d02568f68280810711f48ec40118d6e1ae435d808300223ab47588eab00ee025c04a90e71d661184065809b1d7619743218ebb1d4a016c0038de90cfe19dc1388ea30b7a3ae40fb85ab1b9e458c1c591ca81371adc4734095812e0044758807701063ab475a80951d761b3404d8ebb1d56001c6f4866f0cfe1ae435d816f04e205ec75186591d72168475786410b1e371204dcebb0d9a3ac475581130d721aec32e8eb31e4a190c2168d4a812b3ab404a84391d4a3aac2398eb52332026c0038de90cde19fc35d816f04e205ec7518eb90b423abc2c7827b086a02f471080410a8110d60fb805b0d6a458c8a885a9052e10d431d427b9d5611cc35e86bb0d6a18f413d863705ba0b6c16582b514dd10e67528eab1d6a4664756809b000e37a402d839d04e23a8c2a487ef1c41025675a91991d5a026c752805b1d56001c6f48eb30196120c38b88090f4e02540b78eb90c8a10e221ac2cb1d4d0256756809b1d56016c75a84830e2e20243b180cb073a0254172409780223a9402d8eb100ee020c7568eab02261af435c86b5076e3a840dd839f018e025c21a92471d7601f423480a70e2e20243b19153232a0a543049287052110d67568ea502261a0433b848f086210d477b448f818e06ec03b848f0c7a025413d8eb2891f031c0dd805b229d)) (q (ReplayFast.packedGroup 6 0x65e03e8e751d1a065c0cd90289d1b39d403c807d1fbe06548024e8983d206c245fc8bf0a5222da742c2790bc120ee740883b0a62237a740c37900f2007400a807b06c60d7409181b29cfb1bec3234e798c020ae23c0c71b0f0139d603c807d00f6400c833819d204939ae2b985cb0b25399e00e81650275395e72b902b0336401a731c07f00f6398625c851e9cbb01e403d81e30361396e03c807b0361395e0ca81971fc50846414812c841f083c10886889ca701d42234e4f8ac61562726c0e91bc13926092844a9c8f01dc233873c9c8707248d24e3d809238f2720c44d08b2405a71ec0d1054e461271dc6990da138de23e84049c6b0afc1528e3184060a2a022c04500dd33b62e785cb19d9339e2e285c90b82339a6d4c5231b5138b640787fa9c5315cc86b4e25a1aa1ab2710c52f1a99387e2b985969c2f11442268fe49a4314bc6904e138c921bec4014e0f8ae215dc5e84e0b8886123a703c0dd019e3fa2701c6431bff176c3d14dfb805a11440444df7809e048a6fac5b904bd2b0e56180868c3b176c30e4df180fa0b2405a4ded81ca03a47eb4de981fa45026f2c3bd009a461430183ee9bc301649584ddd80a600a26e5c0d502e201ba6d5c0ad015618da13fc2df04fe26426d3c1f9052e09f26d1c64305c9368626b847b080932c623a8cb09b3f0b241c94d99860a1e426cbc2790c1642723e2c5710b251c3e38787c4824b12e428d4121824a005c0904cdd8c161b42154c2cb055132d62fc86ca99630f142004cad8b221d1c3ee4cab8dae1b2a1f8c5ff0cc10f9e1f3801b07e132960268ca1877e0fa264bc727064931761c38372854301c403a82a098b708fc19a4c3f8dba0c0432c4c318db61b2a5fbc6830aae14e402983c107d12fce3bf830502f12f6630585e2979715ec2414bc98afa14e25e1c57f0afa00a25bac8d70ad92d4e44083a291af079c05a42a185b20a82460c8c10a5e235a5a8c6710a912bbe2bd855695b70c2c1ba4acb80ee01d45584ac18e461f7255cc7230d5d2ace23884a501692ac62b985e495070b241cd4a8180ee11a439e4a7b877a105c1ff4a6f81a6155602684a089c315540df84e08aab155482281c720d915560e281c10392411a270c1c30382415a0c5c47b09c2062c28981e70aa91cae06e872a948f00cc061840f00c528662c084828aa7154c25c85188317144c0c542058d120814014857d0489276e1cf81bb0859275e25c854f0a31272e07881a303111f861de84e50fc11f9e2fd87e68f470a5c0fc87a2934b01348c2499d80e6016c0e08aca8673137c20d813f06721f524c6c4710ab125f60188062871f16241c749478b6616dc34448f385860c1a19cc339068623b61e483c70d11025603a836b0129239e15582fc91c705cc0f948ad809a0ed61e183e887630ed41d886ca913b11bc200489b8836101243bc2ab049121a623d840690ab118c39e484d80924612417c56503e52066016840d08b20184561808890231c2c3758496901b15ec29c480b83fa01d48654809a37e092232ad1690b49194e32a86530d9520062b885968fff034402582ad230905fe1b581c102fd1fe61bf860105751e160fc827d0f0a088a3fbc6390c6e1fd62c085408fe7189405a47f1827a00941ff47ef8b56190430d47e985a243fa3f3c57b0a811f9654d824c8fc745bc0ed47e188f60ffa3efc52b03b51f66185836e8faf116404447d588de0ffa3e9c46f09511f4628f855a856302ac1cb42af85620abc36547cb8b56190488b82fc8f931cf493447c3804609123e0c4db02811efe1de84068f7b13342d484068f77081412247b980c60aac2d247b78e0a018a3d8c47d21d11eb6347868b06cd1e962fe82b4856f0b4400742b3856e1b2415947a3a3e209f23d0c7a709211e7e06791848f3b0b4405a479b873a0e4a1f6c3bd07d91e5e06984aa8f2b01d414b81f905c51e2e39883a287870f0c1e086888f13070c39e478785a20e623c2c73f0eb11dee027877a8f070374254477d817a00dc0fb829d04921d2c8c091eb0ec6021c16f8193073a44122d1c14b0b451dee19981228ef3137c1ff408d80b602323b5c05b22c51d9602d88ec8ebf06e48ab47578dbe44a2089c05b02251d4606292968a9b11ac2a641838372060a3a6c1b924911d260dc91f280c7015c031405f80ae017a032c05700c9018602b806082ff01cc0bf424980b60922045c071011509f603a827c830301cc0c0418580e60612043c071010d10de03b8436849b016c126413380b204ca097c059025d04c602c8130825b0164096408980e20222140c075050110ee03b843a8e8f20043e44745901a1e923a1c80d0ebd17be3fc85ee8e831fe43ea473f8ff21d1239ec8092471169e40485a68e6f20243f0473390121e7a398c7970f291ca63cb87828e4f1e5c3bc471f8f861ec238ec7c30f391c6e3f887de8e331fc43e947178fe21f2a2f9c8110be51c3e40887d08de71e2c3f446f18f161f62377c78b0f811bae3c587ac8dd31efc3f346e78f7e1f5a371c7bf0e8d19de3f287ba8cd71f9439f45dd901617722fbc80b0f3517d640587428be71fd433540138de6004a2f8c6ef002517be37580128bbb1b9c00945a78dc6004a216c0c100ae10b22d2c05b14f5168e0748059134912be03e84ae8b4301f489342a980fa0aa22cfc0dd21ed110e03f84428aaf) (q (ReplayFast.packedGroup 6 0x2be2893c6971929445e23684790cb944562368444a2230bdc330510d878a11d42224e3b8c2638ea3c5c78b1035442611a82b4a20f05e45b15105a0561aba87fd1350d6143f62e585cf161533d617b865a9573172c2e68cf48eff1dfc3498ab8a1f3009400d8122a1ef072c1d150f38d161b643654bc5978a1aba876c2f7057943a606e81b0841b08343ec47b5870e1d543da87d88f9b1c7c3e650e782f244d43aa50e5879a0efc29c4f798d2a3de464b50678b8a400e83390031029438e2e28e98a1b744b436850d98ba21aaa86ac60f0b8a433a865c0dd0959427645086b0a10b172c324506d8ffa1ac2834c7db0fd6191a833c6990c1e1b3a82bd0571b05419613882730579415e3078d7aa08f182c3098d7c921f0444087890ea08b182c3098b4aa0573bf43fe5029897a1a22813c3831e1d4096088810f11fd408e06587c899571a2c655501f8db615b280bc2f9057940463048d809c5b38b435750098c16172c42750078c16433a802c71b102e1b42801c7230ea940063078e3a9fff08d429a4ffd8ffa1aaa7fcc209058e0a4a792c41904e93126621861318911ede16586368eb303143db407180e21d6219cc165067102560e0809485c701d41714e9f8b823a7a747c6991e4939d67478e749b47032c6d14e4380b6390a045c03701150aa636482a89d73070c75c4ced8b8233b23ebc0bf0fad3fc61618f189cdb1b6c7364819817e20627cdc0c7232915360e4854c9e7700d479d4df5859e37d20c1c05903052f2e2fd8bca91130dec4444543858e150a7c6c07300ea2b6a7c4c47f1f0f0b2c05a4f8388f6135c53d4f7f85aa0eda7bdc85b0a5e21827bccac10d5d3dde2bd85fb0aad3dce0a6802f13b53dc614b82ea9edf11e416585ed0c6927b629189ec9b73172c2e28c4a93db14c429789ec92db1a7434b869b1ba125864b685230a5e25824b6c96d0a4e240a677c5cd0b8e17446dc4ce78b7e17342e58cee99c733a46738ce29eb300b47ac451381fe144a7b2c68907863d7e2c28028909f1a4c42786ce9eb70ef43ea44af841212ba7acc0b91586017a28bc0ff0a2e45027aac03f0816163c1f04f0b81ee47e2319c37f0db63c2a318c631016618ca74fc6950ae23a7c3564f4f8a36112a37fc6ff0d9d3d2e4c8875d1ca53d1e33d868706993d0e2848180901307dc7a188090e213d0e14e80869e7f0b641d347e3837203043f145678ace1b2a79dc19d0176022279bc16d02451f8e0a587e300bd022e14e808a9e6717fc72b4f2d90061ac2795c17d09953c9e0fb82489e4b183c2d647b38f661c9c1944f2381861cf46f087010006017a790c1fd0ed53c7610d83291e2b20942cc4f13838a2122787ce2d0ea93c2e30086ca9e0f3f2c22a8f9a9e071f8c9004f018af2155a38ec71d10093bf689983289df315cc74f86b09def1a4c3674ef383ee1daa777c387227939360df8e4c9dd744cc1924ee78ae2164240fc81f0d613b8e30186ca9dbf481c1704edd85fa2a6c0994ed986c2048a76bc3a11da71cc440d4ed1a2660c9a766c14b029a407a0b1c4df02c604f2765c1f705f91ede24880cd8f6e1ea2020c041019a01ba763c47d08013b0e2c0848e9d7f02b4055863a9d770efc2214759806e07e414d85ef0eb209f2289c51322813ae628781849d6b06fc07481329d6701640e384469d630f343444eaf8a2a43ba32fc05107dd196e32d86c10cbd138e07d84e302853ab60e28132823b047430d4eab98563a9e2978c1a9d4b11e42f483cd08893a8e75085250a463422750cd5f1a3f14bc68f49af82ee10a428e4925924a26bc483810f140526be084811112dd249649289af02162c9a74fc7fd0f8e164274ec5730aee34c274cc6950d553a5e35286889d131b7c8884e8187b639e62b985909cd712e465885189ccf0f642e7859082d31ad40b482d10c65213636481b1109a06ba154c57b0fce0aa42414e578af214e2650c5570a72014c6504cad8ae632b42ef4c978c1215dc2ef48e987c60f940144161802e05823fac07f00fa1fd2473c2d50c911d1e3a387ec917f325c3e7488980f201f4301823f0575220e11882b290fb239c031483f91d214a446f4839907e20e2439c48b0c8d21ae03f807b0a39219e4338ffd089a3fe2433c45108aa417241bc5310a6622da418c8370a5e20c2432c52f117d215e2ff86ca907f14a441b483b8c0e1b42415c6230cb1207e3fe8377a26605e2042c36510760214435883f05e6207c1bb807900fa0ae415985fd0c06222410a835d10561abc3fe87c7226648544338e6b10c920ae331885710fa48542e588278b26209638b8774903f0ddc03c807d05f639e240ec07900f606ca042c08510d5065e1bc807900f63a22042ce81010904763748446810b0d741b1801d002a04740cb83b3075620ac0428279052a01fc03c801500fa007c42b881f110604243f38e97048a21f41b5821b1ce9021600e8015023a01e403e8857103e04247ef808510e5065e415801d06c600541ae811d052a399c03f807900fa007c03d819704f2395c74b8e991fe23ffc0a38827103a1f9c12288250436400272bc36306ba007400a811d032e02bc03c836b0736395a74cc29905360674834826d20c93a5e03c807b1fae0a6414d902704da408a749d01b05364232747c29b052e4042746c7fd2266485273ad009053242120cdc5730b25) (ReplayFast.packedGroup 6 0xdba974d2bd1d7e1962973c383219d4b9602985388faf00e43eb52e384060a42970c0f702754b7e2ff857b19424b12459c8b303614b761df8028889311242be83bf09692bbe2ff8aeea5b7039409752d985a20e6a956d2ad00210f2e1e584428a1b229490c850d06e14b5e168863aa5ab0e1c1d152c58af617fc5e5854104064b12969c44117953116260818715fa48bc28f4afb988a2bea57ec5190a3611140c3820695f71ac437f87fd15f644cc90a8afca3a7445c8e952bd8cc24af432c52d184f24a42967c6a325761a2207ac0f517014b362ff8291258a2f2a965cc91070e30b2964c0fb0d114b1e3529028a58b1504313828aa587155c342857d0afe0cd4960c11700514afe18b831900514aee18d92baa57b11cc25452bb863a00a2238c47109514ad631d865aa5671b6c6188659227e0042866c69321994ac62ac847f08e2196a37fc6930dfd3c8e02d8f22a54f2ad40084c45909e3c3c1c392a70a563112624cb7d0c262dea57ecbfb0c262fe257dcafd15f531166248c44a54f4a9c60c52af8d4a12f418e8688a55745040d952a5985e48545984b5d870e2d72950c0f50da1253e4a7894ca53f0e1c1b7529d821e321294dc1f7133903d61c38b6a81e703cc07a868897771a4c5dd5299815a07ca94bc17303694a560f080b4a52745040d65291a42a0e1c106528f9d1a1d5204ac1fd01294a361c39000a513130428d4d918d2a3642943c5fd0d6a3a22413c21b104d4a163e38e78929f148c4a75283803a49a293fc6a10b793c5678a832496072c0c2928afe9ccf15cc7334d958d261a5c6ca527d8d262fa293dc5c10b962d2a93cc0d31349179621485e4873302ac1cc4b0d96aa173458652778ae6177a93ac5c31b9949be90886aa9eff401c91c83831efd49b6291852f172149ae24f865a99e7086c679509d8436387e84e86671c3d498e35185bc96570f749314b1b963614bc59551aba33e46aa934c01502462072933c6090b593576563821b16a935262978d489a3b34742978d5ca373468c8dc4d63a346358a5ddc69b1775499676986d0a35f02b42ad4d219a42148c8d74d219a4235828a5c5372295498e1ed8cc6a4c32e942978b929ecb14a42958b8c9ebf1a8434485838b063d7a0c6c18d09a13cb63508f649c5b1a4c7164e1f9e5a164a45fc8bf1c3d4976114823700513596294852b1a1934966928d649a0714a468152598e2a1242796c7171e59495e18184a30cb549568f780b4a4a70f741ed8cc49a4b14bc692525191ca19dc2a34ed785b23b5a926c177035d1f0e02787c2a00b4014925c5730bc149266cc8326a48f0c1c13a4d038a56340a922c8ed080d490630286caa47f06bc0d8923d8092048a866d0cd0d5d48ee11c850aa473182c8f242438236090c19a52378f3e48d602681b2a46723a429c523185b219226b7c3e50a1534be6978d6e9a5714bc6954d6d821e0ca2592c5290a562c4258acb250a5e2c52696cd2d0a5214ac6854d2d9ada14bc696522f88ee1112916c6930c161bfa914c52b1a0d169e30582d923c90f862d3879907c1489e2bc850aa44b17fc78052238c0e14dc77b52218bfe14d23cfc1af0f3e06ca90fc60b0c8d487600c802707d1345e02382749a03345c6804ccd997614ac666521b847614d25dfc5230a522efa908c6930d2a2f7a907c57f045612d2906c5770c121782904c52b16392cd69048b34a417182c42752098a5614845894e5b815207cc72d5205835e06cc06781f2a3ff0b641d051f98476142a8f9c3bf088947c63058ef6a393472422251ef83ca0eda8f6c6a304b215e42de51e98bfe32aa8f3ced70da139f6401848b0ba239f28f2ce130ea9478e30785c50c8d47862de91d988fa0ffa8ebc3cd0a713bae10d85cb19e71a4c7754ce599e6172c2e88ce499e736f42e78cf2a1ff43fc1944eeb8eaa435c3fe86671dd547563038658966b2c542928b34a3a315fc1158556a39b1a4c34a8d409437209470f4827904e0ca24fcd1cd13f214ac50d51cd8a6614b469651cb88da11e432d51c98bfe43928e3cba30a422e928e1c52513d5355e5c68525174528066ab85210a4e28026abcd570a5a27fa37cc6f90d59470664291bd8a4a31ba8ddc60705aa19726adcd5b0a4a34128dccd630a4a34328dbcd590a4a340a8d9ce251cf146be2928d0a9a0346bc29285211a0146be67f852b1aad46ae5918525162128562988a149a33148c2978d18a353043c88251a78a4614bc68e4a158a4614a450a519f8a46467a8d1c5230a5e348a8d0c6130d321b3a8cfc52f1625345e291852f0a52345a697c52f1a5d24b6085892ca33b14cc543519b962214cc4d651998a5e27e28cbc52f1529465629789f4a32314c44d049ab8a5e14c44d5518d8a5e2b428c5c52f162d46262978b18a30714bc59049bf8a5226fa8bec21b22f315c434a920aa2ef0c0c3304825904a0ca25f1cbe30cc137566ea86609203043c48051298d5e1ff43e391331c3e132419448cb8606232a57ed12915f93a062e78e80a2eb14cc68149f18a5e27c28b9c3011cd945b616a865a9d630f2c758516384360ca28aec5770c26177a8abc2670cb1453e24f8656a297072c80f49ef93de45144f5852b1401451629685331a0127be29785290a6227ba89eca0b0a66342a89bcc6f0a66274a89ac46b22a144b617b82b4a2570bdc88451298c26)))) (q (q (ReplayFast.packedGroup 6 0x2a3237ec4b3021e132c37e90c6a65f4cbc9988a9514ee174454993378b9e2a3c2e48a910c9f193c799533588c2124a997c4e9265d4cce0878a86a6630d6c51f532f951a4cb62948a86a65709b432d532986a228fa993c6950c261b3a992c6830a36147c1e6922ea64711dc221474789160f6432387470b214c76227864aa4ef182c8d99277089a191a98bc259262b1a8c989c5810b79445e88b862509054c2e2208518a60f07248a9c0cb08c6454a93cc5730e2e1c6c93c8592a0d341a42ef52fd80a6472a927c057249d1db606582e109261bac3b652fb889a3d52974c07d058e02d23f0c4150fc140760a6814b20394af62bd8548a53b4a743c752b58186018a958c69722754a9e1c18e2ca53b22948b752978d5213f28b7c30b06e1076606081d922de01827d8c149028e3ec2949c30b0be549e6925821504ee0ad2924c6010dba0bec32c5217841e0a4a132c1f704ca3c9a8fcc14723f1459e2fc930684870df412151458dbe459a50ac5312289280650a8a00a41f180c7ff408b817a022a117c603045d202605c8808a30f01648c34f0381823c0a8fcc1b925b54726206803300c1405e3a7870700be001417e4e4d80e6393217cc62308890ba617c82e901693e96021806e9e6f14e48e888e89e5b2eac2978b989d4b0dec3654dd580a20fa25a9cb530d593336084913895fb492496a4afb9baa195a577c31d063615e41f988e923f24aea4d2c091202d078634685ff03c20df411c855706ba0d7c33f86851862090c72d92c2929f0e1c8f3492f80f601fc28f48bd84c60d32110c07b00fe088443548b385de18ac32d48ad85de189c32d41e18bfe1a340f0837f046a0bdc29a8557057a19fc342867911591ae62bc86a304b24782353d30b18e614bc642457d8a4614bc45e44d98a6a155c2be83e8876b0e1c5714255829a051c7d2420584a2084a0f0c5ff0d1a2fdc96f81e1241e486c79985350a7219fc34286790afa1a9c1da84d90db61964330849d0c764b5c0578255069a08141ac813909fd136696f85ff03c2486c79986a7125e1a3429a85390cfe22cc97486c309b21ae498f80ab256924be8c291b51ce913662ff81e11e661a9c96f868d17ee483c90d85350a7215f41ac83b58cfe22cc33c8685042a0ed436d86590cc2181c24e863b015e081462284d891670de436e8c3125d11a9e2ff81e104da14d21dacd01188a2bf498b82070ab1078689081e100a23cda0f0c3b503c21b6c2ff86610ad20ed496f81e10db617fc330927922421a9a35ec37903d206d2353c1ad228215848e444d9a372348489890cd0ffa4bec1c3926d16b50ed6890892f263607841808303134a22cc35e86a705de17fc5fb868d04da099c2ab86850cf20ed400a894f09b2235c0d385510a35253e16a929303960e5c1a68127237234848988805100e1cbc39883a7129e4bf4985929d029d24be1ac86a691671b6c2ff868d0d9619fc65092a68d4f09b43534783870e24ba353c303134a0bbc18081e1224217fc34685570cfe1a1433c83b5002a01441b381e3035a450426cc0b5093a154480f41e1a2424b7c2ff868d03c2193c26c88b325d21b0c57780ad1d7e196c93c87830d4e06d40d88215020645048e485371a5e34b4666869315f644142e492bc95df17fc0f0864f09b24b7c97486c30d1a22cc4d286a706b21ae60f9931e8d4f17fc32792e90d861ae434688b30aae1a1433c83b5008e014413a81b506b2095495a44d983c2193c18192df134a1362327c5ff0b3b3c0411d921689b309b41778303060244842ff8bf70d1a155c33f86850cf20ed400a805106b21364327863b1d4a4c5428c931c89b302d498e929921024c8a0f0d1210bfe2fdc346929711660e540f0823b0b3a08ac1f48ca1063e0084577801109b23cb495891c91a0113662ff929703c216746508aef17ee1a34459839500224484115831f0d121a9c68084d923914af65928b3e83c31a342ff88b31e02155c33f86850cf215fc2bd83b525d2013402380510d8609d40da836704be078405982cf262522ce1bc86dd257a19840f280d311654a5e13692968aa7154c05a5297a5be0c0c4d2830105de17fc5fb868d1e02155c33f86850cf20ed402892971d4a193c98a85191a014a5e1b38d0126461b0c94b4ccd999a14a42978cbca6474c5432b851908da12a26b6d1331ad908be2bf822f0aad4c86311862b05254c7e0da81b101e237da95ad2990f064ad298ed29925254c6e0288122a6330c748a053179cc63114014531588e2195c23f863aa62712a432d4d918afe4032134c11504d125b64b68d90a5bb0df40da81b1022e4b7286dc38721b64852988c27918b94c3e2978b30a61b09e414f41258a9e0492985c5232379474e8e98010a613296461bc52f14ad14862908c370a4a304a290c5210a563042983c6230a914c1614b87d8a0531a8481452dd80f600a284bc54325ed2bbe9628aeea1031b0c0da500d8bfe155a73acebf0cb5359673a9097201a0a748404d2f9aca34ba8e5c07f25b947262ff8bf70a32472c8e452ff8d6e4bfa981c38714754c061c38370a5ff4aec74b52fd95ea148c57b52fba2662d5c90a8acea5f314a42958c6ea5ef49fc21c5289830e4a2297ac2bf051d3a5e25c8e96a5e749fc1ff48b391661b2a978c2bf058a1522977cca117954b7e96f8aeea5db0afc14552eb84f2) (q (ReplayFast.packedGroup 6 0x1bcc30d85d9221921f632085ab014a11d41e290ef1db23f8c43e8df11fbe47743a986f30c3617642224ed9839207047f585151fad1eae37487aa90fb0f1423a81191c36386443e8fd7036e06fc0e18fd91faa3fac2728511265e057409e8141002e4b3c2c0932490fb14547f581c7037a3f547ec80f7031202ac08c92951e1516ce7f485a90e56386c70c916108ca118c7f78feb0b3e3f643a48fd509ca16cc21c472b8002002c43e459f8b5211ec2dc8fdd1fda04642cf872b016a3fa406a8f8f082239847f38ed926c1398603b846122c116ce1f983f7023216cc2d48e61049a4604380806700c60514015813d01f64b3a76cc3f708f6393a2cfc5b91fba16a4165862f0c563f7c03a81fd0ed63b642cf8fe908c24d847f34ed988f60fdc2ac85651fd211848868fe69cc3050c27180f9128d32866508fd9085603dc7eb81c122b23f8a650c1b71fae05949704b6597e645ba097c2eb073e06ec0974b6186fe02440da4a1599120e1c6124a0196f20e1c5b1483190622dea26ec4dd09aa1a224daca3d260629423c1c783127903d607a8bea936339fc14d8e1c9333030487d493192620a6c14b8ff692633fcc14c904e925b218c4bb491189ce1a2247ec8fd1222268c0878998922304240858a3091fb245c47e81111221242670b903c91bf237c82084551fd1237e22c844d1fcd033606280cd116d23460a58130919b031c3d143ef80a60fba45cc04d0d1a4e1a45bc44d2669026e3468019013513e627c82ba8e2b1c5424948998d3e224e311931290cb2424502810f13611e0e3c1893090c7243c49689b490bb0e1c5b0483f8a5e2e1241bccd90a5e3322418c38716c913c665083e6823f14c42998d04823313c408f883106fa046440e44f180fe01ec41f81030afa3984431885d09e24ac441b852f1199218e44c852f11252176431852f10b920fe41f88b910ca234429588b69173047c0f18830907f01e403d88b8823f20fc08f48cf8472489208fc07900f6047c45cc1ad106120de44992b1117120c641b88308ff301e403e87f889f3005400f84f8907f20fc2bec57d119e149445b483f815220fc03d807f03de147241fc86b0ac6007405481f306f249a41a78084823f01e4010801d002a007c08f92dd024520e603c8021002a007c96e44f985ee0912278c8df09e220fa110c6b701620882278c4f911be02a441c801506ca02c401083ff09e207cc03c807b035a007476c483989f202c401083ff11be01fc03d8e61140113e61b2836109f2237c0548079003a005403d81f3024606b450a8838a0670a6c14c903291bf02c401088df09d613cc1ff48df919214bc46f4fb585ee19627cac5fd0fe93b0e03f807d1d853e4e03c807d0462099c15947f78fee125257ec30b15f93e467c98fb51f220a5c7ca4fb585320a6c7da53a38de21d4a990c2971fc13ee67ed858f1fc93ece1aa80849f273e4c7d9829d1f710c7e0138025063d121e12c82f70c0209d41ac8041057a0acc36186610cb2036424393209957180465553a18312147a9cfc5cf269d0ba61bf82e8a73b1adc61d539b80fa01fc3f3539985760344250539786f608c415a47478b9a1d1a932c38724ca4b529cac3dd1cf14da6345868f16aa4da46c4537d881a4df29c9c6bf0d8a198293dd27b168617145a25391818a030c7a0538fa54616f292ac66706490ba6174925488db11b4255538d81960b7a3becf491df639143be8f16a7170f9c7b553898a66257a9c3c3bf07dd4df67b5805326f94e162308758a70747ac04452358d1a1b1c1df8ebb07de145491a538181b60af29bfc0c523910fb602383eca6fb1a341f6537b87ce38029bccccf0b9633529bbc68d0d164dca915c6c70d7e48aa9bac5c5130526ce505810f13654dce6bb8d890b7e35fa9b8c52b1a094db6346936d26df17142e58d70a6db1a349b5cd750b8235f29b4c10f13254d9e3158658a6cb1a8c1a64375861609e41ba53638bfa16042a4536189ae10e211fc603047e3c029afc6a90a054d7611a86030aad4d6e2ff8656a6b309d40368366a6af11fc23b8a188b8f171c9334fa3837e06dc7d15207a40e48029aac6b70d95063634d818d0da54d4e95683bf00214d4634991b2a69f389474051678b02459a9a6c53301154d2e3118a18a6931b1c0d753478172018a9a2c2cb05254d0e23784048e270f642c846e38dc61c4a3b4c2d10c6d04be0ee866b0ed103a6074812ea68303a40c0533f86f206c299ec20f0515063e282818ea40f481c16f51f381be12aa20ac4151eb5407623691f29f3b10a428c4255a03a09547ce427f83f20a5c13f47959fc23f6c3ca8fdea6770dfc2fe90f2a67303dc09e53378086048a998c0d503e54cbe23a83c5080d4ca62d58ecb0ea61bc42ea52bd8bf64af2549c46b0c410e2e300838a951303bc09f46fd821e3b42267d331152a133c54985cb0b8a2a3c54885790dfa142c10a8a3f06b24ca237ed331152a133c54985d10dfa29da267d331152a133c99b8a76899f4cc454a932f15121a5c99c8a69218e1fec40387730e624cb454686db093e4cec16a83a7039615b429b8a870966133a99dd32d151a127c99c9331152a29a432d8607152e43341c38a56a667030c76f8062a6534cc454a932f151224549948a2f0d2e4ccc882533986aa28fa37eca87079e4cbc5449329145e1bf448a852909ea) (ReplayFast.packedGroup 6 0x3f8c07d80f9004a386c70c843b03d61a241cd8139069507ae04a81eb1fc5139e70c8e1b01f203ec4a3443b813a02547f180fb01f2386c70c894725ad0fae03981c30ec90d2e2c0843483d70d2c1cd409d8b763f740f5809d1fbe07f422f80f71fae01cc23d847d1fd63fbc0e18c4d0ed507ae9d88a92813b02547f1809d067a328204ec47501ee3f5c2dd8fdd08fa008c1498fe708be01cc02d8721013a17645e581eb0a1e11ec7f541eb88be009400b843b07763f9420b83ea812b07ac23e81eb01f603e470d8e19128e00940f58f5503d63acc07b8fd70b763f7401280f901f6244476383ad01c6008c70d8e191fd602547f38eb906d63f7c14985eb0d12139c21a40959fae3d3c02d85d90bda02547ef49119c3638647aa8feb08ce3f9c2c2c4350b0a24427aac4e508693b1e0f58eb301ee3f5c0e085bb1fba016c03980fb01f2009470d8e1911ca3d547f58ec708c23f9c2728947265d3b1e01280f901f607ac70d8e191d8d3d5670d8e1908c63b1e4a392451d8d3ace00e80b7276202d42398fe883d700740f580b7276202d4549c46f1fd107ae7f780f71fae07042dd8fdd00b601cc0f5862111ca19dc54984cd01ee3f5c2728feb0a9a141428790ef1fcd2a4e07b8fd700e607042dd8fdd00b6188422386e91d663fac5498c4d8b563fb2549c6cd152617646264eb3804a21a2310c0f901ee11ac2348feb1fce447c99741eb9fde16ec7ee805b01ee009400e85a91d6619e435086a3028231340f5845f08d611947f58fe90ab212643ea41eb8bb216a47f78fd7038201cc011844711ca1ba41d6866b0c421b347f581eb08ee4d5c24785fd051507ae0a281c101c6007405a855b0ab214142ae81eb030a3f641c381de989b03dc7eb81c10b763f7402d802318993ace2d48fef01ee3f5c0e085bb1fba016c07d80f90046386c70c86890b0231361498fdf03fa0dac62682810bb63f9c7908e49804a117c2224c4d80e6038c3ad91db075a31640c284690a0a44747f345bb867e03ec07c80231c36386412f85b58b6a16ec34445e9804a008c6fa85b90bd20c7496384348e6b007406c87348c6b0c0c31a4799899a29ea379c2671fb9161623c85e91c9114f60e48ca1067a3f8a271c1bd1899082e2d582fd0ea61bac379853c83eb161430380270046386c70c81f51faa050c27183fd0d420fdc10592f283eb16a40fa82531fb907d63cc93b103ea007c759807500ee3f7c7f382bf040611d47ed80d7016a3e3c06d8fd905fa052c8c0870124013ace23293b103ea1daa3ccc01f038e06e40e28feb1fb23f8c23d8ff08bef11942348fe924e23f9a2afc14b0372038c0018ded270e10b22a3c46523490ee60b88fd9018e11f40dc805b083e151c2d48401196236841dc83bd1fce3fac7f28e471c2e1e647aa8fec8a8f031c0dc81f705fa1d2c3a791690bee19dc97d8feb08c63acc2af8f2100ee3f7c7f385ed0872447426685050a8d4bee23e84d726c23e0c1ff8fe71fca0ee497d8feca4070b1490153b988223fb29dbc01b00dd4ec606280c927614ed620d8cb0a653104499453b3818e030c9d8cfd902e23e3a994c463249d4c8626f84fe9f7311ac23284691fd63fa47f3841b26c13b661358f8e9ca7099c7f047ef80ea3f7a2fac64105c90ade08c80b51be20b341618fdf1fba3f840fe82b705fa1d4c37987ef0bb63b647f3453d88be11ec23784750c3e3fac7f48fe708220314730853d092d174e062924e886b11f4203417184d63fb406a8fdd0ba605c421a841f1ca6372c0228fdf003600ac7ed8fb903fa3b1c2d491dd0e9617d411182732641174e21a8fef27623f947f68fdd0b5605c49d98fdb1f724ca4765840908161d4c7f486f10ad24d7c2e953b382e2035420f8044a7633fb432090faa6533f6c7dc9328a75f1f940984edd8812103c20083bd1fc9394e23e80d500fa3e1a15bc1190b560adc7f74471858e3f7c03a82c11fc20b3c7f780590166032c23286430e423164379917b0c36187c2ed86cd1fce3fac2ad85050a2a3f5c6f6836b030904767f7864308ca032c2d480b3099a0fdc2388fd500b2071475a8fdd058e3f7c72986e90c36187c2ed86cd1fce3fac08e90ee9d6b071402c8779234a1b948df93a48ef300240058edc88e30fec3bc411d87f64eb47f784cd0b5201d405584e50a9e14547ea8fd700b206fc75a8fe108e248bc7f485d90c86032c08e4eb585823f740fe82fd15363ad2811c64320454eb67f7846b2757135c7f552c9837206ec1a3cfd5068e3f8a945c0f925910aae1558062a40f4a2c2ac413b828a052c09d8fd48f370a5c3cd9206989b118c626524588363fa23d5c4990f5611947f447ab8812157424c8fe90c86125c3d5861a8693144c164839b08f6386c70c834506921a242da84d724894ea61318fdaa74f09c47ed53a5801a0bf206bc0d701694e1e0c98188a66b06ec39e459f81420294230846308ca3f9c7f58fef0b3e4cba989c2ab049937761e290de87870f0c6ee53039c363864900805f1fb600ac100803300520f0c7f25295867e3f5226dc4db267149a60189159818a018a87dc2731fc1413e14b82e09e4301d479050418c8216ac81e807500163f7c3e582fd05920a543a9828f0de6176430d503d80b61dac8a881f503fa0a542d08fde9fef16ac7f9c72b22c13b6623a86410b5637c47ef91dd0ea6))) (q (ReplayFast.packedGroup 6 0x741dc81631fa90ee60b88fd90372016c7f686452766101c20f843b088e1bd47cd8fe3208209c47f783b91fb510ee23084631fce4d847f5440780ee3f9c0b88fd90372107c21c8cb1099a16a43bc43479fc219149d9847d08ea3fbc7f38347040208247ed8dff1fbd0d1e23a8fe708f63fac23e8fef2766007412f83471db20e4e2088392868f071c0e483468727015c03b845f2046493c70b802b077a081a1b5cf832772135c7f2932f00663f9c7f682671fc2191406642bf857e4b247f093b3003a0cec7f1839f06d60cfc1a083371faa4c0c2af821086d73f8c7ef807b1fae0dac1ac8820857f052c94a415d89024ecc2d48e610b663f9a089c57b096901967c793b31fc20b047ee82c51fde16ac15f8fdf23ba1d3c33b82c31fc603047ec806502ba027e00e813d099a13947f586cd0a9a044c282839280cb03047ec93b31fc24ec47f48fd5076601940a291ac80cb4ecc7f082c11fba0b147f785ab057e3f7c8ee91810e021d3c88793b11fd2027c9d7812d099a000c0328409081e3d6c7f243eb8bfa0af21c9d1411fad04e69748fdf0e121bd4380873700ae046405a92a3059e0b347f08fef1fc64ecc3208469150217d41c4861c826f21247ee41338ac2117c26b855881f30b3c3a48fdc81ef11dc28a844281af3fa406c8e071f1e1d247ec40a184d63f7204ac3ab0725007604a8fd500b2038c012801d08be11ec23a846f08fa3fac7f38fe91fde071c03b93b10e421b9437584cd0142100c20484171fca3fb431f88b68143007423d8feb012a3f5422f81c708de3fa49d880e308ea3f9c03b86e5230e051402c87210dd6111c374847d1fde02b400b85a907ea01bc7c78fed082218fc24b853b0c3d007604a8fd5004a005c05083ff080213342d480f71fd200747c781710e6a03647ec806f0372095c0a293af1fb9007600e8fe101ee3fa401280a107fe12f42668401012a3f5407184d71fd6071c099910f01ae052c7ec8e0724bd035e9d985a9012a3f5470d8e19202e3f742da85b901fa3fbc7eb846b1c99007607b8fe9004a02841ff801d01ae037c90193ac81ef009405083ff27564ec401280a1080216a41ff84bd099a02547ea80e31c3638640e384630dca01cc3bc8fd71fba03f42da40a181f2443c383841f1f1e02847ee81371fc2105c07b8fe4826f007470d8e1901ae0b0495187af0bee04dc7f440a1883e3e3c07c910f0e0e1cb48b48409030a04e47f080a101ad04e6204813900c5061695a8139800a092207cc409012a3f540128e1b1c3203e47f183eb013e02940e381b9037e3fac7ec8fd701fa03fc0c28fdd09ae101c21d89471c0e04e221dc0d71fc2009470d8e19080e16a44a3824d1fde1d4c32186eb240d0616166818487d703e47f18409012a3f540718025003a04cc09684cd083e101c7c785a9029629ec20d8fd91fca3fa47f68ff100664ec42cf8fe11fe619147ee924f0b720cec1a5c65b110d03e620480951faa038c01281c51d5a04b426684070b52107c7c7814b14f6106c7ec8fe51fd23fb42cf80332762035c7f98fe11fba19142dc924f0cb6096444340d7812a3f5402c80e3004a035c16082c3057e3f747f18fdf038a01d407c91a527623fa420d83ff080213342d48ead1536477206bc0951faa038c00e80b50f5e035c05b80db1fd23e3c7ec814b037204b48c3910f00021c1c9dc8060830b007405a80951faa009470d8e19038e06e40df8feb1fb23f5c0c580fd0b6a135c203413788c23fbc7f385b90bd218d207dc0db1fb2052c42440f9997246fc09987bd23b903de5238fec812b038c0128e1b1c3203dc07c80fb1fae01cc04a834b026e3fbc16282d105960b3c7f08fe31fbe3f749d9836b00b606147aa8feb0b0a3f9c75c846722c9061609b84e71fdd04de04a81371fc20afc1608fdf1fba06143a583eb0b5247721f5c095026e3f841608fdd01ee3f5c1618fe3057e3f7c1b580f901660094203911f1fd63fb436685ab18ad061607b8fd7012a04dc7f082c31fc60afc7ef836b05823f740fe834b0166038c01291db22f60a040c285d90bb614142258fe6826f04dc7ee80950166009412b84df080d04de9d9834b01ee3f5c03983eb1fd611ac09b8f8f189a4ecc77993a6826f0d2c02d80f71fae01cc8d28705012a02cc09b843b0812137c3f8443b9fee3fb209bc025028a04dc033840907fd0fae1f5846508d218847f48fe70b5213943f08ddd1fca3e3c7f69313148d0fae02d93b30696025407b8fd700e6111c37a83eb1fc610ec7c781711fb23e6c3208fec88770d2c07b8fd700e60254059802509ca101c1ff85a9081245821f5c0b3015602721a5c095016602ac07b8fd7003a02940e181c11fd63f8c0f5c7e902733fbc04ec2b71fd9025600e85bb1fba02740f58fef02723f9c1a58fd91e323f8404a887d1fd9025600e809d016a0d2c7ec8e0703d63fbc78c8fe10c86119405b80951fc616ec7ee80f71fae01cc1f5903c869704e47f381eb1fde007404e80b5016e00941f5834b08d611942fb8e491fd63fa47f085d909ca1f543d5898c87d704e47f385a909be4cba1a5c0f71fae06dc2dd8fdd03d63fbc62685bb1fba03dc7eb8073003a027405a80b70ec904e604a8fe3069604e41cd434b83d63fbc2348429003a027405a80b70b763f7407b8fd701f6009420385a907d61f447f541eb812a) (q (ReplayFast.packedGroup 6 0x1d403b800100163f7c7f3809d1fb6080c97e8fe501421c048c0824904c63f72050c00f016e02347c7801d0286017c7038162813b0b54046821504ea003c7f18061013a3f6470380dd00ea3f7c16a90c31fda19142dc834a813b02347c780731fae000409c8fd5003a052c9c389da80c304e47ea8fe3038a003c05b808d1f1e007404e8fdd014201d403b80091fbe3f9c10480611fca4bf47ed811d1c0e3f640a580cc823b003c004800102723f5405680f90e02457c3cc8eac81f302347c7800f016e4ee403140cd825a20a490040618142002400081391faa071400780b7011a3e3c0668fe101be036c7f48fd9081a052c1088060819b02840398fd700ea3f7c00481391faa003c0468f8f003a03347038fd9073e4e1c45140cd801e02dc06687090dea3fb432282e1052a150a066c08d02863e3a050c1391faa071400780b7011a3e3c02b873d234a1c0439d8cb9019a02840a18fe4819b04e47ea81c5001e02347c7801d1fd2381c06f8fd91fc2168c1cf8fd7270e2662050c1391faa07140468f8f001e02dc054801d1c36386419b834101423f6c01893b9249d028610083c2813b04e47ea8fe3038a003c05b808d1f1e212409c8fd51fc6071400780b7015a02347c7814b1fb2381c04e815d14f63f9204ec08d1f1e003c09c8fd5048e3f8c0e280b7015602a400e8e1b1c32133435292731d6a0d347eb85a90d0e450426b85191cd60f142048417257600ac02a8233249e4cf43f7400f823a003c23d81f51fd5003e08e800f1faa07147f180f9037e3f5c03d81c703d63faa007c20b013a3fa407c80a11fba02347c7801d027a0514007870123021694124824d1fbe00142d4807d265e1efc05a8fe71fca0b2c0668fee801f082c04e8fe9011a3e3c00793b30286019c7f28409049f0ef41ff420b823a137c7ea81c72755047604e8fe901f2003c0508fdd011a3e3c9d9811d1fca0576019840d0286493c380800b2302092208ec24f1fbe01f404e8fe901f2003c0508fdd011a3e3c9d98057077a05748d280771fce11d46f880b51fc60b2c7f7820b0b52047439584090871082e0508fdd189a23020aec24f1fbe01f404e8fe9001e082c0ae84011be202d41ff8fe3059604720aec20b08ea3f9c03b825d080616a40ae425d811a3e3c02b800f276611d47f3847b1fd6391c3b1809d1fd211f47f7864305ca0e741278fdf099a09746e38fe284bb003c9d9808d1f1e015c07c84751fce01dc39086ef08f63fac7238763013a3fa423e8fef0c860b941ce86cd1f36152c7ec855d02e64a62127c0f9001e02847ee93b31015082e0468f8f013a3fa43828143082e3f920a1c033081a456204ec0f9001e02847ee808d1f1e4ecc02b846f013a3fb408c80b505963f7c03a8143234a3c8438285a9148e43ac7f24143813a11bc08c80b505a2050a04ec09d1fd905c60dc8fd882bb03e400780a11fba4ecc3b2409d813a3f9c03b8fef08de03e400780a11fba4ecc2d582b70eca050e7f1846f038a07240dd8fd51fd63f6427285650ab102769da85a9083602840078fef013a3f8c07c8fdd276610e42668eb509be3f5204ec46f013a03e609c8fd508be02347c78fb91fde050c7f5846308ce3fa47f3841b231e32c407c862b049e3f620a1cf8309ae3f940a181331fd1050e0468f8f014a003c0508fdd08c210347f3815d265d04e600e8165257102860508171059e3fbc007820b1fd20b347f182c71fbe4ecc0468f8f1fda104413f82571fb632c409c40a182e20b3c7f7800f04163fa43218465058e3f7c03a82cd1fc602bc9d9808d1f1e0074204827f1fb608047f680a11fd60dac2d483f704ba050c7ea81c508e102860468f8f00ae00740e493290e7a00ac3d380a084ff01d402b8031052e07e403187010e1245c437a8da71322413c16f83850c1a1cf2105c171058e3f7c1678fef001e4ecc0468f8f1fda19041318fdb0f46413c2ec85db0ece3f9c382901d148e3f9209cc201001e02347c78171016602bc00e8fe70272291c7f2805303fb0ef4014417182e23fa42378119016905c600782d51fda046405a8347011a3e3c7f6800f276600742dc847b08ea0ff47f78feb1fce0964129814302e20e4a0fac53d02e3071c7ea400f9fc2003c7f640cd8902103446f80cd0776456430487010e6610da0b1c13b1fb101964089158801f1bcc03281190b56003c7f7409f9d9600c4155406582c63fbc08c808d1f1e07d47ee817124b602d47ef8065058601d48ee8fe30e9e46fc8c086770e0207f40338145013e3f540e28fb91fe507f60468f8f081e3f947c18fb91c863faa0fac1fd02c63fbc08c92a30582046400e87af08ea0fe41fa8fe91fce082c015820704b607d2105c08d1f1e0b0408c87af1fd2104431f9159019a1c247f286e70baa162c1f341fd8de6058c7f78119011a05c492d80b51fbe01948ee91810e0202347c78edd011a3e3c03180331fca0ef420b840082e304640468f8f01661ebc7f4863f041607f47ef8e3503ee3f6a0b1c119001f0b1400740a180520ef41e28fe51fce102c45b408da1f609c40468fef0232058c7f480d908de02d47ed80a11fda19049d981711fb216ac0fb82fd0f9646fc14b87671fbe3e6c1648fe2811b04640b18fe901b211bc05a93b305aa05c47ec82cf05960b447ee8fdf1fc60e7c1388fdb0f2a023413f41638142) (ReplayFast.packedGroup 6 0x13941244195832a4b523d1c3871c591e6e6bc853114391e665008bd68f2b0e1c8b747818d0a19f43408687041e3fe49a285bc8ef31a4c5de476b97762faa25ec69909791d960eb85e48ea706e4468474f86f247ba3a6c0c300cd1cee2fc91168e6f070c7a146218046188239ac37913491cce2089268801f037c007472d8d6a4cea395d36d26ed0e2e17d838a8e4300b49a3461d8d521872379c6b527391bbe2fd880c8ddb17e49a546e58d6a11f435b911d0ed2004233bc37d258518d623286ec85f318a417c4621802e311230fc6b71d2d1876349896c8bef180c89545f58906150423e8f8681d306fc07445e9877a45222f2d2d5110244c22edc60723d916ee03a836e8b671a3442b45a386fe32aa2cfc69b070e22c476986d28b0b384c3564565820649322afd1df263d04ae98f82bc825304ac09490be8a9b1a34771454b8c023a2229ec22b0311145628a8dcd0c26374a28ac60b0c1e3722273cdd11bb218246eb44e58e9647ac9a680a6897b15dc30985ae88e3154c21f80b488ab4d14159445189fa127c27f444b8c0208d49128f77013244aa221c541090610ee165863880eb01d48fa4081810224c47fa443786b20d4409041f381b607ca203c31f11d9014602891210245100e53c852f14ed044e2fd811287f31bec3ba43c594860d6c55343c384361f1c89992550b250ee62b78663107615221c9ce8d22610dae33385e486970bc436e8060869317342e58cfc868f34d42978d74868b494c66a83d91a11076e0dc81da8683042408789d2866f1b5c7da42df86163c52163cfc508a23f0a160c86720b502060408931209a0a7482842bf91da0ffa15bcaff07ba2c02158c11b022e160a155c4f3008601bc27580ad06c243e41ff427f88b21154855425d90ca09740858111124d09764b881091651091e305924a842306c402481ae841709e490642098bc21e041b742018db6058a0fec68f257e4ab434441f596ba2dca0f5c4791d7500160028cef03d6173c2e48db683d733bc6e1858b19de49d20efc5cb219d062e300884c83132f0c28541718c0208cc87641638d6a32d20aecf3723a22f0c474921a82771b7430082fb0cc104e631387f2826f0dec95f833482670f742c841318af235ba08ec37f035d03ee2978d1a803b0074809900b052e403a07cc37b0632045c62d40e58d1e3a92070c6030969035e30392bc819b031c8a840b7a2da0e82052c5fd26c60ad430388e68147005c08b879e8143180c11a8f00813b118c0e4873c812b031c8d2408d81ca099203bc7e5030501861bc83b6803b007484c829b210d007614e82992105003e1628651060d002e8da801b222900260648854800b338c6768ce719f1000e318863908f21502000c00f0002000c703859f08c64eaa001c001011a002400780e1000a3f9c7ec81391faa3e3c00e8fdd00061c048af9181083610e465884cd0b524e943a6400588ce0012001cfd9003a3f7409c8fd5011a3e3c0a58009001e038400580b700be01dc20d80031fca43ac7ad85a9099a405c887874c803b4ea409c8fd5011a3e3c0a580091fc2002c00780b70156480438486f5003a3f7c7b8879b1fc5007638486f500123f84005800f016e434c7f78fed0c8217d47cd839d07323f8a004c001014a04e47ea800f016e02347c780df01b63fa47ec8009029604da005c001014a04e47ea800f016e02347c7800b1fba03ec000800b1fba00742318feb0902003c04680e109ae167a00ec1391faa035c007400b814a04e47ea800f016e02347c782631fb600247f48e0701be3f640a59201019a455415f87011bda1bd48af8131099a3fb40058fef0b72106c71b400b801e00247f480df1fc2381c7ec864108d63e6c7f583491fc500260468f8f08c611947f58fef0b720daa002c1331fd500060028fdd001604e47ea800f015602347c7800102963f6419d8094800304e47ea800902e2002400580051fba00041a2800f1c0e04e47ea81c71fd606fc7eb808d1f1e386c70c836b031616d2000c00f001204e47ea81bf1fae002c0028fdd000202747f080b7015602347c7801d00c23f7c3cd93a880c306240f28d9e8013000409c8fd500c2003a000c1391faa003c05b808d1f1e028c00080090422017a002c00b011a3e3c09c8fd5000a052c7ec83ab01f1001600581391faa003c05b808d1f1e04741ce80050e0e0eac3358fd90372266429681de800b003c05b808d1f1e017c05080010009047600580f98562003a050c00f02723f540dc8fd91c0e071c7f580b7011a3e3c8e48f831fc900160508fe102723f5400780b7015a02347c780570e7a46948a68f230e0246fc00284cd00ce0bf420485a90809028609c8fd5001e02dc0468f8f01b63f640dc8848813b04e47ea800f01b63f640dc8061816e02b40468f8f00ae453400180331bc21e647f2400b82723f5400780b7011a3e3c7f181c500163f8406d8fd9029604dc729800b801e02dc0468f8f00ae04e47ea8fe3038a002c8d291bf19721cf43808061015a01dc7f2809d1fba1d9412485a9001a3ab426687be813b018409c8fd51fc607140468f8f00ae003c05b800b0e7a1c0403b8fe5013a00ac0188fdb0402003c054801d03f9027603081391faa3f8c0e2808d1f1e015c00780b700161cf4380801d229a04ec7ec80f91c0d01de0468f8f00660282005c061003a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x172c334852912fd25ee297911a91b7154405a4153843e086c999410d86aa054c01f85cb0b9e043466d84f50b9625ec1a88b331b2a3544334c10f0b1b1abc88291390ffa163c3348f2a821b1634086803f06a2172c46ccb2d0a0314bc58e410d821a00fa04ac0950bc904362e5810d12a6323c25bc4b3021e1a5c86387fd02fa2baa086c5cb1682043461585e51b1504362e58b4111b623644b98d8b185602560e690c7100e1cc43fd90c90ffa44cc34b913b242a3bbc4588501021a041410c8545012a12dc2f74b41a18e1ff40be91330ff61a5c2e584b30a022bac087894895d72bac882458d82a613d401f85cf1cd5140690a858d2525054e01f85c10b96054c7528dae82a71aa40a983590a012c1e6a88b3312f6319c61a4aeb8b1e132a0a9c35906aa054a4f8d2091681054e01f85cb06a227c44b98d6b1aa22cb464790c70ffa201c61591330e62485489782150706054a4f8c9f10a522d024f8c5291b1e311c4bf869718cd00fe01f8351168a35d41ac89831b8a1a4c6338c4e807f1aa4756803f0ba213b44f8834912b61a4c1a88b0726f2319c60349f1807e13a475644d38d0616f2258c6a309621a1c1a68127824e134a4b1c53113e10d1e90a8d99116100fe01f83470b8a36ec1aa85c5194634e46dc403f807e0d1a4a8cc670a4630e244fc52f12c500fe1aa803f191200fc44f8d391849227e6bc803f92a20d5401f84d18a5e31da01fc35104b21a8c6348d392262201c39888050e5e1fec3b987fd02fa1a4c2e8889f15d630cc08786fd096639f4892910509960c241c18389007e0d3409384d102a215149274d39870e39f2634c52f1a7125461aa8950887b154428c9145087a10fc88a49518ba23ab47598c6909ea2542759ceb3130e39f41c389449d67174475686a909ea0d2473e8387180d3ab66818d248203061c0804ea58d5214ac88d4153a18e2014397869707e6096408c81d7178a0b5413a805d00d2054c95d8e97824e4d92746c387219939f689888070e62433432083a08a7714ec37f4e6b8b9633142979378897712ec7af4cc399a614bc6614e618c0e4b9a729c623187d39362978afe9c9310a44eb4e478882120a71bc2770c020dfc89649578a5e255a70dc1bd08d6075429192509c3309e48024e1784f2091a6b7c6df03d2018266bc2770771331e6638cd6923f35bc48f4cfb970a14bc5c3434999d60d2467d4e138c5a18bc05a4e0780621f8a6ffc62d08ea2862107c20f052137c62968b04997b09e492549e584f22ac24f0c9e10a6614b465e49e193ca14ac4f04ded85ce3cc26f0c0ab059e01bc13a4ddd815a07b2163c2c71e0e113422c8f9883b3052c0dc803303b133be289914499c3450499f4cdf998a14ac670431f99de337a15fc31f057d375e8bc8b089203042c48048e185fe238248fc9e30a6632ea085c1110216247a6e9c3dd12ad35be2988d6e9ba31a3c1be81629b9b0f0c3f54dc999d23352663c52f198d36fe6678cbf8a5e32fa6d9c68f062a0afa3b8c30b236613243b843378c020cda600cc010a5e300a6cfd0b92166143c8384d6f8a5e27826b0d2f101a20c1a674c52f19892cae66b8b2b19d133e6433930b005133be2958cc099db0f7463240d784ee035a673c5fd0d95339608d92c099c71b6c8a7425b84b6498a65cce7d21b104f6077813c996b4a2c09e42c7858e3e5a2e3c5770b8d32b62e5909c9957153c8dc4ca18dbe07a41cd806098cf043c89d450d8616143262fc5fd0a91051e0a581471bbd316e304923098af460438092b496bb17145ae4c4d84723dda622c44f19592dce1bf82b496bb1a543048584961b0dfc30190f2959b18243234ac189ce42ba55ec4830a820b2c99e4ab99802173c60a4aa78c1226364c6864695371b1435f865695273fe415a4a8198be1734605451199ca36fc55c8dd28797144423b83ca94ef182c6a647798d2e1de2523c6011cd9290e35b868910cf13044334a1d83c60472433c4bf00510b0643382c11ff611648304a178a663422500c4650c86125a4fdc57b1043208422149db894a19724e9c5311b1126de2fe8589050e15224d9d0c30a91040626081008f1301f47c4407380e61e224d2c07322d526866608d0507b634c24ccc0c31dbe291a4c6c44d0bbd25b68718ac1241906b608a81ac926314bc4d0492b925644f2476c43f11d924b62998d0c925714c48cc4911a0660002486cabd158e16fc55b48ed8aa2147228ac02f0182053402f44e78a2a139a120c603048208bc474478b8f164002473c67d0d0a16f2468c21524291c4e2e185710e2508161438589040922de143821290c71b0c36482f7046a3ddc32c837f0d861b2411a8fff07e208bc431448d891a1932045c08b2326473a451c6651da122061c3885690fb4a741d14865846a0bdc9108659045e3ddc1f8886394de115242bc3a311021d52120c2410a712156431892d141a042459848498a46285a1bbc3770f1d20a663385cf193120863178a1884832f0c1208534902308bc919480f959a26dc0888b5a8467089c1198028901b149c6b0480ba38627fa3f9ca0d0a5e27ea3f8c7f11366042c0848b2e8fe325d4486811112551fbe1c38acc8fcb203c3b747e19856171461347d5944e14c46c647d1a1fa2c323e5d02f1f62412a3dfc5291b651ef6342831d24651dfe3bf87948f5709ac1a644e583ee) (ReplayFast.packedGroup 6 0x25de01f83030f3604344a889770b9213a41a88b0a92ef0d445a5410d821a17442e2879b007e0c0c4a8897709d233424bbc03f0606254429784e919810c7e3018e88821b1e6c01f831f021a0c0c4a889790b921a5435787fd0ff61f6c86489ab1b16360c8ae91a10852141c4bb49ab8a5e13a4662498b92e625fe297896692f335f46e78989021e1a4c89d8c5492ef275c6af479b860600fc4a884ef0e9f1714352c79b0e9d13be18183c192fe14a4695431f8d4a1a3408c86b50af617ec7bb86ef109a4d748e8896125fa0f0455e410d89de13b4181803f12a204342e285d1063d043608685c919bd254634681190af209648f683f707f61b941fe92af06b225444b085fb12ba18da4b0c23b045600a24aec2c5244e12dc6f0495182323c048e8823b005125168ae890b8a6e3e72408c5231a3d1da62bc86a30d1a16f41fa864e8dfb180c4084343868632d2086c10d1af9193e3518769196a4d92181c03f0bfe1bf43278e6d0606127c671811902ba1b6c5f1890b09d213d41aa82d50272243e30e80250db62bec23f890f0ada18840e5893f978a1a9a487c1ed0ad9242e18183f50169241e1be8c30920b0ec42b6486595fe14cc4d4464f8d5200fc0f086fd0db617fc432803f25be00fc2ff86fd0db624145f1935b0d5207843278bf70c7611e44834905807e1bf43278904920f11fc28c891f13da17246ad49058bfe127420090eb17911bf6354835909fa00fc37e85ff0232057401289ef109a240e3108d00909b1a3435a857b255d155653785548c4b189475d45558aaa034473a47d18dba0e0c1d491d52199049e36d82f70c6618041bf86b50d6e19848e292b2812b44c440387310ffa22941c38393260a22c201fc7d1024e213404a890309d218740a9803f0fa213d40a78355024e04644828d71120e35cc2fc8e6d19c60c0c09c49078c26285486649058fa200fc36d8127120a374489887fd0fb614bc6988a8f1a66184c2bb85e104f23052482c89f0a5e2c5c6338c149207025446ac9630cd345d4501409586a2049c2e0884d0fa213d427489030c3a02546c0898b0cd22d3a04ac5c10f761704460890511aa353c4b88095184d24162e086690a5e2592481c1270b820d5464588ff8a5e31e2450c5310a5e27ca08fc11f1409213642688a10b92333c2e48cbe9143049c4268d710a5e34c2426c5cf024e170466888298a5e33023e8c7d11a4a1f4409385c10e9d1f4668181270b821e6a3ddcb190a5e2ca23cdc52926e11dce2948c248e9f349c2978d668b1b005c8c2456f8a6e1bfa286c5c91b7512c61089185267d0bc636e86070c5218ac86682f1016a0e0c3a744a38dba0464178936701690e5e2fc86230cad0be624d84a30169096e2c1825b0051049e1aa84b106a20be409388a10a521f42093c127007e1a8c12c889307f60ff422289d709620d4417c87d11606148c1cb42f9807e049c258825907f61a8c44982f90b1a0ff422289d71052148c63285cf19110be62c682f90ee600fc09384b122621ff435182590d260ff493f856f07f6224c3cd87bb070638b422289d7109a23fc2e78c030a1a332a47fcc250a1a3562426c66912a11eee12c87ba8f3700fc0938359096244c440387310d4609641fe86db07f6224c47f838307460e840e582d50cb6196422284a50c02275c4b0884d02ee1dfc3cd48ff84b2049c3ddc8e709be4d923b9c03f024e09641fe83fb0d46224c222877285f300fc2c6812709620fec30382f9219a0e1c55c852f142a173c601479b927e173c4a242f985f21dce4eb91b88dfb0d649af458d86b212c49af44b780a6345a258c3f7024d0e5e2e78b36824f049c1ac818b8d5213fa093c12706a2062c1a4c9ab2335062e01f835506920d44093849f116607441cb818a83a3460c5984127824e00fc1aa8349029e13d40e884b10d2612dc6448a6b129a086c1a09104896f14c44ec89d5096e23fa258cc930a62277a0e8c127007e0d541a483f509ea127c45986db02322dd429b81d1254e062a0e8cc9312aa325425b8ca8824f00fc1aa8349093e22cc1cb8126816f1cc405b415398d235e20a7c2f7148d049e0a98693007e09641a484f522622014397818b024e12c40e8814f13f912c62588669029e283a258c979120a04442c64127807e0d2427a825902a6062c89888050e5e1a4c09381d1029e280c4198835012a27220e8d3891205049e89887fb0ee61ff4349803f0d46096444984b303a21bf4184812726c9074629884b322621ff4349890b120e15cc2c69219064644a20c5c25907ea13d424f88b30db604645ba88d70a6e1bfc30388e719c6495c9b293390315054e01f83f5069213d424f88b30232054c258815580d602d20a9c4090c7a054c6aa85311425054e86388050e5e1a5c3cd87bb12ee28340e88109178a05540a991048f77243c2c644b1896235542978d14896300fc1a48119093e22cc12c83f511ae1a8c27a83f3255a0d4434b90c70ff61dcc258895d148e39b49c982750d921eec025931e92bb04641fa88ca91432c142e78b3c8fa32c042e78b26829f042466681d1029e0c2474b47bf842a22821a4c359252d04362948dae807f1aa4086803f0b9e1efc27685cb09d20d244ae8cd50d261aa433483510fa11efe1a8803f0b9627c401f85cb06b21efc4bfcd6b0a5634223dfc03f0b9625fc34987be92ff)) (q (ReplayFast.packedGroup 6 0xfc20a860115260dfc17b85590c5608540a789fd0d4b00fc3528ab90e4e201c3578695179d2ae690a8b628c574d6486182b48ab310541fb8415016e053c24d8119016a15643158257069634020b8c37f012605c22aac0a10aa92a4e20a80b7029e27ba509ca1321992a3e5498274906320c45ef4a6f967a170459f4a479a3246da4f8cc25114314bc60a411f9142047a4d7cc410b82310a487c695135d0bc608c8a6e816f02dc4f885ff05e2105408c8a47093e13d436d8ce31cda2bec75f82d508fe13a48a2890f02b929be11c8676948f02dc4f885ff082a04640ae8903804a240a05bc2f1141e27c450b8415093e291c1788a1305e200fc89890cd100e181c05b8c48948f45141808537254e35ba352c5c10d49285e01f885c8ee71a942e08772942700fc3cc85c11061283e01f8bd70b822f7a4fecb2516290bc601f82f113e72ec42978b9e85e300fc20a89f105e227cc1ae849f116613a43bc81190d5e27f4403865b0e620b545068e2d074214dc353826706952836502838716b228262978b5a940b2dc44fbc52f16dd27ce01f841513e20bc424f88b313e627da4fec6db0c0e18a437f853716e927de01f841509ea134a42ecf6524c10bc601f82f1082a04646978d0110ba433471686070a6e0d2c12b82f904ce196a42ecd2f1eca21745bb44d38d520d9a178c9f1082a046469782f107ee134a1a5d10d069527ce1808ca0925b339419a467b87e63392269c35d06c60c041bc81190cb60be41f990df04ae09d497191df05a60eac98f434b8a3219ec26941e5815602b40f2839b06951fce3f985311259249e89b85310a5e274243cc879124d27c601f89d9937626f65c68533137926ee298852f137526fe69e852f1af926be34b8bb48aab180417b88631ffe08d42aa82bc93570f5c4d0498b9c9a2c0220ac03f19f6172420a803f12f32ea44bbc52f172d25ce31480b492e32e6c29989c292cb14ac5cd47738ee6310241fc6930da1105601f883f170e105441f85d1007e2eb24aeca17141124a60908000907f24a401f883e925310542e888cf807e21ee2978b9a8c9f14c429789f6882b193c050864f244a08e443d8415007e233a493cba50a5a26f2467cad316e22d6c52080951761105632788cf0c9e105436d86a903c200fc43c44158d52193c0f0887b070200fc1ca8f330bfe24a420a8629124d24a635481e107020e5479983fd124f4d4c2d94415882a195a43dc64f1e661b7401f892706020fc480e8d57244a17fc8e88f3300a61aa408c81e110ce21ea493c6dd0c9e3ccc35481e10bfe0c041f8901d22422fdc9d089ec90f73ccc89093a090f314c44df48298ed22e9a3f0c3d71a69193e327803f174e00fc3b4c52f17291d963cc8b79126e21ec43c8ba716c61e8c3b285e51c364332327c03f0b9e33ea2c1c10f220d14ee2c185bc8a034c641a644ef86fe15321a1c04b009e06d2181c579077a478209ac33b04e904366888533142100fe181803f021a04d427781450a763ddc11c8501165a2cc42e283431651140601f853b1eee08e409a85010b8a4624277803f0a763ddc11c8145026a04348c18343807e3ddc11d86ef0af61ad4346811904b247b430383bd219a4aec1c1834326c914ee09a810d060600fc29d85c50ba2193c1a88b290ed22c02327c351026a14ec2e2864f169e0d5457c8d3915d9193e29d81350ba200fc181810d0ed2393229dc135060625e4280c3510a0113be09a803f09de3ddc11c853b06b2248a29dc4ef135614ea277c30309de193c3f085c506b225c23f0c35912e5193e277853b826a14ec2e2835906a2249a29dc30313160d4c280c13506061402277c135021a0c0c01f86a323da1da4372847d1b6613bc59685d1160113be01f8303021a1da43278303007e47b4351847d021a1b946d9813506b224a209ac10d060600fc27785c5026a14ec7bb8215105218748d48d8107261f82414c03f12ee14ee09a84ef0b8a0434181853b105236043f085c51a720d5464545e384f20dd44d785e29053187463387bd8a5e305a29dc135028a0434181803f0d521da427f4135826a13bc2e885c5021a00fc29d874f12e21ef4668474f8bf62574377453b826a13bc2e2874f1b0235ec305810d0a751ef6682852b0f7914ee2e289710ba233446a7853b0f7b13d46b3474f8ba20434181803f0ed20d644ac413589de1d3c4d5803f0bf647442e28119105205743de85230a5e14c44b28d1b026a27ca3a7c4ef0b8a193c414874f0a5e13d44b249d58a5e343a3a7c4ef0c9e1d3a414c5c50ba220a209ac135022a0402327c10d060600fc3278769a3da0964372811915de0d643b4464f8ba20d644ab44ef821a0c0c01f8d950c9e3ddc10a84ef2352362c1c98c2a935700fc4bbc6ef0bf604344aecdff14f5193e4ae83030c9e362c6c19047219a0d54647838718552576277810d060636543cd47bf8a5e352a3cdcc671d4d193e2778145021a0c0c6ca8321007e1a3408c857904b247b4372847d0c6e193c1848aef12ba2c1c3df90c689df0c0c3cd84ef12ee35f44b985c909ea33524bbc977060626ac29784f512cd26ae2e4830319d125de181852f1a79254636f90dc9233219c28c479b860600fc0508359132a24641aa8949012a254a086c03f060625443cd810d12ee13a42e885c519e22c241a78c6b1a7230224bcc3511659) (q (ReplayFast.packedGroup 6 0x1640a8464f921e1aac40187190c9e2eca1d2c76b0a5214bc5c9849f07491dae50284d3003a26f45d485770132243c35588030df61ff43ed876b175a316c52080f9174e2e3455391b28ed7243c1be80990d561ff43ed8b8d0ed62904292885d17461b6c35b85b3174e46cc22989e516b51dae0a7852b17491d962978b8e8d3b182c5d846778a5e24ca327c5730a5e34449338d0e8c4314bc4904243848619da30acc8f0a5e31f22fbc68f120d1796641852f18e103e644480f90481171e2bb86150b59169e36d89da8afb032c50045458d2e1daa23bc6750f010a4e2048292889703744174129804a188202cc0590251023602d808c84cb016c13243d3805a2022173c86308950aee0639334801306f400440a386fa028a097c0c7025d0a4e208937c850711dc91a421d8d3a171a026c3d30aea164200ec35f0039008615e82bb05ce0a4a00ec01d07ee013200ec01d06a20874026823106f627642a2833502360a0c03d801f004201e403f80b10afa147472792dc850700741a889d90a8a169c118837b066a045c08d85e507e600a4141841f07ea3cc413a45e584620dec1a889d90a8a0cd415885a70bc7084c33d45a784620dec19a82531f2619ea2a2c23106f60c5c18c832d103a0fcc20f802901260152228c8d7035d087620b804c83170f6c1ec895e809b0074050837b046201341f383510d521a3c4ec84ff03160cd408d8117043a15f415883fb0052094c109927f07fa1eda0c5c23106f61a3c3c0832d103a0fec95f809300aa09cc441404d8c020bdc5478041057900761af835d031608e41a886a90af248ec00e89d909fe3c0436483bd224237541f4804d25564d7c0bed10d13ad00760c58239244a0d4404c89f313b205f403d807d00f201fc05480af0afa14741838537003a26d4787417d8af248ec1f182391e021b242fb833502fa339210bc92f0af9062e1a8835f06ba062c10b85450d5211441d2c7790db6026435588070e6227cc50690cf0c0e3c3c32d853705aa15b40e583a51409151626684e919f602644f986930eca1d543fe87c70a8a2e349a78b988a8b026429783d91cf22eaa10bc6a909fa1aa41fb850283170d440c585a706ba026493e86ab0ffa1f6c32788070e621fec8648bad17a62f844428b7f149a2ee45b48be91df238a42e98eef042e22c42f283df07aa0c4c2a281bd05ae42fa2e9c573236613142f945a7831649f404c8bad17a60fdc67d934f17c1062e1a8818a843b1adc73184b91ebd062e1af818b0bc613b410e8cfb06ba133404c87730eaa1ff440387c70e621d942d38b670ba6292a2d3ce810b4e29023b9c09917ae2ec45f283db1df1178e1af821d26bd062e0c5821d86a20d744ec837d0d1e0264354821d00da10bc27a86e12481087620480990bc608744da8a4b200e294210ec0990ef21aac4038731043a2f945b385d396fa0a8616c88b0843b1de435587fd0fb6169c10e8b8316ae385c5bc421d8ef21aac4038731100a1cbc40186fb0ffa1d0c16c82a1218a48c491c8465127a2db44458bd7177a4c348d98f3f0742449410e821709920f540dd85d3025205423b4c387200d169e5b885a71761178e4ec84e90d521b842f1837d0d1e1adc92045e3977e471a20ac60b246108fe04c91b282fb094c0be8212831307a435e80f1267d05f697a8f248133105450b84f50312171401f8979007e105450b817d09d202642978ad112662e3c08792b116b102660c48099082a285c01f817d09d202845d08bab15a62e3452090c70a4a1ff43fd8ba3114a1f6c86489f30c1647c429b85e316b505f601f81890b8a25e408c803f082a062404c823f0af208e42fb83f724763c041ae89d9079e0f8c36483350206339412982130ef227cc13b86af0ffa200c0be87db0df61da429784cb09662e3a3b4cbab171a29045b8860b17b20b6498e4099807e06242e580990ed202da2acd2291ad106260c485588d4b21ec5d64189882a13d40c4462b92ca2f320c4c62b0132062405b464f91de2b2c475462b8132233a0c4c09903120f022acc0990781128e0c38124831302640c4803f24fa2eb404c897f013200fc3cd8adc8313128c08c84150bee090c11c837d066a045c0c483cf0206156427484148ab300fc04c927d0d5e1ff40be8559175917de3428317063223a491d4559899614bc2598d108a4f10848a24131847604c2251c09905e10e2e4f6838b0a66149c67f4423807e2f4c2e08bda883b10748ca8a06883b14c42998d06871727b440542f18c9e25720b8c60b1b7505560aa86690b9625720aac64f0b96258a05bc03f175a172c5d34099816e0e2c09d815501322a4c30082f702e2196c17886071426283a0aac0b7082a055424d862919e9055605b838b01322a4c1bf8601082a046417b823111660554547438b813202dc549837f082a180417b8231083a2a3a04cc0b715260dfc3008415007e1aa417b838b013202ac04882bd0572089c149438b85ee180405082351ffe17dc31590c30276108c13a4099816e2a4c20a814f05ee0dfc300803f0d52026409d865b0c0e0e2c315821514261a945a785c116910e2e05b82f70132196c08c88b312e5026605b8415029e00fc24d85592492128c90880990d5e0e2c3fe8215226626bc29492a50ee60e4c4fe49af935e485453744a38ab2105424d80b70c02128a2acc0b70d52) (ReplayFast.packedGroup 6 0x4dc00e80f512f225d427f90a7206e3ef44c7814907fa104421581d320b904de2fe837d066a1a0440e84ff0faa0fec0da8093026d13564ec835f06c20d74347832d139a00741ca811901ea10c415889a6841f160412988b683fb27641be858906c20d7434781fd003a1e5c4f2835d03fa00741af83610d1e0e5467d80f512ea13fc54084df0d4213544678511041e24224f2c9d906ba07f400e835f06c21a3c196811b022e0e5438780f5086213fc26a8f5e8f2f0e5407a8431109107f64ec837d06ba273440e839503f91a1e237879683fb160435a835f06c20d7434789a70d0e19f418b832b09fe0fec1fe81fd00aa023c4f282751426239a4f2c3fd07f6160412b85431bea11c4705479786fa1e5c8da81d303691e5e3cb805493bb268c297891513e5273619683610b021ad41af868f134d23ae1298274810302040a48f90891f123c9768274841f10c4107890b04f223aa467c8cf02923f024bac88b12ea429a4d5c6b5134f137427f49938d1e23bc27f498fa06e3ef40a6907692ff263c4c9860b132d25d64c283db12e923ae82981491f751f2e3e588eb1f4116261b0835f0a0509be022826f0b11256e4ac8dd312b525a64bc89e50b9226aa48bc96913461e641ed891692973a4c84d4917906203d43cc8ee7242238922c4c4a50cc105ee023817b22ee01ba2c3c5890b0d23e6318801d072a23e2387c01d015e02c4387491596b20e1c5b748fb944227344ee89a72622289a47cc0f512fd161e1c7858700fa1252478c9150a5e245a453c98f129626144cb8e1912351f8675185cb148d1c3e31b870e868b0d143f04851991e324486a8c8a8e1f01f41ca88f110a2229c47d88f901ea365a2d6c5710b5a1c3c2c9480d9b0a20346164a019402411c82b4a81a0723e7c206903694df42a42c7908e9447268c297852318e630441c38d228bcf02ac05686388b0f18c41c785eb0bce02bc2c34a13858a0c1a0fac1f517791bde00d802700fe3ac452186f6941f17b41484a0b99e233f42e08cea9403362c8088d8693cb17242e78d7093b74e6415a497f800a2b024bcc97912fe35da072c6e101c925962fc896513a7188c67149afa6d636224d1cbb116e20e1c5ad497f87ae0f6c69b497987b20f6c68547d58ad603922a6c7d510122eec66e854c92db16fc4c9488b92da222a4b9c01d125525b62e885cf130525a641885c30f3125968b385810dda188c84b495fa0ea191483c447588ea123a0b4c4e702d1161e2c38495040e18e20b8c60902e125767108d8c92af35246c4493d9b52362249ad2110d5d24ce2978d84924325a429789748fc31f846ba490f87b20f6c543490b956e1734563490995023142483cd6f08664b648fd417d866a05f46f449018a1e3f323e5c7cb029a052c81048cf919e3e9a25dc6b50b0212ea477c6b50b02137246fc5f90cc112ee81484bb00511b8e46f89092075089683e8fc90296417a053c037053a029c371822491d73ec47d348cfa0c6103482f488b932617344c2488992ae2562439c43923b2123a437c0030a9121b6165828a892b152424a807f071d218e42584aa909318142b344a1894202ac90b482f84c64782406c2791545202e40585311091202e4068a0a9013274c51147dd8f5e15b234ec0b30735153651085311b09105635b854c843b46744d1421191ae08420cad15d121646820aec795032a05e200ecf2d10ba007427689d91016217400e80990d52281440f812902ba1f7410e852f173628fc16c923913e5087604c801d10ba202c502881f025205745d08bad14821a5c16c869d0b09057640f86b70d1a180c1bf86331cba1de44f986ad10061c6437d84150a5e2e3c5cd815d01422e1410e8b96882b2e345d684151011202e414801d10ba13b4405481fa4da355a405c85d003a0264405852f171e1a5c9cf84f51709202e5c68ba10d2e46cc1ec880989ea2e1a27cc2151c3d01e6300807d00f213e415c480587b233b23eec4f503c11e6e2978a8c8f0314ac6074773a3162c9a3acc52f1461134e6f889a8882b182c43943a5a5f2321c2978c74868319dc49a4059a04a0d044a6401d9e5a276404c84d3003a01643b9926f0ffa200c3fd87db0df643241d28781082a1e6c10582d90eb11e6e52889b5200d1e063c08b68874b28f45bf8b7b074a2d5a3b9c05909a600743b9478197b62fa41c38e3a8ee7026414a926f10061bec3fd90c90ee61e042978b9b16b22e5c9468b9e8f032eb45d48b5b251a2ec23b9c86d10de2dfc3978b8280b3217402c86a90ee613a40f0477380b2134c42e8773003a02643c0852f0a461e6c3ee87231d322e5a3cdca3f172a2d645c882791c922ac23c0ca4117522e9c5ad86b104f21ff43ed924b0c262ec23b9c6db0d1e18cc17b86010d6e0e548e94415947610545b6476b821e207a3acd23917bd1cbe3059239200e47c498386468ab3156429785291a51193e7248f788b8f29ac6478c8b04162fc21d2c27912d9090e2948c7480b3016479641519112180c2ab86850485042e08589011351016635484ff13b20e943b58a0509a6007402c8099121e1aac40186fb0a5e2e6c51f8c5b172d016626983a50ed6281404c801d081203e448786ab10061bec38c87fd0c9e12cc294852f10e22e6c74e8b95172e25b4566921923660f541ef85c703fe1d642648933100e1cc4402872f224a)))) (q (q (ReplayFast.packedGroup 6 0x17e435a85f713b103b616a91d4819b11ac06640a79d7e169a007c36106ba029c00e8be706ba029c00e800f06c203d407681170c62139c7b080f90202095207cc2390d1e0dec30180f9241e4d7411783e50d0619e401084a113b5045e1ae80a7003a0d8400780ed01ea028412a813f07ee045c5dd81991dae4a82076c35d06c2029c12a835d001e08e41b080a7039a03b40a88101803a03d409f81012002206c39881d307410736007835d06c2029c00e80f50142095409f811703320b641d087930df62e74325848b171506668cb8aa2822f182c49984d481db029c1b0835d12e503962978bae814f3134007c35d06c2029c00e8be7001e0d74053801d06c2139c1ca80f50c6203940768101803a2f72076c5bf215d029e1b080a7175e14bc5ce40a793e6003c908810106ba073405385c50c1e283486740a786ba0d840078101242207344608831022e1ab478790cf0ffa201c30888a50e62029c42b83a1018e06f416a81fd04ee075462e929f10fe14240cc80ed22d507563de8c26839b0d745ed8615039a17045e941cd83aa1ab44038731039907561c38b68839b0a541af90cf0c322da445892d5110a221c49d81d5039a4542080c361001e0d74080895d01ea046c4ab90010c1e205c40d86fb0e62083c2df8c51156e0a84653420f8c922e040e9c2d9149d046e6bf852f1a7d04061b0800f06ba27cc5068101022e17042e2897b1ae9045e21185cb1cfa328a080d2110d5a1fec864810120021a92080c9bf0d5a201c39880a707420b6452440a791fe2142007c00f014e074c08c810102360c5c18c847707e60fd40148093022d04de6bb852f1a6d046e05381d302320404118837b066a0ac41f983f5083e3394129821304ea0bd492d41179bda220a080c35d001e0074053836106be04041ca870f01ea095408b8289026e0d741b0835f04e24b8c5dd8431065e1a3c27e88490236181c368881b0e6204fc195832f0d1e0fcc4a3925d21ee434209fc01d1701046e197826304da09c4199835d003a0d7c1b082d307e60fd492e845111ae4b840c387cb023624f208bc35d06c2003c080832f04da09c411b82290666029c1af868f022e007407a8137072a10c438784fd0a9a20244248813114a202c433813f0a3605dc47d8531175d04fe2b187c102361f2a08bc35d003a0d8408b410186ba0d84007801d014e0d7c1ca870f01ea074c080825304ce09ac12b83f7026e083c27e837d066a0c6409f84310d1e21242ae819307ea235c1cc811b17cd083e387867a82030d741b0800f03a61c3c0538101041e107c13a4255803a2faa107c37d066a0ac497a85e2826f25fc09b41d386ba0d840078972826f229c5dd8996822f13a44fc410186ba239c6d583f314264afc034827481cb00745ea400f814e2764007837d103a04041188335022e18bc2fe8dff06c20d7c35a80e509fa1f545b080b481cb029c080835d0bfa0d8435a84e901c9045e18c83170cfa08c42c085bd07e6099c01480930855040609b832b001e27641be881d046e1ad4053879f022e040208dc95f041e046a080c9d906fa0d841af868f026e08a4195800f103a08dc25d814104da029c1ae841b07e649740808a231a420e543f090af03a63a8a09bc0a7083e003c4ec837d103a0cd4053813707e64afa107c95f0c8a095209bc00f13b20df440e8335014e0d841af820f0c5e18b414484fd11ae04dc0da428987ee029a107c67d103a16042de825707ea105c02a8137811e02d208dcecd1f7d045e34783f3128e03fc92e40df8dc60b1c0a482c0801f27641968333001e083c7ca867b014d003e053841f13b2029c007825301bd003e053841713b20d841af868f014e0cb447784fd0aba0ccc007827506ba0fcc08b811b19ca21ac2b18838822f2a2408b82d503260cc419683330b02084c14482771c7a43d40d88177080a181c4ee8399026e123c26183a10f1e1e3445290c906e631842a286d0898732442978c7e891f344c2978d52826f1de409b44058b7a1a444ee8399026e1014247863f17cd123e5378828880b422c7df90551c0e41e209bc6af0ffa229409b43999f8241ec8468e0720b104de05b83730a5e446206fc3f31bea3b0c672400f86ba09d400780df07e63b0c09b8ce483a742b432190a2826f160412982130512491a08dc5810d6a130c87785b5128e123a08bc39911e5029e1b0835d026e23e42c489d906fa064c1b08137000a0d7c1ae832103a60104139827104d610ac08b8cfb036a079c1ca806f008e245c84690a72146425480d829d03ee243c05341178d6a1a3c196811b022e01bc05480ad071e137420241d387ce27641be85890f2e0d741b0813719f61ad4002835f0d1e1a1c2fe8567072a144427f84df0faa074a343c9d90f2e0d741b0813719f600141af868f0d0e0cac350468799f600141ca89170d0e14423cbccfb07ce0cb41b08137000a0d7c1ae868f0d430e5448b8511113a0f244d545119f82429c20690ac83fb17f49cb417d88de47ca09bc58906be0d8409b804104e209ac4ec837d03fa14440da81b3066a079c33e868500de006c0be91e08a23010c03780a91b560ac493f84fe83fb0df402081fd036a0cd440e81e71c26239a26aca771a8910ae1bd83ea83fb0cb44c941d38f961e0a09bc3e713b20df42c4835f06c20d740fe823109aa0cd41ca8cfb0632) (q (ReplayFast.packedGroup 6 0xbc41ce801d043a047c36d8397022e1bb4311858104c24bda20ec30b16d110162998404882b17e48b94405880a10542e585c113be026450f838f1449105620a841989f2087220ac52f13591016349821d042a101404c90d70ae614bc503440586be087410a91790b9626e44e0838f13850d7e10e8215066b387c1a4432d8ffa201c89988a50e62057213ec277083108761af80cd801e1fcc10e80cd13b200fc19a8349124e10743aa88070e621ff445291330d260cb44e3877113d5087606689d9007e0cd41a48927213a08742fe87f30eaa201c39887fd114a44cc13e832d8a620574607427d8eaa1fec8648693138e27ac18590e7082a131c2f940cd801e0d2413e89d9066a00fc493909d0a6614bc20e87f3139220cc41a8693070e220478790cf0df206f430580cc84fb0d244ec803f080a387c10c832d052a1764299852f04f910663039362882b1ed41c38cd684fb1fcc4e48833106a1a4c3da838711021be413e8f0f219e031c8ed846b037a3162196c32d13b1101619a892687d32bd41f2d09d14d50f8e13b929e8783173c2e0801d172e095c67d43978bf220aa0e9c5f90592074a1c7c5f91ca50df61ec8cd086f7062c4ad432d807e0cb21afc02111a90cb619683488427084c7fe433586aa2762196d09d043b08742979190810b0bfc1768085016909463548a0b0b9e143200fc019003d08862fd822084831b7c482408d8076023211cc0c909c508a64358cf8803f007c29e4221816627ea109c7c704420f0c109422196422d3c3898b0e84272afc5428713152d082e2fc8658840f1d6451741d5832e10f405a41958c16263209fd09d023b2a5c2978aa4822f127c1cb411387ba0f6466c410187ba166207dc35f06a1008601080a101e903e61bf841481eb08a40109225065a3ddc07a922704b247b46d58419142609d207acf77045200843519225065a096491391ed06060fec6d583e9142612da070d1cb1231008601080f901ea0dfc19686a901f61b8407040fb804203d407d8f7701f21fe4481824081f30cb401081012442044c14480f8820300841968289022e3ddc07cc1010a5214bc1e085591a5e03e43b48c12822f008407d83e501ea40347bb8d910d0a19e4680868d0252088411c40fb8d5200841c7850281c310546804095a37203ec8018ea2804302549078417004102567bb832d040e0a2435888030df6003c080852f0a46038408b850b023a2a2c35391b9012a467a08bc1171d55047634181010a5e1ac43fd90c910061bec3fe87db264a06540bb8c1b066a2c743bf8c7c81c30a241038f77065a040407a86b10ffa1f6c01083e503aa04a407086c90aae1a0c10b8bc281c303d47bb8207065a0a2435887fd0fb60404007822903aa04a401080e1023a4a0c2cd8425027d0756291852f1516204407d91a70416304209fc3e507c64aec474825104264bd413a411d8512003c19680f50aba3ddc103837d0c3a038408e856b06610476080852f0d621fec86488030df61ff43ed88a50c62064c1bd8117027e101430790d5251a161483f812f041631ea070c4f500431aa4010838f09fd00861038f7701ea0cb4007828906fa180c29a86030042112489084ed2636450408e856b03aa13ba010c37f0c0604a473189d7082a13b42b5842301c215fc5e180930041108e0288ca503690df6080852f0a460df475186a72372469c3b48c1086fb14bc8e686b10ff6432440186fb0ffa1f6c25c84ed032a306c1be8b1c832b04fc08b8405032a4a3463d42079eee03d419686a90bfe07848069221046e127c36d83e307ca15fc16a865715f611fc103901f251213a40e5861d127d10165488c171632025463c43818af617ec2a08625257903d6211832d080a187414483810d5a1fec86487f3124e0bc408f928d01e9108e2028289065a0e0430e86ad0ff6432449387f305e2047c2978531251a271a202c3811eee10121c0c3811eee15521c0c32d001e0a247bb838f07020484493841d05e2047c3048b5d05b218c447e9042880b27bc20e82f1023e193c1c5438193de17fc346800f065a0e2c1c082b087330054465438f86b208a21bdcea3066a3aac094923f02ee0dec1be8d8306ea2a821bec52f18ce259a1bdcb1b0f7628d42bb90451d090d868a3850086bf45042c6818886a307a41bc84b0866b1efc6c543318d1a155c33f86ca865f1124008418983d20624670432d86aa08a642e89d91eee00741bc86df03d208a414486a513e63dfc79643198a462a1a114c9d906320de4114432b9efe2c3a18cc5ff0d1a30c433f900c862f003c1a442d3890229fa163c0910126073670981cc85831b2c0da81e30dc104fe54b8c811a82316c6a3411797de295c954923082031ac43fd90c910061bec3fe87db022e040409f42b18db64d52144cf770131095e2fc89d284ab4af45e5828b01663aea121c09121d108e65e18a42846f17fc73640a3830e028a118c52b2659003e1a8800e82f705ec13a40a9815201ba117c979165508a67bb801c841f244481841fd8d46096444941d58e4a00420e9c1390a91073624a807d071e391c01440fb9ab6148c07d419988fe110a0a8c60f246104fe6c58a011d1a30aa08bc5c719190406500923114b22a749468aa481f3090c63740f5939214cc60740e58a5e308a007c361001e2e741b080e4801f003c42e835d003a) (ReplayFast.packedGroup 6 0x19fc8f4856306621a0c0d3851b103d0cc61ad80a7814e078c010892a814f17fc36d80a707660cc406d81ed034e403434185630a360aa60108d20814f029c0b185ff0d1a1b6c1d583af05620cbc2d940a7a44a08dc0b185ff03c2029c0f641638db63ddc346816304160aa221ec43d17a915360e4838c8a8b003c56e45418fe224a2101c04104050c7e346831e847f08fc58d453d89e601e229ac57914f614e2293c62112450916013801b04890d2e93d834a8a27167472b4431870e10521d2c0ab058a4e3a15dc4df23b109ee7cd82bb0ec5095613d8633091107ae0f5825482af4dfc9218430808703bc0218157074914462889375130914462e0896c8a0302fc38a8088874b003c091436f88b249643eb40f58fbe3cea072ce711cde1b2a03cc85d00f200fc0724079801e27f403c80e586b634b203cc079052a1aa429380e5213a1ff4756913311a203d21b6c2790413182c1b782090e52198c40d8cdc80f30db403c83651a5a0d540ac851086db140403c85130a4e1ff41d28d2d13de0dfc0728d2f070e22040e581d306d9149e3588d2c8a27285c696451189363ab2286c03f1e1d045640981cb03a501a6034805481cb04540728c128a1316f423e87b68a030d6c42e42018bfa0dfc15e87a501260802085c945264d0426085895913c6042458044f1813a1e82271c17303e10e061c086ee89bb1b041bf809127022d82202c68d0809135631882cf218621ba263c00f1635130e3008b72871f003c4c5434b86962d1a040c081041f0e3c10744bb8d5200fc0ac8366896f1fd4709400b97ce002c5e9404b80964032258c099219d12a62d08d6e841b08340bc44a18af21a7c417449b846a008224cc3870b82220484e90cf1e1e1be406381bd0c1e44d224ac03f19e511e6325844f0bbd11de10a8020889710e437640a9813248e200ac0150151057639887270e520572210cb0f242a30321f1c6ad0eaa1a5467843b5876a2bc2105c20b00fe17fc36d83f10cae11e4465427f8456290a105c27f0bfe082c21086ee84ff17fc10586ef0af613c2105d115203a475a101c1b5036203c499b413982b20072051c27f1c824062027c49b0271012e05183e30096013c101828b041602ac36d86dd11c642021b6c00f13f90456294878081470db48ef847700fa080c97186ef11d2014c10592c50d861b74870815501460454225931e86db080c71a836d0cb511de23b86db041511de10192e3051602ac05984a91159082e101828b1c6a4b8c313820a87c7080c00782448773199c1f183b888eb072c96a42218fce0884718443d843610f2008c3950021112610d8800857f0afc1ff444584360c2c45f443d801e2b7a218c461089a1d42217cceb02263322215d2992195109623986388847008c00b8244882b00fc867412b86fe04aa202c6b50bf625421b6c36d0bd6283c96643c18c1e37020ccc5fd088206640aa41398bf204e432b438f8002244414e903486fb160470984750169081618d820486bf0f6c588434b96aa16fc5a642fb843616b2178c71f09950b466a683dd1b190b262c589a107ba0df2113c6c90a910816113820484c3384c2de42318d26449a100c28702a9079635a8ce683b30f6c1ec8c6e822b005c0c381150f3d074e89988a5012906660cc848282b3003c0054155a51208a2005c11702b207a400580990b9e0de4354858b03a6105410085f902aa1f4491541d38016172c3524159801602642e085cf0232056436e85f9060230fc1c788df0c4e0be45c441598016172c31540fb81de48fa04ac1790aca45ba005c00b10b901e6118879b1531002e07d8363001601e408b82f31ade0e0c0f483790d3a056429b8f0f0736074416482d103a607642ad83f70129076629b8f0f0252153c91f877902ee1aac3fe88a522de2db20e9c5fd16a24a1a0acc0fb06c601e4204811706f207a41798d6f027e065c36f839d032645142938427085e05640e981d584ea0b3424c41d3855e4c7a0accedb1ed638440ec8e9a80f3045c07d82f31ade0d8c03c413f82b23c2c0d7407980160e0c08b86a900f214dc7878cab09fd03ee07d811703ca074a07dc11700161aa41308537027e0bfc17683510a26075407d413f822e35bc813813e84c3065c8a280791ade0d8c17f82ed09fe03ec8c7855283cb0bfc17680fb06a2065c0ea849919dd074e08b8d6f07060de41b181e9027e3c3c29b9145084e0e6c166855f04e901e634e88632289002e03c800b249227cc303811706f2180417d8755100649e479640798b16045c1bc800b00f20bec36e81d303ca237c178924883cb0d8c9af41d386c61ad430082fb0dba0de40f48d6f0c6619c439d81d30e6a024498f41d383a602d2005c00b03ca2172109d09d14b1079608b830124d64b646b7400b90ba098408b8301032e35bc00581e50d3a03ec05a82d1059a084c45985610695084e90882128017045c1808d6f0706065c13083630d523c3c27f8537228a079434e80fb13ae111400590f90d7909862fc86dd0602098461f866105e3189c178413f827e0742178cfb305f1098608b83630d520c041c792110426140c6b78e6106f217e435a8c310ce235bc541854882ab0e3c505411f8616174a08bc58b001e21e408b835f0b96047c1e08b9a823f0d7c08b81550b8202641c78b96822f21e410e8215080a0d2470f85cb22f2))) (q (ReplayFast.packedGroup 6 0xd549cd821504ba1fb401f86470c0e47b45e58249060a2582124c25d0fda00fc42682310d5a1ff4899921517f2478c5ff4089807e0d5442682310d5a200c38c822b0c86116c04487110e1a46fc12485af10da47b465788af107e02744274281807e085412e87610fda035c1aa939b257a1f9c30386490c8e0b6c1828961109a08c435687fd22660c94194830d05020a8c22d81a1006a022438891bf0492098c8484281842a00fc12e87610fda035c3f392bd0c0e0a04182c5fb21c90a061aa939b0bb2085412e8815007e258442682310d5a1ff48999215064a0c34140875b22262ffc41f854d109d0976182872304ba0c920e6c1cd09e109ee0e6827a87c307341f04499839a12622f8c1cd0e5d00260e68008811b0734046409d839a02722f7c1cd24a1151e0e685468473073411c45e7839a42fa2eec1cd249d16260e691528987073431a4487839a3bca236c1cd1c85111e0e687c8884b07342f843e3839a17721ecc1cd11c90e3e0e68c5886d7073439e42e7839a111a009c1cd00250b260e685ee84df07348fb4265839a45420fec1cd0ebd042613781090db600fc13286b503fa0f8c3fe9133114a0e3c10d821d08060bdc319837f0ff2130c3388277050a1cec600817915b6040c0bb845084cb042413282c9001e2c3c17387fd0fb6229458d8355090e2bc45168b0306d62b8a164c26504de042410d8487080509962c5803f001e0f8c3fe88030f8e1c644c58cc31cf210bc137821f0432086c3ed87c7007e15cc73c82c9039a00fc309915d097a17841dd8f2704ca1d2c08291db21ce2642137c00f131600fc13782e7251e1ff477e810f180509be66c810f21fd042601f800f042a109408483d90ffa0f8a084c425042a05142c5803f001e042413783e30ffa11b45168d6d14f111b684e8dd684df17e435a82950c660bdc1f3863d1ed63d2413785891c2104262128145001e042410a803f001e0f8c3fe8efd10c9109610a81fd007e003c1ec87fd0ab50f663e3856b03363bf40878cd286bf179c318842508e611b4410432f8c061ad419742b7856e0f641af461d8ac201e2178c4b305e1186659b80a7166918560538a468c23003c59a45ff96762abc84e8d9c80d3024c03445eb86aa05622f1c00f23550a6e27b807885330a6414d829d1e3d0a6677282991dd10ce635f86c7076e1eb2199d23f024103d60b2841b09be03d4012833905771a2c27f419d8ef60ccc3e140f588360aea05dc14d017606740de85150e061c1c8f5866b01e9171e0b284df26710d9e3f8803f06cd16b620e85ac8b8b227406c93b68aaf337408ac11524c907360e685570ffa156c438852f10e9155e00788a50aae225c7c688608aaf2294297885b1f1a22420e6c5c70b8a01e20ccc5fd030e155c01381cd0331171600784f71ef617141ad88748b8b171429788228b8b043c2e2852f1121171e46e852f118d17165f98f8c8b6f003c57a45b5801e2c422d9c6070a6e072c16a89b70b330dfc100834302a902c62e5859880fb01f403f80af01621fda2d6c32511b1169e27480788b3b05e451d459b95060aca2ccc00f11b11636288800f0696043c4d7936f26e5144628889891302172c08d458980664cca2c3d0491f5e0524816457f8dae1804888456b963602640cd452d801e2ca20f2c37f03c9112e11080208317062c4a0425d8cca00fc356418b8a5e250a022c8f10c021a2c022863306fe162c444818b07ce001c0209064808b180436c832106ca0d6c17b83370cc213ac2c583e71112062c090868b0f060e5485390370b8614b47a9825d08960112296c473000e4d0c2db82be860715e418144f18bb202643aa860b0152200c29690cf109e14cc37d84f10c8d1126412844889b3188c26c40a98bb202a22b3c0bf1bf5157e2e5864684d30c74134424386fe090a0dfc1bf2681007e011801e858f17f4163426f8db609ba2acc40912d1038643580e08aaf16042c3436b8f460e1c13c93110a6e4bac0bb836b0a39142e1c383b887f333ec1fc8dbe884300c462b8f2687f30d6c663803f0a163724190849b06aa15648f680210c0e08541fc82e7251e200c37d855687f331b4542842107f248c22acc03f0a1637242ac83e28ab700fc35845598ffa200c89986fb0aaa155e01f8c0d17da295416c9231075e181c8f68c088aab11dc90a455388ee4a3a285c35b03c2029c4f044f18196118c27842e7807e1d5209dc13b249211cc17344d98dae22642fc915686071a7c181850a88ab1ab43fe88030e861bec06bd0c101ae48c2215c56908550ebe30785c523c90dbe05f836e873300fc1a58399075e046a21ec96100410fc648d8a37021e2a8a1d7c10f0a210e6601f937287171ecc26543678fe2045c4924331801e0d9a105c5c50b9237220f6c43d149d058e0538078808b1944252849f04aa01bc022801908a9029e0b1849f014e105c799416383da17fc5fb820b0a32154449786db119615841f840a783da029c0b185ff0db615b42a88afa8483203c19441ed83da0d6c40f41ed83da07841c54237a5ca155a0f6c1ed0db6029c24f856c83db058c2ff86db0482338c11b847f058a18ec1fb81ed0162156a120c6db0bfe158432b847f0cc209b41cc84d883db46bc9409102814f1b6c2ff85690cc209b42ff868d0db6029c80684f70ad2158c33f86610482036c0f680a7201a) (q (ReplayFast.packedGroup 6 0x352a17bc52f1a86183c6a342f5878236f2118c4e90111089e08c82ef11961ebc23e8a9a83bf11f470a41cd84da3bea09ecf7d1c2202243d8840d1ed502e66f181471bd5010e17b85fd00fa0d640e6804304ce19d433885fd25e219b4363868f069a03bc91f82f503bd010e03e867125e21a3433686750d1606ac46b89cb08be37fc4378e3504ce0d3409e804309d200147ae8e111df63c5c7228eb701724a6a0e6c35905ee17f403e867125e21b1c0e681e711ae37fc43782a70366099c0efc66d0cea0d341b084712671073617b85fd00fa19c497886c7036a2d84153837d10dd03b61a380ed21b505761bf81d28213183c34c8108822b0b644a74109870e0454946408981120d6c67d4089998e02240078099021236fc09c855b0ffa1f1c0ae8b1b056e39e20aeccc7011204246df815d039a026470f909d08061a4c10a8dbf0272156c40186fb0ffa1f6c3e38099198639e40ef8cbb24ee114c6e48e371561077e2ad86930ff6174c1858c00839b026420c415d9b7e04e42ad87fd0f8e026467b842f1cf10426663808900f204242c583f88213029c6e4800f10b22c6c08489a9039a2c3a084c00f1636029c6e4809902121b7c1bc81e906550426007849b145a2c6c0538dc915e20b640548b0e811333ec1aa8cc70462042467d855b100e1cc46df8dc9007e003c0ae8089161e2bc41da81df1e1e47fc42b83a10c0e14dc51681cb05aa26dc2cc8b02811320dc66382311b7e04246e48cfb0ab61ff4656815d114a44cc01f83bb0112299c1ab87b5086209f42c082770c0e089a1ddccfb07ca0dfc01f855b0ffa22948998c0104fb22040e5809482bb331c118810919f600fc0078dc91b7e05741dd89e91352273c4e2829f0f6a10c413e89e68777003c2998aff1b7e00fc20c415d998e08c40848cfb0ab6201c6df8dc9001e02241dd853307d228b4542815d14cd0fa66568afe8777267c65689a8870301047d281b4821333ec084891e86af003c6df8cc7108628b45428a7d0112299c34984988213331c11880790702156c3fd90c90ffa00fc00785f91b7e042444481e308060dfc1ab88371b7e300445291330f8e0eec04a83e598c60f86297805887770adc57883b50772164204ac38701290e062ad87fd007e003c6df83c3131508c6663858b001e33ec1dd82311b9207841fc82311b92029c26942318ab6200c37d87fd0e8600fc1188021042a035c1c043bb8b160fe4663800f093628b21c0c35515e10d2636f80f909de35bc3ff832e847708ec010433b9cba4a0a186c215040101860308fb311c109762d688d8846f48545ac404b80960e02092c55b24dd04164ea8d4e80e309746458281014201664938079191231bc5b882371922156c40186fb0ffa1f6c01f8059191e01c46418697001e04146469277192504166498af505020dfc02c8c8f16e208dc648855b10061bec3fe88a5226600fc12e8c8b115646f46428bf1251e05e410a8103014a09dc1428adb02ee23b422840719912003c02c8c8f18de2dc411b8c910ab61fec86488030df61ff43a288a522661f1c01f8281052a22a457a91c109da04944eb84e919262fc44a6817708523194402928f02f204142f88adb09160134038845c8323118c0e4819085032dc41ad8281191201646478a6b192232b42db428196e208dc648855b0ffa44cc5f8800f0502008212ecb7104ba0d6c648430584ee4422151c0cb08c60b9a0c8c1910719097612e8c8908ee2dc42ad87fd2266003c57a921517e109766498b7100b2323c14f8c9104ba14f4632429f8b7e15c42ad88030e323a3a12ec57100b2323c307825c8503234457a425d8e8e31ba02cc0790502053c63280591922029c644825d1916076474f40598d160a040538c8904ba322c007814f024e2bd463283e703b213dc09080590b8640fa140c0a704fe08dc648427f801e322412e8c8b0b820fa212ec00f046e324403c80a719122bd412e8257003a02642ad87fd0786053c535425d846e324403c80a7191231942e78af507ca08dc6488079014e32242e786db05ee0e5c6498c8d03b24d42124c26b060508de1ad8b7081c309641ac933926c900f611b80e10ab61ff48998021042a4854607803d0af21a343518523064a304418486b70d1212fc35c423781c2156c3fe91330042085490a803d00f214bc19280a7180630ac33285db197100f601e84170ddd00f6070855b0ffa44cc0108215064a0c341878667065210242c587db007e44348f6825904e201e4303855d082e106c01e90b32176177c26484571a0d00f611b8fd11f6e3f24227805b007a092211bc057005e097411b90b684bb114c124c3bb07c108de227938484431a4c16c845524722c6a070c07901c2003c1c185790d4600fc19d85bd0c0e433c0e840e1801e074405380a1004215e434686a3235603842fd939b0442110411b92bb04fd03862ad80a7004246ac1a488d910061bec01f8b1b243e482c2408537049204a42bc8539046e08ac070424982521b042b6910d256e14641318f46846300d4010419183220b9a109c1a1184902260448a548343084c5734089801e302c6df8c0d092a2b8a01ac03f042a09743b087ed01ae4e6c31e8295050209dc14f82a305b6092401a8961060a088201ac355042a097440a803f109a08c435687fd22660c941948667061a068401a80888493) (ReplayFast.packedGroup 6 0xdc346868b0d1e106c044800501a209d412c8253010e055c23785b902ca222c28187ad0172048425580370d1a19c434586c501a61cd4254854901ba026448541658d1a1a2c00285b908de034404480370ce21b1c362816d094e12ac27680d308720af40da8483095e087406e890a82af1a3420d83e6828f37bc2c78e0081f7021419840dd806e0a647198e27052e38ba02ec41b00ba037470880d100863bec76d8f8b010e11ac0fe8e9a80bb01740218037026a11cc01b827501e316e46fa80270801037630e8f8481b70f9c7b440c3859a09d202ece110836017205fc68b01b50176061805d008600dc345827504b202fc06dc569221502fe01b8f491eba00c436386bf0d8a3b6c19c81bb073e05140b680bf0859034606e856908de12b2061c0431df5021e34581652641017635f80791eba00dc7a486c70ad20edc76d839f00e21a34875841b1ed602241eb81d918ed014e01b82748087010c029805c80ef10241f340438836021c03b8e11006e3d24061805708de022434686710cda1b14347826301a23e2c2de8cb1113622746d084831eea137c1228f8508d23a6c14a8a01038e09941ed804281a33c5c337868b01ea3a6c06285030ad21d2476d40c5806e3d2478b80c3028a0d641b18f130f0e3d7203bc08708de0224346866f0d16103c00280c504c616a46f980f51bc603440b681731bbe01dc6f540d181121a34345868f1116140c2b480b90ef6067409080f1048612aa043c0890d1a19bc3458e011ed6031404380f506c63a444458503029615a476740c58d1a19c4336868b000a098c2de408781121a34337868b1ed6098c07a8e91010e222c215814b1d9d021e01b8f391e1a030c0a283591e261e1c7a8405d8d1a17a2027d3132569010e17a81711b6900de01b80430112013c02e8087058a031423e824f04e638043d78082818b0174105408784e619c43628087018a120c01b80430871031602e80991c21021e02e80430d1a1a2c1f3822f1c010176346804307ce00dc21c805d01121a2c043814509f61574113817d018a10440418f66818b3dd47be81571ed5021e02180370575020e207840b1c1101961f38f66809f19cc10b404382321024346868b0d1e0214021826704da09cc032804f010604841b38e551cb239446ef80310182018c38091811e4d020e042804304e6019420480370d7e1a2c3478193010637ac04393391bc6051c07881a909fa4c6c6ed855d08363804704856d06de3abc2308e04810f099c0218085006e19c433686c70d7e1a2c3479349036243e406884fd083615b443491010b79020e042804300ca09b41338409006e1b1c34780831d7a3b0404380db247e06c401180fb018a106c76a40fb80621ee476282a725d9036e0fb84090352388c43b8720810f1b1c72881af02924ce473d4083810a010c03280370d8e052c0a68083035e4ce47254083810a010c032814b0182064c1368267081200dc345868f010639fc27e803112fa1574381870723d619ac06d80f10352048c70e8019010e0a544d892ed1d0d036e74180c1032619b433a86c70d161a3c91f81b11cee008c0db81dd073a0cc41a687b905863a1c153828a81071b1c347933901f5013e01b86c70d7e1b143478edb1c220a940a68e9b01ca4ce4027406584e61a3c01b86c70d7e1b1403281cd1db638440418193024202fe0cf80e4810702b42ae80310fc63c0c74d81b726723ada032c68b1242099c34686710cda1b1401f80990f5a0c0417f8511096e16f2027c0ef0665010e06d80850ce21afc34586c507660cc460281f3009e4bc4021404f810a301402781ed07ea235a027c68b009e046c133855d04e609b420480650ad20bbc04180bf1be616ac0ef8e15119643c2041cee10b56020c77f40bf818a1ccc380870b23021bac05f42ef9e2216ac7c08083858a020a05fc0bf08be119446590f11e4e3c6a05fc497092218f4297872a80cb10240e68e11024a00c431e88cb05de0be422f8f7d018a0192027c08504ce1a2c1d98331081200fc78b91ad06c23df2021c8d7009e37fc183886f1b8e010a056c68b09f9013e056804e810b13d403c403789be0bdc04280bf006e19d41d4936485ef021412c8036854b052c105c2731c21021601b83fd010a02fa05cc20b081e02e2105c5871c02053473241ed8ce219b405983a4806f089c1ab80bf006e1a3434582f306aa07b40e641258d1618c42738f8a817f01e427682670d160cc43368675156a46c201bc227041626fc11382f704160df409288030df61ff445286710d8a4bc443783b5065639141338f1705aa42143268465054a02fc0e680371d9614c43a5852f27050a961338f1704ee1a3c6c08b291dd62a7415382a51c8a3bec61380bf03ee2b6c4ce87d8876b089c105837d05aa1a346db812510061bec1da8dad091a34c21dac20b0d1a36ec3498d710d1e2d0c276898118ce312a1bec22706af1a3434585a70009082e11383570b4e082a1abc35704ce3c5c658841b1efa10241b0c1cd04e63c9c708918100621c048ac4357844e19c436282f7088611f4241432b854e19c436285eb1ac10bd617a86130c12371217bc227013218c47c58a0105aa0bdc195852f1a750cae346832b02e236da195ca01013204e42ad87fd0f8e4e546a080a91a790bde04c868d05ee184c3048dc50272156c3fe87c7272a))))) (q (q (q (ReplayFast.packedGroup 6 0x67401f93691cb10176001805b1e2e010c01b8039272200c40b9868f0f5a00fc9b48e590242064c0d58e2b005b00b4561872080b700dc0218039272200c4024805b05c21d9c38291bf0309016e024868b0d1e00e401880890d1a0a54122842300b601746c48be706b21dec9b485291b62019c2eb93a30499019e01880890b5216ac73984e908690176346803f02ca2f4a02dc68d0d1e0a5421188d9042a1b1c35f86c500b642746ba8bd306b21dec4c1810f01c9016e345868f11b21a346e1805b009e00bc0198f1c80b71a343458dc30d1e23643e287cf17ce1c9c1ac9369065100e601c809702da377a01cc0971bbe019c02e8e010092000c6f9805b0086382406580310d1e43e409081930072383404f8e1508ca026c22684591c0a376c99180f7247a06ac2828de701c603bc7d189a4813f00c40218e09000637cc02d804900ba380403380971bbe1a3c09080391c1a064c01b868d0d16135c13a84fd033a15742b182951bd604bc8fe8dfc8137025c6ef80670092000c6f980431c12032c018868d0eda124c14a87a9033a46fc7938dee8073064c23182391bd606ac6ed84590072140204bc68f00ce236402e8e010092000c6f9805b00863824065803100ee4da404d809708c6027c86681c908ae111a04fc07700061a34338866d0d16181c2de809e812f1a2c03b868d012e027e2c68e10813726540878d8a812f019c03b936900061a34338866d0d1e16f470886070dfe020e25d8dc480cf012402180671c1101de018807680cf1914708405d80a61a341de83ee80631a34204803126f6010c0188e0908163842018c04300ba00c47b380831ef901960d5812080bb0a4c029c00300a5012602180371e8237e402484111e91012602180371e8237e49c8800301120174024810302da09d434589210d1e149c01b868d042a3d24288803f07ee1de48824049808600dc7a08df900063c149c8805d0d1a1a2c3478e5f00ce012403b8064809300dc71980490e0647ac382868d03263d6440c8567052a3ce479e83bf01360a0c1f78f450532118c23685a11e69019e01b80431e8237e40018f052722019c03bc0850111019e01b8e5f00ba1a34345868f00ca00dc72f80490e0e19ac380809722be1c1402b80671d163c4c79a807701d247e475481a51d9101de01b81930d162484266869709fa15740ed8ec9178a06941d5856312aa3aa47a2853f037d019e2e38193006e397c04b8ea92692039c067915b1e6a070404e817f0a8e3d1478f87891e990176024870323d61c0402b80370d8e051402e8e5f029a05247648e8b0b8e019c067915b1e6a02747a287c103de158c1aa920480cf00dc72f868d0d8e1a2c34781b300cb0d9c7a4405d828a00dc346868f21f204840c9805d1c661f5c32f8f3880bb05143478121006e48f40d580ef1d92052c7454049806e1a3434781431e7201240318067005e051472f90f90cbd012601b81431e7200c634680768047000c02180371c123c4477a9391013d000e0328043006e1a34345868f00063d047be834b00ba0344011821b052e370c79482d921860d546534023806e010c0a3939100ca1a3434580031efa001420480d112fa1c2437a82631e821b1c362868f02ae0af415a90c3026a0d641cc8f571cd20bac09081ab1da9000e0a3806504c6000c14a8543052a1a3434580dd0062001401180850d1a1a2c34785110b1a3954891804902463af4077814b1cfd008e02e868f0d1a1a2c1a5821b1b8619140118359067e0e640be8510804700dc02e868b0d1a1a3c1a5821b1b86191431f8f4d059e001412f8023010a00dc346868b0d1e163491e8e5e806300dc7a48efb052e3cba001c263006e010c0a3939100ca1b1c3628003073a0d5486182b502ae3d2477d8f2f006207e4171938d0bb21d9c39f822302b20492001c263006e051c032868d0d8e1a2c362868f0006430c09a8359067e04f402e81570732144415e817d0c8a05c465b8e551dda0e7c21b81ab1d7905f601b8e5f1d1610dc0d5814b1d9105c601884110c8a4cca09ec03700864e4402b8f491df63d7474d8031038a130c7c58f6f027a3dd420484610bb9000e13180370086051c9c880650d8e1b1415a81571e923bec7978003081204f46588f8b1c063dd2001c03700ca1b1c3628263056a055c001814682af1a34345805d1219000e01b86710d8a3d2477d817d1f160b3c001414784c60194708805d0d161a3401b8df9008638243228dc311ee1a3c1a580cb0d8e1b146f781471aba086c15e82b51172430c7028135067e11846fe8de3038a0992032c15700ca010c0b885b91efa3e2c0cf82631df5067e346817d081210349c5417d80621a3c32188d90d1a4ccc95a821b0e1635d437585290af905c60328e1082af019405cc0371e91019613180b9006e01946fc80431e82104404485a91dd21ccc38486e702e102e601b806500863d0431f85b91e99019602180650c8219142dc8f8080cb16a405c804300ca0964204803727221a2c0ab81718bae17540b2c68f00f213d425d41578e821bc43b3870b05ca1d341ce8145066103461318ef480cb1a3404480830822019205cc0430d1a02e4044808326f502e612c80431c12191434680b917a6056403c84f50f5902e60218e090c8a1a343458dc304c6105c0a3405d8ce21b1401f809909aa26ca021c05d0086) (ReplayFast.packedGroup 6 0x126c2c5800f1ac60de401b80a703d22cec5578da500561d543fe88a521ce15941ba403980f2348404c8d630016003c1bc86df03d23dfc58d8553187500de69080991ac6008410a8611251e1482019c02108961bbc11581ea806315ec025402f87b60222016c8070e621ff445292d51162233494f402b987a029c61c40239872058c61e400b93da33fc29989fe801317e473640058d26439c94786f900760a5c3c2400388d6031c0de82648003000400186710d160014005842709fe09ac93f85c4800b000400186710cda00bc002826b0b7900160048089000200dc35f86c50cba1a3434580051f163d247be8f6b0c860d12000c02f0001002e0ba80028003000c0ba802b0112002c00180370d1a1b1c35f868b0d8a1a3c138804104060af43f880230a82395472f829d04d60004072817b121500ae0058003006e19c4363868b0d8a1a3c06a816f04e2059c03780150082006402382bd00020fc406e82cb051a17b42fa40018d8a00dc36382bd0d1a1afc34580e51caa397c73280010b1e0a7455b400b800600dc36386bf0d8a1a3c005816f04e200b4018802f02ce010415e8e451e923bec072829d005500c6346868f007e12ec5eb402d805a00be20f8002805b181c86683830006002c138816f01aa02240b3806f0082005c023826b005a056c01785d10b9200c40198ef1017e102c77a4033806e00cc79c8e8b1cbe3c141e8808c806700cc7868e2b07ae022a019c1f705fa46fc3b391cf1c721324000402f806e39147a48efb09ca3c5a016c003006e19b433a803f0efa0d32015c91d154a043c51c400b8c0e1b1c347800b0a6e00b40818033109e00bc42a81af09b600aa017c085005d00ce017800b000600dc08c803f00d61fa40368338805f002c29b86070d1a022401786ff0ba202642e782510c463712017c02d001614dc3038003109e05d400186c70d1e080c42a402d800600b40ba802e80631a342e880990b9e17246ba86231ae100be00186c70d1e09c4101821c805b002c29b860700061a3c21381750dfe00b499b80ef005500b601b86bf0d8a198434686c70d1e397c73480e50c8a020a015c003006e19b433a91fd0f560ce2011c0030d1e05ac090400b80f2000c36386bf0ada0364213817504e20e0410e400980061a341f640038006002c01180088017002c345800909ae158427d400b80561a341f38009005602fc01680890016000c017840f00623b6c346868b011225e42ae840f006618f401b866f0d7e1b1406080b90cb2181c07a8e9b0296017c3f1870903261bd410e8f9b04c64334062837b130d00c601580890016000c004802d005e103c05f8edb00561a2c281816d0112002c0018009005a00bc20786c70d7e1b14072802d037a00ac3458503028a13ec26680870112002c0018009005e103c28a870122be4b6c74d402f817e3b3c345802f0a061f4c0b680d31cca02ec71c402f805e11ac2338f6d1ec632c4311910c805f02fc767849d094a00dc79c80570c7a00bc7b6811904f61e747a8402f806e1afc36291d4805b00ac0058f8501121a3420780da805700240018023893e01e2005c0090902000c01b868d0cda1afc34586c508de106c04483e71c0208bc00586591c2203c42ac88930131002e01f855b0e3a104a004c003006e4e4a001c031011202140058037008600e49c88031011201240018023005600bc031870104ea015c346868b0d1e085401686450c863b6c0a689210a4e00244278e1f130d00b6346868b0d1e3b547be814d0c820d9c490819302ca3dcc86689868057008c005804300720124001868f00a600ac7888ed51cd237dc07787491d2900ae36386bf0d8a1a3c3228edb01ca3c5c6fb80ef0e923a6a011c0390062012400180430d1e00ac78880231cd20484016819303563bd41e98e3e8047008c021802b0d1a1a2c2c68f7c8047010c001802b1e2200e401880490b52008c016804f1cd100b601b93910d1a1a3c090819d032606ac14a802d1c7d00ae0058039006202240248003006e19c433686c70d7e1b14347864500b616a41fb85bd07ea02b413a8f17009e0394090928303ce1e74015404f805e013a02dc0490016190c3228037008600e49c8803100061b1c35f86c50d1e3c5c7c5805b0e021c840318e45005e0194072405b80ae016c7c28463013a01cc1b58f5d1d6e071c7858e9a80b7460423f85a508763cba015c0370d1a19b433a86c70d7e1a2c362868f024237dc0ce81ab250603bc15c88bd05960ba4198400b8d161a3c346800b0092010c00180310072016c015868b0d1e236403b87ad0842017404b8067196e01c44a9855b021e40aa04bc68d0d1e3af476d803f26d2394487c819d052a26641f78ece80cf1a3c46c842100ae022434682390e920e7c033803f0a1a387c6e240678d16362449081d71b6213a46c984b3031a376202ec68b1daa1d2474a8f7d067a00fc7ab839f196d00ae01b93911e223b0402e8067005e00ac0b68e5880cf018c38087090e16457c37a86eb1f363c2403383590f0e3c6c232857d1b46073c2ee40678d161a3c46c87ad067a3a0c0dc814b03061d4c490812d0d2e03ac89c405d873a0d8c01580630e121bd4172402b8d1a1a3c015802f0066396478681610245016e346868b0d1e016c005c3550015016e01b800304ea000c346805b1e2e017414a81730f5a)) (q (ReplayFast.packedGroup 6 0x7a41d48907056a0e440af8051035d011e36f800701f20c7c09d8603005613cc0238f01004205a41974047846a001e1bc836303d20bcc6b7813f06ca0d54007839d00b6011c1f38203045e001c0458379001e07a410183e706ca08bc09b89210112255c2e6822480b7033c29b82f31ade0e0c1aa802b00b60264787815917ad016e0f486df06aa0d8c00782f3083e241c02d8d6f0b3602440678197018a154405ac0c30169033e36f81e906c6003c1aa82f3083e241c02d8d6f032e07548a240c586ca3482060c60b0742479c3c787930cc61f6c37d8478817f026442740bb9f52143c7e1405b86fe016c98f40b984361122056c03d0209027e3ed87c70ae6065473c409b8a5e01c2000c001080d025e00081e4812b000412a408d80020afa045c0010a95021e00082b0810b0004160408380021bda03bc00126a901d6000812680e70004319406f8002290a036c001259d01ae00092ae80cf000430f406580024bfa031c00101e5017e0008e8880bb0004329405b80020aba02bc0010761014e0008688809f043c451910480931d545d8400d801e1aa4024800d066101264148089008e01e408b81e30092045c1bf85cf009e2b4c5d887550ffa44cc452809516b5013e08b837f0b9e1ac429789f30ffa2b4489988a504fa2d62024c5cf009e173c297804920d9013e5698bb119e62902024cad1078628fa023c00d140900e60078772806f24dc01b8ba6801b00341b181590072010e44f896e807305645d38159006f00c43fe91330b0500c68988bd68057000494340238a46002a006c35d02b22b5a005c81f06b6358c01c802b1a42002c006801d004600dc14a8031178100ee16a8008806f00dc0118d210056003400e8039001600c45544037801a008c690849b1781008e00080391a4200ac006801d0bf21ad4349800b00f218cc2fb802314da211c52e8a33093225945554023801600e4690802b001a007435a85f900f217dc56a8023001a3484015801d007201e436d85f90d26427410d917d0b9e03b404482571935008e5af800d9a42008c00684950bc5003601c81630046003401b82791a4200fc0158c99001e1ed459b4037807218542904023807218f401b8023006e002c01d837f1a42156c3fe88a5226600fc0158043242a0854010827d1931010e01b800f0c3200e201bc00f001600ec1bf800d1a42156c3fe87c7007e00dc0218b13272a2c8a021cd210ab61ff401f88a52266010c005403b94ba00ac5368d21007e22042ad88070e6222c406388470ff6432477781bd007218f4218800d0c2e0992006cd210ab6201c39887fb2192200c38c87fd114a00fc34980390c7a00ac00581930076011c536884714ba220445884311dde06f4063846b00920e3c03a917b001a07fc0c09300808f34842ad803b001600e40278031008e17e435a8079092a17dc8d5404f807634842ad88070e621fec86488030e321ff44529133007e1a4c01c863d0056002c0c98c9d18762ab444088b108623bbc0de82d708d6003c0248b1b052e4852023c7fd226600e431e802b1932003c61c8b37242a0c2c016403b8002002c01c803b0de618cc03c403b808e003c01d4049870e4a7c1b9866706260c440c08739075a1ba413785b10c35011e005837f1a42156c3fe88a5226600fc021c02b04fa1a9a01dc03b00721804690855b0ff643243fe88a50f8e00fc0158b3715ee2c6c5918387077204cc589403b8936348201ccd210072126c021803b001e2cda01dcd211ac61a4c0158043007600742ad88030df61ff43ed8099008e003c59d92771625011e021803b098d010e751803b1a3a00ac01d8d211ac6010c5fa809924720b7452380391a4200ec04c8d630d2600ac00e855b0ff6432466e88030df6487c8f881c908c60a543fe87db1c3e086493b824711763d2a021cd211ac61a4c015800b00720dfc01d801d0ab6200c37d87fd0fb62294899809904fa326464e927718e500e6690802b0076007402180490072011c5368aad1ac6182c2188a5c808f34840158cad1932011c6cd4039809e358c01d80431a4200ac00e855b0ffa44cc02492151876026491c8d21005600ec00e855b0ffa44cc02492150642010c52e82d90071013e23b8d208093010c690802b0076003c57b8b1b1466011e16c80a91ac5010e021800f1675010e690803b01320c842ff84770056348401d801d0ab61ff48999215187900ee007803b167600ac64f8d210bb2010c2ad87fd187a44cc1858325005a358a021cbc7007700ec015804307c231ca021cd210092010c027909d1ac61764023821900a629144238a5d0eaa201c39887fb21921ff445287950f6a220477788b10862070c063846b00e9014e6908d630086013c3aa87fd114a44cc005837f04fa00da027c00f15aa01246b1800f00562bdc690829f15d22ce4218804b84b2181c98a40499ac600ec0078b370056326402185d91a4230e4002c387000a1ed2021cd210076010a023cd210076387c5e0855b0ffa44cc90a8c38808700fc2e58bc0807700ac3538ea105520854690803b1ac6010c16c8035068e2d7a021cd210936291401f928f14b900ee24d800f15aa28cc2ad803f0ffa200c3a186fb08ee035a01cc02b15ee48545fa402b807200ac1aa8bc0807317ac6904037982214bc610402b801600ac2028078805700e469080990016) (q (ReplayFast.packedGroup 6 0x3c59040518ab61ff489987c7001a014410a9215069e15aa028c09d04390136016855b0ff6432440186fb007e003414a804d1a1222d46868693181e014468392392012487c3058cdd086201a2028c0510c0e021a028c04d005a3424686829f1a0a0034607855b0ffa22949b1827700a21f642da4051801a01346078d0d0ab61ff4899838700e2027410e834f042a0142043c00d009a00b46848c0f1a1a22d42ad87fb2192200c37d803f052a10c420a8ef70abe4794034c1c90b110136006808706fe00b42ad88070e621fec86488030df61ff43ed88a5007e0a5400780910d46149400580790d6e001c19d8071013e387c10a808b0432013444a8c2f016230a42c082050096026c1f58063058d012e2ad88030df60b540259084809b00fc2ad87fd226622943fd90c9100e1cc40168087001e003403c800700e2027c70f808b042a0dfc19d852500161adc04888030df605e413e810300d217f4052809b009a0a9c0da40698ab6200c37d87fd0f8e00fc00681291b0e39e41e78457022601a432383f30c0e096a04dc37f012e029410084dd0135027e00680870ab61ff40168079000e01c4292800b001e201c39887fb2192200c37d803f165a2cc4573809f116210c477792d50b662c6a048c087001a024404ec00700f10246006808706fe156c3fe88a5226600fc0388091184e360413e852c8123021c007800d06fe156c3fe802d00f20cec292800b100e1cc43fd90c910061bec45287c7007e3a7c3e28457042a022c14f8acd0c9a361c16a85fd057a1e94100809101370a1446d408b91b230ac0238d8a810f087410a800f011500b6007803f0ab61ff43e38087042a066c1aa800d114a44cc03c86db005a01c404d837f012e4a942b5827d1851026e0438215011700fc19a402d807e156c3fe87c7010e0854080802d01362c82016c55b0ffa0d540438215007e1f1c0cd80790202022c36d800d0c021fec86488a501362c6c572850b005a165424f82b6813700fc27c408ba266003447a853100e62742043c3550ab61ff4043800b0a4601c4007800d043a0dfc4529133007e14945888d0d04fa303a043c00d043a0dfc300808700f1015e2ad87fd114a44cc01f8c19163631ec13e8d4680a32c4490a8c0e809b072c16a8057074e01c2016c55b100e1cc445891bb0861004e28c800a801b17ac0098079001a00b401f909d011500b6009800d005a32b493e821b083a484a016c00d011601e2009c01314d2026c009c00d00f2022c016855b100e1cc440186fb007e00340268ac900260b741d380c90c99004e006800f005a156c3fe88a5100e1cc40268a65061603548998179013a00fc3e380d11c3e087c10c885315920b2440186fb0bce035c009855f090a2a5a009c00d001e03342ad87fd226629940bc809d10a600fc70f821f04321f1c06880130eba10941d68ac9114a064c3068da715b60604291805081af42142a3864c81ab0e141d181b706e103462ba85910992014204ec10700a10136006802d007e387c10c855b100e1cc43fd90c910061bec3fe87db114a03340238a6310820a7c52f80b114c2013402591e4809b0034066802d007e156c3fe88a50ff6432440387311c3e011c3ed88030df6086453188410162298414f8a5f0d26013402586ce809b0034066802d007e156c3fe88a50ff6432440387311c3e011c53187db10061bec10c88410162298414f8a5f009a012c20a404d801a01e42ae80cd005a00fc2ad87fd226622943fd90c9100e1cc470f804714c60b744208219043e200c37d87c707121b342af809d08c61e9c1c783590316033c1938667061e16441f18457009a1242067c10f14b102c634992392012487c66e824705ba07242318f4a808f064c1c3888121ce1ed48b78eef1162031c07387370e721d7437a8da70ed2413a016c00d005a172c526402d805a01e4006808b027217644da8e1f04321ab45a986f90ffa031c89988a50b3a0c8c08e8f0f219e06f42358a3b107a16ea016c69314a1003606680cf2612035406780d100f2003401f855b0ff6003c06c91330f8e00b406b804702f22b1455284c91cf100b606a800d007e156c3fd80d1019e003c06c87c7093e0224058890f1cf200b206cca7514a628ac53980710d26047a06bca2901ae28e2067c00d007e035403c83c3019d0346068807881af00345158047807e0e1c02340d18d6a17e42fb85d9001a156c01f80d501620f0c068802d186e0682016d1330c7a0c2c90a802d023903460688a68801b162c35480fb001903562c587fd0ab6003409c807904ae156c49a40d18b1614bc13f40cf801e02c60588af315ca2c8434980cf056e3a7c11f89650f75033e1c3849f008e00fc56840b1a61e026c05887910e4614bc2ad8ad28163033c0588758819f162c0068139019e14bc57340cf807622c2058c63d007e156c3fe87fb0a5e1f1c86481a110be0e1c77788b108622204023846b05ae06f424f82e701121ba43898e670c35022e058808b0ab6201c398800f11b203142978b3100e206841508a30818b28bc5798ae505422c82045c6a90662162c02dc4f5001901465528b31195a362a023c85722963c3a015c187033200a2003c6df06c6001c18f80f9008e06241a4804100560ab421991fd23f500ae003831f0cfe180c25a804706c61b7c07c818900820d241ae83790056) (ReplayFast.packedGroup 6 0x8ec9cd8065015900f626084a3030e07d4134818a8057015c019802d006e176400e8039099a0124015804b007a148c005805f0a6e419c0108035001a29c40028a5e8097012400e805700661d543fe9133006e1a4c0168039004208540258021042a11544fb402b8092015c019801d0a6200dc349802d009e00844cd802b1371013e01c801d0a6200b401b8021006a24c2024c057006600b4024802d08ee00b400e805700661d543fe80a700724a3c0278359129101263aa87fd2266029c0078021042a0972019c033003a00fc4dd4033805a00dc1448215007e015c00e80a7007200cc02f85370a5e08dc48a87e4806f015c04c87550ffa44cc00e802d007200dc01082150a5e08da01bc0570132007401680a700b200dc298852f18323aac36f839d0eaa1fec86488030df61a4c054922d19ba487c024846303920e3406581e9222620b41ec405980ae007401680a70a5e00dc02c8a571d5602643aa88030df6054416c92310152181c8f68c5280b302643aa87fb2192200c37d869314a622345fd8bfd015248b466e921f05b6064201bc05701321d543fe9133006e00b202bc05716da016401680570042085401c92150e4e201c35786b10ef217441184059805a015c0538be880af00742978c1f005a156c3fe9133006f155401c401d805a003c00e80370ab61ff48998477254900de5d8801d807200b401b801d00e21014007835500420854659804c806f0074038835501321d543fe9133007200b40108215242a2d6a00ec02d014e0e7401b8099003a1d543fe88030ff61f6c37d90c900b61a0c2bc8a01017e10c402c80571afa360c085800a80b70e7400e802d00b600f48f683fb0dca0ff40358637015e10f202dc39d003a28042188c2b00b312c41c480bf01321d5440186fb0e321ff43ed8693246216143238845153a2a7c1518577097a19542f040578fb6141c6159231153a325c54f4037805a029c01b802d0072008410a839316b500de0168021042a00e4349803f251e296422a8c2a805b003401b8ba7006e0034334855b100e1cc43fd90c90ffa2294899803f006e00340288c89007235e4007802d042501461aa800d174e00de0288039001a00dc03c805b00a30d5402c8051001a2282028c03900ae01442ad87fd2266201c39887fb2192229401f802c80b300342684057801a235201cc317001e074403c800f00ae126c02c8a31007223640338b1b0c1602a425882d505b20e0c6b7807080cf003c01c88d900ae126c02c8a310bf6101414082d9075e14b47808215044200fc569405980b2008a019c49b0065016603c8057001e00e446c80590a6e153c833922d1636019c30392d3179603dc034803d0f7501a602b939b25a600844b092bd0476101424d86a91c6202ac8c2833103c606b2033c05700f200e42b78059801e236402f80591635017e11d81550456008202cd131100e1cc43fd90c90d26126c00780a919ba0b541c18d6f0a5e031202bc00f001a1dca01cc00d00f2029c01c4051801a054a026d2150481012e90a8a3a808f00346bc8059164e011c50140498eaa1fec86488030df647c4169921e808f0cb4612402d808e4852015c21508a90036006802b027201e408b86b500e600b402485cb17350126016802b02b22dbc016802b173e1d5440387310ff64324016802b022e003409c8159122a20fc78786070a6e26dc5ac92d51162072c16a8599103d00b6297802d0056045c006813900f21ad403981590b16268c05b802b02b22dc402487fd0ff6201c45290c90e6214941d0800b05aa2ec408b800d027217f4349850b1dde435c29b830c805b2824015c04d0a5e012c016800d0bfa01f435a86a90bd600ac026855b0ffa44cc0288c1b053e14c460b89c706fe015c184831506360c745728523064e043c005810312820b1c04240578a62271c01186b518360a7c60b85810d46014c006837f0bfa01f42ad87fb219200fc35484c100ee12fc370805711da017c1e580670c0e26dc62f8867050a0842033c00d23ca0b54119820080bf2864911851c80af160403386b50d46014c28b8a19227e0382028c02b183d012e026855b0ffa1f1c016803f005617ac0258591098a00342c9852f0ff6432440186fb0fb60a5460f86930be607ec60c8c1b111e02c45f7404b8a5e15cc60c402b801a014435a85fd0056017c03c402b80a20134016855b0ffa44cc01f800d00961fcc8d1852f00f200ac4b5876b00d100ae1bf80970bfa01f41a981e3164205e40818b61035e420410280930055012e026852f005a014400685fd00fa01342ad87fb2192200c37d87fd114a44cc01f80790a46002c02b892718fa0dfc14f8c790d46160403780a5009609dc14282871dee181c50c8441087e235c0438af302f2159456d4087862a24b2037c215242a2bcc18a822d047a01ba025c537001a012c1004057801a17f42ad88070e621fec86487fd114a1f1c01f8eef25aa22c4218850b0a6e072c16a86070b2626dc10a859904390146026802d001a0144043852f00ae00fc2ad87fd0f8e39e41ea83df03361a4c3fd90c90fb6174c0fd8313011631f466e8369048d022e2ad88070e621fec864803f1dde4b5445884310ed211ac06381bd1186179a02bc53113ea0dfc0078056810f0134043852f1a8d021e01f855b0ffa1f1c02691331cf24e54264817900d3)))) (q (q (ReplayFast.packedGroup 6 0x13ac001402186b6000a00fd21d003d003621c83ff001200940c74009801200340108023018e02947d54023a162143c83740218196032405d400d801a032c0648fc6801b3f3c06390b4801303546cf80890169001e0038078800701e400380650186003c018800d004e023c0048003006e025c37085fd00fa027c1bf800d00ae00b401083870a4a042403b80330056204c276802280570e1c04f80330f1e204c01540338bfa0dfc45281d30fb2079c13b84b726c500ae2c083870bfa1ad445892d505aa072c011812b015e02ac0498013016201b2006c003006e1ad402b8031001200b40108051009600ac02c804d070e0dfc2fe80970dc2148c00681cb03a61e3c40988b1251a0b5403b86a30b02008c27680af015604ac0098053012602c495d402380ce4c5c34d883a801b0e1c01c400380ae00c4016800d0006008c019804b00560134291838706fe01e42948035007321f457e81770206043c50e8084806b0e1c01f85730c16072c0e9878f102622c466e86d505ba1a6c0de80490bde13a42318467018a41a2019c52f00470034001802d0c16015c018803900460144019805b06fe01e406b80c509d2019c34d8556801b015c018802d001a00e401180510066016c185837f0c06030416a83050411003601685d900ae00c4297804b0056016402680430a461e540bb8603015a003487280b68063015c01682d90172023c1c3830b068e0db410a821b006e3ddc001402d8012021a010c04f0069002603c8021001200cc01d806480130084016800f0072029c00186db00ae002410d8023088a0b7c1a3803705aa17e41cb8e6d01990086007809d00ae002401087750ede1c5c8648abb00c2029c001852f00ca148c05480730062013410d84450b2e00dc2fc850a8043018403280a70006485410d8523015201cc02e400980ae003c0328009007200ec019802103c201aa01dc05100f214940548072804300b4011829502c6000c10d9291068e01e401d8068801300840328009008f01e4039852301510026023805d02c6000c037807907ba00bc0458085021e458c3ba871b00120b541a3802a8013002493580370c0e32f40154047879e0854910800307ba011a045c0a709ea0252021c0430e52206c04540d78ae6035c32390690fd6114c94240d788ae3112069d237244d02b63018683015a1bf45fb400d816e48bc00640b9801e027a05ad073217a143c85d40a59f96143c7e7403d821e02e2013c52f0065001e1b2800f016a0d5403280071ade0e0c42580a502ee00f45b28026818700c4297802c816b0ecc7d982ed0dbe238423d87dc812b00bc001408f80460186297802a80bb14bc026404f8a5e013a010c00f0139001e1b2806502061af436f81e9000e15b4069802100ba13a423784aa80bb0d8c1b284ff0dbe07a4003841b0ad9001e0f486df06aa001c23d8060800f040c0f480070d7a0ea41bc848910960e6c8c282cd068609d2010c103000e065c35e805d060235bc8bf80950042477c0618ab28043040c35e805d060235bc0cb8021011e1fa43ab402182061af400383011ade00848c2405d820607a41bc81af000e1af480f91b5002e02d48a1805c816b07a480f81030d7a001c24491df093a12940cb80b51add03567e989011f59034611588ea819b01dc00e80028113103404440cb88220222064c40b0111031e2078088818b173404440bf8a0a4502005c51d001502de28f800a8163110400540af8a9e002a056c4c1001502ae25c800a81531adc00540a5800e0d4203ac00700e9020e1e6808281174a34045409f80720276297804a813704541c3866506d9026684f906b0a1e428202bc0430a5e015a048c20f0dc6133a023c21b009900de01b852f008d022e05080768007000c09b40878006255a042c003124101de001811a80df000c168406b800608ba034c0031019019e001848e80cb000c495405f80060f1202dc0032595016600188c880af000c64840518006342a027c003173901360018a948097000c58f40498006344a023c0031a89010e0018c7e807f000c462403d80062b7a01cc003165d00de0018d84806b000c5d7403380062a8a018c0031a9900b60018d8c8057000c60e402780062daa011c003185900861aa884a803b170c044400d8a36002a002d2890015000e001849b0039000e001800d008600340a980390d260014633800d13e10016028801d00720034038800506fe309450a80210ab62e9a010c7fd100e074c3988474800b0144006800f174e011c2ad4003803a126c1ac801d00060dfc03c81e306c600e400680310ffa1e640e98b628007000c00689628007007424d800d1af2234c41483631912001431e8a15007e1a4c00e8295082a14345a980030df100160068d75191235e450a855b0ff6432401f800d1af21a4c01c8cdd000a309200ec079005a00dc00e8355080a276200ec01d004600ac02b80330eaa1ff4899802d006e08ec01c800f007a14dc02f8027006a008410a804c804f009c0128228806b00dc01680a700be015c019857b04764e6c2ec8039001a01942f28021021a00d40028a5a807b00ac02b80330eaa1ff4899802d006e15ec11d939b003a029c01c8f0f109e181c969802112c208549478329021e044401e8049138601945084049909e181c010821525a61a4c8338049133611544dc40498af6) (q (ReplayFast.packedGroup 5 0x84033804b00b2001e2fc865708de32c420083c909050016340801f002100060b98001009e009c05380930046158c006400182e600fc02d8079004e008c2b48001012e02940028041010e09ac139827105661424341843902e601041bf81b31b96005c2b180bf002500160b98079004e158c2b480290042008c0a084390012068c0d2802d003600c400280c901123f02002cfbf018e42b2000c17300b601e401385630ad200a40058021004605040078007000200b400a80110032023423e80b3051e00240d181a700c2069400d80310c0a028c32d932b04ce015429d80050632252c06480c71f7d00c68528fbd0196429a00dc07701be025200cc021002a004403c802d000200a40b98569004605042b1805b004e003c00385a90082021c135827304e2372c00c801700360a448f08683002602fc27080351b3e0244046845f006e01dc0188039821e01ba01bc0992126405484480bd090d00d6010802d00fa028c6b28318802b01e40118027087100060b98079004e158c2b480290016079c0118000801701ec03f8015001100062c086b50042003c02d800b0a860004439402980f2009c00383e6803f020c956400782e6016c2bc80a1003e009c2d38131000e01a429a86bb0d92019401a806b026200e406883f3005100d603180530f3d007e0b18173013e01e40118563003e024c006401f8a26008403c80230e9e079c0b9814103961b2435d801f01420a440078037006a008402d8001013a489c6ea80d31bca05dc024808100e201341d1878f22662294103916f019e1672024c02d0a4e01dc0c58d6510fa0122005c05b0b020982004c009001502b65d4810f15b102ae011807880a703fc07e8052806300c45704095812a2e7a03ec06f005e01f2003c00709c5000e26c8002814f001c1254011800e0042052c57f0005027e003842a808b0114001409d8942000a04ac0071229024e0038ddc811f168c001408b961a000a043c2ab0005021619b800280fb001c3cc4077800e1e0a038c007136901be00389a280db1cb4001406b800e4cc2034c0072531019e0038c4880cb001c72d4061a1e6000a02ec6d90005016e34f800280b31b5c0014057800e2dba028c00700e1013e00381f0809b001c51e404b800e2dfa024c0071225010e0038b76807f1acc001403b8a7a000a01cc26d082e489a01bc00304e2092201ac00304ce09b41814033800e000c36c8071175a00d40198a411b9a4312019c9bd012e00cc5d54035800613cc06240338c16035c5c64031800e1fbc567402d800e0e52015c29b0005009e2798002804b00844ec400d849e10e41ff801b078e372c00680128047) (ReplayFast.packedGroup 4 0x1e4011805d07461e2c3c9878d0df643240568001002e14dc2b68481002a006486280c5001b2eac0068ba68033043c0198018802b005466e4019828a043c52080a1124a01b46b940178da6005634d8ba08027004401c8008802300440108ad2802300848c6400980120084007918d15a500362fd857b0a260d7c977400980420024005c0510a5e015a004c0790042004c008800b00120054006852f147d00562978b588027009403680110016004c259852f0a4602a4045802117322e54013802f018a132c3e68e788027002c05580210ec90046005802110f5002e05580090042002a006c3770541002e5d68ba10d3601bc5ad820d02f209dc3b7913321921e3c3688cdd20020a843038bab17524d8c5204009804227ca003c61300423cb43038007001217e467180788013008430786a4800f0084307800700122f4c00e800a80130024010860f000e15143098be10c0e4af47bb8277042a4a445b4400b8042183c003861317c22f4c0058a4d12e201b4315400b8ae2008430780070a8a00ac49d8827021e2eb2003c00f0c2616a430380590016001c58d400b8c0e02140b180210056184c005893917a2383c525801d104e043c5d5400b8c0e01642d480068013002430785a90c0e0084033804b0bf2338c02b852b0085002630785a90c0e))) (q (ReplayFast.packedGroup 3 0x25da005d1630b390026010800a800f00840068829000200840088009176226f434c80070076007403c807505f62902004c02100560044004821b00260f745cf80570d32001c86d8b5880130004004802100f214bc0a78a3e80130004010802b002200bc009852f0a4627640048a3e802700f433b400d82c60002004c0a9011d0006015800100420d02000c00f00420044004810f17620044004810f175a004c0088009021e00ec03c80010396008c02889bd17421a6c5ad800d19ba182c04d881302ba2902006c9bd00462e8402e8051175601b452082d90b3e0d1c29b821b001a15b2000c0090022043c02880130076) (q (ReplayFast.packedGroup 2 0xbc01180090436002c087818b088a24e2005c38b143612cc5db4009804200ac0178045021e002c3bb82f100bd0016003802500422ec40088009002601e402d800100060084016801514820214039862900090056010821b002a4b445d5401580422d6a009c021174d001e009800700422ea2009c021000e) (ReplayFast.packedGroup 1 0x76003c0068005000214bc0108b94800300040028025008e001c0008003000a004403c80210056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36982 : (runProg 6 (evenMask 217) (s36982,get4 s36982 0) p36982).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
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
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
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
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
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
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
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
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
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
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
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
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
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
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h23 h27 h28 h30 h46 h64 h79 h84 h92 h93 h99 h102 h106 h108 h116 h127
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s36982 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3861,Z6918,(R u1 Z4 1)⟩,⟨(R u65 Z840 65),(R Z5014 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R (R Z5521 u93 93) u102 102),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u126 Z2813 126),Z5998,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z247,(R Z4355 u27 27),Z7503,Z247⟩,⟨(R Z1049 u23 23),Z5255,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2030,(R (R Z5607 u102 102) u127 127),Z2030,Z2030⟩,⟨(R u121 Z2960 121),Z6180,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z436,Z4739,Z436,Z436⟩,⟨(R u84 Z1226 84),(R Z5353 u106 106),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u108 Z2293 108),(R (R Z5710 u102 102) u106 106),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3351,Z6400,Z3351,Z3351⟩⟩,⟨⟨Z621,Z4889,Z621,Z621⟩,⟨(R Z1547 u93 93),(R Z5441 u27 27),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u121 Z2544 121),(R (R Z5782 u106 106) u127 127),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3594,Z6686,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3996 u93 93),(R Z7051 u116 116),(R u65 Z30 65)⟩,⟨(R Z885 u20 20),Z5052,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u108 Z1855 108),(R (R Z5543 u93 93) u106 106),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R Z2851 u23 23),Z6040,(R Z2851 u23 23),(R Z2851 u23 23)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4405 u93 93),Z7702,(R u7 Z306 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5274 u106 106),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2074,(R Z5631 u127 127),Z2074,Z2074⟩,⟨(R u121 Z3058 121),Z6236,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z489 u106 106),(R Z4788 u102 102),(R Z489 u106 106),(R Z489 u106 106)⟩,⟨Z1288,(R (R Z5372 u102 102) u127 127),Z1288,Z1288⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5730 u102 102),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3390,Z6452,Z3390,Z3390⟩⟩,⟨⟨(R u46 Z670 46),(R Z4926 u102 102),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5464 u27 27) u106 106),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2608 u116 116),Z5829,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3663,(R Z6746 u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4197 u93 93),Z7158,(R u65 Z62 65)⟩,⟨Z909,(R (R Z5212 u27 27) u106 106),Z909,Z909⟩,⟨Z1914,(R Z5566 u93 93),Z1914,Z1914⟩,⟨Z2885,Z6084,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z339 7),(R Z4535 u102 102),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1161 71),Z5307,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2128 121),(R Z5658 u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3201 126),Z6298,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z544 u67 67) u79 79),(R (R Z4815 u93 93) u102 102),(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨(R u92 Z1376 92),Z5400,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2415,(R (R Z5746 u102 102) u127 127),Z2415,Z2415⟩,⟨Z3488,Z6514,Z3488,Z3488⟩⟩,⟨⟨(R u7 Z719 7),(R Z4961 u27 27),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1694 65),(R Z5482 u27 27),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2668,(R Z5859 u127 127),Z2668,Z2668⟩,⟨Z3757,(R Z6854 u116 116),Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z163,(R Z4275 u106 106),Z7278,Z163⟩,⟨(R u84 Z997 84),(R Z5231 u93 93),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1981 7),(R (R Z5586 u93 93) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2930 u116 116),Z6128,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨Z386,Z4624,Z386,Z386⟩,⟨(R (R Z1205 u20 20) u23 23),(R (R Z5326 u27 27) u127 127),(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,⟨(R u99 Z2226 99),Z5690,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R Z3315 u127 127),Z6350,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u92 Z580 92),(R Z4851 u102 102),(R u92 Z580 92),(R u92 Z580 92)⟩,⟨(R u92 (R u84 Z1435 84) 92),(R (R Z5424 u27 27) u93 93),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R u108 Z2485 108),(R Z5766 u106 106),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3530,Z6600,Z3530,Z3530⟩⟩,⟨⟨Z795,(R Z4991 u102 102),Z795,Z795⟩,⟨Z1735,(R Z5503 u27 27),Z1735,Z1735⟩,⟨(R (R Z2741 u54 54) u61 61),Z5960,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3818,Z6890,Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3866,Z6950,(R u1 Z12 1)⟩,⟨(R u65 Z849 65),(R Z5018 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1818,(R Z5527 u93 93),Z1818,Z1818⟩,⟨Z2826,Z6010,Z2826,Z2826⟩⟩,⟨⟨Z269,(R Z4360 u27 27),Z7531,Z269⟩,⟨Z1062,(R Z5259 u102 102),Z1062,Z1062⟩,⟨Z2041,(R Z5611 u106 106),Z2041,Z2041⟩,⟨(R u121 Z2964 121),Z6188,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z452,Z4746,Z452,Z452⟩,⟨Z1235,Z5358,Z1235,Z1235⟩,⟨(R u46 Z2299 46),(R (R Z5714 u102 102) u106 106),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3357,Z6414,Z3357,Z3357⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),Z4895,(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨Z1563,(R Z5449 u27 27),Z1563,Z1563⟩,⟨(R u121 Z2551 121),(R Z5786 u106 106),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3611,Z6708,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4056,Z7070,(R (R u65 Z34 65) u67 67)⟩,⟨(R u84 Z892 84),(R Z5194 u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1871,(R (R Z5547 u93 93) u106 106),Z1871,Z1871⟩,⟨Z2857,Z6048,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z318 71),(R Z4429 u106 106),Z7775,(R u71 Z318 71)⟩,⟨Z1107,Z5286,Z1107,Z1107⟩,⟨(R Z2078 u102 102),(R Z5642 u127 127),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3071,Z6250,Z3071,Z3071⟩⟩,⟨⟨Z497,Z4796,Z497,Z497⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5377 u106 106),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z5734 u102 102),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3425,Z6474,Z3425,Z3425⟩⟩,⟨⟨Z683,Z4940,Z683,Z683⟩,⟨(R u92 Z1637 92),(R (R Z5468 u27 27) u106 106),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨Z2613,Z5835,Z2613,Z2613⟩,⟨Z3691,Z6771,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4224,Z7194,(R u65 Z66 65)⟩,⟨(R (R (R Z938 u20 20) u23 23) u27 27),(R Z5217 u27 27),(R (R (R Z938 u20 20) u23 23) u27 27),(R (R (R Z938 u20 20) u23 23) u27 27)⟩,⟨(R Z1922 u102 102),(R (R Z5571 u93 93) u127 127),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6100,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4548 u102 102),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1169 71),(R Z5311 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u46 Z2154 46),(R (R Z5662 u102 102) u127 127),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u126 Z3208 126),Z6306,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z548,(R Z4823 u93 93),Z548,Z548⟩,⟨Z1385,(R Z5407 u127 127),Z1385,Z1385⟩,⟨Z2425,(R Z5750 u102 102),Z2425,Z2425⟩,⟨Z3498,(R Z6526 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4969 u93 93) u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R (R Z5487 u27 27) u127 127),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2674,Z5864,Z2674,Z2674⟩,⟨Z3778,(R Z6861 u116 116),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4313 u27 27) u93 93),Z7296,(R u84 Z183 84)⟩,⟨(R u84 Z1002 84),(R Z5236 u102 102),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1993 7),Z5592,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2947 57),Z6150,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4668,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1210,(R Z5332 u93 93),Z1210,Z1210⟩,⟨(R u108 Z2273 108),Z5696,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3320,Z6358,Z3320,Z3320⟩⟩,⟨⟨(R u92 Z584 92),(R Z4857 u102 102),(R u92 Z584 92),(R u92 Z584 92)⟩,⟨Z1458,(R (R Z5428 u27 27) u93 93),Z1458,Z1458⟩,⟨(R u108 Z2498 108),(R Z5770 u106 106),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3548,Z6618,Z3548,Z3548⟩⟩,⟨⟨Z800,(R Z5001 u127 127),Z800,Z800⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z5507 u27 27) u127 127),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2757,Z5968,Z2757,Z2757⟩,⟨Z3825,Z6896,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3881,Z6983,(R u1 Z17 1)⟩,⟨(R u65 Z856 65),Z5026,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1837,(R (R Z5534 u93 93) u102 102),Z1837,Z1837⟩,⟨Z2833,(R Z6022 u116 116),Z2833,Z2833⟩⟩,⟨⟨Z287,(R (R Z4379 u93 93) u102 102),(R Z7576 u116 116),Z287⟩,⟨(R Z1074 u93 93),(R Z5263 u102 102),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2052,(R Z5615 u106 106),Z2052,Z2052⟩,⟨Z3018,Z6202,Z3018,Z3018⟩⟩,⟨⟨Z459,Z4768,Z459,Z459⟩,⟨(R u57 Z1253 57),(R (R Z5363 u102 102) u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2332,(R Z5722 u102 102),Z2332,Z2332⟩,⟨Z3375,Z6430,Z3375,Z3375⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z4900 u127 127),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1584,(R (R Z5456 u27 27) u102 102),Z1584,Z1584⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z5810 u127 127),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3616,Z6717,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4080 u102 102),Z7083,(R u1 Z38 1)⟩,⟨(R u84 Z901 84),(R Z5198 u106 106),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1885,(R Z5551 u93 93),Z1885,Z1885⟩,⟨(R Z2872 u127 127),Z6056,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u71 Z326 71),Z4455,Z7803,(R u71 Z326 71)⟩,⟨Z1121,Z5290,Z1121,Z1121⟩,⟨Z2083,Z5647,Z2083,Z2083⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6272,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R Z518 u27 27),(R Z4800 u27 27),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u92 Z1326 92),(R (R Z5381 u106 106) u127 127),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z5738 u102 102),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3441,(R Z6488 u116 116),Z3441,Z3441⟩⟩,⟨⟨(R Z702 u110 110),Z4947,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1646,(R (R (R Z5472 u27 27) u106 106) u127 127),Z1646,Z1646⟩,⟨(R Z2637 u35 35),Z5850,(R Z2637 u35 35),(R Z2637 u35 35)⟩,⟨Z3713,(R Z6791 u116 116),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4248,Z7227,(R u65 Z70 65)⟩,⟨(R u84 Z945 84),(R (R Z5221 u27 27) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1928,(R Z5575 u93 93),Z1928,Z1928⟩,⟨Z2914,Z6110,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z363 71),(R Z4564 u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1175 71),(R (R Z5316 u27 27) u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2212 u44 44),(R Z5667 u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6320,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4832,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u92 (R u84 Z1422 84) 92),Z5412,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2429,(R Z5758 u106 106),Z2429,Z2429⟩,⟨Z3505,Z6570,Z3505,Z3505⟩⟩,⟨⟨Z770,(R Z4980 u102 102),Z770,Z770⟩,⟨Z1714,(R Z5495 u27 27),Z1714,Z1714⟩,⟨Z2683,(R Z5868 u127 127),Z2683,Z2683⟩,⟨Z3784,(R Z6876 u116 116),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4327 u27 27) u102 102),(R Z7375 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u92 (R u84 Z1010 84) 92),Z5242,(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R u71 Z2012 71),(R Z5599 u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2951 121),(R Z6164 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4716,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1217,Z5340,Z1217,Z1217⟩,⟨(R u108 Z2278 108),(R Z5701 u127 127),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3324,Z6370,Z3324,Z3324⟩⟩,⟨⟨(R u108 Z590 108),(R Z4863 u106 106),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5433 u27 27) u106 106),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 Z2509 57),(R Z5774 u106 106),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3564,Z6656,Z3564,Z3564⟩⟩,⟨⟨(R Z807 u79 79),(R Z5006 u102 102),(R Z807 u79 79),(R Z807 u79 79)⟩,⟨(R (R Z1764 u102 102) u106 106),(R (R Z5511 u93 93) u106 106),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2767,Z5976,Z2767,Z2767⟩,⟨Z3830,Z6901,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3885,Z7004,(R u65 Z22 65)⟩,⟨Z873,(R Z5035 u127 127),Z873,Z873⟩,⟨(R u99 Z1848 99),(R (R Z5538 u93 93) u102 102),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2842,Z6030,Z2842,Z2842⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4384 u93 93) u106 106),(R Z7641 u116 116),(R Z296 u102 102)⟩,⟨Z1079,(R Z5270 u106 106),Z1079,Z1079⟩,⟨Z2061,Z5626,Z2061,Z2061⟩,⟨(R u57 Z3029 57),Z6224,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z478,Z4781,Z478,Z478⟩,⟨(R u121 Z1271 121),(R Z5368 u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2342 u110 110),(R Z5726 u102 102),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3384,(R Z6444 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u46 Z656 46),Z4921,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R (R Z1604 u79 79) u127 127),(R (R Z5460 u27 27) u102 102),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z5822 u127 127),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3632,Z6725,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4096,Z7140,(R u1 Z42 1)⟩,⟨(R u84 Z905 84),(R Z5207 u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1895,(R Z5560 u93 93),Z1895,Z1895⟩,⟨(R Z2876 u127 127),Z6070,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4520 u102 102),(R Z7815 u116 116),(R u7 Z335 7)⟩,⟨Z1126,Z5303,Z1126,Z1126⟩,⟨(R u121 Z2121 121),(R Z5651 u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3195 126),(R Z6288 u116 116),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z535,(R Z4809 u27 27),Z535,Z535⟩,⟨(R u92 Z1370 92),Z5392,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2404,(R (R Z5742 u102 102) u127 127),Z2404,Z2404⟩,⟨Z3447,Z6502,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z710 7),(R Z4953 u27 27),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1659,(R Z5478 u27 27),Z1659,Z1659⟩,⟨(R u99 Z2658 99),Z5855,(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3742,Z6818,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4265,(R Z7263 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z952 84),(R (R Z5225 u93 93) u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1937,(R Z5581 u93 93),Z1937,Z1937⟩,⟨(R Z2926 u116 116),Z6118,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4577 u106 106),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1197,(R Z5322 u27 27),Z1197,Z1197⟩,⟨(R u108 Z2221 108),(R (R Z5671 u106 106) u127 127),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u126 Z3302 126),Z6340,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u92 Z575 92),(R Z4839 u106 106),(R u92 Z575 92),(R u92 Z575 92)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R (R (R Z5420 u27 27) u93 93) u102 102),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z5762 u106 106),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3521,Z6584,Z3521,Z3521⟩⟩,⟨⟨Z779,Z4985,Z779,Z779⟩,⟨Z1724,(R Z5499 u27 27),Z1724,Z1724⟩,⟨Z2719,(R Z5872 u127 127),Z2719,Z2719⟩,⟨Z3800,Z6886,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4345 u27 27),Z7456,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1032,(R Z5248 u106 106),Z1032,Z1032⟩,⟨(R u71 Z2019 71),(R Z5603 u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2955 121),Z6172,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4724,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1222,Z5347,Z1222,Z1222⟩,⟨(R u108 Z2288 108),Z5705,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3333,Z6392,Z3333,Z3333⟩⟩,⟨⟨Z602,Z4870,Z602,Z602⟩,⟨(R u126 Z1542 126),(R Z5437 u27 27),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2535 121),(R (R Z5778 u106 106) u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3570,Z6672,Z3570,Z3570⟩⟩,⟨⟨(R u1 Z817 1),(R Z5010 u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u99 Z1803 99),(R Z5516 u93 93),(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨(R u126 Z2800 126),Z5986,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3854,Z6909,Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3862,Z6920,(R u1 Z5 1)⟩,⟨(R u65 Z843 65),(R Z5015 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R (R Z5522 u93 93) u106 106),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R u126 Z2816 126),Z6000,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z259,(R Z4356 u27 27),(R Z7510 u116 116),Z259⟩,⟨Z1050,Z5256,Z1050,Z1050⟩,⟨Z2031,(R Z5608 u106 106),Z2031,Z2031⟩,⟨(R u121 Z2961 121),Z6182,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z440,(R Z4741 u106 106),Z440,Z440⟩,⟨(R u84 Z1227 84),Z5355,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u108 (R Z2294 u106 106) 108),(R (R Z5711 u102 102) u106 106),(R u108 (R Z2294 u106 106) 108),(R u108 (R Z2294 u106 106) 108)⟩,⟨Z3352,Z6404,Z3352,Z3352⟩⟩,⟨⟨Z623,Z4891,Z623,Z623⟩,⟨Z1553,(R (R Z5442 u27 27) u127 127),Z1553,Z1553⟩,⟨(R u121 Z2547 121),(R Z5783 u106 106),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3596,Z6688,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4007 u102 102),Z7054,(R u65 Z31 65)⟩,⟨(R Z887 u20 20),Z5054,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1857,(R (R Z5544 u93 93) u106 106),Z1857,Z1857⟩,⟨Z2852,Z6042,Z2852,Z2852⟩⟩,⟨⟨(R u7 Z308 7),(R Z4407 u93 93),(R Z7703 u116 116),(R u7 Z308 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5275 u106 106),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2075,Z5638,Z2075,Z2075⟩,⟨(R u121 Z3059 121),Z6240,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4789 u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1296,(R Z5374 u106 106),Z1296,Z1296⟩,⟨(R u62 (R u46 Z2354 46) 62),(R (R Z5731 u102 102) u127 127),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3412,Z6460,Z3412,Z3412⟩⟩,⟨⟨Z679,(R Z4927 u106 106),Z679,Z679⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5465 u27 27) u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2610 u116 116),(R Z5831 u127 127),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3670,Z6749,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4205,(R Z7172 u116 116),(R u65 Z63 65)⟩,⟨Z910,(R Z5213 u27 27),Z910,Z910⟩,⟨(R Z1919 u102 102),(R Z5567 u93 93),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2888,Z6092,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z340 7),(R Z4541 u102 102),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1163 71),Z5308,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2131 u106 106),(R Z5659 u102 102),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u126 Z3203 126),Z6300,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R (R Z4816 u93 93) u106 106),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R u92 Z1377 92),Z5403,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2417,(R Z5747 u102 102),Z2417,Z2417⟩,⟨Z3489,Z6516,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z720 7),(R Z4963 u27 27),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1695 65),(R Z5483 u27 27),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2669,Z5860,Z2669,Z2669⟩,⟨Z3763,Z6857,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4276 u106 106),(R Z7285 u116 116),(R Z164 u20 20)⟩,⟨(R u92 (R u84 Z998 84) 92),(R Z5232 u93 93),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R u7 Z1986 7),(R Z5587 u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2939 57),Z6136,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z387,Z4633,Z387,Z387⟩,⟨(R Z1206 u23 23),(R Z5328 u93 93),(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨(R u99 Z2230 99),Z5693,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3317,Z6352,Z3317,Z3317⟩⟩,⟨⟨(R u108 Z581 108),(R Z4853 u102 102),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u92 (R u84 Z1437 84) 92),(R (R Z5425 u27 27) u93 93),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R u108 Z2487 108),(R (R Z5767 u106 106) u127 127),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3545,Z6606,Z3545,Z3545⟩⟩,⟨⟨Z797,(R Z4992 u106 106),Z797,Z797⟩,⟨Z1741,(R Z5504 u27 27),Z1741,Z1741⟩,⟨(R (R Z2743 u54 54) u61 61),Z5962,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3821,Z6892,Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3868,(R Z6957 u116 116),(R u1 Z13 1)⟩,⟨(R u65 Z851 65),(R Z5019 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1830,(R Z5530 u93 93),Z1830,Z1830⟩,⟨Z2827,Z6012,Z2827,Z2827⟩⟩,⟨⟨Z270,(R (R Z4365 u27 27) u127 127),Z7534,Z270⟩,⟨(R Z1070 u93 93),(R Z5260 u102 102),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2042,(R Z5612 u106 106),Z2042,Z2042⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6190,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z453,Z4747,Z453,Z453⟩,⟨(R u57 Z1242 57),Z5360,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u46 Z2304 46),(R (R Z5715 u102 102) u106 106),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3359,Z6416,Z3359,Z3359⟩⟩,⟨⟨(R Z647 u79 79),(R Z4897 u127 127),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1569,(R Z5452 u27 27),Z1569,Z1569⟩,⟨Z2560,(R (R Z5787 u106 106) u127 127),Z2560,Z2560⟩,⟨Z3613,(R Z6710 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z35,(R Z4064 u27 27),Z7073,Z35⟩,⟨(R u84 Z894 84),Z5195,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1876,(R (R Z5548 u93 93) u106 106),Z1876,Z1876⟩,⟨Z2858,Z6050,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z321 71),(R Z4432 u106 106),Z7782,(R u71 Z321 71)⟩,⟨Z1108,Z5287,Z1108,Z1108⟩,⟨(R Z2079 u102 102),Z5643,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6252,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z500,Z4797,Z500,Z500⟩,⟨(R u92 Z1316 92),(R Z5378 u106 106),(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5735 u102 102),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3427,Z6476,Z3427,Z3427⟩⟩,⟨⟨Z689,(R Z4941 u102 102),Z689,Z689⟩,⟨(R u92 Z1638 92),(R (R Z5469 u27 27) u106 106),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨Z2620,(R Z5836 u127 127),Z2620,Z2620⟩,⟨Z3694,Z6774,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4236,(R Z7200 u116 116),(R u65 Z67 65)⟩,⟨(R (R Z940 u20 20) u23 23),(R Z5218 u27 27),(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨Z1923,(R Z5572 u93 93),Z1923,Z1923⟩,⟨(R (R Z2902 u54 54) u64 64),Z6102,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4552 u102 102) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1171 71),(R Z5312 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5664 u106 106),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6308,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z551,(R Z4824 u93 93),Z551,Z551⟩,⟨Z1386,Z5409,Z1386,Z1386⟩,⟨Z2426,(R (R Z5751 u102 102) u127 127),Z2426,Z2426⟩,⟨Z3500,(R Z6528 u116 116),Z3500,Z3500⟩⟩,⟨⟨Z758,(R Z4971 u93 93),Z758,Z758⟩,⟨(R u65 Z1703 65),(R Z5490 u27 27),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2677,(R Z5865 u127 127),Z2677,Z2677⟩,⟨Z3780,Z6869,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4316 u27 27) u93 93),Z7344,(R u84 Z186 84)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R Z5237 u106 106),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R u7 Z1997 7),Z5593,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6152,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u1 Z401 1),Z4683,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1212,(R Z5334 u93 93),Z1212,Z1212⟩,⟨(R u108 Z2274 108),(R Z5697 u127 127),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3321,Z6360,Z3321,Z3321⟩⟩,⟨⟨(R u92 Z586 92),(R (R Z4858 u102 102) u127 127),(R u92 Z586 92),(R u92 Z586 92)⟩,⟨Z1461,(R (R Z5429 u27 27) u93 93),Z1461,Z1461⟩,⟨(R u108 Z2499 108),(R Z5771 u106 106),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3550,(R Z6622 u116 116),Z3550,Z3550⟩⟩,⟨⟨Z802,(R (R Z5002 u102 102) u106 106),Z802,Z802⟩,⟨(R Z1761 u102 102),(R (R Z5508 u27 27) u127 127),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2758,Z5970,Z2758,Z2758⟩,⟨Z3827,Z6898,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3882,(R Z6990 u116 116),(R u1 Z18 1)⟩,⟨Z859,(R Z5028 u127 127),Z859,Z859⟩,⟨(R (R Z1843 u35 35) u44 44),(R (R Z5535 u93 93) u102 102),(R (R Z1843 u35 35) u44 44),(R (R Z1843 u35 35) u44 44)⟩,⟨Z2836,(R Z6024 u116 116),Z2836,Z2836⟩⟩,⟨⟨Z290,(R (R Z4380 u93 93) u102 102),Z7597,Z290⟩,⟨(R Z1075 u93 93),(R Z5265 u102 102),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2053,(R (R Z5616 u106 106) u127 127),Z2053,Z2053⟩,⟨(R u57 Z3019 57),Z6212,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z461,Z4771,Z461,Z461⟩,⟨(R u57 Z1254 57),(R Z5365 u102 102),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2334,(R Z5723 u102 102),Z2334,Z2334⟩,⟨Z3378,Z6432,Z3378,Z3378⟩⟩,⟨⟨Z652,Z4901,Z652,Z652⟩,⟨(R (R Z1600 u79 79) u93 93),(R (R Z5457 u27 27) u102 102),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R (R Z2582 u54 54) u58 58),Z5814,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3617,Z6719,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4081 u106 106),Z7084,(R u1 Z39 1)⟩,⟨(R u84 Z902 84),Z5200,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1888,(R Z5553 u93 93),Z1888,Z1888⟩,⟨(R Z2873 u127 127),Z6058,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u71 Z332 71),Z4456,(R Z7806 u116 116),(R u71 Z332 71)⟩,⟨Z1123,(R Z5291 u127 127),Z1123,Z1123⟩,⟨(R u57 Z2086 57),Z5648,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u108 (R u92 Z3116 92) 108),Z6276,(R u108 (R u92 Z3116 92) 108),(R u108 (R u92 Z3116 92) 108)⟩⟩,⟨⟨(R Z519 u27 27),(R (R Z4802 u27 27) u102 102),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u92 Z1328 92),Z5387,(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5739 u102 102),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3443,Z6492,Z3443,Z3443⟩⟩,⟨⟨(R Z703 u110 110),Z4950,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u92 Z1649 92),(R Z5475 u27 27),(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨(R u99 Z2651 99),(R Z5851 u127 127),(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3715,Z6794,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4249 u127 127),Z7229,(R u65 Z71 65)⟩,⟨(R u84 Z947 84),(R Z5222 u93 93),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u46 Z1929 46),(R Z5577 u93 93),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z2920,Z6112,Z2920,Z2920⟩⟩,⟨⟨(R u71 Z364 71),(R Z4565 u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1177,(R (R Z5317 u27 27) u106 106),Z1177,Z1177⟩,⟨(R (R Z2213 u35 35) u44 44),(R Z5668 u106 106),(R (R Z2213 u35 35) u44 44),(R (R Z2213 u35 35) u44 44)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6328,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4835,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u92 Z1423 92),(R Z5414 u127 127),(R u92 Z1423 92),(R u92 Z1423 92)⟩,⟨Z2438,(R Z5759 u106 106),Z2438,Z2438⟩,⟨Z3506,Z6572,Z3506,Z3506⟩⟩,⟨⟨Z774,(R Z4981 u106 106),Z774,Z774⟩,⟨Z1715,(R Z5496 u27 27),Z1715,Z1715⟩,⟨(R Z2688 u20 20),Z5869,(R Z2688 u20 20),(R Z2688 u20 20)⟩,⟨Z3789,(R Z6881 u116 116),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4328 u27 27) u102 102),(R Z7390 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u92 (R u84 Z1013 84) 92),Z5243,(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R u71 Z2013 71),(R Z5600 u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2952 121),Z6166,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4719 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1219 84),(R Z5341 u102 102),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 Z2285 108),Z5702,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3325,Z6380,Z3325,Z3325⟩⟩,⟨⟨(R u108 (R u92 Z591 92) 108),(R Z4865 u106 106),(R u108 (R u92 Z591 92) 108),(R u108 (R u92 Z591 92) 108)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5434 u27 27),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u57 Z2512 57),(R Z5775 u106 106),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3566,Z6664,Z3566,Z3566⟩⟩,⟨⟨(R Z809 u79 79),(R Z5007 u102 102),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨(R u99 Z1794 99),(R Z5512 u93 93),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2769,Z5978,Z2769,Z2769⟩,⟨Z3832,Z6903,Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3886,(R Z7007 u116 116),(R u65 Z23 65)⟩,⟨Z882,Z5040,Z882,Z882⟩,⟨(R u108 (R u99 Z1849 99) 108),(R (R Z5539 u93 93) u102 102),(R u108 (R u99 Z1849 99) 108),(R u108 (R u99 Z1849 99) 108)⟩,⟨(R Z2848 u23 23),Z6032,(R Z2848 u23 23),(R Z2848 u23 23)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4392 u93 93),(R Z7658 u116 116),(R Z297 u102 102)⟩,⟨Z1082,(R Z5271 u106 106),Z1082,Z1082⟩,⟨Z2062,Z5627,Z2062,Z2062⟩,⟨(R u57 Z3030 57),(R Z6226 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z483,Z4782,Z483,Z483⟩,⟨(R u121 Z1276 121),(R Z5369 u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2344 u110 110),(R Z5727 u102 102),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3385,Z6446,Z3385,Z3385⟩⟩,⟨⟨Z657,(R Z4922 u27 27),Z657,Z657⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R Z5461 u27 27) u102 102),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨Z2592,Z5824,Z2592,Z2592⟩,⟨Z3633,Z6726,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4116,Z7146,(R u1 Z43 1)⟩,⟨(R u84 Z906 84),(R (R Z5208 u27 27) u93 93),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1897,(R Z5562 u93 93),Z1897,Z1897⟩,⟨(R Z2877 u127 127),Z6072,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4521 u102 102),(R Z7835 u116 116),(R u7 Z336 7)⟩,⟨Z1127,Z5304,Z1127,Z1127⟩,⟨(R u121 Z2123 121),(R (R Z5653 u102 102) u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3197 126),Z6292,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R Z4810 u27 27),(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨(R u92 Z1372 92),Z5394,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨Z2407,(R Z5743 u102 102),Z2407,Z2407⟩,⟨Z3469,Z6504,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4955 u27 27) u102 102),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1666 1),(R Z5479 u27 27),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u99 Z2659 99),(R Z5856 u127 127),(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3754,Z6820,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4271 u102 102),Z7266,(R u7 (R u1 Z100 1) 7)⟩,⟨Z958,(R Z5226 u93 93),Z958,Z958⟩,⟨(R u46 Z1939 46),(R Z5582 u93 93),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R Z2927 u116 116),Z6120,(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4579 u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1198,(R Z5323 u27 27),Z1198,Z1198⟩,⟨(R u108 Z2222 108),Z5677,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u126 Z3304 126),(R Z6342 u116 116),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z577,Z4843,Z577,Z577⟩,⟨(R u92 (R u84 Z1429 84) 92),(R (R (R Z5421 u27 27) u93 93) u106 106),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z5763 u106 106),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3522,Z6592,Z3522,Z3522⟩⟩,⟨⟨Z780,Z4987,Z780,Z780⟩,⟨Z1726,(R Z5500 u27 27),Z1726,Z1726⟩,⟨Z2735,Z5954,Z2735,Z2735⟩,⟨Z3803,Z6887,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4347 u27 27),(R Z7459 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1044 u23 23),Z5250,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z5604 u102 102),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u121 Z2956 121),Z6174,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4732 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1223,Z5348,Z1223,Z1223⟩,⟨(R u108 (R Z2289 u106 106) 108),(R Z5706 u127 127),(R u108 (R Z2289 u106 106) 108),(R u108 (R Z2289 u106 106) 108)⟩,⟨Z3335,(R Z6394 u116 116),Z3335,Z3335⟩⟩,⟨⟨Z609,Z4873,Z609,Z609⟩,⟨(R u126 Z1544 126),(R Z5438 u27 27),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2538 121),(R Z5779 u106 106),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3589,Z6680,Z3589,Z3589⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z5011 u102 102) u127 127),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u99 Z1805 99),(R Z5517 u93 93),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u126 Z2803 126),Z5988,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3858,Z6911,Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3863,Z6934,(R u1 Z6 1)⟩,⟨(R u65 Z845 65),(R Z5016 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u99 (R Z1816 u67 67) 99),(R Z5524 u93 93),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R Z2821 u102 102),Z6006,(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨Z267,(R Z4357 u27 27),Z7513,Z267⟩,⟨Z1053,(R Z5257 u127 127),Z1053,Z1053⟩,⟨Z2033,(R Z5609 u106 106),Z2033,Z2033⟩,⟨(R u121 Z2962 121),Z6184,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z443,Z4742,Z443,Z443⟩,⟨Z1228,Z5356,Z1228,Z1228⟩,⟨Z2295,(R (R Z5712 u102 102) u106 106),Z2295,Z2295⟩,⟨Z3353,Z6406,Z3353,Z3353⟩⟩,⟨⟨Z625,Z4892,Z625,Z625⟩,⟨Z1556,(R (R Z5443 u27 27) u102 102),Z1556,Z1556⟩,⟨(R u121 Z2548 121),(R Z5784 u106 106),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3609,(R Z6702 u116 116),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4028,Z7056,(R u65 Z32 65)⟩,⟨Z889,(R Z5055 u127 127),Z889,Z889⟩,⟨(R u108 Z1859 108),(R (R Z5545 u93 93) u106 106),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2854,Z6044,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z315 7),(R Z4408 u93 93),Z7771,(R u7 Z315 7)⟩,⟨Z1103,(R (R Z5276 u106 106) u127 127),Z1103,Z1103⟩,⟨Z2076,Z5639,Z2076,Z2076⟩,⟨(R u121 Z3060 121),Z6244,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z492 u106 106),Z4793,(R Z492 u106 106),(R Z492 u106 106)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5375 u106 106),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5732 u102 102),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3413,Z6464,Z3413,Z3413⟩⟩,⟨⟨Z680,Z4929,Z680,Z680⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5466 u27 27) u106 106),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2611,Z5832,Z2611,Z2611⟩,⟨Z3672,Z6753,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4213 u106 106),Z7179,(R u65 Z64 65)⟩,⟨Z915,(R Z5214 u27 27),Z915,Z915⟩,⟨(R Z1920 u102 102),(R Z5568 u93 93),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2897,(R Z6094 u116 116),Z2897,Z2897⟩⟩,⟨⟨(R u7 Z341 7),(R Z4545 u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1165 71),(R Z5309 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u46 Z2141 46),(R Z5660 u102 102),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u126 Z3204 126),Z6302,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z546,(R Z4820 u93 93),Z546,Z546⟩,⟨Z1378,Z5405,Z1378,Z1378⟩,⟨Z2418,(R Z5748 u102 102),Z2418,Z2418⟩,⟨Z3491,Z6522,Z3491,Z3491⟩⟩,⟨⟨(R u7 Z722 7),(R Z4967 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5484 u27 27),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2671,(R Z5861 u127 127),Z2671,Z2671⟩,⟨Z3775,Z6858,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4292,Z7293,(R Z165 u20 20)⟩,⟨(R u84 Z999 84),(R (R Z5234 u93 93) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1987 7),(R Z5588 u106 106),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2941 57),Z6138,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4636,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1207 u20 20) u23 23),(R (R Z5329 u93 93) u102 102),(R (R Z1207 u20 20) u23 23),(R (R Z1207 u20 20) u23 23)⟩,⟨(R u99 Z2233 99),Z5694,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3318,Z6354,Z3318,Z3318⟩⟩,⟨⟨(R u108 (R u92 Z582 92) 108),(R Z4854 u102 102),(R u108 (R u92 Z582 92) 108),(R u108 (R u92 Z582 92) 108)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R (R Z5426 u27 27) u93 93),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨Z2489,(R Z5768 u106 106),Z2489,Z2489⟩,⟨Z3546,Z6608,Z3546,Z3546⟩⟩,⟨⟨Z798,Z4995,Z798,Z798⟩,⟨Z1754,(R (R Z5505 u27 27) u127 127),Z1754,Z1754⟩,⟨(R (R Z2744 u54 54) u61 61),Z5964,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3823,Z6893,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3875,Z6973,(R u1 Z15 1)⟩,⟨(R u65 Z853 65),(R (R Z5020 u106 106) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1831,(R (R Z5531 u93 93) u127 127),Z1831,Z1831⟩,⟨Z2828,Z6018,Z2828,Z2828⟩⟩,⟨⟨Z272,(R Z4369 u93 93),(R Z7537 u116 116),Z272⟩,⟨Z1072,(R Z5261 u102 102),Z1072,Z1072⟩,⟨Z2044,(R Z5613 u106 106),Z2044,Z2044⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6192,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z454,Z4749,Z454,Z454⟩,⟨(R u57 Z1244 57),Z5361,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2308,(R (R (R Z5716 u102 102) u106 106) u127 127),Z2308,Z2308⟩,⟨Z3372,Z6418,Z3372,Z3372⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),Z4898,(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨(R (R Z1574 u23 23) u27 27),(R (R (R Z5454 u27 27) u102 102) u106 106),(R (R Z1574 u23 23) u27 27),(R (R Z1574 u23 23) u27 27)⟩,⟨Z2564,(R (R Z5788 u106 106) u127 127),Z2564,Z2564⟩,⟨Z3614,(R Z6712 u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4065 u93 93),Z7074,(R u1 Z36 1)⟩,⟨Z895,Z5196,Z895,Z895⟩,⟨Z1879,(R (R Z5549 u93 93) u106 106),Z1879,Z1879⟩,⟨Z2863,Z6052,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z322 71),Z4437,(R Z7789 u116 116),(R u71 Z322 71)⟩,⟨Z1114,Z5288,Z1114,Z1114⟩,⟨Z2081,Z5644,Z2081,Z2081⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6260,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4798 u127 127),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u92 Z1317 92),(R Z5379 u106 106),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5736 u102 102),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3428,Z6484,Z3428,Z3428⟩⟩,⟨⟨(R Z700 u110 110),(R Z4942 u106 106),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1640,(R (R Z5470 u27 27) u106 106),Z1640,Z1640⟩,⟨(R Z2634 u35 35),Z5838,(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3696,(R Z6777 u116 116),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4240,Z7203,(R u65 Z68 65)⟩,⟨(R (R (R Z942 u20 20) u23 23) u27 27),(R Z5219 u27 27),(R (R (R Z942 u20 20) u23 23) u27 27),(R (R (R Z942 u20 20) u23 23) u27 27)⟩,⟨Z1925,(R Z5573 u93 93),Z1925,Z1925⟩,⟨(R (R Z2904 u54 54) u64 64),Z6104,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4556 u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1172 71),(R (R Z5313 u27 27) u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2189,(R Z5665 u106 106),Z2189,Z2189⟩,⟨Z3231,Z6316,Z3231,Z3231⟩⟩,⟨⟨Z557,(R Z4828 u106 106),Z557,Z557⟩,⟨Z1393,Z5410,Z1393,Z1393⟩,⟨Z2427,(R (R Z5752 u102 102) u127 127),Z2427,Z2427⟩,⟨Z3501,Z6530,Z3501,Z3501⟩⟩,⟨⟨Z764,(R Z4977 u93 93),Z764,Z764⟩,⟨(R u65 Z1704 65),(R Z5491 u27 27),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2678,Z5866,Z2678,Z2678⟩,⟨Z3782,(R Z6872 u116 116),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4317 u27 27),Z7367,(R u84 Z187 84)⟩,⟨(R u92 (R u84 Z1007 84) 92),Z5239,(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R u71 Z2007 71),(R Z5597 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2949 121),Z6160,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z404 1),Z4709,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u84 Z1213 84),(R Z5335 u93 93),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u108 Z2275 108),Z5699,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3322,Z6366,Z3322,Z3322⟩⟩,⟨⟨(R u108 (R u92 Z588 92) 108),(R Z4860 u106 106),(R u108 (R u92 Z588 92) 108),(R u108 (R u92 Z588 92) 108)⟩,⟨Z1464,(R (R (R Z5430 u27 27) u93 93) u127 127),Z1464,Z1464⟩,⟨(R Z2504 u110 110),(R Z5772 u106 106),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3551,Z6626,Z3551,Z3551⟩⟩,⟨⟨(R Z805 u79 79),(R Z5004 u102 102),(R Z805 u79 79),(R Z805 u79 79)⟩,⟨(R Z1762 u106 106),(R Z5509 u93 93),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2761,Z5972,Z2761,Z2761⟩,⟨Z3828,(R Z6899 u116 116),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3883,Z7001,(R u65 Z20 65)⟩,⟨Z864,Z5029,Z864,Z864⟩,⟨(R u99 Z1845 99),(R (R Z5536 u93 93) u102 102),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2837,Z6026,Z2837,Z2837⟩⟩,⟨⟨Z294,(R (R Z4381 u93 93) u106 106),(R Z7603 u116 116),Z294⟩,⟨Z1076,(R Z5266 u102 102),Z1076,Z1076⟩,⟨Z2054,(R Z5624 u127 127),Z2054,Z2054⟩,⟨(R u57 Z3020 57),Z6214,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z467,(R Z4773 u102 102),Z467,Z467⟩,⟨(R u121 Z1265 121),(R Z5366 u102 102),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2336,(R (R Z5724 u102 102) u127 127),Z2336,Z2336⟩,⟨Z3380,Z6440,Z3380,Z3380⟩⟩,⟨⟨Z653,(R Z4902 u127 127),Z653,Z653⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R Z5458 u27 27) u102 102),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R Z2584 u58 58),(R Z5815 u127 127),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3619,Z6720,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4083 u106 106),Z7107,(R u1 Z40 1)⟩,⟨(R u84 Z903 84),Z5205,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1893,(R Z5556 u93 93),Z1893,Z1893⟩,⟨Z2874,Z6060,Z2874,Z2874⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R Z4513 u102 102) u106 106),Z7809,(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨Z1124,Z5299,Z1124,Z1124⟩,⟨(R u57 Z2095 57),(R Z5649 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6284,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z522,(R (R Z4803 u27 27) u106 106),Z522,Z522⟩,⟨Z1339,Z5390,Z1339,Z1339⟩,⟨(R u46 Z2370 46),(R Z5740 u102 102),(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3445,Z6498,Z3445,Z3445⟩⟩,⟨⟨(R Z704 u110 110),(R Z4951 u127 127),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1652,(R Z5476 u27 27),Z1652,Z1652⟩,⟨(R u99 Z2655 99),Z5853,(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3716,Z6795,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z87,(R Z4252 u127 127),Z7260,Z87⟩,⟨(R u84 Z948 84),(R Z5223 u93 93),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1931,(R Z5578 u93 93),Z1931,Z1931⟩,⟨Z2924,Z6114,Z2924,Z2924⟩⟩,⟨⟨(R u71 Z365 71),(R Z4569 u106 106),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1182,(R Z5319 u27 27),Z1182,Z1182⟩,⟨(R u108 (R u99 Z2217 99) 108),(R Z5669 u106 106),(R u108 (R u99 Z2217 99) 108),(R u108 (R u99 Z2217 99) 108)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6330,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4837 u127 127),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u92 (R u84 Z1425 84) 92),Z5415,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R Z2449 u79 79),(R (R Z5760 u106 106) u127 127),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3517,Z6580,Z3517,Z3517⟩⟩,⟨⟨Z775,Z4982,Z775,Z775⟩,⟨Z1720,(R Z5497 u27 27),Z1720,Z1720⟩,⟨(R Z2689 u20 20),(R Z5870 u127 127),(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3795,Z6884,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4331 u27 27) u106 106),Z7435,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5246 u127 127),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z5601 u102 102),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u121 Z2953 121),Z6168,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4720 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1220 84),(R Z5342 u106 106),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u108 Z2286 108),Z5703,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3326,Z6382,Z3326,Z3326⟩⟩,⟨⟨(R u108 (R u92 Z592 92) 108),(R Z4866 u106 106),(R u108 (R u92 Z592 92) 108),(R u108 (R u92 Z592 92) 108)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5435 u27 27),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2515 57),(R Z5776 u106 106),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3568,(R Z6666 u116 116),Z3568,Z3568⟩⟩,⟨⟨Z811,(R Z5008 u102 102),Z811,Z811⟩,⟨(R u99 Z1797 99),(R Z5513 u93 93),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2770,Z5980,Z2770,Z2770⟩,⟨Z3833,Z6905,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3988,Z7042,(R u65 Z28 65)⟩,⟨Z883,(R Z5046 u127 127),Z883,Z883⟩,⟨(R u99 Z1851 99),(R (R Z5540 u93 93) u102 102),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R Z2849 u23 23),Z6034,(R Z2849 u23 23),(R Z2849 u23 23)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4396 u93 93),Z7659,(R u7 Z302 7)⟩,⟨Z1088,(R Z5272 u106 106),Z1088,Z1088⟩,⟨Z2064,Z5628,Z2064,Z2064⟩,⟨(R u57 Z3032 57),(R Z6228 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z487,(R Z4783 u127 127),Z487,Z487⟩,⟨(R u121 Z1277 121),(R Z5370 u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2345 u110 110),(R Z5728 u102 102),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3386,Z6448,Z3386,Z3386⟩⟩,⟨⟨Z663,(R Z4923 u93 93),Z663,Z663⟩,⟨Z1606,(R (R Z5462 u27 27) u102 102),Z1606,Z1606⟩,⟨Z2596,Z5825,Z2596,Z2596⟩,⟨Z3658,Z6737,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4193 u27 27),Z7147,(R u1 Z44 1)⟩,⟨Z907,(R Z5209 u27 27),Z907,Z907⟩,⟨Z1908,(R Z5563 u93 93),Z1908,Z1908⟩,⟨Z2878,Z6080,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z337 7),(R Z4524 u102 102),(R Z7846 u116 116),(R u7 Z337 7)⟩,⟨Z1128,Z5305,Z1128,Z1128⟩,⟨(R u121 Z2125 121),(R Z5656 u102 102),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3199 126),Z6294,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R (R Z4812 u27 27) u127 127),(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨(R u92 Z1373 92),Z5397,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2411,(R Z5744 u102 102),Z2411,Z2411⟩,⟨Z3471,Z6510,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4956 u27 27) u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R Z5480 u27 27) u127 127),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R Z2661 u116 116),Z5857,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3755,Z6848,Z3755,Z3755⟩⟩⟩,⟨⟨⟨Z141,(R Z4272 u102 102),Z7267,Z141⟩,⟨Z961,(R Z5227 u93 93),Z961,Z961⟩,⟨(R Z1947 u54 54),(R (R Z5583 u93 93) u127 127),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z2928,Z6124,Z2928,Z2928⟩⟩,⟨⟨(R u71 Z369 71),(R Z4583 u106 106),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1202,(R Z5324 u27 27),Z1202,Z1202⟩,⟨(R u108 (R u99 Z2223 99) 108),(R Z5686 u127 127),(R u108 (R u99 Z2223 99) 108),(R u108 (R u99 Z2223 99) 108)⟩,⟨(R u126 Z3305 126),(R Z6344 u116 116),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u92 Z578 92),Z4846,(R u92 Z578 92),(R u92 Z578 92)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R (R Z5422 u27 27) u93 93),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2454,(R Z5764 u106 106),Z2454,Z2454⟩,⟨Z3524,(R Z6594 u116 116),Z3524,Z3524⟩⟩,⟨⟨Z782,Z4989,Z782,Z782⟩,⟨Z1729,(R Z5501 u27 27),Z1729,Z1729⟩,⟨Z2738,Z5956,Z2738,Z2738⟩,⟨Z3805,Z6888,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4348 u27 27),(R Z7466 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1046 u23 23),Z5253,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z5605 u102 102),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u121 Z2957 121),Z6176,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4734,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1224,(R Z5351 u127 127),Z1224,Z1224⟩,⟨(R u108 (R Z2291 u106 106) 108),(R Z5707 u127 127),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨Z3337,(R Z6396 u116 116),Z3337,Z3337⟩⟩,⟨⟨Z615,(R Z4882 u127 127),Z615,Z615⟩,⟨(R u126 Z1545 126),(R Z5439 u27 27),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u121 Z2541 121),(R Z5780 u106 106),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3591,(R Z6682 u116 116),Z3591,Z3591⟩⟩,⟨⟨(R u1 Z823 1),(R Z5012 u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 Z1808 99),(R Z5518 u93 93),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u126 Z2807 126),Z5994,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3859,Z6912,Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3864,Z6937,(R u1 Z7 1)⟩,⟨(R u65 Z847 65),(R Z5017 u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z5526 u93 93),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨Z2825,Z6008,Z2825,Z2825⟩⟩,⟨⟨Z268,(R Z4359 u27 27),(R Z7520 u116 116),Z268⟩,⟨Z1056,(R (R Z5258 u102 102) u106 106),Z1056,Z1056⟩,⟨Z2036,(R Z5610 u106 106),Z2036,Z2036⟩,⟨(R u121 Z2963 121),Z6186,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z450,Z4745,Z450,Z450⟩,⟨Z1232,Z5357,Z1232,Z1232⟩,⟨(R u46 Z2297 46),(R (R Z5713 u102 102) u106 106),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3355,Z6408,Z3355,Z3355⟩⟩,⟨⟨Z632,(R Z4893 u127 127),Z632,Z632⟩,⟨Z1557,(R (R Z5444 u27 27) u106 106),Z1557,Z1557⟩,⟨(R u121 Z2550 121),(R (R Z5785 u106 106) u127 127),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3610,(R Z6704 u116 116),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4036,Z7057,(R u65 Z33 65)⟩,⟨(R u84 Z891 84),(R Z5056 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u108 Z1862 108),(R (R Z5546 u93 93) u106 106),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2855,Z6046,Z2855,Z2855⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R Z4416 u93 93),(R Z7774 u116 116),(R (R u7 Z317 7) u23 23)⟩,⟨Z1105,Z5283,Z1105,Z1105⟩,⟨(R Z2077 u102 102),Z5641,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R Z3069 u127 127),Z6248,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z493,Z4794,Z493,Z493⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5376 u106 106),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5733 u102 102),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3422,Z6472,Z3422,Z3422⟩⟩,⟨⟨Z681,Z4935,Z681,Z681⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5467 u27 27) u106 106),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2612 u116 116),(R Z5834 u127 127),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3689,(R Z6762 u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4221,Z7185,(R u65 Z65 65)⟩,⟨Z917,(R Z5216 u27 27),Z917,Z917⟩,⟨(R Z1921 u102 102),(R Z5569 u93 93),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z6096 u116 116),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4547 u102 102),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1167 71),Z5310,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u46 Z2143 46),(R Z5661 u102 102),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u126 Z3206 126),Z6304,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z547,(R Z4822 u93 93),Z547,Z547⟩,⟨Z1384,Z5406,Z1384,Z1384⟩,⟨Z2423,(R (R Z5749 u102 102) u127 127),Z2423,Z2423⟩,⟨Z3495,Z6524,Z3495,Z3495⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4968 u93 93) u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5485 u27 27),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2672,Z5863,Z2672,Z2672⟩,⟨Z3776,Z6860,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4300,Z7295,(R Z166 u20 20)⟩,⟨(R u92 (R u84 Z1001 84) 92),Z5235,(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R u7 Z1992 7),Z5590,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2946 57),Z6148,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4648 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1209 84),(R (R Z5330 u93 93) u106 106),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u99 Z2235 99),Z5695,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3319,Z6356,Z3319,Z3319⟩⟩,⟨⟨Z583,(R Z4856 u102 102),Z583,Z583⟩,⟨(R u92 Z1443 92),(R (R Z5427 u27 27) u93 93),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u108 Z2497 108),(R Z5769 u106 106),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3547,Z6610,Z3547,Z3547⟩⟩,⟨⟨Z799,Z4997,Z799,Z799⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5506 u27 27),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2746,Z5966,Z2746,Z2746⟩,⟨Z3824,Z6895,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3880,(R Z6980 u116 116),(R u1 Z16 1)⟩,⟨(R u65 Z854 65),Z5023,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1834,(R (R (R Z5532 u93 93) u102 102) u106 106),Z1834,Z1834⟩,⟨Z2830,Z6020,Z2830,Z2830⟩⟩,⟨⟨Z284,(R (R Z4377 u93 93) u102 102),Z7538,Z284⟩,⟨(R Z1073 u93 93),(R Z5262 u102 102),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2047,(R Z5614 u106 106),Z2047,Z2047⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6200,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z456,(R Z4750 u127 127),Z456,Z456⟩,⟨(R u57 Z1245 57),(R Z5362 u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2310,(R Z5720 u102 102),Z2310,Z2310⟩,⟨Z3373,Z6428,Z3373,Z3373⟩⟩,⟨⟨(R Z650 u93 93),Z4899,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R Z1579 u23 23) u27 27),(R (R Z5455 u27 27) u102 102),(R (R Z1579 u23 23) u27 27),(R (R Z1579 u23 23) u27 27)⟩,⟨Z2576,Z5799,Z2576,Z2576⟩,⟨Z3615,Z6713,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4069,(R Z7080 u116 116),(R u1 Z37 1)⟩,⟨Z897,(R Z5197 u102 102),Z897,Z897⟩,⟨Z1883,(R (R (R Z5550 u93 93) u106 106) u127 127),Z1883,Z1883⟩,⟨Z2864,Z6054,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z325 71),Z4449,(R Z7796 u116 116),(R u71 Z325 71)⟩,⟨Z1119,Z5289,Z1119,Z1119⟩,⟨(R Z2082 u102 102),(R Z5646 u127 127),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6264,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z515,(R (R Z4799 u27 27) u93 93),Z515,Z515⟩,⟨(R u92 Z1325 92),(R Z5380 u106 106),(R u92 Z1325 92),(R u92 Z1325 92)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R (R Z5737 u102 102) u127 127),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3437,(R Z6486 u116 116),Z3437,Z3437⟩⟩,⟨⟨(R Z701 u110 110),Z4946,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u92 Z1644 92),(R (R Z5471 u27 27) u106 106),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨Z2635,Z5844,Z2635,Z2635⟩,⟨Z3708,Z6785,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4244,Z7204,(R u65 Z69 65)⟩,⟨(R (R Z943 u23 23) u27 27),(R Z5220 u27 27),(R (R Z943 u23 23) u27 27),(R (R Z943 u23 23) u27 27)⟩,⟨(R u46 Z1926 46),(R Z5574 u93 93),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2913,Z6108,Z2913,Z2913⟩⟩,⟨⟨(R u71 Z362 71),(R Z4560 u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1174 71),(R Z5314 u27 27),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2210 u35 35) u44 44),(R Z5666 u106 106),(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6318,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4830,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u92 Z1421 92),(R Z5411 u127 127),(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨Z2428,(R Z5756 u106 106),Z2428,Z2428⟩,⟨Z3503,Z6532,Z3503,Z3503⟩⟩,⟨⟨Z768,Z4979,Z768,Z768⟩,⟨Z1712,(R Z5494 u27 27),Z1712,Z1712⟩,⟨Z2680,(R Z5867 u127 127),Z2680,Z2680⟩,⟨Z3783,Z6875,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z4319 u27 27),Z7372,(R Z189 u67 67)⟩,⟨(R u84 Z1008 84),Z5241,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u99 (R u71 Z2010 71) 99),(R (R Z5598 u102 102) u106 106),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u121 Z2950 121),(R Z6162 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4711,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1215 84),(R Z5336 u93 93),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u108 Z2277 108),Z5700,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3323,Z6368,Z3323,Z3323⟩⟩,⟨⟨(R u92 Z589 92),(R Z4862 u106 106),(R u92 Z589 92),(R u92 Z589 92)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5432 u27 27) u102 102),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2507,(R (R Z5773 u106 106) u127 127),Z2507,Z2507⟩,⟨Z3563,Z6628,Z3563,Z3563⟩⟩,⟨⟨(R Z806 u79 79),(R Z5005 u102 102),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5510 u93 93) u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2766,Z5974,Z2766,Z2766⟩,⟨Z3829,Z6900,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3884,Z7003,(R u65 Z21 65)⟩,⟨Z871,Z5034,Z871,Z871⟩,⟨(R u108 (R u99 Z1846 99) 108),(R (R Z5537 u93 93) u102 102),(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,⟨Z2839,Z6028,Z2839,Z2839⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4383 u93 93) u106 106),Z7634,(R Z295 u102 102)⟩,⟨Z1077,(R (R Z5267 u102 102) u127 127),Z1077,Z1077⟩,⟨Z2055,Z5625,Z2055,Z2055⟩,⟨(R u57 Z3021 57),Z6216,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z472,(R Z4774 u106 106),Z472,Z472⟩,⟨(R u121 Z1270 121),(R Z5367 u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2339,(R Z5725 u102 102),Z2339,Z2339⟩,⟨Z3382,(R Z6442 u116 116),Z3382,Z3382⟩⟩,⟨⟨Z654,(R Z4903 u127 127),Z654,Z654⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R Z5459 u27 27) u102 102),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R (R Z2585 u54 54) u58 58),Z5819,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3620,Z6723,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4084 u106 106),Z7137,(R u1 Z41 1)⟩,⟨(R u84 Z904 84),Z5206,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1894,(R Z5559 u93 93),Z1894,Z1894⟩,⟨(R Z2875 u127 127),Z6068,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z334,(R (R Z4516 u102 102) u106 106),(R Z7810 u116 116),Z334⟩,⟨Z1125,Z5301,Z1125,Z1125⟩,⟨(R u57 Z2097 57),Z5650,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6286 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z523,(R Z4807 u27 27),Z523,Z523⟩,⟨(R u92 Z1369 92),Z5391,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2401,(R Z5741 u102 102),Z2401,Z2401⟩,⟨Z3446,Z6500,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4952 u27 27) u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1656,(R Z5477 u27 27),Z1656,Z1656⟩,⟨(R u99 Z2656 99),Z5854,(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3722,(R Z6816 u116 116),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4256 u27 27),Z7262,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z950 84),(R (R Z5224 u93 93) u102 102),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u46 Z1935 46),(R (R Z5580 u93 93) u127 127),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R Z2925 u116 116),Z6116,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4571 u106 106),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1196,(R Z5321 u27 27),Z1196,Z1196⟩,⟨(R u108 (R u99 Z2220 99) 108),(R Z5670 u106 106),(R u108 (R u99 Z2220 99) 108),(R u108 (R u99 Z2220 99) 108)⟩,⟨(R u126 Z3301 126),Z6332,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z574,(R Z4838 u102 102),Z574,Z574⟩,⟨(R u92 Z1426 92),(R (R Z5418 u27 27) u93 93),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z5761 u106 106),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3519,Z6582,Z3519,Z3519⟩⟩,⟨⟨Z777,Z4983,Z777,Z777⟩,⟨Z1723,(R (R Z5498 u27 27) u127 127),Z1723,Z1723⟩,⟨(R Z2691 u20 20),(R Z5871 u127 127),(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z3799,Z6885,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4340 u27 27),Z7453,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1023,(R Z5247 u102 102),Z1023,Z1023⟩,⟨(R u71 Z2018 71),(R Z5602 u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2954 121),Z6170,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4721,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1221 84),Z5344,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u108 Z2287 108),(R Z5704 u127 127),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3331,Z6384,Z3331,Z3331⟩⟩,⟨⟨Z599,(R (R Z4867 u106 106) u127 127),Z599,Z599⟩,⟨(R u126 Z1541 126),(R Z5436 u27 27),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2518 57),(R Z5777 u106 106),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3569,(R Z6668 u116 116),Z3569,Z3569⟩⟩,⟨⟨(R u1 Z814 1),(R Z5009 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u99 Z1799 99),(R Z5514 u93 93),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2771,Z5984,Z2771,Z2771⟩,⟨Z3835,Z6906,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3992 u27 27),Z7048,(R u65 Z29 65)⟩,⟨Z884,(R Z5050 u127 127),Z884,Z884⟩,⟨(R u108 (R u99 Z1853 99) 108),(R (R (R Z5541 u93 93) u102 102) u127 127),(R u108 (R u99 Z1853 99) 108),(R u108 (R u99 Z1853 99) 108)⟩,⟨(R Z2850 u23 23),Z6036,(R Z2850 u23 23),(R Z2850 u23 23)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4399 u93 93),Z7699,(R u7 Z304 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5273 u106 106),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2073,Z5629,Z2073,Z2073⟩,⟨(R u121 Z3046 121),Z6232,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z488 u106 106),Z4787,(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R Z1282 u93 93),(R Z5371 u102 102),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R Z2346 u110 110),(R Z5729 u102 102),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3388,Z6450,Z3388,Z3388⟩⟩,⟨⟨(R u46 Z665 46),Z4925,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1614,(R (R (R Z5463 u27 27) u102 102) u127 127),Z1614,Z1614⟩,⟨(R Z2607 u116 116),Z5828,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3661,Z6739,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4196 u27 27),(R Z7150 u116 116),(R u1 Z45 1)⟩,⟨Z908,(R (R Z5211 u27 27) u102 102),Z908,Z908⟩,⟨Z1911,(R (R Z5565 u93 93) u127 127),Z1911,Z1911⟩,⟨Z2884,Z6082,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z338 7),(R Z4528 u102 102),(R Z7852 u116 116),(R u7 Z338 7)⟩,⟨(R u71 Z1158 71),(R Z5306 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2126 121),(R Z5657 u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3200 126),Z6296,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z543 u67 67),(R Z4814 u93 93),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u92 Z1375 92),Z5398,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2413,(R Z5745 u102 102),Z2413,Z2413⟩,⟨Z3472,Z6512,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z716 7),(R Z4959 u27 27),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1692 65),(R Z5481 u27 27),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2667,Z5858,Z2667,Z2667⟩,⟨Z3756,Z6851,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4273 u106 106),(R Z7270 u116 116),(R Z162 u20 20)⟩,⟨(R Z969 u67 67),(R Z5230 u93 93),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1977,(R Z5584 u93 93),Z1977,Z1977⟩,⟨(R Z2929 u116 116),Z6126,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4584 u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1203 u20 20) u23 23),(R Z5325 u27 27),(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨(R u108 (R u99 Z2224 99) 108),Z5688,(R u108 (R u99 Z2224 99) 108),(R u108 (R u99 Z2224 99) 108)⟩,⟨(R u126 Z3306 126),Z6348,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u108 Z579 108),(R (R Z4849 u102 102) u106 106),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u92 (R u84 Z1434 84) 92),(R (R Z5423 u27 27) u93 93),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨Z2463,(R Z5765 u106 106),Z2463,Z2463⟩,⟨Z3528,(R Z6596 u116 116),Z3528,Z3528⟩⟩,⟨⟨Z783,(R Z4990 u127 127),Z783,Z783⟩,⟨Z1732,(R (R Z5502 u27 27) u127 127),Z1732,Z1732⟩,⟨(R (R Z2740 u54 54) u61 61),Z5958,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3806,Z6889,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4349 u27 27),(R Z7488 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1047 u23 23),Z5254,(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R u71 Z2023 71),(R Z5606 u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2958 121),Z6178,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4738,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1225 84),(R Z5352 u102 102),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u108 (R Z2292 u106 106) 108),(R (R Z5709 u102 102) u106 106),(R u108 (R Z2292 u106 106) 108),(R u108 (R Z2292 u106 106) 108)⟩,⟨Z3341,Z6398,Z3341,Z3341⟩⟩,⟨⟨Z620,Z4886,Z620,Z620⟩,⟨(R u126 Z1546 126),(R Z5440 u27 27),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2542 121),(R Z5781 u106 106),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3593,(R Z6684 u116 116),Z3593,Z3593⟩⟩,⟨⟨(R u1 Z828 1),(R Z5013 u106 106),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u99 (R Z1813 u67 67) 99),(R (R Z5520 u93 93) u127 127),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R u126 Z2809 126),Z5996,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3860,Z6917,Z3860,Z3860⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36982 ok36982)
