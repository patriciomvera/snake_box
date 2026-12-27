import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s41119 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506559) (lf 7453340383171314171946) (lf 57349)) (node (lf 14966841503) (lf 774704903586414620) (lf 14966841503) (lf 14966841503)) (node (lf 4228341815) (lf 126450951569466) (lf 4228341815) (lf 4228341815)) (node (lf 61030076833839) (lf 82472499068936) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 9740205138888510980100) (lf 98960878764039) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 30239724199971) (lf 1035913684256079900) (lf 30239724199971) (lf 30239724199971)) (node (lf 98530627489893313900199942) (lf 1026940568922259546) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2105595) (lf 7305604284502109274124) (lf 2105595) (lf 2105595))) (node (node (lf 11879587985) (lf 105560230330375) (lf 11879587985) (lf 11879587985)) (node (lf 130304007577741) (lf 819754092120686644) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728659) (lf 1130534358286712852) (lf 1728659) (lf 1728659)) (node (lf 3293467) (lf 7453232284685629177876) (lf 3293467) (lf 3293467))) (node (node (lf 50029725442067) (lf 98959939239960) (lf 50029725442067) (lf 50029725442067)) (node (lf 3557187603) (lf 864791188845625398) (lf 3557187603) (lf 3557187603)) (node (lf 128108474425541) (lf 1130500274902138922) (lf 128108474425541) (lf 128108474425541)) (node (lf 3457353) (lf 96767358402586) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1597573) (lf 125353386082328) (lf 891809488611885104) (lf 1597573)) (node (lf 10805813393) (lf 810733702887145500) (lf 10805813393) (lf 10805813393)) (node (lf 1441187619047604256) (lf 105561170034752) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 202317723713616) (lf 7305649318299359805448) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 9887652990688889487364) (lf 98965107179572) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 15637733541) (lf 7084369473998944649260) (lf 15637733541) (lf 15637733541)) (node (lf 58829979639883) (lf 126451891126374) (lf 58829979639883) (lf 58829979639883)) (node (lf 3162371) (lf 747674509326467084) (lf 3162371) (lf 3162371))) (node (node (lf 12013756563) (lf 119856096297046) (lf 12013756563) (lf 12013756563)) (node (lf 7449468971) (lf 98963160514612) (lf 7449468971) (lf 7449468971)) (node (lf 6376087579) (lf 1130491477735243802) (lf 6376087579) (lf 6376087579)) (node (lf 3162411) (lf 6125012669280108625942) (lf 3162411) (lf 3162411))) (node (node (lf 981870491076804746) (lf 1035927976698888216) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 103915996995749) (lf 1026920777310191670) (lf 103915996995749) (lf 103915996995749)) (node (lf 128108608643271) (lf 138004279984176) (lf 128108608643271) (lf 128108608643271)) (node (lf 3391835) (lf 7453277327278972731424) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1409392645) (lf 85770967367708) (lf 122059079008326) (lf 1409392645)) (node (lf 12013854883) (lf 1035913683047759900) (lf 12013854883) (lf 12013854883)) (node (lf 4765294659) (lf 119852807929928) (lf 4765294659) (lf 4765294659)) (node (lf 811059) (lf 9127460872) (lf 811059) (lf 811059))) (node (node (lf 81605370723245044590002182) (lf 100062672109579) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 58827026571307) (lf 864785691287486508) (lf 58827026571307) (lf 58827026571307)) (node (lf 129755929673868) (lf 1130514566271811592) (lf 129755929673868) (lf 129755929673868)) (node (lf 3227913) (lf 1071933684510752780) (lf 3227913) (lf 3227913))) (node (node (lf 12147925139) (lf 1080989264223535204) (lf 12147925139) (lf 12147925139)) (node (lf 35737416622125) (lf 1080962874132201524) (lf 35737416622125) (lf 35737416622125)) (node (lf 6376087631) (lf 1130496975696117792) (lf 6376087631) (lf 6376087631)) (node (lf 3424565) (lf 104463671476246) (lf 3424565) (lf 3424565))) (node (node (lf 103914654638235) (lf 1026926274868150296) (lf 103914654638235) (lf 103914654638235)) (node (lf 105015642742935) (lf 1035927977907241014) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076870067985174806694) (lf 1130525565414785092) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359083) (lf 91270471270436) (lf 3359083) (lf 3359083)))) (node (node (node (lf 7231862348606289805445) (lf 819749693805658119) (lf 909831583702794302) (lf 7231862348606289805445)) (node (lf 15369281699) (lf 981870486714236956) (lf 15369281699) (lf 15369281699)) (node (lf 55530236715013) (lf 126451891093576) (lf 55530236715013) (lf 55530236715013)) (node (lf 8121147495) (lf 6493920523659648335884) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187857) (lf 7114014731) (lf 1187857) (lf 1187857)) (node (lf 24741897609229) (lf 94565114232876) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972615) (lf 1130514566540247052) (lf 14966972615) (lf 14966972615)) (node (lf 3178773) (lf 7305604288900155785236) (lf 3178773) (lf 3178773))) (node (node (lf 86871553228934) (lf 85766739034136) (lf 86871553228934) (lf 86871553228934)) (node (lf 16174686383) (lf 1026919679140855860) (lf 16174686383) (lf 16174686383)) (node (lf 7181492323) (lf 1130512369127571492) (lf 7181492323) (lf 7181492323)) (node (lf 3350935) (lf 1044946174291296278) (lf 3350935) (lf 3350935))) (node (node (lf 6375612447) (lf 1080983764853276696) (lf 6375612447) (lf 6375612447)) (node (lf 12953559213) (lf 7114129466) (lf 12953559213) (lf 12953559213)) (node (lf 16175177901) (lf 138004683096174) (lf 16175177901) (lf 16175177901)) (node (lf 3252619) (lf 104464745218086) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548869) (lf 9060286475) (lf 8781541985277836836906) (lf 548869)) (node (lf 18143888220177) (lf 8855211860285916020764) (lf 18143888220177) (lf 18143888220177)) (node (lf 106115691372719) (lf 8053932090) (lf 106115691372719) (lf 106115691372719)) (node (lf 7449927727) (lf 6125012661583527231496) (lf 7449927727) (lf 7449927727))) (node (node (lf 1138699) (lf 981883684142137396) (lf 1138699) (lf 1138699)) (node (lf 10847144912192639614982) (lf 6715425585324827770924) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 113263053914246) (lf 8855473103149164445786) (lf 113263053914246) (lf 113263053914246)) (node (lf 2105533) (lf 6051252709085342334988) (lf 2105533) (lf 2105533))) (node (node (lf 3422724115) (lf 105561169854475) (lf 3422724115) (lf 3422724115)) (node (lf 8707709976289488486564) (lf 8043600170231632674868) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1728661) (lf 1130494776001740822) (lf 1728661) (lf 1728661)) (node (lf 3211553) (lf 104463537258516) (lf 3211553) (lf 3211553))) (node (node (lf 85231410240267290920763402) (lf 981883680853491736) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 3959840787) (lf 8486367065097252634678) (lf 3959840787) (lf 3959840787)) (node (lf 1062977070778040484) (lf 1130512369530224682) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3293515) (lf 10335420442) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1204363) (lf 131950455947288) (lf 108864402407486) (lf 1204363)) (node (lf 1335331) (lf 819740899860201500) (lf 1335331) (lf 1335331)) (node (lf 106115691323553) (lf 8855419045659984740416) (lf 106115691323553) (lf 106115691323553)) (node (lf 132507192074417) (lf 6494019600652427411464) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 11611021453) (lf 100059450884107) (lf 11611021453) (lf 11611021453)) (node (lf 11879620745) (lf 8486322023603420708908) (lf 11879620745) (lf 11879620745)) (node (lf 12175328519692063694858) (lf 1130484879457419272) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 3227907) (lf 7305703363693911605260) (lf 3227907) (lf 3227907))) (node (node (lf 15944596496403) (lf 8053768203) (lf 15944596496403) (lf 15944596496403)) (node (lf 11879702699) (lf 864790090273521716) (lf 11879702699) (lf 11879702699)) (node (lf 52232909840411) (lf 1130500273828397082) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309867) (lf 7453178242589612261398) (lf 3309867) (lf 3309867))) (node (node (lf 18143888236557) (lf 105557411708952) (lf 18143888236557) (lf 18143888236557)) (node (lf 103366241173668) (lf 100063611895862) (lf 103366241173668) (lf 103366241173668)) (node (lf 131407277777063) (lf 16845979722) (lf 131407277777063) (lf 131407277777063)) (node (lf 3244383) (lf 111061412429856) (lf 3244383) (lf 3244383)))) (node (node (node (lf 4630683653) (lf 1026906483658555403) (lf 122059347443786) (lf 4630683653)) (node (lf 8338730055520019054755) (lf 864776895194464284) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13356277955) (lf 131948912230472) (lf 13356277955) (lf 13356277955)) (node (lf 2023651) (lf 7231979435594699227144) (lf 2023651) (lf 2023651))) (node (node (lf 1433745) (lf 1080963975456096310) (lf 1433745) (lf 1433745)) (node (lf 90067113590792198824411146) (lf 8486367059599694495788) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465223) (lf 1130534357481406472) (lf 5436465223) (lf 5436465223)) (node (lf 3178765) (lf 6272568606372032331796) (lf 3178765) (lf 3178765))) (node (node (lf 12147925125) (lf 126450951569415) (lf 12147925125) (lf 12147925125)) (node (lf 62126769446957) (lf 1035926877187522612) (lf 62126769446957) (lf 62126769446957)) (node (lf 14967070927) (lf 1130511269347491872) (lf 14967070927) (lf 14967070927)) (node (lf 3408183) (lf 10066984982) (lf 3408183) (lf 3408183))) (node (node (lf 88521223348365) (lf 105561169854488) (lf 88521223348365) (lf 88521223348365)) (node (lf 1107989974220161190) (lf 105557948629050) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16175145189) (lf 1130525565549002822) (lf 16175145189) (lf 16175145189)) (node (lf 3539307) (lf 11006509092) (lf 3539307) (lf 3539307)))) (node (node (node (lf 319495) (lf 981879282806915079) (lf 1044943978355015748) (lf 319495)) (node (lf 12148121765) (lf 85769960734748) (lf 12148121765) (lf 12148121765)) (node (lf 15369543875) (lf 119853881704534) (lf 15369543875) (lf 15369543875)) (node (lf 974935) (lf 7453151215494289850380) (lf 974935) (lf 974935))) (node (node (lf 5435957261) (lf 8053538823) (lf 5435957261) (lf 5435957261)) (node (lf 1351104630041640972) (lf 8855419034664868462636) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 62127843434569) (lf 1130488178797658132) (lf 62127843434569) (lf 62127843434569)) (node (lf 3211543) (lf 8781343814799604269076) (lf 3211543) (lf 3211543))) (node (node (lf 18143619768341) (lf 85769020735512) (lf 18143619768341) (lf 18143619768341)) (node (lf 16174686381) (lf 1080962874132480052) (lf 16174686381) (lf 16174686381)) (node (lf 15369789635) (lf 1130534359360454692) (lf 15369789635) (lf 15369789635)) (node (lf 3473729) (lf 6125039693076896153626) (lf 3473729) (lf 3473729))) (node (node (lf 4228112407) (lf 1080989262411497496) (lf 4228112407) (lf 4228112407)) (node (lf 12684992669) (lf 125351037157434) (lf 12684992669) (lf 12684992669)) (node (lf 1957999) (lf 76974940848136) (lf 1957999) (lf 1957999)) (node (lf 3449251) (lf 11140726822) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 286739) (lf 98959536357383) (lf 108863462883376) (lf 286739)) (node (lf 10625473221738958618640) (lf 7084360458003596869660) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 105565935550622) (lf 1035933474257174592) (lf 105565935550622) (lf 105565935550622)) (node (lf 131957436235982) (lf 7231844327605877866504) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 614411) (lf 1035926877187244043) (lf 614411) (lf 614411)) (node (lf 15503515811) (lf 810742496698466348) (lf 15503515811) (lf 15503515811)) (node (lf 1035941177349128326) (lf 1080983765390327898) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449862207) (lf 7305631306099873546252) (lf 7449862207) (lf 7449862207))) (node (node (lf 5570256915) (lf 5771952139) (lf 5570256915) (lf 5570256915)) (node (lf 8707709976289488437388) (lf 8855256909476329340980) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232641470535) (lf 1130507970141470742) (lf 52232641470535) (lf 52232641470535)) (node (lf 3326241) (lf 122055723565076) (lf 3326241) (lf 3326241))) (node (node (lf 85232590957989897410068490) (lf 1080962874132037656) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12282388643) (lf 100061330079798) (lf 12282388643) (lf 12282388643)) (node (lf 1892455) (lf 138004279935018) (lf 1892455) (lf 1892455)) (node (lf 3244369) (lf 8781541976481743814682) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1597587) (lf 9060679704) (lf 130854635290686) (lf 1597587)) (node (lf 2886000675) (lf 819740901202378780) (lf 2886000675) (lf 2886000675)) (node (lf 141300197630113) (lf 8855464081656258527296) (lf 141300197630113) (lf 141300197630113)) (node (lf 9445818464107210014896) (lf 7231916385199915925512) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 11611119757) (lf 100064618528822) (lf 11611119757) (lf 11611119757)) (node (lf 96768164659336) (lf 94562832302124) (lf 96768164659336) (lf 96768164659336)) (node (lf 14698504387) (lf 1130493675550572552) (lf 14698504387) (lf 14698504387)) (node (lf 3350935) (lf 111060070252556) (lf 3350935) (lf 3350935))) (node (node (lf 29139004497941) (lf 1035947767908483083) (lf 29139004497941) (lf 29139004497941)) (node (lf 11745452199) (lf 864790091615698996) (lf 11745452199) (lf 11745452199)) (node (lf 1126021967331868874) (lf 1130512368456482842) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3457325) (lf 6493992586751244533782) (lf 3457325) (lf 3457325))) (node (node (lf 1946378253) (lf 125351036928024) (lf 1946378253) (lf 1946378253)) (node (lf 103366241058964) (lf 8855419040162426601526) (lf 103366241058964) (lf 103366241058964)) (node (lf 131407143526567) (lf 16846274670) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391845) (lf 7305793446681575456800) (lf 3391845) (lf 3391845)))) (node (node (node (lf 11074084997) (lf 85769020735499) (lf 15972810832) (lf 11074084997)) (node (lf 55528894275619) (lf 864776897476165660) (lf 55528894275619) (lf 55528894275619)) (node (lf 13624729795) (lf 1080983764853276744) (lf 13624729795) (lf 13624729795)) (node (lf 2056403) (lf 1044939576281907208) (lf 2056403) (lf 2056403))) (node (node (lf 1695883) (lf 9060286522) (lf 1695883) (lf 1695883)) (node (lf 783720904639398026) (lf 94563771940908) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6375989323) (lf 1130491476795719692) (lf 6375989323) (lf 6375989323)) (node (lf 3293453) (lf 7453160227091591118868) (lf 3293453) (lf 3293453))) (node (node (lf 47830836387863) (lf 126453166309478) (lf 47830836387863) (lf 47830836387863)) (node (lf 11216124835161333678124) (lf 8412697181293080428596) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1826977) (lf 1130525562998865952) (lf 1826977) (lf 1826977)) (node (lf 3359035) (lf 7453340372176197894166) (lf 3359035) (lf 3359035))) (node (node (lf 846764701413228692) (lf 7114129432) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 9076653868811560468630) (lf 1035933474257109050) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 58830516477995) (lf 1130525565817438282) (lf 58830516477995) (lf 58830516477995)) (node (lf 3408241) (lf 7453367401470543560740) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1368199) (lf 1035922481624170540) (lf 909835981749305414) (lf 1368199)) (node (lf 15369412773) (lf 8855419025868775440412) (lf 15369412773) (lf 15369412773)) (node (lf 1630279) (lf 1080989262411497558) (lf 1630279) (lf 1630279)) (node (lf 7986667575) (lf 6493929530858903093260) (lf 7986667575) (lf 7986667575))) (node (node (lf 3288604689) (lf 105562176553024) (lf 3288604689) (lf 3288604689)) (node (lf 97318390292621) (lf 8855464070661142249516) (lf 97318390292621) (lf 97318390292621)) (node (lf 1513271052884099088) (lf 1130496974890811412) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 3326231) (lf 7010483405318030360596) (lf 3326231) (lf 3326231))) (node (node (lf 10330320810210796666888) (lf 94561892663320) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 16174817457) (lf 100060390441014) (lf 16174817457) (lf 16174817457)) (node (lf 1035953273856082082) (lf 1130507971215212582) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3195205) (lf 7305631313796454940698) (lf 3195205) (lf 3195205))) (node (node (lf 10805829783) (lf 126451891093528) (lf 10805829783) (lf 10805829783)) (node (lf 35738356244527) (lf 1035947767908483130) (lf 35738356244527) (lf 35738356244527)) (node (lf 62129856929839) (lf 6051198663690790535176) (lf 62129856929839) (lf 62129856929839)) (node (lf 3187075) (lf 7453340380972290916390) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1106053) (lf 9060286488) (lf 7453340386469849055280) (lf 1106053)) (node (lf 106113677910173) (lf 8412526031313100505116) (lf 106113677910173) (lf 106113677910173)) (node (lf 1581121) (lf 1026926274868330560) (lf 1581121) (lf 1581121)) (node (lf 1080995317645164718) (lf 6272631650169745866760) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1663115) (lf 98965375500340) (lf 1663115) (lf 1663115)) (node (lf 127005875298467) (lf 810742498040643628) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535120437257) (lf 1080989262411546724) (lf 44535120437257) (lf 44535120437257)) (node (lf 210014103650366) (lf 6494001588452941152268) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 14161191059) (lf 8053653511) (lf 14161191059) (lf 14161191059)) (node (lf 4228259887) (lf 98961818337332) (lf 4228259887) (lf 4228259887)) (node (lf 12618104419007622332438) (lf 137998776270870) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3211559) (lf 7453376399873705295892) (lf 3211559) (lf 3211559))) (node (node (lf 120407194820755) (lf 100060390408216) (lf 120407194820755) (lf 120407194820755)) (node (lf 169328347856932) (lf 100062672257078) (lf 169328347856932) (lf 169328347856932)) (node (lf 13208400242012121219142) (lf 1130512369932877872) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3359063) (lf 6494019613846566944800) (lf 3359063) (lf 3359063)))) (node (node (node (lf 872488965) (lf 819740903416971292) (lf 15570862148) (lf 872488965)) (node (lf 11476967587) (lf 85766739279900) (lf 11476967587) (lf 11476967587)) (node (lf 9445602264933595480224) (lf 1035933475465379904) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1153054011597586608) (lf 104462731952136) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 385035) (lf 1026920779659116598) (lf 385035) (lf 385035)) (node (lf 127555161342088) (lf 1035922479140782124) (lf 127555161342088) (lf 127555161342088)) (node (lf 15906414733) (lf 16845438984) (lf 15906414733) (lf 15906414733)) (node (lf 3547567) (lf 7453367388276404027404) (lf 3547567) (lf 3547567))) (node (node (lf 10182836929063844724740) (lf 1035953265466703883) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16040452263) (lf 981883680853655604) (lf 16040452263) (lf 16040452263)) (node (lf 745501) (lf 138004279803930) (lf 745501) (lf 745501)) (node (lf 3244337) (lf 93468555034646) (lf 3244337) (lf 3244337))) (node (node (lf 1946329101) (lf 8053538840) (lf 1946329101) (lf 1946329101)) (node (lf 11437512784544503578646) (lf 8855464076158700388406) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9076870068535266394278) (lf 138001460625470) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359079) (lf 8781541979780278698016) (lf 3359079) (lf 3359079)))) (node (node (node (lf 13221601413) (lf 85770967646236) (lf 882809985938522174) (lf 13221601413)) (node (lf 10773132750418740527108) (lf 1026906483658915868) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15235375299) (lf 1080989262411497544) (lf 15235375299) (lf 15235375299)) (node (lf 1728691) (lf 127552476282888) (lf 1728691) (lf 1728691))) (node (node (lf 1433759) (lf 119856096297018) (lf 1433759) (lf 1433759)) (node (lf 95668988559498) (lf 1080958476085690412) (lf 95668988559498) (lf 95668988559498)) (node (lf 7449862223) (lf 1130500272888872972) (lf 7449862223) (lf 7449862223)) (node (lf 3244303) (lf 6125012668180596998164) (lf 3244303) (lf 3244303))) (node (node (lf 84023517546404981246148614) (lf 131949449314315) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11216124835161333661712) (lf 981883682867068980) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 6913040483) (lf 1130496975964553252) (lf 6913040483) (lf 6913040483)) (node (lf 3522875) (lf 7453376400973216923670) (lf 3522875) (lf 3522875))) (node (node (lf 1302559) (lf 7114244120) (lf 1302559) (lf 1302559)) (node (lf 1414164371814563866) (lf 5771952186) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1630361895557480490) (lf 16846225488) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3359091) (lf 93469628776486) (lf 3359091) (lf 3359091)))) (node (node (node (lf 40133852209157) (lf 94567329103916) (lf 130857453862992) (lf 40133852209157)) (node (lf 125905692565637) (lf 8855464061865049227292) (lf 125905692565637) (lf 125905692565637)) (node (lf 56630151028807) (lf 126451891093590) (lf 56630151028807) (lf 56630151028807)) (node (lf 25233924214) (lf 6272586616372495335436) (lf 25233924214) (lf 25233924214))) (node (node (lf 10805715085) (lf 105562445103168) (lf 10805715085) (lf 10805715085)) (node (lf 130303739125901) (lf 1035922480349102124) (lf 130303739125901) (lf 130303739125901)) (node (lf 5839151171) (lf 1130512368053829652) (lf 5839151171) (lf 5839151171)) (node (lf 3162395) (lf 6272631656766815633428) (lf 3162395) (lf 3162395))) (node (node (lf 1261025489527668744) (lf 94565113888792) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1466419) (lf 1035927976698921014) (lf 1466419) (lf 1466419)) (node (lf 195719848542244) (lf 137999850012710) (lf 195719848542244) (lf 195719848542244)) (node (lf 3227975) (lf 91269800181786) (lf 3227975) (lf 3227975))) (node (node (lf 12819095707) (lf 6715389547731715719196) (lf 12819095707) (lf 12819095707)) (node (lf 4362592311) (lf 1035953265466703930) (lf 4362592311) (lf 4362592311)) (node (lf 7584211023) (lf 7305577260705321746440) (lf 7584211023) (lf 7584211023)) (node (lf 3383707) (lf 108863060230186) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 90117) (lf 3539327) (lf 1044939578563608618) (lf 90117)) (node (lf 8191210140627843104918) (lf 8412490002516081475612) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4228341807) (lf 1080990361923141690) (lf 4228341807) (lf 4228341807)) (node (lf 7449960527) (lf 7231799291609604079624) (lf 7449960527) (lf 7449960527))) (node (node (lf 9740205143287027277830) (lf 98965106786356) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 56628540137507) (lf 1080949679992946716) (lf 56628540137507) (lf 56628540137507)) (node (lf 98531217785703672605851654) (lf 8855464095949909688410) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056429) (lf 7453178237092054122508) (lf 2056429) (lf 2056429))) (node (node (lf 1204243) (lf 105560230330379) (lf 1204243) (lf 1204243)) (node (lf 103915460010125) (lf 7084369478396991160372) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698569923) (lf 1130488178931875862) (lf 14698569923) (lf 14698569923)) (node (lf 3326235) (lf 8781397857995132813332) (lf 3326235) (lf 3326235))) (node (node (lf 50031738724379) (lf 864790088797028376) (lf 50031738724379) (lf 50031738724379)) (node (lf 3959873587) (lf 864791189785149494) (lf 3959873587) (lf 3959873587)) (node (lf 125909316706469) (lf 16845717546) (lf 125909316706469) (lf 125909316706469)) (node (lf 3162443) (lf 7453277323980437848090) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1204359) (lf 125353654517784) (lf 8191264192615101841456) (lf 1204359)) (node (lf 12953329821) (lf 819740897981153308) (lf 12953329821) (lf 12953329821)) (node (lf 175926222913568) (lf 8412697187890150195264) (lf 175926222913568) (lf 175926222913568)) (node (lf 202317723713584) (lf 738665111048454152) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 9887652997286160605194) (lf 98964099989515) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 11879637129) (lf 819749695013699628) (lf 11879637129) (lf 11879637129)) (node (lf 58829979607107) (lf 1080990362460094566) (lf 58829979607107) (lf 58829979607107)) (node (lf 3187075) (lf 8781397853597086302220) (lf 3187075) (lf 3187075))) (node (node (lf 14161240211) (lf 125351037157387) (lf 14161240211) (lf 14161240211)) (node (lf 4228243495) (lf 1080962874132086836) (lf 4228243495) (lf 4228243495)) (node (lf 6107586635) (lf 1130493676758532122) (lf 6107586635) (lf 6107586635)) (node (lf 3195179) (lf 6272586621870053474326) (lf 3195179) (lf 3195179))) (node (node (lf 981871590588432522) (lf 100062672109592) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 103915996995733) (lf 1035927976699150390) (lf 103915996995733) (lf 103915996995733)) (node (lf 128108608643239) (lf 1130534360165761072) (lf 128108608643239) (lf 128108608643239)) (node (lf 3178845) (lf 104464342564896) (lf 3178845) (lf 3178845)))) (node (node (node (lf 2483134469) (lf 981870486713761799) (lf 15570878534) (lf 2483134469)) (node (lf 15235080355) (lf 85769020981276) (lf 15235080355) (lf 15235080355)) (node (lf 5033730115) (lf 125351037157448) (lf 5033730115) (lf 5033730115)) (node (lf 679987) (lf 122054918258696) (lf 679987) (lf 679987))) (node (node (lf 1187979) (lf 100064887128118) (lf 1187979) (lf 1187979)) (node (lf 58826892337187) (lf 864785692227010604) (lf 58826892337187) (lf 58826892337187)) (node (lf 15839297676) (lf 137997836746760) (lf 15839297676) (lf 15839297676)) (node (lf 3260681) (lf 1071984264059142156) (lf 3260681) (lf 3260681))) (node (node (lf 99516339626117) (lf 125352379449351) (lf 99516339626117) (lf 99516339626117)) (node (lf 62125695688749) (lf 98964100153396) (lf 62125695688749) (lf 62125695688749)) (node (lf 6376054863) (lf 1130500274231050272) (lf 6376054863) (lf 6376054863)) (node (lf 3473717) (lf 107762206408726) (lf 3473717) (lf 3473717))) (node (node (lf 86322065875085) (lf 1035933474257109016) (lf 86322065875085) (lf 86322065875085)) (node (lf 135802505322663) (lf 1080963973644107830) (lf 135802505322663) (lf 135802505322663)) (node (lf 132506789404901) (lf 1130534361507938372) (lf 132506789404901) (lf 132506789404901)) (node (lf 3391851) (lf 93469494558756) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1105927) (lf 94561892663303) (lf 8191264200311683235902) (lf 1105927)) (node (lf 99517413499043) (lf 1026906483659030556) (lf 99517413499043) (lf 99517413499043)) (node (lf 1459205866317692932) (lf 131948912394312) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 8121147479) (lf 81373255860236) (lf 8121147479) (lf 8121147479))) (node (node (lf 1140957193) (lf 9329000506) (lf 1140957193) (lf 1140957193)) (node (lf 26941055082509) (lf 94566053756972) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714439) (lf 137998105182220) (lf 16040714439) (lf 16040714439)) (node (lf 3195157) (lf 7453178241490100633620) (lf 3195157) (lf 3195157))) (node (node (lf 100065692762246) (lf 981870486713761816) (lf 100065692762246) (lf 100065692762246)) (node (lf 132504104607919) (lf 1035926877456089140) (lf 132504104607919) (lf 132504104607919)) (node (lf 6913024067) (lf 1130514568150859812) (lf 6913024067) (lf 6913024067)) (node (lf 3375425) (lf 127553415806998) (lf 3375425) (lf 3375425))) (node (node (lf 2080595991) (lf 119854821228568) (lf 2080595991) (lf 2080595991)) (node (lf 12953559197) (lf 131948912115770) (lf 12953559197) (lf 12953559197)) (node (lf 1941733) (lf 6051162634893771505672) (lf 1941733) (lf 1941733)) (node (lf 3375481) (lf 107763280150566) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 155655) (lf 85770966892568) (lf 8191264189316566958122) (lf 155655)) (node (lf 35736342732825) (lf 774704905868115996) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115691372703) (lf 131949449314362) (lf 106115691372703) (lf 106115691372703)) (node (lf 110620845065368920025317422) (lf 84671522357256) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 106507) (lf 1026919677798285323) (lf 106507) (lf 106507)) (node (lf 10847144912193109417990) (lf 810742494819418156) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1035941177349128326) (lf 1035947769116541018) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1941693) (lf 6493974566855176880140) (lf 1941693) (lf 1941693))) (node (node (lf 5570207763) (lf 105562445381696) (lf 5570207763) (lf 5570207763)) (node (lf 8707655931444491223180) (lf 8412535051706494795828) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14161584277) (lf 1130496975025029142) (lf 14161584277) (lf 14161584277)) (node (lf 3244321) (lf 108861583835156) (lf 3244321) (lf 3244321))) (node (node (lf 85232590831888008332066826) (lf 1026919677798285336) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12282405043) (lf 864791191127326774) (lf 12282405043) (lf 12282405043)) (node (lf 1044961022799544484) (lf 1130514568553513002) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3342667) (lf 15570518042) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1335435) (lf 131948911722507) (lf 111063425695806) (lf 1335435)) (node (lf 2617548835) (lf 8043600157037493141532) (lf 2617548835) (lf 2617548835)) (node (lf 141300197744817) (lf 981890279936835648) (lf 141300197744817) (lf 141300197744817)) (node (lf 132507057856689) (lf 93467615510536) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 95118293049477) (lf 100060390408199) (lf 95118293049477) (lf 95118293049477)) (node (lf 15637815461) (lf 819749697295401004) (lf 15637815461) (lf 15637815461)) (node (lf 99740291233317385788735498) (lf 1130485978969063432) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 3252619) (lf 7453277316283856453644) (lf 3252619) (lf 3252619))) (node (node (lf 29138736029715) (lf 1026940570868416602) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879702695) (lf 8043645206227906461748) (lf 11879702695) (lf 11879702695)) (node (lf 12765570287405265141786) (lf 16845586458) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3375405) (lf 6125039690877872898070) (lf 3375405) (lf 3375405))) (node (node (lf 2214830107) (lf 4832313368) (lf 2214830107) (lf 2214830107)) (node (lf 103366241173652) (lf 8412697182392592056374) (lf 103366241173652) (lf 103366241173652)) (node (lf 135805324288199) (lf 2056272) (lf 135805324288199) (lf 135805324288199)) (node (lf 3318163) (lf 10738073632) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630814725) (lf 1026906486276390940) (lf 15570911306) (lf 4630814725)) (node (lf 1351717) (lf 864776896133988380) (lf 1351717) (lf 1351717)) (node (lf 13624713411) (lf 8053768264) (lf 13624713411) (lf 13624713411)) (node (lf 2023635) (lf 7305766411889671651336) (lf 2023635) (lf 2023635))) (node (node (lf 1695889) (lf 100064618807350) (lf 1695889) (lf 1695889)) (node (lf 90068884478223274941366282) (lf 864785693569187884) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6376005711) (lf 1130484879725854732) (lf 6376005711) (lf 6376005711)) (node (lf 3195149) (lf 6493929535256949604372) (lf 3195149) (lf 3195149))) (node (node (lf 810733704834072708) (lf 126452897759334) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 62125695672337) (lf 98963160743988) (lf 62125695672337) (lf 62125695672337)) (node (lf 14967070879) (lf 1130512368859136032) (lf 14967070879) (lf 14967070879)) (node (lf 3424567) (lf 122055857782806) (lf 3424567) (lf 3424567))) (node (node (lf 103914654638221) (lf 119852807815192) (lf 103914654638221) (lf 103914654638221)) (node (lf 1107989974220161174) (lf 105558888153146) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 131957033582820) (lf 138004280164422) (lf 131957033582820) (lf 131957033582820)) (node (lf 3244399) (lf 15570599972) (lf 3244399) (lf 3244399)))) (node (node (node (lf 581639) (lf 981879286095626284) (lf 1044946177378304068) (lf 581639)) (node (lf 11611185285) (lf 8412697168098940895260) (lf 11611185285) (lf 11611185285)) (node (lf 1876165) (lf 1080983764853276758) (lf 1876165) (lf 1876165)) (node (lf 974903) (lf 666609716033650700) (lf 974903) (lf 974903))) (node (node (lf 2214731785) (lf 8053538827) (lf 2214731785) (lf 2214731785)) (node (lf 1351106279510409228) (lf 981879284820557868) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 62127843385361) (lf 1130491477332590612) (lf 62127843385361) (lf 62127843385361)) (node (lf 3227927) (lf 6051252713483388846100) (lf 3227927) (lf 3227927))) (node (node (lf 13745439023113) (lf 85769960259608) (lf 13745439023113) (lf 13745439023113)) (node (lf 132504104607917) (lf 98964100431924) (lf 132504104607917) (lf 132504104607917)) (node (lf 15369789603) (lf 1130496976098770982) (lf 15369789603) (lf 15369789603)) (node (lf 3522881) (lf 6493974574551758274586) (lf 3522881) (lf 3522881))) (node (node (lf 6375596055) (lf 125352379449368) (lf 6375596055) (lf 6375596055)) (node (lf 864795044384964764) (lf 7114244154) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 62129856929895) (lf 7453115184498247565320) (lf 62129856929895) (lf 62129856929895)) (node (lf 3473785) (lf 122056931524646) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 548883) (lf 98959536357387) (lf 111062486171696) (lf 548883)) (node (lf 10625612834976808796176) (lf 810733699665920028) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 105565935485086) (lf 105560230395968) (lf 105565935485086) (lf 105565935485086)) (node (lf 131957436235950) (lf 7305631303900850290696) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1155211) (lf 98963160465415) (lf 1155211) (lf 1155211)) (node (lf 12282355879) (lf 8043591158634331406380) (lf 12282355879) (lf 12282355879)) (node (lf 44535120453701) (lf 1035953265735155812) (lf 44535120453701) (lf 44535120453701)) (node (lf 210014640652382) (lf 7453205258689818394636) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10134659219) (lf 119856096297032) (lf 10134659219) (lf 10134659219)) (node (lf 1433647) (lf 819754096281436212) (lf 1433647) (lf 1433647)) (node (lf 52232641372183) (lf 1130511268676403222) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195173) (lf 15570468884) (lf 3195173) (lf 3195173))) (node (node (lf 87421711769747) (lf 98964099989528) (lf 87421711769747) (lf 87421711769747)) (node (lf 12282388627) (lf 981884780365283382) (lf 12282388627) (lf 12282388627)) (node (lf 61029808365639) (lf 1130534359763107882) (lf 61029808365639) (lf 61029808365639)) (node (lf 3260753) (lf 91270202834976) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1597603) (lf 9329115160) (lf 108864805060676) (lf 1597603)) (node (lf 3422871587) (lf 8855256896282189807644) (lf 3422871587) (lf 3422871587)) (node (lf 869299194305052832) (lf 1026926276210622528) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1085498367919587504) (lf 7305703361494888349704) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 6346382602072256233604) (lf 100061329932299) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 127555161342116) (lf 94563771826220) (lf 127555161342116) (lf 127555161342116)) (node (lf 981897982089117834) (lf 1130494775062216712) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 3449251) (lf 9395896332) (lf 3449251) (lf 3449251))) (node (node (lf 29138736029701) (lf 119853881704455) (lf 29138736029701) (lf 29138736029701)) (node (lf 12819226795) (lf 8855301945472603127860) (lf 12819226795) (lf 12819226795)) (node (lf 1126021967331868826) (lf 1130514567479771162) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3522861) (lf 7453223278585886048278) (lf 3522861) (lf 3522861))) (node (node (lf 18143888187405) (lf 126450682773528) (lf 18143888187405) (lf 18143888187405)) (node (lf 1499191) (lf 981884782378696758) (lf 1499191) (lf 1499191)) (node (lf 135805726941351) (lf 1130511271360757822) (lf 135805726941351) (lf 135805726941351)) (node (lf 3424613) (lf 882793493264105504) (lf 3424613) (lf 3424613)))) (node (node (node (lf 13221568645) (lf 85771235967004) (lf 15571075166) (lf 13221568645)) (node (lf 55528894341157) (lf 8855301932278463594524) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161600707) (lf 119854821228616) (lf 14161600707) (lf 14161600707)) (node (lf 2056371) (lf 1044942874816839688) (lf 2056371) (lf 2056371))) (node (node (lf 1302663) (lf 4832313355) (lf 1302663) (lf 1302663)) (node (lf 783720904639398026) (lf 1026915279751938092) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449731147) (lf 1130493675819008012) (lf 7449731147) (lf 7449731147)) (node (lf 3326221) (lf 675621313334919188) (lf 3326221) (lf 3326221))) (node (node (lf 47832447000599) (lf 131948912394247) (lf 47832447000599) (lf 47832447000599)) (node (lf 11216124826914795126800) (lf 8486484157588052852788) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 2105505) (lf 138004279853088) (lf 2105505) (lf 2105505)) (node (lf 3391803) (lf 1044939577221431318) (lf 3391803) (lf 3391803))) (node (node (lf 846764701413228684) (lf 131948912115736) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 34638576050203) (lf 105560230330426) (lf 34638576050203) (lf 34638576050203)) (node (lf 1630363545429098570) (lf 138004280197194) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3441009) (lf 882795692287361060) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1630343) (lf 94565113888779) (lf 999907975236288582) (lf 1630343)) (node (lf 15369281669) (lf 981870488727535644) (lf 15369281669) (lf 15369281669)) (node (lf 47833655337027) (lf 125352379449430) (lf 47833655337027) (lf 47833655337027)) (node (lf 16577781943) (lf 82472767504396) (lf 16577781943) (lf 16577781943))) (node (node (lf 5436088337) (lf 105557948629003) (lf 5436088337) (lf 5436088337)) (node (lf 103915460059301) (lf 1026915281094344748) (lf 103915460059301) (lf 103915460059301)) (node (lf 12396716465226540187664) (lf 1130500273425743892) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 3375385) (lf 7305631310497920057364) (lf 3375385) (lf 3375385))) (node (node (lf 1261025489527685140) (lf 94562832187416) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 16174686353) (lf 100061329965110) (lf 16174686353) (lf 16174686353)) (node (lf 1876069) (lf 1130511269750145062) (lf 1876069) (lf 1876069)) (node (lf 3227973) (lf 7453205266386399789082) (lf 3227973) (lf 3227973))) (node (node (lf 12819112095) (lf 131948912394264) (lf 12819112095) (lf 12819112095)) (node (lf 4362592315) (lf 119853881704506) (lf 4362592315) (lf 4362592315)) (node (lf 7584211047) (lf 6272559592575707807752) (lf 7584211047) (lf 7584211047)) (node (lf 3219847) (lf 8191264187117543702566) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138821) (lf 4832034827) (lf 7305793455477668479024) (lf 1138821)) (node (lf 10805829789) (lf 8486313007608072929308) (lf 10805829789) (lf 10805829789)) (node (lf 35738356162593) (lf 1035933474257289280) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407076245678) (lf 6493992579054663139336) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1155085) (lf 1080962874132037639) (lf 1155085) (lf 1155085)) (node (lf 8486322024707295297670) (lf 8855247897879028072492) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1477224663142154308) (lf 125352379498596) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 2105585) (lf 91268860657676) (lf 2105585) (lf 2105585))) (node (node (lf 10403111059) (lf 9060679752) (lf 10403111059) (lf 10403111059)) (node (lf 7449485359) (lf 981883680853540916) (lf 7449485359) (lf 7449485359)) (node (lf 12618104422856248573974) (lf 1130525562327777302) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3227943) (lf 1044943975133790228) (lf 3227943) (lf 3227943))) (node (node (lf 711654513434574986) (lf 100061329932312) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 169328347856916) (lf 1080963973643829302) (lf 169328347856916) (lf 169328347856916)) (node (lf 13208400242012121219110) (lf 1130514568956166192) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3408215) (lf 7453250305681208459296) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1409359877) (lf 85765799510023) (lf 130855037943876) (lf 1409359877)) (node (lf 12013838499) (lf 85767678803996) (lf 12013838499) (lf 12013838499)) (node (lf 1153027620231053472) (lf 1080969471202246720) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 974947) (lf 107761266884616) (lf 974947) (lf 974947))) (node (node (lf 253959) (lf 1026920777309929483) (lf 253959) (lf 253959)) (node (lf 127555161325704) (lf 94565114003500) (lf 127555161325704) (lf 127555161325704)) (node (lf 15839346884) (lf 1130507969201946632) (lf 15839346884) (lf 15839346884)) (node (lf 3383707) (lf 7453376395475658784780) (lf 3383707) (lf 3383707))) (node (node (lf 10182836931262867980292) (lf 125351439925259) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16040583343) (lf 1026919677798449204) (lf 16040583343) (lf 16040583343)) (node (lf 23354621980) (lf 1130534358689366042) (lf 23354621980) (lf 23354621980)) (node (lf 3309873) (lf 7453250300183650320406) (lf 3309873) (lf 3309873))) (node (node (lf 10477894764999764770828) (lf 105557948629016) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 11437512780695877238806) (lf 1026920778652483638) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8781695141208057757862) (lf 1130525565012131902) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3408231) (lf 909815091028377632) (lf 3408231) (lf 3408231)))) (node (node (node (lf 11074183301) (lf 85769960259595) (lf 1044942878440718398) (lf 11074183301)) (node (lf 10773348923200854310916) (lf 85769021095964) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8338874188302428700867) (lf 125352379449416) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1126035161941164210) (lf 1071984263790706696) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1695903) (lf 125351036928011) (lf 1695903) (lf 1695903)) (node (lf 1417261) (lf 94566053642284) (lf 1417261) (lf 1417261)) (node (lf 13893198023) (lf 16845471756) (lf 13893198023) (lf 13893198023)) (node (lf 3260687) (lf 6493947549655459119124) (lf 3260687) (lf 3260687))) (node (node (lf 84023517546408279781031942) (lf 131950724448368) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11879702701) (lf 8486529193584326639668) (lf 11879702701) (lf 11879702701)) (node (lf 7181475939) (lf 1130500274499485732) (lf 7181475939) (lf 7181475939)) (node (lf 3211583) (lf 1044943975268007958) (lf 3211583) (lf 3211583))) (node (node (lf 2214846491) (lf 8053768216) (lf 2214846491) (lf 2214846491)) (node (lf 1414162721943142426) (lf 119852807815226) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 13355938164155175485482) (lf 138004682096720) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3391859) (lf 7453250308979743342630) (lf 3391859) (lf 3391859)))) (node (node (node (lf 40133852274697) (lf 819754091852234759) (lf 1071984269562069086) (lf 40133852274697)) (node (lf 125906229436549) (lf 1026906485001322524) (lf 125906229436549) (lf 125906229436549)) (node (lf 56630687899719) (lf 131948912394326) (lf 56630687899719) (lf 56630687899719)) (node (lf 25233924214) (lf 6493947545257412608012) (lf 25233924214) (lf 25233924214))) (node (node (lf 11879456909) (lf 1026926274868150283) (lf 11879456909) (lf 11879456909)) (node (lf 103915728511141) (lf 1080958476085968940) (lf 103915728511141) (lf 103915728511141)) (node (lf 5839151123) (lf 1130514567077117972) (lf 5839151123) (lf 5839151123)) (node (lf 3195163) (lf 6493992585651732906004) (lf 3195163) (lf 3195163))) (node (node (lf 1269787) (lf 1080958476085461016) (lf 1269787) (lf 1269787)) (node (lf 3691421747) (lf 100062672142390) (lf 3691421747) (lf 3691421747)) (node (lf 1603336999258325028) (lf 1130525563401519142) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3260743) (lf 7453232287984164061210) (lf 3260743) (lf 3260743))) (node (node (lf 14966579355) (lf 774704901707366428) (lf 14966579355) (lf 14966579355)) (node (lf 4362592303) (lf 125351439925306) (lf 4362592303) (lf 4362592303)) (node (lf 7584210991) (lf 7453151213295266594824) (lf 7584210991) (lf 7584210991)) (node (lf 3408255) (lf 111062083518506) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 155653) (lf 9059893259) (lf 8781505956480817807402) (lf 155653)) (node (lf 1318945) (lf 8486276978811053899804) (lf 1318945) (lf 1318945)) (node (lf 4228341791) (lf 126451891093562) (lf 4228341791) (lf 4228341791)) (node (lf 7449960495) (lf 7305586267904576503816) (lf 7449960495) (lf 7449960495))) (node (node (lf 9731907717) (lf 98961818288135) (lf 9731907717) (lf 9731907717)) (node (lf 10846928735012479320070) (lf 85769960898588) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98531217821735768226848774) (lf 1026940569861783642) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2056381) (lf 693631313797922828) (lf 2056381) (lf 2056381))) (node (node (lf 1543675923) (lf 1080969471201902603) (lf 1543675923) (lf 1543675923)) (node (lf 130303739076749) (lf 819754093060210740) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698569875) (lf 1130491477466808342) (lf 14698569875) (lf 14698569875)) (node (lf 3391773) (lf 93468420816916) (lf 3391773) (lf 3391773))) (node (node (lf 50031738740763) (lf 98960878764056) (lf 50031738740763) (lf 50031738740763)) (node (lf 3691405347) (lf 8043645207327418089526) (lf 3691405347) (lf 3691405347)) (node (lf 128108474179749) (lf 1130507971483648042) (lf 128108474179749) (lf 128108474179749)) (node (lf 3195211) (lf 108861986488346) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1335431) (lf 126452897726488) (lf 1071984266475061296) (lf 1335431)) (node (lf 12953329809) (lf 7084369465202851627036) (lf 12953329809) (lf 12953329809)) (node (lf 106115691421873) (lf 8486484164185122619456) (lf 106115691421873) (lf 106115691421873)) (node (lf 202317723467824) (lf 91268592222216) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 9887652997285959254020) (lf 98965375615028) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 15637815463) (lf 819749695953223724) (lf 15637815463) (lf 15637815463)) (node (lf 12175256455500754599946) (lf 131949449314410) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 3195139) (lf 93467883945996) (lf 3195139) (lf 3195139))) (node (node (lf 7748434236364146507923) (lf 126450683002891) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449468967) (lf 98964100038708) (lf 7449468967) (lf 7449468967)) (node (lf 6107521051) (lf 1130494776270176282) (lf 6107521051) (lf 6107521051)) (node (lf 3244331) (lf 6493947550754970746902) (lf 3244331) (lf 3244331))) (node (node (lf 1286173) (lf 1080963973643681816) (lf 1286173) (lf 1286173)) (node (lf 99517816152213) (lf 100062672371766) (lf 99517816152213) (lf 99517816152213)) (node (lf 135805726957799) (lf 16845881406) (lf 135805726957799) (lf 135805726957799)) (node (lf 3195229) (lf 107762877497376) (lf 3195229) (lf 3195229)))) (node (node (node (lf 4630618117) (lf 981870490002604060) (lf 130855172161606) (lf 4630618117)) (node (lf 12013887651) (lf 1080949679992553500) (lf 12013887651) (lf 12013887651)) (node (lf 5570601027) (lf 126450683002952) (lf 5570601027) (lf 5570601027)) (node (lf 1666396739890462770) (lf 15570370568) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1187975) (lf 1080963975187660854) (lf 1187975) (lf 1187975)) (node (lf 58827831877675) (lf 8043645201829859950636) (lf 58827831877675) (lf 58827831877675)) (node (lf 1695823) (lf 1130525561388253192) (lf 1695823) (lf 1695823)) (node (lf 3293449) (lf 5682272796012252938260) (lf 3293449) (lf 3293449))) (node (node (lf 10537312389) (lf 125352379449355) (lf 10537312389) (lf 10537312389)) (node (lf 62126769446959) (lf 981883680853770292) (lf 62126769446959) (lf 62126769446959)) (node (lf 6376054815) (lf 16845635616) (lf 6376054815) (lf 6376054815)) (node (lf 3522869) (lf 108861718052886) (lf 3522869) (lf 3522869))) (node (node (lf 103914386186389) (lf 105560230330392) (lf 103914386186389) (lf 103914386186389)) (node (lf 135802505322647) (lf 100063612059702) (lf 135802505322647) (lf 135802505322647)) (node (lf 15638257893) (lf 1130514570432561222) (lf 15638257893) (lf 15638257893)) (node (lf 3441003) (lf 108862657576996) (lf 3441003) (lf 3441003)))) (node (node (node (lf 73735) (lf 94561892663307) (lf 1044946176975650878) (lf 73735)) (node (lf 125905692565667) (lf 1035913683047989276) (lf 125905692565667) (lf 125905692565667)) (node (lf 1614019) (lf 8053932104) (lf 1614019) (lf 1614019)) (node (lf 8121147447) (lf 7010429357724455305228) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214731789) (lf 131948912001035) (lf 2214731789) (lf 2214731789)) (node (lf 1351106279510458404) (lf 8412697176895033917484) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16040845519) (lf 1130534357749841932) (lf 16040845519) (lf 16040845519)) (node (lf 3227925) (lf 693635711844433940) (lf 3227925) (lf 3227925))) (node (node (lf 100066162565254) (lf 1026906483658555416) (lf 100066162565254) (lf 100066162565254)) (node (lf 12953460909) (lf 8855473082258443518004) (lf 12953460909) (lf 12953460909)) (node (lf 7181459523) (lf 137999715794980) (lf 7181459523) (lf 7181459523)) (node (lf 3408193) (lf 1071984264730230806) (lf 3408193) (lf 3408193))) (node (node (lf 4228112411) (lf 1035953265466703896) (lf 4228112411) (lf 4228112411)) (node (lf 12685058221) (lf 8053653562) (lf 12685058221) (lf 12685058221)) (node (lf 15906676909) (lf 6272523563778688778248) (lf 15906676909) (lf 15906676909)) (node (lf 3408249) (lf 108862791794726) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 286727) (lf 85771235328024) (lf 1071984266072408106) (lf 286727)) (node (lf 35736342700049) (lf 6715425576528734748700) (lf 35736342700049) (lf 35736342700049)) (node (lf 864796144030826654) (lf 105558888218688) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 132507192058063) (lf 7453178234893030866952) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 221195) (lf 1026919680415924276) (lf 221195) (lf 221195)) (node (lf 88859811120685952352403462) (lf 7084360466799689891884) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 126457193447558) (lf 1080983764853407834) (lf 126457193447558) (lf 126457193447558)) (node (lf 140754267504828) (lf 87970325725196) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 1812127763) (lf 5771952135) (lf 1812127763) (lf 1812127763)) (node (lf 8707709976289488486540) (lf 8486322028001467220020) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1613973) (lf 1130500273559961622) (lf 1613973) (lf 1613973)) (node (lf 3277089) (lf 111060607123476) (lf 3277089) (lf 3277089))) (node (node (lf 85232590957989897477251082) (lf 1035926877187244056) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12148170915) (lf 8855301946572114755638) (lf 12148170915) (lf 12148170915)) (node (lf 1062975421309026468) (lf 138000118448170) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3178833) (lf 7453340374375221149722) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1597579) (lf 131950724382744) (lf 12751339582) (lf 1597579)) (node (lf 2885984291) (lf 8412535038512355262492) (lf 2885984291) (lf 2885984291)) (node (lf 141300197744801) (lf 8486529200181396406336) (lf 141300197744801) (lf 141300197744801)) (node (lf 141303419314353) (lf 7453250292487068925960) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10537246853) (lf 100064618414134) (lf 10537246853) (lf 10537246853)) (node (lf 15637717129) (lf 8855256905078282829868) (lf 15637717129) (lf 15637717129)) (node (lf 13893198019) (lf 1130488177992351752) (lf 13893198019) (lf 13893198019)) (node (lf 3293443) (lf 8781442889593360089100) (lf 3293443) (lf 3293443))) (node (node (lf 29139004465171) (lf 1026940571136852058) (lf 29139004465171) (lf 29139004465171)) (node (lf 12819243183) (lf 8412580087702768582708) (lf 12819243183) (lf 12819243183)) (node (lf 122610245066955) (lf 1130507970409906202) (lf 122610245066955) (lf 122610245066955)) (node (lf 3391789) (lf 87970996813846) (lf 3391789) (lf 3391789))) (node (node (lf 15944730714125) (lf 5771837464) (lf 15944730714125) (lf 15944730714125)) (node (lf 99517749035156) (lf 8486484158687564480566) (lf 99517749035156) (lf 99517749035156)) (node (lf 135805324288167) (lf 16846143582) (lf 135805324288167) (lf 135805324288167)) (node (lf 3514795) (lf 15570567200) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9463472261) (lf 1035913683047514123) (lf 14898937936) (lf 9463472261)) (node (lf 29140078338083) (lf 8412580074508629049372) (lf 29140078338083) (lf 29140078338083)) (node (lf 14161584323) (lf 1026940568519524424) (lf 14161584323) (lf 14161584323)) (node (lf 2023603) (lf 7453340364479616499720) (lf 2023603) (lf 2023603))) (node (node (lf 1302667) (lf 100063611633675) (lf 1302667) (lf 1302667)) (node (lf 90068884532267570048622602) (lf 8855301941074556616748) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449747535) (lf 1130485979237498892) (lf 7449747535) (lf 7449747535)) (node (lf 3244301) (lf 82473304375316) (lf 3244301) (lf 3244301))) (node (node (lf 1237015) (lf 126450951569419) (lf 1237015) (lf 1237015)) (node (lf 62126769446929) (lf 1080962874132316212) (lf 62126769446929) (lf 62126769446929)) (node (lf 122610177917086) (lf 1130514567882424352) (lf 122610177917086) (lf 122610177917086)) (node (lf 3506487) (lf 15570485270) (lf 3506487) (lf 3506487))) (node (node (lf 103914386137229) (lf 125351037042712) (lf 103914386137229) (lf 103914386137229)) (node (lf 1107986125593821334) (lf 981890277923356730) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 61030076801067) (lf 1130534361642156102) (lf 61030076801067) (lf 61030076801067)) (node (lf 3285391) (lf 7453340379872779288612) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1122439) (lf 1026915282369413164) (lf 127556502814788) (lf 1122439)) (node (lf 15369347237) (lf 8486484144393913319452) (lf 15369347237) (lf 15369347237)) (node (lf 1613957) (lf 1035953265466703958) (lf 1613957) (lf 1613957)) (node (lf 7986798679) (lf 8781316788803793485836) (lf 7986798679) (lf 7986798679))) (node (node (lf 3288473609) (lf 9329115194) (lf 3288473609) (lf 3288473609)) (node (lf 97318390292645) (lf 8486529189186280128556) (lf 97318390292645) (lf 97318390292645)) (node (lf 1513254010252492816) (lf 1130493676355878932) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 3277079) (lf 6493974571253223391252) (lf 3277079) (lf 3277079))) (node (node (lf 18143619768329) (lf 810742494416699416) (lf 18143619768329) (lf 18143619768329)) (node (lf 132503030833297) (lf 1080962874669400116) (lf 132503030833297) (lf 132503030833297)) (node (lf 15504007363) (lf 1130500274633703462) (lf 15504007363) (lf 15504007363)) (node (lf 3547567) (lf 87971265249306) (lf 3547567) (lf 3547567))) (node (node (lf 6375858207) (lf 126450951569432) (lf 6375858207) (lf 6375858207)) (node (lf 1564735) (lf 8053768250) (lf 1564735) (lf 1564735)) (node (lf 7584211051) (lf 5534689829625983565832) (lf 7584211051) (lf 7584211051)) (node (lf 3506553) (lf 15570616358) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 548899) (lf 3892510727) (lf 11811815472) (lf 548899)) (node (lf 10625612834976808763408) (lf 810733700605444124) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 864796144030826654) (lf 1080969471201968192) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1080995317645164718) (lf 7453205256490795139080) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1269899) (lf 98965107064884) (lf 1269899) (lf 1269899)) (node (lf 15503581351) (lf 8412526040109193527340) (lf 15503581351) (lf 15503581351)) (node (lf 40136939708425) (lf 8855473108646722584676) (lf 40136939708425) (lf 40136939708425)) (node (lf 210014640652350) (lf 7453223273088327909388) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 10403094675) (lf 125353654517832) (lf 10403094675) (lf 10403094675)) (node (lf 3288719403) (lf 864790088797077556) (lf 3288719403) (lf 3288719403)) (node (lf 12618104422856248672326) (lf 1130512368188047382) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3227941) (lf 130851816718356) (lf 3227941) (lf 3227941))) (node (node (lf 120407194837147) (lf 100059450884120) (lf 120407194837147) (lf 120407194837147)) (node (lf 1482805) (lf 1026920777310076982) (lf 1482805) (lf 1482805)) (node (lf 61029808365607) (lf 16845766704) (lf 61029808365607) (lf 61029808365607)) (node (lf 3293521) (lf 7453232291282698944544) (lf 3293521) (lf 3293521)))) (node (node (node (lf 7158066364012550996100) (lf 774704900767711243) (lf 111063828348996) (lf 7158066364012550996100)) (node (lf 6644129827) (lf 819740902141902876) (lf 6644129827) (lf 6644129827)) (node (lf 1153027620231151792) (lf 1035933474525855808) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1153054011731837104) (lf 7453277314084833198088) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 253969) (lf 981884783653765174) (lf 253969) (lf 253969)) (node (lf 1044931881714614408) (lf 981879282807029804) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 15906463941) (lf 1130496974085505032) (lf 15906463941) (lf 15906463941)) (node (lf 3482023) (lf 15570403340) (lf 3482023) (lf 3482023))) (node (node (lf 83417800140907063963435012) (lf 119854821228555) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040452267) (lf 864790092555223092) (lf 16040452267) (lf 16040452267)) (node (lf 1126021967331803290) (lf 137999044706330) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3178801) (lf 91269531746326) (lf 3178801) (lf 3178801))) (node (node (lf 2214830101) (lf 7114014744) (lf 2214830101) (lf 2214830101)) (node (lf 34638307581975) (lf 8486529194683838267446) (lf 34638307581975) (lf 34638307581975)) (node (lf 131407143297191) (lf 1130512370872401982) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457381) (lf 7453376406470775062560) (lf 3457381) (lf 3457381)))) (node (node (node (lf 10000375941) (lf 1080949681804935196) (lf 15973810286) (lf 10000375941)) (node (lf 55528357404677) (lf 864776898415689756) (lf 55528357404677) (lf 55528357404677)) (node (lf 15235342531) (lf 1035953265466703944) (lf 15235342531) (lf 15235342531)) (node (lf 1859795) (lf 1044943974328483848) (lf 1859795) (lf 1859795))) (node (node (lf 1433735) (lf 5771837447) (lf 1433735) (lf 1433735)) (node (lf 95669055742090) (lf 1035922479140896812) (lf 95669055742090) (lf 95669055742090)) (node (lf 6375989319) (lf 1130494775330652172) (lf 6375989319) (lf 6375989319)) (node (lf 3162383) (lf 8781325800401094754324) (lf 3162383) (lf 3162383))) (node (node (lf 84022336846697872777953286) (lf 8053932043) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 91882494649641645491191824) (lf 981883681927544884) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 17181687968) (lf 1130534359092019232) (lf 17181687968) (lf 17181687968)) (node (lf 3440955) (lf 7305793441184017317910) (lf 3440955) (lf 3440955))) (node (node (lf 846763051944411276) (lf 8053653528) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1414164371814629418) (lf 1080969471201902650) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1630363545429098538) (lf 1130534361910591562) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3457393) (lf 7453376408669798318116) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1122313) (lf 94567328989228) (lf 127556637032518) (lf 1122313)) (node (lf 99517413499013) (lf 8486529180390187106332) (lf 99517413499013) (lf 99517413499013)) (node (lf 56629748359235) (lf 126450951569494) (lf 56629748359235) (lf 56629748359235)) (node (lf 16577773750) (lf 7453160222693544607756) (lf 16577773750) (lf 16577773750))) (node (node (lf 5436219409) (lf 105562176667712) (lf 5436219409) (lf 5436219409)) (node (lf 95119232770189) (lf 1035922479409578028) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 16845537300) (lf 1728595) (lf 1728595)) (node (lf 3408153) (lf 7453205263087864905748) (lf 3408153) (lf 3408153))) (node (node (lf 1261021641035644936) (lf 1026915279751708696) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 132504104607889) (lf 981884780365168694) (lf 132504104607889) (lf 132504104607889)) (node (lf 55531981545509) (lf 1130512369261789222) (lf 55531981545509) (lf 55531981545509)) (node (lf 3162439) (lf 1044923084815204378) (lf 3162439) (lf 3162439))) (node (node (lf 14966595743) (lf 8053932056) (lf 14966595743) (lf 14966595743)) (node (lf 35738356211759) (lf 1080983764853276730) (lf 35738356211759) (lf 35738356211759)) (node (lf 62129856897103) (lf 6493920521460625080328) (lf 62129856897103) (lf 62129856897103)) (node (lf 3416479) (lf 96768432144426) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204357) (lf 9060401176) (lf 882802289357127728) (lf 1204357)) (node (lf 12953329823) (lf 810733701947621404) (lf 12953329823) (lf 12953329823)) (node (lf 175926223028272) (lf 105560230510656) (lf 175926223028272) (lf 175926223028272)) (node (lf 1974385) (lf 90169080578056) (lf 1974385) (lf 1974385))) (node (node (lf 80999653353768227677749252) (lf 1080962874132037643) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879637157) (lf 810742498980167724) (lf 11879637157) (lf 11879637157)) (node (lf 1477220814650114056) (lf 1080989262948466788) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 17248952513) (lf 7305658327697637818380) (lf 17248952513) (lf 17248952513))) (node (node (lf 12013723795) (lf 9329115208) (lf 12013723795) (lf 12013723795)) (node (lf 3154468903) (lf 1026919677798334516) (lf 3154468903) (lf 3154468903)) (node (lf 1794139) (lf 138004279771158) (lf 1794139) (lf 1794139)) (node (lf 3260711) (lf 1044946174157078548) (lf 3260711) (lf 3260711))) (node (node (lf 8043492070650799079562) (lf 981884780365135896) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1387137825643986964) (lf 100063611781174) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 13208400238163494748198) (lf 138000521101360) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3490135) (lf 8781415878990712094752) (lf 3490135) (lf 3490135)))) (node (node (node (lf 2483101701) (lf 85771235573788) (lf 111063962566726) (lf 2483101701)) (node (lf 15235063971) (lf 981870486714007580) (lf 15235063971) (lf 15235063971)) (node (lf 1153027620096835744) (lf 105561170198592) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 974899) (lf 108860778528776) (lf 974899) (lf 974899))) (node (node (lf 385055) (lf 1035927978913873974) (lf 385055) (lf 385055)) (node (lf 1400875) (lf 1080958476085575724) (lf 1400875) (lf 1400875)) (node (lf 13557596300) (lf 1130511267736879112) (lf 13557596300) (lf 13557596300)) (node (lf 3178761) (lf 891789697402585100) (lf 3178761) (lf 3178761))) (node (node (lf 99516339626131) (lf 1080989262411497479) (lf 99516339626131) (lf 99516339626131)) (node (lf 8781505959783715651750) (lf 1035926877187407924) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1826911) (lf 1130493677161185312) (lf 1826911) (lf 1826911)) (node (lf 3375413) (lf 96767089967126) (lf 3375413) (lf 3375413))) (node (node (lf 88521223397525) (lf 105558888153112) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015642841255) (lf 1035927976967716918) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076843046387410583718) (lf 138004280098878) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3424615) (lf 8191264183819008819232) (lf 3424615) (lf 3424615)))) (node (node (node (lf 13221666949) (lf 85771236081692) (lf 891817185193279550) (lf 13221666949)) (node (lf 11611185315) (lf 1080949679992668188) (lf 11611185315) (lf 11611185315)) (node (lf 1613893) (lf 126450951569480) (lf 1613893) (lf 1613893)) (node (lf 2023543) (lf 5682263784414951669772) (lf 2023543) (lf 2023543))) (node (node (lf 1695919) (lf 125353654517818) (lf 1695919) (lf 1695919)) (node (lf 26941055131685) (lf 1026915279752052780) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972619) (lf 1130507969470382092) (lf 14966972619) (lf 14966972619)) (node (lf 3293455) (lf 84672327663636) (lf 3293455) (lf 3293455))) (node (node (lf 100615985488019) (lf 774704900767711256) (lf 100615985488019) (lf 100615985488019)) (node (lf 132503030849709) (lf 1026919678201331764) (lf 132503030849709) (lf 132503030849709)) (node (lf 6778806339) (lf 16845668388) (lf 6778806339) (lf 6778806339)) (node (lf 3244351) (lf 909809593470238742) (lf 3244351) (lf 3244351))) (node (node (lf 2214846487) (lf 1026940568519524376) (lf 2214846487) (lf 2214846487)) (node (lf 11584834533905444192282) (lf 125351037042746) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 16175177957) (lf 138004280361054) (lf 16175177957) (lf 16175177957)) (node (lf 3424627) (lf 96768163708966) (lf 3424627) (lf 3424627)))) (node (node (node (lf 9739988966106397196292) (lf 819754091852234763) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8412526040113556504708) (lf 1035913683316555804) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56630151012419) (lf 8053932118) (lf 56630151012419) (lf 56630151012419)) (node (lf 3080313) (lf 84671790792716) (lf 3080313) (lf 3080313))) (node (node (lf 10805715081) (lf 1026926277485690944) (lf 10805715081) (lf 10805715081)) (node (lf 97318390243469) (lf 94566053920812) (lf 97318390243469) (lf 97318390243469)) (node (lf 1794259) (lf 137998642053140) (lf 1794259) (lf 1794259)) (node (lf 3244315) (lf 7010501419716539875348) (lf 3244315) (lf 3244315))) (node (node (lf 32437673631771) (lf 94566053412888) (lf 32437673631771) (lf 32437673631771)) (node (lf 3959857203) (lf 1080963973643714614) (lf 3959857203) (lf 3959857203)) (node (lf 1603336999258325028) (lf 138004279902246) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3293511) (lf 93468823470106) (lf 3293511) (lf 3293511))) (node (node (lf 12819095703) (lf 7084324429206577840156) (lf 12819095703) (lf 12819095703)) (node (lf 4362592287) (lf 1080989262411497530) (lf 4362592287) (lf 4362592287)) (node (lf 7449960551) (lf 666607517010395144) (lf 7449960551) (lf 7449960551)) (node (lf 3441023) (lf 11409162282) (lf 3441023) (lf 3441023)))))) (node (node (node (node (node (lf 286725) (lf 100064618266635) (lf 8781532978078582079530) (lf 286725)) (node (lf 35736342749209) (lf 774704904928591900) (lf 35736342749209) (lf 35736342749209)) (node (lf 96111964126363120197550110) (lf 131948912394298) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7449927759) (lf 7453160220494521352200) (lf 7449927759) (lf 7449927759))) (node (node (lf 79174032212100) (lf 98965106901044) (lf 79174032212100) (lf 79174032212100)) (node (lf 10847144907794593103878) (lf 1080949680529866780) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217821735768159698950) (lf 1035947768177016922) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2105581) (lf 8781343810401557757964) (lf 2105581) (lf 2105581))) (node (node (lf 1812111379) (lf 1080969473014235200) (lf 1812111379) (lf 1812111379)) (node (lf 6936768500368374268044) (lf 819754093999734836) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1728709) (lf 1130493676490096662) (lf 1728709) (lf 1728709)) (node (lf 3178785) (lf 96766955749396) (lf 3178785) (lf 3178785))) (node (node (lf 50031738707987) (lf 98961818288152) (lf 50031738707987) (lf 50031738707987)) (node (lf 3691405331) (lf 8412580088802280210486) (lf 3691405331) (lf 3691405331)) (node (lf 1062977070778040516) (lf 1130511270018580522) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3244363) (lf 111061009776666) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1597575) (lf 126450682494987) (lf 107764890763326) (lf 1597575)) (node (lf 864779649745649808) (lf 819740898920677404) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 106115691421857) (lf 981890278997311552) (lf 106115691421857) (lf 106115691421857)) (node (lf 132507192107241) (lf 7453232278088559411208) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10537279629) (lf 100059450884103) (lf 10537279629) (lf 10537279629)) (node (lf 15637733513) (lf 8412535047308448284716) (lf 15637733513) (lf 15637733513)) (node (lf 12175328513094792527882) (lf 1130480481410842632) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 3219847) (lf 7010528436916257636364) (lf 3219847) (lf 3219847))) (node (node (lf 1220629) (lf 9060679766) (lf 1220629) (lf 1220629)) (node (lf 7449600047) (lf 864790089333997620) (lf 7449600047) (lf 7449600047)) (node (lf 52232909905947) (lf 1130496975293464602) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260715) (lf 84672461881366) (lf 3260715) (lf 3260715))) (node (node (lf 18143888236565) (lf 100063611633688) (lf 18143888236565) (lf 18143888236565)) (node (lf 103915996881045) (lf 1080963973643943990) (lf 103915996881045) (lf 103915996881045)) (node (lf 131407277777095) (lf 16845946950) (lf 131407277777095) (lf 131407277777095)) (node (lf 3277149) (lf 108862389141536) (lf 3277149) (lf 3277149)))) (node (node (node (lf 2483200005) (lf 1026906486007955484) (lf 13556645962) (lf 2483200005)) (node (lf 15235113123) (lf 85769960505372) (lf 15235113123) (lf 15235113123)) (node (lf 5033746499) (lf 7114244168) (lf 5033746499) (lf 5033746499)) (node (lf 2056439) (lf 130851011411976) (lf 2056439) (lf 2056439))) (node (node (lf 1302673) (lf 1080963973643681803) (lf 1302673) (lf 1302673)) (node (lf 58827831894059) (lf 8412580083304722071596) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436465227) (lf 138004279656456) (lf 5436465227) (lf 5436465227)) (node (lf 3326217) (lf 6124994653782087483412) (lf 3326217) (lf 3326217))) (node (node (lf 12147990677) (lf 125353654681700) (lf 12147990677) (lf 12147990677)) (node (lf 35737416605713) (lf 1026919677798563892) (lf 35737416605713) (lf 35737416605713)) (node (lf 12913148743045081579550) (lf 1130507970812559392) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3359031) (lf 111060741341206) (lf 3359031) (lf 3359031))) (node (node (lf 103914386186381) (lf 1080969471201902616) (lf 103914386186381) (lf 103914386186381)) (node (lf 855784546461073558) (lf 1080963974181027894) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16175145191) (lf 138001997496390) (lf 16175145191) (lf 16175145191)) (node (lf 3457387) (lf 111061680865316) (lf 3457387) (lf 3457387)))) (node (node (node (lf 188423) (lf 94567328596012) (lf 1071984267414585406) (lf 188423)) (node (lf 125906229436579) (lf 85769021210652) (lf 125906229436579) (lf 125906229436579)) (node (lf 15369543875) (lf 131949449314376) (lf 15369543875) (lf 15369543875)) (node (lf 974951) (lf 7305577262904345001996) (lf 974951) (lf 974951))) (node (node (lf 3288473613) (lf 131950724382778) (lf 3288473613) (lf 3288473613)) (node (lf 1351106279510458380) (lf 981879283881033772) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1071978770998051014) (lf 1130485979774369812) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3162391) (lf 1044919785877618708) (lf 3162391) (lf 3162391))) (node (node (lf 819742003734659206) (lf 1035913683047514136) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11879686289) (lf 1035926878395613236) (lf 11879686289) (lf 11879686289)) (node (lf 15504023779) (lf 1130525563267301412) (lf 15504023779) (lf 15504023779)) (node (lf 3440961) (lf 6051252716781923729434) (lf 3440961) (lf 3440961))) (node (node (lf 6375596059) (lf 125351439925272) (lf 6375596059) (lf 6375596059)) (node (lf 12685058205) (lf 119852807929914) (lf 12685058205) (lf 12685058205)) (node (lf 1941677) (lf 6493884492663606050824) (lf 1941677) (lf 1941677)) (node (lf 3424633) (lf 111061815083046) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 286731) (lf 94567060045848) (lf 104465416306736) (lf 286731)) (node (lf 87045020344130017658339344) (lf 810733698726395932) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 105565935550638) (lf 1026926274868215872) (lf 105565935550638) (lf 105565935550638)) (node (lf 132507192058031) (lf 87970057289736) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 352267) (lf 1035926877187244039) (lf 352267) (lf 352267)) (node (lf 12282290339) (lf 810742495758942252) (lf 12282290339) (lf 12282290339)) (node (lf 126457663250566) (lf 119854821359706) (lf 126457663250566) (lf 126457663250566)) (node (lf 7986864191) (lf 7010483400919983849484) (lf 7986864191) (lf 7986864191))) (node (node (lf 3422773267) (lf 9060401224) (lf 3422773267) (lf 3422773267)) (node (lf 8707709974640019669132) (lf 819754095341912116) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14094467220) (lf 16845553686) (lf 14094467220) (lf 14094467220)) (node (lf 3293473) (lf 9932767252) (lf 3293473) (lf 3293473))) (node (node (lf 85232590957988797898440714) (lf 98963160465432) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12148170899) (lf 864791192066850870) (lf 12148170899) (lf 12148170899)) (node (lf 1062977070777794724) (lf 1130525563669954602) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3211601) (lf 7453376403172240179226) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1335443) (lf 8053260295) (lf 15570812990) (lf 1335443)) (node (lf 3422855203) (lf 8486322014807327686684) (lf 3422855203) (lf 3422855203)) (node (lf 106115557105825) (lf 1026926275271098432) (lf 106115557105825) (lf 106115557105825)) (node (lf 1153054011731837160) (lf 96766150443016) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 11610988677) (lf 100060390408203) (lf 11610988677) (lf 11610988677)) (node (lf 15637815433) (lf 864785690750566444) (lf 15637815433) (lf 15637815433)) (node (lf 14698537163) (lf 1130491476527284232) (lf 14698537163) (lf 14698537163)) (node (lf 3318163) (lf 108861046964236) (lf 3318163) (lf 3318163))) (node (node (lf 15944596496389) (lf 1035947770123173978) (lf 15944596496389) (lf 15944596496389)) (node (lf 16040468655) (lf 8486367063997741006900) (lf 16040468655) (lf 16040468655)) (node (lf 122610245001371) (lf 1130511268944838682) (lf 122610245001371) (lf 122610245001371)) (node (lf 3440941) (lf 7453205264187376533526) (lf 3440941) (lf 3440941))) (node (node (lf 1946378261) (lf 119852807700504) (lf 1946378261) (lf 1946378261)) (node (lf 846776247694688404) (lf 981884781439172662) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 128108608413863) (lf 2056424) (lf 128108608413863) (lf 128108608413863)) (node (lf 3375461) (lf 7453340377673756033056) (lf 3375461) (lf 3375461)))) (node (node (node (lf 10000343173) (lf 85769020735495) (lf 1900624) (lf 10000343173)) (node (lf 55528357404707) (lf 8486367050803601473564) (lf 55528357404707) (lf 55528357404707)) (node (lf 15235326147) (lf 119853881704520) (lf 15235326147) (lf 15235326147)) (node (lf 2056419) (lf 855758701360300040) (lf 2056419) (lf 2056419))) (node (node (lf 1433739) (lf 105557411708939) (lf 1433739) (lf 1433739)) (node (lf 90068884532267569981440010) (lf 864785694508711980) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5302214727) (lf 1130488178260787212) (lf 5302214727) (lf 5302214727)) (node (lf 3260685) (lf 7305586274501646270484) (lf 3260685) (lf 3260685))) (node (node (lf 47830433718291) (lf 126451891093515) (lf 47830433718291) (lf 47830433718291)) (node (lf 11215908654132681342992) (lf 98964100268084) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 2105567) (lf 137999447359520) (lf 2105567) (lf 2105567)) (node (lf 3522871) (lf 130851950936086) (lf 3522871) (lf 3522871))) (node (node (lf 720662262378037388) (lf 126450682888216) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1107989974220062870) (lf 1026926274868150330) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 61030076604459) (lf 138002265931850) (lf 61030076604459) (lf 61030076604459)) (node (lf 3375473) (lf 7305793448880598712356) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1237127) (lf 1035922479140667403) (lf 1071984267817238596) (lf 1237127)) (node (lf 12148056197) (lf 981870487788011548) (lf 12148056197) (lf 12148056197)) (node (lf 15369543813) (lf 125351439925334) (lf 15369543813) (lf 15369543813)) (node (lf 7986798647) (lf 6051207673089068548108) (lf 7986798647) (lf 7986798647))) (node (node (lf 5435957257) (lf 105557948628999) (lf 5435957257) (lf 5435957257)) (node (lf 103915728511147) (lf 1026915280154820652) (lf 103915728511147) (lf 103915728511147)) (node (lf 12396716465226540187664) (lf 1130494775867523092) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 3293463) (lf 87970862596116) (lf 3293463) (lf 3293463))) (node (node (lf 18143619751945) (lf 819749693805658136) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953460881) (lf 864791188308705334) (lf 12953460881) (lf 12953460881)) (node (lf 15504007331) (lf 16845684774) (lf 15504007331) (lf 15504007331)) (node (lf 3178821) (lf 7010483408616565243930) (lf 3178821) (lf 3178821))) (node (node (lf 10805829787) (lf 1080990361923141656) (lf 10805829787) (lf 10805829787)) (node (lf 35738356244535) (lf 1026940568519524410) (lf 35738356244535) (lf 35738356244535)) (node (lf 62129856929871) (lf 5682263782215928414216) (lf 62129856929871) (lf 62129856929871)) (node (lf 3539321) (lf 130853024677926) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 77978150488493595035746308) (lf 4832034823) (lf 15570698288) (lf 77978150488493595035746308)) (node (lf 10625612834976674545680) (lf 8043591149838238384156) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 105015575691422) (lf 105561169920064) (lf 105015575691422) (lf 105015575691422)) (node (lf 131957436039342) (lf 720650712538939400) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1400971) (lf 98963160465419) (lf 1400971) (lf 1400971)) (node (lf 15503646887) (lf 8486313016404165951532) (lf 15503646887) (lf 15503646887)) (node (lf 44535120453641) (lf 1035953266674679908) (lf 44535120453641) (lf 44535120453641)) (node (lf 210014640521278) (lf 6272640659568023879692) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 12013707411) (lf 9060565064) (lf 12013707411) (lf 12013707411)) (node (lf 3288719399) (lf 98960878813236) (lf 3288719399) (lf 3288719399)) (node (lf 12618104422856248672278) (lf 1130514567211335702) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3162407) (lf 7453340371076686266388) (lf 3162407) (lf 3162407))) (node (node (lf 120407060603027) (lf 864791188308672536) (lf 120407060603027) (lf 120407060603027)) (node (lf 29140480991253) (lf 1035927976699035702) (lf 29140480991253) (lf 29140480991253)) (node (lf 61029808136231) (lf 1130507971886301232) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342673) (lf 747685504442744864) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1089541) (lf 774704907143184412) (lf 13153992772) (lf 1089541)) (node (lf 11208532131) (lf 864776894657544220) (lf 11208532131) (lf 11208532131)) (node (lf 1153027620231151776) (lf 8855473088855513284672) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1153054011731804336) (lf 792708306576998408) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 647185) (lf 1026920777309929479) (lf 647185) (lf 647185)) (node (lf 127554490237064) (lf 1026915279751823404) (lf 127554490237064) (lf 127554490237064)) (node (lf 13624713357) (lf 1130500272620437512) (lf 13624713357) (lf 13624713357)) (node (lf 3514795) (lf 7453340366678639755276) (lf 3514795) (lf 3514795))) (node (node (lf 10182728842672787832836) (lf 119856096542810) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12819226791) (lf 98961818452020) (lf 12819226791) (lf 12819226791)) (node (lf 1126020317460381850) (lf 1130525562596212762) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3211569) (lf 7453232285785140805654) (lf 3211569) (lf 3211569))) (node (node (lf 2214830093) (lf 131948912001048) (lf 2214830093) (lf 2214830093)) (node (lf 11437512784544503578662) (lf 1026920777712959542) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9076870068535266394310) (lf 1130514569895690302) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3539301) (lf 891800692518862880) (lf 3539301) (lf 3539301)))) (node (node (node (lf 11074117765) (lf 85769960259591) (lf 7305793463174249873470) (lf 11074117765)) (node (lf 55528894275589) (lf 85767678918684) (lf 55528894275589) (lf 55528894275589)) (node (lf 14161633475) (lf 125351439925320) (lf 14161633475) (lf 14161633475)) (node (lf 1859763) (lf 8781559980984648679432) (lf 1859763) (lf 1859763))) (node (node (lf 1695879) (lf 119852807700487) (lf 1695879) (lf 1695879)) (node (lf 94569476931722) (lf 94565114118188) (lf 94569476931722) (lf 94569476931722)) (node (lf 7449731143) (lf 1130496974353940492) (lf 7449731143) (lf 7449731143)) (node (lf 3211535) (lf 6051225691885624573972) (lf 3211535) (lf 3211535))) (node (node (lf 84023517438318590189256710) (lf 9329115242) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11216124835161333678096) (lf 8855419039062914973748) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1859683) (lf 1130494776941264932) (lf 1859683) (lf 1859683)) (node (lf 3473723) (lf 882787995705966614) (lf 3473723) (lf 3473723))) (node (node (lf 846764701413179532) (lf 125351037157400) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1414164371814629402) (lf 105561169854522) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1630363545428901930) (lf 138003608223824) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3482023) (lf 891802891542118436) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13745036271621) (lf 94566053412875) (lf 1071984267951456326) (lf 13745036271621)) (node (lf 125906229502117) (lf 1026906484061798428) (lf 125906229502117) (lf 125906229502117)) (node (lf 47834058006599) (lf 1080990361923141718) (lf 47834058006599) (lf 47834058006599)) (node (lf 25233924214) (lf 6051225687487578062860) (lf 25233924214) (lf 25233924214))) (node (node (lf 9731940489) (lf 105558888153099) (lf 9731940489) (lf 9731940489)) (node (lf 103915460059277) (lf 8855473077860397006892) (lf 103915460059277) (lf 103915460059277)) (node (lf 6107619411) (lf 1130507970007253012) (lf 6107619411) (lf 6107619411)) (node (lf 3490073) (lf 1044923084412551188) (lf 3490073) (lf 3490073))) (node (node (lf 1261025489527685128) (lf 1035922479140667416) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 8855301943827497320592) (lf 1026920777309962294) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 195719848542276) (lf 1130514568285077542) (lf 195719848542276) (lf 195719848542276)) (node (lf 3211591) (lf 90170288537626) (lf 3211591) (lf 3211591))) (node (node (lf 10671579287) (lf 131949449314328) (lf 10671579287) (lf 10671579287)) (node (lf 35738356211743) (lf 119854821228602) (lf 35738356211743) (lf 35738356211743)) (node (lf 62129856897071) (lf 81372987424776) (lf 62129856897071) (lf 62129856897071)) (node (lf 3359103) (lf 7453277332776530870314) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1335429) (lf 119856096296984) (lf 7453376415266868084784) (lf 1335429)) (node (lf 106113677893777) (lf 8855247889082935050268) (lf 106113677893777) (lf 106113677893777)) (node (lf 175926223028256) (lf 1080969471202082880) (lf 175926223028256) (lf 175926223028256)) (node (lf 62129856716849) (lf 7231862342004387381256) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 9887580933094851559428) (lf 1080962875944468532) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11208532105) (lf 819749694074175532) (lf 11208532105) (lf 11208532105)) (node (lf 1663051) (lf 1080990361923174502) (lf 1663051) (lf 1663051)) (node (lf 2105537) (lf 7453232280287582666764) (lf 2105537) (lf 2105537))) (node (node (lf 14161207443) (lf 119855827861590) (lf 14161207443) (lf 14161207443)) (node (lf 4228243499) (lf 1035926877187293236) (lf 4228243499) (lf 4228243499)) (node (lf 6376087627) (lf 1130534358420930582) (lf 6376087627) (lf 6376087627)) (node (lf 3309863) (lf 8781559987581718446100) (lf 3309863) (lf 3309863))) (node (node (lf 981871590655615114) (lf 1026920777309929496) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 169328347742228) (lf 981884780365398070) (lf 169328347742228) (lf 169328347742228)) (node (lf 131407277777123) (lf 1130525564072607792) (lf 131407277777123) (lf 131407277777123)) (node (lf 3539287) (lf 96767761055776) (lf 3539287) (lf 3539287)))) (node (node (node (lf 4630585349) (lf 85770967253020) (lf 13288210502) (lf 4630585349)) (node (lf 11476983971) (lf 1026906483658801180) (lf 11476983971) (lf 11476983971)) (node (lf 1597507) (lf 1080969471739166784) (lf 1597507) (lf 1597507)) (node (lf 811091) (lf 111059801817096) (lf 811091) (lf 811091))) (node (node (lf 647199) (lf 1035927979182309430) (lf 647199) (lf 647199)) (node (lf 32438747504683) (lf 94566053527596) (lf 32438747504683) (lf 32438747504683)) (node (lf 15839346828) (lf 1130512367248523272) (lf 15839346828) (lf 15839346828)) (node (lf 3211529) (lf 8781541968785162420236) (lf 3211529) (lf 3211529))) (node (node (lf 10537312403) (lf 1080989262411497483) (lf 10537312403) (lf 10537312403)) (node (lf 1450033) (lf 98963160629300) (lf 1450033) (lf 1450033)) (node (lf 6376087639) (lf 1130494776672829472) (lf 6376087639) (lf 6376087639)) (node (lf 3391797) (lf 7453277321781414592534) (lf 3391797) (lf 3391797))) (node (node (lf 88521223397517) (lf 981890277923356696) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015642841239) (lf 8855473083357955145782) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076870068535266164902) (lf 1130534361105285182) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457383) (lf 8781559994178788212768) (lf 3457383) (lf 3457383)))) (node (node (node (lf 13221798021) (lf 810742494416699403) (lf 1044943977952362558) (lf 13221798021)) (node (lf 12148056227) (lf 85769960620060) (lf 12148056227) (lf 12148056227)) (node (lf 55530236715075) (lf 1080990361923141704) (lf 55530236715075) (lf 55530236715075)) (node (lf 991351) (lf 6051198665889813790732) (lf 991351) (lf 991351))) (node (node (lf 7600842271574581133446) (lf 126450682773515) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 26941055131661) (lf 1035922479141011500) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714443) (lf 1130512367516958732) (lf 16040714443) (lf 16040714443)) (node (lf 3326223) (lf 7010456383720266088468) (lf 3326223) (lf 3326223))) (node (node (lf 819742003734659206) (lf 810733698323546136) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953460911) (lf 8855464075059188760628) (lf 12953460911) (lf 12953460911)) (node (lf 6778806307) (lf 1130507971080994852) (lf 6778806307) (lf 6778806307)) (node (lf 3277119) (lf 8191264178321450680342) (lf 3277119) (lf 3277119))) (node (node (lf 4228128799) (lf 119853881704472) (lf 4228128799) (lf 4228128799)) (node (lf 12953559221) (lf 126450682888250) (lf 12953559221) (lf 12953559221)) (node (lf 1974509) (lf 1130534363252768862) (lf 1974509) (lf 1974509)) (node (lf 3506547) (lf 7453277330577507614758) (lf 3506547) (lf 3506547)))) (node (node (node (lf 79791760533807327459983364) (lf 864790088797028363) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1368103) (lf 8855473069064303984668) (lf 1368103) (lf 1368103)) (node (lf 56630687883331) (lf 131949449314390) (lf 56630687883331) (lf 56630687883331)) (node (lf 2056411) (lf 7010456379322219577356) (lf 2056411) (lf 2056411))) (node (node (lf 11879456905) (lf 1035933474257109003) (lf 11879456905) (lf 11879456905)) (node (lf 103915728511117) (lf 1080958476622889004) (lf 103915728511117) (lf 103915728511117)) (node (lf 1728707) (lf 1130525562193559572) (lf 1728707) (lf 1728707)) (node (lf 3277083) (lf 91269397528596) (lf 3277083) (lf 3277083))) (node (node (lf 32437539397651) (lf 819754091852234776) (lf 32437539397651) (lf 32437539397651)) (node (lf 3557187619) (lf 100063611666486) (lf 3557187619) (lf 3557187619)) (node (lf 195719848296484) (lf 1130534359494672422) (lf 195719848296484) (lf 195719848296484)) (node (lf 3342663) (lf 7453250302382673575962) (lf 3342663) (lf 3342663))) (node (node (lf 14966579351) (lf 774704902646890524) (lf 14966579351) (lf 14966579351)) (node (lf 34638576148527) (lf 125352379449402) (lf 34638576148527) (lf 34638576148527)) (node (lf 61030076833871) (lf 1044916486537379848) (lf 61030076833871) (lf 61030076833871)) (node (lf 3473791) (lf 15570649130) (lf 3473791) (lf 3473791)))))))
set_option maxRecDepth 524288 in
private def p41119 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x120c2238dcf238f13742a651c5850e470e11482d8a38308c414351bf8b9e14a425451bd858a300a8ddc6850d02194c32383cd087a103a243c4470a26121a8dcc67f0a9946d601782d8a35701a41429123045236048bcc33305b145de8b08d42a243014c0434d659b36430c6cc4875812a4482438cdb1066e45dc8ac91b510e20764209841707820a5c6ca84190642023c66d82df03b21a0c340863510ea187c68c8dd903c60a8469a8d65229206948d5487595ee17f457d48719b6246d48bb9159224a0cdc038917903e6104c20b83c1052e365466d841905be00342628871044a037a438c8750bfa21c28bcc3370d0a1a0421e840f08260ecc1e0820103f236540478d0f22f20a9c6d7400d811e0b7c073800ca36f430c6e451b5a2ee45648928d82a367040c086913f1a4d46c669890c31a6546be0869198a35b01f4002815486ab0d5406051ab81ce010c8d4c09d069e1b2c8c6c7f30e6d45de8bb8337012645c46d886850d0246340ec820103fa07e40f9843d081e0ecc14f8d0f1b2a46548bc5199a33203028d3c7e10dd5469661d85fd186d468e37591a18fc21b628bcccb900ce0c6c0768d451a5645e40b6810d23331b6c8c8d0b502a9463619b910722ee024c8b880711b621a143408413082e037c20c843d078245848c882db23190d5636e8355231f1abc39d518d8d061a0433f9199231a463c8cf84dd0c6a46840f18d191a2e187c2e78c07030a32328d0c2a11a71467e8ce8d3703d6340a8cec1e303ce346a8ccd1991b29466e0048482a3334654262800d01da0a7c8cbc2a1198d003618d867f069e447c39a800d00ce01ac3518d0b1a2a1c8486182cb0b9e345a8cac08d011e349a8c9c0f501da330a8c8c23700ae1a1434186530ca2193c8c483ab024a09f485982a12317119c2c35177866e024c8b880711b621a1434091770826105c20c83c1220e10f406f91612316360c6878d951a560c840f1808d098a019c88f80f51b55463e69481e31a19463669381e31a15462e6ca9187a30e35728c4c093039244528c3c2dd1b0546163f886e6a2ef45dc6ae5183812606940d380b300aa33b28bbd1771b2946060339142a2ff01f48bec0c12233446435e51779b620cdc04991711b0607cc0fe820103b20b748bb80f101ea353a8bdc51302b545de190808f22ee1cd435186d522f3343c6d6806709b203028bbc32106a6187c6d551758f9a1bfa8b9c40f082e07cc21e51078d0a1a0406380f9220d45c611f82d8a2df1644243516d876610648af516ba17a0d3a8b4c32d06ca104a8b3c31700d2030488f86d908321aac207871b07660a128b2d12308320ecc2075117a22e376a8b1c1e302a945860df9148a2bf0d3c85e8284a2bb1fc438b515b8fe61bea8acc6850d06455e1868311012e0ccc8a951558622454e11c82d8a2a31fc43ba514f8fe61b5a8a6c1f3065a10a420951098d0a1a04884514b8826037c20c84c5041e030488c8706a29319fc8a3c095033d443e329864700de01c41e6910ea28b1a8c35e807ca28703048a0c6d50d461c1c108513f83f2440a89ec11302bd44ee034816d02aa44e614291378dda44d63e6871ca267055403e86e70fe21af2898c7f30dc5449604b9124a15f0264857512f8dde08c4142912d8d5e1c7a895c2230aa944a63fd87c38fea1f0a893c71f01821abc36e51218cfe4482892c33305a902ee05e80bb224708c414251218236068a88fc34f223b030488dc73522331fc436a51178cfe03d41a787350d461b5406084c70992444288ac0550165444e33f84d509a244466e690c31ba9443e06980d5082d443606380c9082d1f563ff86230d6b1ad43ea510b8a7a1552884c0c901fe441e21e8412a20b11ac2c351038cfe422604a81a28823197c844440f8822036420750dd8676186c06d84128e9f1a0c34083710c711ae635c874e848743743a842418482090c32d51018fee439287fc65f21ee1fde35d87f6a1fb029c26150fb88ba130a87cc6610ced43de32f8696a1b343643a850f586fa43ce33d839b21e31f9439fc7f50e7d1ace3f386b30ece107235dc6bb0fc619ea877c66d08f61452876c38b075543ae093839aa1d3197c33d50e78d761d8a872c66b0d2d438e35d8763083d43863b187478ff21d1a3a0c741083e1acc3b350df8fee43763fc873ca1b70dec1cd47dd82a60ee237bc7dd0c891ade35b86f6a1b31fe43f1474b8d661d2c1dc47998ff21e621bac7e90e810d8e1ba836301bd435e01780310ae143560a98516a1a7193c84b50d1869a083421150cf86620b4a866c5e308d612ea865c6930c4243263fb87f90f9d431e33583f9076d0bce19982d285a308e417982d0a18b0e9408b814aa187026426d8451096543061ef83a8a17f0d4c85ec71721771fc439a50b987c21a3285bc073091142d63e686ec8b4316842d5865aa167034406b8034a16301cc26d8488a15f137425950ad81fa07c411350ab89ca037a854c4c709e1429e07e90a580da021a851c7f10f19428666085291989427e138858ea13b01cc224848aa1370fa434650998ca2425e1f1868ca12b0cd416a50938cf215e4848c7e50f631fd43d8508f8ca242362f3868ca117196432581f703f20f2a844c6790d2a1f8c843c7f90fed4216331867aa107199433d508189fe140401a507f8692189283ec38307de0f5224dc47b0935) (q (ReplayFast.packedGroup 6 0x165643889330b2948162cb8d6ea40735dc2cb8dc48b2b165430552018fe61b2a88ed11d06a5474607a8d788c1721c46b745959b6221c40fe88750c1616548ed91d1232a19fc90090c31b5148066d88597046201a46ca831b2402480c16587210e461a8c35387350e32448c1d9840f08320d4430f8dc6a40717f46d852019b62165c6e58d9506361a0c34082dd1ac20ab431a8dc72326133430f85fd23f708c4034867f191a301c90181850d46030439a86d906ae1aac20c871b081e47e61d99122a3b719fc6928d330b2e430c6984595a3a207f443a860b10e236c434186810cfe173c2ca8d250b2e34c48e48d370be618d4646853f18f516566d891d103fa182c6ca887107da16542e791db1af647246ba85930b9e149434286830cfe480412582dd06122b9a2cacdb123a2173c0fe8875232a182c6ca83ed0b2a47e48fd82dd0a4a4802901c6d50e4203040c282cea4031a0c340867f0be6323431885c9191e32042bc90f723ff421c3d751fd9b8e47246eb51fb846201a42e7831b05961c8439186a30d4e1cd438c91230766103c20c85f306a147e63058db123a2173c8edc6830d0219fc29485f30c6a32328e8c1fd10ea46543058db11b2a0c6c438867f1ad6349c03485971b12430c8e491f91b16363c26981e70a52030436a86d70db21a8c35386ab0e6a1e1438d91d1050a0ecc20784190be60d5a8e8c67f0b2e36248618d8b09a64742890c0570165182e0fe88751b62365418d88710cfe448486191c90c1624cc6b58d8f1a4e362c26c809123f201a40fe91c91b1e079c8ed80c1223e1b6420c86ab081e1c6c1d9828aa3f301bc07080ed01ce32d43e58cd6a3b707f48e48d8f0a52079c048806910ea0b6c8ed80c101c203b40738cb519ae472e8e591eca3b7024403486d70db21a9c35587850e360a1c8e8c015094924ce04b833305aa476c8ac806f009a47ba305c1fd2242472443a8db11b2a0c6c438860b23a2173c8f48d25126635ea8f4c08f00d208c48e091e58596478638c91dd8fe61c8a499cdb110e2365489081fd0c1647442e784d3057a023c18d86850d0619fc327864703ce14a44998c8715ce16e418482ad2326030436c86ab1ade1c6c8e051d1811e07f48e4867f218621d40378d331aee37440f3823109b2459c07080ed01ce330467087cb809a021a305c08f239219fc86188750636182c30f834b0f9634cc6bb8dd103ce01a48e084d9224d46868d0871a8f9719fc2e78dd70f9601a48ee89328f97134c6eb808f0f961aac38d91c11af12526111843c8f971b6406081e71a69182e8e488750636474426985cf0c161f2c355871b129235ec4a9c0692381252634186810cfe254c31885c71292478464349538cfe254c64691e1a38247762948d24a3a3023c8e4867f218621d418d8d331aee374403491c109b2079c38d86ab0db2030407a8dcea39313848dc512183fa21d46d88d9510e21a0c340864f0c8e170489091c923ba18d48e851dd863619fc30f91eb06960b14643808f239a35e46e38d352382135c8f0871aa3a346f464f51c9a24221c48e686470c9e17040fe88751b62365418d86830d02472469291c10e2e1a8c39a86351a6a03d430f91d0a3931a0c89091dd2392023c43891cd0c8e193c2e08db11b2a0c6c340863523ca187c6bc823123821c6435387230bda0b2a8f2c0b123d1477643886470c9e17046d886830d0247928e4d12110e24734323864f0b8207f443a8db11b2a0c6c341868122b247248ee91f905be479631a91e4a3f3023c66a8ccf19a2470407881db224d477626684d71b8d47266ca91c901ea039c67151c983fa47240648225082547268ac912110e2191c32785c103fa21d46ca8db10d061a0431a91c923ca0b7c66f8ccf19c6187c24b91e92396329a890c871239a36c46ca831b2242476c6b58d89196a135c07691dd19ae47c48f351f783b606a48fac0c1013e47ce36a87f10d914776890887123b632d46c491dd23e3125c6c651db812e0ccc16a91db22b144860379121012e0ccc16a82d922b2007c8f7c0f7010d47b6049804d016547ae2f68c00a3d319fc6448c03030629fa8e5c06f010e1a14026804f03a944866d88d8909ae07f443a919510e24734323864f0b8201bc6ca831b0d061a0433f86351b1a03d430f8c891806317c8e58493019244846c351e78072466c04082870d7a005435187750905479657a85ed15ed478e26984d71b894786355818523bd1b7e3bf86b181821ac436f519b8e2e1c7c35186af0d7a1df48cd51dd90e2476c8e686470c9e17040fe88751b6247746ca51df8db203028eec6830d0218d48ec51db81260ccc16a82f5056147668c9831b0cfe46546938d891b1a32d426b861f1912300c0c291d781821b5436c86a30d561af43bc919ba33602028eac7e10ef1472e0fe88750826105c20c83b306ae1cd435186d50e2e030414591caa3a70bd416a51cf8e3e1eac3be51c9811e4734323864f0b820c6c34186810c6a47248e791c10e2e1c6c35186ab0e6a1b648e8861f1b8e34d46eb84d703ce03028e8cc9f18060b141a951cf811e0c6c6bc8d251af6133430f81e7193e300c06082c50dba463c1a951cd80d201ac6ba51c9811e0c6c33f91c9099a187c64f8c8918060b141a987350d461b5438b80c12382472e0c28d24a39319fc6bc8dc72382135c38f86af0efa) (ReplayFast.packedGroup 6 0xfcc5c550e7a1ce1d4291fc87511c6194c32383cb247e0d949328aaaa47f194c32383cb11c648fc5c592658802369291fc8e307e63692471c6530c8e2aec1b2835b17a6238c69588750796499a471c41303f234aa09ac6530c8e04d491f88e3248234ac43a925903f2104c1e68371052e301c6008613246d238e09a88e31a55492e1fc8b7a91c7194c323887507962dec471926517a5238e471867f0d0a1a04925523f826a48fc9348d2aa4a3092c92850f1a1e20e62934c8750d0a194c3238681086a0f2c5e9926796f649961fc8da4a4c70d5c30e8610a4c31874309523fa47e34aa926c1fd079948fe16d91250e9e365209ac2db0ca6191c09a87510ff21cf492691251a5621d492c874f079a36540fc9259052e490420982db224a193c341829d054a0dc42c486131b6248fc92e82531926497e2f98c98a49b49346d2525d86fa0e6292dd2111b6d495604a9254a4b3490492bc1f9082d495616b82d5005e0364881525384520b5a09ac135249b34ac200924ca4a30e643a2876d0fde420a926c3ed07e64932927c65f240d493643a80950d0a19fc32986470d020f2c5c5924b886e07bc111819ea48b1564849413587ae0f641c4838306fa0afc09a5243a2e610f209ac2bd248a490c16d8d2d197621d4688924b19ba03dc8f69247037e33dc6a3816910ea344407b91ed037e351c0ee924719ee019c0aa86e70dda1fc43e686e10e3a04d489180471ae20a7c6af524b85c20b7c6af82a91b2d491633f92451a5a025443a8d11249a351c0f781a322c2045466e8cf701c605ac925524d90ea3444075816d249521d60fb8874a497492403282db00fa1af435f87f10fe61c5c37191231ae204d466e82e105be357c14e8d96826b025433f924719ee04d40d2819f0342031c00e80b2a48f025433f9246a493025433f80390076337467b9247822a070c0d05245857a490e695923fa48207e43a7923f0825490619d832d001948fe0fc887524721a1432986471b2a0dc41af841707560f3414b8b690c262d8c91bc5f31b611d3e0fc88750d0a194c3238681067e003419d841708260f3414b843d0c2645843a782a1241d47c61c1840107ad45ce07c9188999705b40b58ceb22c2332a35dc37d07ae1aec3a851099a4e173c69950a1818e03f48844789a14232b239dc6810d06139431c8616816f0cfc3428681001a0cec8b9912506a20cfc006833b221e1a1432986470d020ecc1e681fd0826106421e80b709c6186c2d382b9056603f40288086816f21d48ca8795239a1cec05b80f51b1a46cc26f84e51af234d46eb8dcf1b8e448c22385290e3e1eac3c484a4a367193c323861b0c2e171c2de4795862a0c5c6b5473ba39a21d41a787390fc21c6c39d8795224635ba3cad1cd1ad60a141158d91055a356239dc34f0e721f8438d86c1239a465439d9123050a32d46c4800723e2020239dc34f0e761eac3ca91cd1a4a35d465991b30c3a185c26284e5223e079c6bd51b39af213248c9c49709e50d4619f800d06761a14340923f083210f40f9841707660a5c1e086130c3618743a784e309ca0a84153919306a20d6439c87e10d521bac8bd8315246d45ee0338d8f1b1246cc0f5917aa46f019c19d861b09ca138c26f808f246e467c0f5913f1b9233146b38dd1020608b401e8447002d0d468c98d0b062a0d4468c8d150e72341c655849700d61f8401e86c1010148fe207829721b948f626a84d10d5548ee07b91eca473045489f5115818e033488a4ced99da05a468352378c26186c30e84c506a948d66a681dd1a2d48ce07e8226a4370df490d51fba3f6340c0ed8d04a32307646a081db03ba349c43a8d0a8c0f464403486db0e3a0304303828ca4630b2c917c0c1229e1c8a90ec7f10e41483e90e920f19ad48b60b6807ca45719fc6c590c31b11459e04b833305aa0b6416d822922cd48a68d09122a44f1f8438d52259a1633c465a922382d60552910c0ed01ce329a90ec2e305be3562905c7e10d81482633f8cc1218632fa8e8c069241546ee2e78d768d5f19fc26984d70d5735dc8618d748d47019c06091a302b5165633f86ae801b21c46d88d950b2a003435586a31aed1abe289854d1af51a8e33f90c31aea135c684806723a20c6c3298647079a46ec20781f31266106419992091ad6023c06086d51af21a8c30f873506ad1aae2ca8db11b2a0c6c438867f0ca6191c034910f079a46ec8868933019e0374199921d218612cc0108031087e112c89f86ab1a2a344c68584d70b2e470438f86af0efa120c24a808719551aae8ca867f218601a418d8d831b4e34ac11884d70b2e078c143871b0d561b646d5921f81ea030290ec00d1b51486e1cc824307ad48663fc8750a42f165c6e552158896130a909c08b05c60282908c67f2186371a8d2c0f101da32ba8b2cc350be64692353c23100d20b2c39087230d461a9c39a871922ca0d3a903d0f10cf147ee0ee81e31a41182e391918d06a500362ca8d0f10e216548dd81f30c8e194c1e6840f001a078c9038d2a801b21c42ca91bb12660ccc3238653079a103c20c81f31b62134c6ca8d83001a336c8b08d2b1b6221c42ca91bb12660ccc6c185cf0c16134c0488d9506361a0c34086351b5603d430f91faa41f0b74669520d809e429a905c03b00f948260f18d25240f088c8a449338ca6191c0f983cd082d))) (q (ReplayFast.packedGroup 6 0x1fc890803d1abd4bce0ec917d246e05b40758323226548de8be92db07e205b407581d901b201946928d71021a4a2491b92810dd633540d281a70fc233bc3ae911525e635ac18f92f587a6101a8bed17d1add4bce16d8065254e0bd46b68d57063200f41a7807d25db482c39c5237a5b6349404683f102da03ac0ec80d9019a06a410786af0e1a0f4c3e68d6b0d9e0b5416d803901391abe086808d0d5e06228bec3b51b490fc60b680eb029a4b6c0ec806508320fc41d9840f1ade0ed4696808d25da4bc491b8db925e600e401e803f19ba357c6d99121096e4ae46db8317098e45f404152f3a5b634b4086808d02da03ac06d80d3019a019433f807f0d7a1fc43508017087e12cc6db8447091236d291bc0d9019a08a41189236a5db0ecc20783b502da03ac0ec81a504221c2c3f086c125da4bc66dc80db01a6125c24c8db51b664bbe2248488a5db05b4972c0eb254b019404146af8df61fcc384821087e305b4075814d25b6076403283f10e3a349404692890dce1bb43f887cd0d7a1b6c35780c1254a355c971c03d00f94a9607580c7019a019403e80370072335489080b31ada0bd43ca46af81b6036433f86530c9e191c357923d1afe35ec30d820107a235c4961841b23ca12846b68d77254a430c2de471d82da03ac96d81d925ce1c7469492e31a464a449728d26a5c705b407592db03b2036c06c8065045644cc36283250f5634ec38f92ec8e3b076497392e302da03ac03292890dce1fc435e871d19b200e403e52e782da03ac18b91328e3b01940b681d925121bb43e6871d0dce1fc435e80eb01b60364973913300fa0c94003803d25d24bb614492eb8b22186a974cd93252235a2973c16d03b203ac972c31d22650fc61f88685040a4b6c0e992e380ca05b40ec92e325121b9c3f886bd0dda1f3438e816d01d6076406d80d900ca44cc03e8317063a0c94003803d25660a2495385910c36364a971c16d01d64b6c0ec80d922660c5c18e8d29254e349a1f8c685040a4b6c0e981a502da03ac0a681d900ca19fc692808d021a4a2437386ed0dd61fc43e687e10d7a1b6c37e818903160fc46bb90c3096e35d46bc8d73092e00fc03f43f1811a076432986470a5235ec10083d11ae247941f884a101814b860b68d44a5bf01948bf52dd863e0c546cb52db83de07ec96cc6810aa945160329144a5af33449238ceaa5ab03ac0778d4e8b6b16d430d52d38b9e3742968c039007633549238ceea47b19fc91e52cf89b21354889861b0b6a470c6e552cd864e364a965c41b06ad45be06d80d901a6033433f8db7218612cc6da8033087e144c8b7829aa593125424152c79a3a470e06d80d90b52186a8d6c0d9019a448c14291c31a8144ce03286c50f561c7c1428011000e44ca362c0650d8a1bbc8d652c589b2444a8d0d1a10515354e6aa86171aa618a46aa52c38cfe0fcc5ba52c19a9a430c6a5475f8f9a1d7a936c87503de34140fc8d11083607ec68d92bd03b2036406086d50fe21cd41ab861d24d945168a286d4a57f4a9c66652bd8cfe134426a8d172186345295dc4d10996135492d52b99b2e0ed468652b7865a495a8a7c0170182453c35252b58f561ca2959cd5b1b02025c8a952b182264ab2957c32f0c354aae9558d3aa52308e494852ad80de07fc0b052ab87a6364a3b9c7e10ee54aa63b0877ea54f024c17882d4a54b13143578d7f065e4a8e3148616a5431eac380529fa3e6030294ec6d70181428e06090a309d94a6e06084f32147428c36a5299865e18ba94bcd8107a6365a94ac09706614a4e938842299b706940d4912119b54a4604b82ed05ad4a3603280e3251933d60b58cf4a51f03ac0718d431a7a4484668528d813a01fc945d20b0d994a260868154a50f0cb420942c9811e0b22942c3f308394a0e3fd87538fea1d4a940c06501d60774107815524ff469c385527d8f9a1c9a0cfc685012a19fc0cf9103022a075c04d88751996339c0b78d04a4f71e5c93cc7610da549de04e872924eb1eac3685121812603ec17e9120a4e7453469452718fce1d9a358c6b10f2d0cc611f833105b149be3d586aca4db21d406d81fb0c2e49ae68d86911a3d49a624b91198182446403f5267803a01340eb81a08f431fd43d050e38a7e36ea3a8d0e30ea11f9e3f487e6a4cb1b7406052599a5a21d4688524b9a1e48fe43a8d2a90031e743d68800a17705a41cd48e386fa0e6a09ac8e3026a34ac85d8da4a46f0b646c250bb90ea1a1434092372176194c32383caa46f194c32383cb23cb1064932924aa17710d435347218e4242ec1a751718c3e301a883cabb07e62b2a85fc23123ca448a353d26517a50d460349123050a470c693413591c604d4920800d246e34a41a88d2500d20c5c353840f082643741d980db03e6164430b8d210516187407890be8d4f238c09a92371a520d44692831700d202dc8ac8093001a490434286810832443c883843d03e6105c06f83b309be34cc69a809101ea1a9c1a78d270e720b643f082290e360a121a8c0b722b2024c920917106a148de92086530c8e025443a9259227e00bc1e682d906a23652471c1350ca6191c47192411a5621d492c81f908260f341b28371052e2bec309923715e9238e47186530c8e48fc696926906ca499c9325269a47e34b447186530c8e1004555926787920a9469c52658802) (q (ReplayFast.packedGroup 6 0xd54353929525464b6c8ca81d900ca445c96d8077252a46540ec80650bf2447a353cda50692036c06c861700ee4a5496d91e317a61a9c955829722c9478e06d80d90c2e17b46d843558d021a14102807701b60364357861710e210e494a92db0cfe0d548838c2917aa30ec1628d931a4e36143488187030610046c781ff1a16460e0b69280a20f106c6d2435580ee4a5406d80d90d5e185c43892a30d021a14102843925b607640329107232a0d545ea8c3b0c064aac6df5107883636fc88384cd09a6135c92d5107a5b601dc94a919503b2019488e46af840a01dc94a86850d021a0c90892bf10e218c421c92a30d5e0a841844d59a3c637342678dd48d5f4af430e92db00ee4a548ca81d900ca460c9638d5900721abc16f91071a5a4bc40d4928ca20f106c93a910706aa180c69d46afa5b607fc03b929503b2349c6c28d0b0352106c08686af08024a028c1c065007a01f436087e10e720d4c96582dd1b09356603b929525b6076406392c703fe4b246838d5f1a46334c8c18d5907a61aba964c2a100ed4b1e1508d66a5871b5406052bda57a07fc6d652bf80ee470c6d752bd82da343a93ac41b07a62aba908c07701b60364967861d25b601dc94a919503b201943408683242221c431892a3252a0a8493a5211a5b601dc94a919503b2019490892a301821b543f8873525963692951d2dd0632361293ac0c1223a1b543f887352596361416e8d5ea42301dc0fe8205252a1a14340843d081e0ecc90883151b05484696d8077252a46540ec806501821b643f086eb258e05b49448d2aa3cb465469391b78462344a8d8c67f09a213548d84cdb81b20334114823119b5446e88d835687e336842d38d9880ef01dc0f883f125b1449e1b482d49b83370419283271ae137066bf83231b7d354e8db8dd0970b4b246e0476f892e13b21a8c5cf17e501de1f8807725b6076406c80cd00ca340c6848d1b011a0d4495e876f1a160b640198b851a3e0c946a98d1301da038c95f8d0c9aa7036c06985910b2e122c68a4b8580ee4b6c68183f11a36033406d80d90ede342c68482d5257a0d4404681d900ca186c30b8591170a344c18b83691a19344e89382868edf01dc1f88d1b257a34241a892db1a0602340ec80db01b2019418e876f1a3e186c2c882870e3e1eac36e80c1170b03bc68c476f80ee342418e83f11a364af496d8d03011a076406c80650ede345c29485cf0d2234444998d0501d6030436b87f30df61e1425580130356062a3b7c0db019a019433f90c30966345421f844b0b2e344c01f849509061dd43f8876f08c51bbe06d80d925450fc603b81ff1a1d0d4606c80cd045208c416c8d0a80ef076406c80650ca6191c0a683f11ade01dc8f283ed06460ed41e8835124ea354c07186ef03ea48448d68cd10e364a9c3f08d410eba4bd2377c3ed029a4b6c1018dad021a0ed419180db01b203340328b8507a61bbc14582850b2208a430d82d925831a446c946ef83b21c7c3d586ef02b614fc10e86e69aa70ed41a8810d011a0c8c0ec80651aa636b4961822b050a1c7c3d586dd0dde03042a1815a9aa707641da832306a2023406d80d900ca07d490891ad0e3e1eac36e80c11aa64a3e33f84d309ae4b0293ac3f11ade01dc8f283b5029a194c32383ed07a20d441918065067e03b494792f3242249d46ef5211876a0d441f686850d0207d421c86e724222e2a93ac08d064619fc97b8d8f07a62dd493a8b7aa5ef076406d80d9019a19fc16c82d500660b6c259911f09a63742979c06506460ed4076928f06a2023496d81d901b203345c28691222e4aac16d82d4a51f036c06c861b0c2e164430e9141a51e0a2a1a8c32325b6036c06c80cd22820d4438b87f10e6a1a4469d86170c3a4bcc69480ed06ad4bce06d80d90c2e4b6c971c6291a714b0e06c8b8507a64acc6c192911ab92e1633f8b8516e947968f28da4a51f42f41ab51e581b205341f889331a89336e16c8d4080ef0fc40a692db01b2336c89a80771a5a24cc690513583ea08046a3407781b205341f88cdb23ca106403b8da48fb71fd4244c7db0c8901de6b783f1029a036c06c8933081e0ecc03b8317063a0c946a18d411aaa44941b4861680ef019408691351a9a14a4268808d03b2036c0698075235a1c7c3d586dd0d5a1bbc38080c12512056c0c591a500ee144c0d28d4b251e08ac244843f002d44d60ec80db01b2033433f90c30966352c019851305b2056c6a086ed063a44d489151e59b7624cc6a84cdb9ade0fc40a692db0ca6191c1f683b507a24b0c8f28cdb228248446d6527583b2036c06c867f24ea0a2c38f87ab0dba030425086031ba2377c86191b2a4eb036c06c85910bfa186c6ef5237813a49d438f5211876a0c8c0fa808d246e352c6a781f503b2019407784c9242148de0fa808d03b2019433f90c31a9a12846a780ef2423030436c87e10e3646b28a0cd3703ea348266dc3b525860fcc5c2c53f16e51c761fc92c28dcf19fc5c2840117990fc61f886e71ade1a0438e83b3081e1a14102843d040205b407581d91b5a336c6ae917d0d821f84385821499b74b6c695808d02da03ac0ec80652522336c6c19141063a030426584d109aa48446d4517d80ca4b8a373c3f102da03ac96d81d900ca45f491b92e725e634b46cb810d25124a0437381a503521fc49788cdd0d7a) (ReplayFast.packedGroup 6 0x19fc259844b004e1a0c195931101bd35ce99280770cfe35cc262854c8b6b0ce42da534188362f4a991c64f0c8e0cbc30b861b23924d026b9d32500ee19fc6b99322a69b0ce430d8dcb0b521cea6e5c32b0b6a185c3148dcaa68f019497b532783ca023499352f980ca4be299bc4e109ca3732985c4971b9d35ce6b9831f011a079403280c1266e14949a386d50fe21e346e784972616366c9a5c61f09dd4d26032800901014d1e99b84711ae60c7c04681e500ca14946bb91b7a40646da9a2c61b0b5218e29a1c32f0c2e186c9a0c6290b794cde6b9831f011a079403280c10daa1fc43c693250ede01dc33f854d266313946ed4d73a64a4cc46b9533388362922998c67f00ee471a6b9d32500ee4cbc9999331064e0794992808d00ee019433f80c10daa1fc43c68d73252a4cdc99dd295267636346c0933f8c3e464a99ec07723714cee94a82a51b2135ce998932500ee19fc99c8d73264714948e98dc49ae7025c193808d03ca019406086d90fc21c6c03b847119a635dc9018287051608a41d983b505b2345c06a816499a7023403280c100ee19fc2238cd31ae603742a64d73812e1b5c3f986a50daa1fc435e808d00ca0b6411482391aae00f400b8081020e1254677850d1ae5334e04b806500ee19fc2cb854d01ba0b641148d128303025c046806501824c9403b832925224a9c16a82d905b608a40c091c90daa1fc4364808d261e337a0c0c08d00ca030436b87f30d4a1b543f886c919a600f46b18d7719aa111c0c04d6380ca4c8a669c6d70fe61a9436a87f10d9202340328d6319a6111c01c81818302027299cc327011a079403280c10db21f843bc80770cfe362c6b59335266f474c6c453358b2e4c0c6c65331a64a4cbc03b9331266747246ac53319b26025c19883ed1b820794046807700ca19fc06086d50fe21af46b48dcd23a713842a64d699ad2125c6ed4d69812e01dc032867f010200e401e854d19ca35a406e91d2a5d31b643f0871b1b26025c1988d7f07da370403b806525d20ca411582d9050a009401783b3076a057c68f532f8cfe01dc996c4e50a994cae18c83231ad94ca63408683066a185c30d85a70c7147160328d751b12025c19a91c4a64f04341da86a2a64b14846d653238b2e344a990c6810d06187c31a85fd180d4c7e6bd8ddf0c9e191c6e485c1263b165c60052a786524a9a98dc2cf002206220c0c181002d4c6615285b6a62f45346a753158766105a989c44b262303ec26152fda5fa12ca6a5c0651b9a352c6e1530f807202821aac59706a94c360329122a6170a946e95309a4161c92983c357217a448a981c4c700ca111c981530580ca4c0e24b84828e2f448c38b919b25ff1fc42c8873525fe184a6b3c06506620b646bd82390646478c6b3530181da038c66c513b80ee105c1d986810d0618e46cd85a9062a35dc499823122763532887d10f06c54bfe30e8356a5fb009c06f52fb812e0cd416c80330cfe137c25952f98c364bde2c88d12a5e701946c58dcf012e0cc419a80ef05b2125c6bb82390646358c8f1c0c1007a478a978c5b51b8d4b366ef85131a3d4b066c292bfa582363a03bd2bf259a07d40f9807701de36e496dcddb25ab1a446eb52d39baa4b3e3488dd0a59b4b5403b4dbf9a3e36fc08683d303214b2694a8d82a58f430c6db92bd8b9e12a295dc69125a54a3e68d85291a2d4a06940831f064236d42da8dbea5034a546c28d890b6a444a93ac7e10d51441e8899106a22319fc88851079b0a0c846df4db38966441c2258db2a4d7465493a8191021a49aa93ad2ab07a61a3a92dc0db018e033433f86830166008402c84b30975484606091e38daa1fc435e8080a3af35040d38cf0a387125c0b5807e846b05ac0ab407780ee08d46d7c2a51b5d46fe0c48539032145be2898d16a26b04d48848d3a8957173c2555113863e4b32883c6d50fe21af40328d4b807e12540404d498fe21e342774b85a4161e42357c31f07a6004c00a819109460b3a11acd9500ee036c06c86810d0608d430b91c30c710d5603291d6846b0d5496d8077252a46540ec806510e24a8c357823500ee4a5443892a306aa4b6c8ca81d900ca1a143408db11a9603046a486d91a42350421c87e107a62f4c3bc85cf1709352e269916e9a9307d46d886911b5908d603b929510e24a8c1aa92db232a076406d80cd00ca19fc88382351a76355495581f103ea347c6ef810d2226030436b86d90fe61f8437d8779032214a46ea90c30966373421f844b0a26120424a8dc2846b019496d807706aa21c494a92a3220e46540ec8235226a173c8b780c10db21f843bc8b85a2de036c06680650cfe1a442fe8b8503ea353486184b31a9610fc2258483092a35225c2c0db019a019433f8dd1218612cc6e4843f08962e128b7c67f251e13648b74235a32a04d411a91359a8207d4347c6911b1d08d60ec867f07a61a3c3489135046a1c8c3f986d701824a3c8b7c4d703ea354a8b2d0c31ba108d63408683059e0b3411a822d0692301c31885c91812424c5fd51358cfe445e2928bf2a20f4a548ca81d90d5f44d46a38d2d1b7e36146dd81f125763444060810d0dae1fcc3c291bf03b24aec06086d90fc21de433f8db722de430c1d98db50d4f144c351435580ee036c06c86af0c2e21c488386af00ee036c06c861710e21a0434282050872)))) (q (q (ReplayFast.packedGroup 6 0x131426484cd098e4d8c888435586aa35c43bf80770cfe15340c0808d09c2139426e8db51b6236dc2cb844726d24c0a6a4c77719bf1fcc3c243558efe01dc1aa84c509921334263932322210d563bf80770cfe0d542a6476f80ca125c9b6435583ca1dfc046806509c213946e080c10daa1fc43c683550ede35d21aac08d03ca019406086d70fe61e1436a87f10d92137427080dd01a206041aa8497266e371425484a50b9e002466f4355811a079403280c10dae1fcc3c286d50fe21af432384e50c9e13842e084dd01ae06041aa8dc5269212921aac08d03ca019406086d70fe61bec0c080770cfe0d541e9819117e2040c086859702c2347a1aac08d03ca0194060835525d11dfe0c0808d00ca19fc3bf8d491bba36fc6dd8d711b6a079c03990c31b6e49ac6e080c10dae1fcc3c292f7094949ae197936b0c2d377633f84cb098e354a6dfcd490efe49ac6e092d326e219fc861808d03ca019406086d70fe61e140c0937b1bba4dd40f2808d03021b5c3f986fb07a60644081807300ee05846df4ddd8dae1fcc3c28181011a37729bdc073011a079403292f7887e005497b848aa6f30ca49b9526b8cfe4d0c19786170c36430c314859124d635f40f28181011a019419180c10dae1fcc3c284a51ba54dde03280c10daa1fc435e8081000e344a935d26b1af94dce04b82d5257b0db406f526b802a079404680650646344a6a4c77f03020234032867f01a20374262926b1b7636d40f390c309c636dc6e08db101821b5436b87f10fe61b243c284a50012352495e8d849a934a9c16a8d4919b949ae262877f03020234032867f03ca49ac6e080c10dae1fcc3c292d321864c5c9b98ddd26eb12ac9674ddd8d0612946ee922aa6e71dfc032818124d6131404681e51b82030496993710db21f8438d80d7087e00542468591050d4c5e36b87f30e461bec0f2808d22224ba43579316a6e335ec9b7c6911afd4c5e36b87f30f0a13140c0808d094a4442969cdc90d223732935c1e5098a0374068808d09be138c6e28d750646030436a86d70fe21fcc36486fb0e461e1425280090d5e337e6c492a705aa337c6a4c2db01411dfe0c0808d00ca19fc327864708e2132424b877f268637042e0926b1b7635c46d881e71a9149ae238877f268637042648181011a05ec03b80650cfe194c32381e501821b5c3f986fb25b2040496980990966009c01880df06524c5c93552d38db21f843bc86d70fe61e1423884c903020234969930526de12949014cd59ad64a9c66a536f8992060496986d70fe61e1404684a51ba94b4e22392d2a6db11c42408485087e111c9ad92031ba91dfe24b84c908e2060404680650cfe193c323877f1b7635c40f3936d1b6237042e08d498b2e030464386d50bda35229b6c0dd0992060404684df1b6e111c9b493030b22184c9b5c6291b794da63bb93678fe61e14252477f8992023403281e50efe370406086d50fe21e3424b84c909d91dfe0f280dd01ae0344264808d00ee01943bf936701820c7c1918d7b1ad6144c16c8d09005e05829b3c77f09be037426480770dae1b643f987e10df61de46a793050b22184c3148d1d01ae4bce329864724f30f240b2477f89be079406e80d1092e1324046806526ca030418f832325e635ac22392a705aa120466a82db0efe49e4987536580ca1b5c36c87f30fc21bec3bc8d4f0901377695384be9a3b37742898d1ca3af035c329864723ae4c5e1e48166a3af079406e80d1011a00bc081811305b206440c583d323ad353e0f28181011a004c223819107a64bca0c0cd4f030203ac07680ef1b724c5c6ce51418182468c0ab43f180ee019434086830676104c20b86170c3610641d9861d0c7216442d383f1228235d29b1c07726454d8604984bea6bf05ec0ed91fb1a8e4d761e08416a6b719fc992c099096506060c0867f264a01dc2a641858f1a13b20c0d32509c2369c6d58d4f264a139426e8181030a21c42928db6a6b34cd42f98c06a40b1b643f087790daa1fc43c684972606165c9a58d6c83034c9426e8da9240a4c942728db10302173c24b8be0a40b061499284dd01ba353c03b8183030e14946db8417082645341d983c1083235348c18d16830b4c940c084dd030a36a499284e50c8e138432785c11b62173c9028c00830b353c99284e51b62060419084dd098a0374046807700ca061406086d90fc21de438d8d6f0462165c981828d262a36da0c0d32509ca353c0c09359252a21c46c25359a64a13943408683030218d424b8db109ba138426280dd01a205ec32786470b82334416a82db19a6061499a8597264235b299ad1eb1805334e8ec808d00ca334c6cd861f2239476618d83251ad9334603280751b0235ac2cb91d883034b246a7932509ca36c426e84e1098a0374068808d00ee019432786470b824d649ad935d03024a9c6c28d6b229a0c9499a91910dbd06066a78cdd030245340ed8cd0a6bb1a0c04d84bea6b7362c9018db705aa47ac209836b18054d66262808d030a060c9ab8181254e360a0c0d32509ca36c426e84c519ae33541928180a6af00e404f86cb0fe61e3c3b75355876a4d4e2e78b7a9ae713846e34d4fa64a35cc07580ef0aa2353a9a8c0710656037a671cce3254e36329a1c64f0c8e4d0a9a2c339268a185a6b9c67f264a01dc8e38d72a69f126427653118132) (q (ReplayFast.packedGroup 6 0x1dc03284e506b202f40f391fd1af6367c209841708320ecc25587171b1d12ae06e80d105b20b5411482db22bd0d6627280dd06aa023403b80650956105c1d983591af6367c18b80c1245246aa1acc35506b20af46e3879523af0c746b64dc786b201dc06e84ab082e0ecc26f808d00ca030436c87e10e36359c9868d769acf02343bac06501821b643f087790daa1fc43c684971b8e4c0a1acc0dd00ee12ac209841909be034424b8355011a01946b382d905aa00bc11c82db2356475c18b8d771aae00f404086bd0d821fc43f087750e724c0c1ac859124c1475e06e80d706aa01dc0328d9b2566111c01e80810d7a1fc43ba84810a26058468651ab81ba034424b8077082610646b382d505b6019406086d90fc21c6c88f8db380ee037420b83b301a246ac6b64d6780ca36046b5831701824ddc97f86d48957139406e80d1092e0604046867f095636ec6b38db28957137c06e80d1092e0d54046806523ae12ac16c8239125e35c46cb8d5f062e478a497c49706aa0234032932b125d475e26f80dd092e0d54046806523134b74497c92f018112ae26f80cb01ba0d540c0808d00ee01946c08d851ad60c6406093770daa1b5c9b285910fe21fcc28986130d7a1cd437d8d0b0c3a02041a991d7007200ec16d8cd7231233c21aac07706aa0cac25584c525564b549788db109a64b1a96ad2ab098a133c963d3111b9d4aae26284c9099a131c88885b526223712255c4ab1b554a0634084e50aa945962728dd69ae703049b386d689570d5419580770cfe35cc25581e526be45346e5c54d23f912ae03b8d730cfe12ac2a68dac895712ac8a692d4895735cc1aa80770956372c8b292811b7647246da5281a52a060403b867f237315341a8c67f1b92363c6ef90c307a60d446e851658b6a4d346e44dcb811a01946b98355065612ac94080c10dae1fcc3c29295030219fc6e591b9258d372e6b98dcb06a912ae6b984ab092e0d5494a933d1b76060433f8db3a5ee363a255cd7306aa4a540c0808d00ca19fc8b2910701821b5c3f98785237236146d884ab1b6e02646d951b99ae60d54195929500e206040bd80770cfe4b5408080df11b21a4495551659ae60d54195807100ee1a0c8dc91651a8e040406f92e18126026425f51658a7a45928dcc355065635cc30d859100e20604046807700ca19fc96a810101be026446c8d4f080603026b9c35506564a5403b8d7307da453420b935f07660f048dc927f1b6202340328d830642030436c87e10dd6343c9709288a4ff138c6d35279a4fe08528dccd7306aa01dc19584170782104c20c83ed229a4d7c0c0808d00ca49e46d892d51b5a13748dc832101821b5436b87f10fe61c1c3c284ab1a9a345c0b682148957111c25552e98902004c223815b1a2d4b5629e92d8a4f335cc27292789ae74b546b981e523fa13846da4d73a5aa0d5494a8d73220e060404680650cfe030436b87f30f0a4ba4963cd851b6a4b1c6d852e986aa4a546b99107011a019406092d5030219fc3408683262e1a4497483d317e6173c2f685fd17ea2fc431785af1b9213746e252e99b1e13846c452d5a5aa07946d252d586aa4a546b991070302023403280c125aa1b5c3f9878525d236ec26e8db7088e1292974c355252a35cc883808d00ca030436b87f30df61b543f886bd092e060497483d325f306440028080a5d31b543f8878d26764ba296acd731b4a023403280c1092e060433f92d525ef0f4c5ed52d58d224ba26b9c355252a0604046806509ca137c27191fd1ae636d46c48dc5063e4b4e06086d70fe61bec39187850d5d47f60f281e71b7535ce04680651ae603048dc831f1b4946e69648354a2cb1a0410285549ae7125c26f8355065624be36a8d4f0fe216443c6892e9a9f1b643f087790dae1fcc37d9303260a353c6db435580ee0d54262916523724d0c8e48d72a37336c496284d723f9459626284c9237237721aad16506aa01dc8a68681237215528b2d16506aa01dc93c91c91b4d49e68a692d8a2cb0d548a6916503b635128b2d1651b6235bc03b8355065a105c1d9808d00ca0c942cb91a0a2cb45946d551a1a34203028b2c355229a139493c84e322ca369a93cc1e703b635428b2d1651add49ae18e9122a2cb0d5426f80d1065a01dc209808d22ca0c7493c8da9088e49ac98152798b22184c314836b05aa3642935c181011a4da28b2c49700ee0cb420b83b300ca030436a86d90fe21f843c687790e3645949828015051945961968dc78b2224be309861d09e50d561aa8db906aa01dc33f892f098a153433f8d73258a377c26b84d322ca4b4a6b9c4c50cfe4d0c8618dd709a2373a497c92f06aa4cf40c0867f0c9e191c06880dd09c2139426e93311ae635e46e785c10b2e321c5f885cf07e617b499c8c25191236fe1b582d4925f07941aa808d1b7e371c9b881e5011a0d546df8dc71b8224bc23892d503ca023403280c10dae1fcc3c287230df6060497486af222124be1aa818100ee19fc32786470b824b4c6ed8597125e321c5f883d30d2217b46c793791911371e03b9343065e185c03993731af23634191823125f136fe1aa8dbf25b51abe35784a49b7f037406b81e506aa023403b80650ca6191c26f84e31b9e375c6bc8dc70646030436c87e10ef21dfc24392791a311dfe2c886130c5237621aac77f06aa) (ReplayFast.packedGroup 6 0x60404183550d021a0c31a83590d56079406086d70fe61e1439186fb095112261a880770cfe372c0878dc106b20d5434086830c6a020c0c0808d00ca12246d88d710d56187c6e380970b22447468982db24a512260878dc1011a019406086d50fe21cd41ac83550d021a0c31a81810cfe122430f8bf507e60d5a244c10f1b82023403280c10daa1fc435e818101060d5434086830c6a0d64244807306a244442e8808109324bbc6e145d1811a019406086d70fe61e140c0800909490d461ac83550d021a0c0878635010606042e89295220e1aac0f283508d5719fc6d88db51b0a187c8618db286a3023403280c10dae1fcc3c287230df64a541aa86810d06043c31a808303021aac27083508d5719fc6e68d890c3e0f4c5fa45d186b20d543408683021e18d40418181091213848fe867f0302020c08783550d021a0c31a83590912430c6e080dd01a2023403285d11b6236dc30f8c8d223a173c16d82d51b0917460c08083021e0d5434086830c6a122427080dd01a2174416c82d504520b6c9b8808d00ca030436c87e10e36060488f828507661c722e8c08d00ca030436b87f30f0a1c8c37d810f010606041a8c3510d2212a688886af1b25122632786471b9a17046e3435986aa043c0418d971b32368c1ac933d1a210d661aa84e11a21043e0418355021e0d6493f871686b30d54088835907e21e5418b93291ae90d6603b833b082e0ecc046806509ca138c6ba8dc9062e079c8b380c124523622088cd9909c64ca42da83f123ae3602087c08306aa0604046806506b2043c94a87172546139426f84e323fa37146da92d31b11043e041835900ee19fc2448dcb01060d64244835503020234032867f021e36d46b890c326520c5c6db8d85018208c436b93470fe6186c30886fb0f0a033c064861d223a0b6c16f82dd19ba357c02b80b3034a12a4162818c821f020c1ac85e906aa060404680650cfe1a04341831901821b5c3f986fb0ba218e435583d317e606440088111021e1dbc5f885610cce16643ed87ba8edf169c9a38d748d570d5434086830ba218e4046806501060d6418c80c10db21f8438d84890d56362449780730b4e126424584491b0d1aae19a93290c3616448e245d1811a019404183590632030436b87f30f0a1bec24481810cfe18442e883d30322004c0089347094a1aaa2e8c08306b2122430885910c2e0cd4046806501821b643f0871b238a169c6c844898302023403280d101ba139427191fd1aea36d419180c10daa1b643f887e10e6a1c6c24485910c26187488e835705b61c7416a83b322463622244cd7500ca47048e243598bd20d540c0808d00ca19fc6cb8d9903ca430c27193291b3616d46c092971ada4cac1188bf3268e03042e88bf10dae199c3f985990df61eec0c887f50222043c244408386aa060433f864f0c8e1a043418471010618d41ac88711b6217046e38c891ada165c2f68c8686b30d6403b867f1b96020c3b79295220e06041aa86810d0618d46b38cd28edf0d543408683010618d41ac847103020234032864f0c8e37042e0876f018207946d88dc71b2d1dbe23886470c9e17046e086810d0618d424b80770cfe1b5436c87f10fc21af43bc871b0ede15346b18dc7259a01bc6b44dc78c3e32226b4c07700ca35fc9668081000e0a141d981649ac7365c6a7cda31a231a446cf4083892e060433f85e901060fb42088c5281070d541ac871700ee19fc6e580828e2f1a04341934481070d6424b8355011a01dc032871725ba030436a86d70db21fc43f987e10d7a1bec3bc871b1ac60f4c6b893772246020404185910766002430d848101aa054c0b28d108e2f0d5438b8d4f26560c5c6b84d4f8e2e0d6424b808d00ca030449792fb066a4bac6a7492f811a019406086d90fc21c6c36b87f30df61b543f887350d7a06046b58d8526ee02042c88005000e18440c882850c3a0fbc1ab471786aa365c6c092fb066a24ba1acc355030219fc340868306b24a5438b88710c6a334c6b481e523fa36c46c284dd0c3e36ce6db85cf191935a60c0835506b24a5438b88710d021a0c31a8cd3220e359e24b808d00ca030436a87f10f1a4d2c6d84d638302023403292f899a719fc94b8da317e617b45fa471786b2037403b84e50e2e47f49ae919c8e2f137c2728359252a037424b8355030201dc032867f0e2e105c1d983c119a6358c18a8d4b18d20b1c5f34d63892e023403280c10db21f843bc86eb25d236b46b3916e9a97367c2898d0c99a711c46c78d8b1a16111c8bd85130de24aa4240471789be037424b8355011a01948c484df06b24a541aa8181011a01946c28d811b160c642238d7286b3125c23883550302193c32386810d060d6431a85c119a21c5c0f28db11912187c6698d96991319fc64685fd1911334e0328d6d1b66165c8cd471786aa0d64006835506b2334438b808d00ca030423886470c9e170434086830c6a125c6a58cd31af635c46bf84dd07a6481490193349a970d546688cd326de35c2669c08d26ee165c6d84cd1a3b236c238bc6830d0a0d5406e80d102f6125c1ac8cd105aa0b6411c831105b611c4046806501821b543f886bd0f1a1c5c6a584e719a635a26a5c49708e212dc277861f1a95334623886470c9e170434086830c6a33446c947179ada4acc6d1822b1ac50d6606e849706aa))) (q (ReplayFast.packedGroup 6 0x20c03b867f0c9e191c3538d6319a6459494a91131bba21d40d1802f1a3a139c861931889cf4a54041813509ce16bc6c88de10b9e374a8b2c0830d4e358c66984871b8245926b1c0dd01a2020c09a8077266e472426e8d630b9e37128b2c0ef098a0374068807700ca19fc6ee8875034600bc081811505b2457c24f90c3245635d468a8cf9011e0ed40b59198a2bf1314041813500ca428c04780c10db21f8437591090b9e35dc68b8dc719f544260328d1f1a02371c6bf50a3898a0374068806500ea354c6b58d0b01220ed406091a32449377607784c501ba0344041813500ca19fc6988d3b218644246999291254e0b540488d23199e0b6c060803d23e602826aac49701de131406e80d100ca24bc6a98d1719f6023c01d816b22311a9e32384870d4e21d424480d70cfe034403b81a3005e193c23880dd26323472244c0dd01a219fc03b81a3005e0b6408a810310ea020c09a8d5509ba12246e5c1e91a3e345c303c5cf1a15122688980ef098a020c09a80650c0e35a404780c10db21f84375848900ca165c68f8d011b8f0ed4911460781de131406e80d100ca24bc6ea8d771aa6345c3038cfa9aab0374068867f00ee068c01782d92226125c07784c5010601946698dc7258133966aa916119c9181e0478231076a05ac3034dc7811e428a6b4cd930b2e35aa353c083026a34ec6b492950d4d35a60418d3b064e125c07784c5026a34942cb8d690d4f442426e86a69ad3020c03292a723ce333a6afc0830eff34ec353c6911a6d121e04180770d0a19fc1978795090e34b46dc80952292068c01181151ad2020c92c8d2d0cfe025403b81a3022a33dc0b5924900ca131426f84e509c636dc6dd8db5088e357a243c32f010601dc342867f0d4e371c35380771b32372c3bf9343090e47246ee477f865e1dfc30b4487865e1a9c30b861b0b22121c3ca808300ee01943298647268601cc8e4937306c6334c35583d110ea349419191e49b970cbc30b84710efe4d0a6ccc68325c11dfe03b837326a11a9e2438795010601dc33f80d1098a137c2728cd31b321a9c69a91651b9e21d40d180911a32040c2898be708061dfa6ccc08309ca334c27184c501a21e5419780651ac6023c18f80c10daa1fc435e8d988d4f020c2728cd309be131406884870f2a0cbc03b867f0d4e354c6998dd1011e0c7c43a81a31a2e040c2898be70eff100435146a78d4e4a5404184e519a6131406b80d10f2a0cbc03b80650cfe1dfc43a81a3005e040c08a8d1d0b224c0c497877b063e1f346c78d0b19e21bb46e4c51304693476329864707960a6a3bfc6a7252a020c2728cd3098a1e541978d27063e1dd2353c08309ca334c26f84c501a21e5419780770cfe1dfc6bb8d531a663744191808f0d4d1dfe04184e519a61314068832f00ee19fc3bf8875034600bc16c8d1d063e35961918d6a9a3b111c04884970f2a0cbc032892f0182164436c86130fc218a43bc8d1d09011dfe04184e519a613143ca832f1a4a0c8c497859125c6184a243c795065e020c03b86850cfe121c6968db9012a45240d18023022a35a404192591a5a19fc04a80770346045467b816b249204d403284c509be13942718db71b7635946da44878f2a0cbc04180770d0a19fc3bf84871b8f34d46e1c0952292068c01181151ad335a406f44878f2a1dfc04180770d0a19fc6e184870b6a34c404a914903464d4408a8d68890f19fc3ca877f2686430c6e1832f0c2e18a4243831f011e020c03b80652646334c6ee80c10daa1fc43c68dd30c3a1e548544dc3865e1e543bf86170c3a121c18f808f010601942648497267a334c94d477f8106139466984e309be13140688487063e023c197807700ca19fc06086d50db21fc43f086bd0dd636643bf8d3522ca21d40d18d19020604546d9c513046a33f26ccc08300ee019433f8d3110ea068c68a811519f2361e01d8d6782d601f23bfc08300ee019433f87751a66374443a81a31a2e040c08a8513046a33ea353c8750346345c08183b50d4d121e197808300ee1a1433f877f090e4a546c68d27255602548a481a3022a359c9a88d6981f604040eb4d678106349c43a8d0b0cfe025403b81a3022a33c40b5803b026a019426f84e509c6354c6c78d631acb128c6afc4970a2601fc2408d11a2a21af2671c08300ee19fc6968d85012a3442243c32f00ee121c9a1861b0c2e01cc2d393731b21121e3bf832f0106034426f84e509c6357c6b18d5319a60c8c243477f81c603bc671448781221314197808300ca030436c87e10ef21dd469a91650efe21d42438d189ac7020c03b867f1a6234446c44d5f810601dc33f8d251a2235aa6a9c08300ee19fc6998d8b1a2346d40d14cd383d207b468d88751a6d1dd60488774925f019404886df2605020e041879581de36aa3c2c065260d1dbe20d8bcc8e3b15346dd46af8d0a1a0435786530c8e0f22373c1a5044d1abe21a86aa8107020c6d546ab8e3a1b9a2e8c41b0dcd12ae33f8d52895301942554489a37635fa1acc2db069d0d5616b82db22390d4603280c10db21f8438d86d50fe21cd4891934707f2498a041c083099213342638ddd265e44420c0c3d3076a2dd2087c67f1ac9020e1aa810f001a0d543408683021e18d4041818100ee19fc1ac835109124a5435584a90d2246e2254c10f09124a54883808d00ca) (q (ReplayFast.packedGroup 6 0xa2e36a87f10d7a01946c38d00846b08d41a8848700ee1a0c6e0835510ea0a2c0f481df1a0a458425f428b890e0d4411a8dc106aa19fc04a80770346045467388751bb20d446e08487046a0d542ca828b09a6131c6ed428ba4aa024433f809500ee068c08a810319ce21d403280c10daa1b643f887e10d7a1bac88486c505164b446848d6719dd0a2e048806501821b643f0871b0daa1fc439a86c905b6020c09a83530bd6344c145800704560ed40508d0705ea3332362c0651a1a33cc6e38d6c8b2b19fc04a80770346045408188750dda44ba1aac08300ee34ec6c88d291a6634c4692809109a60d548e48cd286ab03b404b8083026a019406086d50db21fc43f087350e36165468183b523420a142f5822906a9165607680970106165401782d705b60d4c30f8d348b2b01dc0398160846b0d442438083026a165494a8d9110ea339c3628dcb1b2219fc04a80770346045443a911308e2356403282350eea362c68b8cfb011e00ec0b580c10daa1fc435e930b00fd1dd633f80770a9a444c032809101821b543f887070d7a020c09a88750c0e19fc04a8077034604548a481a51ac633f49ab85cf1996339420d820e846b364433f809500ee068c08a810310ea11c46ac8083026a01943ba809101821b643f086eb0c0e1dfc2e792cd046a34023bfc06519e237246c746078c0e347a3bac0651b16345c67d8dd1011e05ac28991408d8b366c6c085cf1b45165627388751a72121c1a88dc109ce19fc04a807703460454081802f10ea339c362854d06a2370424384e7012a21d4673867f00ee068c0178103022a1b142388d5900ca347406086d90fc21bac2ca8351090e370427388751a3a19fc04a80770346040c67384711ab21dd43bf925505b633fa68ec64708e2193c2e080911baa345c6e892030a26249267fc4710c8e193c2e080651bba447c88e859723d60fbc8d0477f9b364ae46868d4b01221a8a3bac4e7012a21d4673867f00ee068c0178103022a1b142388d5900ca1dfc95f8dcf011e46da362c0dd05b2457a273c0831a550d4624384e70e2e1dd4273848706a221d469c84e700ee19fc2a6848709ce1dd41a8809510ea01dc673867f034604546aa8335265601943628d6b25a234246778d7b011e05ac91e917e8d8b121c273877506a2025443a807719ce19fc0d18023022a355419a80312656347467c848b1b8a08c404780650b224d1c8e084d10e3e346c67f87ab076a05ac3624d55a6561a04341861b0c2e18e42d38d751a7233e668a8d5519f134766788d551a150d46995808300ee19fc6998d250a9a020c69893291a4e08c40488d2901da334c69b91b106a11dd627384870e2e139c68e88751a72121c673867f012a01dc0d1811526561dd419a877f1bb335dc6e2cd1719f635561da816b226534e604181e903be334c2a88d0499cf01dc07580ed22ee4c023bfc447099e0244995867f012a01dc0d18115020621d403280c10daa1b5c36c87f10fe61f8435e86a50dd61c6c3bf8ce70b2b342467785950469339e33f809500ee068c08a810310ea019411880170076339c1da91228eff19fc04a80770346045443a8cf11a161dfc6b54d1d89ce020c6998d1d0672186c2d48d389a3b121c0418d2900ee19fc2a680831a4a1dd419a8d270462133c048831901da019466980c11a261b542c887f10c221e3430e91931a691dd623891b289cf121c041807700ca19fc06880dd098a1394271879519a6139c43a81a3005e045416c8db90eea371468a8cf9012200ec0b5917e8eeb121c06e80d10cfe01dc27381a3005e0b646dc811510ea020c2728cd301ae1dd468e85910b5235526dcd2dd254636026aacd551bb133f63ca806519e2342c6c6803b23851dd606e80d10cfe01dc24384e7034600bc16c8115020621d404184e519a61e5426280652656428c04780c10daa1fc435e8cfd0eea35dc68b877f19f533f63ca8d791a3233f43bfc16b23a11dd626284872656020c2728cd30f2a03743ba44e781061394669879509c6131406e8d291a6634d469883190ee9121e041813500ee019433f848709ce34b492c8db1012a068c9248031022a33dc0b5877f011e0c842e78db7218612cc6da84c509ba1e546dc8dbb092e07ac88c477f89ce338c1948d8489cf121c03b867f0d06139c3bf92950656370c6c8809909664c4c9a8477f89ce020c03b867f0efe459404c90c3096634c401881a2a2cb1dfc2438dc109ce01dc33f91651b8615348b7512f80ca347c6c98d7f03d20ed48979108a2df0ca40418cd31b9e1bb4255c69109551bb633f809500ee068c08a810310ea020c09a80650122134c2e78d6b19e2342c0b583b502aa1bb43e686db018203ac0718d4122c2335a6e7c08319a619fc04a807703460454081887500ca364c6ef9109011e4b1437687cd0db6373c0605165810601dc6988d9100e6025c19482d506ce037a3bfc4e700ee19fc2a6848709ce020c03b867f22ca0264259803122061dfa8b2c48708e237042738083026a01dc6ac8d5f1b860ca495f808f2576377633f809500ee068c08188750106334c68f92cd1afe0ed43518dcf81d6038c6724dc38d0a19fc6e14d91810644d2353cd0b23063502273c4e70d4e358e06e80d1010604d403b867f2662137469a8dcf0346173c01782d91b191a9e24392db09cf037406b80d1090e) (ReplayFast.packedGroup 6 0x2ee6b28d84817332ec1578dbc810714a46d6407780ee043c05c8083066e104c20b841907660f0405d8111229a47ec14584dd1b85044605d80830582043a05dc10f010601dc19b8413252a1a1434080bb046a10f48b091590222020c087823510e201dc05d8095066e01c48a484130d021a1420b843d043e037c27283c1017234340f58d9e846b02ec087808300ee0cdc20b83c10766104c20c9295229a370c1f8828b09ca36c205dc10f010601dc19b841707824a5405c91fb233e36448a683548107043c03b867f017602640418875034600c425980dd09ba104c20b893308320ecc14540838176026411a80b9016a02f4087808300ee19fc6928d2906a2349c1998413082e0b6420c83b3006612a42594351846a020c6948d250176043c00680b9016a02f408780770676137c20984170c2e10641d9861d0f0902ee05d8235021e0d4400643f18172020c09a91910b9e48d21a8c10f00ee21d433f833b0826105c499841907664cb4145c67f012a01dc0d181032292069443a80b90516460c0f58d50851734140f08d1a817708d405c80b5017a043c041807700ca349469480bb012e449419982d905b6104c20b822922d902ee0418d33017202d405e810f00ee3644693833b0826105c20c83b30f0a02ec30e871f0c2e184c3d584e30b221df469a93031a61067e27293428173043c05c8795033e0a2c160c48910e10a2e08780b90f2a067c03b8337082e0f041d9841308324a5404c867f229a139c8a481a307e2370c0d2810309be1a9c1908db0833f02e404c80770cfe08d40cf81a3006212cc06e84c509be3344243419f817208d408780831a4a34a418b828b001902e63ca810f06a201dc19b84170782104c94a86850d0216543629149247206940cf8871087a45848ac86ed017204463a780b6817302e40878083026a33cc6c08cd90222367401d816b0582125c94646ed9a1a0c54685419f8cfe1b1404a80770346040c8a481a5021e48e420b83b30826106404181350d0a45340cf86a703ae0b1c16080b112e11b1608780770826020c09a8d911a4e0c5416382c11a5245349408617221e0dac4334595821e0d4403b8337082601c403286850cfe1a0427380952292068c91c810307e210f410f80df098a1654060808f0122354a2cac10f00ee0cdc20b83b300ca1b643f086eb0b2a33d40aa45958106492a1f8c67f012a01dc0d18103229206940879239066e105c1e083b30826106494a807100ca45346e1819f0d4e032c262808f22960304675803b22890d4608786530c8e0d441f8887519ce12ae1e692b687e303b4075810f010649cc6904351821e01dc329864706a20c4c20b84e710ea0f321a8c10f00ee19fc1a88095034600bc8bc8235021e003425584c50cfe0d4404a80770346040c8a481a5021e21d411a833b0c36185c2098417126610641d986a707e2133c89d8d168957043c1a89241090f19fc04a80770346040c0179149034a21d408780650826105c49982d908320ecc0cf86a7011e030436a86d90fe21f8438386eb041e05546824351846a020c6948d331a4a0d442638d3486a3020c6998091021e01dc03280c122ce1b646c88d270fc20cec38d91f9082d08d6087808300ee194c323832d082e48fc1e6410f810601dc032867f090e043c6968d9724b2025443a81a319ce00bc0188103022a08d46db90c3096636d406e84c509be137467182d9220e36c46dd808f03d61bb406042358106043c92c8d2d0cfe025403b81a3022a33dc0b5848719ce492409a8091046a35c494a8d851b72173c6d8835125be07ac6dd835589ca1c5a1a8c4c5099e16d46da42358122020c08792591a5a19fc04a80770346045467b816b229206942438ce72492474435f87f30d9608d40ee8d4722c2027c66e4235890e043c6cb808324b234b433f809500ee068c08a8cf702d6339c8e886bd0fe21b5418b809100ca030426284d10e39043e243808300ee19fc11a810f00e24a546dc848906aa19fc8618099093e020c03b8351222234c40d180310966137425543518cfe026403b80650b2a0d440d18ce70062040c08a84b3098a13746a786c50dda0304047808b19ae458496c46ed80ca1b5436c87f10fc21e34375933f1a3236cc6eb46c580ca364c68f8d011bb6023c01d816b24d10d46041807700ca19fc6948d03232a34ec07684d701821b643f0877906a24d6c21f844b1a5e125424085130a9a34da2cac07710ea0d449ad803102c1122626f8716821f19fc11a808300ee043c1aad1c719a5043e243932b0cfe08d48618099093e020c03b8355021e34c46ba80ed10ea068c08a8cf886ab121c11a932b051619fc04c807706aa068c01884b30912137496d4355a6560a2c24f808300ca34ec6948d2523b6135c076835126b6112c697849526ee466c007828686a313746af428b8cfe430c041807700ca137c97d935b0062112c8818d2f1a5234c48ca803f092a03b404086bd0fe21b5406084c91a6908d6041813506a208d494a8d9110ea372c1a88235252a364433f809500ee068c08a848719ce21d488980650516345c67d8d8b007605ac047914501821314962854d1ba10a2e1a88235252a364433f809500ee068c08a848719ce21d4889806501220a2c06084c509a2134c2a68dde8517020c09a92950c0e019436a87f10d7a0a2c2e78d8719e1))))) (q (q (q (ReplayFast.packedGroup 6 0x1cd6082816902a902e603b80b9054632e2362c047002d02e604380b90b6f07bc8b08350896712cc687410f80ee32e205cc0770172021c08780ff214a165602780950d0a19fc93344b3876a35ba1aac06700d23422087c17b026a21d404a8077196633046578cab00d20c8c04881df076a043c66484d30b9e32d492a9291254e0b6c6588ca701ca067e021821e821f02440348077065e330c08784c701821b643f0871b033e0a34114823105b232d20cfc32f00ee16443098629198d021e6958da5033e021c94a86850d0612cc39a83d306aa0a9c14f83091b5216543628da10d021a0c31c81f50c8e193c8e485b71b6236ac99093348d8b0ce439d459587a619fc6ca8dad0a522ad416e8d5c86ab1cd41e984b3010e4a5403b86c506aa465c03b8cb70d0a19fc3418cb1061216521aac07706aa1e22362c077196e33043408683199218d43624735a592021a259cdaf010d0fc60f880de833f369434086850e6a10e404392950d06067c6cd8d4d1b16106c1e98bd307e20d546ea85ed0bfa2f545e885c70c61067e04387350d021a1421c819f00e212cc8f783508e9f03c40728cd889671a0c02680530981067e94a8077196e067c1aa84b28e6b021c03b874f010e01dc39a8775010e0a8c94a80770cfe332465a85cf07a6445a3bac08706564b6427286170c520a8c3b7c077198d1d3e1518cba8e6b0a8c660471da45e0b3a2dac4e30b691c5e04b9094810f34ac0438da48ddf0cd430d4087810e36a2376c0c10c3e446a362c077196a330c1e985cf22e11abe27085c08d4f0b8c347c0e7223d165616e8ab4810f021c29286ae850f01a414344e7812e1a14341915505a912ce03b8cc9196a32bc2e783d32681122607a84cb01810fc633f8bcd1ba214fc5e542358db603020cfc0770cfe32d465b8caf0f120f4c3b74181898e487a088c0f72395021e08880cd01b207640438d2d1a66349404880690646060489a8d3b25224a9c16a84d31a46333c16d8043043e03a469a41819a4a0c8c0348d330122076406d80d9019a186c69a8591098e067c95382d9199e08a40c0419f9a6634d426380d901b6186c2c88d2500ee32b40ec80c701a6067c07487cb199d067e191806923c9021e043819e830303a46894087810e36a205dc0e523ed021e2ca81110ca6191c35383d1010e060406d80d30c9e08d415785b9091d021e08886ef1ba6044406d80d90c2e033489386530c8e0fc41e8811101b2036c30d85910c2e02340ec80bb091207d41a884b307a6021c6848d791a7e019c08684c701e6030436b87f30df606240d2836924b5021e0fa8087076a343a043c23100d2036406d861b0b22076406380d30cfe1a0c5bd8b75051a12ec250871f00b21eac36e80c1010e043a259c1f5011a07646c68d411ad6342c26380f300d20ed48d044898ca6191c1f883d1022201dc101835109121aac24387888913036c06c861704320dac92d43f1822207fc0f892d8830306040cfc07701710606323811101b64d0c32785c101b2033432981811aee375490184e701b64d0c6ea81ff259d060608880db26863704323864f0b8235648e6808d03b2036406686850ca61a9c1e8818103ea36c40cf82bd25224a9c16a82d903a60b6c1148489096635d46848d3f19aa355c223810d0352010c072801707e20272259c3b51a2a3414666859701ca344a244c077091232cc1578d7c891312cc24482af242d12ce33f8b79175a060c517448980ee32fc6538caf0b2e06a4517419f8c8e193c2e08235033e0abc2448d7c8303194c32386a707a2044406d934301b203340c0868f25820abc25982d48d4f191c08886850ca61a040f881ff079210dc04186aa89cf0f4468b83b516f22ef41e983f30bda362c5c48dbf177d12261da848907a6342a0cfc19f07a64d4a11ac077196a0f4c11a44b38d4e139c25946a78c8e193c2e08d7d0cfe14945d68b9f242e4b346e6468f80ee33243488cc4822304442cad2a706a112ce1b286aa87e349d436643518d0612fa10fd29f0141044603b821f022244d41a883f1017219fc2598dd50d22474c6e844b387a611c4329864707a219fc259852517e6181c2e783b51afd139e294928f076a35ea259c3d30cfe2dd45bd85290b9e377c99b854c87e301dc05c86470222193c2e08351226a194c10f83d107a60fc46bb8d171baa480c1da8b7887e30d4408891350ca6191c10f83d107e112a651183f9146d0fc61e9823507e2191c32785c11ade12261da8d151a3e181c98e43f196f6173c1578de0846b01dc6598cab26aa33220c0c23503010d4608891350ca6191c10f83d10cfe36146c58d6b1a16364c1da819f23a61a3a0cfc67f0c9e191c6c485c11ad214945d641118ca6191c10f83d100ee0cbc1a88d2d1a6632b403680ff033e138c088419f9a4a340c1da867f033e34c469b85130a3e2e7a1a8c21f06a2122403984e323920cbc341818101fe0fc2244c19f0302067c96c8683097e121e02690a68303194c32383d100ee19fc6598cab19761e240c04351865e194c32383d100ee1a0c65a8d851b1635ac685806d01fe0ed41a884e307e34d8406f43519a1619fc0cf8d891b1e144c2948b9e85830d7c06f428b86c2037a11ac3d3046a173c348931e846b377c15786911bc1087e03792f28223366406f410f80ee32bc0798cc2817702ec18f831d1ae1) (q (ReplayFast.packedGroup 6 0x24c16784ab0e4606943f980b30e6e0d62362d013051a3f9c3628ffa8db30f942f383088d8b0c6404782310d8a1b643738e831ee60b7c36ac2cb0e461fcc39b86d48dcf08c418c8eb11f52039c16f81a90dcd1bae081811309561bac0d481a71cd11bae74981ad1de91b9e04783d3059e1ca43d586d10956001404e46d586321b5236ccf870462023c18c81e507a60b3c39187f30e121b647d480f10dbb106c10946d981ee06948f682db0e461fcc39b83191f521b56078841b069d1b16118808f063201bc07e81f102be040c08986c50daa3a0c77180e705be010416587230e521fcc3d587370da20d3c04e84190dcd1b56118831909563ac40d68f0c8d970b7c16e8e948d8b01bc0f8815f020608c418c86c5034a3e1c255c08f03ca0f4c25581888d8b03f485691ed0d3e181e1f084348ba3023c38687090f9a1fcc39386fb263516de8c687228b2b49dc16645418d3e0f84846428d851a40ac2ca8f831fbe3fdc79f808d03ca0f4c0868069064608c41da82cf08661c9439187290fc21fcc3d586eb0eb61c042a0815b25ea062420c820b0a7e06947d0902301fa07d411345959fce16547fd45b58bce12ea2cacf870462023c18c83d3059e1c943f0871b00d20c640d191228a83079403483b525110a36146902a89cf078c07684b38d821f8438582108913122426586d50fe21c1c3c68215069213c2219c08d09650a3614684331fbe3f6c7138f7b1e6e023c1e981e5021a46fc076806507a6023c18c86fd0dfe1f843e686c10e4e0b3c166800705b6139c9168f9489cf01948b98d671e01128629f85410d4510ce14681a3086510ee04681a5039206240838ed088670c8c03484331c1a3e0c7bf8f2901da023c11881e925ce448c8998f730e3605ac3f08ee30e4a45cc16d82ca88670c8c034808d0b6a3fea146c43b051a10cc7ef8fdb1c4e3dec74f8319011e0f4c07682df059a1ca43d586d1261d10ce1da84a11e510a3621d84e7087610cc04681e5051a3f7c7ed8e271e6e3a7c18c83d300ca043416f82cd0e4a1f84375928902b605b429f8f950aa23fca146c1e5011a01a419185951c6a3fdc79f8eab07a608c408680e300720b3c39287230fc21fcc354871b0dae005c14680c1087e11f42c884c5203e124603984908b2b0c8c034808d0b2a16d61e98231059e1c943f0871b224516560f28f3b1c5a4b9c0768f9b0b2a154480545958646150429f932688773fc480c8f8d2002393475b8317011a08c4076803905be10ec16544e79ef63e0c7418f7f00d20c8c04582df217d12ce0c884ab859e128e93e86fe8943023419183b51e7e381c79d8e7501da0f4c118803905be0b3c21dc7290f561b4405044339f0e40ac0d184331fcd0d56191806903ca4bd41aa912288670c8c03481e5011a3fec7a383d3021a448c0c892a10e3d0d5638d87e10eb90d4621d86890865068e7f38111876a3d1a041c0870ca6191c04188750955020e043832d0222105c06d840f0cfe193c32381a30106043c1b882af0c2e32342dc83551b61020e0d18135010e0cb40888082834734ac0438111065a105c08780db081e193c323835106e20abc30b81a286a3021c1968083882e08040414111821e04441a843558be6321a088c6470ca60f34088808703fa45a2198c7610f15068e2dc8db10bda32220cfc7f10df1021e0438da88303448c162916a81730c5c073912305be48da043c0870b6e369404380b9021e02440bd86530c8e21d41e581350d021a1421a86ab0942060494a829f1b72067c6dc8d951a8a07a403380f10836461c88f419f812221d46828d0d0662106c2da4181810e05ec329864710ea0f2c09a868101721a1421a86ab0942043c048809506aa12cc9958181033e03640ec81a31b2a128c6a2915301e2106c88f80c116de1b6416287e119e21bac39a44a3810e1a0c92384be834721d46828d0d01e249b20cfc59500da0254342867f2292068c08a91ef03ad06063408685087221d41aa86530c8e0f440c0809102f604d499586ab0942128c19881e90d960364063819f1a8634fc69e83b519b646b438f87ab0dba1ab406080e725ae0414362419f83d24cac43a8355033e491c2e880f10836030488f86d505b61fc492a91ed0e0e0694303419f8e9e139c0cf841b241e447a0cfccd91ab63604170819e8d9721d41aa932b0662025433f81a3020604543658d3f1a7a33ac1da822b008e0a1436dc01724de1c7a365c67f012a068c08a9149034a07a4995887506aa1744078841b0182447c36a82db0fe249543838607841e05a467682dd19e117461aa8d6d19e6356c95c822b22721cd2198c8751a0a343468381df01e2106c88f82db05ba49546854181812205ec09a8875012a01dc34286530c8e1a0465d8cb71956060418c806703d210e48d28caf0db6106c92a833105b60f4488f84a10ba1060604881ef229206f40d2916110ea01dc65b8cab2442329c654831900ce07a40208607013a1b2c3f986d70302330a303c07705b60b7c92a8cb48b6b4a5403589011a2a16d430346db812221d403b8cb7234a32ac657806703d2106c39d8ca902d21b6c0fd8cc509a2030436a87f10e0e085236dc07710ea32ac03380910cfe45240d2820f0e1a1f3436d80c1098a13442a68cc48e7701dc65a8cb70d0a19fc3419247022a329c186910305be2b140fd851f1989) (ReplayFast.packedGroup 6 0xe475847758462457414283b308190a367d4830b01da3f9c118808f018207cc07c828d01da01dc0348315011e0fb478681070fc23f1c64485510aa6411c824868d03ce132c25c87830eea40d25d6d20b01011dd63c687bc890f161415c444f8aa61a32185cfe70182121c7d48775046201a418a808f089e37ac16f87ad0596182c2c8872523ba4ad430e92270da20a1418583b30e76381c0f1929d098a17d472b86cb86761862227cbad062a1b2c758844f1f8d121e7d484871c7d1f861188069062a023c16e87e1008e1eb416587250e2a489c354825b04b20a142b1837b0cde107c3b287b10fb611162228576809b01348524ca98882120a3bac0e71d610c2e6f587751bf6010404e430786161a2c183428da2e6072416d828d0832089a305c3150c160b2a653c33b0825322602b80f90606321e0e580b297ab00bc08e83ab04f92eb6156904a8e9f1de489b874e8c8b1e743224b9f88321032499d20b254924be905807c89cf05b42734875896601f2433c22d007a0b2c984807c8f9b0b7c18a808f0f9a001c14647f98dca04da3f0c08f05ba08b4146444f808608b416592b50da21f82226c44f089a196a3fac1e70f051fce3a3873c8fe31c54392475d835a1d723f4c0e700860b8c3e647e1836202723efc6bf2402027a3adc2cf23ba1d6a3aec107095503067f3808701820ecc3ae90191f063fdc1e7c31f07a608c41678725244e0a121e3c3c70c9a0f3a3aec75d1ff51f668e784828ebb3f9c18b808701820ecc11887790e324774167875d2055122607a8488894307b4250418180d206023ebc1e723010a3618a828c8f9b022c8d440b9811602e2353c08b0d4d087e045821e8f9701a468947c780d2468235dc6650d751f06267892e8f7f01ac8cd44ab863e12aa3dec0ef269d1ee626584f28f6b0c64965473583ba1cd23d9c08b261d1eb618e91e88f1301dc3c4408180ca020203ec06500f901fe032807e831302340c4428580d20a12050c08b0141029604580a48597023c165418b811a062a0c8c08d0321120e0358482813b022c04e44a78122129a240c06b090112160358484831b02340c6428980d20a220adc06702b5055e033815682b3019c0ac415580ce0552252c0910949027e045809e8147022c05142cf811e0b3a0c7c08d031d1bde3f486f68f571fa43de47a78fd21eca396c7f50e591c163fa87048d531f8435447158fc21c52372c7e10dc91e0e3f892c28d431fc4350476d8fe21e0a3b5c76d0ed51d663b687588e8b1db43a247338eda1cca3cec7ad0f391e963eb87c68f471f5c3df47818fae1e023cbc7d70f691e163fc87848f2b1fe43e0478b8ff21ee23b0c7610f2d1dfe3e6877e8e1b1f3438646ad8fe61ab2352c7f30d491dc63f987708e271fcc38946458fbe19123c2c7d90c8914ee3d1853a8eff1e9c29d46ad8f4a14ea00bc6ad002d1aa635480168d4b1a9400b46a18d42005a3bec3d303ca0c7c203477980d249aa3a7c10d00ce458a371c1db0dc51ca604b90ce85e7025c179472380b64312168c09705a10a6e038829a85b3025c16c42d3812e0b4a16ac09705a90b5e04b82d68a6719fc29945358cfe14d229bc67f0a6d14c633f853082cb01bc0b2416780de059a059c0930165058e037816282c301bc0b0419d812a06720cdc0950335068604a81a0891b01cc246448f80e6123a041c49f01051c8603b92088e3f1144858471b80a6429a375c07719891b5e03b8cc28dab01dc65f46c580ee32f2360c077196d174603b8cb48b2b01dc658448b80ee32aa23ec077194d0d6603b8cac859b01dc65d40c1818240aa146c7210595057e078810702de069c01d85d08253178c34640c1851a1b141ac9013063203040948f7b1d063dfc7b9808b05be08c436a412982523fec18c806f04621bac0b14129811a0c647ed8e271f2a3a7c1e980ed035200e416f859481833fec39d81f1063201bc04780c11dc63dec7068e83007601a411880ed05be0b2c39287230e521f843f987ab0d821c6c39b86d10e9e448c1a7809d02520fdc0af80310e3d030639d81f1063201bc0f283d3059a057c18c808f07a608c416787230fe61b5c39287e10e361aa403481e50062040c255877501da03048e084c50b221de40d6803b002e11f42458eba8ef316442628e690072005c23e848b1e311dd66fd81ad1bd50b360478e9f1e020b7c08381ad059a128c0c4473b83e21cc6037913c86b30d6480946e3811a041c0d3818886b30d647fd45d1a3a21afc3f986e3026d11d63eb873086b31b14146873b0ba23e1c03784750eea0d6223ac319011e08c41e982cf0e461fcc36b87250fc21c6c36086a903ca01a408384ab034e3854076803b0182470400b8081098a164421f847509163ed21acc319011e08c41e982cf0e461fcc39b86d70e4a1f8438d81e500d201bc6fd8ef501da106c06091c1259613142c8861d0bea3c7c30c80c901b20d640af45d1863201bc7138f7b1f2a03b40f283d30836174478087758226058a2e8c16f034e1744107473b851a1cec7f3475d87a63e1a3a7c0ed23a11cee11881f1063201bc0af801d02061bec7c3471f846201a404787250e461f843f986a90d821c6c36b80170102470406084750b2213142458f8e8dff0f8418446fb81f2024c25581a501661be62a082268dcf1a7c85c4359820600741e9808f0632))) (q (ReplayFast.packedGroup 6 0x175a677c08d011e0f6c1ec837d07da0fcc44888ff07ce1a7c676c223086d33ae34586890c5d339e34e837108793396199841299b7336c1cd4ce3828a143a66ec56b0ad200d266dc63d0cf5336627e8530998b023404783e519893356048808f0bad334e1ae92bc844308842aa4cd1a4e2107a110c2210436037a667c147075d33361a482e699970b9c23a8756998f1ccc1744cc591be2244661c37d07b5330611c82d2997f178c4a68939197b0244047879e9977051c1d84cb98cee219e3f387c48fbf0d9421a479f8ab617621eec38308020f723bec33324ad1dde04980f901bd1d7e34584ba8eb7112485b473ba42a4c92393d2010eed1bee2418d11010112ae020806701ca10ec39a84a1a30a1b2221dc1b3013910ce01f84950906344403f443183ee046c0cd44078bce13021e7c0cb0192185a185c12103350b3e0f483b502a906f608a81ef037a066a091c0e9008a0282088c19b228e048c29840779ff60c2c03b8f86818307f40b040bf8162074a03bc077018202fc7f38cbf059e04440fe83ce8223044427383cf9f5205b47a342cf82220c74034808f1976101c167811303fe0f3c83090630996499489684310ef10f3e1e784318766058a167c111080e036c65d831d046201a419f843b04060f4c218853d059e1c94913843302da3d742648f59063a254c2c8848e886708c418e83d3059e1c9c3af8725234e3eec79784c9021a0ed4219815b0efa19a427b851508461dac3cf4407880e044c0b383b3079e40aa203ccbb063a08c4034808f08760f4c21884070fbe04340b683b5086612847de4407887632ec203443b9f5e05b47a84407846201a421884c50a9a068e27e853682233c340b78fa880ef3e1c0608fe7197e01dc8a681010222101c0ec81f103ea068c8154407844e069481582310956040c08681611e8d068e18e823100d20f4c21882cf0e4a489c3ad87de82230c7411881a3205501de8a6823120561cec815810100ee044420380d90875101e03b902b022208c40808227034a3302088c231063a0f4c16787270ebe079420c84070766044478681f102ce041c00e86fa88770c74118806907a6079421882cf098a1c94393922722ea1d6c21d81f103ea1f7e7ae84cb1ebd10ee049822701be01bc21d475b876a1de20d1c3d30eb6068a3bac68b097d1d3e22a84530cb51c761f383a88863023c18f83d30e3902fe05f830b997e03bc823420f886210bc34640bf817e3fea0bec38b075102fe7f380c1197e05f47c3820f03b6076419680bf06163a4c01c807d0d7a457498a8778861702fc10781d9065a0c74214830a817f083c8a680fb0126079c0ed80bf03b20cb418e8cc31f7a01bc3a7828d09c23efc7dd8fb50b2e125c3df8952841f083c3ba87de8fc3132c3c147df8fc21afc9008eb11f5200e46664775841e0cb418e842903e60c2e3ba86bd0fc1083e8a6831d06161af4118921d05960b6c361870d22ba1de41d98fa9041e331c786420f81f6015405981a5041d1d3e03781fd01bd0c2e8be807d007e00ec1968fc722420aac78e81cd061610ac209840f03fa0ecc3a78f60861701dc185417d82fa3e1a3aec03909321f7c03f473b8eba3ac20beccbf1fce0c7411880c10e7607944338eb7007201f435e86bf243a4804167817d013d219e0f28cbb063a08c443391731e2e041c01d807d0d7a1afc90e9131059e05f409b473b81823f9c65f8cbd063a08c465c8ccb059e0f4c75b803900fa1af435f915d24021de41d98cc51e2e1cec7d78ccd8352027a665c31d011e01a439291dd2416489c94e807d254a254c262803f007211e42c88eb9213a3aea65cc0c11fce32fc65c902a9993438420e4cc78076069c43a4cb9863a08c4047806907a632e416781a50e4a4774890920b244e4a748be807d254a254c262803f08f216447e8909d1fa933160d6809e8ebb1d747864cbd863a08c465e8f5107a632e416781a50e4a482c8be807d1e6600e46624cbd863a32f489983b5205533168908e7490cf0b6c17e88671f9932fe0608cbf1c7d330e0ed81e31e5d330625581071e1932fe157904a87e301bc1f84cbd83ca078c7a84cbb83ca076c7d741a388321df41d9873b034532e665c86bd00fa001400384aa99730f4c18f819f243a32e400882ce99730f4c0f28188996f177c3464cb584020a323f8c22d05961fc412d4cad88821202060c0c120251b2e0b08031216d182e04f92010e1103060608ffa89131394365428d867642aa060cf871fce08c418b80c105be0b2c95a86d101ce0a340d480a2818303047c3415f970a13b2060ceb1051a3f9c060804d1c7e057c0b7816d0c163c320afc15f0912182e7a381fd09cf044c0b0448982be076c07884890192031c273807d007e143481a44e781e20c5c656448982be01540ed80f1011e0c5c03490470c160b6c05981a509ce122403e92a5209200fc24b9035207a32ce22484e1216d057e0af8f0c809b03dc0264cb18fbe01f2657c37d07a90c1606480c708250c0e18283030d1932b635e86c30eea1c3420c82148c17076c078823100d20c5404782cb0f5a182c39291dd0b22482c94e92a5098a11e424790708c170c5404782cb0c161c948ee920b253a13a4952430b8d1a12e4835420f841e1064207428d851a0c2c7f380ed04620c5475882df05964ad436887b2995707cc20947e180fa) (q (ReplayFast.packedGroup 6 0x166279bc5f307f2357a799c07300da1434780cdf71e023c2a797c5e706ed3ca611887ca9e3f36542bf4953863a254a78ec5e10d193c5e06a806d004a0b6c1698f171bc60b746f24f198cca481c86d4f1785be0b8c70c4ef59dea01cc2868e75206d3c467d584971f4d3c367d884971f6512ce259917c9e0701cc0368e3c9deb3bd40398f0a9deb3bd4780c4971e1d3bd60368df69de319dc3c287e29dc701c403682b08177023405d4edf894a337c38c45bf8e7e0e7a2ddc5bf0c9216ea76ec1dd1ed13b467a1816d1f493b3681f8e91892a40da3fcc1b30ff13a067408f71035a3a42740c1b3034e3a0275dc6430c7a145275ccdc10cf93ade32f86929d57179c05884c29d3f08ac6f04e9787e643da74ac44709493a4e39f83989d1f15642bb4d999b3219f23fcc7f9013d3a0e036808b012237a425b8e3e9cff39d471e46fb8e82238a00ac06d1c89001e00a80070df5395e037806d1cad39d624b8499206539a624b9040886711042194e6587da0f4272fc6670be6432a72bce4d1cae37dc037806d1cbb05a47004e5780de39340368e0e9c9b39340b6816f1d993936777816b1e5938d60b58f489c5b390c7a5816b1e21389e20e8e158ed6200a706c019004a178c2f3827c9a170fa4685479d8e7e0e6a3a6c79d0e99381e4878153115937ee039806f00da3d1471e816d1f4d37ae038806f07160f326f0c3170f951efe3df82869bbf195432c82489bbb07dc0b04ddb8456376619282869baf13b45d687909bab131c25284630ee61e1a248c4e30921374e19b935c9ba3032c064861a9b9f1aa439282ca9b9b019c0f592648c6f116432d46338c661a1c31b4dcb838623fa668ccd10cf907160e288fe9b931cec25f4dc78f2a1cf26e2c2250aa9370e24f85d29b831f943d885769b7f156c2bb4dbd8ba644a43494dbb9b620cec309493192620e6a6dcc687098536de2f689258ab624942e94db3871e05041d74dad8bd615842e94dab87d2179c058830c9b0b0fe420f4d7f9c4a3f8c24a8fe49a9f3f647f385cf1fdd24862ad857911bf237c3db48d991b2207a489c093012e179413b830e91b3024c04b8365116b09a4183483d84d20ec240fc81f1b0220f429c81a311b122267ff8eb505be405a40fc81f1afe360429c885c90a70b8c7524845882e10d241cc099012a14d241bc31d0f05207e41b8d81103e20e40d188b50306025c04a8f7d058a230a40fcd85106e36043328845103e14e434f868d07be068c44480990126130422e846b1a9e24b240fc8371b02211429c8d7103460344016801b10a6207c4908913216e429c0a98f451c02125c7a448538d161a1c06780cd082e10da422c1a3108a026404b809510a60b147be85251ff5353e1298d4e9b4739f41708f769b4317743464d9f84a649726cec5e90d29366e138858890d73bbc76e81a91cc520de0d1886b0a72360441b4d998fca1cfc4714d978bbe4b826cac7970e8535ee1f08093012e0dac6bd4d9386f604c41cd4d91812602540ea4d8187c6024c04a8d809b1f0dd492e4d8d9dd606a472f4d8b880210426c4c7e50e7e49726c3c55b0af1361606780cd0132105c0434d818446074a3eec2c50ba919c633887dc9aff24dc0d1c099012a068a6bec59f0cb535b61f28d6c9af717841864d79858a0f6c2ea8d778f4a1d5a6b6c269061d35ae6b58d6c8d73199435c4d6b9ad63bc40d68e8e8e971d2c3fe4d6d9ada3dba35cc3b90cf61ae43f74d758fe60ee26b8c029019a059a680c3e11a0135b676f81b31cfd35ae0d381a91cc91b7e36f8480848f0914123865a9ad3023c18a92649acf01a411586a09acb0c8c0f691de9ac707e40cd4d5f8cce1a526aec4b50d19356e08081f501bd3566271848e9aaf3e9c808902903e60cb4206c4290819355602890a49aa717cc6334d518ab6424a6a7c57f1a9b424433c4d4b8ab615f26a3c6231a8b1ad43f54d4399a2420a6a0c5590ac22eda69fc31706363c0a69ec529094934e618a83171d2d1fe63fc86cc9a6f178c2c34d35820a043472e4d2f82424222696c6a50d7d34a602f80349a4715b4339865a8b6f0c541a785b70591348618a822d05ba0b2a68fc61f06ad34760fb811b02cd346e270848e9273136c49c4d1987160f9c1d54d178c761a4a68ac5510a65344e1ba87669a1f0b142f690049a1b10048804d0b8162075a684c32d082d341e2ac85789a030d9421e4cef84d20ea24a7c5ed0d29209e413894e9273114424849258aee1e9c3e248df8e8a0e62413c827109b1f9487448278f421d4c3d8884d1272209c046808f124a143c22e88df07b624c63208576924b023404884f509fa2494498484d904e43a43f2875319de213429c8d009a0b13f42874cef99de237a681c3f307b13336045808f199934064988cff89fa11ac2874cfd8d3a0dc43184cfb87be09c41d84cf78d361a32662c53d0d2532fe1bd83f9077125361ef868c91230e2c1d6486f87be0eaa413c65f112219ec4268cf7126219fc048808b011e1f9439687530f8632fc413868d198a21bc174824b129a32f42ec89390aae33e6235858c91ff04540cd48278116049c046870503761a7c47f820b104d22460a38891024e43a43f2873f11c6237a67bc127011a024429c884d028e224487487e50e7e1e841cd8643124b14ac29f892499eb1d541ba88e299e714f42994cf18bda) (ReplayFast.packedGroup 6 0x23d27edccc30486497237bc6f70bb53f5623d85988bb715842fe85da9fa317b42274fcd87e62ffa7e3c365062137666ec8c629f7f17142c44fbd8bda10427ddccf10bda3ed63d287ff0d291bde37b87c49f6717cc6af4fb183de037a7d7c36b11e93eae32083da9f5317242c44fa78be6113a7d2c3f324353e8600a88829f37197c8494f95802a20fa7c7c86719e13e362e4858e9f13032406382d9005e066a7c2c36706213e0e20091f11eff4a0c34a4f7b8bfa2d927bbc5f31b15375e0778dd69a1b19ac6864bd582262f5205cc06901713cee3338f3a9bab110c6ea4d1f81ea347a6b2c0691ac91f3607387cc8f8303bc3e0428d81260a327a8c04324253cce0348f509e3b03a404f443b808210ea3aec0e90eb91ee607987b88f6b03c43da4729898e1ca26eec1fb027120de07d88369ba701047994d3b83e20582699c1fd1ba534c608d8ddc9a4f0fe4872473580ce1cd23d9c0e30f653496046867f012234cc8618d31011e349c94a8d2525f634ec32786471e393dc633f81a10062451c06d932503f2021a013c0d300da01cc36a867f01ae009c2a686ea92270ccc168484987ca244a41ac08b011e214441a8cc710913d8602b827c9eb3112c2874f4b9e5e236a003c597000d3cbe046808f19853c762cb85c1104d3c5e19f84389deb094c1744cc7997a094c66387c89d9b17b43104e838cd21a4a643c0f9190d38fe32b85bc9c6b18946a2867c8f7f19641e64007800e1efa715c6730919383624b8f609bb317cc2f68c5c851b01b407b828c9b8308ac19182849ad313f42994d6783f623fa5cfc65b089a247e2b78034889f197c22748f58d3a18d2394c443094912462d38490847f08fc394488787d221d634d8f1c8c2708dc14d46118c22037430948418e261c6241bc2f1103b0164059480780a64292402c6e7044d1fde33085591b8219e23c4c5971bb11c560ef90fe8c5b1b3438a825a896b12fc245c5332649113e3fb869288431c6414242cf8e320a1a140c1b50421072e8968286827314bc0ce402585924ad46b440159dea04e4036880700de005470084971c69005677a81270272395c403806d02d6247c00a8513059d0056227806d02723bd40b581271cae043c40380d3018a01c472084c9002a0a0411385530aa2390c0f58e83004a1a3479782b0804b0694038806d1c4a0354031802503960fa46f482d301d2027c41b8e2a8503106403681391dea05ac08781271cae390400a8807099201c471285510446390c7b881eb1bd20a041078f171c5d0a06093868b076221040988886802b01b409c8ef502d60a046f4808b089e01c471281271cae081440380d3018a018c26480e9002a089c2a881a51c8623d4493809f03d619f436487ef0f061dac18b83230841005609c8ef502d600542c2806d050237a40748807089e01c4712810501aa009420c87890bce12d41698e3f055638ac24584470c5a38bc16f8737069d1e2603681391dea049c72b810f003200942a986e7129a09f2140c06d02723bd40938e57021e0a02227c06d02723bd40b581271cae043c0208049008e37a471d8e1d0503322425c844e827301b409c806f1c02201c40e8281027201b4167c5511c850a0609c806d1c82005440384c91dea01bc700810500e2389406a80d300c6383c40281dd01e61e248d382cf0e6a055c71c83b308e60a0411a870d173e0852140c80500da01bc700810500e238940318317050238bc3548047055638723c4c06d00de38040ee80711c4a018c011870b23be084419181a5034e1e2471c462d811601c40368e2501aa018c01292010d4a3d441158e2b1c3a0b4c16d82ed0142039c7174139900e125c827813901da201c24b9015027203ac0718807092e01b408780c500e600647598f1110ea18ac316868d05fe321a43ac073100e125c766813901c63acc0758f1100da043c06a80c50972083c1bb82ff089d04e677a803b00fa1afc43a81391dea201c24b92010076034c01184b71d66027c0d281ad03363e2209ccef5100e125c0378f49020a01c47f486bf22621af401d8063208e02442238d671ea23f247fe8137027206941ca8f591c1a12fa781c27d0561355e0f5851302ad21d640384971d21201e77a806f00e63d14781816b007640fc0778f4b1e063bd403780731e8a05ac0828875207e03bc2a8904103d6132c40383ed040a46140aa83b31aae01cc0388fe500da018c012833f062e1e0c047808b1ff23abc15882f505e5201e03780731e8a01c47f28063078e40a419183b5100e46627b9c52103153dc606980c50032089c05984b90dcd3dbe0f581549ed30d242114f61a0d2126483a4f2f81aa03142ef8f2e9ebf072c346487580e63e9c7af8f0301d63bd401d807300de21d47a24f5f804606940698ef50336069c0398f8490eb077443a4f5d8a5e12fa497c92f0e153cce0d98f329eb3031400c82f501653d4604782310d493cce072809e906f20dc3644e1788d6161c709c6550a1d38467088e170926384a78bc08b00c60c5c0738f17223d3bd677a8f33123f01cc0368e3d1c76124c72047899ac6382a245c3171ea1009e29e80d701a601bc0368027004619fc245935b2206144c3c4891e9ea30c74714487582da21d277acef509323ccc0398ecc9e971af403e481d8a262072358c6b109e13d1e11582849e7f0b1483e4f3b8be6)))) (q (q (ReplayFast.packedGroup 6 0x74c0eb8095227e045491c805d010e4b362258034a59704140ab52c986d60c42963c33305b14b169598a9ca27f00cc017867f211244fc06d92c3a6b6021a11bc50f0c9619642809081046e4b061e680c107911d063a08398a48f031c92345278ea61f6c29383d6a4db19a493650218676186a0c9c19303a207c40924cbf8cd632fa80ec3f3083d38de71b901d092a4082788cf111c1d1fce89b87f3197d06560ca8532a57f0b1481952a18ce64aac32d5289a5124a8295ec3f316e14aee01d807ea5730f3495bc11f0cb54ace59282c516d504f609e8034a55f0e341c78034a5470f9c23492a2a5570e441c98034a54f186c31952a5a1ba021a951c14725314a865eb8401171d4a666d983af071a00d2889d11316614a5e27b853f21dd4a4e05884bea51f19641e4528d87e60f52944c3f907e62dfa941c1170232196a5d4c65f17514a061c983c8a06749741f99032a4ff3624874527d87e63eca7abc5050a651cee39d84be9eab0fe42084f1f9e3e0e62701cf571c06125c7aa5277981a2e040a989baa4eb2e2c4e28153183949ce14b8e64a4df14fc8e5526b857a49aa358c61f0d6149b63338c78a4d7127c2ec52698192031c20a526795f2094c5b3526584960ac2931c449091949862ad85d2a4b7137c90a5259857235541594e658cd2399286ac53f21a93c5e7de91fb07da3c5a885c2052215495e91583a8a4a70fe420e50d589ee43523bfc77f04693f562f58fd4a4a349ec278524f95fe094c5b647338e660baa5d4c6690cd62ea239dc4dd0e75492e70a8694a493337c3c7524781961532897c53d225d48fe34e83630879247e2b6891ea47b13fc9164e658f32421c27b853f0a2e1a5c0a68e64a46f200428b52358ec21c428b1c69d22c5237e287845d0f4f237c6a5457d8f4e0dd41cf8399024e19042be850ea45f4204916c4650a1d48ae12f826f006948a62ef84c2a44b49ec276522381ea16da910c76d0d9142c685891b8a123424433e4025862a009290fc0f50c3e0c6c88e4ef18cca3bc2848d0911b0d487620f92712109485e24f879e815b02b40eb521581324bf2909c17b03a1345e68b85d48afb11742be50df9a4e437c89b520f84a6465a7dacfb52373156c2ea47b784a646e417447338e661eda904c2531241481e689839a8deb1cfc37a520589be18dc9925203823e058a8fec49f097547ee2f68d46a3f3127c22e84baa3ef17b482051f38cce31128f7c3490c4547b62f98622a31307848c451eba386351487c51e9845a1aa439282c8a3cf159c2c551e58b9209cc2c751e38cd61a528eec5610bfa17528edc37b0cca0eda6f0c5971bc1206600a8818a3b315ac130858ca3af15842f585d4a3a719943318b06a3a319943318b82a39f0d2420e51cd86520b4a8e5c5ed1d6d46be03391aea39319cc14b85670b8a16e2875c4f50c8643aa830c67320c147161bd92509c4f389c34a4e838a7e3a0a6a3cd4721d1470e2f98620a38316f42dc91bf89c642da8ddc53f0d2543ae875850ea3733ff439751b78fee2bd28dac47b1e7546ce12991ad8cbe46b28d8d24f073d46b687490930fca190474951ab80aa02ca8d4caab1b2625e28d2cbb71b26279a8d1c36105614686339856f0cb5467e02a919d81f602ca8cdc0ad233311b4261519786ea1e9c1ce918d0af9465622e850ea32715ac1308588a32345cc26145c38bba159c2e18586a2c345846a5518d88ba049c287518981e23a7a8c3c673173d460e27e805f00b6143a894c5fd226644a46af4faf8bc23eba359c6b30cf146062f4833f0c6935366a68dbea27b0cfc89e517fa26644a48bd517d8ff645ee2fe86670d253bc61bd8ef0a2f303e40595177a2ba44228b8c2bd0f3d45b623d916d0cf545be3c587e2a2db1fac3d18598a2d7156433090928cdf0dec3378784a2d30dcc31c51678ac217f47ea51658bd2412c31a516386e210d28b0cd95073d457e3e19132a2bb4a6431c51558b9218e28a9d2af0c71452e33983cca2930364113514584a643c68789082a2830dc447a513d840a108a145c373051544ee2f48634a273094c89bc37b073118de22b8636a26b094c1cf51338ac217f42e9512f840a3fc2893c4df01bd448e14b85c0a237136488e5119867e0c2288bc369220d444e2fe8b2ea22311642b8510f89be18d2884c4df0c35441e1368308a1e30dec8785101867618d287bc8e307360dec5bb4fc787c23f1a870c67d0fca1cfc471839b06f62dea867c18314b13fde7fb867aa1973fec2084f59813200d40a58f58a18b036c20a50bf8416428a671c46d19c542c63e287a71b7d42b608a814aa1570fbc6a1491b802a246a478c01511e1428e1fc8d42922f005448b509d85ea0bc41585095830604d2838c02f00620b64835c0dd2649408e06c80db204541a60bd8cc2a0c74a0c34b5061852e0f22825c33f08454126949867aa08f0da418850418cd60fe434a503d824e05ec0ea503788b24c927fcc69b1ff140d62b086611de140ce1218cae8def158433386f6a0570fcc87490d9195d408e16c8033264932e63308cb91b59407e86f8694a03317cc208501583ee046c0ce501384961632808c4df0c2d402e3e287e70cf940163e187d10c41400633385f30d253ff61ba839e98bf17b42fe8c5e9ff717b47bd4ff986d218d27fbc5bf0fc93fce68984229fe31a6c2aa4fdf89be) (q (ReplayFast.packedGroup 6 0x32cc283850d001634c49bb816107660e4c0178103087a0d4434283df07c20f141e082f3248e4ae428e85370b060acc2c091110b22167c2db84a10dde165c7be831508751bbe0ed8f7d03b602f421dc2df069e1ce439b92272402254c21d8ed8894334e437684a103b639f2376c08f011a39e2250c4a11d463b0475f84c90f8d128637687c71d423a7403584a08ddb133426b8ebc8b6f16dc73d8ea91d5a3a6404681db09ae0c943e345b79f02076c2cbc1a90426062c8ad87088b07160c9b744a186361bb205cc22d05ba16da008c31d059d002e102869f100e03dc28692eb0a0e155407f80c7019210f41a8868b0d0a0f7c7ae800b00221bbc20b83930249004620c8e7303ba4df469a821524f21c2c38786e5231e02e40088e611cd6347c7364011834e004205cce851cf6347c743401192d6257c09b804721e1002e40380ff040a0d4406380c9262a022c029880701ee03fc34f82050aaa32cc283850d1eba10f41f083df0d0a1a2c1a892eb00da1dd408180110dde23d43ec80b9047e08e40058597020e3c9a005c00b011612823eccf590a6e491a05cc0ff017112860ee8105021a3b6c7728ee91dae1334171921e8173031c0648417051e0e448d0846b0b9602e4250810d1dcd02e600880050116165c0d981071e463c9405c8f208ddf03fc06380c90186014c0369247082e14dc22592cd25560a3c37791a1079a12243248d3e8eeb014c40380f701fe1a7c10285550a0e14347ae843d0d0a0d4406580c70192030c036877508961f6420b92ab024a461c8104d3f8c720ab412447d9900e03dc07f82050d3e141c28680530aaa32cc7ae8775011610f41f08351018e0324061806d1d920bcc11f82290fb23cf47938f451e9e3d2479a81db099237822cbced31d9e3b2c7628ed51d8e132469f81db0b2d1f6604581dd0fb23c1c7878f0b1e2a3bfc69f84c90b2f165c3e54ec98896022c20b92ab024a4b341478ec900ce07743ec8f071e0a3c3c7858f1505be132490f4ec981163ce47698ecf1d963b147648ed500d613240ed82df243d3ce60d980411e7a3ce405c8f348eeb081434f877508793d76102869f087a1a2c97580c71eba451a93cc1dd24f11f660b487d8a4f349e40aa537d82d2398a9bdc08f062a0b7488f5379a2420bc4124537782ca058c0639375803a42929abc5dd26ad3efe2b38fbe9e67019c03483ba859f3ccc1675373809a0ac237fc5e10dfd4dc60898162a6df017c13e536d84e2159c1d4868b0b1134660a38d18a6d719842fe8692a6d3104498d8d46a6cf253c98dc3ed26354d962a18234a6c70af4657535f88160d429aec7a30ffd4d6e1ef817ca6af1a741b885c90c61181e1b8869d0c0d4d561b8869d22a94d4e7d991ff1a0d4d4607a84cb223d4c7e2ad87970f4a4c7c2bc534f8cfe25329a6d0050ba54d2e02f92cc8fe719ac3f953498b2e410a3a5c66b0e964392107c20f044d4d1e0f7819aa68b06fc0f7819b00461dda9a1c0f5269548460329210a5df062c977807ea683133c22384808e6b041c0ed818a885b10b4213868c8943374c2508734a66f4cdc3b25265867e499299fc66321e94cf60938d04a6770fbc99a5339820a13ec28b53378ea64cd61be83d6a66317a4227532f82f647c2836c49520d94cb634e8cb69a8b188c6a28678a657195c32483cca6530df43c253278e7e0df48758784a64700fc69653218992375a696cd2d01014c7e8dc824b057a0c2298ec5e10d3a0dac3184deb8ce637aa98dc33f08694c662f28e130b194c5e07a80248ddf13940198391264a14b48d086eea627091c16c46db84561b6c6e04d1f8636347a987c169261d101e0588406a6230f7c673512b8d3e44aa67cc5e319f10a36100828c9ea3039c7a8443b81ca10ea3fcc1131a750b1e861808683030b1c0c047d7811a1f5a259c0eb09651f6602087f88f13165c3ec8788a61f0774965530d893200fc03f4ff39fe6238a985c13111c54c2602790a499df0f94677530787ca4232982c3e50d194c061b1923f0d1618d297fc3e921193ea62ee8fa8a5bb0df4903c13121e547961978d5aa2bb481c80e5153a2a618ba6cdc5671b35434e06c80db0c2d333e2ee85c921a60f9c13885890cae333a884c46b2211389e1f98e26a213177434d915d0c5e170c88484baa1a747942ee85c92326434c235918b0b1e161c12586550cae1924287813f098200d403780d301aa104c1e592dc8983024c04c84c0a5fb025404c8536a5f324e425d52f78d1218e297ac37d07e61d02869c5c90bba1a748699104a38319cc14b91c0a31715a48c552f387c6088c67351e58bba11bc8f252f18cae19241e552efa2b61afa936c65f24d916ce2d9865aa5d70f8c11181d6a5d30fcc4ca52e78402104a971c6730b794b767d0891b002a43c445652a388de4a8a844c4fd0a02422296dcce503e607e40e94e5d83de4222726cdd10c69383e187831106ba0b623eec5fd0ac21f72691c38b1a4537de1f9901f24b90b9616282e49b8f3f2c75a82e11ffd1b067268e0f1cba37da23ecdc70ba902de36080b708f94b6616e841c9feb11a427f850e9f870b7465748539fea214c7e152cd81324b3296bc6890c614b561fc83f3153d4b4e1f983d6a5a31c7c2dd4f57832e3d5a194c32905a94b3e16283d4816f449405b82df0ba13c760228f1ca47308e416b513f804e) (ReplayFast.packedGroup 6 0x42da8a4c0c922914e4e2f691b891af21a416288d69a7b134469e5391858a475a6bbc5d51aee0f529c7c3e10bc237f213bccdd04ee49e294cc3e504ee4a629c6c11503391bd609881730dea436a9c5c74f09194b0e95792c30cb54e262a581948e671ccc2bc53878bbe33da823c5e104d6411a9c2c3ef0416350a9c1c4ff23814e0634e85e106d618e29bfc46d0a1d4df61ef935b00b643b29bbc20b02623fca9aac2bd07a94d0e1058cd0a66f0fa40e853158cfa05cc35b87eca61b0da42f08638a6030f94134817ca5db112c9924dc98d163722018c0310042052a893c09900e20ce489352e9950e04c45b64f498d0e1a2c21a4f0f9e923c3c0b58e40a5ab0f8c0eb52bd8c9619641e54ced8d3e0f8c6764d7d863a35f295bc4fd0cbe143c22e8d4ca53705ec1e98537093e44a2949c37b240d4a3e2f58620a483490420952798bca1632925c0f1223948de6f991f10596128e251818aa45f14f43a551f388020e0c0a986b899e733cc87f51e5858a37ca8c3d22f006945762f392929de7195c32483c8935317941368fbe8e07132c0f6878288733bcc1fc840113510cc61f184388013132c074852903161c0c8ba83310d9e1294004809e8fc303cc3f0511987be43b2882c059259943663c884ec9e5300fc24c8f289e4f0c5479350bd892e3ca23dad0bd0f6932a6264849319513f3634e93008b67112424845b18b6216ca7d1c6c70ec21ef27acc1e11eb13e0601f8dd69eeb133419391de9edb124c65644858a2612127b5c0ef24213d9e0fe81669ebb047495b4f5989964a6a1a9c61f06a53d3e0ef83190f053ce6047831f23bd34a62268d289e6300748534f2981de0202793c2dd06a53c9626e852c9afb023c7944cf599ea4cd22d2c5a51af93b262f083691d9121ae87c916f1ce1182e305886a9e473f346194f159e2a2e1c2008bce9e2b0fe41f98b769a7f34fc1fc83f316f13c2e96a8aa108022aba784c613057539c62ac859c9cdf39bc17082dd1ce139be73782df1e613bbe6b58f090c163bba784c41b0c163c1a768ced11c753c16229850e9df707e4092401380261202779d2e9132d3bb61fc92bc9dd719a48f94e53892e124c7294ee9852e0ae2773c2711f7d366e2f18d9a9dc3178c7704ee5a106436483e4d6d8126025c6b64ee188d613026c8c0f5017124b61f381471b21212e496853910951c5638a8d269db7024c04b86870d120c3a745c2e105be3bea688c0391a2224ba3a0c1ab0e813a267d1816d1e813a060b58f089c7f0df48ae4e2984163bb474581ad1ed536366c68ed69c373a247b381ad1dd5379e2ee93549bcb11ac2c747119d021c426f1cde51c36378c16e8de69c370b7c1708e1a9c33193471f47df87c21f7a6f2cde51c320b8c7144ed9852e0da42e382b29c2711ac7098cf89dab00c428185838a6e160c2984ed3898612fc22e849f1b6d3b3e25785490a6109962b5826519f13b2e1368cf89d930f9413483089d8f0fcc925901c825b0e04096839a9d8b4cdc80e4ec1893e498275ec0fd1aa93ab613f82b09af735ec40f4e938f623a4c320857a82b304140ac4233845608cc1cc4ea98c820e62751c29b05613a860f492ca9d3b03bc9864e999326094c4f54e8786fa0b141ed4e859fda3d341da902e9cfb1e2c39e4e7b87de41f420e82bd223139ce19f931e8a5b115c29693249cdb353422e93269cd70f241e681fd257205826b3c5371ace14c2733c5c50ace39862f191048b1309b42f285889c1713948f24bd1959230d41628bd09bff01946ff4e0586fe0e6a6ffc06700d638123f4c41b06321fa26fec67f0d1937e633492370d2d37d6961844b010d37ce200838307a937c62f685d49bc302e48dc470989ca085a305cde10c161c226f7c4cd268537b62f1858e8233045408c85329bc306cc3844d858c964a3a69fcbd108022e22003c4d7000d24be07180808f130cd416c4775852e0aca39cc6430a311c5670a8d848e23399c77981a91dc11c2674681a71cf918b626b87888c1706b47b64597836606b47ba443b928e21e412988a48687010c171862d1ea10afe1ef843c8017143400542178676185a0e9c02f0295055e086815683130f8c0e940e5848e0b4a005c189042e039400581b70082106415f843b1a62382c0ed8342842f03940db8189008210643058216857f10640728189008206dc0b7892f042d062610280e5001606dc34f84190aaa32cc38a818900720afc1a1c60b04250afe0ed81dd0e7234c43ba8ed28313039400581b7040a1a7c38a855503120d0c6f641899bfa32cc6fc84c900d6039404584191a624ab439c802f0206076c10987090e0e456c90087830312028c18982db057e165a1a1c0e5001606dc102869f0aaa32cc6fc8dfd1bfe1324035808b0832077410987090e0e1c4490087830ec213c404f80a300860d0c6f882ab1be91c5634f82050aaa14f404d92eb0832258452f87151bfa10ec6598df9099203946988def03b6084c5d6c7110ec213b238ac0e500721c541098bad0e150d3e16f8315069d34e62c2936e9a6b4bb41a74d1f925e08524a9cf7106b1202e01c807e8fb3127c2984775892e3b3a39ccee11dca125c6f7470f87060f5a377c37907ad16de54d88e31579165e1698df28b0707ec0cd44a183fe059221dc2050d810f0672b880a8017081434f8419100e031c07b80ff0aaa))) (q (ReplayFast.packedGroup 6 0x3e361368f8c894740fc942901d03b6128a863c1a7203942561f990fea07f0fcc99a4fdf8c9a194c32c93129ecf04747b345b98cae19343298659048e4a543c485b89f5704840d04f7388024392736c55b1cd93db627b853f0a293c2633393b29e0b17748aa448589aa121276ac4b11da90d3e073834e9ce319847384e9f8b8a4db274ac1e71ee539fe2678e949cdf1a749c74e3589923db205bd159016d36d62ef84ba9017038c40546ff86d61bfa497c039125d1cd60d3873496c717845b146ed81161bb22dec6470c9e18442de84e30cfe430c10b8086858f36d433f82c69c2b0e4c95c4e0f8bc2383a701c4cd243d3716331916c97ab1a1489f4b6b8cd243525b4c01d17a92d8e1f092c896bb179488b4b55872246825a5c69f1b892cfe2ef8fde966311247824b218e3e12fa587cf090571055e0f1815688571094215868c953314bc8574a1d866a33023dfc64b0f7d263e73f903e9293192432b864f271522660a2813f123d225e1a285f70c4522562f491c89127178484d47c787de157a3bfc1532629189611c878886f30de43ed455f870619c212cc66907e64a1470a8696806f00dc5b541c7824e484a01bc1c716d200dc29e844f21fe17cc5b183ed1642100458786eb0ce60a5c94092ac82e31c7c2da412f8ace33e201bc03716d6197c34f8b31038e2da4449889702e22cfc0978b5d131e43a48f58e350fca1fac3f187ef06920d141a687b10d6a1d1c3b586210bf2189494e87130efe096486387cb1d3e157c84942598c820e14849857708c209623bfcb6b21d21fbc3b5862516c62c3c14b88970f8e3fa2312c69f1662081c1fe841e82e3071c5b4803716d61a7c59890e90fde1dac0b8861f250a2c820b8cb6b0d3e05c459844eb89264eda097c1c7006e2dac34f8b3116d204bc4d48b630be605c620883f3164104be0e3803716d61a7c5988b6915320d248748d470fde17a42f9876b16c6494c0974037806e071c5b48b6b21d21fac35a8625067e05c459884eb0e230f8c4a444eb82e22cc46e28037038e2da45b590e90fca1d4c8f58b63143a14e45aa8d6909fa3b3c0bd8d3109d61bac58791f116411bae14b83c689d705ec44a889903f22c8406f91f108122c3a0b8c037131e071c5b48b6b0cbe19ec3f586b50c4a18841a2834d0bf2197c33d87ef0ed6224c44b8b4b16420fcc2e1901d21fe081c29f877e825f47245874037838e2da42aa820516962dac87487ef0ed600dc11186eb16623da454c403796d62d2c4c78a1d0e22071c5b48b3f212a28745b590e90fca1d4c3d88b4b09d613a42aa898f1126225c44a88991b8a087429c8b551ad213f466c817b1a623b3c06f8313006e049c097850f08ba11ac6ae84b716ba0f84217857f0aee2a64590824b049e19042ae83db224e39ba01bc1c716d22cfc6e28555043a225444c8a1d16d62d2c334853916aa13f476780df0626336438f8d691a6205ec87487ed0d6e1f8c3cc87e50ea61c143d884eb09d208144c78893112e06ec7d5809b0a1e130c90681190bce178c0a58a9916ba00dc70185770af2126422f824f224e05c2701c63f0aba157c89385190926380a893c151029e453a7d5d09508ba11ac6ae8b5d07c215fc2bb8a9916420b847d546eb8bce3aac84d871b0cfe1bac29f8b5499a707e48a3420f8bc21b9a0e3c1c71fe208145b58b21041e2cc43d0c3f319a1083e3d0820f16951e860e382231fe1083e3d081c71fe21a6c2ef909519a64e1c10786350bd2113c208853f07da2d5427e853319b234c459083eb080237145879127078d425650e867f026a2c840c18b5499a71a6c4c785df143a2c842e18b31271e1b9c84a8b548f43071c34d88951132036406d8ff10442087450e898f16961c465988b210b87082c8429271203914b627f80312459071e34d85df0a5a18bc5b590e90fca1ec42e485c716ba2d8c2ac857708ba12ec26e81c68a5b2dac29e9330838f2dac2ef853d0d36071c998862e8a5711ac2e141c7969614ac2368cb30a0e2dac87487e30f322cfc2a8853d0a1a1c440e38b5509ee43bc29641c78bbe12fc5b5853d0d36225444c8dfd0a9614dc0e387a08e2312dc9cb852f039e2874388847b0a5b171c5b1452b96d6177c29e869b112a226426184bb009a14b428780550a5637f42a581cd0f43113c2f4863519a64672295c5df097614b4287849f09862dac87487e50f4214f45aa932509ee14ac01980311d56073459082d7270e17441e990fea76f15642cc51078bca0f841b291069b2b19843fb845d21f21f9499387e2873b15e46ca839ca76b4ed465185fd19494ed62f685f319413a267448e38a76715842fe859aa76315bc16c494d8d3e2532918c08f24614ebe22e846b1b7e29ea9d6c4010ce11bd60a986f4873b0df41ce53ab9f263cd40b68e24a7530cdc14d4011846200429d3c1531e814e9629e8d68a6ab0fb49aa53a387061f6a251c39725a6041c65792d3094634829d0c4c909dd3aa612987b10e7e3aa42bc539d80ce01940bb539b8ed6407291fc49f19b10d8e1b1869d06611f561b7843c8d331f5434c433b867608049cd93a307c64e849ce809509ca48fc1e753a187da17a49d053a386764b9a9d0c41112354e7e0ee8210a73b080419d8cb5012a4e6e0c48412a73300c42b890d7003e052a78fc37d1e3d083e080820ea72f137497653958e9e) (q (ReplayFast.packedGroup 6 0x667ae8160802b15847ea4007882a001c1f180270d3e088c3468015028e44948334015882a001c111891b002a3d0c441400780e6018c0378071082a066c00c8023000e052c40c8e5708520f1c458837100da2312039c06303360cfc8fd891680db005441f92931f41018e00c8023000e052c42c8927114220c40cd841500e201bc72b820508520f1c37a88ca800f066c20a806f07be001c88c83b10556018c41889271196395c0a984291caa3d4a031c19b082a0f7c00383b1055601c4039886f1c32034c185824b19f644644588063085240bc72a88b9248a22f2031c19b082a0d9419f8e570782203c41088250ab21ccc2cb81b71ded001e20a819b06e2035c06a806326b637ac155861920aa018c20a807100de0f1c0cd935b055610a41f68deb003203140cd841506ca02cc1b8882900da0e1400a8dfb1d6a001c722438580e201bc03693aa800f0c94003406380c6246a104c44108c5018e45880150cf61f8c3f687470d6e22b440c8015024e10541ef820900c620fa104c015040a05cc0a9890e80c7105434f8015024e018c6fd84370a1a0fb4404890f1da219c40a98441070e0e140b9817504124c8a15fc24b1d09066e0cd82bf123521163df850e857f0afc038806d002a3e8415888d1049649fa15fc4150d3e035406983df223221120cdc91b024e105434f802300323b8c12582bf225615540a58723040a09c40cd80151032381c98a419b81a601c40378023079a37ac0cd865d1ad2252c4958539108d0afe20a869f0046006480c814b0aa20afa80cc4150e231a7c3884829906220a480c8824875f49941d752d9828e4b627dbc4951f6d42c616290b0a78b17ac8f753bf821a4efa9e1c4c909014f0601c8dd6a77f14740c552d98e3a499632c850ea43b09a438e507d87de4b6483e507587d20c22836c6610bd63512832c37b0cca43cc7cac1271c253cb619f8e8587d202c42f3831091e302d403f441591e201c4037806d002a246c20a845d1d0a41b48338f951032082c9d58f2d20ca22b41da8d42a0db3e84742891b1e873d0c0938015121e4cfc4684e85882a117448d801511e2034c0628205044e419445690671d0a3e82833c14707ce409e2878659075510564788415204e081448d906580de01c41e383ed002a487448750279e8620642868ed180de01b47684f4380de01b48134415802a22b448d88f100de01b420a850d1e860814813c6c110313d0e00a90ab11a13a16332867b0fca1cfc038806d06f60e649329048882b005445680d501a601c40378fe31e860ed420a90269cb317849824e5587da01c40378e84929719dc3f287b11aa2341c4a548b18cc619944584e0d9c1a396483690749ca70ccc7ef4e0d9c1a394c72a5003841a412407681789c2f178c70b4e1b82a61fca2f7c5ef09d218822e7d06720ca173c8014d8d9c3636327d8d295061139de04a8fb09c37386c0d981a71ced46be75a81b31f59422e04691ae9a4702548458d23271949ee539853f14d1028626384ed24f602829dcd0810a1d348e33f865b0a071414281803488af115c69153af8cf21f943e18d4505ba17529cdc6610bd643e4433916b1a8a1fac05c86b501ea1882790cf2118293cae4fb921f181630fc8f58b6c9e43319c5a0902b17c50b2e118831d05953b7676e81db03c63caa76ecedd1e41475e0f593509d033a0471c483d87ca20f2892c4b903ad1c9e11f91250791048e71a872702451fd604687f481c707e4185400781c6001a6c4cd890ced219e87c886723ad48c6568897315462a3c37a89fe9d173a2c7314fab86163eac0698ed5255d3e36047831523bd352673f8d49268139f634d8639097e03ec42b4dcf8cb213fc280922b0e39215e25f881d0975128e125925c830f0fa473e8a7b07ca2884523837d10ae216c1f08a5514d21a2434582db030e0da431c863514be171c2f48a810cda156423d93b70f761ec439f87530fb60e6427b84f909f643ac12882570d5211749dc86fd0e4a36fc99a8caf031602f4165418787d239f453d885710b6291c1f08a5507ca288453482db150e3e3412882570cd20fcc91888e3273611749df87fb10061ec43a9876b275e15dc81f8caf250a128c2ae8187062a373a9dfc669129e2a12918c3f30e7a1cfc84392190eca1a5434b894f195e407494285fb0bf20784918539b87e619a447190eb024e143c27e896b14e614fc34b8df9100605a49cd4f8d87d20f8452a83e51442291c534925d0e7a421c33483f31f4a1a5c0bd85210a7a35a45394e7d88d60fa452383e5144229a434589a904da3e345408cf91c26297c543866d0aae049c54288e31cfa3f529dec17b1d894eee3c58dbea7730fcc52353b38f863b023c5c47b0cda1a2434587af0f164e3e89d93b6a6630da4998536d8a722d5a998c6891e091d461f7875124251e7621190490eca18f43ce523181e248c2989ca39026226aa976c4df25d94ba61b48f04a203024c183432d88260cb488052c993c64ae629c896a944b00a40a544a9944a12a266dc25d04d600d2512c3f3080228923f3c41f0eca1d9c39f87e719b549c609891ea90d71984435521fa5d227da909c3ef0e1d128e1f984a2a01f40b4807861f20611d063a08fa4a3d7082c71f51a1815e052a8aac2a5252a0c1a8a3c323063e3f627c4cf89060d44fe3459117809a130a86ac24b1f49) (ReplayFast.packedGroup 6 0x4341dc8a5f04622f921dcc0d7021a316c5ce8be50802103c1dc8b430d36305c4ea8da51126252c70d8c4a877304345f283b914be08c629c823118a50ee61dc810d8e96035c086870f0ea122c62ef86388e1f43a43f287e30ea622c446984010e1e0f040c189cb23e63102469cbdd17b619fc7378ef719f522c651c896123e6295a3ebc3df22c51d4606b874b021a43a43f2873f144e2dc434e8b931cee177c9a7474d94b2303c85f89cc8e97043438ad2f301ad1bbe496891a821b1bbc38a80d7021a26ec8f98c0c8e2b035c77686ef0e2a2f22086c10d1a191c56851912f21fd1bbe06b8b8116e21aee84a810da25e1e8206bc0d7173a2f940868a5f0a72314c4ea8c4b0bf3054c1c184010dde19c2118cb9d182e17e410589d480bf21bc28783b1071e0e3402f88b0821b035c62d8b9d0d7608c45a18be5021a314c1e0873d24ba092c1b6894a87831004843921907824392377c7490e961d4c1e0c53d07821c3a086c10d17c908c606b8b9d17ca08c462984fd081e10044ea938902ca4e9c625423181ae08c45f246bb81ae2f945ce86bb13aa0e0c20086ef18a6051c27e850f13aa4bac62584b702a648bc66c46ef9896054c29f874a8d77035c1dccc17028e0f9c5f28b9d080219ac1dc84fd0a1e17e410281d703a212dc0bd8cd923e214f483145f98e2a1d442cbc53d078305ec6b443b997ca314c118cb9d021b2754625840116d61d342af40d781ae1bbc11883b90782100487490ff0fca14f43a9870f02f635a47a9840121fe14f487487e50ea61c3c0bd8d690e7e0e0c0868539035e0e6c59c43c184622c145138d99026226621dccb951676100435d90ff02f64e947a1423196e22c5c332837b262643ca06bc1a50dde0f041f185f90fae165c200810d16821aec6cc91b302f6049c06b8ad8821b10041c1866521d2362c87f87e50fc617ec29e8753210e1d1c6f991f107720edc0bd81e7021a08c46b48cd08b2f2c148d991ad0b2e2a8a3ebc3e3172a2cec20086bb1b3205ec093822303a117e65ee8b17236646b42cb8ab0878306943778eed078243a43f287e30e7e1d4c84387470bf2234c33283830e1e0f541dc83b702f60c740f1810d0462362c87f853d09b235a46688b41182a350c35990bb01e21f5a668d0ff0e1e19944a78521167246cc91b48d3a1d21f943a98b0519a246cc6cc9335040a2a8c093817b266d17e687487e30e8e421c7768be311a62dc458b8bc9082219948d691db21fe3ecc6a186b30bf24622377d0190ddd3d4e52e818318a11bbe3778f53172a3d745cd8b9321d219fc3f2894d0f86179c5518b99219f0b149c94f5d9dda3d72377c6ef20333d4c80c89d323e6312280cc6650cee1f943a9840121fe3ef48f8853d0a4205ec6b48c4e8ddf3d4c5cd86ef21023d767ae8b9a8ddf3bb487487ef0ed61f943a98b81028e0f9c6689285040a0d240e88aa302f61bbc90e4f53a0322dc43328bdd17c643a45ed87e50cfe1f0c7a98eed0d3e4c1c5588be11aa247ec16e9392a0332f8c80c8f5321030fb467650199dda3d4a7eac36526e63f1a7e6c69f04460cc27d0c1af1b313d767de8b989afb10041c1865f1eaa420c85587e50fc61fbc68681e10ea61d1c3b584d91be60edc94280f11af904f62f6813c9ea73ef45f04f43a19e3132668cb9d19a22e02776ceed17023bb42008bc8848f091c16b4ef787be4e1a778ccb30b753b8e1f58cb69b2b15646ca4ed1a42e3362760c2c5237139de4cc930b160939ce1058f689cbb13dc29085169caf127c72ac2c50f3d3866092937f00692e4e513853917252f6e51c853917b509d61f2850f075e140427f827504c600d2465c6590cae48b49bf88ca8b3f16a42cf8e6a9c1f07c40b24063a0863ad4829904f1e9a018c81c4e0b8196036c1134e0786fa4822037c06f03a937ee23280349bd744dc86d824b024e33726e7c45d1ab743ac7784d298ed63372691c2531e3d33ee5b88ab1228a2c5a66ecd0b227a3a1266dd091006d252e4a58b4283370fa40cd43c197ba316c62c8c0f172a0f0459d4cb5856e27fc1594b9f900e0ac2560c2b70566014c4ffc0ff2149261632a93829297094c56d492b8e3601340eb42c186de0b02003c0072771249e0038e76923f001c6914503800e140a48dc0071b9d245e0038cda9133001c44c428b800e0a2a487c007253109de00382768443001c11048d1800e247a465c00725850d8e0038362918b001c88248bd800e34a245cc007269522c60039186915b001c95048a1800e3372160c0070581220e0038fcc90b3001c7054847800e4b3211bc007046d20fe00392ae9063001c9514829800e4aaa412c007245520860038b9e9033001c6ad4777800e1dda407c0071969037e00380de806b001c01a4809800e420237dc2ab0c6914d610581310df5044608885348e67107437ac2bd067e36aa2cbc24b06d9118e2f49260882b17a476043c187de19941be90f30d761acc6a1812702f60d24102933715a50e1e2ef9096870b127c6da436d86ca3a121aec059190d066e2f380b1061d04f635a8e730c45048e24f875e81af02c40ea40d58a7a44aa069c7d123dd03164c28253139901ce56089732462082c4ff4071800e495a037ce5d03ad01b62f184c280c7144c0914027800e050c09e4023800e02c4742835d06da342c0ea8e7722ba12bc707802f1cb9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17c2e380b907ce24b40a3891b0a1e24ac3b793868173197c33b87e50f861a6c2e380b90bbe386c6cb8e7d116217a4306849f0516113c208853d1e2a12a47f892610a7207bc6b48bae8173197c33b87ef0ed61f943e187530d36177c70d8e7d116217a424f833f017210448ed840124c22f4a05cc423083a0d2c21c407786520aca02fc05f00ee0e2c339829707920f340fe824680ef017c1c58673052e0f241e681fd07da01dc9208e7702c239ac1f38029023e197c33b87e50f624654038cc3113d24d0c53c405f8172236485583df00ee197c33b87e50fc61d4c02f8141028e239c29c89e118d601c45d84c6b9a2614e463549e197ea01c676a932300e1017e85583df00bd239e5228a8314664794504485589f6453a416c9f313c225ec6a892531a4e0b7429e8ed0817301dc32f86790fca1ec42c8922f017224b40a3891b0a1e11746df8855178502e632f86790fca1d4c3d88591254602e429c882d09fa465465d88c91daa3544991824b11cd32ee5c689a516fa241e1f9934291cf197c33c87e50ea64a8c29c882d01721f0c2c88ed51192353422e8d051a1a4064148849f22e20922464c65f10ab35f4603482d991a30a45d88bf521062ba2245c3e7197502e6416890710aa23249c288e680ef02e41c58673052e0f241e681fd00ee091e1ef8e7680ef0e2c339829707920f340fe83ed2482006469881610caa155c2b68113048e104c44880dd049643a47de90ff0fca14f43d88533091615e403b851f190102e62c880b8a61b0fe47aa907f140e4d0c4bc486fa29e13ec28c40b98cbe19dc3f287530fc602e41ef88d921561a7c06a8e5d261a31a4518853910de2eba986d0ab07be290c29c8bf310df3b54991886f028201c2634c40123e20f0487f852113be47cc63452f798de2fec8f989e69cbb3ef498d91fa8173197c33b87ef0ed602e4986865f0cee1fbc3b58d7d17a64bdc55d4d7d8cee1f8c3cc87e50ea635f48f883c1183a49d472e8c268697082c25440b9a1d21f943e1865f1f7a17b48fd8f151e1646e41a58d5106920b1405c530d96f64c345555367984e35f45f9534f869247ea8cac5570ada15bc2bb8d0d23294d2e1d6922d8cb248b49914027925a009c2329066a67728b429c8baaa66f27ec29c8ab4a6470e34686937f107d4c365c5930b86924a1297dd12702e94bde1a49252a4270fcc7de474b8cca19dc3f586b50fca1f0c6a8855b1f7a17b48fd8df108021d2a2afc4010abd1f462f687d10ff64d9c3114f55a4a6187c7aa473982a61ce433850ab87be196428084ff00e12576841921307de42ac0d58a010abe257296cc12b25994b5e4f391f713814b363a381530ce20eec1158323050e1c64352856509f21e12961c5ed1ea909ee01b91f7165d099e0a392d90a1e09ec13352af993232542fe8f549ef73dec01b4cbf82a632fa955c539176131ae8f983c118d5344e1e08d12a54728cc5418a0914a63cfc522525786f62df2823d0410e8a1fbc33d86650cc22ed2820d25d226e2dda055c3e90156411a7d8cfb105692ace5f48ab322722dca58cc03716522c645488f3f160d1c7633092568c270dc415d82b90c260ce419b904082871a6c2f4860d089e14f41104027828609bc12f802682870f9c38e83b1028620fa013c3e7004e20fc1d552a180b600d294cc46b1bd9495e331866517454916667810c84cf099c404523fa39635d4678493d977224f449f82db09b148de85581a7267548c678c85b7006e2ccc8418b22a45f32645dc8af117fa420c618522ba48e1552764c037153647945914e599cb23b2497d8086a43b013415a52118ea6476e5638c2f23ca2f3a0c4c17b0136062226cc3f91eaa136487f50a38bd2386a841c2c51dc9136630290830fde1dac7aa84d92146494c0f0924aa31b105c8c4c0c9052a49626f2c5e504da3792233c56908cd461e779801896bb4cc45ae446788ce34da8c0c69f212d45de2818530a28b0d94388513d8bca1b9a897c27304c200d2892d1330fb314f43ec456b8ad215ac68651058c920f42879c0b7010d42ee70585549b53036c27282270aa9329e2a585548107020c6d441f983f2329a28ace1b0bbe145473e50858d364c327e1d0e90fde1dac3f2875307e649fc7e192849b87082c8244d2d8d36386c2ef91771cf9190e6ef80068a2b17a46e143fb841642143f7876b083e0ff41fd87ed0d6e1f8c3cc87e50e7e19840989207025a05e48018ff71c0a190c01e8d2d242211fc2a18514a12b1fe41e35063843210da820c69d1e9218c280cc4fd1acd3d7673b83cc9ea719fc27e865a9e871a2c97b4ef7809e143a199c33327613bb634592d69cef0e2c0b08113075534360a48d0c9cdf11248df4e1b8d36177c3174df98d3622c26d2c54d0aa935d629e923e834304540d04d438a7e3a5a689c53913c134360a0803499f708941b78350829b14fc27b83c9079a0fb40a68df899a3293429c8c22988314e44ee4b71a4ba344c9424a39827e00d24e6c13f000d272e1f984109297044c1e648d38816037a449d0412302494a06acced07da035487f4751844a1f52387c33f0e1d1d2e6c886208e2b20248c6470f87da3f321dcc24b1e59035e06b810d173a08c41dc8a5f17ca0e0c200866b18b614e46298e6f13aa2b6c62581530e1e2d0c6ba91388e1f297c29c8c530cfe3bda1dcc7150463) (q (ReplayFast.packedGroup 6 0x27043708c18801f1644007824d06f61fbc3b587e30e8e421c3f586b50fca1cb427485f10dc24b5c4f446e1808e1d1c1bd8f3325b117c6666893e89d3275c4918c710bde43448f78f690be2081c0b487cb0775003e4ba800f15b9096e8788665072e19f416d825b1382003c60c425ba1e2092c093867d1a521fba007c0470fc61d1c1bd8f330fca1f0c0958153259a0eec0078cd51bb6210412d4397824e19f43f7876b0fca1cfc3d887e30ab636fc6c391b30f3a1174125839721d61e1433191d119ba2a92203c22f01ae005c33e87ed0d6e1fac35a87e50e7e01c478c8d991c0a0e6c320863d080e2ee45c3899f0bde400c27486b9954e16b62f691ee89d322dc5c3867d0fca1f0c16d8fbd23f637c41fe8024880f19f43f2873f073619048d8824b1b323c643e187b11b7e46cc22e8a9f050f066c9358406845f017c00b80d70cfa01c48e982871cee04ee09387e30f321f943e187b1034a156c6df8d87197a15fc22e804b0a1e13d43c2822f021204ec37086a100ce01ac28c8884850f017c00b828716662cb43a58b02850f035c00b867d0fca1ec427482871b0d13a602f8e76850f005c02f867d0fde1dac3f686b70fd61ad43f287c30ea61ec46df8cbd0afe012c1438b1909d22c4443d8a8912fe17bc8f7907f049e43442f8849925f513a633e87e50e7e48c42748981210625b2274c7ed0d6e1f8c3a387eb0d6a1f1c0a98a8b02ea0c8e24c907e850f19f43f287b1002e36fc22e8eab00e1005e73380d700be00dc33e87ef0ed61f8c3a387eb0d6a1f9439f85911f0a005c6178c6f12762edc4f38c990cc60dec878815321a204cc33883bb07ea0fdc11982870f961c64274871320fe096a00bc05f00e2035c7c28127006e19f43f7876b0fc61d1c3f287b10b2246cc8d68257049609441cb857f002e33740e5c97915562b843e38aba802f19f43f1874723a249d44e28b8b1206240435c83bb0256005c19181ca8aff117c2ae857680e3399c2bf80710b2216b42e388a70cfa1f943e1883510c2267c5d08a2d0cc6481c3208514906b1e748788f190cca19f43f7876b0fc61a6c41a8131036a270482588b0914f017c8e986770fca1f0c038857f0b5a171c45388611615229e02f80710afe474c33b87e50f8616b42e388611316286485f8b2c90c3156c28a45ad8afe01c406b805f0b2219f43f7876b0b5a229c1678bb9154e267c5c38e7314590b3e33e87ef0ed61fac35a87e50f861ec48d98d871b7e32f41288aad154225bc4fc8861154a095c22f85ef21a24d0c1058131059d229e33e87ef0ed61f9439f87e30cca3c6489b879d106a04c40da89e913823da44ba4835808e1d1c1bd8f3312ca298c41a92d88f3b19f43f2873f0f62156c6e78dbe8b5b19f43f7876b0b7216b454a898b14322d7c7398b2c8b732c0c5888a8912fe39cc50645ad8b5a16e43a58b328b7342fc96189908b5b28449618a1e85b319f43f2873f05b115fe02f803700e219f43f2873f1cce0b6605c91b3234a29da05cd1a9140d01c603885e10b8e0da434d863880e302e44d485ad0afe26a432f82d91e2a3ef403842d98cfa1f943d882d88aff017c2c88f850afe4bdc5db457f8cfa1f8c3cc85b91a0a117432f867d0fc61d1c3f287b10afe0e5c65f89b51afa268a2d6c05f135219f43f287b1006e474c16c8b1d1616262c50c938516590b662f38d511b7e092c22e850f0982195432c84c3015e0134003829126f20ac205cc05f024e3e144d482310cfa1f943f587ef0f621cfc35a876b017246c478c8d9921ee38145118b7316fa2dbc4ca88a71152095c6df85ef21a2082c9a1845f059f1e7498a8319224d02e602f81271f0a26a48e9867d0a1a39dc6a8824b0bce02e4342913f098602bc17f814b05760ac46cd85ad250502e62f389a904621f943d8805f024e3e146df845f0096092c3e187530fc614342c88fab098602bc026814b18d612a4017810305b20c2425d82a5093e1c7c05c9261131e08b419082cf09263fa27d5c5e71bfa153c6dc811923413e1687080369da3267c0988a2c9cef2c2c5af92c3165939468528c6a8b7316e4098853913bd32fe32f920714ce28c465f8a509b8740e48218493209d366e15d85a30561349e01b8f191716268c6e18a30891720f40a483650915344e2e291e6906324b44184cbb8e3e12ea635c29506b60ac2634c5e701523e1248dc0af00ba130a2dcc9691462299c5b58a6e8407417c728849520b5017e02f82690b72080c41e8365091622d602a804f22aa0ac2256c311095a0c3a36cc19b1d0a12b61ad82d8891709a436c92951169080e02f83e504d236cc98081632602103c2f38d6d04d20f9441e8cef0916052432c865326463eac34684651daa36e405485530a9e12ec10184ad242a0a541ad88b48173246c05c879f127a334248dccf1123627864d18ba514622dec2e18b8a923731a49b388e78a72290a45accef04d20ac402690a5116a03247ef48c9a1d204f43f545b980be09a498089a9021a179c6b6883d19de05242dc883f196a1b6423282a3095312ec1e6c71f1c190d2e7d8804d062102e64648bc280bf017c2e28d9a80bf017c2e380b9069644641b89311241a3ba21a5c0b900be0e2c339829707920f340fe85c708264a1c8c442478cb2140427f8825075902e602f80b907be4c448b181f322c60dc42e3918c8173) (ReplayFast.packedGroup 6 0x1c7433b87e50696043433b87e30e8e1f942b0875312ba28ec2f7c5fd1b890d2e3a98a051e7e2902191c71d0cee1fac3d1810d06960c8c2f788850ac219dc3f586b50f461f943d88dbf09d6307c2fac5fd22d917be61b874b18590c8e086871d0cee1f8c3a387eb0d6a1f943a9853912ba0c8c2f785f512ea4f144f445f58cee1fbc3b587e3210e1fac35a87a30fca1f0c3d88dbf09d620b22f7c71d0cee1f9429c810d0fde1dac3f686b70fd61ad43d187c30f62082c9a18423273a0fdc1fa85ef255e1fbc3b587eb0f4600547b48adc8bdf361c6df8cbd0afe13ac55e84a9868e0b743cf91b909a635ca191c71d0cee1f8c3a387e50ea6257429c87ef0ed61fb435b87eb0d6a1ec44d9820b06462bb47b48c94864736fc22e8323024e34145f843238efe05e456f832318ed0d2e38e86770fca1f0c1a589fd149a293c529939127350d2e38e86770fd60d2c25484db8d6a1e8c2f5801523de2802254c6770fca1d4c951434ba58629fa13bc177001e1c7433b87e30f3209dc1a58c13183a30d4617927508f61fdc28d851908ba14f427a92291fe245cc287434b8e3a19dc1a587ef0ed61f943a984a913da25e44f3916b20fa26d2254c71d0cee1f8c3cc93850416035c6008bfb17d61fdc23d81530efe11741dac519024e13d4287434b8fc61d1c528896914ce1f1c521427782ee003c38e86770fde1dac3f586b5021a09dc1a583b5270a082c55d8f69180d0ed698689f286971fac3d18c1d186a30bc4208c3a84ef19dc3f7876b0fc61e643f586b50fca1ec45288a8312d2213c4288a7d14ce29dc5038f69112e43442ac916b08f6054c6e2857f049e095410385190bea21520bbc2770bc20da40bb933104da17241a54177895209dc1b485e1001e1c7406b8177076a136c3c285ef132a267c6ca89a08bdf1a6c38e92dd240e2de45b986410bdd1e1634d8b0b161a2c1c2ad85efa276371226dca0d145e28b46ca8a22876b00dc51889a325ba2dea0bbc2770bc2035c2548369001e1c7433b87e30e8e136c2ba8177049635448238b1d168e2cb43e3898a82ef19dc3f2875302ee3c6435c879d136248dc4e041778cee1f941b485e10fda1adc3f587a30f6217bc2b0878504fe0ac403a804d060e0af41da8ee502ee26021dacb2d21f636fa0bbc20b26860ed40bb47858d3644ec2cd47138bc20c4467b804d021d17be597898d270a2c7a2bac5750f3a25945318a4d0f8e28fa2baca151422257c3e38a0e89b71a6c33b87eb0f461f9439f80370bde3c6426d88b708f64e3a254c277075f17841b4869b081e396431a427784ee12a4136800f0e3a19dc3f187990fd61e8c1d785750e2615842378b9b171a2c445198ba7134a11ec8b69343240e1a4475d4713961a268451792dd16f115d633b87e50e7e15d4389837b0f0a40d423590ea8f0b27bc35c8a7e8e270b6c44e8b33113613622bac26d0cee1f8c84387eb0f4611bc832827a88df158443385eb20da0af42cd833f060e09fc9b943af8e3a19dc3f587a3006e41945cc8a31177a2f0c4d18ba508f6481c3208f3a84ef12a4136827708d211bc286871284ef0f946d9827702920eba254c00f0e3a19dc3f587a30fca1cfc08684a90aea22c442485ef94ee279c6c980368aeb003c2e584a9021a1c7433b87eb0f461f943e1873f0f6215d4454857f1b0e36fc65e84610bde2e345888a33174e2efc4d2812d08f64d0c36d8e708bdf1c7433b87e50f6236fc23087c3197a361c2bf87ef0ed61fb435b87eb0d6a1e8c2f784eb161a26845178b891746094410590d1268604c4211817306321e122bac6770fd61e8c3f2873f0f6223ec6c38dbf04962404481857508f639c4821827f091a008465a45758aea2d32481c57516c9240633b87e50f6236fc3f190870fd61ad43d184eb0f3a09ea47dc0371e32136c2ba903924c622dc23d9042916f29f409889ec8aeb43c422e85751ab5136e533813113b112a6086800f0e3a19dc3f587a309b612a4458cbb9176a2edc00a8ba0895304342e5871d0cee1fac3d187e50f6212a4454cbbd17862e94420c5592369136e086800f09b61c7433b87eb0f462104424c849114f30b4442cc31002a3062424d2c31279210653b89e7185e4e145fd44db84d2043400785cb0e3a19dc3f287b109b612a66df845d04d20f941d7814918d2179c85284a889d717ac275928e89b70f946d98163021a172c38e86771082307461a927508f61fdc7ad845d091e136c2da484187ca210464f89f3150631ec3fb820b08ba1dfc09383ae90831f8c84388411e6e27b2420c7ef0ed621040a98f551ec521063f190871e6e31d241ac6592645008e1f4802290631a6c31a47e18cd23db2109c0f30425099e418892d04cd1f2e1df8f668f0b019c89346db80d21b6a389c849121d1ae633292928be303c47a744e983c21f82004c1e70011084e0f0821284ef212413b40158cda0052203c7b12366156c6df8aa5153e11743319326839719f43f187472366072c565439792da3cfc4c0425b8cfa1f943e187b10ab609366df822f9b0e050e22e807184960a1a00bcbb723662aaa007c00f0d3601c42e388b11b2e386c1b08142801f399c00b867d0fde1dac3f586b50fca1cfc038822f080e049c1cb800f17722e1c35c8cdd04964102007c071002e035c1178407072e19f43f185910cca43c412d800f11f6))) (q (ReplayFast.packedGroup 6 0x13dc4e38c2902a6146c29e8531032a3d5c38f81611e8911e623c8c1e875f003c38e86770fd61e8c039814f032609d413b87e3104e0b664e184eb183509d63f587a30fca1ec4496814704d20ebc13a826708ba36fc45341938e3a19dc3f187990e8e271493a8c1d186a11ec39c85190a3618fc348916c829f01cc1f4800f0e3a19dc3f287b10326053c16c8369199e13642b0856b0bde1b62355c7990e8e054c28c873909ee1aac67b46d9968e0afe15f8d868ad71f9439f913704961c4a26ccccf0ad6333c16d871d104e187433b85b9076a223c26c45b996921e7463642d9801e1c7433b87e50fd61e8c3f1874700e6064c0a782db0e7e0b642dc884f06f644dc799824b08de20ac26c45b985b2003c0398193029e158438e86770fd61e8c23c85b908f637140a9859d07f6172c351c26d04ca1b622dcc561169a1e742ba846b18e111e643386f520d90fee7a6934926e22cc424642d9801e1c7433b87e500e6053c3f7876b0e7e0b646f5898c85b30b6400788270e3a19dc3f180730326053c84383b504f709ec5b243b58fca1cfc3f191370dc2436a16cc00f0e3a19dc3f28073029e1fbc3b5873f1bd62d22167c9e518da1f1c5fc419380e6003c38e86770fde1dac3f2873f029e37ac01b417782c6059408e8192829f051c41e40c598ea27b43e38c0080e7003c38e86770fd61e8c3f2873f02ee053c03980c505b20b3c5c08b03132e2a845c48b83026246cc00a839f170e2e34125846b064717246f642cf801e053c0bb80730e3a19dc3f587a3018a0b3c5828b91133222bc5cb88ab07f50b3e007814f02ee01cc38e86770fd61e8c06282d9059e1d2c191899f12de46cc4bf43238e3a19dc3f287ef0ed61fb435b87eb0f461cfc105934308460cfc18c8323025a04c4903839f200605e40b98641049601d40f482b104fe0d2c2ce847b08f222cc351434b955246cc5da43238bbe1e12167c00f0e3a19dc3f587a302ee053c03980c50fca0b643f7876b0e7e1f8c2dc834b0ac20b3c23590eb26520c8c4cd801513490c8e235871d0cee1fb435b87eb0d6a1f9439f820b02620e7c0bc824b19f2252473a8b7d20fe2a7a167c71d0cee1fac3d182cf11610b6638e86770fda1adc3f587a30fca1cfc01b8bbd13462e2c5d28b990262481c105847b073e349c0bc86410b3a092c19f80751d59031638e89f9141a28a45178a31144e0c8c8d9847b0ac228b42ce85990bba17249a4918b091901ce0bb814f001e1c7433b87eb0f460b64062807309b62c9c3a5827796522cbc00a8b3280e70314007871d0cee05dc0a7827705b20ed4039874b0fd61ad442489cf278a274a424c7ef0ed61f9439f8d9304163da45a043b5818a09dc0bb814f001e1c7416c874b0cee1fbc3b587eb0f460ed44248561105a213e4c88015130d21264c689ef12ee3c643a6c1b51ed10ed633b87ef0ed61f8c3cc87eb0f461f9439f8d93041611ac3a688411ed22d3423d8153076a1dfa420ca91002a2a6a3a6cb651ed22a5a062c27702ee053c007871d05b20314420874d164d210635c879d13811d365968b29165e156c889916c818b003c38e86770fca05dc0a7827705b21ec4420874d00e6361c85f80c4908309dc0a7800f0e3a19dc3f7876b0fc6421c420869b0bbe224a420c71d0cee1fbc3b585cb108206d40db81ab1e263ad47c58055215921062118fad067e45247058b0f091e1c6c6e1456b931a1e744f242d9806e0b6426dd0f11e3212a61258f9484ef053c0bb800f0e3a19dc3f18277095228444fe90f11e320dec904824b024e384c52644a98952003c38e86770fc6053c13b856b0ac2136c509882d88d615d226dc4a9001e1c7433b87e3029e09dc0bb856b0ac21fac26d846b0aea287c3a5c5c9221115d63f2873f0fc643ac337456b904e286c532896709d743c43708f188953003c38e86770fc6053c13b87470ae909de13b8a5a829f053c231c271082b33e4770856b1c2509de3cc874714a225a453e8a6708f60fe439c414f82ee003c38e86770fca1ec413b89e1029e10545c08b8717122e0c6df847b08ba48a43a58db4882b1c7433b89e108c61fbc3b587e50f861ec4254810d0ac21a6c20a899f1742177c10591651b8910566df845d082a25bc6da8e571329105634d820b08460cfc2ef8db5082a18d2254c9a11a7e4d0a231c71d0cee1f943e189f9145e28b43fb85df08ba288c72b84ba829f1c7433b87eb0d6a1e8c3f287b10b9604344588dbf0646053c5c484eb1719053e38e86770fd61e8c35a87e50f6236fc230845d0afe1f0c65e8d870fde1dac29c834b09d62e9c4d28bb108f64d0c27e8ecf1a0a39c424793710db6053c7ad434b955226847398bbe864728cc5148015145d09de0bb800f04ee0c8c086834b0e3a19dc3f292110e3a19dc3f287c30f6236fc22e84a90cee1f943d88dbf08ba156c3e1882d274613d428781490bbe48a46da80b3093e03ec2318830905b2f2c9148db508f61d2e026871f131d12a66da8bd1242d0d2e086871d0cee1f941a58753095242fc4ba8f3f136112a638e86770fca1f8c3a387ed0d6e1fbc3b5834b0e961f0c3a987b11b0e36fc2bf845d0a72257425489af135a13f4767922908f6123c026898e895332f4105934308464e741fb83f509523c2a3a5c75312ba42fc4d9434b8e3a0d2c5248a4d149e292c2ad85f48697) (q (ReplayFast.packedGroup 6 0x99405980cb264a43321a5c7b10f8636fc8fc9260868f1a6c29e85490a96113c145913a8657197c2f693ae85b3068c42542cf8a761db425242838bc20a0a15fce851b563aac8ae823911723d5c838428386d20a5c2e3921d062109ee81f90c711c509e62ab901284ef4cf48d84275849646b2134c4011f65099e8d9803684ab384c235826504f2001a117c55b045e3532127ccbd24c21e7c19091e8849b4db450f420d8a5e07ec8e34207906a0eaa0ecce1319f2072e0a2813f114106567098cf9028a04fc77088a082a33aac423915c829f1174093893082870b142fe91b882770abc08740c5801a021a055c32b053501ce2ee909e80e3156c055401791ce2fca007c073001e1c7433b87eb0d6a1e8c062801717022e5c5cc810d00e22a8c9e28ccf173501c61368ccf08de2e6a00bc0c500e6003c38e86770fd61e8c0a7813b002e01c40a18b83002a11ec0a88b8c8287003c38e86770fd61e8c03980c5029e04ec00b807102861ad40ec847b02a2031409d80170ac2003c38e86770fd61e8c35a8073029e01c40a181d908f616746e28601032a1f9439f8233050a44b42ff8015155a231c23581ca83b32a949e28ccf174d0656583801508f62c440a8c5dd0b92462c24690428287158438e826d199e11bc2f78ba680e31c7433b80710286054455091b3170d05462b0871d0cee1fac3d1819508f6167403487810fca1cfc3f18dc50bfe18041198285244e44b420388bb133e2a9c0e5845d24c6126c24e80ef23be07640a881651e89072e6e2847b0cee1f8c3cc87e50e7e43ac87785191b9a1a441a386b2832b2e848d98aa4828715843f587a30fca1ec4583887d10f62c2c544847b1b8a361c2bf824f04aa16743008b01050a1c6435284fb07121f6a038c5610e3a19dc3f587a30fca1f0c3d88143032a17d4038419588ba498c6df8ba108f6369c44340718f861ec45d080711b0d050e12688b08157050c6df4017827603140a78073001e1c7433b87eb0d6a2e2c01b801701562aac0c98ccf1785064e2f991ee8157230c0c9401791861c7433b87eb0f461f9439f87b1002e35045db819501560da4742824b04ba0e7c38a857a832b22a45db413b818a053c039800f0e3a19dc3f287c30f622ef45868b890276065455481cb199e2efa0e5c6770fd61ad42d64195917e064e23585e504da49e498c91d90ad2051451c413b977a2ed41a5813b1b0e156c0a1414f80e6003c38e86770fd61e8c3f287b10dde051c1f382670a1e1174931892b0276053c6df8ba1075e22c20a7c7eb0f462e945db847b057e22a209dcbb51b7e2ef2062c073018a04ec0a78b27182643c478c879d0496049c7098c0e829f003c039814f018a04ec38e8677032606540868ccf0ac21fac35a882d151e4f145a041958e3a19dc3f2873f15ae00dc8d990f121b612a462b419384ea317209dc267021903160a78073001e1c7433b87e3018a064c09d82d9032a072c66785610cee1fac3d1882d04ed072e0c985610e3a45b423d91130ac21c7433b87e30cde13dc27a879d0aea2704611926302a63d149c48164832b15843f28753165209a42ba846b183104ee33b87e50f621bbc0a382670a1e11746df8c2d183215842fa40c580e604ec667813b039603140ca8561029e003c38e8677040e371441687eb0f4600547bd42078ac21c7433b87eb105a1ad43d18b4d278a210209dc1cb018a06542b0814f00e60694007871d0cee1fbc3b587e30e8e1fac3d187810fca1cfc13d847b1b8a16742ff860100d209fc141813b040e44dc86d85750496117424e807505620cfc20e842307ee05bc259420793161f1c58e413b8cee1f8c3cc87e50f861d4c3d88dbf197a15fc3ce813b072e11843bf8153040e0834437427b8fca1d4c39f826915ba2d1c79f8ab284d31e7458c41cb818a06540a78073001e1c7433b87e50ea61ec43f586ef028e0f9c133850f08ba498c6df892b03960ebc56e8f3f17d1072e35a87a30396005495741cb95ba4f146384195818a053c039800f0e3a19dc0ca81cb199e072c33b87e50e7e09a489b84a921b509a63f1908704f5072e33b87e30e8e1f943a985b903961e741cb87c7163d072e41389e509d62d6a0cac7e30e8e1f943d886ef028e099c287845d1b7e0b3a062c14f00e6003c38e86770fde1dac3f187470fd61e04062803721e23c640e5824b024e06541348ccf0fc61d1c4f38c6f0f8e2fea134c37b1c261f8c3a387eb0d6a279c6378aef0b9632640a991ef07f60eea0cace1319250316377814707ce143c22e926312560314133819504d20ebe23d82bf8daa4e1a134c7f718dd099e1388266832b172c3fb89e718de3264577847b1ed212740b78f1a829f01cc007871d0cee1f8c3a387eb0f460fa40a78195182630446069277137615841348b2706f619bc1dd84f905060afc2f08369199e1aac607862d263d0afe0868c1504da11ba134c26904ce04320cac14f00e6003c38e86770fc6065492283e90fde1dac3f587a30fca1d4c38e810d04da17941338e7b04ea11bc5f14275904e2cf44e783b5188906563a38c4713a21f1c5f0414f80e6003c38e86770fca1ec40a7819304ea06541b48ccf075e15842fa82bf18310ebe38e86770fc60b6641382d9165d0656007871d0cee01cc0a7819304ea1f8c3cc87eb0f4609dc1bd83af206a13d423c801508f6) (ReplayFast.packedGroup 6 0x2dc0a3840f07ce16ac00780950126030c066928910ba089c6b540738a1a051c1d3819900ba1a14344868b029219d40399169196a42940558509048101ce02e8147016e1a2c1f38199074e0c8c1188149081e1a24007928900e60e341e64073855e3934852405d828e1a240cc85c70d1601cc02e829107ca1a242e383e70d1602dc10182710c5e08c430685c70eb6126a101c5c70b9e39f2039c0b7028e066400792890b8e103c0398231071e16ac2d8802d018611bc8df8d5504050e3e34485c707ca0f9c345814922d202cc914429180a645a4852405d816e051c0cc800f0b8e1a141d183a700ba05042858ac10af60a442378dfa871b346c85d848e8333066405b840f074906660a3868b016e0664773823083330e3c137825f028e0e9c05b83e508aa1a240038199055a3af46aa829f0aaa0f3c7784199816e051c34483e707ca11541c783a704be09c413783a1048e066491c800f2512103c34585af094218ac42b83cf071916be05b81470d120f9c1f28455071e0e9c12f827104de0e8412381990d1612fc42b8c8924550666003845d001e4a24207849f0896211c2c184a11c32066454c85af0aaa48cc31545af93d627dc6db89f4894334742508d688b07112c9cb90bb2649115600780cf01a211521c7c14707ce1a2405b85af0d8a1b84029850d075a19641c78583214e48ac85246e1801e4a24207850d075a0e3c0b1862b106648b2362c50d0b9f02649a545af828e16bc3af45b1a4ca0eb22d7c1470d1602dc007928907ca103c1f3871f0a060f322d5c2470a1d15ee2d885a51969154e5ff82c515e5140e91d84c289f7467c26144a59072140c29944558c2e115223cc0dd218911be04c8097081e255c94485ce88ab025c207895710f223b44ad92891a1d081e32c8478828f081c0a39067040d10e606480cb0c310cde19b82ba81570aec05582b687571bec31743a992ee25ec9a98974871b27d44dc89f71a1e25f2103c38d09f60134061820708aa0ea41d5825f0872343222ac38d09f6032c05b92690c9a030c465838d09f601340618085107e081c21cc0c70196143476a8db91b490e361c684390bce35b221cc0b7071a103c06680c3044e10e428680cf005611541388d1306461b1222ac38d005a034405b840f019a030c1138439216e14341dd823087bf003c94443a58c22003c94493b520610e361d28cef0ca60e342a99306871b02dc41e937119de0e34686840f001e4a24744896b0a723b544f143a5874a129481343a58a1a02dc20783a50d36003c94483df059a36821efc0b707be08c21d2c4630a1a14240a080b7046211bc1d28825016e103c1dd845108aa021c32d86750b5615aa237c0b7046214340a483a9071a20fc23783bb08a215ec2d744399ae2024c04a86c1087235ac40646c586ee3a8a237c5cb08de32d2355c69f19da1c441118d090402155231fc2ab054218b684a835082db39147d6816d1e9918ae7408f408bff1a0c6fa84c28b5f0aec2d782b08b5b18442d4c6d920a9162e24a8fd689b3125c7a243cd89b20f3424a849920b9136682c8e49092e415a259c80f11e9122e24c84972035081e75e86aa828f24b40a3820688df02ac15d42d585aa092205bc027016d0f7e9c38db50e3e15d21e6ce4b0926393a05bc3df016e13ac27d43b183e6105a19bc5a9056102de1ef848b016e4d6c86083b1103e0e340a4846f08ca02dc8608653129a0cdc15b82b10c560d7c1e69011016e430419b82b1079a1c7c329894d056e18ac32b864d0b8210542e543cd816e0f7c34f848b0762052426c84bc866f02dc86083df0762052432b935b0d3e122c1e6843d086a087419b8416879b0a942c583cd01ad02de25987d706e209bc24583df09d602cc05b93868b3b1b1471244b38b3a122c259459d87be122c34f90270dde05242ff862d04e2097c31f85ad0b3a15ea31fc3df04be409c0a4862d11b211bc2ff850909161b8415c835f0c7e1c7c2bd46e18d3e0f7c14e8295087a10d410e84168b3b1c7c706810d18ca1674625462d8bfe0f7c813848b0d3e1bbc1ef9027028218b438f84bc8c5b0f7c70686e10c5a184436c907920ee41bc7618e5b099201146eb46e18d3e106414e823f052e10f430886d90aa234ec0de90791d864034812907b1bfe3d94376831505be475a2ffc3df09161a7c81386ef04e20f7c3709027074a05040a485cb04be0aac2ff83bb01ad1b8613886e08ddf448492146e18b960a8431643cd879a15ea2ffc71f21e617fa36ccc5f1bb111be41f846e8daf1c7c1dd46c59fca125c7f446aba41a0ec2348cfc5092e3f22170cfc11d360b847ec466f8b564e5231fc56d0b76404422d462d87be0e2c33983c9081618061c586731eb917fe2d5874f21664e522face211c46124c70f45ef807600e473145b99c62124c71945ad85724ea421a459d98ce316c25e86690bda4ecc3e8457ba33a12f22bac6d70d8a124c36a456ba09e391424c90388a3731cc29f8c8489f735548528149076113ae34f875089b345cc3ea80b289670f7c28690ed103e12921ddc98f07763a4472044a58a1a081e2328206893739148278497208511e632b845a88df34341d54407a37a2bda1fdc66922cd0fde2e59054877739d42498e3a876b026425e43af9cd241321cbc5090cb50e268b7867884cb384c770846b0bc63fd42618057000e)))) (q (q (ReplayFast.packedGroup 6 0x1f649a648418caa1964735483d8a92155241cc7fb1b3920d62e38ee890670d2c3dd4831a3fe3a3a416cfcf1fa6125c2fa44638d36118c31a482b8bbe037c59f8856904b0a5c8a5481f80b609f2406d14b02264b023fbc5211d2d1f5e7fd80368fab2b0415b8ef71969008e125812700451f4632992fe8f8f08749af429985324b023ced2c7252a0f223c5c2af055a3a123c2c5ed06951dfe22e89248eeb036406d861a8ea34bf476780de8e9f179c12e88b926c2245a39cc09722011c760178391051e4b022dbc73f0ea616da38ac6d709751c4e2868dc28df714340eb46f584ba09ac4e689168ddf4a2c49746e18c6e003a362c5ed129e0d2c3fd46b19baa498233ac53d089d190e85b84e1225518de35580b8828b43f485240ad828a02b2315c0f501da3902306d01122b9173e323868c8b6f238c0e39334848f15646e240b98172003a062c5e9069502e6013865f0b6e353422e80b907c243a43f585e7027a03141f085e70d3e423c2878149024e091c78c824c818b43a43f287b10b6e361c12580b907c2179c3e187eb0d3a0dac37f931f057a17a43cf849f018a32da2dbc027006e16dc05c83e10bce43a43f2873f0d3e14e42e790db035e04d484645cf9bfa2eba2dbc0b905b643a43f187470fca1d4c51885b70b9e2a0a300c69f2119173e01b837b0cbe290c2008df31eee1eb41db45b78172179c7d785e90c1a290a05cc0270b9e02e420c90e90fc6421c3f287530e7e197c29c86010c56156c6a6845d0c6e190c20091f1129e06bc2db4643a64e2a2231bd0e90fca1ec46c3855b0fd61ad43e18abd151617b48fd8df104a2488c310462b95762b9c1e08aaa8c0343a43f287530f6246cc01b855b1b0e0cac7648b108b9f02e401390e90fc6421c32f85cf0c0210043158a07129e282205cc027017118ae87487e50ea646cc01b91e5141902e62ef80b90bd2450205cc5df21d21f9439f834b006e46cc05c460da1d21f946c5834b146118064fd91b3141d173e4fc91b3141916e61be92568b631f943f7873f0ea61dac13d45af8306254a2d5c5f31b89167e1b885c70ee90e36345838c8b07490406d840f052e40846d788708af7196448f455380b622d2281d23d1c31122e339859e88c7032c6d440e5a4aa039222ac0f31eb110c60f1908a80c3143c030864287ef17a46c543a786361ac21d2c67f034613f445643a3908e45da050c0e901410e3e320920686e713dc99441cb8caa072c28743338d3e48aa16ac5c50ee90b2e1a883c7043a0582006c365001909be07f831084cb40a481684971c71080e34d8dfc82931a7c6fe41418ef24784165405f824e017667f8264804f01741c58027052e452c33983c903fa3a7c980805f016e346421881411ea613f40d18d690aae0ccc29b860109ce16ac9739287093e12dc345868911220cb48a4824b029230cc61f8ed3187905260a4820304de15e43d787950bb20b147698afe84df29ec64e8af308de27ac10583491f31080e57e8ca513ea2a141a48e2882932ffc6058ed31811050602e8d19016e009c339838b052e0f248a581fd24824c04735860109ce195434586890406143a039ce37091616e2013c02707ee050403983a7029219fc9c34149828209bc02e930107ee177c05b869b0746080c261407380ba050487683f70d120e3c039845d08c609bc980805f0bbe02dc69683ad07460aac1d588570bd236a424f861b204245241e384310292249422a8c64829330cc7778a7a8283017498083f70bbe0e2c448817d028205243448685074a192428182d506e60a4c2a98ed5034634322a9c5df071a177c6e8861b10ae036c92d43738bbe0ac41b9919f10ae211c26142d5851e0b52281c50d0a050fde231805f276a18441fb441582ba3bec1e543a5871632dc0a083a72582105414783a480e743b434580728a1705bc7b444fb803e02ca1a3c29f068e4292250c0c321490e3e150838e88df154c64d4455994231f43c58e8e87cb27244dc83ef134d017e02f930100b90f3e2618055016612ec065903680bf118c02f425f807a42f202fc05f04bd0d1e18283c884bf097c02e8d190bbe0d1c0a4850d074648a21a3c05d1a32097c2ef83ad1b2e1a6c05b889100e60eac1018da90c3645241a38ff085ab468c16a43a5829205041d243ad86e609021d1c0b301f609021c7c29d1e850cf619e83f0871b1a2431a82a519d5097e02f805d079e02dc12f824b1a32197c33b838d0fd61f8c66886b5210e0e3a12fc3cf04be092c02e8d19016e0e2c33f83ad0cba19dc3f287eb0fc61f0c35a9087071a0e8c1c7c3e5071e2ff453c890713d10f9653a8bf913ca170c63643cf80ba05f434588911a32172c286850309f60aea1d2c6850d160e942b880350cb6142c26043ad89fa3d4c1d691111acd0eb60d18f531a0a435c45e43a588ca18dc3af43a398622f3c5638c2d272230ba1d0cbf9242632521c7d27d0be647bc55b438d8cee35443f287ef0f621dac6838c9f18022bd49858c34852347f465c42718ab2166a123d2ab146509066e88830847b384478684991f6d08c686491ee8407160c42b84bf01f248aa0ccc9f50bda27da0a3ca0b0a722baa066c3291dd902ae531847b14e901ce26085aa80bb02ac0cc8073019a11b491e805d028e1a146cb8675048e20fc32d83ad047a15c2066c2711f52195c1d640ab80e6) (q (ReplayFast.packedGroup 6 0x10e47d6848f20aa002c6e186d882db03b40a3803d042e01b40e282b90bc605b4730406d831e11ac026806c838b197c12582730b0a08dc093863f0cee0fb43f2873f073e432c01b418f8562178c67c816d88563bca0a3c03d1bce00f44008217038a051a076c03d01da0a9c14f929881db00f434f80ed07c604a2076c03d052e0acc400823f056e0a4c018848d05964a6414e80ed05a2135a076ce4500ca3ffc20c83b30f8e405c27388ff01da0c547a68f8b03c610c40c7917302d90b2e14b85c9054a0a843e384e719f211ac97883bb07da1b6420842b3852e00f41598ccf03890ace01e880105660dc40a342b3807a0acc16582d18bba3d0c67b42cb9002051a15bc03d1c260a8470b42b3900217240a3418fa02e1bb4444868f1d69053632f85f31a89018e74c897c80b7192c420403d8596102c01e829700b6018c1b782af214a0074010816126564702031c05b059600f4339871d0d3e018c68082f309c60a5c205814d22961efc388883507260214414814b2479053634f8711009a3404339871d052e10641d98d3102c2139c305801d0206047c852827d0aaa491c287851d0a6e117424f814d05c2214c6d18e8b0ef21c648ad818f0e6a0b1474687cd1f3d05365048a031b6e281a02dc2cb007a19cc34f8063052e102c02d82c1029a4cac2aa82a389ca1aba0a6c03d00c60b2c205805b0596102c0b0801d007a0a5c34f80631a0210945b48cb5023e0b04698883d09ce0efc27183ed0916143c21581d109721554305853d21fe0534543405b8d3e3404339871d052e3ba402d82b080c700f414b82cb08160894151920d214a201c00e806285470b2c214803d0ce61c7414b82b10546109c30042a38852089492c840b00b709f469c801d00b6018e0b08844807b0b2c205869f0766018c68082a3009a00f41b782a9055e42947d68eb5003e007402782f302c23c4c6e384ab1e9900f6151803d0d3e3404343843d075201342e592591fda0acc80b80cb0872244c2479055209e3ffc44493490c3e101c3d642a3807a102c1d982a306e20b042e584c51fda0adc7228fad00d24a440758fff011e1de418e922723be07740ed8f4d1a623e2a151c68705720ea42e5403d8d3e340420484191a6608fc01e804d05460a9c14f868705a245a425942d19d6a3eb47ff84d7202e3d347e5831500ce0774353403d9a660b4420c82a5053a3eb47228f4d02da3f2c075803d03ba347a168c69f1a0208fc699828f07da1a1c16883a9848212ca168c5cb057605b41258f6111120ea2031c2cb044a10a40319259084e4cb42e5406385960894168804d1d7a429402982a70042123469984290aa2405c7e58eb505c6018a168c2cb1a660f0c1de8427085215449c593870b960aec829849b1e9a410c1258513166e310c8d68c4a85971a7c3ef8ced05960d441b8884905a10d567f284d51fd50b461a8835f06e21a7c21b87df19f6172c7d684d705a235541518d850fa90b46817835f08320ecc21783c7056e3fb469882d11f160d547ff44d7898a123c30c904309ae4152217c1df0ad50b2e67d821d0aa210bc1658673052e461c375442fa41a429438d801d0ded0b2e10e869f0fbe0b2c1b882c1085e172c262902f20a607b42b583c7056e2da40b0456b9c8a019482780ef047e0a747ff8fcb011e0c7c79c803d241642f47b5904324c615aa165c21d0d3e1f7c6768cfb08323d2443882cb109d21c62e5902f202e496415d9053209e391418c80ed047e015c0f684cb00ca3ffc444808f223d20d685288071ded0c3667292870619152629e85488aa719cc89143cb87920f2c15281130aa6052a400c5e504da441c94a8fd480e732ec03944b389663fc237bcd3b257a143a30bcd1b1272123422985308baf200480045119272498c25d41c58d3e0f8c43c8cec828f085c2f1846b23b24be402e93b50c220b5c284814714be2a145408a4714d220d450541478c224ed40a38b4f15c631f463c8bed058a15841be8d79232206ac7ce41478a724ed430892f910e2051c0a48d67093e46440e2851118c22be46028ca1058a401c2eb84932009144630b847b16862f94632837d058a45fc28886f6838b3ee40db81ab1d7e3e4488a81c48c2f185c57e915f0f75051e64781471916314c41a8bf690f34ed46dd812890e3319c57f8c7f1946302c652883588f621c230bcae315b62be400a8afc8b7b1a7478244e3852e171c33983710b3e20d492c871d010a09f2233c66922f64d748b3405780ae45e216ac5c50ace119c8e042178b8a159c8e4829725c6138c10b835f0c2d085e14b85670ce617148e485bd1c2a4b8c27182d5225e11242c382171e9121c6162900890df16040e5480d8ce6203242acb3f097921460188b308877024c00d80970056025421d887904fa363477c8ed71d160f4c2148efc909f20ac42b852d20d506263a1873d08ea486417581892669212e00c90d702c11a1e343868b08791526936869685971a7c3ef8cfb004e044406f82c105263d24165802f003a02cc13e8b9f098504462a484af02211a662e38df886670894199414d88160fb414b86730d3e0cfc21482c10aaa14f427085c10cae1a642f68c7d029a323a424c2970ce61a7c67d86eb1b0a3bcc940816101b6087486984370b821a2c590875b2356143a202c403080a4d42423c3e30816418a3ecc5591cbe) (ReplayFast.packedGroup 6 0x2fa1f7c3ef0815182e1be83f30cce17f42b08d5f1aee1fec3a987db207e13d494d45e5a0a24114249903a8b7b156c7da863d1aed0cbe2c4832f0c19162674286251b55160e1f9840a8b0344949b543cb896e14da092ce0b2292249c1f8812486231cec85d8dc8801b09b494c800d0bca42e401389a9062209040068129030e0f2c2c0847b182e2d0c5f2927113a9160697483111d9626a42f2858125f2160c9da90448b074ba4765858104da16121e5cbed169e308493889da86233b2c324865704da1a8c97489a9001a179470986e70277009c33e87e3210e003c093865f0276009c34a83ed079504ee09d85fd0bda1f5c6cc8c02827700dc6cc9358801b179432886470c9e194c34289a925d209b42c486110b7a003404384b702760c42006c6530c8e0034920840f0b064932300c7030309148e0078c3d178a0fbc604443da046440a120c2411809102e205812711c61cf439f92190eca1ccc657440b81620fa468581d5040a4ef21dcc8e309524972120c63f048230e41ca843d067e0ee481982bd081636ac57c82c519410ee621e8395048230e429183b915f2499c1a48c97199e328a1dcc3b90879148e1ca840a887b0e541208c3907e610745b887650e7e1d4c4718caf024e0af4125840b0336499c7098c968817090461c83f316ce2a0429a89f084870fcc05882430eca1cfc3a988e3207a4cd2121d01d250a081419f80bf1d0a05ec86a4241980a102c12085e507c2090c3538a8084870904667840b048217949da86111b624602120cc97048232842ad824317820e0c9da866b08021a543fd87530f861f6c93084f5093e148c645932f0a6d090620585e106d61a741f0908d0ca2090441a810e8817009c5b3840b15022be41218bc1194230144f88d930e7a48648f2440b8c7e2be4205873d24322be4650860b1809102e30c8c97048644e45e042cb8cd610f2121c68f1a322d9c165869f044632841218d0115f1090e3478c0511c6090c30542cb824e1a3c1f1822303a205ec975911916ce3014058860115f2102c65086190596325a347c0270d1d1a9e29c814919151a3e3478b668c5b4a5488c935b04724a44963862c8d1f2a041ca89510a72322c33f800a8c7f009c5b346198c3202dc5b3461987c6328460282c50bc60524645860b0eae1d643d2880325e6328c9da8cf10a3e345a305c37d058a42041ea460196ce3f3419f822307c6075c685809b15f2328460282c519963a1a2f7c6690bda46ea2dec58d0d06196a2d3d2890dc23c522c2cd130c2115ae013803689af110c69e9221013d12ce2f0907483a7007c0e94497a0a2391c24b9044851b0a3419d44ab852200da250c4ab14ba319c2598c15016e12842598c15016e2d0463390e90fca1cfc2b5824b09ad15ae2598c15016e2d046338be309c73e546cc44b398ce43a43f2873f004e2d0425984d7a4ba2f8a259c41918ce43a43f7876b095629741258be31e424a1415e82dd03362b62255c4ab096631642358c670a72314468281271b322f8a259cc6721d21f943f1865f18c6156c6a6845d264e2f8a255c0271681128662c8b4123662b64250824b24fe2f8a250c0b10bce066c15e8fc71e41122e6a98c60886f10dc091c123094230341b8848b0b7a310a091c123188a31242f98eeb189643a42558c4688fb0b1423e88e2894312845ec44ab8ac21f943f587e30f861e8c8438dad0b321a4c28f8d488943048c775848b18860df41f984a11bee1a5412587fb10061d4c3b5827b251a4a1452b82bd067e0b7456885e520e912860918c450bfa311a245c90d1222048c6228eeb17b2122c62583f30f4240ac8d9841121fe1acc07881e1064217cc88d448b97b20df40918eeb188a24444868c0d189619e493f91b30fca1fac1258ad10ea61ad41f084051892458c9aa86fe880b3e9c2f98621082210146a340d39d52034a21bc027166d048e21b8c4909420b6c09185e912222434625865f1a8e10442278679063207b43f586b50c4212ac9a844378942122c62181230bd2311c625865f086e104433c824b0fca1f0c8dc82bd0dfe3034255c3f317b112865688027166e122c62191b31895122e16a8c4b1722009c09791c5166d10f68f284011efd048e0138b371896048c21b8c43239243c45c84437a122311a091cc4b188e009c59b824b025e310c1298ad10cbe43a43f287eb1a9a1f0c22e85e7086e171c62485ed027a048c9304437989604bc621845d0dc20a5c0b885ba8863006c250427b8ed61d143ac827a885f305c1f98be4884f04147b744258bde01fa203ca4714d2096452a43af98c217f46324317862e3d1a1b7d1ad19b50c7637085df063a19541b784c107532264287436f88ba1b8418e85571d710c762e3831d08ca470218ec5c7130a171c2ef8ce3063a05143b7431d99c6171c14b92e30bbe130445684511b690bce11c802704f90b864189000818b1a6c2ef80c50c690b4634f81288597094c1be855b02f6422474391970ea90ade4be82c513710ace14e92490e510a7e2d38d58853b131c3de423789264e82009d18522a2144c26a80131aad071601f807f1d3a03ac7cb418f8aa24d1c299416d90a212320a3ceaf1bd2125c75940ed80ca01ac71e40318062052c414894a80ef0ebc721406da47201da005c03d1bce00f40a380ed042e01b40e2816d009a355475e8eb50196))) (q (ReplayFast.packedGroup 6 0x3a6c78e86cf0da61c343b08def1fde0a3436e8fe081cb000c0508f93053e02ec7f480e1048a389407f80f71fba3a6c0458cb31fca01ac26482f50272143477f81cf0082039404e86c908aa1e0c7f0831b06763fba09cc0a11f26091471280f71d360bd407f8003017612243e58f3502722582244cfdd1f263f841a8933285eb06cc353429f83be07747f087cb1e6904660d98118848b02847c984891e6a077403a823b00ca000c7f480e119663f9426482f501f63f7414f920b1f1a3f6412284e7012202347f38f7902422312273c00300ea02847c98cb31fca0bd407d8fdd00ca122479a81dd1fd21324070823b053e482c7c68fd909ce394c7f044e780ea02847c98cb31fca0bd407d8fdd1fd2132411d80650be21af4242448980060474956423b8142000c32b864d018e35bc00c93aa8143031c06480cb0eee3a6c07e8e25018620647ee800301420b6c17182df1f823f6411d82d2890f147424340e58006193432c80c905b60b7c07244878e523f9a072c0e51fb11216712829f81764b9209cc15f01fa04e47c9415f9c4a05ac353413982d21a9a08cc1391dfd00169c68f788007057c2428e9b02323f9400180fd1f263fa426480bb01c2031c923851d09da1e3c8ad8cdf24020a7c73f8dd3000a3f9c77f852f02724ac47bc8edd0315057e2428e9b02323f947128fe9099202ec070815f125d0bd674d8e251fd2132417a429f81c2031c6e9809f1cfe0a7a242c003017603dc07c8e251f2610e49728fe902323f9426480bb01c21af4363876109de4544001811901ee03e421c84331fc63e4c07d8fdd1c4a3fa47f284c900d602ec30e861f1fde11547f084890b224c0c25b8fe688ab0fb420d85f106a223ca219c0fb1fba03dc7128fe91fca132405d80e10196032401f843300fe1644363876108aa187430f86151fdd11567f484c90176038427944399f261bdc71241199ade032c0018fed0cde346a050c0bb0dde1eca001cfeb00063f940508e9b02323e4c0c2c0fd0e110466045806b1fd2132c05d80e1030a04647f484cb0872389407f8fdd062a3f64399878f24023d443128fc088733fa426582f58176038486c8075040a02ec063920b0dd908e62868fe282333fbc08c8fdd01fe38940808f9300d602ec7f4823908721ee43c8860905e910e608c8fdd02023e4c07f8e251fd2132c05d80e10bee436417ac0bb018e475490584851016139c79a42399f26022c7f484cb017603840c2c4e903090466045806b1fd2132c05d80e10636187c6f784550f1e1e347c992010f061c0c3fa80fd03d63f847bc8e251e6a00e437540a180063f940358feb01763fa407d80f91fba3e4c0508fe7012204647f7831b0c3e115208cc0f71c4a3fa47f580bb047204647f1423989963e0208ccfe7012203e47c981e101f63f7407b8e2500d63fa405d82391fb20c543e0811908a908e602c8fe701f603dc7128fe90472097c17a848705e5097e712825f1f8108e67f484cb0176038435e86c722a21d8498184f30233164430e843881430284363876101763fa42658730814303dc71280a11fd1000e7f48feb0996000c3578fe702323a6c07b8e250e661e4490580a1896e028208ccfeb1fd2132c08c86d30ec21cca08ccfeb00061abc7f384510186169471280ff01fa3f747c983151fb2430c7a88dd31f823bfc08c823925411d16905892e8d5f3fa426580bb018e1ccc3c8878f2416337c90087451fba03ec08080ff1d363e4c7128dd30d5e202a3a2cfe906320c6c7f087451d361eb43bc8fe28f5b1ca478e851d0a5206946698f788ef3032c3ad474581ee38947f68fef1fd216cc050cf291fc5000e7f48feb0996028474d80f701f21ccc71280651f263fa426580bb01c21e3400187f527561cd66988f788e6702ec7f4873181c213b2001c0650f221e3490584e9000601fa050cfe91fd6132c05d80a11f2603f49e08e248e1338942d2c0391fd2132c05d8dd68143022c7f48feb099602ec06485a509d201940008e2501fe3f7438f8fe701420b6c17182df1f8233047ec45a581763fa40708184853f3bfc09c8fe681773fb405d829f0176032c7f785a50eb63f8a2d2cfe9099a038424c8e2501fe03dc7ee8e9b0c3e494439940bb9fd203842ce8fe501fe03dc07e806b0992124c7ee8e9b1f263f8c7f6808b0e66480405d8fef06364a740ed81dd08973de410fcd311e6902ee07f8fdd00d63fa426480fd1f2603dc74d808b0e661b242f88fe10da61d84070821f1fd602ec7f387090c3a42a205dc0ff1fba03f47c980f71d36022c2f88fe11ade112c2d28fd901761cc210fc0ff1fba03dc74d8fe901fa3e4c39986d30ec2132407081e109e2187410f45a59ca63c942d28dd08177010c0458fe901960c5405d84e91ef23fac29793248e673d44398c2ad1f81087e07b8e9b011603f47c980ff1fba3fa4264806b01c2032c0648d6f055a3f040218f5105c61b2410f85f1062a3f847ec86151ca6141c2d24139834a06a47bc811502711bde9d5816f25623bfa376c80b2756139e0b784e68dd7046c04f81a51ac51abe9d584e789ce3bfa353c50d1dfd1a3e7c98e25275605bc3988efe8c7f02c476940cd8e2e033230cc2c50bda0f546bb87590c76200c4a7460d85ca363c39741d583aa0af483440bf91c61cf490c837d07d2066c74282bd067e0f6c7f9817b040a) (q (ReplayFast.packedGroup 6 0x3bfc00184b71d361c7c7f28fe9008603a40d981ad1f263de438d8e250b3a109435e80451e6a004c040c5511fd5011608d8d3a808701140218001100d011671280191dfe3fa40748041000632c2021cfe900323bfc02080031fc63c7436686e5026e006477f8105020e112a01cc513043d008674e8b850539006611c8fe9003200049848e250042131c051401980024c247128fe51fd2167426480ef09da00643c8402180063e8c74e40199c4a000c4994005804e002c0b240039fd2008400280031f2600046b780810086389402280010042000c7c98081044e00e405a80bd0d3e10646b78005008600647f282db100a0c0c1808fdd1a6a097a040c005009a00647f280031f2607c479a81f51fd6144c2ce84368073008400280031f2600046b7821d0086389401c8045a2e645e477f801d02d6058479a40399ade00040018f93000a008410e80431c4a03bc34f841900323f94264806b060620147e082f9060200e2021c6f9247500e67ee937b1fb1008600280031f26072477f80211c4a00ec00c859d26423f92010c04d00090066002804d000a000c7c98e250032008477f871f0b6a45ca010ce2500323f8c0018f9302d63cd40f88d311ef21c7c3658fe709c23fac29482b28033000c7c98d6f0a1a3bfc0b58f3503e203fc0b2805b24c600262d08fec800b00147f180091e6a057c00280391fc500260028fe3004200e471280090b3a000c7c980191d3500e6001871b1f2500660f88161005200649e0400980063e4c3fc8eff1d3634c47bc81ad03e2058408180051fc632cc38f8feb00123f9a010c0051fc6000c7c9871b000a3f8c15c8e2500423a6c0018f931ade143477f816b1e6a00e47f284c9278100e622480ff0a0e00e2010c0031f2600046b79259100e38942ce84490a0e143477f816b1e6a03fc01c40059d3603a40008005092612647f28e251fda0ab485282af1f8200847ee82e31ea212443688fef231e0c6c1a940059d3611740028043076a389402280031f2600646eb4043800a38947ee8e9b0e8a1b343c887b31ea237bc16d82df1f823fbc50e8fd88073168424640059d36001401080511f8200e47f6403f9a763cd201cc045055e3f747a886cd0da61dcc3b08def1fde12441048fe4803313342658fef10b23faa001c0031e6a05a400c8efe800734c40018e25003200c6018811f0002201c28740319dfe00047bc81a71aaa01347e08e9b1fda0abc7ee87e901823f8200cc0031c4a013c002c0012149000e102807502de4eac77f8113000600140b18161101a036c247400582de3bfc03a850d1fc635fc7f2803f01d6001435f8080800b1dc4104400380ea081421c8feb02de3bfc9d580eb1ade193432b80031d3600e402183bf072214347f180a1014e3f941aa80190e6a3fac0f080eb0352001200cc0d9003100167f080391fd60194018809d1fb2451c002409d81160b4c3c482db1fde0274193929e814f34c47bc81a909ae028e38f8fe6814314347f184991fd1010e03a820502de3bfc9b893aa806308e42208d110901000e03a8205087205bc77f93ab01d60194072937103ee3de404681fd1fc2036402a80931fd607840898391071620a40a5843f034a129428680031fb2451c1e9800517ce14a47f384511fca0d546bf86de800b14fc1e9808d031a45d49b24003a13a0b4a000c0c3018e000c32680f91f26000474d80f71c4a00140d2804302de1a3c77f838b00aa00c2021c0011d3603dc712806501f63f740508feb01f23e4c0f08fe901c6132c00180bb01c2031c97286bd0d861b1c38687611a5e08543dc8f79068a1fd2002c001014e3a6a000c0a11fd603e47c98fe9099602ec070808b09da1e3c3c6879324021c340028213013e0004021803909d23f0471282a91fba0d040514005822e3bfc07c8f9301c6031c0d281a90009045e7f480a11fd603e47c984cb0176038402081b3244a027a07cc0c70192032c3bb80f881c7028400186590a3a14cc07181a50006031c18540ff823a34ea071c0e31f26029c07cce9b014206147f540e3814e3a6c7f480a11fd6132c00180bb01c207840718fe10f963cd407c8fe301fe151c3d491a7261e1a9a07fc0a11fd6032c289875b1fc903e69128f1c81c702847f581e11fd2081400180e1018e038c108821308363f7407f80e5a75604740b040e381423fac7f484cb017603845d640a79fd202847f584cb000602ec07b80fb01f238947ee8f9300ca029c3e58fe10836084c22a8706814f03e47c980f701c23cd49d5939f0e16482c24240a1800602ec07080a11f260a7c0728fe301c6389411d81c50d861c34108924702323a6c0508f9302423de40d38eff00aa000c08b80e51fc6038c11d8433017638940e286bd0eda029c7f480c30a3a1ca47f38451107e052a090c0e51fc602ec05080e3047638940e286bd0eda029c0018fe9018e04840ce8ddd090d04660728fe301760284071823b1c4a071435e876d014e3e4c0018fe9018e06a408c8f791fce04840ce851d0e51038e05380a11f26000c06380f71d36038c0d4830b1ef1038e0728fe31fd203dc74d80a7000602847c9829f1e3a1b240cf81390f96038c9238f35277e3de209cc0ff014e028405d8488814f06940728fe31fd204e4712823b0eba029c74d4139834a03947f1800301423e4c14f80bb1fd2038407f80f71fba) (ReplayFast.packedGroup 6 0x43a43f287eb0fc61ec43e187a3210e00ec4c58d870ab600e44c685fd1e12357c8bd85992266370426a84470a3e3b7a01cc037007225b487487e50f62260c00787c30fc6421c01d898b1b0e156c1958991001e43a43f2803713061f0c3f19087007200ec4c5855b0b8e0c7428a8036807700ec4c691c90bd200c201dc03722f644cc29e849f0a3e33644c4403985b643a43f7876b0fc6421c32f80371306204c408898107e61e844e58e97250a253c0f086030c0a492a018c9cb130100a6534847b14bd008629f8c2280330fa405881d50335004e33083890b35002623f85630b31000e0c191f0800300047f180291c4a004c7f3800300423fa2000c001089242dc8df926300623e4c6b7801901fe383c02d8008803300042708feb005238947f480ef1fde131400c8eff0076004c7f3809100063cd40f580391fba0c6c96f4039800213847f58f3503d600a471280ef1fde036c06e806500623e4c0098fe70122006477f800300721af490591851eea109c7f083b3081900e60148e2501de006477f803b000601f2014c0311f26004c38d804d0979000601f80311f2600e40f88019000235bc69d8029023e04740028124807f00c47c9803900263f9c00c8eff000606940208e25007600fc0228f790aa23fac7f4859d03ce14a407792ee808300c47c9803903e200049ba816080733f940188f931e6a010c01c80191dfe3cd408280131fce3f9422384cf00d600c47c9809100b21ba466f92011cfe129c28e807f1fd614a47bc8081034a06fc74d8041013e039c05286a51fba0b6c11482c3239a3f62040c0311f2607bc798819c80ff00c42a88f9280b3004c7f38fe51e6a111c267803900323bfc082806b0122000c0ac8d5702ae3a841d98feb1ef23f847f682ad1f82011c02c84a70f0e1aa4116877d1fb101660008095101e004c3be8d4e80733cd47f280131fce006477f80031c4a00ec02c859d00724d0202ccf351fca00c47c980438a26020201cc77b255242d436388f1259500c60218e9b0062019401c403180fe3fa407980131fce13440f0809100323bfc0018031036a450a018c0431d3602647f1807f1fd203cc0098fe709a20784001809d1e6a01640188e6f1fde0c6c1908fdd1fb2029c41b861d034a13c491a82108063010c74d8fe5006201342ce403180263f9c223920b23aa3fa407980191dfe000c9e180312576389202cc0431d3602647f18059012601fc7f480f303c214f40098fe700323bfc00180010e161e441088215215206940d3834501663de47ee82f105fa046c80a83a31bbe14c204ec07f1fd203cc0f080191dfe000c04e8fdd014618740538fef0142469c38582808143006477f810501323f8c03f80030141029e18980431d3602647f180011ade0c9c1908fe11fb20bc425c842b06ed028e00c8eff020a02647f1807f1fd203cc0098fe709a2078400184f10f221e4c8d3870d02aa355c10a83b31fca10641fa875b08f23f8204ec0191dfe041404c8fe300fe3fa407980131fce13440f0809100060e9c7f7809d09e21e448d380a19aae39bc7f2409d80323bfc08280991fc601fc7f480f303c2000c1a28fed042a16cc3858fe5234e355a04cc0431d363fa40098fe70006008401cc04d1c4900c603f80190072144c018407f9fd6026403f8043014e167203fc00300323bfc7f580a11c4a00ec075807f0d8e1d8435e819f230a004c7f380991fca133c03580911fd2010c74d809d1e6a04140ee81550f06028c0fd82011ef23f841ff86e2813b3fac04e80431d3601640498fe9086e02647f280131fce133c223800300323bfc0508e25007603ac03f86bd22a2120c33686c70ec201ac04880011ade07fc05181db053e077c7bc8fe10236347440783c51fde11342c9803504521a84084810b0c8a4ce2051c09300263f9c267844722a2120c035809100021e0c18980df09ca3fbc2fb84ee81430004403809d9fc6004c7f380991fca133c00c8eff00063fa4079802109da38943c792011ba6029a04cc4e1216e114c00c8cb30a1d004e0098e9b01423e4c021c0191dfe06cc0214013814602847c98fe900323bfc00180bb1ef202340ed81a7017a027405a80130132000418980df04023f848a383191fba0bc427d82d2813b006477f80a11f2602ec7bc81a703b6023405a80131fd2027404c800300023aac05e831301be08047f08327228e1c5c7f740bd899201ac07991428177004c05a81fb0a5e153205acfe9013a3f8c24984c901423e4c07980191dfe000c7f580b503c2084427681a70f223de48ea80391c69004e7f4809d1fc6124c26480a11f2603cc00c8eff000613742578feb016a078410884ed034a069c3c68f790026405479a40b581461c1c05a8003013a3f8c385920b1d3a38948ea8feb01423e4c00c8e350072004c018c0311e6902d604e8fe30926028a050cfe90146000c04e8fe30142389474e86c70ec21af48a8920b01de019465480b51e6a01140f88f79011a02ec0f380808177132404e8fe3013200048ef831301be137c7f785f7046d02d601f8003013a3f8c0508e251d3a1af48c28d57010100fe00c8eff0206041401f40a18142029e0268e9a8143006477f80a11ef206b402140a1808a3cd42a88feb00323bfc082809d1fc6000c7f480a101471c7c7f240a1892613246ab85130de24aa4656409d8032))))) (q (q (q (ReplayFast.packedGroup 6 0x42920a5c2190661045629c8a6282032fa41f98c18808b1a24345868521360f8470593050202154475e814b029e13f40c78d6900760454022875b19fe054c15083c701ae169c13241538d121a2c342909b07c2053c27e818f02024c142a88d69022a382c67f803b0eb63af417d91490936054c77480d682a71a243458639093618542d4414f820232240a7414b87c21a2434586852136452465541018d121a2c342909b07c245247058101029615446b4414b8296053e34586890d0a426c1f0831082971a24345868521360f848a48e0b0eee07cc17f8093260a003429690b7009a4c9415d875f08ba052c286800f01ae061c780814f0b8e090413283e50a4604c45b093bb169d053e15d921f0b960cdc944900e82971a2434586852136382c8a48101260a14b42a88d6906224c9405480af05ee1ddc2da83f1105207cc28685070a060a3c88282488203249c9a281011f11050e01380588277009c08541398e3a09f2092c4fd07963412091cd87006d04766c3802704a600c2059c123136204743f190870fd61ad43f287c30f6202cc4db89ad137220544da855b0bda472c6c393930c4618842a18545065608b498b4123823a1fac05989b701f626d44d687a3002a399c4d940b38e9626c44dc89b5024602cc4b84123823a1f94090c3690189047e2f48ff8816746cc059411da1d226e207dc9d1016603ec08e84a1199e03ec4ea80f321d2156c3708f9b23661fac125897307d217841b48283263e17f44e7411d81f6275408e80f30ab63e6c8d991fb04963cb44b9411d81f627542b990e90bda47ec3f18411067e421c1f68fcd137647dc05d40fb93aa206c40b80fb094203e687485ed23f61fac208844f06321ad407c862081f7009c01889d521d204743f289bb06e2031407d411d92c243a42d889aa823710048f1411991c600c2004c66d0011045e1918584822719fc21e410d9dc20952085c05916d904260288346820b3cac54340ff8726105203ec07d1e8103ee3a580f2817703cc05d874b01f6041407f826d1352003434f8cf92532384c32b8649027503fe87487e50e7e04143a5839501fe042409786d90c22178c6d892e100150426125927f26260e7a07fc7eb0d6a1f9439f874b0942042407f84a3025d04163a584a10d460414084812f049643a493f87eb0d6a03fa084c74b094243a43f287eb0fc61d4c35a908701fe3cbc25086d90822272c75b840311de30440a680f92385041625083e30d3e360410b86d926d103fe5e48ab1069247bc0a685e923922f7a07dc74b123a2f9407d8a5f0bc601942358e6710de1634245926d04960aac6fb8711182d03ee250891d072a03ec471873d210e14e46298e670cfe0904005927d182d03ee09889d481ef17242ee919316ba0da43c48632817703cc05d874b094102ee07980fb173a01942f188af115603dc05d824b1f7e2e5a07dc8af115617242e284a1173a2e5c05dd0e90fd61ad42f984111f4e053405d91c281f303d4265860081ef11ac13b8b9281e72f7407c80f701e6303c1f98c5b0cbe19e493f902b0d6616c412582bd067e0b7452c84b315a503ce07d80f70d3a316c32f867924fe03cc3f2824b0ea64d8c37f40fb81ee2b4c62d80d70cbe19e493f87e504961f0c2cf8c550fba315a07bc0ff0cfe03ec5ca80f7181e02dc48a803c81ff313462d865f094219e43f19087086e49bc62b40fb8766043462d40f781ee2f7207cc027167503de62b84a10bda272c62d40f387da1f7a077c4010d8903ae2ac85f30ff61ff43ff87b10f561ad47478f3b09261882074c6911c39039e200861881cb433c01b40e381c6094c1a482eb01ca06e41cf40e58e7e1d940db8f6881c7094c397847506ea1da43a6839e8093094c2ad837d058a49747ed87a70e861cf402484750f4a486477a82e50baa176465780e7035a0c9c26981e523e9038634e92e881bf3aac0a78cdc81b32d0c09188e30cd2407a068c3f3187d03065f689b902a62dfa05ecb5914e6364c5d940bb89960c6407a86008167009c018403b89fa14cc6829183215900c64c9803b132200c4059898a816b175c94b403b8e96262c0188992807317b4858403180721b84018898d006e156c01d89911f36092c2cf403b807625b41f080370bce232201dc2db007500e601c8992806300dc4c980b5130617f401840b5932643e43f586b50fca1f0c01b855b0cc2424c12584191026204401d85fd05b6175415e86ff132210144c0403b932625b401d89830c6e43a43f287b10f8600dc2ad8d8704960cac4c8859f1302050c4c6403b8076264a059c5e31cce11ac255898c814f14e452f40a5804e2d0a051d1af1e2502862fe8036813f009c1f5409d8ad2163204cc0cf01a2186a04ad27b080d020655f83f3159d01fe2f3863e80fb4dc4901817680cb39842358ee10395016e1b88df880b3016c87487e50fc609343e1908709fa01945af80370b020162032c24d13222d3433f8a1f113e15cc05c8b230b8600f4599405ba1d21f943e187b10cbe00dc0d2805b16be1b846df855b045e2a6c59182c51d821e7c7fd8603088619cc14b87e30fca197c1678b4d09ee0de4732405ba1d21fac3d1865f006e2d045a6916700b3399c5b2405580aa04540e1814a80874e1c6da92290e3e01342ba4041858a16f201fc3f30b7900ee20c8039801e0ecc01b89830cbe) (q (ReplayFast.packedGroup 6 0x53a024c96b010a02344e4869f13ea009c018882f024e01744f580b3009225f41f085e7211e42346fe937f13c6053c2d740858166009c018837d011a272434f80e307c2423c089812713ea02144f5824b11bd044e05989f5010a27ac2ad824b004e0e7401840e3810a27ac4fa824b004e00c44be80e3073e1d0c3cb811c81c7009c042897d13d627d4018882f0166012603680488123012405940858496024407187430e7a11d490c80b3010a009c018837d13ea02344e4897d056e0b9474392cf05d20cfc1f681ad1f9a25aa071c24b004e038c01840918496009c0188ffd011a272440080b312fa1f144fa874b13ee4e4404840e3a4ba02ca063c5e11d564574976862e811b023406383e9004e00c412180b2811b02344fb80e30e9627aa071c97d004e00c412989f5257e02ca046c9f5004e00c4071808d12fa018c1a4860d0165023607189eb13ea02344f1853900fe25aa071c08d13c6038c35192b881c725f430e89f5011a278c4ed8199046217ba063c08d259102660938018811f49846ba869280ab36e42a780551ad102360598027006202344be808f013227dc6678063257e27d204cc97d07e6009c018837d0c3227d2047c08d12fa009c018896b04f6200c04789f701c649f44f580919cce0902047c96b011a0fcc013803106fa1d2c0318740811b02341b48027006227d43058699048102361f98027006227dc046896b04f6200c93e8241135227ac2f389db0cd21b144fa408d87e6009c2058030807711ac2f1858f1a6e019401d83ce81171a2c25c86fa81130fac67b4085824e0432036c08900da02148058cbc810b01b4042808d011e022a044c06d010a02340478089011743a43f287531a062382044c06d2016059c03680850832022487487e50ea60262044c06d0112209c045863b0c8219e43f287530a560214047928d11b5022e048808f0bb10226048808f0bb50216042867d00d90216089808501121f9401387c30ea605ac65e80c6811302246f388e48113009c3f287531e5e1d2c0854085822602243f2806d0c6e1d4c04288bb11b6023404783dc810b022c042913c81171f943e18091011e33c403686370fca1cfc396808b011e230449d8873004e00dc86d84a905d1022603687e50f8605b465e8089236615aa044c1130fca1d4c0b6816f0fca05b43d880890f8632f43a980c782ee00da044c08501120234048808b26fa0e2c9ad911904c6092c6838579104e155c339865b02fa3e1c75881c30af50216063808482fb19cc9418457006905be2b9808d0116023c4328f2f10be4df49ad911905e63a947be8dcb038644520b6c0270fca05b40b780370fca1d4c0bbcf2f11c105be3e1806d011e219c66a8895104d05b63a9802702d73d2c445416780da02440478f8f21d1044e089806d0cf2198c47b41138fca1d4c0138112828f439c942411390fe3cbc46740c9a032043204cc08d011e2394681890480db01b4048808f121202644ac89290cd225547dd83f311d502663a5894512aa32f43e487590131031e048808b011e19fc69280b119ae33848388112810b3dc4692406d818e21dc4aa8085128a059c04680910116023c05b88a311d63a1c3ab84750f4a01b417482790bb1031e0b380c910b60f840a48539126902160b38955197a1f243ac808510ee051c4754085818e02120b3c9550d3e1a0c3458027114642340948877018e25120a3c3e101921a7c046808b011e3cbc1ec83db11460fb41c188cd029205f488c81a1086a44841768e788193255401388a30192251465e87c90eb23cbc47540c98d4621dc4aa808b011e009c45180c90e560b9c07ec33f0e21032606389450e962564048808f0f2a33c2063c08b011e331a04cc02711d63cbc4514085804e228a036c08b011e3bd4235894480a3009c594401f9b7e00da002c01f000a043c6cb800a800b026402885c901ae35ec00f806d010a043c2e3837108321874112821d000a031c2a8862b041e3c3c71684cb02da0eec40e8147011603241898357231e373426c8e0081930dc44154005821e0012063cf071e7a05ac7174099803e043c34e8386810b043c04c80850b8e17241b8869d22c6181c1f181d3103e0ac414d833902c9026608783710d3a02647a490970016006e00d8a248133043c042c5df085901b600f810f00a2171c2e483710d3a339c680835107c601b40e99399103e0ac49d483c3077a0e5a036c10f0d8207f403683c5109501b60fe8167005e00746998f02803f01441b8801f00da0d44042910d100d0216026922880db013407e88072451007e02685c706e201b40298855055a01345b183710b8e01b400f82d7010a10c41538099018e102446940c786a20cf41e3409986e2171c0368053009a189c261406d8862429406380cb01fa0d44810888280a301b40b78de7270202642cf80510ce604e204cc06d06e21a74064863123120262064c06d06e21a7430780c882df01b41b8869d05723ba414a80c98c72026634383b11e9101b69c0837100da0aec30982b9051e032400d809926ae09f2064c06d0c26043c005406d86e201b46aa80c901964a9a036c04d270201b41b88419202e3ad47ff834f0e6e48047a88fca80db08fc03641658bbe18d20b1c0bb1685057e6aa810e82b30d941584157905a17d424c858a82ab172c2d641538732042a0a7c04d04de) (ReplayFast.packedGroup 6 0x323a05ec0bd19222bac539802716b22fdc3a58c8504a649743a1873d08ea486407140bd95d6187449b802716b2004464785ed017a085c5fb8e07190902f630e86111b62002a008c00902aa05840c08c85004e00441f08c8f0bce04f43a180bd009100460aa816103023214575802716b2094c5d9866b06f629cc5fb840126a63aa478f921b0e92118422f81b1035e05fc1db80110f6d06060aa8161004e2ecc02480bd0e7a421c733824104d22fda0b0c0b9004e058450b817789b628aa0b0c65f004e05845848b7525ba26720b0c0b9004e136c5a28b1b23e600c205cc0b9004e06045a8415582c2055464880b9190505560aa817702c202e40c0cbab14d63c6409889dc82ef009c0b7c0050091058e9048c8e82c305843a58c9082c305543a584db176105560138b5716b202e40a5c74b16a104e632f84111b3249fc35985fb008e0b743f841139f862ff207dcc0b0bda302207bc5fd24bd03ce64985ed19290366013800a8177049c08940a58692389a025c0f5030100260048027017603cc370867d0fca1ec406c8123006e36fc025867d0fca1ec43f190870fd61ad43e184370296029425040d9801202ec07986e10cfa1fbc3b587e3210e1fac35a87e50f861cfc3d891ad0496095c06c8139086e03ec0b78155094203dc0a5cdbf0bda3b342f786b08273002405d80f30cbe46cc33e87e50f621f8c56b8dbf0ab6117499381b481ef037c60940d98cbe19f43f287b10fc6036409c80f714b504e606c865f0cfa1f943d887e30a72313c07bcdbf0ab611749938bda81b346cc21b80f7024e036499f8ab081ef13f432f867d0fca1ec495b850f14b6117407d838f0aed036637085e70cfe1b9c07d816f02ed02ee00480d90ae6136c05d40d98e961284013888100da00da06bc09911c502960b780fa801302940048be4815b33e4235827304c22734897400986fa035c52f8009015a305c25083f308162b6c30c8c6481af2f940568c17085e14d402440ad97ca02dc0568a5f0a72314c21b80d70ae603ec2fc816281af02b452f853918a613f405b8b4317ca002425080d915b603cc129857d0f8a035a06ccbe50012128463280b716861a7c0568a5f0bda1f7c1f680fb0262036206bd0cf18c902b605b8b4317ca088c34f800918ca02b46808ada815b0df425080a7a1021862004c74b17ca009c5a180ad15b6002462980d7182e10bc20580a681af02b456d83e106d603ec34d80f318ca009c5a180ad15b617845f281650bd2162452f931f02621d0c47140ad804e052c06b83b301ee1a745a182db0012314c07982530a72297c11183e30bbe02b49c385cf0666429409c85948297009c5a18be5182e052c079825303a5052e06b83b3004e03de2b9816281af1d2c06b4009814a002456d814b01e6094c5f2925d0e7a48641be80f702c2305c0e9d2bf18c905860048adb123a088c27e93891d9e31941b183ed259d052e66780f78e960e54004867f01ee1a6c77140f781ae0e5433f891d007900261b480f701ae00240a5869b17ca009c5a18c651bf205942e382410eea044481087df0c16305a0a5c02716862f942f083e90162090c60b869d06d6455c3e885cf1b56052c0b0929507a1002621b908517ca03dc06b802716860df40798c650b8e090433383af12420da412882570a0a040c1d985e112323b3c0628ff90f76186c1388009062603e20e4cab717fa0d245e741c58442155426f8f5f097d070e07881a6837f2ffc1298b248373178c67c8e1308d60f3a0dbc131188106765bb8d93147d02160428058829b0cd4887861a802717cc2ac83b30cfa004c7d3814d22d610443f583170f461ad49138f3b2386132407a819c813b11a404e40578bc600dc34f91cb0a7a44ac2aa805708d6130a016c567042e171401691c0836b2ac40138be501e646cc58b40f983361082036c06d01f106b603683a6835301b436d41a780da453a0cfc06d1c0506760368d64833701b4352419980da1a820c7c06d0469063603686a8830b01b488e417d8d8201220bbc5e7094243a43f287ef0f0a2f8452d827b182505560b784a1236615cc0aa8297000201a40be827502ed05f603680f915ad05de2f38fd482df05dc0be816f004e43a43f287c3006e156c2e38ed9063a14520b7c17d02de05dc12985c71db243a43f287c315ae0c74430417da1d21f8c84387e50f86009c0be8037167a45ec899853d093e336421b853f167105f687487e502de094c01385df030a00140be418595ae2b542fe834a82fb177c1b48ff9018a17a45f089cb182505de125816f804e21343d8873f0246361c92e8be082db3fc4407816482d711b44044167819642842ff4153a032341208ecb5702332ba48d98c8280bf19e43f2873f00be0e7a089c01921ce3372071cc8f058a3a1c0d882e88123114422c85c0811b14e454240858b72054a031c66b1f0501260368085011a27244fa8027006220bc024836d12fa038c4f5809100c5038e04689c9010a01241f1869f0252193c67c4063804e00c404689c9010a01241b6897d13ea018c1cf80b3056e1d0c39e837d08ea4864172870f07a90126059896b010a27d4013803101c625f415b80490e861cf423a87a5243247747438241036204bc77a89ea80930124013811881c7179c04689c907c201244b580850d3e42346fe8f7113c6060c67483591236))) (q (ReplayFast.packedGroup 6 0xe007805f000601c431b90e900f61f8c3cc80110a72022c5318b6b12c9022e02f800300e218dc87487e500f63c6409380110fc61e643a983e3044607440bd91f117d22dac059407b8c6e2a9c99d83e304462edc05c8b7680e318dc02f90e90fca1cfc87b81270c6e017c87487e50e7e19fc682808b00f601c42008ed080e319fc682808b21d21f9431b805f017605ec038408ba302088c04540bb8e7e1d4c99a807b833a02ca038c4fd19e5000e8a283e100be01c42f38149002201ec8748f190fca04c43a98003016501ee02f807107c2179c0a480110dce3dc431b8b77030634aa038c637145a29dc1bd90e90fca1f8c84387530cbe0f842f38149147e00446c58f73080237cc2e6852680bf02dc02f863716be1a7c03883e304463c5c01b4071816e18dc58586650cee1f8c50c853900220f0458e405f816e18dc02f8b0b152a00dc87487e50ea6479458e405f816e1a7431b8b0b06d605941fb8b1c805b03ac80040238bda00da008c05f004600448d9802d004e2c6a016c05f00460044016867d0fca1ec46df845d0f8601c41c28e54802301c40088ccf004600b403d82c500be02ec611802720562d4203dc0710022333c5f74023802201ec05f80230d462fba011c01100f6017c33e87e50e7e01c401180bf004e052c03840bf802201ec016825b00bd01ee55a80bb158a017c3d0867d0fde1dac94280f110d21f8c8438e9703c201c430e89cb063600b43018184805b02fc03d805f005a15aa05fc071199e004203dc0bb004e309c00883e917e6090c01b4023a4ba008c4714071802201ec35180bf00f6017c33e87e50f861ec40088027006e04640388b50817f004403d805f0cfa1f943e187b10cbe02fc646822f190502fe02f80bb002201ec33e87ef0ed61f9439f87b1017e2f340718c81235a092c06f40e380be19f4008807b0fc6421c8fd91cb067e14f415f40bf80be004405f807a81ab1d4c39f8099a4ba238c125809880f7038c08e807b01aa2b9c02f867d0fca1ec45728dbf08ba156c39f87e321d62ad432f932881ab017c05d91b318464d3c640407b80f6038c02f867d0fca1cfc08e925d17e647ec02f867d0fca1cfc08e925d072a038c55a834901a901ee03d8010823b038c02f80bb004e2cac01b934f152504660918b5081c7038c0138b5681c7017c1ca811d002201ec02f867d0fca1cfc92e8bf481c30fcc09c902a81ab02ec595925d179902fe8748d9924fe1f94093824b0ea6006205dc05f01aa004205cd0e90fca1d4c6cc81c71d0d01ee125819480bf004403d8c9100be333c642405f97ee004405d8bb3017e30ac05c8aeb07de017a05cc0b917ed02fe5fb80bb176610041c1807b1922177c008869d2132323c2ad80bf15d647943aa80b7241e2d6205fc69d0bbe0f8c34680b116c60dac8ac8589059a0ab498e40bb80f632442ef801101760f8c34e868d017e2bac058836b22b21f7a05fc011017601ec64883e3191e1a742ef868d17ee0b147038b590c5a360a05dcbf718560fcc00880bb15d6102c02f40bb80be2fdc6158253257e323a03dc07b190a11ac008807b190a24dc0e58bf7002201ec64286a315d6323c16285e30b1a48e41258587004e02ec00883e300f6321415685d105a102ee5ac8c2b06922dc203dc01100f62fdc57580b9804e2d641be816280f701fc647405f804e2d62018c0bb017d004602f80490cfa1fbc008805f006226fc4b1827b016500c6013805f006101e61f683c880bf002402f801100f230ac10580b9026238fc5fb407980be02e4098865f01c2038c1058ff70fce412433d86b925ba481c18c87e50fc61fb41bf83810e0a1e6435b939d02f205cc1a1807900f607a40dd81910dfa45d48d3818d031e056c23985431d75038e32f801118461d2c6148ff7049604bc23585e3184a0a4461340e18cbe017c05c8131002219f487a87e50fda1ec4382873f1d5216fc35b812d1c0a095c05e820b179902f69ce817902e602f42bf818c817b1b3437e87b30376078c0c840b9804e2c6c013805f00222cac4838b5880bf02e4539865f004e19ec3f287b11086285c02f82d514d646b42bf825104ae28f487a853b0256066205cca6114e629b402f83b308f6197c33d87eb0f461f9439f8027142e02e4535824710d60c9411982850d5a1c6205cc74b14e20054537405f804e285c0bb80b88023017c08c868b01c6004407080bd0cfa1f8c84387eb0d6a1f943e1873f0cbe10648e591fb0bda253c766853d01ea07b42658b4b10ae127c67885d311ae19049bd83988233038c34f80bd1cba017e00880e100be004407080bd004e04642ef83330a5a215c99284df2281038e071801101c2017a071c01101c202f4016cae723663202008c027006e009c58d8011017a19f40708a930fca0b1401680590e962d441b880c4805b19f43f287c323ba2d4c30e9393005a2d42070c13d01c603844008135017904f607180e1017a197c33e87e30fca04f45fa8e6d191904f607180e1017a197c33e87e506d603145378bf325ba277a070c0bd0cfa1f94013805901c20dac5a880c5006d038e40080e3017a009c5a8813597de29ac0db8d9881c702f433e87e5004e179c3c286e7006e29bc5f98fa10269017e05e865f00be092c0dc40bd804e05bc6488bf7017a0f84539802716b2012409888e30e86179c4008c85027a) (q (ReplayFast.packedGroup 6 0x11746df801e8033004c33e87e5001e179c00c8127009e16fc125803307d2053a019c00f0cfa1f9439f80130032049c47180110f620074012c45d1b7e239a00ec5e7222d006600c801d005e004c33e87e5001e179c003845d1d26092c026801d005e179c2568dc90196429200cc07500220024009867d0fd61e043f287b1004a11740298dbf1d26012c24e80330056004c12b80090dc2003c00c8beb08f6300446891c10f16239a00cc28f0722092c33e87e50ea61cfc3f1801911c601b412485570c9202e4533818300f24cd2036c28f07660af46618caf020e060c533847303520002025c00f0bce48f49708034804b013400785e70985001e2608006803f092c742836501be2f4a009c0270cfa1f9401b800f0bce004c3c280588027009c01b867d0fca0484007c01f001e004c0128027000a25e2012c02704ce004e007801f06e219f406287e4801f01b433e87e50f621f8c013800f0216197c009855b1b7e11749938abc802701b457d800f80da004c0078aba802719f43f586b51d9a035c007c013003e18dc33e87e50e7e497412b806d11c61d4c3d887e3076615cc32f802501d6012c00740eb8cbe19f43f287c30fc6156c2f68fd12652498429e851f09ea127c073c5310021035e00f806d0cfa1f943e187b108322aec6c393931b2247ea025c297000205046618caf020e06a2009c01f0c6e009c0368013152e0a5c0008a8b006e18dc33e87eb0d6a1f943e183b308323b349c9804b23f501b633e87e51d5201b406b80270045035e33e87e51d52050a036c67d0fca3aa409d801f004e19f43f586b50c46188407a87e51d521f0c3d88419006e048c7608de0803f009c06b801f00da46cc02c834923f600da072d03f1d2e05ec29e852101c735a400840d781ae19f43f287c300da007c013805901ca2c5206bd1b3003f007c0138a8d155e19f43f180d70022014405c855b1595035e00f8027151a2abc370867d0fca1cfc471812700da1ec45668013159219cc053401f804e01b433e87e3210e007c545805907e6197c4a78036804b15742229328803f01b48d682510cfa1fbc3b587e3210e1fac35a87e50f861d4c00f80cd157a218c55d865f23f63f44766894f27260d340f684cb004903360d283f30f42366481593351d2e4a1407881071d2a1c0495a918f1a42484c79340b98cc60dca053c4fd0346341491e937f08ba20a405c857680db007c42687b10bbe0024013806d1d5200dc8cd8dbf018a11744ff871480db009c00485df063a19f43f19087109a1ec48cd806d014e033422e92291b6a010c64381cd1fe248f4857406d80da2a2a066c4fd0f861ec4053845d1a0a049c6cc8abb0b022ae2053cdbf236d01b635d8a8c803f009c1f5867d0fca1f8c843801f014e094c05a867f270e094412b87c30e7e1ec4066812d01ae2af44318abb0cbe48fc036894f063e0b242bf818d0e49035e3f2873f11c6049c2d892b7159503364fe89fb140e484c50440b58ea6004499b853906fa27f43fb92d2803f009c33e87e50f62007c01383eb0cfa1f8c84387e50f86117401b80cd01ae004429c80b481af19fc9c3810b02a6127c2f69260819b1f0c58a8a11151a395429c849f02a6004205aca0f1a862852053c02706dd0216261923b077501c65ff8085016a029c5dd84011866088c1f1807106fa16dc3a48049275a31ca05ac071072a2ffc53d80490262238c39e80851866251c29c80110cfe0f0401e8bba810b01c4042801108322ffc791837d18e6146c33486970ff61d4c05a928c81173324338408588323c8c5ff808514f601c429a89ea810b31cc5ff8669019a30cc0138b6107e60df404586970ff6200c3a9876b07ae107c10280848117009c5b0837d019a30cc1f98669034a14744a1853d0a8a022c39f875307360e6494683d7020e011c116817b031614cc37e84f5031a1f6c2b28c9a811714f40668c3307e6009c5b08765083e08142cb8cf5024e34146b48cd9096e022a066d14515e60f8c20c867f014e2eec0138b6106f64e1c64e8c9b01ce2ffa05fc50d00a9029e619914518661a7c1f180a72302173c23786530e4e360a053c68318660f8c05393871939029e0138af316c2326c5ff837d014d02ee27e8d1500f502e62ab8f52816b11bc61983f30a7229ec205807081172ffc0bd92d503ae30cc1f383e916c22bcc0458c9d069202b60a3903e8117075c1f492d507ce2bcc5b08c3317fe05ec7918fa5207e1d4c3b2841d067e0b741718f2318662ffc64d860b0482171c77680cd03f23a9a042cbff0e7e238c093817b00f704940e74071804e2d8202fc49b001101765e284011811015e00880210169014661089bd00ae014460c40578cfa1f9439f805711f2009c59481d904960e7c235812703963fd4056405180a2308402b91b30cfa2b0c3f2865f179636240138b2904961d4c39f80d680af292c0138b29026236645e5403b969e04c4534400f95ea2bec0098aee800701c402f803b004e000c02e8127001e092c136865f0cee1f943f1873f210e02141cf805680e3000c23585e300be003c8c090fd02bd017e0018195000600ec013805f0216138c26d8b7c80bf01c42f6805e80e3197c33b87e50f8633e42ab8e13001e20040dc9019093e174c02fc03709c6136c5bd403b800617246f2800f000617242ee802719fa17a470b86750075) (ReplayFast.packedGroup 6 0x452c9408d3107da009200ec2a1055a000c00480170e4614344068511077500362f392e100be003401580210bce012c021801d0b9601bc1ad836713fe1dbc84682ef05fe01842838073097e01149cb855480e71d440228ca680df0034015801d0b96012c0078021056a429c2aa853d00f2113a00ec0430006009c00b852d1052179c015851100420da47fc807700e6007403740778bce00ac7fc85e9004201b4952908d00eb113c29e801e80e7179c25b814d060d01be004850f1a0a36d42ba864b2409010e02580030bce00ac2888021001a0ecc004850d00de172c30e8369008648a4054804d008a05b46bf807302ae08f41e687b5062d01be65a804b8bce00ac2888009009601d4389806e80eb000c149800d0bce005c03685cb1ff2118c30d406f80060a3c2f3800708ba00ac006867d0fd61e0400b8009001e01bc03a90a7009a12747d68eb51e2606cc055406f8576012e2f3802b0a2200244ff82a5093500ae0068003002e009c025802b00de14b4414406f8bce017a015c5e70056017e05791988097003c00b82d8804b19f43f1801721fe14f46b480111cca0092015c003052e19cc03692c122960f240ae83051ca2104a010c02b0042119423680031db6003414b86731052153c0258d311ad2004400b80250cfa39943f1404b80063b6c010846d08ca20a4412802b8bce1444010868918d2003401585cb100e017a015c6890d0221d2010c1710bce445c1dd8008801b00242f389a9001a11ac086809d091a1a242848c69106a0eea00bc02b07d2179c0588b21002e36ac18782a90556017a00bc02b07d202c4010801708ca11b4001806d012e20a494a92db079100ae001801708da1194015882900ee0084032867d0fca1cfc036800f00de024c47181270e3a202404c865b00961aec5634099802e1a14495810e8097019400b84650056012c2b8409380ca01b4013800f0d762cb2037c07700ca01b4007806f15de2b1c9098af080df0194037802b00ee019433e87e50f8601b4013800f01262cb46179391009630b2049c67d0fde1dac985402b80ee005c23680650cfa1fbc3b587e50e7e01b4013800f0056025c04980c3019e23f4446886d1b2e4dbc1bb90a511c6208c4a0850b1bc501de032800f11ba01940078ab700ca003c0138b1d17f619f43f587a30012012c5fc83fb17d1012e032801708da00840018465105201dc00882970cfa1f8c0368e65009501de33f84fd1ea6208444c81970175015e7ab80108043015c2ef8003002e119471586730cba1924326864708da01941d98009034a01b40078d97110e33dc34d83ad214a02641c686350756125c0768001067e0ca41b080e90a1a0c94124822b1e8e3c0401a8719008e040c89880f9026e02cc7f880771eae0814824802100a102ce00480650cfa1f8c3cc806d001e14f42a892e71e2209940b4810109f2145a04cc0570bbe191c67b864b002e11942f486750d36221c6cb85df1fe207141ae81c101ba12d203cc0f701e5015e00186730c2201942e5800f20aa03dc03c40179d56002400b92291b6a013436b401780ca003c04c805700ca003c0368ac7004e005c54a405780ca002400780030cfa1f8c036802701662cb40288bcf1b32049c682850f0022015c325865924e630b2059c67d0fde1dac8e783f30cfa1fac35a91ef00ca003c2f68bfa814f13f40084017802e2ada04ccaf100de01962f1819508d601941568715001101ee013800f006e03845fd407980da003c64983a1185901be0368027001e01640898c3080db000c013806d00163604013800300da002c0078ee105b101b63288685021e13ac41a406787c20d940138739007a1a0c323865306121c743ce4053a1d21fac35a8193069247ec53e404f8d36059200bc67d0fca1cfc3f7876b0fc6421c3a980168097003c60c8fc317d100ce02c83b9148900960078114803f01147f84019a66a107c0bd820500f5005e066925c80270ea432d400f8012004c33e87e30f321f943e1873f0f62003c16d80170afe46b412582570032156c6df845d050e007c682815321d6049c24f839b0c7a0e04127806700d6146446a401f803219f43f280130f6236fc22e80170e7e4cf447140198dc219f43f2873f002600644718127001e1ec43a980170cfe1f8c8438d95014e19cc07285411869006600b800f0dc219f43f287b10e7e1d4c3f7876b002646b400c825104ae19fc00487ed0d6e1c142f382db148604b45f5854117a6007c60085590b56091c08f8c06803f147433980a7024e02cc10580bc8033026400f401780261b8433e87e50e7e005c92e824b0ea6003c04c8019004a19f43f287b10aee117400987e30cbe4c9a012c0110a7219f43f190870fca1d4c007855b0ab229f414b815901ca294200bc0190022002400986e10cfa1fbc3b587e30f321f943e1873f0f620ecc00782db0066009409381a10b7e095c12880171b7e15fc22e8539073643ac41d8a3b0702093c0cd851f0a4a1c648778ebb0512290424a82971c11005e009867d0fca003c3f7876b0066005a012c00f0cfa1f943f7876b002600cc00887b1004a004c91e800f0dc219f43f287ef0ed600cc3f185e70a1e1304261864b0cb214040578035002214e451d828f1cc900ce2f383e9016200cc03784c3005e1174256824b1d2500ce058873f0f62179c09385bf0986)))) (q (q (ReplayFast.packedGroup 6 0x37e41b483ea801714e400881a30cfe01240148053015617e401980270016030a014c539002201240068027005a19a4014402d80c6009c2b985390022068c33f80490152028c01d91eb007a0142014c5ed0012156c016803908ba1bcc3e781531a0a00a4766849f024e12646de910b02f1018e00685ed0012156c29c801100922ea4016803908ba1bcc3e781531a0a3b3424f8127093236f40ba81790a7a030410281ab04161554031869f00d101b6036809680b3399c0004039a10e1e54047402d8ab615dc6db87af093e421c6628cd8805302fc682401f81ae199c02c8001003e00a40378d970d36177c06b802d0a7a152c01c85e90516059201cc6930ff60d2c006402d89fa3fc466c8d69093e06f4006850f0bfa1dfa014c00901ae00a4006401f8012035c02c800100e6007c00885390059007e039800901ae0164000801f09fa185c00680bb00e211ec01180a90fb2124c01c407380b2002406b8097015614e423d80110c2e01c605d861100e5016600f80d70e9601b4235806100a6025c29c80111a0a02ec00681270ac2009c23e810a8053004429c80dd08ce005a00fc0d70bce007c0088539017a009402c8097270e00147fc802b21ba00a41f982c680b3004429c800901ae01b4000802d81ba00b200fc0090bce035c0378667003e02a423d807100a601b402c800080e7172c83b4071801a179c06b874b0d363fe400091530bd218a49db80c50f75007e006806f0bce035c038874b0d36080c7fc800122a6007c314853d018a45f2038c00d004e179c33f86e70012035c038849f226644a43e283f30f560fec02840718bce19fc3738cd90192054c29e800108ba0b84061406f81b60442036c5e308d6399c06b851100da00342f58009022e1792036c46b0bc60024136808480bb19ac0774059801a00542f58832806f0df41bd804a803302f443a4005816e0014024400d803201741f4800d00ee009c01b824300b101760068077011a01641f98027006e14d402440198ad601740068077003201d41a4804900da01bc03983f906f6022a037c06d00de023402e800d00ee006403a834900b20fcc12c80710a7e0042037c05d001a01dc00c807506920124013803726ee016200cc019011a00342ef85390022027c101401980ba003403b8ccf00020064008805907e601b4334853f0d2e1fec013873f1b3e00da00cc05d09fa01bc6678001001a01dc671805907e6009c01b82530afa497490d87550ece1d0c39e817b00321e5c1e08537027e341c03984b1006a035c2b783a480e319fc006807700e201d43a5938700020f9c01b825316e24bd492e833f040a1cf47a18ff1210e171c2a44071801a01dc1a4841d0ec6421c7d980d7004e00dc5b8825305aa0006000807081cb000407d403b800200ea070c001037d037e000817c8093000402440d180020342060c001018102060008080812b000404a4029800200a206ec00124f5035e0008240819f000496240cd800210ea065c001249d030e0008104817b00040c340bb80024ed205cc001256502d600088a48167000442e40af8002242a055c00118fd02a60008bec814700045a7409d80022f5a04cc001187d025e0008a8681270004505408d80022a12044c001166901ee0008b2480f300045894077800230f203ac001194901ce0008bc480df00044ab406d800231f2034c001171d01860008afe80bf0004567405d80022bf202cc001181101560008abe80a70004605404b80022dfa022c00111d9010e00088e8806700045e3402b80022952012c001148d008e0008ae28043000454e401d8002288200bc00114d1003e0008a34801b00040078011011a4514006400f801a19fc2a0400d8002255c57e8c09004e00dc006807104a6497439e800f002219fc1e0803d1789003e000808d2102088c0008027006e2bf4006807104a6302492e80fd031100360008c09004e00dc00682230e9632940078bc500ba19ac1f1837d0b6e1d243cd87fb076e3ecc872811b04fe090429e85e90b8a16ec96884710c86114c63e87e101cd003e000874b194a003411183e31812009c01b8957002e0fb42db87fb1f66003a00bcced0019003e10b8240801b00045428c09004e00dc1be8957009204c41cd873d0a72004433f83c100162f12003c00115fe17b457e40038046042a000c017000600242ef8001000e36d438f8084800f001c00b846d00061a6c2ef800100da009c91d90a5097e059c1f58d5c800f005c01380030bbe0004036810f0111000e00b806d0002009c1f5800308d6001c33f81291a0a009c02a40078022000c73380090cfa1f8c3cc90870fca1cfc00b80270a7200cc0038a1b252e2852003c0110a721cfc000801700da0ee405a8053146d000e036800f0cfa1fbc3b58001004e001c0018b2d152a4c2c02c400780da003c0008bcf17fa07248fd807a8007197c3f190870fca1d4c00b806d001e03944e092dd14990006003800d04da005c00485e7001e00042888dc32086126c28680ab1d7a01340514001800600341358027002e14b42f392e11052245c003904f05b619cc14b914b2502000469883ed00d23e2c87f841103ce17a40cf85bb202e0bf45904007801a0ab40878007001a09b42f385cb1ff221d42f48074800f000c006826b004e005c29685e725c220a4136825d003a001c3a782a10ce6) (q (ReplayFast.packedGroup 5 0x4e339802f07220a62004c00508e2000401080250152007c06b80090caa029c0098ea90ff500260058025000a00040108253008e02a400f80d7008a11c4671857d00121ff40098036808f005404e804b01821fca01bc0170ce622b432d8465003a081a009c015013a02a4129853f1d06437c2f4855300950026000800b00420014129857d0ffa009467180a90092007c06b8009008a0694035864f0cae19244688013001a040c22e87a722c2352c01b837f02661ebc0cc853b1d0639942f480e50b46386a020d2bf001900e668380d6804b0084002800104a60df40164021802a0014000808100be01540118049007e19a403580250012008434b86950a7a14fc2a2831b01c605ec7d28ec519ea094412b80f1007100fe12c80ad0a7a14fc0bd80e280431fec401873f0ea61dac92e88e3195e4cd480e8251008e04ac18a81db0385001601f8027000a008201fc02700020b6c051807b002a02241f98003003e035c0068041007b171c851403b802a009c04483f300f500e609581a68067009c002402d92420032015c00d004201ec04480b9014200fa00dc05301a2009c04c840b0215005600a87110015005600580150d3e211c355401580561a7c0168429002a360416085551a12137414b808301b10056016835f082e00ac3398297005a10a41b28027002a1a7c16a801b0582155406c864f0545006e02280b300360332016cced0015000e0018020805700ac1b886110176178c6d89181001500ae06b8371067e009c0008559005a042c01580a30fa61eac00f8f3a805b0d941b8833f004e00540168743226a238c02a402d8f2e1ad468391ed019500ae8f6810a802b049c00592eb04460f8c02681d11a62037a008c17b0021000e0018014805317a419f804e801311cc004402588ee002200fc47b0011004629b8010803b12c400840178cfe0042007c0f5099a06b2002c01d02160014044807b07e6005c2f485e10016003c340867f002202c40b280a30e763fc48a690e2802f007408580050112005c000801f0d3601ec1f9800b110e36c400685bd057a36ac31480c6803f19fc00e810b001f0b6c007800a803b003400b800100fe002a00bc6a30015005600680cf00f6042c1658079002e035c8ee87c50f56002400a80a2802f01ec006810b016a005c044821700020104840800a802f02941f9863d0c31003e44380208017002c00780970bbe007c01385c70052016c6fc8203067e0252007c02d0002002c0128017001a009c00e837d1242482412580930bce19a402e86c5001e0fcc033802a805b002c3a5806c8017007c02c80270a72004400585df0406007c014c5c700b6) (ReplayFast.packedGroup 4 0x1a4a009c69b04363d7c1968086801f1a6c2ef8465008a0004008839500aa0384023846d105202a40048043002a001459080130d1a005c0e082050a0e15442be80e30ece1ff429f841f08463a0c83983fd001d005e2ef84bf1fe2143410681ce8027191c36a81091ac1004600280010bce02c45908013002e0044017401781620004914802e80270024000837d0062092c0164011910e1b5438d8bd4801306940028001002a014404e800901aa1e6c3f080170032009400d4009802a02741be8051015e0014000805f04a601241cc87430e7a1e5c3a392190f32157c3f08069002e029c671800908ba143c09f801316aa00d4006801d00223a1a009c0390001002600a809d1a46017a002c0370042002c0048005002a03542c187490ff6012405780510abe19a400f80690d2e035c1f68013009605ac755404b801600240098ce302a20e4c83040378042002400a800b000a11c429e8049009603542c18ce30e9202bc028855f0a7e007c034805701ae234401b404b802a029c29f858300a1008602580210152007c06b404b8016005400483e907be103c060807c805f014c012c07f00190086339800b008a005400483e908e2179c0588013095a0a5c13580210dea202441480350a1a03fc1869060804302c427f84650ada116c0489229065d))) (q (ReplayFast.packedGroup 2 0x1c4a78ec70d8a1fec102868b0b6d004e02780c51071003e000825300810016008800500aa004c2ef869b001e466c25d9229028a127c390868d1ebe07347f88f250a1d004e004800100a60394069400f8002004402a80a90cd20e5407080150bbe003c04d84b700263fc4283853d0afa1cbc3fe82eb0052) (q (ReplayFast.packedGroup 1 0x4002803280030034002803b0002005401380a30056033c001866901ae00f47da4005800a0044004800107e6003c0118669007e0cfc006801300c2) (ReplayFast.packedGroup 0 0x580650016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41119 : (runProg 6 (evenMask 217) (s41119,get4 s41119 0) p41119).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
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
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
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
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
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
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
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
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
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
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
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
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h63 h64 h84 h92 h93 h102 h104 h106 h108 h112 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u112 (R u108 (R u106 Z2269 106) 108) 112)
  have u100 := (R u112 (R u108 (R u106 Z2279 106) 108) 112)
  have u124 := (R u112 (R u108 (R u106 Z2280 106) 108) 112)
  have u76 := (R u112 (R u108 (R u106 Z2281 106) 108) 112)
  have u110 := (R u46 Z2348 46)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s41119 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3885,Z7654,(R u1 Z3 1)⟩,⟨(R u71 Z751 71),(R Z4928 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u63 Z1566 63),(R (R Z5577 u93 93) u117 117),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2838,(R (R Z6754 u28 28) u92 92),Z2838,Z2838⟩⟩,⟨⟨(R Z164 u20 20),(R Z4265 u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z928,(R Z5049 u124 124),Z928,Z928⟩,⟨Z1787,(R Z5824 u117 117),Z1787,Z1787⟩,⟨(R u126 Z3195 126),Z6925,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4453 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1118,(R Z5313 u93 93),Z1118,Z1118⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6168,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3447,Z7101,Z3447,Z3447⟩⟩,⟨⟨Z606,(R (R Z4785 u76 76) u93 93),Z606,Z606⟩,⟨(R u57 Z1245 57),(R Z5431 u100 100),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2589,Z6452,Z2589,Z2589⟩,⟨Z3656,(R (R Z7343 u28 28) u92 92),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4026 u76 76),(R Z7713 u104 104),(R u65 Z23 65)⟩,⟨(R u112 Z799 112),(R Z4950 u124 124),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5623 u107 107) u124 124),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6799,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4306 u124 124),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u84 Z1000 84),Z5209,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1885,(R (R Z5864 u117 117) u124 124),Z1885,Z1885⟩,⟨Z3317,(R Z6966 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z430 65),(R Z4592 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1145 7),(R (R Z5336 u93 93) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u46 Z2299 46),Z6236,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3517,Z7175,Z3517,Z3517⟩⟩,⟨⟨(R Z650 u93 93),(R Z4808 u76 76),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1319,(R Z5475 u107 107),Z1319,Z1319⟩,⟨Z2642,(R Z6528 u52 52),Z2642,Z2642⟩,⟨Z3735,Z7438,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4086 u107 107),(R (R Z7751 u28 28) u92 92),(R u1 Z40 1)⟩,⟨(R u65 Z851 65),(R Z4974 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1663 1),(R (R Z5672 u100 100) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2946 57),(R (R (R Z6843 u28 28) u92 92) u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4355 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1027,(R Z5235 u100 100),Z1027,Z1027⟩,⟨(R (R u102 Z1975 102) u110 110),Z6008,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z3353,(R Z7030 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u106 Z476 106),Z4684,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1184,(R Z5360 u100 100),Z1184,Z1184⟩,⟨(R u63 Z2415 63),Z6304,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3566,(R (R Z7248 u28 28) u92 92),Z3566,Z3566⟩⟩,⟨⟨Z681,(R Z4832 u76 76),Z681,Z681⟩,⟨Z1384,(R Z5501 u124 124),Z1384,Z1384⟩,⟨Z2665,Z6620,Z2665,Z2665⟩,⟨Z3801,(R (R Z7491 u28 28) u92 92),Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z87,Z4193,(R Z7782 u104 104),Z87⟩,⟨(R u84 Z894 84),(R Z5021 u107 107),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1728,(R (R Z5700 u100 100) u124 124),Z1728,Z1728⟩,⟨(R u57 Z3020 57),Z6890,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z334,(R (R Z4407 u93 93) u117 117),Z334,Z334⟩,⟨Z1082,(R (R Z5281 u107 107) u117 117),Z1082,Z1082⟩,⟨(R u71 Z2021 71),Z6080,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3412,Z7061,Z3412,Z3412⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4739 u76 76) u100 100),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u84 Z1215 84),(R Z5406 u124 124),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u57 Z2518 57),Z6376,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3613,(R Z7281 u52 52),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z714 7),(R Z4880 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1541 126),(R (R (R Z5528 u93 93) u100 100) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2813 126),(R Z6712 u52 52),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3854,(R (R Z7588 u28 28) u92 92),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z3927 u100 100),Z7672,(R u1 Z7 1)⟩,⟨Z769,Z4934,Z769,Z769⟩,⟨Z1584,(R (R (R Z5582 u93 93) u117 117) u124 124),Z1584,Z1584⟩,⟨(R u63 Z2843 63),Z6766,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z194,Z4284,Z194,Z194⟩,⟨(R Z941 u20 20),Z5193,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1813 u100 100) u107 107),Z5829,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u126 Z3203 126),Z6932,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4463 u124 124),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1124,Z5319,Z1124,Z1124⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6184,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3470,(R (R Z7128 u28 28) u92 92),Z3470,Z3470⟩⟩,⟨⟨Z620,(R Z4791 u76 76),Z620,Z620⟩,⟨(R u57 Z1254 57),Z5438,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2608 u122 122),Z6468,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3668,(R (R (R Z7357 u28 28) u92 92) u104 104),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4038 u76 76),(R (R Z7734 u28 28) u92 92),(R u65 Z28 65)⟩,⟨Z811,(R Z4957 u107 107),Z811,Z811⟩,⟨Z1640,Z5629,Z1640,Z1640⟩,⟨Z2911,Z6818,Z2911,Z2911⟩⟩,⟨⟨(R u102 Z289 102),(R Z4315 u93 93),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u84 Z1008 84),Z5217,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1895 u38 38),Z5960,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z3321,Z6985,Z3321,Z3321⟩⟩,⟨⟨Z441,(R (R Z4615 u107 107) u124 124),Z441,Z441⟩,⟨(R u71 Z1158 71),(R Z5343 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2310,Z6252,Z2310,Z2310⟩,⟨Z3524,Z7182,Z3524,Z3524⟩⟩,⟨⟨Z654,(R (R Z4813 u76 76) u93 93),Z654,Z654⟩,⟨(R (R Z1336 u92 92) u122 122),(R (R Z5479 u107 107) u124 124),(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨Z2646,(R (R Z6548 u28 28) u92 92),Z2646,Z2646⟩,⟨Z3753,(R (R Z7447 u28 28) u92 92),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4099,(R (R Z7756 u28 28) u92 92),(R u1 Z44 1)⟩,⟨Z859,(R Z4979 u100 100),Z859,Z859⟩,⟨(R u65 Z1689 65),(R (R Z5677 u100 100) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2955 121),Z6848,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4360,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1044,Z5242,Z1044,Z1044⟩,⟨(R u7 Z1984 7),Z6028,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3372,Z7041,Z3372,Z3372⟩⟩,⟨⟨(R u106 Z486 106),(R Z4693 u117 117),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨Z1197,(R Z5385 u107 107),Z1197,Z1197⟩,⟨(R u112 Z2429 112),Z6320,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3574,(R (R (R Z7252 u28 28) u92 92) u104 104),Z3574,Z3574⟩⟩,⟨⟨Z689,(R (R Z4836 u76 76) u124 124),Z689,Z689⟩,⟨(R Z1389 u92 92),(R (R Z5509 u93 93) u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u84 Z2705 84),Z6644,(R u84 Z2705 84),(R u84 Z2705 84)⟩,⟨Z3809,(R (R (R Z7526 u28 28) u92 92) u104 104),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4221,(R Z7801 u52 52),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z901 84),(R (R Z5027 u107 107) u124 124),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u106 Z1746 106),(R (R Z5792 u107 107) u117 117),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6895,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4413 u93 93) u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5289,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2036,Z6108,Z2036,Z2036⟩,⟨Z3424,Z7067,Z3424,Z3424⟩⟩,⟨⟨Z547,(R (R Z4747 u76 76) u117 117),Z547,Z547⟩,⟨(R u84 Z1221 84),(R Z5412 u117 117),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u121 Z2541 121),Z6400,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3617,Z7294,Z3617,Z3617⟩⟩,⟨⟨(R u7 Z722 7),(R Z4891 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1546 126),(R (R Z5553 u93 93) u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2825,(R (R Z6721 u28 28) u92 92),Z2825,Z2825⟩,⟨Z3861,(R (R (R Z7592 u28 28) u92 92) u104 104),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3985 u76 76),(R (R Z7690 u28 28) u92 92),(R u1 Z15 1)⟩,⟨(R Z780 u48 48),Z4939,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5593 u100 100),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6785,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4295,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z947 84),(R Z5199 u107 107),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1817 u107 107),(R Z5835 u124 124),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u63 Z3231 63),Z6939,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4479 u100 100) u107 107),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1128,Z5324,Z1128,Z1128⟩,⟨Z2200,Z6200,Z2200,Z2200⟩,⟨Z3475,(R (R Z7134 u28 28) u92 92),Z3475,Z3475⟩⟩,⟨⟨Z625,(R Z4796 u76 76),Z625,Z625⟩,⟨(R u121 Z1276 121),(R (R Z5445 u100 100) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2613,(R Z6488 u52 52),Z2613,Z2613⟩,⟨Z3691,Z7382,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4042 u76 76) u124 124),(R (R Z7740 u28 28) u92 92),(R u65 Z32 65)⟩,⟨(R u1 Z823 1),(R Z4962 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1652,Z5640,Z1652,Z1652⟩,⟨Z2926,Z6831,Z2926,Z2926⟩⟩,⟨⟨(R u102 Z293 102),(R Z4334 u107 107),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z5223 u93 93) u100 100),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u102 Z1902 102),Z5976,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z3328,(R (R Z6995 u28 28) u92 92),Z3328,Z3328⟩⟩,⟨⟨Z452,Z4631,Z452,Z452⟩,⟨(R u71 Z1167 71),(R Z5348 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2342 u110 110),Z6268,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3531,Z7204,Z3531,Z3531⟩⟩,⟨⟨(R u46 Z661 46),(R (R Z4820 u76 76) u93 93),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R (R Z1340 u92 92) u122 122),Z5485,(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨Z2652,(R (R Z6568 u28 28) u92 92),Z2652,Z2652⟩,⟨Z3776,Z7461,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4107 u117 117),(R (R (R Z7762 u28 28) u92 92) u104 104),(R u65 Z64 65)⟩,⟨Z873,(R Z4987 u117 117),Z873,Z873⟩,⟨(R u65 Z1698 65),(R Z5684 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2959 121),(R Z6854 u52 52),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4374 u93 93) u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1070 u93 93),(R (R Z5249 u100 100) u107 107),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1992 7),Z6044,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3378,Z7047,Z3378,Z3378⟩⟩,⟨⟨Z500,(R Z4704 u124 124),Z500,Z500⟩,⟨(R Z1204 u20 20),Z5391,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u112 (R u108 Z2487 108) 112),Z6340,(R u112 (R u108 Z2487 108) 112),(R u112 (R u108 Z2487 108) 112)⟩,⟨Z3589,Z7259,Z3589,Z3589⟩⟩,⟨⟨(R Z701 u110 110),(R (R (R Z4845 u76 76) u100 100) u117 117),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1393,(R Z5516 u93 93),Z1393,Z1393⟩,⟨Z2738,Z6664,Z2738,Z2738⟩,⟨Z3827,Z7540,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4236,(R Z7818 u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z905 84),Z5033,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1765,(R Z5804 u107 107),Z1765,Z1765⟩,⟨(R u57 Z3034 57),Z6906,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4422 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1105,Z5300,Z1105,Z1105⟩,⟨(R (R Z2054 u38 38) u48 48),Z6124,(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨Z3430,Z7073,Z3430,Z3430⟩⟩,⟨⟨(R Z568 u44 44),(R (R Z4770 u76 76) u93 93),(R Z568 u44 44),(R Z568 u44 44)⟩,⟨(R u84 Z1226 84),(R (R Z5419 u93 93) u100 100),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2556 u117 117),Z6416,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3633,Z7300,Z3633,Z3633⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4896 u76 76) u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1555,(R Z5561 u93 93),Z1555,Z1555⟩,⟨Z2829,Z6734,Z2829,Z2829⟩,⟨Z3866,Z7599,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4002 u76 76) u100 100),Z7699,(R u65 Z19 65)⟩,⟨Z787,Z4946,Z787,Z787⟩,⟨Z1606,(R Z5619 u107 107),Z1606,Z1606⟩,⟨(R Z2876 u127 127),Z6794,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4300 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z958,(R Z5204 u117 117),Z958,Z958⟩,⟨Z1831,(R Z5857 u117 117),Z1831,Z1831⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6960,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4505 u100 100) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1137 7),(R (R Z5331 u93 93) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2213 u44 44),(R Z6216 u104 104),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3500,Z7152,Z3500,Z3500⟩⟩,⟨⟨Z638,(R (R Z4801 u76 76) u100 100),Z638,Z638⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5450 u100 100) u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2634 u52 52),Z6508,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3716,Z7423,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4064,(R (R (R Z7746 u28 28) u52 52) u92 92),(R u1 Z36 1)⟩,⟨(R u65 Z843 65),(R (R Z4967 u93 93) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1656,(R Z5645 u124 124),Z1656,Z1656⟩,⟨(R Z2930 u104 104),(R (R Z6839 u28 28) u92 92),(R Z2930 u104 104),(R Z2930 u104 104)⟩⟩,⟨⟨(R u7 Z309 7),Z4346,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z5230 u93 93),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R u102 Z1969 102),(R (R Z5992 u28 28) u92 92),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z3339,Z7010,Z3339,Z3339⟩⟩,⟨⟨(R Z464 u42 42),Z4675,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u71 Z1174 71),(R Z5355 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z6288 u52 52),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3547,(R (R Z7228 u28 28) u92 92),Z3547,Z3547⟩⟩,⟨⟨(R u46 Z670 46),(R (R (R Z4824 u76 76) u93 93) u124 124),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R Z1364 u28 28),Z5496,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2661,(R Z6584 u104 104),Z2661,Z2661⟩,⟨Z3784,Z7473,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4114 u124 124),(R Z7771 u104 104),(R u65 Z68 65)⟩,⟨(R Z885 u20 20),(R Z4996 u100 100),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1704 65),(R Z5695 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2963 121),(R (R Z6876 u52 52) u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4392 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5255 u100 100),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1997 7),Z6060,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3385,Z7055,Z3385,Z3385⟩⟩,⟨⟨Z517,(R Z4723 u124 124),Z517,Z517⟩,⟨(R Z1208 u20 20),(R Z5395 u124 124),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u57 Z2509 57),Z6356,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3596,Z7272,Z3596,Z3596⟩⟩,⟨⟨Z705,(R (R (R Z4872 u76 76) u107 107) u117 117),Z705,Z705⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R (R Z5523 u93 93) u100 100) u107 107),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z6684 u52 52) u104 104),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3833,(R (R Z7568 u28 28) u92 92),Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z156,(R Z4248 u124 124),(R (R Z7848 u52 52) u104 104),Z156⟩,⟨Z909,Z5044,Z909,Z909⟩,⟨Z1771,(R (R Z5809 u107 107) u124 124),Z1771,Z1771⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6920,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4436 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1112,(R Z5305 u124 124),Z1112,Z1112⟩,⟨(R u57 Z2097 57),Z6144,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3441,Z7083,Z3441,Z3441⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z4780 u76 76) u117 117),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1235,(R Z5426 u93 93),Z1235,Z1235⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6432 u104 104),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3645,(R (R Z7322 u28 28) u92 92),Z3645,Z3645⟩⟩,⟨⟨(R u71 Z745 71),Z4922,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u63 Z1560 63),(R Z5572 u93 93),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u63 Z2833 63),Z6741,(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨Z3881,(R (R Z7645 u28 28) u92 92),Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3886,(R Z7658 u52 52),(R u1 Z4 1)⟩,⟨Z754,Z4931,Z754,Z754⟩,⟨(R u63 Z1568 63),(R Z5578 u93 93),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u63 Z2839 63),Z6756,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R Z166 u20 20),(R Z4266 u100 100),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z932,(R Z5051 u117 117),Z932,Z932⟩,⟨Z1788,Z5825,Z1788,Z1788⟩,⟨(R u126 Z3197 126),Z6926,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z387,(R Z4455 u117 117),Z387,Z387⟩,⟨Z1119,Z5314,Z1119,Z1119⟩,⟨(R u121 Z2126 121),Z6172,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3449,Z7106,Z3449,Z3449⟩⟩,⟨⟨Z609,(R Z4786 u76 76),Z609,Z609⟩,⟨(R u57 Z1248 57),(R Z5434 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2596,(R (R Z6456 u28 28) u92 92),Z2596,Z2596⟩,⟨Z3661,Z7347,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4028 u76 76),Z7720,(R u65 Z25 65)⟩,⟨(R u112 Z800 112),(R Z4952 u93 93),(R u112 Z800 112),(R u112 Z800 112)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5626,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6801 u104 104),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4307 u124 124),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u84 Z1002 84),(R Z5210 u100 100),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1888,(R Z5866 u124 124),Z1888,Z1888⟩,⟨Z3318,Z6970,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z431 65),(R Z4599 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1146 7),(R Z5337 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u46 Z2300 46),Z6240,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3519,Z7176,Z3519,Z3519⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4809 u76 76) u117 117),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1320,(R Z5476 u107 107),Z1320,Z1320⟩,⟨Z2643,Z6532,Z2643,Z2643⟩,⟨Z3742,(R (R Z7444 u28 28) u92 92),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4089,(R (R (R Z7752 u28 28) u52 52) u92 92),(R u1 Z41 1)⟩,⟨(R u65 Z853 65),(R (R Z4975 u93 93) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1666 1),(R (R Z5674 u100 100) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2947 57),(R (R Z6845 u28 28) u92 92),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4356 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1030,(R Z5238 u107 107),Z1030,Z1030⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),(R Z6012 u104 104),(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,⟨Z3355,(R Z7036 u52 52),Z3355,Z3355⟩⟩,⟨⟨Z483,(R Z4685 u124 124),Z483,Z483⟩,⟨Z1186,(R (R Z5361 u100 100) u124 124),Z1186,Z1186⟩,⟨(R u63 Z2418 63),Z6308,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3568,(R (R Z7249 u28 28) u92 92),Z3568,Z3568⟩⟩,⟨⟨Z683,(R Z4833 u76 76),Z683,Z683⟩,⟨Z1385,(R Z5503 u117 117),Z1385,Z1385⟩,⟨Z2693,Z6628,Z2693,Z2693⟩,⟨Z3803,(R (R Z7502 u28 28) u92 92),Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z88,(R Z4197 u93 93),Z7784,Z88⟩,⟨Z895,(R Z5023 u107 107),Z895,Z895⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z5702 u100 100) u117 117),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u57 Z3021 57),(R (R Z6891 u28 28) u92 92),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4408 u93 93) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1088,(R (R Z5283 u107 107) u124 124),Z1088,Z1088⟩,⟨(R u71 Z2022 71),(R Z6084 u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3413,Z7062,Z3413,Z3413⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4743 u76 76),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1217,(R Z5408 u117 117),Z1217,Z1217⟩,⟨(R u57 Z2521 57),Z6380,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3614,(R (R Z7285 u52 52) u104 104),Z3614,Z3614⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4881 u76 76) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1542 126),(R (R Z5529 u93 93) u100 100),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6717,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,⟨Z3858,(R (R Z7589 u28 28) u92 92),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3974 u76 76),Z7675,(R u1 Z9 1)⟩,⟨Z770,(R Z4935 u124 124),Z770,Z770⟩,⟨Z1585,(R (R Z5584 u93 93) u124 124),Z1585,Z1585⟩,⟨Z2848,(R (R Z6769 u28 28) u92 92),Z2848,Z2848⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4291,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z942 u20 20),(R Z5194 u93 93),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1814 u100 100),(R Z5830 u124 124),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u126 Z3208 126),Z6935,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4464 u124 124),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1125,Z5321,Z1125,Z1125⟩,⟨(R u106 Z2171 106),Z6188,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3471,(R (R Z7130 u28 28) u92 92),Z3471,Z3471⟩⟩,⟨⟨Z621,(R Z4793 u76 76),Z621,Z621⟩,⟨(R u121 Z1265 121),(R Z5439 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2610 u122 122),Z6472,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3670,(R (R (R Z7360 u28 28) u52 52) u92 92),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4039 u76 76),(R (R Z7735 u28 28) u92 92),(R u65 Z29 65)⟩,⟨(R u1 Z814 1),Z4958,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1641,(R Z5630 u124 124),Z1641,Z1641⟩,⟨Z2917,(R (R Z6819 u28 28) u92 92),Z2917,Z2917⟩⟩,⟨⟨Z290,(R Z4321 u100 100),Z290,Z290⟩,⟨(R u84 Z1009 84),(R Z5218 u117 117),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1897,Z5964,Z1897,Z1897⟩,⟨Z3322,Z6986,Z3322,Z3322⟩⟩,⟨⟨Z443,Z4626,Z443,Z443⟩,⟨(R u71 Z1161 71),Z5344,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2321 u61 61),(R (R Z6256 u28 28) u92 92),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3527,Z7189,Z3527,Z3527⟩⟩,⟨⟨(R u46 Z656 46),(R (R (R Z4814 u76 76) u93 93) u100 100),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R (R Z1337 u92 92) u122 122),Z5482,(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨Z2647,(R (R (R Z6552 u28 28) u92 92) u104 104),Z2647,Z2647⟩,⟨Z3756,(R (R (R Z7448 u28 28) u92 92) u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4100,(R (R (R Z7757 u28 28) u52 52) u92 92),(R u1 Z45 1)⟩,⟨Z864,(R Z4982 u107 107),Z864,Z864⟩,⟨(R u65 Z1692 65),(R (R (R Z5678 u100 100) u107 107) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2956 121),Z6849,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4362 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1046,(R Z5243 u117 117),Z1046,Z1046⟩,⟨(R u7 Z1986 7),Z6032,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3373,Z7042,Z3373,Z3373⟩⟩,⟨⟨(R Z487 u76 76),(R Z4694 u117 117),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1198,(R (R Z5386 u107 107) u117 117),Z1198,Z1198⟩,⟨(R u112 Z2431 112),Z6324,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3575,(R (R Z7254 u28 28) u92 92),Z3575,Z3575⟩⟩,⟨⟨Z692,(R (R Z4841 u76 76) u100 100),Z692,Z692⟩,⟨(R Z1390 u92 92),(R (R Z5512 u93 93) u107 107),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2713 u100 100) u124 124),(R Z6648 u52 52),(R (R Z2713 u100 100) u124 124),(R (R Z2713 u100 100) u124 124)⟩,⟨Z3821,(R (R (R Z7529 u28 28) u52 52) u92 92),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4224,(R Z7806 u52 52),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z902 84),Z5030,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5793 u107 107),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6896 u104 104),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4415 u93 93) u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5290 u124 124),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2049,Z6112,Z2049,Z2049⟩,⟨Z3425,Z7068,Z3425,Z3425⟩⟩,⟨⟨Z548,(R (R Z4749 u76 76) u124 124),Z548,Z548⟩,⟨Z1223,(R (R Z5413 u117 117) u124 124),Z1223,Z1223⟩,⟨(R u121 Z2542 121),Z6404,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3619,Z7296,Z3619,Z3619⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4892 u76 76) u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1547 u93 93),(R (R (R Z5555 u93 93) u107 107) u117 117),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2826,Z6725,Z2826,Z2826⟩,⟨Z3862,(R (R Z7594 u28 28) u92 92),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3987 u76 76),(R (R Z7691 u28 28) u92 92),(R u1 Z16 1)⟩,⟨(R Z782 u48 48),(R Z4940 u100 100),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5594 u100 100) u117 117),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6786,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4297 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z948 84),Z5200,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1819,(R Z5853 u117 117),Z1819,Z1819⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6940,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4484 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1129,(R Z5325 u124 124),Z1129,Z1129⟩,⟨Z2207,Z6204,Z2207,Z2207⟩,⟨Z3489,(R (R (R Z7135 u28 28) u52 52) u92 92),Z3489,Z3489⟩⟩,⟨⟨Z626,(R (R Z4797 u76 76) u124 124),Z626,Z626⟩,⟨(R u121 Z1277 121),(R Z5446 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2625,Z6492,Z2625,Z2625⟩,⟨Z3692,(R (R Z7413 u28 28) u92 92),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4044 u76 76) u124 124),(R (R Z7741 u28 28) u92 92),(R u65 Z33 65)⟩,⟨(R u1 Z825 1),Z4963,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1653 u92 92),(R Z5641 u124 124),(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨(R Z2927 u104 104),Z6832,(R Z2927 u104 104),(R Z2927 u104 104)⟩⟩,⟨⟨Z294,(R Z4335 u107 107),Z294,Z294⟩,⟨(R (R u84 Z1018 84) u92 92),(R (R Z5226 u93 93) u107 107),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R Z1923 u117 117),Z5980,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3333,(R (R (R Z6996 u28 28) u92 92) u104 104),Z3333,Z3333⟩⟩,⟨⟨Z454,(R Z4633 u117 117),Z454,Z454⟩,⟨(R u71 Z1169 71),Z5349,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2344 u110 110),Z6272,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3534,Z7209,Z3534,Z3534⟩⟩,⟨⟨Z663,(R (R Z4821 u76 76) u93 93),Z663,Z663⟩,⟨Z1341,(R Z5486 u124 124),Z1341,Z1341⟩,⟨Z2657,Z6572,Z2657,Z2657⟩,⟨Z3778,(R Z7463 u104 104),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4108 u117 117),(R (R (R Z7766 u28 28) u52 52) u92 92),(R u65 Z65 65)⟩,⟨Z882,Z4988,Z882,Z882⟩,⟨(R u65 Z1700 65),(R (R Z5685 u100 100) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2960 121),(R Z6861 u52 52),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4375 u93 93) u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1072 u117 117),(R Z5252 u100 100),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1993 7),Z6048,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3380,(R Z7048 u104 104),Z3380,Z3380⟩⟩,⟨⟨Z503,(R Z4709 u117 117),Z503,Z503⟩,⟨(R Z1205 u20 20),Z5392,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u112 (R u108 Z2499 108) 112),(R Z6344 u52 52),(R u112 (R u108 Z2499 108) 112),(R u112 (R u108 Z2499 108) 112)⟩,⟨Z3591,(R Z7263 u52 52),Z3591,Z3591⟩⟩,⟨⟨(R Z702 u110 110),(R (R Z4846 u76 76) u100 100),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1461,(R (R Z5517 u93 93) u117 117),Z1461,Z1461⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6668 u52 52),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3828,(R Z7541 u104 104),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4239 u117 117),(R Z7824 u104 104),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z906 84),(R Z5034 u124 124),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1767,(R (R Z5805 u107 107) u124 124),Z1767,Z1767⟩,⟨(R u121 Z3059 121),(R (R Z6907 u28 28) u92 92),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4423 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1107,(R Z5301 u124 124),Z1107,Z1107⟩,⟨(R Z2055 u48 48),Z6128,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z3432,Z7075,Z3432,Z3432⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z4772 u76 76) u100 100),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u84 Z1227 84),(R (R Z5422 u93 93) u107 107),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2560,Z6420,Z2560,Z2560⟩,⟨Z3635,Z7301,Z3635,Z3635⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4898 u76 76) u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u63 Z1557 63),(R (R Z5562 u93 93) u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u63 Z2830 63),Z6736,(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨Z3868,Z7620,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4003 u76 76) u100 100),Z7705,(R u65 Z20 65)⟩,⟨(R u112 Z788 112),Z4947,(R u112 Z788 112),(R u112 Z788 112)⟩,⟨Z1614,(R Z5620 u107 107),Z1614,Z1614⟩,⟨(R (R Z2877 u117 117) u127 127),Z6795,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z247,Z4301,Z247,Z247⟩,⟨Z969,Z5205,Z969,Z969⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R Z5858 u117 117) u124 124),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u126 (R u112 Z3304 112) 126),(R (R Z6961 u28 28) u92 92),(R u126 (R u112 Z3304 112) 126),(R u126 (R u112 Z3304 112) 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4506 u100 100) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1139 7),(R Z5332 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2214 u44 44),Z6224,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3501,(R Z7156 u52 52),Z3501,Z3501⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4804 u76 76) u107 107),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5451 u100 100),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2635 u52 52),Z6512,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3718,Z7428,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4065 u93 93),(R (R Z7747 u28 28) u92 92),(R u1 Z37 1)⟩,⟨(R u65 Z845 65),(R (R Z4970 u93 93) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1657 u92 92),(R Z5647 u117 117),(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨(R u57 Z2939 57),(R (R Z6840 u28 28) u92 92),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z311 7),Z4347,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R (R u84 Z1022 84) u92 92),(R (R Z5231 u93 93) u117 117),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),Z5996,(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨Z3341,Z7016,Z3341,Z3341⟩⟩,⟨⟨(R Z465 u42 42),(R Z4679 u117 117),(R Z465 u42 42),(R Z465 u42 42)⟩,⟨(R u71 Z1175 71),(R Z5357 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R u46 (R (R Z2370 u38 38) u42 42) 46) u48 48),Z6292,(R (R u46 (R (R Z2370 u38 38) u42 42) 46) u48 48),(R (R u46 (R (R Z2370 u38 38) u42 42) 46) u48 48)⟩,⟨Z3550,Z7232,Z3550,Z3550⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4826 u76 76) u100 100),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R Z1365 u28 28),(R Z5497 u124 124),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2662,Z6592,Z2662,Z2662⟩,⟨Z3786,(R Z7474 u104 104),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4115 u124 124),(R Z7774 u52 52),(R u65 Z69 65)⟩,⟨(R Z887 u20 20),(R (R Z4998 u100 100) u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1706,(R (R Z5696 u100 100) u124 124),Z1706,Z1706⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6883 u52 52),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4399 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1076,(R (R Z5256 u100 100) u124 124),Z1076,Z1076⟩,⟨(R u71 Z2016 71),(R (R Z6064 u28 28) u92 92),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3386,Z7057,Z3386,Z3386⟩⟩,⟨⟨Z519,(R Z4724 u124 124),Z519,Z519⟩,⟨(R u84 Z1209 84),Z5403,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u57 Z2512 57),Z6360,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3608,(R Z7276 u52 52),Z3608,Z3608⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4874 u76 76) u107 107) u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5524 u93 93) u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2745 u61 61),(R Z6688 u104 104),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3835,Z7572,Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z159,Z4253,(R Z7852 u52 52),Z159⟩,⟨Z910,(R Z5045 u124 124),Z910,Z910⟩,⟨Z1773,(R (R Z5811 u107 107) u117 117),Z1773,Z1773⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6921,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4447,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1113,(R Z5307 u117 117),Z1113,Z1113⟩,⟨(R u57 Z2099 57),Z6148,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3443,Z7084,Z3443,Z3443⟩⟩,⟨⟨Z599,(R Z4781 u76 76),Z599,Z599⟩,⟨(R u57 Z1239 57),(R (R Z5427 u93 93) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6440,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3647,Z7326,Z3647,Z3647⟩⟩,⟨⟨(R u71 Z746 71),(R Z4923 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u63 Z1562 63),(R (R Z5573 u93 93) u117 117),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u63 Z2834 63),Z6742,(R u63 Z2834 63),(R u63 Z2834 63)⟩,⟨Z3882,(R (R Z7646 u28 28) u92 92),Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3895 u76 76),Z7659,(R u1 Z5 1)⟩,⟨Z758,Z4932,Z758,Z758⟩,⟨(R u63 Z1569 63),(R (R Z5579 u93 93) u124 124),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u63 Z2840 63),Z6757,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u84 Z179 84),(R Z4277 u107 107),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z938 u20 20),(R (R Z5052 u117 117) u124 124),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1790,(R Z5826 u124 124),Z1790,Z1790⟩,⟨(R u126 Z3199 126),(R Z6927 u104 104),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4459,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1121,(R Z5315 u100 100),Z1121,Z1121⟩,⟨(R u121 Z2128 121),Z6176,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3452,(R (R Z7108 u28 28) u92 92),Z3452,Z3452⟩⟩,⟨⟨Z615,(R (R Z4787 u76 76) u100 100),Z615,Z615⟩,⟨(R u57 Z1250 57),Z5435,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2602,Z6460,Z2602,Z2602⟩,⟨Z3663,(R (R Z7355 u28 28) u92 92),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4030 u76 76),(R Z7732 u52 52),(R u65 Z26 65)⟩,⟨(R u112 Z804 112),Z4953,(R u112 Z804 112),(R u112 Z804 112)⟩,⟨Z1634,Z5627,Z1634,Z1634⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z6808 u28 28) u92 92),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4308 u124 124),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u84 Z1003 84),(R Z5213 u107 107),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R Z1893 u38 38),(R (R Z5869 u117 117) u124 124),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z3319,(R (R Z6972 u28 28) u92 92),Z3319,Z3319⟩⟩,⟨⟨Z436,(R Z4603 u107 107),Z436,Z436⟩,⟨(R u7 Z1148 7),(R (R Z5338 u93 93) u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u46 Z2304 46),Z6244,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3521,Z7177,Z3521,Z3521⟩⟩,⟨⟨Z652,(R Z4810 u76 76),Z652,Z652⟩,⟨Z1322,(R (R Z5477 u107 107) u117 117),Z1322,Z1322⟩,⟨Z2644,(R (R Z6536 u28 28) u92 92),Z2644,Z2644⟩,⟨Z3743,(R (R Z7445 u28 28) u92 92),Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4092,(R (R Z7753 u28 28) u92 92),(R u1 Z42 1)⟩,⟨(R u65 Z854 65),(R Z4976 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1668 1),(R (R Z5675 u100 100) u107 107),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z6846 u28 28) u52 52) u92 92),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z319 71),Z4358,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1032,Z5239,Z1032,Z1032⟩,⟨Z1977,Z6020,Z1977,Z1977⟩,⟨Z3357,Z7037,Z3357,Z3357⟩⟩,⟨⟨(R u106 Z484 106),(R Z4687 u124 124),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1191,(R Z5382 u107 107),Z1191,Z1191⟩,⟨(R u63 Z2420 63),(R (R Z6312 u28 28) u92 92),(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3570,(R (R Z7250 u28 28) u92 92),Z3570,Z3570⟩⟩,⟨⟨Z684,(R (R Z4834 u76 76) u117 117),Z684,Z684⟩,⟨Z1386,(R (R Z5504 u117 117) u124 124),Z1386,Z1386⟩,⟨(R u84 Z2696 84),Z6632,(R u84 Z2696 84),(R u84 Z2696 84)⟩,⟨Z3805,(R (R Z7524 u28 28) u92 92),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4199 u93 93),(R Z7785 u52 52),(R u7 (R u1 Z89 1) 7)⟩,⟨Z897,(R Z5024 u107 107),Z897,Z897⟩,⟨(R u106 (R u102 Z1743 102) 106),(R (R (R Z5703 u100 100) u117 117) u124 124),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨(R u57 Z3022 57),Z6892,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4411 u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5286,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2023 71),Z6100,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3415,(R Z7063 u104 104),Z3415,Z3415⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4745 u76 76),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u84 Z1219 84),Z5409,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 Z2524 57),(R Z6384 u104 104),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3615,(R Z7292 u52 52),Z3615,Z3615⟩⟩,⟨⟨(R u7 Z719 7),(R Z4889 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1544 126),(R (R (R Z5530 u93 93) u100 100) u124 124),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2816 126),Z6719,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3859,(R (R Z7590 u28 28) u92 92),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3976 u76 76),(R Z7687 u52 52),(R u1 Z10 1)⟩,⟨Z775,Z4937,Z775,Z775⟩,⟨(R Z1600 u93 93),(R (R Z5589 u100 100) u107 107),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2857,Z6773,Z2857,Z2857⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4292,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z943,Z5195,Z943,Z943⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5832 u117 117),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R (R Z6936 u28 28) u92 92),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4477 u100 100) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1126,Z5322,Z1126,Z1126⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6192,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3472,(R (R Z7131 u28 28) u92 92),Z3472,Z3472⟩⟩,⟨⟨Z623,(R Z4794 u76 76),Z623,Z623⟩,⟨(R u121 Z1270 121),Z5440,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2611 u122 122),(R Z6476 u104 104),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3689,Z7364,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4040 u76 76),(R (R (R Z7736 u28 28) u92 92) u104 104),(R u65 Z30 65)⟩,⟨(R u1 Z817 1),Z4960,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1642,Z5638,Z1642,Z1642⟩,⟨Z2922,Z6823,Z2922,Z2922⟩⟩,⟨⟨(R u102 Z291 102),(R Z4322 u100 100),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u84 Z1012 84),Z5219,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u102 Z1898 102),Z5968,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z3325,Z6991,Z3325,Z3325⟩⟩,⟨⟨Z446,Z4628,Z446,Z446⟩,⟨(R u71 Z1163 71),Z5346,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2332,Z6260,Z2332,Z2332⟩,⟨Z3528,(R (R Z7192 u28 28) u92 92),Z3528,Z3528⟩⟩,⟨⟨Z657,(R (R (R Z4817 u76 76) u93 93) u107 107),Z657,Z657⟩,⟨(R (R Z1338 u92 92) u122 122),Z5483,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2648,(R (R Z6560 u28 28) u92 92),Z2648,Z2648⟩,⟨Z3763,(R (R (R Z7451 u28 28) u52 52) u92 92),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4103,(R (R (R Z7760 u28 28) u92 92) u104 104),(R u65 Z62 65)⟩,⟨Z869,Z4985,Z869,Z869⟩,⟨(R u65 Z1694 65),(R Z5681 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2957 121),Z6850,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4363 u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1047,Z5244,Z1047,Z1047⟩,⟨(R u7 Z1987 7),Z6036,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3375,(R (R Z7043 u28 28) u92 92),Z3375,Z3375⟩⟩,⟨⟨Z493,(R Z4695 u117 117),Z493,Z493⟩,⟨Z1202,(R Z5387 u107 107),Z1202,Z1202⟩,⟨(R (R Z2453 u107 107) u127 127),Z6328,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3578,(R (R (R Z7255 u28 28) u52 52) u92 92),Z3578,Z3578⟩⟩,⟨⟨Z695,(R (R Z4843 u76 76) u100 100),Z695,Z695⟩,⟨(R Z1391 u92 92),(R Z5513 u93 93),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2732,Z6652,Z2732,Z2732⟩,⟨Z3823,Z7533,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4232,(R (R Z7810 u52 52) u104 104),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z903 84),Z5031,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z5802 u107 107),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u57 Z3032 57),Z6900,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4416 u93 93) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1103,Z5298,Z1103,Z1103⟩,⟨(R (R Z2052 u38 38) u48 48),Z6116,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨Z3427,Z7071,Z3427,Z3427⟩⟩,⟨⟨Z551,(R Z4768 u76 76),Z551,Z551⟩,⟨Z1224,(R Z5415 u124 124),Z1224,Z1224⟩,⟨(R u121 Z2547 121),Z6408,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3620,(R (R Z7297 u28 28) u92 92),Z3620,Z3620⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4894 u76 76) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1553,(R (R (R Z5557 u93 93) u107 107) u124 124),Z1553,Z1553⟩,⟨(R u63 Z2827 63),Z6731,(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z3863,(R (R (R Z7595 u28 28) u52 52) u92 92),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3993 u76 76) u93 93),(R (R (R Z7692 u28 28) u92 92) u104 104),(R u1 Z17 1)⟩,⟨(R Z783 u48 48),(R Z4943 u107 107),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R Z1604 u127 127),(R Z5595 u100 100),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2874 u117 117),Z6787,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4298 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z950 84),Z5202,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1822,Z5854,Z1822,Z1822⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6953,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4492 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1132 7),(R Z5327 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2210 u44 44),Z6208,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3491,(R (R Z7136 u28 28) u92 92),Z3491,Z3491⟩⟩,⟨⟨Z629,(R (R Z4799 u76 76) u93 93),Z629,Z629⟩,⟨Z1288,(R Z5448 u100 100),Z1288,Z1288⟩,⟨Z2626,(R (R Z6496 u28 28) u92 92),Z2626,Z2626⟩,⟨Z3694,Z7417,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4055,(R (R Z7742 u28 28) u92 92),(R u65 Z34 65)⟩,⟨(R u1 Z830 1),(R Z4964 u124 124),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1654 u92 92),(R Z5643 u117 117),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R Z2928 u104 104),Z6833,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u7 Z304 7),Z4340,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1019 84),(R Z5227 u93 93),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u102 Z1956 102),Z5984,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z3335,(R (R (R Z6999 u28 28) u52 52) u92 92),Z3335,Z3335⟩⟩,⟨⟨Z461,(R Z4643 u124 124),Z461,Z461⟩,⟨(R u71 Z1171 71),(R Z5350 u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2345 u110 110),(R Z6276 u104 104),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3545,(R (R Z7217 u28 28) u92 92),Z3545,Z3545⟩⟩,⟨⟨(R u46 Z665 46),(R (R (R Z4822 u76 76) u93 93) u117 117),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1358,Z5494,Z1358,Z1358⟩,⟨Z2658,Z6576,Z2658,Z2658⟩,⟨Z3780,Z7468,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4112,(R (R (R Z7768 u28 28) u52 52) u92 92),(R u65 Z66 65)⟩,⟨Z883,(R Z4989 u124 124),Z883,Z883⟩,⟨(R u65 Z1701 65),(R Z5693 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2961 121),(R Z6867 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4385 u93 93) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5253 u100 100),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1995 7),Z6052,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3382,Z7052,Z3382,Z3382⟩⟩,⟨⟨Z514,(R (R Z4715 u117 117) u124 124),Z514,Z514⟩,⟨Z1206,(R Z5393 u117 117),Z1206,Z1206⟩,⟨(R u112 (R (R Z2504 u104 104) u110 110) 112),Z6348,(R u112 (R (R Z2504 u104 104) u110 110) 112),(R u112 (R (R Z2504 u104 104) u110 110) 112)⟩,⟨Z3593,Z7265,Z3593,Z3593⟩⟩,⟨⟨(R Z703 u110 110),(R (R (R Z4847 u76 76) u100 100) u124 124),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5518 u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6672,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3829,Z7546,Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z141,(R Z4240 u117 117),(R (R Z7825 u52 52) u104 104),Z141⟩,⟨Z907,Z5042,Z907,Z907⟩,⟨Z1768,(R (R Z5807 u107 107) u117 117),Z1768,Z1768⟩,⟨(R (R (R Z3069 u107 107) u124 124) u127 127),Z6911,(R (R (R Z3069 u107 107) u124 124) u127 127),(R (R (R Z3069 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4434 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1108,(R Z5303 u117 117),Z1108,Z1108⟩,⟨Z2083,(R (R Z6132 u28 28) u92 92),Z2083,Z2083⟩,⟨Z3433,Z7076,Z3433,Z3433⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4778 u76 76),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1228,(R Z5423 u93 93),Z1228,Z1228⟩,⟨Z2570,Z6424,Z2570,Z2570⟩,⟨Z3642,(R Z7305 u52 52),Z3642,Z3642⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4899 u76 76) u117 117) u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1558,(R Z5563 u93 93),Z1558,Z1558⟩,⟨Z2831,Z6737,Z2831,Z2831⟩,⟨Z3875,(R (R Z7633 u28 28) u92 92),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4014 u76 76) u107 107),(R Z7707 u104 104),(R u65 Z21 65)⟩,⟨(R u112 Z794 112),(R Z4948 u117 117),(R u112 Z794 112),(R u112 Z794 112)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5621 u107 107) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2878,(R (R Z6796 u28 28) u92 92),Z2878,Z2878⟩⟩,⟨⟨Z268,Z4303,Z268,Z268⟩,⟨(R u84 Z997 84),(R Z5206 u124 124),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5860 u124 124),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u126 Z3305 126),Z6964,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4508 u100 100) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1141 7),(R Z5334 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2295,(R Z6228 u52 52),Z2295,Z2295⟩,⟨Z3503,(R Z7161 u52 52),Z3503,Z3503⟩⟩,⟨⟨Z647,(R Z4805 u76 76),Z647,Z647⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5452 u100 100) u124 124),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2637 u52 52),(R Z6516 u104 104),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3722,Z7433,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4068 u93 93),(R (R Z7748 u28 28) u92 92),(R u1 Z38 1)⟩,⟨(R u65 Z847 65),(R Z4971 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1658 u92 92),(R (R Z5648 u117 117) u124 124),(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨(R u57 Z2941 57),(R (R Z6841 u28 28) u92 92),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4350,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1023,(R Z5232 u93 93),Z1023,Z1023⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),Z6000,(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨Z3351,(R Z7017 u104 104),Z3351,Z3351⟩⟩,⟨⟨Z472,Z4681,Z472,Z472⟩,⟨Z1177,(R Z5358 u100 100),Z1177,Z1177⟩,⟨Z2401,Z6296,Z2401,Z2401⟩,⟨Z3563,(R (R Z7238 u28 28) u92 92),Z3563,Z3563⟩⟩,⟨⟨Z679,(R (R Z4829 u76 76) u107 107),Z679,Z679⟩,⟨Z1378,(R Z5499 u117 117),Z1378,Z1378⟩,⟨Z2663,(R Z6596 u52 52),Z2663,Z2663⟩,⟨Z3787,Z7476,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4116 u124 124),(R Z7777 u104 104),(R u65 Z70 65)⟩,⟨(R u84 Z891 84),(R Z4999 u100 100),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1712,(R (R Z5698 u100 100) u117 117),Z1712,Z1712⟩,⟨Z3018,Z6885,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z332 71),(R Z4400 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1077,(R Z5279 u107 107),Z1077,Z1077⟩,⟨(R u71 Z2018 71),Z6068,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3388,(R (R Z7058 u28 28) u92 92),Z3388,Z3388⟩⟩,⟨⟨Z531,(R Z4734 u76 76),Z531,Z531⟩,⟨Z1212,(R Z5404 u117 117),Z1212,Z1212⟩,⟨(R u57 Z2515 57),(R (R Z6364 u28 28) u92 92),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3609,(R Z7278 u104 104),Z3609,Z3609⟩⟩,⟨⟨(R u7 Z710 7),(R Z4877 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1473 u61 61),(R (R Z5526 u93 93) u100 100),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u126 Z2809 126),(R Z6704 u52 52),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3837,(R (R Z7578 u28 28) u92 92),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4255,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z915,(R Z5047 u117 117),Z915,Z915⟩,⟨Z1777,(R (R (R Z5812 u107 107) u117 117) u124 124),Z1777,Z1777⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R Z6922 u28 28) u92 92),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),Z4448,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1114,(R (R Z5308 u117 117) u124 124),Z1114,Z1114⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6152 u104 104),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3445,Z7086,Z3445,Z3445⟩⟩,⟨⟨Z602,(R (R Z4782 u76 76) u124 124),Z602,Z602⟩,⟨(R u57 Z1242 57),(R Z5428 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6444 u52 52),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3649,(R (R Z7333 u28 28) u92 92),Z3649,Z3649⟩⟩,⟨⟨(R u71 Z748 71),Z4924,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u63 Z1563 63),(R Z5574 u93 93),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u63 Z2836 63),(R Z6743 u104 104),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3883,(R (R (R Z7647 u28 28) u92 92) u104 104),Z3883,Z3883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3915,Z7666,(R u1 Z6 1)⟩,⟨Z764,(R Z4933 u117 117),Z764,Z764⟩,⟨Z1574,(R (R Z5581 u93 93) u117 117),Z1574,Z1574⟩,⟨(R u63 Z2842 63),Z6758,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R Z4278 u107 107),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z940 u20 20),(R Z5054 u124 124),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1791,(R Z5828 u117 117),Z1791,Z1791⟩,⟨(R u126 Z3201 126),Z6931,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4460,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1123,(R Z5318 u107 107),Z1123,Z1123⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6180,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3469,(R (R Z7118 u28 28) u92 92),Z3469,Z3469⟩⟩,⟨⟨Z618,(R (R Z4790 u76 76) u107 107),Z618,Z618⟩,⟨(R u57 Z1251 57),Z5437,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2607 u122 122),Z6464,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3665,(R (R Z7356 u28 28) u92 92),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4031 u76 76),(R (R Z7733 u28 28) u92 92),(R u65 Z27 65)⟩,⟨(R Z805 u76 76),(R Z4954 u100 100),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1635,(R Z5628 u117 117),Z1635,Z1635⟩,⟨Z2905,Z6812,Z2905,Z2905⟩⟩,⟨⟨(R u102 Z288 102),(R Z4313 u93 93),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u84 Z1006 84),Z5216,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z1894 u38 38),Z5956,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z3320,Z6973,Z3320,Z3320⟩⟩,⟨⟨Z440,(R (R Z4614 u107 107) u124 124),Z440,Z440⟩,⟨(R u7 Z1149 7),(R Z5340 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2308,Z6248,Z2308,Z2308⟩,⟨Z3522,(R (R Z7178 u28 28) u92 92),Z3522,Z3522⟩⟩,⟨⟨Z653,(R (R Z4811 u76 76) u124 124),Z653,Z653⟩,⟨Z1331,(R Z5478 u107 107),Z1331,Z1331⟩,⟨Z2645,(R (R Z6544 u28 28) u92 92),Z2645,Z2645⟩,⟨Z3746,(R (R Z7446 u28 28) u92 92),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4098,(R (R (R Z7754 u28 28) u92 92) u104 104),(R u1 Z43 1)⟩,⟨(R u65 Z856 65),(R (R Z4977 u93 93) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1672 1),(R (R (R Z5676 u100 100) u107 107) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2954 121),(R (R Z6847 u28 28) u92 92),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4359,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1038,Z5241,Z1038,Z1038⟩,⟨(R u7 Z1981 7),(R Z6024 u52 52),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3359,Z7040,Z3359,Z3359⟩⟩,⟨⟨(R u106 Z485 106),(R Z4688 u124 124),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨Z1196,(R Z5384 u107 107),Z1196,Z1196⟩,⟨(R Z2423 u48 48),Z6316,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3572,(R (R Z7251 u28 28) u92 92),Z3572,Z3572⟩⟩,⟨⟨Z686,(R Z4835 u76 76),Z686,Z686⟩,⟨(R Z1388 u92 92),(R Z5506 u124 124),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u84 Z2699 84),(R Z6636 u104 104),(R u84 Z2699 84),(R u84 Z2699 84)⟩,⟨Z3806,(R (R Z7525 u28 28) u92 92),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4200 u93 93),(R Z7796 u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨Z899,(R (R Z5025 u107 107) u117 117),Z899,Z899⟩,⟨(R u102 Z1744 102),(R (R Z5705 u100 100) u124 124),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6894,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4412 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5288 u117 117),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z2024 u104 104),Z6104,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3422,(R Z7066 u52 52),Z3422,Z3422⟩⟩,⟨⟨(R Z545 u107 107),(R Z4746 u76 76),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u84 Z1220 84),(R Z5410 u124 124),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2535 121),Z6392,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3616,Z7293,Z3616,Z3616⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4890 u76 76) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1545 126),(R (R Z5551 u93 93) u107 107),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6720,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,⟨Z3860,(R (R Z7591 u28 28) u92 92),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3982 u76 76),(R (R Z7688 u28 28) u92 92),(R u1 Z13 1)⟩,⟨Z779,(R Z4938 u93 93),Z779,Z779⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5592 u100 100),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2858,(R (R Z6783 u28 28) u92 92),Z2858,Z2858⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4293,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z945 84),(R Z5196 u100 100),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R Z5833 u117 117) u124 124),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u63 Z3229 63),Z6937,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4478 u100 100) u107 107),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1127,(R Z5323 u117 117),Z1127,Z1127⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R Z6196 u28 28) u92 92),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3473,(R (R (R Z7132 u28 28) u92 92) u104 104),Z3473,Z3473⟩⟩,⟨⟨Z624,(R (R Z4795 u76 76) u117 117),Z624,Z624⟩,⟨(R u121 Z1271 121),(R Z5441 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2612 u122 122),Z6484,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3690,Z7377,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4041 u76 76) u124 124),(R (R (R Z7739 u28 28) u52 52) u92 92),(R u65 Z31 65)⟩,⟨(R u1 Z819 1),Z4961,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1646,(R Z5639 u117 117),Z1646,Z1646⟩,⟨(R Z2925 u104 104),(R (R Z6829 u28 28) u92 92),(R Z2925 u104 104),(R Z2925 u104 104)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4323 u100 100),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u84 Z1015 84),(R Z5222 u93 93),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u102 Z1899 102),Z5972,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z3326,(R (R Z6994 u28 28) u92 92),Z3326,Z3326⟩⟩,⟨⟨Z451,Z4630,Z451,Z451⟩,⟨(R u71 Z1165 71),Z5347,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2336,Z6264,Z2336,Z2336⟩,⟨Z3530,Z7196,Z3530,Z3530⟩⟩,⟨⟨(R u46 Z659 46),(R (R Z4818 u76 76) u93 93),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R Z1339 u122 122),(R Z5484 u117 117),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2649,(R (R (R Z6564 u28 28) u52 52) u92 92),Z2649,Z2649⟩,⟨Z3775,Z7455,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4105 u117 117),(R (R (R (R Z7761 u28 28) u52 52) u92 92) u104 104),(R u65 Z63 65)⟩,⟨Z871,Z4986,Z871,Z871⟩,⟨(R u65 Z1695 65),(R (R Z5683 u100 100) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2958 121),(R Z6851 u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4371 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1049,(R Z5245 u124 124),Z1049,Z1049⟩,⟨(R u7 Z1990 7),Z6040,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3376,Z7046,Z3376,Z3376⟩⟩,⟨⟨Z497,(R Z4703 u124 124),Z497,Z497⟩,⟨(R Z1203 u20 20),(R (R Z5388 u107 107) u124 124),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u112 (R u108 Z2486 108) 112),(R Z6332 u104 104),(R u112 (R u108 Z2486 108) 112),(R u112 (R u108 Z2486 108) 112)⟩,⟨Z3579,(R (R Z7256 u28 28) u92 92),Z3579,Z3579⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4844 u76 76) u100 100),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1392 u92 92),(R Z5515 u93 93),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2735,(R Z6656 u104 104),Z2735,Z2735⟩,⟨Z3826,Z7539,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4235,(R Z7817 u52 52),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z904 84),(R Z5032 u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u106 Z1758 106),(R (R Z5803 u107 107) u117 117),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u57 Z3033 57),Z6903,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4421 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1104,(R Z5299 u117 117),Z1104,Z1104⟩,⟨(R Z2053 u38 38),Z6120,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z3428,(R (R Z7072 u28 28) u92 92),Z3428,Z3428⟩⟩,⟨⟨Z557,(R Z4769 u76 76),Z557,Z557⟩,⟨(R u84 Z1225 84),(R Z5418 u93 93),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2548 121),(R (R Z6412 u28 28) u92 92),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3632,Z7298,Z3632,Z3632⟩⟩,⟨⟨(R u71 Z733 71),(R Z4895 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1554,(R Z5560 u93 93),Z1554,Z1554⟩,⟨Z2828,Z6732,Z2828,Z2828⟩,⟨Z3864,(R (R Z7596 u28 28) u92 92),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4001 u76 76) u100 100),(R (R (R Z7695 u28 28) u52 52) u92 92),(R u1 Z18 1)⟩,⟨(R Z784 u48 48),Z4944,(R Z784 u48 48),(R Z784 u48 48)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5596 u100 100) u124 124),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6788 u104 104),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4299 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z952 84),Z5203,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1825,(R Z5855 u124 124),Z1825,Z1825⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6959,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4498 u100 100) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1135 7),(R (R Z5328 u93 93) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2212 u44 44),Z6212,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3498,Z7139,Z3498,Z3498⟩⟩,⟨⟨Z632,(R Z4800 u76 76),Z632,Z632⟩,⟨Z1296,(R Z5449 u100 100),Z1296,Z1296⟩,⟨Z2632,Z6500,Z2632,Z2632⟩,⟨Z3696,(R Z7418 u104 104),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z35,Z4056,(R (R (R Z7743 u28 28) u92 92) u104 104),Z35⟩,⟨(R u65 Z840 65),(R Z4966 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1655 u92 92),Z5644,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R Z2929 u104 104),(R Z6834 u104 104),(R Z2929 u104 104),(R Z2929 u104 104)⟩⟩,⟨⟨(R u7 Z306 7),Z4345,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z5229 u93 93),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u102 Z1957 102),Z5988,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z3337,Z7003,Z3337,Z3337⟩⟩,⟨⟨(R Z462 u42 42),(R Z4644 u124 124),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u71 Z1172 71),(R (R Z5354 u100 100) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2346 u110 110),Z6284,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3546,Z7221,Z3546,Z3546⟩⟩,⟨⟨(R u46 Z667 46),(R (R Z4823 u76 76) u93 93),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R Z1363 u28 28),(R Z5495 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2660,Z6580,Z2660,Z2660⟩,⟨Z3783,(R Z7469 u104 104),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4113 u124 124),Z7769,(R u65 Z67 65)⟩,⟨Z884,(R (R Z4993 u100 100) u107 107),Z884,Z884⟩,⟨(R u65 Z1703 65),(R (R Z5694 u100 100) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2962 121),Z6873,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4389 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5254 u100 100) u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1996 7),Z6056,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3384,Z7054,Z3384,Z3384⟩⟩,⟨⟨Z515,(R (R Z4716 u117 117) u124 124),Z515,Z515⟩,⟨(R Z1207 u20 20),Z5394,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2507,Z6352,Z2507,Z2507⟩,⟨Z3594,(R Z7267 u104 104),Z3594,Z3594⟩⟩,⟨⟨(R Z704 u110 110),(R (R Z4870 u76 76) u107 107),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5519 u93 93) u124 124),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6680 u104 104),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3830,(R Z7547 u104 104),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z152,(R Z4247 u124 124),(R Z7832 u52 52),Z152⟩,⟨Z908,(R Z5043 u117 117),Z908,Z908⟩,⟨Z1770,(R Z5808 u107 107),Z1770,Z1770⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z6918,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4435 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1110,Z5304,Z1110,Z1110⟩,⟨(R u57 Z2095 57),Z6136,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3437,(R Z7080 u52 52),Z3437,Z3437⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4779 u76 76),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1232,(R Z5425 u93 93),Z1232,Z1232⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6428,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3644,(R (R Z7310 u28 28) u92 92),Z3644,Z3644⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4901 u76 76) u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1559,(R (R Z5564 u93 93) u124 124),Z1559,Z1559⟩,⟨Z2832,(R (R Z6738 u28 28) u92 92),Z2832,Z2832⟩,⟨Z3880,Z7637,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4020 u76 76),Z7712,(R u65 Z22 65)⟩,⟨Z798,Z4949,Z798,Z798⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5622 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2888,Z6798,Z2888,Z2888⟩⟩,⟨⟨(R Z269 u38 38),Z4304,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u84 Z999 84),(R Z5208 u93 93),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1871,(R Z5863 u117 117),Z1871,Z1871⟩,⟨(R u126 (R u112 Z3306 112) 126),Z6965,(R u126 (R u112 Z3306 112) 126),(R u126 (R u112 Z3306 112) 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4590 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1143 7),(R Z5335 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u46 Z2297 46),Z6232,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3505,Z7162,Z3505,Z3505⟩⟩,⟨⟨(R Z649 u93 93),(R Z4807 u76 76),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5473 u107 107),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2640,Z6524,Z2640,Z2640⟩,⟨Z3724,(R (R Z7434 u28 28) u92 92),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4074 u100 100),(R (R (R Z7749 u28 28) u92 92) u104 104),(R u1 Z39 1)⟩,⟨(R u65 Z849 65),(R Z4973 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1659,(R Z5650 u124 124),Z1659,Z1659⟩,⟨(R u57 Z2945 57),(R (R Z6842 u28 28) u92 92),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4352,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1025,(R (R Z5233 u93 93) u124 124),Z1025,Z1025⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),Z6004,(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,⟨Z3352,Z7021,Z3352,Z3352⟩⟩,⟨⟨(R u106 Z473 106),Z4683,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1182,(R (R Z5359 u100 100) u117 117),Z1182,Z1182⟩,⟨(R u63 Z2413 63),Z6300,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3564,Z7242,Z3564,Z3564⟩⟩,⟨⟨Z680,(R Z4830 u76 76),Z680,Z680⟩,⟨Z1379,Z5500,Z1379,Z1379⟩,⟨Z2664,Z6600,Z2664,Z2664⟩,⟨Z3789,Z7478,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4191,(R Z7780 u52 52),(R u65 Z71 65)⟩,⟨(R u84 Z892 84),(R (R Z5000 u100 100) u124 124),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1715,(R Z5699 u100 100),Z1715,Z1715⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6887,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4403 u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1079,(R Z5280 u107 107),Z1079,Z1079⟩,⟨(R u71 Z2019 71),Z6076,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3390,Z7059,Z3390,Z3390⟩⟩,⟨⟨(R Z540 u76 76),(R Z4735 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u84 Z1213 84),Z5405,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u57 Z2516 57),Z6368,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3610,Z7280,Z3610,Z3610⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4879 u76 76) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1539 126),(R (R Z5527 u93 93) u100 100),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z6708,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,⟨Z3840,Z7582,Z3840,Z3840⟩⟩⟩,⟨⟨⟨Z163,Z4263,Z163,Z163⟩,⟨Z917,Z5048,Z917,Z917⟩,⟨Z1779,(R (R Z5814 u107 107) u124 124),Z1779,Z1779⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6923,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4451,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1116,(R Z5310 u124 124),Z1116,Z1116⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6160,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3446,(R (R Z7097 u28 28) u92 92),Z3446,Z3446⟩⟩,⟨⟨Z605,(R Z4784 u76 76),Z605,Z605⟩,⟨(R u57 Z1244 57),(R (R Z5429 u93 93) u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6448,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3651,Z7337,Z3651,Z3651⟩⟩,⟨⟨(R u71 Z749 71),(R Z4925 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1564,(R (R Z5575 u93 93) u124 124),Z1564,Z1564⟩,⟨Z2837,(R Z6746 u52 52),Z2837,Z2837⟩,⟨Z3884,(R (R (R Z7650 u28 28) u52 52) u92 92),Z3884,Z3884⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41119 ok41119)
