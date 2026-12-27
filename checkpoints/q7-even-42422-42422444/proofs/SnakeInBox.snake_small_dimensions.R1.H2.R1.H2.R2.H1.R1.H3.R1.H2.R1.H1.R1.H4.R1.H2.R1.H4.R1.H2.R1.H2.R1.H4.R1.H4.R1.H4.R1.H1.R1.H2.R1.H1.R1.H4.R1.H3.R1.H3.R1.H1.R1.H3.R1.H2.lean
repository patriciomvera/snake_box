import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s35969 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 92368037412904) (lf 90117) (lf 90117)) (node (lf 26940786663433) (lf 8486466143189543338036) (lf 26940786663433) (lf 26940786663433)) (node (lf 12248998395249496195084) (lf 7305793440084505690132) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 7047258153)) (node (node (lf 1187975) (lf 7822230220953321111580) (lf 1187975) (lf 1187975)) (node (lf 3288719399) (lf 1026920778652483638) (lf 3288719399) (lf 3288719399)) (node (lf 5704933397) (lf 8191246169420499304480) (lf 5704933397) (lf 5704933397)) (lf 16175194345)) (node (node (lf 14429708439) (lf 8633850937998068514856) (lf 14429708439) (lf 14429708439)) (node (lf 135802505322647) (lf 8634112170965712289876) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245066907) (lf 8781623061066245931070) (lf 122610245066907) (lf 122610245066907)) (lf 3227927)) (node (node (lf 4228112407) (lf 819749698234925100) (lf 4228112407) (lf 4228112407)) (node (lf 125907840311491) (lf 5903624713299868942348) (lf 125907840311491) (lf 125907840311491)) (lf 15369789635) (lf 3342687))) (node (node (node (lf 2483101701) (lf 954863185621057590) (lf 2483101701) (lf 2483101701)) (node (lf 128104447402149) (lf 8634103146174271488052) (lf 128104447402149) (lf 128104447402149)) (node (lf 5302214727) (lf 7674638250666331865110) (lf 5302214727) (lf 5302214727)) (lf 1630363545429098538)) (node (node (lf 3288473609) (lf 8486322014807327686684) (lf 3288473609) (lf 3288473609)) (node (lf 12819226791) (lf 1026922977675739194) (lf 12819226791) (lf 12819226791)) (node (lf 52232641372183) (lf 8781541981979301953572) (lf 52232641372183) (lf 52232641372183)) (lf 1666396739890462770)) (node (node (lf 87970997764232) (lf 7896026211044618059816) (lf 87970997764232) (lf 87970997764232)) (node (lf 1531963) (lf 1053959968602800214) (lf 1531963) (lf 1531963)) (node (lf 696349) (lf 8781587036667273412678) (lf 696349) (lf 696349)) (lf 3260711)) (node (node (lf 6509830173) (lf 954857687056285740) (lf 6509830173) (lf 6509830173)) (node (lf 8486466157489704943750) (lf 7453160222693544607756) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 127558718603428) (lf 3506539))) (node (node (node (lf 9740061023700435124228) (lf 1035947767908483083) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 90067113590792198824411146) (lf 7896125297933001785398) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8781650092566125297862) (lf 8781695096670051434518) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 7584211023)) (node (node (lf 1204243) (lf 8043735265026314502172) (lf 1204243) (lf 1204243)) (node (lf 132503030849709) (lf 8486484170782192386124) (lf 132503030849709) (lf 132503030849709)) (node (lf 118211661586583) (lf 7674737340853250474026) (lf 118211661586583) (lf 118211661586583)) (lf 16577781943)) (node (node (lf 120407060603027) (lf 8265096200508301541416) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015911309487) (lf 1035953266674679908) (lf 105015911309487) (lf 105015911309487)) (node (lf 122610245099727) (lf 8781650096957661364312) (lf 122610245099727) (lf 122610245099727)) (lf 3309881)) (node (node (lf 55528894308389) (lf 8264961099116549947444) (lf 55528894308389) (lf 55528894308389)) (node (lf 7046995977) (lf 7969786150348663422988) (lf 7046995977) (lf 7046995977)) (lf 135805726957799) (lf 3408249))) (node (node (node (lf 112711552868493) (lf 7527028272577902870556) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055082509) (lf 8486466144289054965814) (lf 26941055082509) (lf 26941055082509)) (node (lf 1080978823360118928) (lf 7305703374689027883040) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 1080995317913796814)) (node (node (lf 117110136283283) (lf 1008892086491807772) (lf 117110136283283) (lf 117110136283283)) (node (lf 1482805) (lf 8412679184486756958292) (lf 1482805) (lf 1482805)) (node (lf 66526963769431) (lf 8781541988576371720240) (lf 66526963769431) (lf 66526963769431)) (lf 3383707)) (node (node (lf 88521223397517) (lf 1035920281325846568) (lf 88521223397517) (lf 88521223397517)) (node (lf 5033746499) (lf 7453367386077380771848) (lf 5033746499) (lf 5033746499)) (lf 123710025179297) (lf 3342663)) (node (node (lf 88859811120685952419553286) (lf 8412634130898297126964) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 120410282221763) (lf 8559982885914686996500) (lf 120410282221763) (lf 120410282221763)) (lf 9076843046387410583718) (lf 116557292929035)))) (node (node (node (node (lf 155659) (lf 819754097288069172) (lf 155659) (lf 155659)) (node (lf 57727112241161) (lf 8265123228703135580212) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912724033677) (lf 8560262109091584475156) (lf 114912724033677) (lf 114912724033677)) (lf 8121032745)) (node (node (lf 1302663) (lf 8412526031313100505116) (lf 1302663) (lf 1302663)) (node (lf 4228243499) (lf 1080963974181027894) (lf 4228243499) (lf 4228243499)) (node (lf 119311307530389) (lf 8191291205416773091360) (lf 119311307530389) (lf 119311307530389)) (lf 16175194289)) (node (node (lf 118209782210711) (lf 7527082322370501181480) (lf 118209782210711) (lf 118209782210711)) (node (lf 135252682399894) (lf 1053958869091172436) (lf 135252682399894) (lf 135252682399894)) (node (lf 122060489244826) (lf 8560181070686570725444) (lf 122060489244826) (lf 122060489244826)) (lf 3162395)) (node (node (lf 10805829783) (lf 8264979109117012951084) (lf 10805829783) (lf 10805829783)) (node (lf 125358017388738) (lf 6493920523659648335884) (lf 125358017388738) (lf 125358017388738)) (lf 1053968771944571074) (lf 3424613))) (node (node (node (lf 4630814725) (lf 1035930175722176523) (lf 4630814725) (lf 4630814725)) (node (lf 97318121808009) (lf 8855473082258443518004) (lf 97318121808009) (lf 97318121808009)) (node (lf 7449731143) (lf 7305793441184017317910) (lf 7449731143) (lf 7449731143)) (lf 131407411962027)) (node (node (lf 5436219409) (lf 7822257242551085383708) (lf 5436219409) (lf 5436219409)) (node (lf 1450033) (lf 8043735291414593568844) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215052822) (lf 8560145025396877279270) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 16510632146)) (node (node (lf 118757994446984) (lf 8486322021404397453352) (lf 118757994446984) (lf 118757994446984)) (node (lf 1414164371814563866) (lf 1008926171352268890) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6510338139) (lf 8560289158177139441734) (lf 6510338139) (lf 6510338139)) (lf 3244331)) (node (node (lf 123705863954589) (lf 981879284820557868) (lf 123705863954589) (lf 123705863954589)) (node (lf 4765294601) (lf 7231844329804901122060) (lf 4765294601) (lf 4765294601)) (lf 1892455) (lf 3342703))) (node (node (node (lf 221195) (lf 1035953265466703883) (lf 221195) (lf 221195)) (node (lf 129204361732267) (lf 8855355989767643299894) (lf 129204361732267) (lf 129204361732267)) (node (lf 7583965261) (lf 7305703371390492999706) (lf 7583965261) (lf 7583965261)) (lf 7449960527)) (node (node (lf 10403094675) (lf 8634031075386093895708) (lf 10403094675) (lf 10403094675)) (node (lf 132503030833297) (lf 8412724216084984234060) (lf 132503030833297) (lf 132503030833297)) (node (lf 135804116066455) (lf 8560262121186212380714) (lf 135804116066455) (lf 135804116066455)) (lf 7449862207)) (node (node (lf 120409073868947) (lf 954855488033030184) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015844192414) (lf 1080990362460094566) (lf 105015844192414) (lf 105015844192414)) (lf 1008928926708973726) (lf 3473723)) (node (node (lf 125905692598437) (lf 8855256909476329340980) (lf 125905692598437) (lf 125905692598437)) (node (lf 7047159817) (lf 7305793435686459179020) (lf 7047159817) (lf 7047159817)) (lf 135805324288167) (lf 3539321))) (node (node (node (lf 112161729937549) (lf 8412471988117571960860) (lf 112161729937549) (lf 112161729937549)) (node (lf 1351106279510409228) (lf 8265123229802647207990) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5839167571) (lf 8781442900588476366880) (lf 5839167571) (lf 5839167571)) (lf 1080995317645164718)) (node (node (lf 117110136348821) (lf 8634112140179386712092) (lf 117110136348821) (lf 117110136348821)) (node (lf 1387137825643986964) (lf 8265123246295321624660) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 8120901717) (lf 8191327243009885143088) (lf 8120901717) (lf 8120901717)) (lf 3293449)) (node (node (lf 87971467575444) (lf 7527082324569524437036) (lf 87971467575444) (lf 87971467575444)) (node (lf 15235326147) (lf 8781532959386884407304) (lf 15235326147) (lf 15235326147)) (lf 15101272273) (lf 3293515)) (node (node (lf 127005875314855) (lf 918833288083767348) (lf 127005875314855) (lf 127005875314855)) (node (lf 129207314768067) (lf 8560009907512451268628) (lf 129207314768067) (lf 129207314768067)) (lf 62129454243941) (lf 819740903148535836)))) (node (node (node (node (lf 548883) (lf 981883683873701940) (lf 548883) (lf 548883)) (node (lf 2751766537) (lf 8855419039062914973748) (lf 2751766537) (lf 2751766537)) (node (lf 114362968260748) (lf 7969714098252183502870) (lf 114362968260748) (lf 114362968260748)) (lf 132506789388457)) (node (node (lf 1695903) (lf 810733702887145500) (lf 1695903) (lf 1695903)) (node (lf 7449600047) (lf 918836586618650682) (lf 7449600047) (lf 7449600047)) (node (lf 118761551708308) (lf 8781623044573571514400) (lf 118761551708308) (lf 118761551708308)) (lf 132506789224625)) (node (node (lf 14563860629) (lf 8264952085320225423400) (lf 14563860629) (lf 14563860629)) (node (lf 8120623157) (lf 8634058128869695373398) (lf 8120623157) (lf 8120623157)) (node (lf 794715) (lf 8781587035567761784900) (lf 794715) (lf 794715)) (lf 3293467)) (node (node (lf 12819095707) (lf 7822338316140471222316) (lf 12819095707) (lf 12819095707)) (node (lf 6912925767) (lf 7453151215494289850380) (lf 6912925767) (lf 6912925767)) (lf 1603338648727339044) (lf 3359079))) (node (node (node (lf 319495) (lf 1026937272333533268) (lf 319495) (lf 319495)) (node (lf 792726454291169416) (lf 1080962874669400116) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14966989007) (lf 8781532967083465801750) (lf 14966989007) (lf 14966989007)) (lf 130857656139946)) (node (node (lf 14026940557) (lf 7822338307344378200092) (lf 14026940557) (lf 14026940557)) (node (lf 62125695672361) (lf 8634031101774372962380) (lf 62125695672361) (lf 62125695672361)) (node (lf 122610110881991) (lf 8560262118987189125158) (lf 122610110881991) (lf 122610110881991)) (lf 8121147479)) (node (node (lf 50031738740763) (lf 8264979106917989695528) (lf 50031738740763) (lf 50031738740763)) (node (lf 12752216218) (lf 1053962167626055770) (lf 12752216218) (lf 12752216218)) (node (lf 6376054863) (lf 8781587038866296668234) (lf 6376054863) (lf 6376054863)) (lf 3391789)) (node (node (lf 15100813457) (lf 1035922480349102124) (lf 15100813457) (lf 15100813457)) (node (lf 7047159879) (lf 7969732107153134878732) (lf 7047159879) (lf 7047159879)) (lf 61029808136231) (lf 3457393))) (node (node (node (lf 24740957921293) (lf 126452897874022) (lf 24740957921293) (lf 24740957921293)) (node (lf 128654538801323) (lf 8265096208204882935862) (lf 128654538801323) (lf 128654538801323)) (node (lf 123709085573325) (lf 7674737332057157451802) (lf 123709085573325) (lf 123709085573325)) (lf 110620845065368920025317422)) (node (node (lf 14161240211) (lf 8265123215508996046876) (lf 14161240211) (lf 14161240211)) (node (lf 8855234388183685070992) (lf 8634112166567665778764) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 9076770979996205891734) (lf 8191210149419573297200) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 210014103650366)) (node (node (lf 981886983818403986) (lf 8634058103580927934504) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 516145) (lf 6494001586253917896712) (lf 516145) (lf 516145)) (lf 1843297) (lf 3408193)) (node (node (lf 125355869667493) (lf 8412553066105004310580) (lf 125355869667493) (lf 125355869667493)) (node (lf 58829979623499) (lf 8191246158425383026700) (lf 58829979623499) (lf 58829979623499)) (lf 127008828350631) (lf 3359103))) (node (node (node (lf 647185) (lf 6862963500321660567580) (lf 647185) (lf 647185)) (node (lf 97318390243469) (lf 8412724203990356328502) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916739) (lf 8781505950983259668512) (lf 14295916739) (lf 14295916739)) (lf 62129856913457)) (node (node (lf 10256777031044682629126) (lf 1053928082765594652) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12148048020) (lf 8855419056655101018196) (lf 12148048020) (lf 12148048020)) (node (lf 15101272279) (lf 8781695110963702595632) (lf 15101272279) (lf 15101272279)) (lf 3162383)) (node (node (lf 1302559) (lf 8264952087519248678956) (lf 1302559) (lf 1302559)) (node (lf 14161633475) (lf 8781541966586139164680) (lf 14161633475) (lf 14161633475)) (lf 1013431976446263456) (lf 3342673)) (node (node (lf 1035927981128999046) (lf 8412670159695316156468) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1053962173263995074) (lf 7010555462912068419604) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 7584161895) (lf 1035913685262712860)))) (node (node (node (node (lf 1597575) (lf 1053941275965161479) (lf 1597575) (lf 1597575)) (node (lf 57727649128457) (lf 8634085131775761973300) (lf 57727649128457) (lf 57727649128457)) (node (lf 5436465227) (lf 6494019608349008805910) (lf 5436465227) (lf 5436465227)) (lf 131957033566376)) (node (node (lf 1140957193) (lf 7896026204447548293148) (lf 1140957193) (lf 1140957193)) (node (lf 16040468655) (lf 954865383637680186) (lf 16040468655) (lf 16040468655)) (node (lf 52232775721043) (lf 7969786163542802956324) (lf 52232775721043) (lf 52232775721043)) (lf 974899)) (node (node (lf 10805747849) (lf 8855247895680004816936) (lf 10805747849) (lf 10805747849)) (node (lf 991285) (lf 1008923972329013334) (lf 991285) (lf 991285)) (node (lf 794709) (lf 7674755370644922777670) (lf 794709) (lf 794709)) (lf 3195173)) (node (node (lf 14966841503) (lf 8043735273822407524396) (lf 14966841503) (lf 14966841503)) (node (lf 963883583311200390) (lf 8559955859918876213260) (lf 963883583311200390) (lf 963883583311200390)) (lf 128108474425541) (lf 3359083))) (node (node (node (lf 1368199) (lf 116557293224020) (lf 1368199) (lf 1368199)) (node (lf 1044931881915941000) (lf 8412553067204515938358) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 16040714443) (lf 7674755344256643710998) (lf 16040714443) (lf 16040714443)) (lf 1957999)) (node (node (lf 11879587985) (lf 8486421093999130017820) (lf 11879587985) (lf 11879587985)) (node (lf 62125695639569) (lf 8634040108973627719756) (lf 62125695639569) (lf 62125695639569)) (node (lf 119311441649815) (lf 7674638261661448142890) (lf 119311441649815) (lf 119311441649815)) (lf 974903)) (node (node (lf 87421711769747) (lf 8412634124301227360296) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228341815) (lf 1035951067651424352) (lf 4228341815) (lf 4228341815)) (node (lf 123710025195727) (lf 8560262142076933308496) (lf 123710025195727) (lf 123710025195727)) (lf 3375413)) (node (node (lf 2886000675) (lf 7527091336166825705524) (lf 2886000675) (lf 2886000675)) (node (lf 7047094341) (lf 7010555458514021908492) (lf 7047094341) (lf 7047094341)) (lf 108203214782563847118569510) (lf 3424627))) (node (node (node (lf 81000833945388945089052676) (lf 131949449314315) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1417261) (lf 8855392018564662329398) (lf 1417261) (lf 1417261)) (node (lf 132505178579089) (lf 6494019613846566944800) (lf 132505178579089) (lf 132505178579089)) (lf 132507192058063)) (node (node (lf 12147925139) (lf 8855419025868775440412) (lf 12147925139) (lf 12147925139)) (node (lf 3691421747) (lf 1053954471044661324) (lf 3691421747) (lf 3691421747)) (node (lf 53332287348821) (lf 7674728336952530599984) (lf 53332287348821) (lf 53332287348821)) (lf 3227907)) (node (node (lf 18143888236557) (lf 8486529186987256873000) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926021586976) (lf 8560081958509419560968) (lf 175926021586976) (lf 175926021586976)) (lf 6510288977) (lf 3211591)) (node (node (lf 1368103) (lf 7822338320538517733428) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385855918090) (lf 8560262104693537964044) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 135805189808295) (lf 3473791))) (node (node (node (lf 385055) (lf 8486276978811053899804) (lf 385055) (lf 385055)) (node (lf 95119165653132) (lf 1008906380142968886) (lf 95119165653132) (lf 95119165653132)) (node (lf 14430134419) (lf 8191237162221244547104) (lf 14430134419) (lf 14430134419)) (lf 1657386792662138928)) (node (node (lf 10671546515) (lf 7822194198753371848744) (lf 10671546515) (lf 10671546515)) (node (lf 3691307031) (lf 1008922872817385556) (lf 3691307031) (lf 3691307031)) (node (lf 6376087627) (lf 8781541996272953114686) (lf 6376087627) (lf 6376087627)) (lf 3293455)) (node (node (lf 6375612447) (lf 810742498980167724) (lf 6375612447) (lf 6375612447)) (node (lf 5704884293) (lf 8560262102494514708488) (lf 5704884293) (lf 5704884293)) (lf 6778806307) (lf 3424599)) (node (node (lf 2751782949) (lf 954862085102796852) (lf 2751782949) (lf 2751782949)) (node (lf 44535388921869) (lf 7969786154746709934100) (lf 44535388921869) (lf 44535388921869)) (lf 7584161893) (lf 85769960259595))))) (node (node (node (node (node (lf 155653) (lf 954857688062918700) (lf 155653) (lf 155653)) (node (lf 57727649128487) (lf 8634040095779488186420) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912724082885) (lf 7674737328758622568468) (lf 114912724082885) (lf 114912724082885)) (lf 8121098345)) (node (node (lf 1302673) (lf 7896017197248293535772) (lf 1302673) (lf 1302673)) (node (lf 4228259887) (lf 8855473083357955145782) (lf 4228259887) (lf 4228259887)) (node (lf 5704818709) (lf 8781541979780278698016) (lf 5704818709) (lf 5704818709)) (lf 132507192074449)) (node (node (lf 14429905047) (lf 774711502937882664) (lf 14429905047) (lf 14429905047)) (node (lf 135801968320663) (lf 8855473099850629562452) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610245001371) (lf 8560289153779092930622) (lf 122610245001371) (lf 122610245001371)) (lf 3277079)) (node (node (lf 6375596055) (lf 7527109346167288709164) (lf 6375596055) (lf 6375596055)) (node (lf 125908377182403) (lf 6051198665889813790732) (lf 125908377182403) (lf 125908377182403)) (lf 15772475619) (lf 3514795))) (node (node (node (lf 4630585349) (lf 981884783385329718) (lf 4630585349) (lf 4630585349)) (node (lf 97318121824393) (lf 8855464075059188760628) (lf 97318121824393) (lf 97318121824393)) (node (lf 6375989323) (lf 7969786155846221561878) (lf 6375989323) (lf 6375989323)) (lf 1630363545428901930)) (node (node (lf 5435957257) (lf 8633895967397272535068) (lf 5435957257) (lf 5435957257)) (node (lf 16040452263) (lf 1035930176930496570) (lf 16040452263) (lf 16040452263)) (node (lf 103367511432038939215151174) (lf 8781623046772594769956) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2023651)) (node (node (lf 972865490509791368) (lf 8043600163634562908200) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 34638576050203) (lf 1080981566367072342) (lf 34638576050203) (lf 34638576050203)) (node (lf 630813) (lf 8191327255104513048646) (lf 630813) (lf 630813)) (lf 3309863)) (node (node (lf 6509830161) (lf 8043744281021662281772) (lf 6509830161) (lf 6509830161)) (node (lf 5436399685) (lf 7674521151578461880332) (lf 5436399685) (lf 5436399685)) (lf 1044961022799544484) (lf 3539307))) (node (node (node (lf 11342585993) (lf 119855828107354) (lf 11342585993) (lf 11342585993)) (node (lf 90068884478223274941366282) (lf 8043699250522946633782) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1712209) (lf 7305631313796454940698) (lf 1712209) (lf 1712209)) (lf 7584210991)) (node (node (lf 1543675923) (lf 8265096193911231774748) (lf 1543675923) (lf 1543675923)) (node (lf 132503030849705) (lf 8634058123372137234508) (lf 132503030849705) (lf 132503030849705)) (node (lf 135804653068487) (lf 8781541985277836836906) (lf 135804653068487) (lf 135804653068487)) (lf 16577650871)) (node (node (lf 120409073885339) (lf 8412670153098246389800) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911309471) (lf 1053967665184194660) (lf 105015911309471) (lf 105015911309471)) (node (lf 122610245099679) (lf 8781695132953935151192) (lf 122610245099679) (lf 122610245099679)) (lf 3359035)) (node (node (lf 55528894341157) (lf 8412535051706494795828) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047159889) (lf 8560081960708442816524) (lf 7047159889) (lf 7047159889)) (lf 131407277777095) (lf 3424633))) (node (node (node (lf 112711552966797) (lf 7822176177757792567324) (lf 112711552966797) (lf 112711552966797)) (node (lf 1351106279510458404) (lf 8634040096878999814198) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1080987069898670224) (lf 7674638256163890004000) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 1080995317913796782)) (node (node (lf 12147990677) (lf 8486529180390187106332) (lf 12147990677) (lf 12147990677)) (node (lf 3557187621) (lf 8634040113371674230868) (lf 3557187621) (lf 3557187621)) (node (lf 8120901719) (lf 7969903263730184568880) (lf 8120901719) (lf 8120901719)) (lf 3178761)) (node (node (lf 86322065875085) (lf 1053934679835361320) (lf 86322065875085) (lf 86322065875085)) (node (lf 13356277955) (lf 7674728314962298044424) (lf 13356277955) (lf 13356277955)) (lf 15101321425) (lf 3457353)) (node (node (lf 88859811120685952352403462) (lf 8486421107193269551156) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129206375243971) (lf 7231844334202947633172) (lf 129206375243971) (lf 129206375243971)) (lf 9076870068535266164902) (lf 126452897726475)))) (node (node (node (node (lf 286731) (lf 918833289090400308) (lf 286731) (lf 286731)) (node (lf 3288670245) (lf 8412697181293080428596) (lf 3288670245) (lf 3288670245)) (node (lf 114362968260804) (lf 6493974572352735019030) (lf 114362968260804) (lf 114362968260804)) (lf 132506789404901)) (node (node (lf 1433735) (lf 8486313007608072929308) (lf 1433735) (lf 1433735)) (node (lf 7449468971) (lf 8043699252721969889338) (lf 7449468971) (lf 7449468971)) (node (lf 117112149942421) (lf 8560226086891635212320) (lf 117112149942421) (lf 117112149942421)) (lf 132507191877809)) (node (node (lf 7896026205551422750854) (lf 7822230227550390878248) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135252212498582) (lf 1080980466855444564) (lf 135252212498582) (lf 135252212498582)) (node (lf 122060489179290) (lf 8781541999571487998020) (lf 122060489179290) (lf 122060489179290)) (lf 3195163)) (node (node (lf 12819112095) (lf 8486340038001930223660) (lf 12819112095) (lf 12819112095)) (node (lf 125358554259650) (lf 7010429357724455305228) (lf 125358554259650) (lf 125358554259650)) (lf 1876069) (lf 3457381))) (node (node (node (lf 1105927) (lf 1035940071326973963) (lf 1105927) (lf 1105927)) (node (lf 128104984289445) (lf 1035926878395613236) (lf 128104984289445) (lf 128104984289445)) (node (lf 7449862223) (lf 7453367393773962166294) (lf 7449862223) (lf 7449862223)) (lf 131407411765419)) (node (node (lf 9731940489) (lf 8043618171436002656284) (lf 9731940489) (lf 9731940489)) (node (lf 7583703087) (lf 8265096220299510841420) (lf 7583703087) (lf 7583703087)) (node (lf 122610110882003) (lf 7969876236634862157862) (lf 122610110882003) (lf 122610110882003)) (lf 2023543)) (node (node (lf 118757994430600) (lf 8855256902879259574312) (lf 118757994430600) (lf 118757994430600)) (node (lf 1414162721943142426) (lf 1026940569861783642) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6510338135) (lf 8781650087062056714310) (lf 6510338135) (lf 6510338135)) (lf 3260715)) (node (node (lf 10805813393) (lf 8486511174787770613804) (lf 10805813393) (lf 10805813393)) (node (lf 5973352519) (lf 7305631306099873546252) (lf 5973352519) (lf 5973352519)) (lf 61029942616135) (lf 3375473))) (node (node (node (lf 352267) (lf 125353386246244) (lf 352267) (lf 352267)) (node (lf 129205167038635) (lf 918834387595395126) (lf 129205167038635) (lf 129205167038635)) (node (lf 7584096337) (lf 7969786158045244817434) (lf 7584096337) (lf 7584096337)) (lf 7449960495)) (node (node (lf 14161191059) (lf 8855392004271011168284) (lf 14161191059) (lf 14161191059)) (node (lf 132503030800529) (lf 1008918474770874444) (lf 132503030800529) (lf 132503030800529)) (node (lf 9076798002144061571270) (lf 8781623050071129653290) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 210014640652382)) (node (node (lf 837756402579759250) (lf 963862687287787560) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105015844126878) (lf 1080992561483350122) (lf 105015844126878) (lf 105015844126878)) (lf 1008928926708908190) (lf 3522875)) (node (node (lf 125906229469349) (lf 819754096281436212) (lf 125906229469349) (lf 125906229469349)) (node (lf 12101532535098593296452) (lf 8560172032700990390284) (lf 12101532535098593296452) (lf 12101532535098593296452)) (lf 128108608413863) (lf 3187075))) (node (node (node (lf 112161730035853) (lf 756690507358601244) (lf 112161730035853) (lf 112161730035853)) (node (lf 97318390292645) (lf 8412697182392592056374) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107619411) (lf 7969849211738563002400) (lf 6107619411) (lf 6107619411)) (lf 1076488969238724782)) (node (node (lf 954862087519248530) (lf 8855473069064303984668) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1482916) (lf 8412697198885266473044) (lf 1482916) (lf 1482916)) (node (lf 8120967257) (lf 8560262124484747264048) (lf 8120967257) (lf 8120967257)) (lf 3178765)) (node (node (lf 87971467575436) (lf 7822230229749414133804) (lf 87971467575436) (lf 87971467575436)) (node (lf 13624729795) (lf 7674737322161552801800) (lf 13624729795) (lf 13624729795)) (lf 123709622460577) (lf 3342667)) (node (node (lf 127005875364007) (lf 7896161325630509187124) (lf 127005875364007) (lf 127005875364007)) (node (lf 981897982156300482) (lf 6494019607249497178132) (lf 981897982156300482) (lf 981897982156300482)) (lf 66527500755045) (lf 954848891969896476)))) (node (node (node (node (lf 548899) (lf 1008905281637974068) (lf 548899) (lf 548899)) (node (lf 57727112224777) (lf 981883682867068980) (lf 57727112224777) (lf 57727112224777)) (node (lf 112713499443340) (lf 8191075027137100775446) (lf 112713499443340) (lf 112713499443340)) (lf 131957033582820)) (node (node (lf 1695919) (lf 6863008536317934354460) (lf 1695919) (lf 1695919)) (node (lf 11879702699) (lf 8043735281518988918842) (lf 11879702699) (lf 11879702699)) (node (lf 117112082825364) (lf 8560289137286418513952) (lf 117112082825364) (lf 117112082825364)) (lf 16174948529)) (node (node (lf 10805764233) (lf 8412526037910170271784) (lf 10805764233) (lf 10805764233)) (node (lf 450601) (lf 981902374564741206) (lf 450601) (lf 450601)) (node (lf 745557) (lf 8191327254005001420868) (lf 745557) (lf 745557)) (lf 3326235)) (node (node (lf 14966579355) (lf 8043699245025388494892) (lf 14966579355) (lf 14966579355)) (node (lf 98531217821735768159698950) (lf 7674512144379207122956) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 13134550210374361710628) (lf 3408231))) (node (node (node (lf 581639) (lf 1035944471588290644) (lf 581639) (lf 581639)) (node (lf 1044931881915957412) (lf 7822257256844736544822) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 16040730831) (lf 7674737329858134196246) (lf 16040730831) (lf 16040730831)) (lf 130857655943338)) (node (node (lf 10805715081) (lf 7896125283639350624284) (lf 10805715081) (lf 10805715081)) (node (lf 7583703085) (lf 8855392030659290234956) (lf 7583703085) (lf 7583703085)) (node (lf 135804653084887) (lf 7010555475006696325162) (lf 135804653084887) (lf 135804653084887)) (lf 8121147447)) (node (node (lf 85231410240267290920763402) (lf 837761897721184296) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12550750362) (lf 1080983765390327898) (lf 12550750362) (lf 12550750362)) (node (lf 6376054815) (lf 8191327257303536304202) (lf 6376054815) (lf 6376054815)) (lf 3440941)) (node (node (lf 1008894837821505680) (lf 1053936878858616876) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 5973270537) (lf 6494019602851450667020) (lf 5973270537) (lf 5973270537)) (lf 108203214782563847118798918) (lf 3482023))) (node (node (node (lf 24740957888517) (lf 126451891093515) (lf 24740957888517) (lf 24740957888517)) (node (lf 1053944579064430763) (lf 8412670160794827784246) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 132505178595533) (lf 8191327230915257237530) (lf 132505178595533) (lf 132505178595533)) (lf 132507192090855)) (node (node (lf 945840594210685075) (lf 8412697168098940895260) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 1080961229026328720) (lf 8855473095452583051340) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9076798002144061472918) (lf 8560145030894435418160) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1974497)) (node (node (lf 981886983952621714) (lf 981877085797302312) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 516129) (lf 8560036922513145774088) (lf 516129) (lf 516129)) (lf 6510338137) (lf 3440961)) (node (node (lf 125356406538405) (lf 8486340042399976734772) (lf 125356406538405) (lf 125356406538405)) (node (lf 58829979639883) (lf 8781541968785162420236) (lf 58829979639883) (lf 58829979639883)) (lf 135805726941383) (lf 3383707))) (node (node (node (lf 253963) (lf 7822194192156302082076) (lf 253963) (lf 253963)) (node (lf 792728653582860428) (lf 8486511180285328752694) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295916691) (lf 7305793446681575456800) (lf 14295916691) (lf 14295916691)) (lf 62129856716849)) (node (node (lf 10256777044238822162438) (lf 1080949680529866780) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1499191) (lf 981901275053113428) (lf 1499191) (lf 1499191)) (node (lf 15101272277) (lf 7674737351848366751806) (lf 15101272277) (lf 15101272277)) (lf 3211535)) (node (node (lf 2214846491) (lf 8412526040109193527340) (lf 2214846491) (lf 2214846491)) (node (lf 15235375299) (lf 7969930263337716285448) (lf 15235375299) (lf 15235375299)) (lf 1859683) (lf 3391829)) (node (node (lf 1035927981531652230) (lf 8486457135990288580660) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1053962173398212802) (lf 7231916391796985692180) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 8121032807) (lf 1035913683047514123)))) (node (node (node (node (lf 1597587) (lf 1053941277911760948) (lf 1597587) (lf 1597587)) (node (lf 7046766601) (lf 8855446060660679245876) (lf 7046766601) (lf 7046766601)) (node (lf 5436465223) (lf 8781415873493153955862) (lf 5436465223) (lf 5436465223)) (lf 1925227)) (node (node (lf 2214731789) (lf 8043600157037493141532) (lf 2214731789) (lf 2214731789)) (node (lf 11745452199) (lf 963872582892437562) (lf 11745452199) (lf 11745452199)) (node (lf 52232775721031) (lf 8560081973902582349860) (lf 52232775721031) (lf 52232775721031)) (lf 811091)) (node (node (lf 14563942549) (lf 810740299956912168) (lf 14563942549) (lf 14563942549)) (node (lf 8120606761) (lf 1026938370838528086) (lf 8120606761) (lf 8120606761)) (node (lf 794701) (lf 7969930297422576746566) (lf 794701) (lf 794701)) (lf 3162407)) (node (node (lf 8191210140627843104918) (lf 8265096202707324796972) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1035941177349128326) (lf 8781316788803793485836) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 125909316706469) (lf 3391851))) (node (node (node (lf 1630343) (lf 1008923973335646294) (lf 1630343) (lf 1630343)) (node (lf 1400875) (lf 8633913996089433210934) (lf 1400875) (lf 1400875)) (node (lf 14966972615) (lf 8560226081394077073430) (lf 14966972615) (lf 14966972615)) (lf 62129856929895)) (node (node (lf 14027071633) (lf 8633995046589074866204) (lf 14027071633) (lf 14027071633)) (node (lf 7583703057) (lf 8855401037858544992332) (lf 7583703057) (lf 7583703057)) (node (lf 135804250415255) (lf 7969786166841337839658) (lf 135804250415255) (lf 135804250415255)) (lf 7986798679)) (node (node (lf 102815008792731) (lf 918826691014000680) (lf 102815008792731) (lf 102815008792731)) (node (lf 516155) (lf 1053965466160939104) (lf 516155) (lf 516155)) (node (lf 123710025195679) (lf 8781623070961850581072) (lf 123710025195679) (lf 123710025195679)) (lf 3391797)) (node (node (lf 1351717) (lf 7822239241346715402292) (lf 1351717) (lf 1351717)) (node (lf 5436383241) (lf 7231916387398939181068) (lf 5436383241) (lf 5436383241)) (lf 131407277777123) (lf 3473779))) (node (node (node (lf 81000834017446539126980612) (lf 6346436651858344083484) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055131685) (lf 954863184614424630) (lf 26941055131685) (lf 26941055131685)) (node (lf 132506252353681) (lf 8781415878990712094752) (lf 132506252353681) (lf 132506252353681)) (lf 132507192058031)) (node (node (lf 14295408787) (lf 981870488727535644) (lf 14295408787) (lf 14295408787)) (node (lf 3959857203) (lf 1080976068808933452) (lf 3959857203) (lf 3959857203)) (node (lf 5973401685) (lf 7969876242132420296752) (lf 5973401685) (lf 5973401685)) (lf 3252619)) (node (node (lf 15944730714125) (lf 8855464068462118993960) (lf 15944730714125) (lf 15944730714125)) (node (lf 1597507) (lf 7969849198544423469064) (lf 1597507) (lf 1597507)) (lf 53332287299617) (lf 3227975)) (node (node (lf 88858040197222780681601030) (lf 7896125296833490157620) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99740291233317385788735498) (lf 6493929535256949604372) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 9076870068535266394310) (lf 3506559))) (node (node (node (lf 647199) (lf 774704905868115996) (lf 647199) (lf 647199)) (node (lf 96768634421388) (lf 8486529194683838267446) (lf 96768634421388) (lf 96768634421388)) (node (lf 14698569923) (lf 8781532972581023940640) (lf 14698569923) (lf 14698569923)) (lf 1657386792661942320)) (node (node (lf 12282159251) (lf 8043555127638289121320) (lf 12282159251) (lf 12282159251)) (node (lf 34638307581975) (lf 8486529211176512684116) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909840411) (lf 7969903271426765963326) (lf 52232909840411) (lf 52232909840411)) (lf 3326223)) (node (node (lf 2080595991) (lf 6863008545114027376684) (lf 2080595991) (lf 2080595991)) (node (lf 6778626117) (lf 8781695088973470040072) (lf 6778626117) (lf 6778626117)) (lf 7181492323) (lf 3490135)) (node (node (lf 22542605918217) (lf 8043744285419708792884) (lf 22542605918217) (lf 22542605918217)) (node (lf 42336231399437) (lf 8560081965106489327636) (lf 42336231399437) (lf 42336231399437)) (lf 62129454227497) (lf 954855489039663144))))) (node (node (node (node (node (lf 286725) (lf 1035922479140667403) (lf 286725) (lf 286725)) (node (lf 2751782921) (lf 8855401024664405458996) (lf 2751782921) (lf 2751782921)) (node (lf 114912724082829) (lf 8781541973183208931348) (lf 114912724082829) (lf 114912724082829)) (lf 66528037642281)) (node (node (lf 1433745) (lf 8043591149838238384156) (lf 1433745) (lf 1433745)) (node (lf 7449485359) (lf 1035927977907241014) (lf 7449485359) (lf 7449485359)) (node (lf 12544182333624451366932) (lf 8560199065293870940192) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 132507192074417)) (node (node (lf 100615985488019) (lf 6715425583125804515368) (lf 100615985488019) (lf 100615985488019)) (node (lf 104465886920854) (lf 1035944470581657684) (lf 104465886920854) (lf 104465886920854)) (node (lf 120410684874907) (lf 7674737355146901635140) (lf 120410684874907) (lf 120410684874907)) (lf 3293463)) (node (node (lf 6375858207) (lf 7822257251347178405932) (lf 6375858207) (lf 6375858207)) (node (lf 125908377247941) (lf 6124985642184786214924) (lf 125908377247941) (lf 125908377247941)) (lf 15504007363) (lf 3375461))) (node (node (node (lf 1409392645) (lf 1008906381149601846) (lf 1409392645) (lf 1409392645)) (node (lf 128104984289447) (lf 1026919679140855860) (lf 128104984289447) (lf 128104984289447)) (node (lf 7449731147) (lf 8560081966206000955414) (lf 7449731147) (lf 7449731147)) (lf 1630361895557480490)) (node (node (lf 3288604689) (lf 8855256896282189807644) (lf 3288604689) (lf 3288604689)) (node (lf 16040583343) (lf 1053944575440011322) (lf 16040583343) (lf 16040583343)) (node (lf 103367511432038939215151126) (lf 8560289139485441769508) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2023635)) (node (node (lf 118757994446996) (lf 8264961092519480180776) (lf 118757994446996) (lf 118757994446996)) (node (lf 1414164371814629418) (lf 8412724223781565628506) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1826911) (lf 8560262136579375169606) (lf 1826911) (lf 1826911)) (lf 3326247)) (node (node (lf 10625756950164884652048) (lf 963864886311043116) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5973270597) (lf 6272586616372495335436) (lf 5973270597) (lf 5973270597)) (lf 125909249589412) (lf 3285391))) (node (node (node (lf 92368641532038) (lf 1035951066443415563) (lf 92368641532038) (lf 92368641532038)) (node (lf 90068884532267569981440010) (lf 8265060179407863906358) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7583965263) (lf 6494019610548032061466) (lf 7583965263) (lf 7583965263)) (lf 7449960551)) (node (node (lf 1812127763) (lf 8412670146501176623132) (lf 1812127763) (lf 1812127763)) (node (lf 97318390276241) (lf 8855419052257054507084) (lf 97318390276241) (lf 97318390276241)) (node (lf 122609976533143) (lf 7674755355251759988778) (lf 122609976533143) (lf 122609976533143)) (lf 135805122822326)) (node (node (lf 120407194820755) (lf 8486457129393218813992) (lf 120407194820755) (lf 120407194820755)) (node (lf 860289795624386718) (lf 1080989262948466788) (lf 860289795624386718) (lf 860289795624386718)) (lf 1008928926708973774) (lf 3391803)) (node (node (lf 88253503491431971867082756) (lf 8486322028001467220020) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5973352457) (lf 8781442889593360089100) (lf 5973352457) (lf 5973352457)) (lf 131407277777063) (lf 3449251))) (node (node (node (lf 94568470151309) (lf 8043537106642709839900) (lf 94568470151309) (lf 94568470151309)) (node (lf 1351106279510458380) (lf 8855401025763917086774) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1080987069898653840) (lf 7969786161343779700768) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 8855513644349823500462)) (node (node (lf 14295474325) (lf 8855464061865049227292) (lf 14295474325) (lf 14295474325)) (node (lf 3557187605) (lf 8855401042256591503444) (lf 3557187605) (lf 3557187605)) (node (lf 6510288981) (lf 7969930285327948841008) (lf 6510288981) (lf 6510288981)) (lf 3227913)) (node (node (lf 88521223348365) (lf 1080956277599633448) (lf 88521223348365) (lf 88521223348365)) (node (lf 13624713411) (lf 7969876220142187741192) (lf 13624713411) (lf 13624713411)) (lf 123710025113761) (lf 3195211)) (node (node (lf 100617059377319) (lf 8633995059783214399540) (lf 100617059377319) (lf 100617059377319)) (node (lf 129207314784459) (lf 7305631310497920057364) (lf 129207314784459) (lf 129207314784459)) (lf 9076870067985174806694) (lf 756690508365234204)))) (node (node (node (node (lf 548875) (lf 954862086109429812) (lf 548875) (lf 548875)) (node (lf 26940786647049) (lf 8486484157588052852788) (lf 26940786647049) (lf 26940786647049)) (node (lf 936861435992506508) (lf 7305631311597431685142) (lf 936861435992506508) (lf 936861435992506508)) (lf 128108608659625)) (node (node (lf 1695879) (lf 8633886960198017777692) (lf 1695879) (lf 1695879)) (node (lf 4228243495) (lf 8486421110491804434490) (lf 4228243495) (lf 4228243495)) (node (lf 119311307415701) (lf 8781587015776552484896) (lf 119311307415701) (lf 119311307415701)) (lf 16175145169)) (node (node (lf 10805764245) (lf 7896017203845363302440) (lf 10805764245) (lf 10805764245)) (node (lf 1107989974220062870) (lf 8412697199984778100822) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 120410617757850) (lf 7969930296323065118788) (lf 120410617757850) (lf 120410617757850)) (lf 3244315)) (node (node (lf 14966595743) (lf 8633913990591875072044) (lf 14966595743) (lf 14966595743)) (node (lf 125358554316997) (lf 7231790286609372577804) (lf 125358554316997) (lf 125358554316997)) (lf 55531981545509) (lf 3506533))) (node (node (node (lf 73735) (lf 963886877550231636) (lf 73735) (lf 73735)) (node (lf 128104447385737) (lf 8855491096656953032756) (lf 128104447385737) (lf 128104447385737)) (node (lf 14027448523) (lf 7674728322658879438870) (lf 14027448523) (lf 14027448523)) (lf 129207851638955)) (node (node (lf 10805715085) (lf 8486340029205837201436) (lf 10805715085) (lf 10805715085)) (node (lf 3288703017) (lf 8412670172889455689804) (lf 3288703017) (lf 3288703017)) (node (lf 119311441748167) (lf 7969930279830390702118) (lf 119311441748167) (lf 119311441748167)) (lf 991351)) (node (node (lf 1269787) (lf 819747499211669544) (lf 1269787) (lf 1269787)) (node (lf 105015911211163) (lf 8634112174264247173210) (lf 105015911211163) (lf 105015911211163)) (node (lf 6376087639) (lf 8781695123058330501190) (lf 6376087639) (lf 6376087639)) (lf 3309867)) (node (node (lf 15100813469) (lf 1008900882584829996) (lf 15100813469) (lf 15100813469)) (node (lf 7047094343) (lf 7674566187574735667212) (lf 7047094343) (lf 7047094343)) (lf 61029942616103) (lf 3408241))) (node (node (node (lf 614411) (lf 1053968763756265483) (lf 614411) (lf 614411)) (node (lf 129205167055019) (lf 7896161326730020814902) (lf 129205167055019) (lf 129205167055019)) (node (lf 7583965201) (lf 7969876230037792391194) (lf 7583965201) (lf 7583965201)) (lf 7449927759)) (node (node (lf 10403111059) (lf 954848890963263516) (lf 10403111059) (lf 10403111059)) (node (lf 797232803100295312) (lf 8634103159368411021388) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 8191327264458147414166) (lf 7674701315354766327856) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 210014640652350)) (node (node (lf 981871590655615122) (lf 8265123222106065813544) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 105015575691422) (lf 5460866824533992112136) (lf 105015575691422) (lf 105015575691422)) (lf 1008928926440472734) (lf 3350935)) (node (node (lf 125906229502117) (lf 7822257255745224917044) (lf 125906229502117) (lf 125906229502117)) (node (lf 12101532535097922191368) (lf 7674737324360576057356) (lf 12101532535097922191368) (lf 12101532535097922191368)) (lf 131407143526599) (lf 3219847))) (node (node (node (lf 253969) (lf 6641602571436743295004) (lf 253969) (lf 253969)) (node (lf 97318390292621) (lf 8634058111277509328950) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430150867) (lf 8191210140623480274976) (lf 14430150867) (lf 14430150867)) (lf 1974385)) (node (node (lf 1237015) (lf 1035913684256079900) (lf 1237015) (lf 1237015)) (node (lf 1482900) (lf 8486484175180238897236) (lf 1482900) (lf 1482900)) (node (lf 123709622509781) (lf 8781623053369664536624) (lf 123709622509781) (lf 123709622509781)) (lf 3195149)) (node (node (lf 86321998758028) (lf 7896017206044386557996) (lf 86321998758028) (lf 86321998758028)) (node (lf 14161600707) (lf 7969885227341442498568) (lf 14161600707) (lf 14161600707)) (lf 15101272225) (lf 3391821)) (node (node (lf 819750800968704134) (lf 8043735278220454035508) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1053955576194228418) (lf 7305676346494193844244) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 7047274597) (lf 963856091224653852)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035926879402246196) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288670217) (lf 8412724202890844700724) (lf 3288670217) (lf 3288670217)) (node (lf 114362968211596) (lf 8560009908611962896406) (lf 114362968211596) (lf 114362968211596)) (lf 128108541542568)) (node (node (lf 927837191354318982) (lf 7527091322972686172188) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879702695) (lf 8486457139288823463994) (lf 11879702695) (lf 11879702695)) (node (lf 118761551593620) (lf 8781695102167609573408) (lf 118761551593620) (lf 118761551593620)) (lf 1085498367650955440)) (node (node (lf 14563942551) (lf 8486313014205142695976) (lf 14563942551) (lf 14563942551)) (node (lf 991287) (lf 8412724221582542372950) (lf 991287) (lf 991287)) (node (lf 745549) (lf 8560262135479863541828) (lf 745549) (lf 745549)) (lf 3178785)) (node (node (lf 12819095703) (lf 8265060173910305767468) (lf 12819095703) (lf 12819095703)) (node (lf 118211393151171) (lf 7969660049559096819724) (lf 118211393151171) (lf 118211393151171)) (lf 1603336999258325028) (lf 3424615))) (node (node (node (lf 1122439) (lf 1035944469373550603) (lf 1122439) (lf 1122439)) (node (lf 1044928033423917192) (lf 8043618185729653817398) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 13893198023) (lf 7969885235038023893014) (lf 13893198023) (lf 13893198023)) (lf 129207784521898)) (node (node (lf 11879456905) (lf 8265060165114212745244) (lf 11879456905) (lf 11879456905)) (node (lf 62125695672337) (lf 954875279242330188) (lf 62125695672337) (lf 62125695672337)) (node (lf 122610110881943) (lf 7231916403891613597738) (lf 122610110881943) (lf 122610110881943)) (lf 974951)) (node (node (lf 85232590831888008332066826) (lf 7822338313941447966760) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 104466155389082) (lf 8486529217773582450784) (lf 104466155389082) (lf 104466155389082)) (node (lf 105784551419033653416149022) (lf 8560262138778398425162) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3522861)) (node (node (lf 2617548835) (lf 1080958476622889004) (lf 2617548835) (lf 2617548835)) (node (lf 7047012361) (lf 7969759128750899150860) (lf 7047012361) (lf 7047012361)) (lf 108203214782563847118798886) (lf 3359091))) (node (node (node (lf 42334217805837) (lf 128651921129578) (lf 42334217805837) (lf 42334217805837)) (node (lf 128655344107691) (lf 8486457137089800208438) (lf 128655344107691) (lf 128655344107691)) (node (lf 132506252353741) (lf 7674593220167616217120) (lf 132506252353741) (lf 132506252353741)) (lf 132507192090831)) (node (node (lf 1220629) (lf 8486484144393913319452) (lf 1220629) (lf 1220629)) (node (lf 1080961229026295952) (lf 1035940072535146572) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 9076798001593970114710) (lf 8781505959779352690736) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1966304)) (node (node (lf 1286173) (lf 8412724196293774934056) (lf 1286173) (lf 1286173)) (node (lf 4228259873) (lf 7231889363602151653384) (lf 4228259873) (lf 4228259873)) (lf 53332690018337) (lf 3522881)) (node (node (lf 125356406571173) (lf 8633913994989921583156) (lf 125356406571173) (lf 125356406571173)) (node (lf 99739700883462732043010058) (lf 8560226075896518934540) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 135805726941351) (lf 3408255))) (node (node (node (lf 385035) (lf 8043555121041219354652) (lf 385035) (lf 385035)) (node (lf 96768634470564) (lf 8634085132875273601078) (lf 96768634470564) (lf 96768634470564)) (node (lf 14698602707) (lf 7674728328156437577760) (lf 14698602707) (lf 14698602707)) (lf 62129454063665)) (node (node (lf 10256777044239291965446) (lf 6641602578033813061672) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4228309031) (lf 8412724220483030745172) (lf 4228309031) (lf 4228309031)) (node (lf 123159866687700) (lf 7969885257028256448574) (lf 123159866687700) (lf 123159866687700)) (lf 3244303)) (node (node (lf 2214846487) (lf 8486313016404165951532) (lf 2214846487) (lf 2214846487)) (node (lf 8338874188302428700867) (lf 8560226073697495678984) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 6913040483) (lf 3490133)) (node (node (lf 1384489) (lf 8634031088580233429044) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 7305703368091958116372) (lf 1679437) (lf 1679437)) (lf 7047274537) (lf 85769960259591)))) (node (node (node (node (lf 13020315782) (lf 1053941275965161483) (lf 13020315782) (lf 13020315782)) (node (lf 97318121824421) (lf 1008905280631341108) (lf 97318121824421) (lf 97318121824421)) (node (lf 6376005711) (lf 7231916392896497319958) (lf 6376005711) (lf 6376005711)) (lf 61030076604459)) (node (node (lf 5435957261) (lf 8264961085922410414108) (lf 5435957261) (lf 5435957261)) (node (lf 12819226795) (lf 981886981401952314) (lf 12819226795) (lf 12819226795)) (node (lf 52232775720983) (lf 7969849213937586257956) (lf 52232775720983) (lf 52232775720983)) (lf 811059)) (node (node (lf 14563844233) (lf 7527091329569755938856) (lf 14563844233) (lf 14563844233)) (node (lf 991273) (lf 8855473100950141190230) (lf 991273) (lf 991273)) (node (lf 794653) (lf 8191291226307494019142) (lf 794653) (lf 794653)) (lf 3211559)) (node (node (lf 1318945) (lf 8412670155297269645356) (lf 1318945) (lf 1318945)) (node (lf 1035945575395639430) (lf 6493929530858903093260) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 128108474179749) (lf 3441003))) (node (node (node (lf 1122313) (lf 1035945568885194763) (lf 1122313) (lf 1122313)) (node (lf 32438747504683) (lf 837769594302578742) (lf 32438747504683) (lf 32438747504683)) (node (lf 16040714439) (lf 8781587010278994346006) (lf 16040714439) (lf 16040714439)) (lf 7584211051)) (node (node (lf 14027202705) (lf 8855355975473992138780) (lf 14027202705) (lf 14027202705)) (node (lf 91882494582086001678942224) (lf 963882478497087564) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122609976631495) (lf 7969849217236121141290) (lf 122609976631495) (lf 122609976631495)) (lf 7986667575)) (node (node (lf 120407194837147) (lf 7896161319033439420456) (lf 120407194837147) (lf 120407194837147)) (node (lf 516151) (lf 1080987063925211232) (lf 516151) (lf 516151)) (node (lf 123710025162959) (lf 8560289163674697580624) (lf 123710025162959) (lf 123710025162959)) (lf 3424565)) (node (node (lf 29140078370853) (lf 7896026217641687826484) (lf 29140078370853) (lf 29140078370853)) (node (lf 7047159877) (lf 7305703363693911605260) (lf 7047159877) (lf 7047159877)) (lf 128108608643271) (lf 3252619))) (node (node (node (lf 95118293082253) (lf 6641584557038233780252) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055131661) (lf 8265105215404137693238) (lf 26941055131661) (lf 26941055131661)) (node (lf 1080987069898670284) (lf 7010555469509138186272) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 131407411994831)) (node (node (lf 99516339626131) (lf 8412724189696705167388) (lf 99516339626131) (lf 99516339626131)) (node (lf 3959873587) (lf 8043744303011894837332) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882133) (lf 7674737344151785357360) (lf 66526426882133) (lf 66526426882133)) (lf 3318163)) (node (node (lf 18143888187405) (lf 1026913082071089192) (lf 18143888187405) (lf 18143888187405)) (node (lf 4765294659) (lf 8560145008904202862600) (lf 4765294659) (lf 4765294659)) (lf 123710025179345) (lf 3260743)) (node (node (lf 88859811084653856798556166) (lf 8043699249423435006004) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410416455883) (lf 7305604288900155785236) (lf 120410416455883) (lf 120410416455883)) (lf 9076870068535266394278) (lf 3539327))) (node (node (node (lf 647215) (lf 6715425576528734748700) (lf 647215) (lf 647215)) (node (lf 1433647) (lf 8634103147273783115830) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 7674737335355692335136) (lf 14698569875) (lf 14698569875)) (lf 13577312605488242360368)) (node (node (lf 14429642899) (lf 8264916056523206393896) (lf 14429642899) (lf 14429642899)) (node (lf 105015642742935) (lf 8855464092651374805076) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765570287405265141786) (lf 8191327250706466537534) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3162391)) (node (node (lf 4228112411) (lf 7822239236948668891180) (lf 4228112411) (lf 4228112411)) (node (lf 6778691653) (lf 5534689831825006821388) (lf 6778691653) (lf 6778691653)) (lf 15504023779) (lf 3391835)) (node (node (lf 57727112241189) (lf 8265105214304626065460) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535388872717) (lf 8781442893991406600212) (lf 44535388872717) (lf 44535388872717)) (lf 8121032805) (lf 1035920280117379083))))) (node (node (node (node (node (lf 548869) (lf 94567060668460) (lf 548869) (lf 548869)) (node (lf 7046766631) (lf 963869284357554228) (lf 7046766631) (lf 7046766631)) (node (lf 112713566560397) (lf 8781587009179482718228) (lf 112713566560397) (lf 112713566560397)) (lf 7584161833)) (node (node (lf 1695889) (lf 8264952078723155656732) (lf 1695889) (lf 1695889)) (node (lf 3154468903) (lf 1053942376416755766) (lf 3154468903) (lf 3154468903)) (node (lf 119311307530437) (lf 7969930276531855818784) (lf 119311307530437) (lf 119311307530437)) (lf 16175194321)) (node (node (lf 118209782145171) (lf 6862999535715749363752) (lf 118209782145171) (lf 118209782145171)) (node (lf 135252682399910) (lf 8855491114249139077204) (lf 135252682399910) (lf 135252682399910)) (node (lf 122060489244874) (lf 7969885260326791331908) (lf 122060489244874) (lf 122060489244874)) (lf 3326231)) (node (node (lf 10805829787) (lf 7896044227642150830124) (lf 10805829787) (lf 10805829787)) (node (lf 116561924366530) (lf 6272559594774731063308) (lf 116561924366530) (lf 116561924366530)) (lf 15772442819) (lf 3391845))) (node (node (node (lf 4630618117) (lf 100064618807350) (lf 4630618117) (lf 4630618117)) (node (lf 128104447402121) (lf 8634112153373526245428) (lf 128104447402121) (lf 128104447402121)) (node (lf 6375989319) (lf 8781442895090918227990) (lf 6375989319) (lf 6375989319)) (lf 131407411962059)) (node (node (lf 5436088337) (lf 819740902141902876) (lf 5436088337) (lf 5436088337)) (node (lf 8781505959783715651750) (lf 1080966173204283450) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 103367511405016791359471638) (lf 8560081975002093977638) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 1859795)) (node (node (lf 118757323341960) (lf 8412535045109425029160) (lf 118757323341960) (lf 118757323341960)) (node (lf 1414164371814629402) (lf 8486511200076538052698) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332690034775) (lf 8781623065464292442182) (lf 53332690034775) (lf 53332690034775)) (lf 3195179)) (node (node (lf 10805829789) (lf 8265123224305089069100) (lf 10805829789) (lf 10805829789)) (node (lf 7047012421) (lf 7305604284502109274124) (lf 7047012421) (lf 7047012421)) (lf 127558718357668) (lf 3309935))) (node (node (node (lf 106507) (lf 123154362990688) (lf 106507) (lf 106507)) (node (lf 102816082665643) (lf 8412634131997808754742) (lf 102816082665643) (lf 102816082665643)) (node (lf 6510223437) (lf 7305676349792728727578) (lf 6510223437) (lf 6510223437)) (lf 61030076833839)) (node (node (lf 10134659219) (lf 8486457122796149047324) (lf 10134659219) (lf 10134659219)) (node (lf 132503030833321) (lf 981896877006602316) (lf 132503030833321) (lf 132503030833321)) (node (lf 135804653068439) (lf 8191327239711350259754) (lf 135804653068439) (lf 135804653068439)) (lf 1693419988264484952)) (node (node (lf 120409073901723) (lf 8634031081983163662376) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015844192430) (lf 1053968764695822438) (lf 105015844192430) (lf 105015844192430)) (lf 8265145767599913156766) (lf 3440955)) (node (node (lf 99517413531813) (lf 8633895980591412068404) (lf 99517413531813) (lf 99517413531813)) (node (lf 7047094281) (lf 8781505939988143390732) (lf 7047094281) (lf 7047094281)) (lf 135805324288199) (lf 3473785))) (node (node (node (lf 112160656195725) (lf 8264898035527627112476) (lf 112160656195725) (lf 112160656195725)) (node (lf 1351104630041640972) (lf 963870383869182006) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1728595) (lf 8191147090228696973344) (lf 1728595) (lf 1728595)) (lf 1080995317913600174)) (node (node (lf 14295670933) (lf 1026906485001322524) (lf 14295670933) (lf 14295670933)) (node (lf 3557072917) (lf 963886876543598676) (lf 3557072917) (lf 3557072917)) (node (lf 66526963769429) (lf 8781587024572645507120) (lf 66526963769429) (lf 66526963769429)) (lf 3260681)) (node (node (lf 720662262378037388) (lf 6715425585324827770924) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14161584323) (lf 8560172030501967134728) (lf 14161584323) (lf 14161584323)) (lf 15101321377) (lf 3244363)) (node (node (lf 127005338443943) (lf 8855355988668131672116) (lf 127005338443943) (lf 127005338443943)) (node (lf 129207314800843) (lf 7674566191972782178324) (lf 129207314800843) (lf 129207314800843)) (lf 1908841) (lf 810733703893778460)))) (node (node (node (node (lf 286739) (lf 963869285364187188) (lf 286739) (lf 286739)) (node (lf 57727649128485) (lf 8634058110177997701172) (lf 57727649128485) (lf 57727649128485)) (node (lf 936861435992506508) (lf 7674566193072293806102) (lf 936861435992506508) (lf 936861435992506508)) (lf 132506789404841)) (node (node (lf 1433759) (lf 8855247889082935050268) (lf 1433759) (lf 1433759)) (node (lf 7449468967) (lf 8633995063081749282874) (lf 7449468967) (lf 7449468967)) (node (lf 118761551708356) (lf 8560262115688654241824) (lf 118761551708356) (lf 118761551708356)) (lf 16175145137)) (node (node (lf 10134659209) (lf 8043591156435308150824) (lf 10134659209) (lf 10134659209)) (node (lf 450613) (lf 8486484176279750525014) (lf 450613) (lf 450613)) (node (lf 999919527894007962) (lf 8560226106682844512324) (lf 999919527894007962) (lf 999919527894007962)) (lf 3277083)) (node (node (lf 10671579287) (lf 837764096744439852) (lf 10671579287) (lf 10671579287)) (node (lf 1630279) (lf 7305577262904345001996) (lf 1630279) (lf 1630279)) (lf 1603338648727339076) (lf 3539301))) (node (node (node (lf 188423) (lf 1008922873824018516) (lf 188423) (lf 188423)) (node (lf 128104984289417) (lf 1053941276905127988) (lf 128104984289417) (lf 128104984289417)) (node (lf 14027448519) (lf 7969876227838769135638) (lf 14027448519) (lf 14027448519)) (lf 130857656139978)) (node (node (lf 11879456909) (lf 837755300651417628) (lf 11879456909) (lf 11879456909)) (node (lf 26941055115281) (lf 8486457149184428113996) (lf 26941055115281) (lf 26941055115281)) (node (lf 119311441748119) (lf 8191327237512327004198) (lf 119311441748119) (lf 119311441748119)) (lf 8121147495)) (node (node (lf 50031738724379) (lf 7822257249148155150376) (lf 50031738724379) (lf 50031738724379)) (node (lf 12752216234) (lf 1035947769116541018) (lf 12752216234) (lf 12752216234)) (node (lf 6376087631) (lf 8191291228506517274698) (lf 6376087631) (lf 6376087631)) (lf 3326251)) (node (node (lf 123705863938193) (lf 1026915281094344748) (lf 123705863938193) (lf 123705863938193)) (node (lf 5436399625) (lf 8560009903114404757516) (lf 5436399625) (lf 5436399625)) (lf 57731273252903) (lf 3441009))) (node (node (node (lf 1155085) (lf 1080990361923141643) (lf 1155085) (lf 1155085)) (node (lf 102266259734699) (lf 8043735279319965663286) (lf 102266259734699) (lf 102266259734699)) (node (lf 101553901350691461298487312) (lf 7453376403172240179226) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 7449927727)) (node (node (lf 14161207443) (lf 963856090218020892) (lf 14161207443) (lf 14161207443)) (node (lf 1080961229026328744) (lf 1026932873280389196) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 9076798002144061571222) (lf 7969849220534656024624) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 210014640521278)) (node (node (lf 981886983952629915) (lf 8486484150990983086120) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 860289795624386718) (lf 7969714090555602108424) (lf 860289795624386718) (lf 860289795624386718)) (lf 1004422578034032798) (lf 3375425)) (node (node (lf 98967590600869) (lf 8264979113515059462196) (lf 98967590600869) (lf 98967590600869)) (node (lf 1663051) (lf 7969885229540465754124) (lf 1663051) (lf 1663051)) (lf 131407143526567) (lf 3416479))) (node (node (node (lf 385041) (lf 6715389547731715719196) (lf 385041) (lf 385041)) (node (lf 95119232770189) (lf 981884782378696758) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698586323) (lf 8560145022098342395936) (lf 14698586323) (lf 14698586323)) (lf 62129856913489)) (node (node (lf 10256632915856606773254) (lf 8855491083462813499420) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12148048020) (lf 8634058127770183745620) (lf 12148048020) (lf 12148048020)) (node (lf 14564384981) (lf 8560289146082511536176) (lf 14564384981) (lf 14564384981)) (lf 3244301)) (node (node (lf 87971467526284) (lf 8043591158634331406380) (lf 87971467526284) (lf 87971467526284)) (node (lf 15235342531) (lf 8560181037701221892104) (lf 15235342531) (lf 15235342531)) (lf 15101206689) (lf 3490125)) (node (node (lf 1035923583082487942) (lf 8265096207105371308084) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1053962173398221003) (lf 8781415872393642328084) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 66528037642343) (lf 1026906486007955484)))) (node (node (node (node (lf 1204359) (lf 1035926877187244043) (lf 1204359) (lf 1204359)) (node (lf 7046832169) (lf 8486511179185817124916) (lf 7046832169) (lf 7046832169)) (node (lf 1695823) (lf 8781370837496880168982) (lf 1695823) (lf 1695823)) (lf 131957033582760)) (node (node (lf 1187857) (lf 7822239228152575868956) (lf 1187857) (lf 1187857)) (node (lf 12819243183) (lf 8855392020763685584954) (lf 12819243183) (lf 12819243183)) (node (lf 1761367) (lf 7969759141945038684196) (lf 1761367) (lf 1761367)) (lf 974947)) (node (node (lf 14563860617) (lf 8633886966795087544360) (lf 14563860617) (lf 14563860617)) (node (lf 434217) (lf 8486511197877514797142) (lf 434217) (lf 434217)) (node (lf 745501) (lf 8781695121958818873412) (lf 745501) (lf 745501)) (lf 3211553)) (node (node (lf 14966579351) (lf 918828890037256236) (lf 14966579351) (lf 14966579351)) (node (lf 127008023044291) (lf 8191020978444014092300) (lf 127008023044291) (lf 127008023044291)) (lf 1603338648727093284) (lf 3457383))) (node (node (node (lf 1237127) (lf 116556286296071) (lf 1237127) (lf 1237127)) (node (lf 1044931881915957384) (lf 8264979114614571089974) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 14966972619) (lf 8781541974282720559126) (lf 14966972619) (lf 14966972619)) (lf 1071985919098699946)) (node (node (lf 14026940553) (lf 8412634117704157593628) (lf 14026940553) (lf 14026940553)) (node (lf 7583703081) (lf 8043744298613848326220) (lf 7583703081) (lf 7583703081)) (node (lf 135804250415303) (lf 7305703380186586021930) (lf 135804250415303) (lf 135804250415303)) (lf 974935)) (node (node (lf 85232590957989897410068490) (lf 8265060171711282511912) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1564735) (lf 1026943868396666976) (lf 1564735) (lf 1564735)) (node (lf 123710025195735) (lf 8191327260602071187536) (lf 123710025195735) (lf 123710025195735)) (lf 3178801)) (node (node (lf 2885984291) (lf 6863008549512073887796) (lf 2885984291) (lf 2885984291)) (node (lf 5973352517) (lf 8781415867995595816972) (lf 5973352517) (lf 5973352517)) (lf 108203214755541699262988326) (lf 3391859))) (node (node (node (lf 80999653353768227677749252) (lf 131950456012912) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 128655344124075) (lf 8634031089679745056822) (lf 128655344124075) (lf 128655344124075)) (node (lf 123709085556881) (lf 7969741125347505913888) (lf 123709085556881) (lf 123709085556881)) (lf 132507192090799)) (node (node (lf 10537312403) (lf 8634058096983858167836) (lf 10537312403) (lf 10537312403)) (node (lf 1080961228892078224) (lf 8855491109851092566092) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1777753) (lf 7305793455477668479024) (lf 1777753) (lf 1777753)) (lf 3187075)) (node (node (lf 18143888236565) (lf 1008898683561574440) (lf 18143888236565) (lf 18143888236565)) (node (lf 401441) (lf 7305703361494888349704) (lf 401441) (lf 401441)) (lf 53332689952801) (lf 3547567)) (node (node (lf 1026919682631073957) (lf 837768494790950964) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 99740291179273090748661770) (lf 8781587004781436207116) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 131407143297191) (lf 3441023))) (node (node (node (lf 385031) (lf 8412490002516081475612) (lf 385031) (lf 385031)) (node (lf 96768634470540) (lf 8855446061760190873654) (lf 96768634470540) (lf 96768634470540)) (node (lf 14430134467) (lf 7969876233336327274528) (lf 14430134467) (lf 14430134467)) (lf 1657386792662138960)) (node (node (lf 84023517546408279781031942) (lf 6862963506918730334248) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4228309015) (lf 8634085149367948017748) (lf 4228309015) (lf 4228309015)) (node (lf 1794139) (lf 8191246185913173721150) (lf 1794139) (lf 1794139)) (lf 3260687)) (node (node (lf 4228128799) (lf 8633886968994110799916) (lf 4228128799) (lf 4228128799)) (node (lf 1613893) (lf 8191327221019652587528) (lf 1613893) (lf 1613893)) (lf 7181475939) (lf 3359063)) (node (node (lf 26940786663461) (lf 8855392017465150701620) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388921925) (lf 7674638249566820237332) (lf 44535388921925) (lf 44535388921925)) (lf 66528037642341) (lf 85770967646236)))) (node (node (node (node (lf 872488965) (lf 98965107179572) (lf 872488965) (lf 872488965)) (node (lf 92919941079177) (lf 8486529193584326639668) (lf 92919941079177) (lf 92919941079177)) (node (lf 7449747535) (lf 7305703369191469744150) (lf 7449747535) (lf 7449747535)) (lf 1630363545429098570)) (node (node (lf 2214731785) (lf 8412535038512355262492) (lf 2214731785) (lf 2214731785)) (node (lf 16040452267) (lf 1008908579166224442) (lf 16040452267) (lf 16040452267)) (node (lf 48934106488855) (lf 8781505953182282924068) (lf 48934106488855) (lf 48934106488855)) (lf 679987)) (node (node (lf 14563942537) (lf 7822239234749645635624) (lf 14563942537) (lf 14563942537)) (node (lf 1405189058061565992) (lf 1035945570093285462) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 696397) (lf 8560226107782356140102) (lf 696397) (lf 696397)) (lf 3227943)) (node (node (lf 6509830175) (lf 8486457131592242069548) (lf 6509830175) (lf 6509830175)) (node (lf 1035945575865442438) (lf 7231799293808627335180) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 127558718603460) (lf 3457387))) (node (node (node (lf 2751602697) (lf 117656804851798) (lf 2751602697) (lf 2751602697)) (node (lf 58827831877675) (lf 7822338321638029361206) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040845519) (lf 8781623039076013375510) (lf 16040845519) (lf 16040845519)) (lf 7584211047)) (node (node (lf 7674638256168252833928) (lf 918820093944234012) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 97318524526761) (lf 8265123241897275113548) (lf 97318524526761) (lf 97318524526761)) (node (lf 122609976631447) (lf 8781505956480817807402) (lf 122609976631447) (lf 122609976631447)) (lf 16577781975)) (node (node (lf 102814874558611) (lf 8043735271623384268840) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228341815) (lf 8855473108646722584676) (lf 4228341815) (lf 4228341815)) (node (lf 123710025162911) (lf 8560289168072744091736) (lf 123710025162911) (lf 123710025162911)) (lf 3473717)) (node (node (lf 55528357437477) (lf 8043600170231632674868) (lf 55528357437477) (lf 55528357437477)) (node (lf 5973254153) (lf 7674638245168773726220) (lf 5973254153) (lf 5973254153)) (lf 128108608643239) (lf 3375481))) (node (node (node (lf 112710479126669) (lf 6715371533333206204444) (lf 112710479126669) (lf 112710479126669)) (node (lf 24741897609229) (lf 8412679167994082541622) (lf 24741897609229) (lf 24741897609229)) (node (lf 1008921229322190992) (lf 7231916398394055458848) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 131407411994799)) (node (node (lf 117108525670547) (lf 8634085118581622439964) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959840787) (lf 8265105231896812109908) (lf 3959840787) (lf 3959840787)) (node (lf 6510288983) (lf 7969885249331675054128) (lf 6510288983) (lf 6510288983)) (lf 3482023)) (node (node (lf 88521223397525) (lf 8855473075661373751336) (lf 88521223397525) (lf 88521223397525)) (node (lf 5033730115) (lf 7305793433487435923464) (lf 5033730115) (lf 5033730115)) (lf 15101321433) (lf 3293511)) (node (node (lf 88859811120682653817520134) (lf 8265060178308352278580) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129206509478091) (lf 7674539170375017906196) (lf 129206509478091) (lf 129206509478091)) (lf 8781695141208057757862) (lf 98965106622475))) (node (node (node (lf 81605370723245044590002182) (lf 7527082315773431414812) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719403) (lf 8855464076158700388406) (lf 3288719403) (lf 3288719403)) (node (lf 8043744303020015894674) (lf 7969885240535582031904) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1657386792259289136)) (node (node (lf 12282224791) (lf 8486276985408123666472) (lf 12282224791) (lf 12282224791)) (node (lf 135802505322663) (lf 1026937271326900308) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610245066955) (lf 8560262132181328658494) (lf 122610245066955) (lf 122610245066955)) (lf 3211543)) (node (node (lf 6375596059) (lf 8264961094718503436332) (lf 6375596059) (lf 6375596059)) (node (lf 117111747289283) (lf 5682263784414951669772) (lf 117111747289283) (lf 117111747289283)) (lf 15772459235) (lf 3318163)) (node (node (lf 3288670247) (lf 8412679166894570913844) (lf 3288670247) (lf 3288670247)) (node (lf 5167947789) (lf 8781505944386189901844) (lf 5167947789) (lf 5167947789)) (lf 66527500738601) (lf 1080956277062172683))))))
set_option maxRecDepth 524288 in
private def p35969 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cc200ac7bd00291d5e3e58e4c8eab1d5c3aa474b8eae1d2a39ac7570e691dd63c187748edf1e0c3b7479f8f661e7a3cbc7b30f2d1d8e3d987628f171ecc3c546d98fa61b623ccc7d30f311e463e987908e9b1d343d447818e9a1e023b8c74d0ee11dfe3bf87a68e831dfc3a047198f9a1c62350c7bb0d411b663da86a0802b1b6400a4ddf8062377a6fcc0c5005e37e26b2c03b1ac9356e01c8d5a83db00e40f641f3807207ca0f8c03903e107be01c81ee873700ec1cd410b806e042a1cec03b07390e7e01d839e873300ec1cc4d8b86d6362a745c0b71af1352601c8d489d130a947124e878b020dd2742c58700393a0e0d686d49d0315fc31a4e3d82fa00c417d8e3c9cff005c00d839a8a5f14b42978e1a874300ec1d04e198402386273ec54b0a9a390e23a850c9c3302846f647239c861c8a6f8c2f91bd9268e29589a28ed71d343b547098f961c22378c0a5009a38642ad8df10de139ee06180ee9cf3064c7354045806a011273bc0c9003939d64b78319135139ce0c480949ce303ec06947278e4e091272ec29f0cd51bde0188e5c80ff1bdc03f4e1988323862737c0bd1cdb10bc04a4e6b817a39a621880949ccf128455b4e0f9c1e016a449c33d11251c0611780448deb00b403f802d0de21bd43e587bd0dc61c0402080ef03ea0bcc0f64e658096386a3acc70b0eb1393e1b08e4e9bfb37f403f4ddf850e377a731c0bd1cbd39863ac87658f9a1d9272fc2930129397617a81e29bff0b2404a4a8f80fe37fc0784a8d951e19145464e5b80720a5404a4e5782fa012472b4e5985f637b272bc0c51cab0bec70d4e5388b2025237dc6fb00fd394601680f09c9f18741ed49018c3a2402726c6f100fd37866f081dc8f6f1f3c3db86a09c971a4416a4e49805a07ec01080409c0f027c10082811bdb00b4374877f0e46076c00780051bd91ba601686e90e0a381a6fecdfd03c10b4634882d09c8f09641664e459c021c32396c77f0e591d863a687609c871dfc3884e0f9c1e01fa720c26f039d1bce379807e9c7f1b943774e3d818a03ba120c323048138c601c8e309c770a5c1a54e398096090271bc7d50e8b1f3c3a24e3585420d2a719c6390bc938c614a81ec8efb1f3c3be47db9c021ca23e1c7c50f851be637c807e8ef71dec3c187da8ee71f3c3b94e2f832a0c2a716c6b70a561b3a715c191069d38a616e833f064d37a60568de88fa31f4c3e88dc89c4f26a429689a49c4b10cc04a4e23887e152a710c08300c937ce121872780fe37cc3934e1f8aba134270ec1b90b62078a38fc7bd0e3d1b963de86e49c3700bc03f8dff01ed3866054807e8e871f4c3a146ed8f9a1bb239bc73705791b863c286e10fa21b3a70bcd550f0938562c88de78d42379c3c24e0b809600c40dc8e0b04861c74709c7cd0e4d37f66fe871e9c2300c47054e0f8de21f2c375487990f2222c0e188e29c1b1bd403f475b8f7a1d6a705c1b903b938261b084a107251b6e0628dfa8daf00bc050821500fe1bc437a86d70db61b8c3808e078082000c0774e05885a0252701cdff00fd37ee6fd807e9c031ef43804dff8e0237f63de86f49bf71bdc6c880ee9bd3059403246fd8f961bf26edc02f0042027c3d2c04100fe376c371470f8f4a1c3a38dcde90e3537e60bd80ee9bef1f2c38d470b8f9a1c2a6fac07f0e1637ce3e686f29be31b5c6f7c71503491c0e38187a50e4137b607780411bd71bf46f4c7cb0dc5379e3e987b48dbb1b743914de585420c2a6f1c7d50f371f3c3cd4de18e4601fc36e86f89bbf06e40ed4ddd819a054a39bc07f0e6e376e3e586f09bb300e415081ec9baf00e415081ee9bab1f643d8c6790dbf1b7c3d84dd38d5a1b346abcd570d8d37460e582ea869310ec2a743478692023c1a34dcf82060c2a6e6c05f0829372e35785f30d8d372635686ce8e771f3c39d4dc78d760e442514dc583320d2c6e1c0930a9925ce18c89729b831ae43674dbf81c60bb26dec46d09de36ee07284909b73039c17647b98f721a826dbc0b905991dde3e987768e7b1f1439e4db5803616226d9c29d049d36c614d82509b5f0e142054dad87ca102a6d5c6cb0cee11963e887d30f55117622e808708c936a600d83869b4f0cc41998da5853a09426d1c4c5097a034a6d0c43506d60fca6cfcd9f18fe0eb46434d9f87860ec463e4d9d9b3a2dcc1d68b6c9b3b36545ba83b116d5366e36986189b330af46cbc71b0f961cda6cac3c307562dba6c9c75d1b231e943814d8f873616f62de85c70d513636046801c899b1afc266803b086a0e6a6c5c03b086a0e626c4c43707e5361e21f80949b0b032c23f4d838d461a9c2674d8186ce0da43544d7f810202240d94d7d811e06ca6bdc035016a08a40224d79806a08b40224d7781720b4a6bac0d9003935ce14c866889a7134c35284cc9ae3072c2d34d6786ca359a6b7c42f0a9300ec1b1839a8a8b152404885449adb00d405b80449ad706342b284310a9535a601a842f0735359e201842d07d5359621783989ac712fc25581249ac31f043c3c7cf0f0d357e35281e906153576352818f03220c226adc5d71a91356606580d102d1355e3df8d558fa61f426a9c0d10299354623884730039353e0e481cd12313536159867e9a970b7419c83249a930a6c0f94d4789be111c1e54d4589c613ac52e42638566098a1e5c3910795) (ReplayFast.packedGroup 6 0x163c363882b0ae61f1c36f8613089619dc31c862f080e100c5ea44fd909e3c7c27e882b0eda147c41a476d8efa1db40268047174a124c1bb8449080113f61328849109e17dc3be87871e3e01240268805106a2e94249849106ee13b42c7883d0ae61a6c27e884107ca18d43178507053e14e43344ba580920134233846f08da210441e84fd8a5a13f2402c2651092144c42083e506fa099442485f70d5a012428988411dd620f426e86c70f7e35543a287870096163c29085730d3a1fcc317832b0c7220a43fecf2d0d9909963fe87c10e621d143cd8f31108a3ca4132882a8fc711bc24942658092013402586d3109e188c4268265100a1f8c79388288fc71f8c024804700962e9412587f31d02145c7884265808e012c1324f298ffa1f0479888450e8a3c7c28a85230a3e21043f9883508de3ca42488829028615b40b44f55839a0bc2798cf1f1e62146441a4f5380c6050c0b64f498d5a15fc1f285071e9218ba798c5110a362104415846f102f0e1424947fd8d5a3cc442284eb0d8e18243fe8f1f102d3d460818f4f8d8613527a6c6c306113d2631c85250d953cc63568f491e613d2e353859f06ce0e1a7a4cf1f09ae13a42718835107a3d1e2368490902f0c6440b8f3983960bba78fc7e31e3e210479c8f4588fa11ec00e4f4382863cfe1f2850c9e733ce441a85210fe63c7c4208f3f0f821efc3a28d551e5220a40a18f2d0a1214946e44f3f9e7220d479f8519108a1ab4798c6c70c063cc279fcf3909d220d279ccf1f108211bc07287f30a3a148c422882b1e7221241c284f3091d3ce60728f391e3e210423786ad1e7e123c26b8f418bfa1b1a79fc0e50fe6148c415851d108a3ce478f884108de1ab4246837f0bfa1b1c271883d0a6e3bac26684031e7b04342b84f398fe63ce43e04f3b870a169279cc79b0a4620ac28e88451e3e2104237804d00961b4c42786230c06213427983e5091e3bac1c28613107a138c69a4f1f8a2e144c78f4f378d86040c1844f35839a0baa78fcf1f10693cce12583328c4718f43114f318da6213a797c57f0c5d3cb619b8f2b82860cc2794c04900963c9e19d83289e4b0f942834f238d86040c27784ce9e43050c2844f1f81ca1fca78ec29d06953c6e0e382ea974b15fc031824b0c6a2e941f1813f00393c661bb858e9e2f160400e4f1588de141a6ffc2c11bfd06a60d781a90129099615982649e27092c3184f1187ca2102787c57f0b413c36125832e9e1701340258f049e1303a41784f078862116c04a4f058aee1892715c29d065a38aa3afc0310ebe1d6c36e8e0d00160772781c04d084a1d5a780c7970d413b0605d8ec097730a141488bb89dff063405d8e689b2700bc25087c51b2603da77dc025005e026c77d87bb1dfb1bf43754efb82ba015a77cc5830c5d3bde77b8cdf077e335a77bc3a90766336a2a0c54108ea141a77ac18f019a052a779c5011aa50b4611582d09de30bdc07746ed80ae1bb40d24ed3816a3b4a777c6a9003a16040ea4eed8b3a0e22775c4750a6e141a774c09d004e0ff402d4ee78296053c06885069bfb0a1c0dc832305f637f2772c49d01ed174e2e685d30d513b8e2c486a89dc30a5c1694edf86de0db4354472780960a2419187269dbb0bec71e870303b53b6e6c083869db310bc1cd4ed788da123a76ac18b06953b4e11780448fb71f6c1224dfd9bfa091238dc1b51c921c6c0ed4ed1887a0e6a725c0bd1c953b3e21d83a09d9b00dc0ca80949d970a6434482d29d930be40774ec78afe167a728c2870372012c0188e0d0df21c7c3968e509d8b0bd46ef4e73806e39ca761c09308bd3b062b281b29d7f0a5c0cc8e6a9b0f06646c34ebd8caa0252744c195006e3a2275dc5a907351c5e0d280590ddb1bb438b4eb99b020e2a75bc43f1d2d3ad61b183989d670c043544eb1850216b433886509b0f0a946c34ea988763aa2757c2f91bf23ab638181e09d5710c42a64ea9898a0e7a753c2f91bf13a9616d83249d470ff402c4ea1898a0e6274fc55b03493a76217845e9d370d8c25883989b330a042d686711b32077274cc4a101ed37be3ab8dee9d2f0a943344e9581ba00721a2c2f306893a4e1b183a09ca3076c72882449d23125c2d483a09d1f10f42a44dfd9bfa1ca2746c2a51cf710f404a4e6f854a0d2a72bcddf0e0637e2384c0ab008904ce06281730dde1bac700870901de04cc728c2f31c9f0c841a24e4d86c60e2270ec0b1081201a2707c3630715382e6f580409c1301046f58df89c0f0a941a64dfd8e3e377a6f0c6c3060d1bd601c86f48a5f06142974ddb808e383a6cec0311bc136560188dfc9b1f00ec6c747d382ea376a266c4cd099d090602582408f9f013472747cd851a395a3e5c0331c391f162118e088f7b179c6ce47bb82ea39ea380c03b0e011ee601d8e6e8f6b05d472847b382ea381a3d4c2871c151e9e1e28d94808300b40204133809204ca0edc03103b5016e023805a8487012c1214135809204d209bc049026d015e023805687af01341eb439380660e4a0efc03103bd078e01881e283bb00c40ee41e18062078207bc02f01ed03c601780f081e700bc07940f5805e03d2077c02f01dd0f5602683d487b301341ec4059808e0162122c04b04890f6e02683da8f2b1f143dc47898f8a1e523bcc7c50ef11e0e3e287888edb1f3c3b647318f9e)) (q (ReplayFast.packedGroup 6 0x2d02844d0890d861b047ae508988761aa476f8399073617448425087875e3422819c6c10afa176a3ded0330f7940fe199826b1b4d1e9e8198b750f4e2de2819d03f2065421636184c506152f2e303860312b9015e5e58b67003f007c02b4349897a0d22841c5971f7619e2280c0d10a01420638180f4a0ff06d414681daa0fb08ac135859d03a141ee23785089e23064c78850799b0200726abc6ad1aae1b2a83bc3631ac941d6199834ea0e7170c7685071851a0bd46ca40578132015c0204877813e010242dc4370a06152a331c58707c618ba0dec663037a21b40e08876837b06f40df88888cc7216c43481c310b9198633080930cc541be1258274a0db089414a81ee9c8b391409b506ba0d620bc270882ca0d7139c26e883a9fff16c47ff4717804a1c5a81ac1b5206941a62ae84f70a8d419e0ba80a5151d41961798e2aa0c7125c3da5061901e0e4440a505f88fe1aa282ec08d0102102422f86d308c1416e0c19059894203c2684cd0907760f0468f4d099a0a0f1c684405982ba026c02c471782ba1c5a82bc59f20ab1a9c249505388da124a828c03b00721afc2f05031875a40c2827cf750ced413617d87b2a09702040b0840700cd412631f85b2a08f00ec01b86a70d461352822c0a104020a043ab8a8f0dc6000c0205043a086341c1e48d08a0870efc1e08d24a0830ea41da83b31a2940fe1d983af076a34e281ec1b91b3938461438e108e3707ec38d4f998d863e6281dc2b310ad40e65b783a516cd2d5e1d28b56a06f00441c9503583ee4012819d033078a0f1c69250339a360f2468f475d8eba1d6c6c88e0d001203c2818c3a716c540be2be85a0a05b1a9c35184d0834306843fb502b8c32185c2be85a4a0531d9438e4c438aea163a2f1c28d1cb1177e2f186a30bbd2e9e5c0817516f9056e006839282af055c621815b1755055e0ae8157174d1a6634f86990945409e37e80eea04b182c35f900aa0471ab4365502187ca18ba80fc0630829407619d8dc89f2305ec7c8501b8386165a80cc129024e405e0718d7e861b0cdc1865015807600dc23684d0a027078c38180f6a023050c0b4500f8072403601b830aa01700ec01c90098afa1782803c62b0c5a176a802c2811b39400e1988256a00306d47ffc28f03b93ff66c6839a9ff7172c7ca4ff9810e02143354ff7880e3fd61b283ea8a0314040a94ff387ae19443bf87689fe313ec09b4fef82f6031407b4fed805e060c37c4feb8302030c7784fe988ee3f9e1b986a89f5b02043d4c36500391cbe14381e28573060407b42b587ba1502158c0330b620abe026861d03720abc6ce81dd0f521c9415a874d0ca10abe15782430e5e384c3a686f305721942157c2b1055e3eb43284fe582d605bc06481529fc710e4313837307d93f8623a86990d2e1424283812d079e0c9c3a4861e9fbf0c645024fdd8d5e1b1a7edc46d1fb31b0c3544fd788e20e227eac37d1fa715dc2c74fd182061b0c7e7c4750a0e213426a4fcd86f617f42c74fcb83163dba7e4c3e5082513f627e859e9f8f15fc12486309f8b0f7c20848498c7a15dc424861e9f8703841774fc18aee1e143cc861e9f7f018c13b4fbd89e620a27ddc7830f5d3ee63bb84a4974706fc2cb4b9f889219da1fdc3fb17460fdc5cf43fb87f20fec6164fb79aaa1b327dac38909253ece31c86cc9f631ab4363473f8f161cfa7d7c4ed1e8d3eb63bf86f89f5715dc2c84fa98bce16827d3c3d10c493e96237850c9f47007c02045bb8b761aa23a4c79f0e913e8614d81ee9f3f37ac0774f9d852a08740f74f9b8d2e1a6c2514f99820611b424784cf09a210ec2a44f97809609fc37c4f95844207ba730c42106c20e4c73083da8ac315842a64f93884a0d842d883929f2303145474f8f9e3e0fca7c6c28d030a38327c5c191065a052a7c4c6b50d993e1e05c8f85831602527c1c0b9031a02527c0c43d073d329e348842f08c12d66149826b049d2d4e5a98b59040a329a5a9c21703fe08545a947d18fa21efa7bfc5f31a8632c42d88d24898711dc261836f0d513dce01b8f729efb11d47904f7b8aee16527bcc3f907ee2e327bbc6791eeb1b7c3e34f738076134a7b8c0bb015a2e4a71fc5d703e5015e71f80569edf0a7404a4f6d8c6236827b5c0c3018a2dfa547c02f151d3da62c28f678d821aa27b2c27f036e096c1214f63810e01127b0c18f019a042a7afc4b11ebb10ec1cf484d886a2132701c1751c0603d27adc32d1b653d663108f57866e08ec19742d78d2e1b2a167c2d7010a0b3a7a0c06302dd3cc62ba85909e5b1e443c24e158aea3852794c5ff0d8d3c7e23a85089e2303240a54f0b8c7a1b325d2c29d0699214e237848e909f1e1c1f2858f0ae618ba426c36b0735099613288529093163c3c1879c908b018c13d484183760baa41ec7a30e6a098a41ac0b100d120ae20384fd86ca0e1a132cf1f09fa20d413284d7092211b4271883c905311bc24844fd89d20996132884909fa1f043f9c6ad1e811df61f28eea89fb0994424879b09fa3c2c42644fd89fa1df436988448efb1df43a2878704ca212478f80490096144428d851d0a32210441587f3106a0f945d2850d0926050c1bb8829065617f434e858e900b092c3b6c143066513f61328849109e17dc3be87871e3e1ab402384fd108a146441a8ba5092612441bb84d70a36) (q (ReplayFast.packedGroup 6 0x141435442678da6099a8c7c5191675099e1338521105e45fc6d2c1430eda3694198517f8a322382133c31904cd45f628c8a1884cf148413383dd22fa1b4c28c89c0a2fb1b4c28c88871026050c3b68331053a0d0c04a805f035605aa880c0af0d2943ae3618103099d43363228a2aa1470b2c1618094a14336c4183509d8bfa3f527f3c645142d3f3608181e90d860c2a133c2670eda3f3485b82671f9a148c4ec831915693f363b6851f0a4221fc3b685210a3e463a58ac3711fcd22c626e84e716291e762bd86450c3d099e41783cf0476428486690eb22023f341ff826711910ffe84e8db12145099e43988b1118a070c782879d0f461e0c39a8f7b07fe099a880c1550a4646c44c889d9155a2ad42bb8f0503861e743c185fd0b2143ae28f851921d61b4c56550eb905e427428f85190a420c6488050a3a146050c0b58093012214240b683310d4a0434875510190fe44044ef4fcd905e4284866823b079e27644fa89f10aee3c143ce89f90f063f32880c143035a05aa850c01b214143368be90b986e60d942d2859f0c22073a417c82f0666050c36990b9219a147485b50cda1ae27ba85cc5190a42469a417d17f07ba0f848c38247220243348cd882f0a3a23343f5809521720cc41a18315112d46ae01b84d4905f466c8bf86d307c2461c417801ca33745fc1f083dd0a3214848cd91010da623828cdc5210a3245fc1f083dd22021b4c8cd48b5916a46ac458851b118546ae28e8523155522d628f85190a4222d28bfd17f235646bc8d9c8cd0a462ad28d8cab10a4623228d7d1af063222028d7c523235b0c644ec51ab8a3e14848c7887ea2ef44fc8bb89f8a27f0c6489f50b7a16e22028b9c31922e546a61878a789fbb17ac7ee51a78da6466c4705115a22a45d618c9174a34b45ac1a6832ea347019c13b51a1a2d222428cfc31910b9467616381c904e9466e18c8886a33335847d85197820613528cac3730b11464e1878a4aa3230c5c49d518f863222fa8c6c12d1e3d462e2be860b0b41462618e8908a30f11f40a48508a30b1afc2ed518386e20fb28c0c36b086a0fb28bfc1430a1211f41b8917d9b1a0fb28bdc30f0632296a8bcc4f50f4d45de1878a5aa2eb0c5c4ab5173861e229a8b8c30f14dd45be48d8313139545b61a1832ea2d70cbc0c88332a2d30c5c435516786e203446c683f292b318242f98958a2cb0c6485f51639aa2123c248836522c3037c00e515f86ca123400e813f02d942d685a8dd2a2bb1914695515b87e610b420a515981b639c28abc0db00394556048834c9cef123c24883651ced2c362958b0ca20b1e743c18fd2a1df0c6487750b3a20a42ca86fd0df1035040608084d2a2a70a748a8c1910695453e18b8964a29b0c74485514b862a29fa8a3c44b228d44e600c9138a29311dc00e5147856e19ea8a2c59f228716940e48616a2831ae419e86cca27f0c544dd513d862a26fa89dc1a7012944e604683f2a26f1afc26551358d820c1a890d12113d944ce2f78fdca263180c363512f8c7e17bc6e9512d867a271a4e2c3151389270618a89c0a25717dc33c51298872199a893c79b224b1eb433b4d2b8a5a34aa891c6b50c7e1b2a890c51113dd2c065808b06a23f02f416a511d86860c22695c3911a552c0631f8b00a23718f43228b02a16b18f485a5119803a445e23c86a88f7b03f426a47a78f7a1e9a58bc52d162d4456488831d1439444e23c81071e9d444659d85291661443e1878a66a21b0c5c18c896290bb0c7442e510b8b3e1a3420a5109a10e28ba883c08b04ad441618c9103861e209a880c063048e050c7a9816b0a12032c08686a5219a0cc47e5818b007243aa87fc4e31ba543f61c885b2a1f718f42fb8d56a1f31e7431250f786762a8287ac3990bc943ce07684a4a1e318f46e950ef861e2a02876c30f150d43ae185834ca1d3188c31e90e78f3e1f6436649c3862a270a872c60d05a9438e18e8d4ea1c30c645a250df8632215286ec31d1231436e31f8f88a1b3061c04a50d786322be286ac81321a70c6442350d186322cea701c02f1c05433e0a4801ca19b020400e50cb8d1e1682864c5f91fa9431e18a887ca18b0a6c12b50c3810a095a860c0c901d542fe51790bd862a271a85dc3050d8927264e48315146142e61238147012942de18c88cca16b191451450b3903e42c618a8808a10f0c7448b5049830e06ca7f9c4251fe50ac613f82b08ddb026c376472782fa1c9a38bc09b0e2d410e35a90489be308146f84f8d80623e327ccc4ef1f31364e0c18d929dbb0a3476e4d998406366270cc2811c3141062219086a0630ed48184ff1a082410a772c17f1fe13a8e0c18ee4813b02747514ca7817a329a7c3c2971f0d15860c6856085a302f41684ef183023bc2120c28904811f3e21087ce8f970a2c3e547c580661f12857c21f039d216e0c9885a80b3009402c50ad8bd23cc271fc2a31c7d42ae0cc8e069d83063476047bb805e1eea380c0b50e0114060c98500a15316fc8364ef383263bca853c29b049d427684e8068a14b183c1cd50a387de0fb41b88f2104a94286128809307d9427e0a1850aa13b0214128509b887e0a7c04a4e9b88763a6a84cc1c304cd425e0a1907aa12b0be48485093843a38c2848c1b503f2076a847c43f0332152a397c1b90e5d423605e80b90ae1422e2fc85f10c06) (ReplayFast.packedGroup 6 0x44828d5c15f246d2ba60b4816d015a01a2555c4bf0d512aa6555851b0a222aa2555caab0a2a2ba2823c57d1ecd25162f98944920b0c5418e8904928b18244a250258d661abc52a4d6389ca29e20afcda702be1b548238381028604ec09f8d631b1a152a6b1c15f0daa411c1c092670276358c81291ab0d8649941974d638daa34bc133815f208e0e046b19278a4eb49d450e84e513f149d627584e913dd45762748a509ac7057c36a90470702358c35385a1095e49d4208869322b949de18c9249861e492293ac16302c2048401a92529ac7057c36a90470b321a34308927510b610440b181610e12358c35484b3025549d636a861102be411c3468d2f04ce10442cc838124ee49d4933832ea4ef1c240b0816324ee49e67b99252a4ef12bc09051ab827e3ff48d59252a4eb04ec35486c324cb49941a650479b4e34bc0a1813b208e152c42d84310815411e09f826708161a342cf85a70d4e1a8c8238eee82bf36940af527388620f7420552718a3227e23e8c7d11f613f9e50c8a1d1fce355a935c4370a9949a601a8037025134de5bb8d23075e34da56fcadf09ca13ac9344adf95be13a4935526f8a222bca936c1691ec2049256fcadf09c62be292ac3990bbd057e697925509ea49b401a80371b4e49bc0af8128a4df00dc01a8126a4db0e04929526b89b62c62934c4df15cd49562a292550da9499e12892658116494a92acd2f04ce102c349868d0b3e169c2c0915d839e494c01a8039046d34be92f915d1a5e11bc84b81430a1a10dc9225025a04a494a697cd2f22ba0e14907d255241d498e50984e113f549862bd863b0c4145766d2915ca4bf03a4176444787a2111a92ec52b0a5227ea827c449209d45766de915ca4b702242a59046a17742ec3545259831605a292bc6030c122462906c6031459457636a8545241a47ec69780e509261a9c238859f0d0245746dc92558a3614444ee515d873a36e42a28a0913fa285c8ae8a18a41b48343f380e91b4e459c2495253803a494609f8da6a49f06ac0b780ab024549362258d4ca497146c2888a42a4930c5c496515ba2b6104a923c29304a134be6d28d2ea48b0e1491fc36507d9408e31e9022a1a715f48fb46db805e1b6a697cd2f21a60c64288923ea48736f4589523f8a3648fa920c6bf20f148fe1c28ac6a44315ec3228f591f1134be18c92210daa48349054447888e34ba91ec6c103d215f430685dca41b36bc209868d0b3e1a9c9065161a2c2124a869d0d30da948ee31f85ef0ced434e91090d3246d48e618c91a8a46f0c6490552358bc21774919c43d0731434e17090d3070a36bc346859f0b4e1a9c3518da7027e3bba910d221246310dc42d854b245f0664198522185c24882916c52b09c2355a915c52d0d9548a6534851514891d4e31e861f0d2e1b32399c2b30e661d4c13182690476013c197816f066e489e0ce8358a44b0e44821522386ca0fc2910c7e70da9486e2f3859ea40b0b0c1184b0d8a522c3289cc04502511f9e36987e7240a44e4905d20b0a2a1444565520b9652146c563515f8d3a0ba289cc2670fce44e46a8921b2416018c13387e7227248848af901ea443099c6b39208a417486c13387e72415487e19e8a6ea1434284197521d9656144459b521ba40a1f9c90a5219815e019290bc52d0a522c6290ad2131652145c47052138a22147446d520f93be145450452058da60c643f3920507e20d941b882672412221a902c2670fce44e49078d51240a018c8af9208a4230c7448651bda37a0324199520f84ce1f9c9059204a41b124c0b18da6a41744e49058da7027e354400e8365082a058c249520b885a359c1f983712413039424952079416144450a520586321f9c3698886a4070c546a24887a406221c28b8a08a407144428e8884a403358436348fb838623ea8ffc0e520ad457e8af91628b2b1cf43c182e923ca16528f9c46f23e547f630885a6a3eb0c648fa51fb8afa182c2cf51f9861e26028fbc6bf0d5147d636991e2a3e7123c8f8c365071147961bb80d509251f9e1339187212e47941f087e723e214743fb801ca3e30f843698847003947be50e851d11211f9e8f2826708de14248c3909706320f848f7851d0fce433a8f7c6d3102600728f2c2670da6425c8f291eda3da22fc28d88e0a3db148c28e8acaa3cb0c648f251eb885a47a621c8694a3cf479c28d851d116d479e564852311b9479613386d3212e478e8f189df0a46221a8f1c51b0a3a21fa8f0c9e10a4622228efcf690039476618c89f495db2bb428a8aaea38f293c2888a5091872664288899a91832304288851711852306574851d1181099e36991c723b2099c18c91dd95e6144457c51db858e09ea8ecc6d304ce471c89051d78f3a378c8e751d59676144459848d18a4223428e9c5130a3e2772884d10d22112346289851911a1471e36991c6a3a30d941c551cf8c8a1ad436551cd83d244d28e3c267238e0c648e5c5190a262ca28e4c31712a5471e13391c58a26146450451c3863a243a55fc5130a3e146455f51c18d863fa28dfc0ad00c946f6199916d02993c1611d8f04a37714ac36550d78a32227285bc319114d20be3e387970b65099e417826721ae369485b51b9874e1a628dbc57b0c8a43f28dac51d15f1435e36982672362147486b51b18a3a27ba8d7c519110d469e360830aa337)))) (q (q (ReplayFast.packedGroup 6 0x44368868a2ea56f0ffc279804ea56b070c0e08902a5630d8c1ce52ad8aee187a94dd25f07fd4a5e2f68b48a51b144c28f8a42a517144c28f8ac289f30a5c1a643ff89f20ffa944c31913d913e6369804e87ff0ffc6df8da509f246ac18c8513142113e66d283ff1b7e13e494483190a26283a944c5f721e249be1a88f7689f313e48ec51ab863227da87dcaf10a2a2aca27cc5f71f621f1c36f87c10f3615dc87d863d0cf2187c27c91aaa4c70acc7bbc63d1eee3ec287ec31514b1103631d90fc87ff0ffc206804f0c4a3df629b8f7c881b10341ff5251936a070c51851258f0e4492206cda52352103490fc5131661103602786d3235236947948da523521034864c513235236945098b3303860acc31e8fe986fa4a5a206c40d1e53144c4d4440d881a110c2898b33056618f48648fbb0cf5103679485130d86494442182ed1b4e00740b18fe91b021032794c513243e29bc59986b91e5146a66d28b0915e6268402791a921cf17e4159863d0ea619e241ed103103d0ffe41e8625009e1b4c87383ff0a3e2b621ffc143066608ec198833721ce0ffc292929b0c7a481e28f8adaa1cf18945848ae70d6e013c0a1833106660cdc11d90e70c7a46a63698b0a9eaf1f5c3674a698d6e4264365483d907a2c242898da5166120f602786d314d2369428989a916262ccc15986b70c7a36fc50981c325121b3419b832f047620f49494f298c7a0acc366884125112c9635b86b914cd29a657389a116161adc6d28af30a5a3ca40dd81c305d627e23a9c63d1eae13e43a948b1810e153a312c6250a26145455a462595e6147c563415f88ae114404a404f82be013c3128b37142a497c027862502be2bd42898da5164918963128dbd009e057c6d2928c8c4b1894027815f14d222c46d2925f21a30c6490348b18a32013c0af88b1251a2b840a192910d5a14ac198833308ce1a9419b8db10d9e1f5c3bc84a501da0c2a534c625009e057c4e1925f02be013c312831514d122c645884e115c129a628c8a5293870c644e14625809e057c6d2921c8bff144c534430d8bf22cf2027c30d009e43442ff862492231a9c23892348c4b24446de86249fcf161400e4625809e24446d28b29061a26b40e18b192352485c35b862509ae039424884950d4a0ddc7bd87851aaa4ac43674625809e3694594830d163211ac4d691a9242e1adc0e186250d9e473c19b92ad167118963ea87d70f0e1de47d586251ef53ca631e82b325121b2a4b8ce172045244693785ff86320c360279263061a497c50c430d809e4a2c9318f29061a36f4921430da516013c9318da5141225c479486ad24a217fc48889c11b7a27f429685fd1f623f9c3df881303d21b0418689fd08da477a186c7771aaa11ac29684a50d9e03b4186528ba4be498e6df804f13de36948e2524389c627f28dcc37f09253ca60278f29143942663bd84a49e53497c93748fb866e3cda2ffc1bf0bfd1fce6de8a02809f1444027426781da0c12027c2671b7a013c6df8da506324a2a133c04f0632099c0278dbf11f64a7c4089263141e49744fd8f290fe61efc6aa91cf141a3f767b492529e531ab43528f290fae4ac47164fb99f721efa794c4670f861de47948fdd094a243c50680ed1abd23ee6df8da52515099e0278dbf2132013c6df88fb04cd426689e8143256a3df2133c04f1b7e44f40a18ba5245e142c13386d491f74a7c89e404f8a2249bc02784971b4e050c921404fa56e49bc6df804f0286284c4d48b311626070c2bb852b0d6e039484c87d50fae23ec3c387791ef63eac1bb849509ae46e284ccb310d9e473c19b92ad165d23ee3ea87d711f61eda312c3a70945013e9378dbf06620ccc94f83370476284c4d48b31162638b40e185770faa1e1c398879b24163dec84c862506ee013c1e78412a56f36fc95b926f174a48bc84b92a4a56f050c95252b58a862e92491c31512454ace18a891ea5630cdc85052af966e146457f52ad8d8242826e7c6c31b9d49be9378da523954aae23b8f68a4df2be46d2926e942b0c6450a49f1863227c2954d1a9143944f618c913ca54f47e44bc50eda1da28ba8c9d19313d14a968b88a12a20b441494945ff8bfe3eda951c31912d54a867d684149f6f1b1c6b08faa8e733edc3d546d98aee11a436c87850e723dec24182e8a51315dc3ea87d90f0e1cc43cd86df1ef609a430f92890cf54a7e237929091f7119c2ca4795838223ea35ec2d90d7a1e5294ece171f554a6e9498de30da10b5e16b8620a53306ec17745fb856e17ec33c52978bf2420a944c04f06ee0f3c94452958a32230a4d1c5291345439e87392938aee18821ffc14307fe142a948c1431e421434917926aa51f1cd43c7528d8a321444575528b8a3214444f6528988861032943c1ab017d4a1621c8b1507e539ee01d8e7aa50717b47984fa582863e92940cedf074149fe26784d10876152a93ec0870a99057e6d2815ea4f7024422f4a77862a29da93cc31d1239499e23b86a882bf36fc0af5265879e0ddc20552378a56448a8d5caf10566266289ccedf0bc12e961998ba5066144ce0c591389eb30acc33c47918f221eaa7abc7ad0f561e6c6aa86cb0da21a5c7ac47538f5a1eac3cd8d550c463d5c3a94f758a3614644ec4d2f886e0fb255fd23b1eea44ca2d1c57d0b452aa655f8aa882bf46ac0af91d31a5e) (ReplayFast.packedGroup 6 0x166c138859d04de073403187091d021b4c79492db25be0e0c0728fe50d2a417400e90c901f635440694fe5a5b24b3433580911b1a03ec7f252cd81160a94966801ca5bf3d2c96b92dd8a0e2aa296dd2db08da3d2a8cbc6c3070e0d8c8cb52db9fb23ca2669c43108bd32a6335869496bb334c5ae820119514b6615181eea5af1514286813d25ab153421f84310d290abe14782aea5a710fc73e808f0cd5412e0b081630255411601890449f87018c7e1904b10560d9492283f1011a10dc237850902820072908c31924214b46237850d02c620a2865d0cb0d294b3e18592d1060d43fe2958b12a1973b0c12b504ba09609d416090cb01ca1a3c2d086a303de38bc87f5107803a02540d3813902d1432e825827500c60e1c2c090caa0973f0c825809304ad241e18c831d120d0ca619d86cf1c6e0ca2825cfc3220e412c0728d51092213cc82580e50e123f0c8838d51092236f47d092c70a0e017487f92cf02d2048486480ff02a54b4614e819506954b3e08a8fcb06094b1e2a292cb0a99412e7d08fc300c60174384838706c60d9c12b808f053a1b4c22f904b0a1a141c0b1854d1bc243fa825c54b25723ca49518f5115be34dc7e3d1150a5214ac92e831916253f0e963857f1e5e18c47e386d310560d947d0904b0122363478e8fc31e524b3607d8304a19305840668120a09720ac02e87091fee4324044803710563fdc23780e51b7a1534284904b02414326237809522c604f424690c90a114b2e09e81a702d14b1e96392c90d1209d2964c29f04ad4b1e2bf86810b414b1609c80d7034e059a88bc6c3222d340e235852d1b8d324e6778d0306aa324a51ac6cd146a1b2a961cd51003a037c2485275863249d28bac31d063217cc48a50eba4ea0c6493a921f09ca45d251bc10321d6134c23b839a946b450419d8a370a5228d2960c0d700394afe0318410a573038c17852b789e61242953c6c31db54a8e7a884f49ac7358c52d5289835a15c28d4c6b5150933468a091a90d990f2e22483ca98db0d441a98c6498cf0cec192490d921a0d441ab8c6c921b33441a98c6692170c646ab831d12161374486524992960c5c503521f92920c5c4fc51d9867a46a619d8a3ca2df04f4286410982123d3a89dc33b064a38dc36850ff85e23ca25a9c51315392d465a9821b042e081c5a850e781961aa2592c6ad164943960c6854ca1bf06ac89d50c9831a05a267fccff06a233aa717c3071c5e0d2a85dcf5122f106be42a857f0c6a10e4864859f0b420d940e481cd035e194c32b81ef21be0fac344827721ca017400e8095028211f428485431b0e065c85d50e5a1c63ca286fc6891f7d06be0d786d4a19315fc31a8439219209d434290dea19306bc2ce90c923f61b52864c57f0c6a10e486486810cd143260d786570da93f760dc87268cfb0cec86d41af8afe18d421c88550da6437c0e481af219219f42cf836507d63f74360865f201645ba7eec6d30b3e0d9421c83eb1fba19a4045801d028214242af916309f919f62bf863508721b4c86f8855039206bc86486390bce439433486c10b8a170c87191a90cfa0c6418b89530a2a24ea33ec1cd0cfa4b02871c03701123f961a583048cfb07240e690e307d600641b88fe521ce43fc18e867d0892242287fc2b706a243fc48651a987d245be0d4801d22de05048b8c05d02d53f960d4809500ba3f928b7c095027a14ec00e916d88fa1422873c53f02121352872c57f0c6a10e436990df0392197c30b467d839a0724871867d0d5a1eac6aa86cd063a0cec48341af80c63efc1f2829905aa020c0d78fe4a1bf09e42d0827500ba0a648728d72a19307240e68f289fbb10e4352847d003a022c80586689e531fcc864485584961db42bf824b0c6218d421c8fdd07d60dc41b2859f10aa16940e681c91e524326924916ea02b28c415b891a9fbb15fc12586350c62018c7df83e304f20a6434481c905aa020405c801d027e05aa794c57f049618c431a843907d60d941b885a50b3e07240e688550fe52416199832f0276381a42ac019049645b47b4832f06823a5c04a868500ba09da3f9c31912091d4e31e8daa8e67013c36983ff1e521d4c399925f06321fca399c3ff09ae1d4c794925f0e651d4e1ff84d721be3ca47ee8da510aa497c3a984e3243d3f7623686c31fb6123c80a8fdd06fe16223a9c7530632138c502475386321d4c27189fa90ab0ffc26b8f291b4a2152794c3ff1e5243242748dbf23b143266d290e71e530ffc79490c922e236fc6d285131ce945c66df92a2a19313a46d28dbf22e13ca66d290c91e522682864d1a91b7e432290fc31912d945c694491ab0ea70acc31e87532255439e90f8b08a1bf013c36983ff21be439a3f9c4e30fe5437e02784d721bd439e6df90e707fe43b6274913e95c713a42718ae2a1cf36fc95390ed1b4a4ae48b8830f21ce2a2294dc6bf0bb9494e128832ea1bf36f407281ad257e3d840b443ffa56e4b0c94d83ff258a437c072925309214b162fe8fb10f821e1c7e9837701ca1252961c04f0da64b0a3c1c1430a191cce4d98a2f1696070c07284950e6617e41bb878320354b0e1ff8da5256e21560728854a4a711c49294855892211c442a9252a583284c28a89e8a57f039409252bd8d6a2c7a95dc08501060d3295cca3112f2439c509485590ae210c42a90e7100d)) (q (ReplayFast.packedGroup 6 0x4b3c79492d10b4a4af435185811f420c2c969c03701f60072968c06304de0ccc0a18aa8a59f215402e80630da647ec2cf85a70b0209bc1388333027e32a295ec68f04e946a63678dc123513f0e3698fc3009d12ee36984ba9163020c45850eb92c20c5c51545998d6e4af225dc7090976166426b90eb131a00dc07181268b3336fc13685991f8715fc2d2859f1c823f0a935c1031b9e375c7a6459984da47ec2cc525ba4d614322ccd1150b3234da922c2a50cd5475e21d839aa0bb12847c847bd8d461a9c3de905c930f15fc4c3510d862644064a4851912ad3ff61f0840a897712ec13685810b4a36fc0e74fc38d0218c225dc6d31e6a3ff42bf84bb00c63f0a654cd8d003a117c0458ca8a0bb363492d801ca0173b6476886949ffb12ec031826d0b4a073413781af1f873ca44d18f09803a241c5544e1d88f2034a483c47d0282241c697850c920f141c28483ed0282363225dc6d30b0209b42d2826f035e07348fd90eb1e52018c554847b0d521b0c27a890709760f3c1ba90890a0d241e384852520961422482c0950a87150c47ec13d0a1112ee2cc910d11fa0c5c25d48fda3ae25822ccc319120e0c7448b8645122912ee8eb8a2a84db12ec36988fd070a09b43058599009e3874034865322011666305918b0da6017413782711f86196c32c8333120a04ec04a86c1201509b647e8383070a12ec369826d009e01a42bf80810106021c2cc83eb1ffa03a400e8d51229a4b0a2ccc14308de14249678ba484db23f413681cd1e1109b625d885500ba23f41c183850da61664136826f04e2491434a905d08be35448cb524586660cbc482813f06823634335426d8b3212ec42a805d11fa0e0c1c286d30b421a9c351919708be09b413a8333065e0b0409d8ecd069a07bc185426d84da091c6545197811a36345add2c301be45322ccc4bb11fa0e0c36987090bce16642ce868f04ea3e845ad92c3006e03940934b5b89ae123424386a90d56453400e8037222a3ca47ed8305066e2d6c4008317103d453609f80d3022a05a247ecdbf09761b4c47e804f10563ff67978681097d23f625d8063070e0d9c41586d30f062aa20cdc13b0686069c07f819a89771b4c47e8ffd1c3a12ec3058709229a1e9c01d83631319453647e8ffd0976438e0e7918aa1930c1c766830a9ffb12ec2be860b2316073486483832586402c3528ffca19312ec305918b04e201740318fc30cb2117c384838720a30d8c3d348fd8976462c47e848d20a242ee17681cea0a323f424384bb0afa462c0e68ffd9ece3ca27e1c60b0d2a117c049842f0bbe40cc0f648fd9b7e23f271ac4ad0d5123f625d918b039e12ec27a86bf0afa182c828806300ba0e1c7a583630bb6178432d865903da02548cb8543155112ee36984bb01c60bb425dce350976096470e88fd070a01a40578695097e3fe2483d175120e0cec6e948fd9c6a12ec12c8e1d0e123f0c0578069059a0e040498295052e0e6c47e4ff38c3a3fca7f2c4f501fa035c86480d29f8712ec12c8e35105612fc70e86951ff201a41c081cf1e52268c76887090b4200743538901217538d6347859d05d638d2740c3631ff938d636985990976096471a882b080e01a404392451fee3ca4237825900d223fc05680870106179c7ed86a90a9a1aac284812d02c620a434084d70c6208ec88a8e81121a14ac9244e818d8e1f043a28f27120d38d671a8f28930f261c7974e358b3212ec12c87091a8e0e141c180690102020c04392cf25b64b0a6a3d115197a34de28c921e99f70c5c4a54cbd8a32328e18c914c993b0cec54c4b5b8d8e1efc6aa8e2d24212d4618580cf0d5123fe0428083069523de4eb823f145d12ee7408e1d097602bc03482cd070a0e040458093052a0a5c47b86d311fe263600e898b81ba0bb247fc39b0e1223f63d38f291bc213d247bc68f09773a0470e84bb0d2a23dc4158365080e10e40348fe31fee02042d081cf01d200740a08ae891f30c6447a48f789763a0470e86d30d2a18e4384898b1ff201a41c292d916a223dc47e88f9120623fc19d84e70be6374a4c5c57f130f18d432b824e921716842c08e9505dd2406969843f032605042a544bf8afe073c2d044bb9d020ddc2cc859d097620ac2038069010a020c04380ad1e120d2c9228ff71e523f6c369846f0bce1534284812d02c6124434084d70c6208ec25f8fb1121a269429589ac897f1f043e387450ec63c9c4c58989130e351c4c144bb8b3a0bac7f28fc30b3a1664740898d1e760e0436985e70d0244547948e1d0e1212ec25f839d09ea2b7c69b852b2422269225fc9a30d86446225dcf290a4a12fc27a8adf1b8a12ec4858ca319da082c48144bb89760cec64e8cfb16b632f41088900897f1b0c35484bf1e9a0c2c0cc8e34934700e404590e2931b1664740870900d202140418087015a0d2c3698f29222a26349678fdb25b64b444d152db80d2020c246848715d243242838152a59f3f6c2a6498da22a3ca41c3836703de26348cb85071347268c486498d9e5237842a644bb931619144c644af897612bc35452cda52a26b27f2cfc30b3a166474087091b62094c042808f012601a42a484091e761b4c1758f29222a4b3c35286c30a9a13d456f8507134634da7e1c6811e5d3a067e1826f0b3a09c42cd8e81105606bc8f59244835f06bc3184e819f86) (q (ReplayFast.packedGroup 6 0xfc427a8adf0a8a40349278127024a087c0b0841108a63594883827d1fb60d1c1528eef146a2b7c27a8b29063220aa51accc71a46350469f8caf1a6616bc1b08ff290574c347bf43f184da04143088381003a034409680d70b4232a4161825507e2445c068812d068e1aa484b86ab0d7e12cc41586390d0e3fe4765841102c22f1c966890d146a44443ea874525ee2d4a5e3c9c1121a14a489e482b81a220ac2048fe504521a52415c4110d260d1c91c92cd23b220ac3a791d4905732fc5e3825d19a91d3e32290cd061e2a121f8c26d0c2204141c08ca910560fc41f98da11b1205bc1548439230a3d440ce913f259a47641ac87510e9e1d146aa8b5323523c9c11f9110a27f44fc289913ca2bb11f40a0850d105605b2865c6a501a5425e06b80cd1fb7049c092821f045205847ed500d81ae184441583f102da08a406681269fb710440b784530d0e0a9c86f42c3820a09b4308857f05863c261c2859e858709b40828ca90c2215fc2cf89871056100c1ef82c318da1ea4962809521be0b2c8ae42c38586195c34a4ca9809e041413686110afe167c1c28ca9006a00e401d90b3046e373c349917899530e0497f801d01ae04fc199816d02d2017c2038fcb0caa3cba635c01d01ae04fc554c47924cd04161368611020a0724163919d2316169c2d0827b0d4616042bf805d0da63b6c654801716b64b2486541058da609b43088aa90d1204140278c6d260a31aa777c6c103d248d2717c0ab00d131b64d190b298d7482c5d8c319241d1a262c083830b3d04161368aa90c2215fc2cf83830d1211bc5d88c6b130e268c8b187a907ce4ba4246916d0282153408280d298d711bc3c1909716b63f6c1f3930a97632aa413686890c2215fc2cf838321664b0c5ad801d01ca36f44c3916d02820f9c2b0854d02ce020c03446898c2215fc2cf8383201a2d6c01a8039011a08dc7fa86891e5d2aa613686111e962ec48fd918b0afa13f4369838706c64c746d4924115521434283813d25ae153410e86590bbd2ed66368ccf06ae31aa5d8c6d304da18447778f09009e38bc96e89a315522ed47a58bb125ae1b0c081930509a21604971c3630b3d4b7685c9239a27e14644e0d239138138be13686111dde3c2402782cb05864b744d1910b04524b8c136861125ba0b0c784804f1e963bbc4d18e2f1b521ea41c3836325c2442c11493130a1a141c73c87a6a6271514344869308814b8e04a90df01fe04a27bfcf7f142d4b86361810309a14b76136861105860b2c7848f4b21662aa496e859f0b024c1296ecda9070e1ea46c093170d89442e2d385a10b020e1a784ceef04da18442bf931b0b3e13f498e83871e5e18d432a865725c6442c7848d80a5830cb44864f09a1be3c240948303046d442e6a482371e13010c034845f26253bbe13686111e96442c02792dd0b4e167c35185811e12268c9608eeea5bb09b4308838722164b7427a8d8109662ec455452dda216013c136861105864b742cf8e2f0b023c268598f08a5bb09b427a86111e9636a498e83870f52360425992dca21713d413686110afe4c6c2cf84fd263a0e1c79786350caa195c97192e122163522970d0df046e4c7c021806925c20252717c5a70b3e087471753258d460c22777c9a315d23bbc07d813906160c240f2834aa64703fc1a545998d5a1662990c5d50d514c7e08e8236a63b00641c3531b8afe13f44c3531983320d2a98bc5070a1a15040c98094a62b1b042f05313a1be05ac09d809522bb010c05f4d63a2ba358a988d30904ed4c3e3608d510d512d6e6a88b5b00394c3618c925ca61702242a64e2f8d4638ba984c6530cb6095a983c693082143fe0c381529ca7114c7294b29a42e43fc5945305920e0072981cb050c8a2c22980c4531f894bfe00e813f0661499e07e80d2a2171b0c9334d4781ae39c2484c27904f60b0412b426d9a8e497c6a3826d12120e1490483850d4e442a484c6d31212445428d919092132424369911492130c7418c851b1211351e6df8d46a5fb0cc40c58ba49a8f1b4c6a35191a32227a297dd1c914254be665e9114a5e304b497852f7847e3c9a97ac5371e3d4bce0728fbca32f0e0c2388492a193194c318500d930e43248cb900ca5cf050c0b551eba14e4a6a8f4c9a10a3226b285cd0b915f2146c55a50b98a32147c5654c999ff21a5264bc13f01ba05b25dac3f1217234bc5d8cf4b0a0e47ac97343f1a1720fc41f9845323d1097e5d88cbb1782097c64c4bb19762096c1308bb497632ec412e8c96a5e308ec793497b867a0cec4bd52ef86760c9a976c58125d70e042cf529b8bbe4a6c6c5516d828245b2974c4751fb1495694d9254a5cf42e41f652cf81264b3a972c293053218c2971c57f0d1e1a2427e8f2ea4f7020c93d52e18276059a967c08705990276013809ca57b06440a951978126093a864c57f0c6218d432a900da1720faa5a9cb5315313f0e14e82569c8323dc4bc42438c3a090a25dc37107d509b625d925f097609b48fd92e1259e3f0c02e8f291c82169495e86a70d4616047d08247232e4322720ce4106660cbc0b1834109263e54352900d1aa14b8625d80e51e52268c25d826d25bf354424941af8afe06ba25dcdbf09754b6e2888842a2bb13ac8ae52d1a5a23f62967c6d30b3e4b3c2bf804ea5a3445c8a444bb89761b4c13691fb1f86) (ReplayFast.packedGroup 6 0x8fc6a58e37228149fe0f482369a13179c1da8d0882af055c93f535f82b206923acc7c50eb23b929aec1e9058e183c11941c7838e4ae29adc0db01fa13bc0935055870a415479d53598bfa1ac484e51d5803611ec8bfc50d23aa141a84ed2011fa536ae2fe909c952718f42fb86ad0d8e3ddc67e87c6915745fc46648a98a3a146446248499092145c28988a8909322ac2908a928ab310542088377079e21222a9c5530ab236aa9abc01d02920cc29aac3dd0a72141a9a9c24b20de09e405780669f7717e47dd53518bca362c317534f8e1204829a6c227024128162258a0499f70c6467d534b8d3a164a6f3cde70b1d4d263718040a68f10240335345863227f29a1c0af02dd4a7694e8f0aa683160c318533f858a09ea99ec05d04f533f61548cfca51f08fc7d5928f04c54cee2588d8a89ff0dc427f83f2a673439c00e533788de1244788c50d1e22141a99ac1cd205d4cce0e485a0a6630e14247474f887e1d3a997c3e5213d4cb621f84371df148be0c9922e881b17c42064c1382f605cc0bf8c12a2b311bc0a49158a65711b497050998d6e4264367532989e61252791c46d1e45427684e84e924014c9e0818126a63f18f4310519ba3360cca98ec2cb03de43262c190c8906b101441a531b8192032c28453138bd218fc35a8daaa61b1154205530b8ca63be2982c28d03c14c0e1f08374a5b71a9418352d7843e0bf46ec52cd885e0e7a963c6111e1d4b160f48232a4ff2e3c5f2815917b949a6934895d0bf22592934c6070c022d1291cc0212471499e1528666a49f0804554524183220cb47734c0987660ed4604523f86d20e2291cc20d0081483e041809108c147fe216923ea3b70f3c28351d58326052a8c7c41f08522f328c2c01b071137f65c58b7d16fe2e146fe8b86a2f3167c0e94e9f814e3a7a8b1c29b03d9457614a82d4a2b710d41b583a0a27f088c0225127801a004c6ce500d8afa40324dcc315063226e2888c10302510bc607382f0a20f079c04a5103803a35d606c82ec9ae316141cb85e09a5f072c6b885a105de0da46ba43738d4e142428683731a5d435631e91251f553eee224837b0cee3eec2c750cd8bee0df427485971ac244c2858c63f215a425e7dd912a9e033c042d9506b8b06177280bc7970fb1403630685a09fe70fa42834fe5a1b6385c8564f919a9208ca67ec5770f161e7c67e85908c3f449c30f4efd81ca36f49634e99950a0c3c5154d7f849a091c0274c6d816e00d40cc8e68907b0dac6d08f6d0b060e823ddc1831d31016602c8efd0f75202605b855d19a513662bf86308343068408d8039006e0c6418a830b1011068608d8039006e0c2c41e411b823635fc0d084d724d1046e0d084d90d4a046c26b8dbb20d5046e08d81a109b2139c36183151b7a208226cc1a109ae00dc01a84d91afe04a226cc1a10d4a403426b8dbb09b1068680b84971fe6425c27a90b11fe63e4480b808d092e02242a6811b007600dc01a8c6d19023f940d04c6d811a405c24b80890a9a3fcc08d86a5010206cc6368f2125b542c67f99017107a1b041c88850a12f046c3528519107214746dd87f6a02f3fcc8064f919fe63e44806c81f107e1b0c8814ff386323fcc08d90b10d8614ac4074ff3807200dc18c831510121b041828815066e17cc3e84fe581ca04827edc2db064d3e46295811a907711a425148258752343a409c7450649046e08d883b102620947bfc6c3201d3b6629287d09d9718e46e94dfb807200dc423c6a30615204e18a88468237211c4098dfb1d96046c1764ecb9bf6125c01b80351c33048407384f49bf700dc01a8129024e405c86a48138632204a69fc7870f363cc467ed293037608ec13a4cbf8d82403a26cc49720d620e426c88469953175c96c4c9f85da074a5ffc2f91c3123460318412918323444604bc7805e37ea3aec02f0eb92dde17a907e95531c843738041000a077251ac0491f21240622a865307d920ae0dd85968f7b0acc1ac474f85323e0a2a5cae30a6e13a42758af684db023c0488666820b18c485385e481f309b46e8826d020a03e403181c923b503e636980f887e3454418442c3820e13448eb84ce82c334fc69183b516ed03e6082826d0c2203e41c291fe81f332a4636826d020a18441f8859f0d4e160407c826d0c220fc42cf85810d4e47ec65482c3020a007406b8bc702c2034c07d80fd073a151427a8347146a27049868d131a7e0e9c691416181ae09b4308859f0b02456c09c80cd02c2152c27a81248a97160435186a723f63b2c20584531db2152c3de43f1820a0e041f886a70e9e03e600e80d722da0504069850d01fa03e41ee854c8e9f0fc42cd86a7020a0e04654826d0586095400e80d7178e1d3c06980fb01fa13d4554474f8d46033441580cd0afa1a8c1a38f7f259a47643a78bff193e2ca4942890109ea33f264fc57d1da21a8c3538ecb12021ef23a7d3030e9e463a5ffccbf17fe327c17388f69eff2704793c51122793b2e6d08d8909a92f1e06b86a30d4e135c56f80fd24fe04e40694b5381f60c2a415c30b061207948a843f1820a0e0400e80d722ba09b408286110702007406b85a119520fc441584f515be2aa407d90cb024e087c1854aa98a8a0d1c91c8a359652476467e482b803a035c55443f184da04143088381003a035c2d08ca9058609541fa866d019a))))) (q (q (q (ReplayFast.packedGroup 6 0x2e049fe8b8502ea00840258087010a50045c781ef03e607d417980410fa61b8c14486fd171603d417f84972501500605a8b4d017a4ffe1d78b92a7fb05d41438df0a7f710e42168b9b172616ac5cc822705794f0e24b84a127854c76150931d0d52445c35f81f2a63b006c15080390b9e07cc9fd8ed1171e444c6c38eb71ff24c745c48357278a2e029fdc19105420cb412b862925d2445c0a953f98dfa4fe417982fd01ea2df29fccd5b1a924fde5c785c527eb0ed45cc53f3883e2e4a861c1990c561bc6286854e8a030cb4280803b033210ec7b780970de22e2405a8b4d21864fc66f88b84a187429c16291631f421b042e886a88de31bc41968501087606648618f6ea7df186c12b50c3865a430c71593ed8b063d9a378c02f109a475c7af8b9100362e547c581550de1425624b828f27d64fa42d68b991d1642545c153eb8e42364417c80f4a7d30a3c17c81e0a7cf07d46b646858b5216bc334868517314f9601a80b501294f8e17982fd1bf22df29f0c3af07662e4c2ae8b94a7ab02f49ed8b92a76f2e2410a819d007a02fc095809710ee48e40028b83271e16748028b850442327a9c5c04b051238323a7d3d5169a4e2c5ca874f07662e3a3a7c103082e0e7c01b810327aa4e2c095874f17262e545a693e1173610949db8b90a7c3170c9efc3c917311d3e20d8419083a107c5c78b91172e2e6c8ad874f273e2e229c5d3d5169a105c081938b1726106c5c793dd9d6a4f6e1dd8b8ca717105c08180ff27ae2e3c213938b172d4f5e96683990d823b7a9dbc10327ae2e5c9db803d082e040c07f93d9271604aa9ecc11507662e529ebc427276d398e14082871712398c5c353d58206044c9ea8b9327a62e2c18093d7171e10a49d482a517354f5e76f8d64a7ab040c20d8419171e362c5c853d386a62e029e8c0390082008c00e8d8117194f3e0ba811716f94f3621f8666a7974e5c5c083ad27294f265be93c7822e2e529e2d3971ee14f0e0858b7ca7834e4c5c053bf843e07ba636c20b18d94ea621393a9172d4ef69cb8b9298db31b45c293bd07662d329dec3ab172635b4113903787622e62636c28105f240dc8488b9b0e4237dc6c886e326ea03cc07a8b81000601b40c0818300822e2c5cb9397169a0a9463653b9a772044c5be8ed3171240dc5c28227277702cc0225037850a10a49d785b105f2078439087251b221d8481b80f2a7734ee49d247718ee22e4a9dcc49f26114e5e1d783ab169a4c2608f8b948ee34e5c15ec3af169907de12d81f7057913fe12587e7089f10dc27f42cda2c60a4c17e844f059a2df2227c7070f021dc4382877f22c60bf45be8fa10d8216a414d8083012205c41a1818b03320b548628b81172e19b4984861b0b062e6c354842b06e21944037844f0d262e4c2ab8535092e12849dbcd8b171d113e33684f70a520fac1fa844f0d262e4a166c2f3059a092c78e8191276b37e45bf52cf80621bec6ce876b00260f6a766d03d170e4ed45a6835717120a5c05a93b716fe01246ca8d9d05f206d45be8b831d9a08a413592cea76f0a5c81e8b87065a454281ec04b20794ed601893b52766012c02482f3170e38ac5bf538f82e205e40ba8b97271e2df29dac7571b3a1b8c0028876a76707846ca8df700024d229d8d3af051e16c4214863903b20e3c7458b990bbe09941d88b95023e045c5c08b7d014a05d417c8d94a75f080c0fb820117322e0c5a693ad1d162e4a9d6c3ad17320ebc5a68d7901664e128ffc40323fd094e052817904a54eae01a80b71b0d4ea620d8c6d98da2e4a9d3c403171936660cc80350b5a00c421d8d9904a6025c05480a51ede2e4c5c08b870aca0abc5c8885b02da3b026ccc6710b5a080c1408d9916fe05cc0bd8b81274b044c5be4d999b322e1c70887250e9a194430d861d17224e8e2818da09b3310ec0cc8035053a3dbc19680b3170205d45be8ef526f6093a129c6710b5a080c14093a1009601240058b8716fe36640ee832d053a096439282530e9a186c32853a1850200c46ce86f90e6e06e43bf8259170e19447ad8db30c36369a6b4c36b086a00ec33885ad0c72080c1408f6f170e384439087251b221d34328861b2302100c5c683c1169a35946b4849716fa007417c80c101e54e7e0c6843b0076170c5cc939d1dfe02545c980b3078e2d325ffcbff16f94e76152939b86a22e2a72cce5916f94e6610f81d0a72f0eac5ca811f27094e469c88b4d022e044c5ca8b8107624e565cc8ed327270d5c5c45391832a0ecc1d78b9517264e3e25a938d88624e2e2ae854ca71335ec0fc8b82a70f044c9c2c35717014e0e9be83989ad32e6c6b284c5172e35a492ac6c9171535a66b284c1085e363c5cd8195016e10bc01b8f6f170e0a2c6b284c5172e10ac25c8b951ad216a45cc809505420a5c5c29255171206e42c1820303ba1c943a686510c3a2e448c0840327030ef45c6537f8cde19c45c98b89052e1ee21aec5b106ba10a41c9537d898a17063648b968b7717042dd537b80ba05ba71ace3516ca0ebc6864e3587460ea45b94a39867a0cec51c44b7896e38d29bcc4c90d514dde2eb8f80a6eb05d424f80f4a6e7030c5e35371820613d29b7c31912254db60a38330a0d7194c835536b8c5241d29b4c5190a3a218a9b3c3af07462d9a9b2c4fd07192abe2908523155d4d8e0e5900ca6c3) (ReplayFast.packedGroup 6 0x100c5c58b89170e0b341f6539384362d32654c08f03de17146549393171d03160cb8199031a2df40628b80a7272e64a0580a9227e4f027e5c429085610945c78b9726762e423b8c77103163f2c5c0477197161dc49c95417a82e2e02a08c6e30dfa3bc29c9cb8b27262e040c685c0a7272e2c0628b99044a505a7e5d30903322e5c215819116fe01247b581710122023c5a6809f1f964174a088b8e9f970a147e59392a84f0bcca12c08f03d9508e17b8b8aa83307d45a693b926ef03145cc8b4d011e3fec5c783a9171a167464f40c5969a086c5c582f7018a2e6c5a6809f02e250645c180211c1201045bf86e303261bf45cb80f5092e12849bb8b8ea83303145cd8b4d283250861da8b8ea83f0d545c540c5969a027c0628b7f032650762e08b8aa8332e2c2eb8f9d282d03165c58fcb28322e3c21480c4a8332e2c7e58b4d018a107c2128b93172250645c1802104260bdc704541986d602440448b4d28320f045c68d6f0f521744a0dd117073150665c59093282f0d545c440c5818a01240b882f7178d3f2e048808301122d34037828b05220a145c38b8b17123f2c0ca819103322e045be8f6b172e504c5c180210426010437186fd0f6a416c24b8b8f1d6a50561e08b8ca827424c1a18b58a823012451a86f5092e008c75a8b8ca80b00b414785ad26933674758c757000a4d226b4c03b012a3dbc13e82a1052e2e1c5c28b89037250140ee87250e9a0f1c7588b930c3a35a45c84deb887a0e82107c28b173609fc5c4820f1bd5503e13e87b9171e44fca05c3b51699502613f828b17122e6c05e84331cb54fa61a98b8aa77308445c14e73817239ca9cec0390d5236040678d5108fd4e562a493da8cdf19bc3399393973208945c4538d844e4e061d68b989d9b02a49c24e8d81522e0474685af27293a360da80a91702029c0ba803503be1c846c880f51d9a0d5c250828f17122e5c5cd80b51b0d082e10580a9170205d49c08b850d0a1c846c880f501de125c2508e8d1ed51a160da8fff2122077c5cd827d050210cc3428b88a70302a45c08d6d2613088c9c9420b83f2082c5c28b89227f02d489f4f6585ee06d40fc828d03b61c8438f8d911c1a3a8e00480ee9d1b2e5c0c9938c9af302a49e94c6d85ee2df2059c49f18d902a60598b8f0152502c5cc40b3876250245c580b31af22e5c0c6843b1cb63a326dbc5650a9935e61d89409171635e46ccc6c9173535e61d88ca9076250245c5877184463a321d8d30901522e649c080a917323a8c0548b990ee20ec45c747719eca10cc0898b7d1af2135c0fa8b851b6e35bc83b8b870b52125c3b88e1127d62e240b88d990f713d966bc81f5170a02a45cc8035173616b47b2811f172a044c5be82f927d20f0c1d8872117262e3c6c88d6f20ee1afc24b80f3018241e27b2c0a917322e3408f83bd17293a8e1e18b929af302a45cc811f172a0f0c6b68b928ee302cc01a8ea3273a0252054c0a9171e1dc46bc40a9816602a45c28227008902a60548d7997163d949dd4771a7722e6ca048b85277608bc5c48d7908661dc2a06d091170550260598045044e2e64a048b8f2817047c1d88b94a81300d4059818b054202542178b9307864c22756cead01e902a60548d78a80f21345c853a587820e6c1b18b8c9d47062c9cd4db7887a02cc01a8fcb053e2e2c04a8e73051a06340c38b7d172e0bec7b58ea30e0a1b748488b831d1a08a41358db69d473a8c9844f65845e3a361a88b889af302cc01a818b1af22e3c9dc8b9b054a02526bcc03501663f2c5c38d7917064eec1178b89050e06d40fa81d903164e940ed871d1c263d9430d8e8d173618745c88d8b1b4211d424b884d0b520dac0898b7d0a962dfc9d1811f099902a60548b85044e3d8a054c435085e10ec20b80350166062c7468b9b01523fb67698b8881530a3c0598d79172201345cb8b9303fe02a45c181b503b2044c9d28b7d03b61b747f654058b5e16b45c78e8d17354e965c282f927494e0e1aa8b80a0270c8c09b4135973619cc20f80a90b5209f4049849727062df401781811b2e2e1414d85d1170e3e5c3bf86510c3a1b245c88b97026a3db26cbc181005e0bec0058e0d1c361c7c00781e280170024005901283ef19cc054827d05420a745c28b87275a4ebc5c18e111b2e07da9c1c3972705401602581b9200a4ff60fa8201008a2d3209ac23b09ca125c2628b7d0b52140c5bf9403171205ec7b584f7009609f49fe8b9320ce03c45c086ff0e1604d40aa8ec0a80709f414a8297170a2e2c0dc82fb0a954ff60548a348a97078c3818fee89cb2e6c214842b084a2e3c5cb8b9109622e549a084b11b423d1c29b86490a962cec2728b08855f10941574d998b52125c5c281b916fa4ff45c582a50d7e060c5cb8d990d4e12f42f24d9996fa060c5cb807b0b52125c0dc8b9527fa2e2c14b8b89054a2e6c35f809309a20e5c6c78b991b320f245a653fd84fa060417d908103c51cde1e28b4c84b72df417e8b8a841f012c2eb8b8f006617145cc8097010e020c04281fb169a02dc05993e517262e045c4841b0cea09fc12d820f0e6e4f3c9fbc3ab172907ee2eb93f6836f06dc14381fb03b937ae05a8b4d004202e45c080bd1726025c042817527fa2e14a01841908362e445c781ef03e6456c0fa82f3092e01046f580f4a807025c05a8b4d0172)) (q (ReplayFast.packedGroup 6 0x5d424b91d70b5200d401f80b7018a2e6c9d58b8b05f6025407a829f0e0a2e1c0c4c6dd0e5d03160548b8116fa05d49f39094807f0b445a680a9170200fc5cb819927d100fe1688b4d01522e0401f82cd16f900fe0c48b93083a0b445a680a91702028c0c68b8f007e2e1404881df03222e2c14682fb018a16a41cf884d092e2e440268e0283bf00fc5c282d1169a0ec41408b891af62e0c0da8b7f03122e4c0548b810aae10740c68b8f02e2024417c8ea703f21c1438386dd0f02077c2d4839f109a125c5c884fb0a690ec65bf80491ed606245c9841d014600fc5c2817105f22f1a168c1891726028c0c68b8f007e2e1404883c507760f1c5ca8b8d1732152475a8e9b0b52170c24b84b9172e2e6c5be8ca9051e365c51a8b8b03222dfa103d0731731031601f8b8503122e4c05180c502e20a3417d93931b2903160c48b93014606345c7803f170a0244026804900ea2e445bf836b031e06445be8b8b1b2e125c1cc40a38146029c062418d83122e4c15e818d16fa045c0c493f7172506360c48b93083600fc5c28171031a2e04053820709422e5c0cc819317162dfc7b5828d05f601245e3420783122e4c0c68b81014e106c1038b8b03222dfc51a803f170a0a045c48207171606245c9841b075e2d3401f8b851af62e0c0fc82f91d19081e0c48b93075e24020c6c1891726106c01f8b850762061c0c6818b169a2dfc5cb8b8b014612843e64189807e2e141688b99040e35e42568b8903122d3401f8b850d0a2df40ca8b8b16ee35ec5c146858d0a06245a6868b815203b409246859af212b45c48189169a00fc5c28091010635ec5c18b77036a2e2c0ca8b7d05f2076c0ef8685051e16a45c78b9b073e1a2c27884629af306245a680a9170200fc5c287211b2235e45be8ea716fe06449f44d79832a2e2c0c489019af22d32256c1891d9a2d32168c189169a02a45c0803f170a12b45c48281014a0b42256c08f045e392a168c03f170a38f45cb8ca9095a01240048b7f031e06445be8b8b05a20bec4804e3d9c7a065c5be4e3d83262dfc0cc8b8b007e2e1417d8e3d12031c0c4804ca9884e32a45c74901807e2e140c48b4d1d165032256c189169a3a2c5c1803f170a00c40b8807f0df2364436e8901095a2df2480c03f170a06545c582f5212112b60c48b4d1d162e0c01f8b85006205c41688f6b03223d945c542d1807e2e140b88ec8831300fc5c28189171606540c88b7d16fe0b446c88ea685a312b45cc8189171606645cb819103162e0404f82d1171e32a45bf8049007e2e1401881710dce39245c1890100fd32a6215842317363b745c84901807e2e14047828705022402168c189171606445bf804903162e0404f8199172e06545be8f6b095a2e6401f8b8502e2023c21384a120b6411482e8d9117120a1c3738b871c920b445c1418999522df40c493d29dbb0dac8394ca9807e2e1417d828d02e232a49da8b81013e37c2654c03f170a1c1436e8205007e2e1417d84ad173205c404785e320fe377c0508b8312032e1c5c482d184d60b42256c03f170a0824256809f170206240c3818b16fa2dfc5c582fb276a3b743828d91000a1b7437394250b524c12256d42119522e44026803f170a08244808171012250145cd83c9172a0f045c68eb51ade1afc25685cd0d5132a62f394151b162134201927b23023ebc2c19364920300fc5c282090122020c0388ca917363e7c5cb842708462e3c5c8836b078221345c6840324f624042304f9f807e2e140b8819703322df42f18b8a995301c403e803f170a05c42158b97032e066472c8b8a807f32a437e803f17164f4c0c48c6d27691dc605280a1018b2e040548b4c807f32a437e803f018a06547cf8b7d171e1dc471f8b9aa0b336645cb4f9f82e206540c8819916fa3dac82c8b96995303143718f9f19522d327cfc0c51f3e2e64112822117122e0c05092389f3f00fc0628091011e0f045c683c9076a2e545c781f30bae3ad45cd84b90ee22df201fc0c503d23e7c5a6803f04422e641e08b8d078e0ed4a0e8b92807f3e7c5a680c503d20bcc01f8b830042504c5c482251732509437186fd27725062a12c04101460f041da8b93171a50766b78b8ea8332e2c17986fd27a64ed60c481872769504e7cf8b4d00420bcc01f80a100821b8c37e939b277306540c893b5a76a2df29bbc0a927814c261cf8b8e9f3f0314654c0a926122e02062c0c503122e04166c19527d103161669427018912762e581ee818b2df401f8171011e2d34654809f093a2e5406280f51b221b9c02083c9076600845cc8b8f1ff62e0a654cb8103162e2c0c68b971952366224ec49d19522e6a24ecb4d013e05c47e59427093a00040018021178e2e0c142828b26ee2e24a098b86893b00fca13809f02e2127402080091f3d1276016803f02e2027ca138e090f4a2dfc1488191171503165a6803f011e2e5424e849f172e2e3c0c9818d018a2dfc5c08b99013e3feca138e0900422e0a01fc1f50106011401f539383ea0b360418044807f023c5a69393173200fc7ca93b8807f4e4c5cc85c5173600fc5be8195032e507201fd393173217145cd85cb171e10a45a69425007e2e5c0cc818d28322e0201fcb8f09422e6c2d481710122020c17980f50e0e1d841d787c507262e4c5c8803f07520d6c0068011178e2e3414882850516) (q (ReplayFast.packedGroup 6 0x1bc13e801b002e07bc0fa866f171209fc1418b87171618a431582fd05fe1aa45c88b7d1aa203441b08b7f16222d34113821f17063c3c9f180b30dfe2e543b2820b07160f5c7bc8b92962338240108b831f2a4fd2337c03f0cdd0a260fe8b8f00ea005413e8639050a2e241448ef903de1d66111822527ea2d32144c291171609f401f834d00ea0a2c5c3862d050a2e241488b8b0c7207f45c7801500de09f417982fd05fe1aa45be847d01a22dfc14485db0eb23b4c5a6475987522e346b393fe851307bc7ce81f504462e0c5a680211c1107f603a801503fa2e441a48b9b05220a245c54349803638fc2eb86270eb10a2613e8017007e07f45c88435012a4aec0fe8b91086a01d41458b870c5a006ca0d41fd80ea005403c806f04fa03041e7834905e60a245c582fd03fa2df45888b9b05160a145c38b8916b22e0c77c81ef227e07d45a680211c1603ba588c01b0bae37ac23c931d01a50a2603a801500360a441448b9b170e175c3148759a22e37aa0fec32106920bcc00a807901820bf45be8759169a03bc37f870b03fa10f421d8b9b172e0a2c7728b87065a2dfa0fec015003607f45cd85d707351e0600b80b71cd91d661a4801505fa006c01f8759172638942178b87065a034c23c83988eb30d2400a82ff00361d645cd85d71da11d6600a8285096e2e221a4c3cf00ea005413e81f31c7e3be203ac01504fa00fc03a8b9b050a2e241a481ed0cdf08941118b99169a503c323c3c7172513fe5cb8ee517210d2600a807517360a2c5c390c505222e2c1968b7f0642030401f82f305fa2df4069847d09fe2e3c1a48da1172e2e44772870d1c0237e227fc01b002a01d45cd828b170e43141488b8b065a0bf4069847908fa2df41428b891b6209ac177827d0c8e2e441f984ff1b12021c21682d5172e2e4c0f4866f27f6128458e4647802e005403a8b9b05162e1c862829117160cb417e80d308f211f46a88b7d05e62dfc1428b8904fa030401f83cf0c8e2e5c735841117260e8c6d48b8c8c8f13ec2508d930c8e2c4203ac075086610f4389cb930ccb2e3c2abc3af1cc507ee06682fd066101d600a827d002e00fc04a807504ae2e1c13f8b8927ca2d340fd81b48a6b50845cc41b58cca0b2c0f7407584fa005403a866b00ef173c990407580360c8400a827d018200fc067847d01a211e45be83f316fe2e4433585a90bae2e3c3ac854f172d005613e8017007e2e141478281050e2e6c5c48b87002a01d41288dff0ccd01d65c28287170e0a345c58075065a006c00b8015051e2e6c01f862900ee2e5c0da84792232131c06941b5a18611f42a74077970a0a1c5c3828f173618ac5c8861b051a2e2c03a832d16fe0c841408b89002a005c7c38b811c7a2e4c03e80790182006c2ab84fb1dca1c4c3b5878107b614d41b0849724662e3a03acb85007e0a345c582871e3a2e1a00acb85051a2e2c13e803f06960a3c5cd8439172210f45c78361087e2e5c00b8e3d17260a1c5c3828117120a345c5807d00ee01d40608321065a2dfc27d8ee50e1a1c4c3b583db0c3640fc5c181b5002a0084731d3cb169938f61478b9b007e10cc7314e25a8120a1c5c24d798872189c7c7454b851e12842d8854a9953107c2148b930f722e3a5bbcb8102ea3bc40778b8b05e64aea3e6c1810dca00bc051938b170e1b8c0048757051a0a0c5c28b89227e2d343e68fa1146b0894480c3c7173120261a980b917011f362eb875d875e2e3a25bc3bb171a36041d783c7078a2e3c5cc8b952152172c25b839c8e03060401780a30002000c01080ef170638047ce83af171e175c5cd841f05223832345c0310146081417a8ddf0e3e4e2c0bb81810d0b2e045be81150a030f145ca44bd887a00fc14c93e480232e140da8b8f1ffe1c84392871f0dba36443b08011097a2e5c24d84a1279112f65c28b8f036a3ffc3908d910e3e10a4147803101522e040c68b93014612b45ca8117279e2df470682f91d4512b61d58b8e802310a414785b1006202a45c08393001a00442568b97031a2e4c05183ab0df24f3c5ca44ad81522e040bc905b1c1a2df404b80a5022e01145c48b95045e40da1d8c2991c490b4611782230bbd090e1458242831b10c405b83b1172a1574231818d0d224dda0c6c0a9170200d40c682d1171106365cc80c5171e06345cd85ab085200d421880b7007e025413e83b1172a157440480a917024f3c05283a7171a15342018497096a2e445be83610eba0e4a0c6c035086202dc01f809507622e542ae80a917024f3c0628b8f05460a7c5c28b870a9a06342d78e11092e12d49f58b7c876303145c782cd206d0b4675f93e8859b3b347f640c5818a2e643809376818b03141b18b8d059a0ee45c942cd818a0db400d803f059a2df475484c51ed2042a166c0c506c60dac34584131011031621d8035007e475c1cc84b1172a03145c285cb17320f0c5c980b7220e35b20fec03f04fa0a1416640c588760e6425e80c503f3363c5cc40c583f203145c9843b01522e0401f818d03fa09f414082cda7ca2e220fed1d70b5210ec1cc8497098a2df40ba81df1716028c81e8a35170e14045bf41f9818a2e4c0548b8108760e642628b7d02ea125c8eb85a900fa107c5cd90731732063417c8eac83bf0bec8409304831b07f41018b831af62e22062c0a9170210ec1cc84c516fa) (ReplayFast.packedGroup 6 0x1240678015003601bc30d835f17220fb4313845b0d5218a49b58b8705e6041c0dc8ddf0e3a1c7c70987651c1a091409883da8c4f00fc15e8b8b06020d321f6c03f019a033c15e8b8b00de0d7c5c885a90ba625445c7435f8c4e18ac1af86a880df005c01f80a5012a0af45c580cf0036491433385a90ba616ec5c78b9912a22e441f6845900dd25463378017007e029404a8097057a2e2c0198b85019a2dfc00a80c108421bdc9c88b968def00c4024817f1b2a01fc179870f069e0c8477243db8c36160c1ed8deb06c22e3a337c0a500662e14067801b1c162e643378d8f171d19be01f80a500662e149d78b8927ca082a1afc30120e9029605281f500662e140438045041708145a640a580662e14052820b170e105c01880cd16fe012406780150dee2e3c21d8435087a2e5c2878b91173605fc27d861d0df21bec33786dd0ed625446ef835f1e72283c1888b308def1bdc4a7c55717251bde052820b170e105c04382bd171600cc5c280cd16fe00542178e8908622e3c5cd8b970b6205fc81e40a580662e1406680cf01460cd45c9842f086210b45c7850f0dee02945a6809f27b22e02052cb7f01462e4c2168b9108622e5c27d842f173602a45c080a51712253c76985de929f02a45c080a517122e140518b93085e2e3c2d8894f045200445c146f7a75e2e2410293891699082e0668b7f041605fc0b98b97170210ec21893bd171d082e1058435085a2e3c5c983af07564f1c5a6420b819a2dfc0248015082e00cc5c2803100fe1c3c37d876b04160af45c580c1172219bc12b83211dca2e5c21d9391171d19be5c88b9b082e012400a80310df61dac37c877f0c363cbc1af84fb172e10ec2188b8f172616c41b0865108920f5a1afc41700360f6c1ec835f07ea0e245c6420b882e030421e843f08722e3c5cb8b9109f63b941b0820a857b00cc5c28031019a2dfc024801501820cdc0be82bd066a1bdc3878d79082e10f421f84390df62e3c5cb8b910ed613ec7728361064619bc1ed4d798dee1c3c15e8335019a2dfc0be833700662e1402480cf002a00fc6bc85a90ba616ec5c78b991c1638945c390031bf2186c3158b971722109c27d92ce9c4b05f400a80c1003606e4191903d1c2204dc210871d09ee2e4470983f30c360912705c03f040608245c493e5169937e680186290c561aa42868e249af3005c01f80950dee1c3c15e8335019a2dfc0be833700662e1406780c10036116c7058d79172237e48018d89170e13dc8094d7980360af47058b11171e0cd40668b7f009200540be8033170a00c40678017007e025422d86fb0ed60d843358031007e186c1ed84f71c4a1aa43148d789c4b131c2a74e0b857a0cd40668b7f009200540be8033170a00c400d80cf002e00fc04a845b0df61dac37b870f066e03045cb8e0b172213ec7728323170e400c314861b0d520f6c1b08b8f099237aa705cb7f1bf214241f94df98062186c3158d799fba2e1a22dc45b172e109c2118b8f17222c766f58d7926f1116e01f8b11171e106c5c9845b08422e4222dc66908b2116c7f186a9098e1532588c4c51bd51bde15e8335019a2dfc0be8033170a00c402480cf002a006c03f86f7172e2c4420d8419171e2e4426285d322b52c4600d80cf057a03345bf817d009200540198b8500620cd403f8017007e105c04a86f7172e2e4c7b88e6b282d1bde2138b8f0ba63b4219ac017007e025c051809508662e4a15ec017007e2e6c19a809701460af404a466f8c36400c5c34335973603345bf817d00662e140188049002a0cd433786f91c1a1b743ad8b11092e4df45c785b10726004c37b4b118b8200cc5c28031019a2dfc024801502fa19bc37c86dd00363b3c5c785b105ea41c484893af040a2e0c5c48d7b169919be066842b085210945cb8b8f1722368c8ad4335973600cc5c28031019a006c2d4866f0d7e1b0419a8b11083e10a45c98d65171d2c465cd8b7f02fa012400a807f0e1e1b245cb932d02fa030401f854f09ee0cec09b4335819a2dfc19b8033170a00548018b8705ea0cd2337cb9b019a2dfc0be833700662e140188049019e0054060801b0d52160c8018b8703720c8c33782450c3a2e44395807f0e1e04dc27b8d890b811cae066801b0856107c2148b9717262e3c6d18d648cdf012400a80c10e56384c38786f3026e10a421284f7171e36845c8433582fa0cdc018804904760c8c397833514761c7c3248e0c806703ec01942d19ee202f49e042bd972610c42e041fda71a0af2019c0cf03e600cc5c780a18ba217643544033819e07cc03b81ed019a2dfc00a81fd05122d34050803302fe2e5c21893fe814302845c4822527e9082e1ed832127dd00ce03b8289169a2e6c214803303ea01241054289871e02a416893c083fb07b400b803f012a07f45a6938d016e2e4a0fec017007e025404b80cf03e601dc5cd8429006607b40fa80cd16fe012400a81fd04171e941da8021173208845c141fd802e00fc04a817317020ebc7b84075816e01be1d68b92802b09f400b803f00ea0a245cd801500de07cc32e80950b8a2e640fe8b8f075a02ce5c980b7281501be1448b9b03fa2e3c03a8015018200fc179806f0b5217142e7865d00ee2e6488b80cf08fa2df42a78b971b262e443158b87075a38945c9406f85e60a245cd81fd171e01d430d801500fa)))) (q (q (ReplayFast.packedGroup 6 0x4c5be8015003600fc1cc839b092e16a40fc8b93014a2d340548781016e2e04022817503ea079c7568b84814b02945c4801b073211e424b839b00262df406080f309622e5c0c180f71b221dc42d48015249e06d2079c0a517121dc400d839b0b520e6400a8b9501e636449278b850b964f7a052c1f91726006c1cd8399002e00fc05280bd0762397c27241f980360e640fc8b9709622e54062873683ff2e5c258850083f3028c00d839b0b520e6423c849700262df400a80c10306107470d800b036b02845c240f380262df4060849701e502960098b7d0182006c0528295052e0a4c5c28b8b170e0e641cd84970b520ae40bfc7030e5d02960098b7d002a030400d8017007e02543dc93e5012e02e45c98b4d170205d45e3804916fe03441e381f880df012c0098b7d002a030401f818100de2e240528b85052a1ee45c981ff1cb603345e38ca908322e6c5c885d7069206d2066c01318d902960ff801316fa0bec0dc806f17120604025802f002a030400d80a50e523834122861b0c922e6c14c84bd0cd62d342e18b991c1637b2037c01316fa0604025802f002a030400d806f16fe03345c8817f170a0bec0ff80a51c1a0d5420c842317022e4c5cb8ec1028235aa0bfc17f03ff10ec21e905882ff01bc5bf80d1014239fa066c06f16fe034400d8435019a2e14050839a819b10d40378b7f00262df40c0804b005e0054060801b03720bec05287291c1a091471c861b055a4e8c6ef8b970e4214c46c882b8814b380438f80f71d221cba037c01316fa060419b823b005e030400d812d014a04dc27b80cf00de2e140dc817f1722368430d8dfd0e4e080c10380cc82ff03040098b7d0302029409b8015009613dc067806f170a0bec2978b97037200bc00d817f0742125c70d8fef07a61f6a0bfc5a9055e2e6c9cf9382819f10ec21a8b9709f62e42037c04b002a004c5be8181005e08ec09680cf00fe36447cb877f003601bc5cd817f0b5217442e58f6d17322e44338861d0ca105fe0098b7d03020054060801b0742125c17b8e1a80df0a8c2eb806e819f004c00d8417019a175c70e83a0819b105c5cd842b084a2e5c5c88da3107902960098b7d030208ec025802f002a006c386870f1c0201fc20b8033170a02941cd82a3082e006c2728398814b105c0098b7d0182006c00b803f012a01bc2eb8b9b083e2e4c7b8878117020e648318b4c80df07cc1d082f3092e3fba019c7110e5a1c3438f81b905f6090415681da80270054060801b019a033c5bf8049002601bc0198b9b05320a9414f82a317122e2c5c38b850ee20c8c018817f014a2e3c5888b97163a2e4477284231be90296009803317360a645c482a3170a07fc1528b8b053e2e1c762801300662e6c1518b85006203345bf82a517160a7c5c3832303720a645c4877100de024c02480150182006c38e871f1c261c2c7068245026e108430d80a482ff004c0198b9b05462e1414f8b8703720a645c48771054a2e2c04980cd16fe033c00a85a90ba616ec5c78b990406389439181dc8067004c0198b89052e0a4c14a8b8b170e2e140bf871d057a16a417a872e857b05fc38e801300662e2414a8b85052e2e2c1498b87057a2e3c17a87ca857b004c0498e7e82ff03345bf801300662e2414b8b8b05262e1c1918295170a06e40378093002a030400d8e130e16091409b861b0c3a029627b83f3172100ce0098033170a0a849cd4033802602149fe877100de004c04980cd16fe012400a801b00662e5c21580a5169a05f45c78ebb0ee240f45c3829d20e22e2a0bec7710b6240d45c193ad27622e4a052c06f006203345bf8049002a1be436e80a5171e3ac47ff40a58026024c05240fd87922e52052c01b01fa0e62019c01b0066107c2148b9307da2e3a019c0310ee201bc00980cd16fe0124067801500361be436e8033171601bc0668b7f0092004c049801b1d422e3c2d890708067024c042829d170e06e49c38fff169a00cc5c7406f8026024c04280cd16fe033c00d801700f605fc0b9817d172e2e045c58d8701523e1c1508b9b169a2e245c2820100662e3c1d783b527c22e4c231868d173100ce01f8d69098a2e642de83a0802703345bf801b014a004c5c7803302fe3a845cb4033802e00fc052809506be2e047b8806f173639cc5c48673083e19bc04b82bd171600cc5c280cd16fe01241ed93a086bf01bc5cd872b06bd0fb62628d6487b7004c5c780a500363aea1afc0cd16fe05cc0528013171e006c75d8033170a00c40668b7f0092005400b803f014a025404b86f90efe01fc3878013171e0d7c5c8806f173619bc15e8b8b019e030400d8d95207a0bcc5c3834f064204dc27b83f30c3618b432886a926fe13245cc85c70741004e0378b9b0cde005c01f80a5012a025c15e8b8b00662e1401880cd16fe012400a80c10b6210a49e28b8102e601fc9c88d950ebe36743878b9705e6004c1c9852d1c9e04da1afc06f1736109400b803f014a025404b82bd171600cc5c28031019a2dfc024801501820d7c5c783db020e368c1a78b97064205fc6fa8ee487b70d7c5c7806f173610941e7866f002e00fc0528095012e0af45c58033170a03345bf80cf002a030400d83a10b521bdc3788b9686bf01bc5cd8033170a16c44a8406f8cde005c01f80a5012a025c15e8b8b00662e1401880cd16fe) (ReplayFast.packedGroup 6 0x3bfc2188b81012a05d405b8b4d0142125c24f8b950aba151c27b8503172201341b086f30dea1d94011802107aa02cc5c68b8307ea3bb45cc40a180162e5c0198b7f00de2e3c0098b7d002a0304547804d07522e445c685031acd003600b803f012e028c04a84311725002e0378b8f00162e1406682a1001a0bcc0f680a10ee21d645c440a180662dfc066800d05e638ac5c3804b00262df40c1806f171e128400a80c1151d00360058b85019a0a840098b7d030601bc5c784a100662dfc068801501821eec38387610142386c025804d001a2e1c5c88393065a16a486281f30c5a0bfc35440a180de2e3c3b8833501422e240bf8b9a819b002c5c2806f171e005c01f8b8b019a03c404b80a30ee22e4c5c483b1052a2e6c050817f8b5616a40becb99044a07ba078cb8b00de2e3c060801316fa03343dd8e0100162e140c184a1005e005470d938b170e0a6c0bd8d9880170af40788b8900de2e3c0be8b9b0b6205fc0098b7d0306128400a80c10142002c70d417f80de2e3c0098b7d01820a4c14b8b8717160bec0bf87ba82fb03c45c4801316fa060c0378b8f094200540608299066a2a3c0bdc03316fe006c025804d170e05ec5c840f180262df40c1806f171e128400a80c10ee203c45a680a91702080c5cd8a8f009601345c38b9102fa18ac96442038ee2004c5be818300de2e3c250801503fb16c49d7807e82fb00cc5bf832d283d03c63b880f082f710e4315825702920fca078c01316fa0054052c1831be101fe3af9127072500ce01980a5173601fc5c2801316fa05ec00a803f05320cd407893e51be22d32078c0a5173601bc5c78433129d00ce0098b7d00fe2e1417c8b89006601fc5c2806f171e004c5be8017007e03c45c5817d082e106c9d480951ee22d343d98b8082fb2e243b8820281e300cc3b8807f170a080c0378b8f00262df400b803f082e106c04a8b93016e3dc45a6904d170100ce3b880a5173601fc5c28013025a432c5be817b00de2e3c00a80c1007e024c152829f17162e1c17d83230066080c09b8427083613dc5cb8b930a9e388c23c8e1e814b01fc5c2801316fa05ec024806f171e00542d88429014a03c45c4877102fa0bd45a682fb04322e2a078c0a5012601bc5c7807f170a16c40098b7d02f6030401f8293052e2e1c5c581b928060c8c17d854b092e127c3e582f5172e2e5438e80a30e162e4c8348136814b01bc5c7807f170a16c40098b7d014a0be405040a580262df403f8b8505f20bd2050c06f171e004c5be80c1002e00fc04b80a3012a2e4c218842d172e364c5c8407f80de2e3c0098b7d0182005c01f80a100fe025c051877117262e2414a8e5b076239ac0f981ef085a2e6c5cb82f3044a2e445cc85ab1b2501fe09680f100262df403f82a1014a2e2a03fc04900262df40bd8015005e04b405080f100fe36440378b8f018200fc0f981ef05e607f470d87bb01a62e4c24b849f172e11f45ca84310aba151a078c06f171e004c00b803f082e10a42138b9b172e0a8c04a80d308fa11e445840a1825a01bc5c78013002e00fc07882a1067202840f682f301a611f423c8203082e109c04a88b1172d02861a48b89025a03c4150833900262df40bd804900de2e3c017801506be2e6c0508289085208845a6875717061b8c91c435f86be2e4c07882a100de2e3c00b803f0b8a10cc5cc80b301290d7e03781fd171d0d261a48b9306be38c41118a3516990d7e024801316fa05ec00a812d01e20a8419c806f171e0d245c9841b01820bcc5e34349825a03c4150806f0026005c01f80bd076202841128e4a867316a40378b8f00262df40608017007e025c0518771066a02545c98b89014210c421682251c622e5c5c882f31b2503c6009812d219603c45cc83390ee22e2411283091c610ce65c580f1173217145cd80cd05eb01bc5c784290407004c5be804902f606d60608015178d03c65c5812d00de2e3c0098017007e179c05082a301e2105c20d809517263dc405e8b81283e2e22078c01300de04b42f380a105460cd45be80a582f601240178015018201fc6c880cd01dd028686585db0d4e034a037c0a500de03345c5406f80262df401780f1036a080c5c282f516fe05ec00a804906721be43bf86f30e16172c5cc85d7173601bc0f385d90ba216a405282f30182006c00b803f26fe0d3c1909119014211f409b8651019e186c6d0854f09fd0ce603781b504062e140f38017007e025c051809505ef10bc5c942f581a2028215ec01305f22df2037c0a500262df403780f284330a5c14e8b89170e1dc4100903c80df02941798e3122c607b45c48b8705421dc45c5833900dd080e0098b7d05f20292078c0a500262df4a1180f1169a105c0da801b002e00fc10180951ede0a942728b9b1aca4fca101c0b7018a2e4c20e8b9681e303c420b81b5014a0bcc01f8203010a0af45cc821904122e2472d8b84857b172c157c2051709080e0fa803f03da2e14104820117322e242e18ca9173503c6038807b082e06d42d4801316fa0054060801b0732125c0788d9115522e142eb85cb17362e647e580fc83f3004c5be8017007e07e20dac01b036a0e6a0fccebf017a2e2c72d82fb170906d605282f300262df404981f301e70be45c240a5814a10ec5cb801316fa105c0c1842f1726028c0608015086a2e440268bc6814b)) (q (ReplayFast.packedGroup 6 0x2df2052c01101522d32036c03300222d340368b85014a2e3c2d88b9b015302cc9ff40a580662e642d480a51726329c6b7884d082502960088b4d00da2e142d480a3015210ec21e8b9717360a3c1dd8b8d06c60e741e28b95097202945be40a980222d342d4939480eb1a3c16a406d8b5200cc8368b98806700445a6803f006616a40368b85007205f403a8b8f0b562e6c009864680eb0a540088b4d03120bda036c033007e16b42d78b9b171e0a6473d4033806600445a6803b284100ce0088b4d043601d45cd85e7002200fc0628033170a177c0548e5f012a2e1c0368297009638445c5871f00222d341e083c9171a2e5474d8fcb1f1a2e5a019c011169a50840088b4d052a00fc01940c580222d34054942100224e945a640a980222d3401f8093076a00cc5c7407580222d3401f801305322e4c04a843d0eb900460088b8f059a2e6403a80a8802300445cd84bd26ed00c604281ee802300c45c980111ad900c601893cb171d02a60088044806300447b1803f00622e147668b89016a396a018c0c5172e495421582cd173202a45c0803f04a62e2414b93e4802300d401f8ecd171200c40518b9300262e6c00887b9052e2e2c364818c802307d47668b8904522e0c111803f006a00c40518b93002600445cd40319d9a2e241118b85059a2e6401a80311c7a0a3c5c98b9b097a07da018c2cd173200fc7668b89006a00c45cd8013097a2e4c0fbc3ad171d00c61668b99007e3b345c481f727ca105c1118b85006208a45c181f501522e042d690010e3e07e47068179172e10c49e7843b172612b45ca41f997322e142d68639009a09945c884350bbd07de7668b8904462e140fa82cd173202a45c0827d05320a5c1498b9b17162e1c2d68177207a107c2158b93031b06345cb41df82f22e020dac183030a096a0c4c901044a12720bfcf5f0a0105f601f81531cb505ee10d821117322e0c2e28f9c82a702140be80bd0c8d03f65be81811cb103de6b78b8c819b15fc2d240b381662e64066844301e33dc49e040cd971203345ca8357170202a45a683bf07662e345c7836320e50336341843308c62e242b5938481832ffc5a640b397321a0c21980bd01663b4c2e18b4d171e118c1d98569172902ce2198b990d0635ca050c2fd24a901c624d8115172901b65a69421169a027c5c0806d022a03f2036cb7d0ee22e2414a8b8504120a645cd85ad052e2e2c0518b9300da077c24b83c120ee2e32037c06f07522e3a037c295007e12745cc913f169a00ce3dc8646802b054c5bf4013817a0ec2006cb4d00e201ec03e8013007e003414c8e6a802700e49f8400d97022e24a0f8b81169a00545c28417007e003407680330a9a004c42d8b9108422e3c2588122802700fc20b854d092e0034038800b1ed62dfc00983210f6a0d3c6c882ff0dce08549e84033969a00fc2ae8f071d6e175c2e28c09171d0056038807b00fa37c2009c07b082e1534847849709ee39143da400d85460a945c2904d1715002e01f80170036004c5be806f171e00cc5bf800b082e10a4213842108362e6c5cb8b911726140c1f58d6b10b62e040af82a305320a945c28b89171606348268b4c801700cc5bf801316fa00540608017007e002c5cb80cd016602845cd817b087e02540068b931ee239e45c0906717110036059800b172e02845cd817b001a03340098b7d002a03040788b8102ea2a3a050c00b172e02cc00680cd00662dfc0378b8f00262df400a80c1002e00fc0508b891cf22e4c07b8b8102ea0ebc5a693e5086e2e440268a8e81ef02cc0058b97002e00cc5bf80a1171239e45c980f180de4e5c5c740a180de2e3c0508b850b62002c5cb80b3001a03340098b7d002a005c9d7807f02ea05fc5c040b3819a02845c2806f171e004c5be8015016603dc0788b9b0b62365c5c58297053a2e245c393af03ee38445c987250ec23e4c1ae8b911ace2e3207bc093019a02845c2800b172e01bc5c7801316fa030403680a30ee22e4c5c481f905320a4c07b8b9b170e1c142d8818881e303340508b8500262df400a80c1054a0a7c5c58b8703020bec73240b3819a02845c2800b172e00cc5bf801316fa005406085031722013405980f117360a945c581811ca903c6059803316fe002c5cb8503172213dc06680a1170a01bc5c7801316fa00542d88d971cc22e2c30e829d170d02ce04980cd00162e5c0098b7d018201b4051877117262e240fc8299052603dc5cd8b870dfe1d9405940cd81422e140058b9700de2e3c0098b7d007e125c24f8b95019a028c3b8800d17262e24049855d03f20a64149854717362e1c2d8872f205202ca066c06f171e004c5be849f172a125c0058b97002e03340ba8b8101e205fe77f93bc81e3024c2b040cd80262df40508b8505f2125c066801316fa00540608bc700162e5c0198b7f002e00fc0268b91086e140c4588094819b002c5cb803316fe00fc04980cd009a2e44281854e819b004c0da8b7c8143002c5cb80a105362e1c1518b9b0096005414a8b890ee2004c5be802f05422e2c0c086fb0ed602cc04980c1007e2a3c24b854e816700cc5bf806f171e13dc28187cf1721028605080b3169a00cc5bf80d100de2e3c9c681ed03de3d9c2df9380816701bc5c783af0143002c5cb800d00662dfc0378b8f00262df401780150182006c00b803f1726) (q (ReplayFast.packedGroup 6 0x1b400a8b93000e2e3c00893dd169901b601980151726001c5c78011169a01b45be818303fd01b600a8b93000e2e3c0088b4d09721402019c015172600445a693db011a2e1c00a8b9300fe001c5c7803b006601b45c2828100222d343b8802d007e0d8c04f8e0d009a2e4421a8f6f012a2e2c14f80a5026a362a052c007171e01345c884350a91027e0468b87002a2e4c0038b8f007600cc01f809f07363dbc04a839917160a7c09a409f8e3e00445a6802d00661dc403f806d170a0a040038b8f086a2e4402686f30e160804049808d170e00fc04f8b8b069a3c741798321065a076c5bf800f019e04da046c015172601fc0038b8f006601b45c2828100222d341008771005a00fc0dc903d1f2e16a439683bb171a0d8c4268ed107362e445cd80930c3a091419d8e511715005603f8007171e00ec019806d170a0a040088b4d04021dc401f842f002a02cc04a829f170e023481e85a9078203da046c015000e2e3c01d842f007e025415280a4802b001c5c78011169a00cc0368b8504021dc400a85a91ade2e34011808d0ece1b94020408d800e2e3c21780150b520e6c1ad92cd011a2e445cd803f007603040528f6f170e187403f83d707ea3a740798b9702f202a2079c4c50aca2e9a00ac08d17222e6c0038b8f085e00fc01d80c1014a3dbc5c3861d00da2e140dc807f00660a040088b4d0402002c708871d0e4a384c3b2874d048a1944190866d08c20fd41ec84f702620052060c08d17220134060803300da2e141408771011a2e440268011169a00b403f8007171e08042d48d6f171a008c3d240c180fe00cc0368b85050200445a682010ee200b49a440a5971610bc01f8181030a05dc5be8b97170213146db408d800e2e3c42685a9173602345c58007171e362c03f80330ee201b45c28281092e365c9be8b7c811b001c5c7836b085e01fc01d8011169a00cc0368b850ee200fc7b78b871aca21342d4808d200a2e341df8b9509724cec5be8183172d01fe0038b8f014a01fc5cd8425280d01fe01f8007171e00ec0528b9b084a2e4420b803300da2e14140877100222d34100807f01fa2e2c7b784e51b1502960528b97006601b45c282810ee200445a6820100fe03f45c58007171e00ec6c340a5806601b45c282810ee200445a6820100fe03f45c58007171e00ec01f841d0856108c5c98b9b17220a9470240a180220eec5a6407f800e2e3c0088b4d001600fc3a7810b097213145ca8b97083a10ac5c98b9b079202ca003c00b007e001c03d80a100fe125c3a7810a800f00445a6800b007e0ecc5ca80a5000e0bcc0608b7d021612d408a81df172d0306003806d01e5001e0368b850aae2e4c0518011169a00cc100828103c237dc37187250ec202943b883b3172a0104003938f07262e0424b811516fa060c5cb84310ac102960368b850aae2e4c0518033050200445a682010ee2002c01f80a100fe125c08582f32765028e2d880a480ff01fc21084271722028c5cb407f8aae2e4c019806d170a0a040088b4d04021dc403f81fd014b16bc0598b9a8147155c5c9843100222d341d493e1274e117a050c03300da2e1400880c080db01b41508b8b013f0d44019408d814a43248ff406d807200fc0368b931c0a2e4404f808d171d027e0368b93007200fc736408d80da2e4c01c803f011a39a45cb408d80da2e4c0198011169a0ed41d98b9901662e545cd808d02f2060c5c0811516f902361428361084201343b88011169a00b4005803f1c1a1d6c04687c507262df405093c2811b0a143b88011169a00b478186e30b523e5491c8b8280db00445a6806d120101c617e939a80db1994019877100222d3401685cb1ff605fc5c18b970042083420e806d17360a140f981b5109a2e4402687a480db00fc73d403380222d345c48071011a2e4c0198b85052a0622019c011169a08140468b93171201c401d806d00222d3401f809f170600cc5c38e110e3a384c051809505320a5c5cd8b8b083e1a2a051c1b901462e240388093086a10f45c88b9b1c8e090a019c08d17262e240198b9900222d34062d07d27b5027e0468b93171201c401d806d00222d3401f809e814702345c98b8900e200ec0368033173200445a6803f03ea08ac1128b83170a027e04f86e31bee06dc8008b87173610f472f409f80222d340518e48811b2e24038803b00da00cc5cc8011169a00fc0598691085e2e6c72f8463170e0a2c04f8b85037202340fa822b03ba2e0c6fb80210dc621dc054c56f1701023601f8033173201c4217809f170a00ec72f8b8703721a440598b9b00da0b54167829704b22e2c046871d1c26090c1208b9116fe21345cd934127461702046c011011a2d3204fc225052a1272038c03317321c4c3488071170a08948ae407180662e64389869100e22e3c0088b4d013e2e4405283a9171902962018460813f2e3c019871317321a440388011169a029404f8b8100222d341d984630ad62e52052c04d00661c4c0598b9b051e2e3c2148b990d2201c40368011169a002c01f80750766118c5ca93e10ad62e5c5c081791b2a01fc17993c2811b081470840758022082a038cb8f00da00cc038809300ea2e62038c093011a2e640088b4d007e07d4115822517062e1401080a5173640043928df70ec21b8c43b8b81075e2e4c735842d172e2e443e28f9300e2) (ReplayFast.packedGroup 6 0x63607381899aa212420c2c6210e920c920c0c0c9029905fe056806682fb3b7c1ce417b93824aa20bcca0513f905de31a827908723fda09bd08b026e17f42f98b3e826f422c09b8b4482a714ec47e41378b16422c94b413580de17f49004131849e095414f866281fb11b42388eee81ef03fc88e40f38cae3af2077c10309e2373c0f482eb01de11dc1cb84d081e316141cb85da81df007406c8c9e819f110c2b840c5961e14ac59340c18d4a0c2205ec3910b7102ce71a83bb16d902a6797923f0c5d029651385ef1459028e01c907881431844697409f88da4cc2046c4ef1e8d01fe31d85f10ced01ee1bb83cf11a101d61778377105501ce06b8f4080e336fc36089c080df17f42cb406d83321532026c24b0c6901067e4837f003900fe1f28634806722ac29091b4805b00746a891b88047472c8ee40218816104c00ac0b100c900463518306801b0724806400b854a3e12004c4072445001e27d8e66800b198433484390c69000e1ef8ef8800300545be8009284600241798023170a000c00a8b7d00222d340028001000e025c005800d21262e0c010820f00822e1c37186fd005a3dac5bb400d800600445a68005000200340034009800600445a680050002001c004800d971202fc142800d17362e3c1da80b28013008c5c28001002a2df4003808100222d34005815300662e1c107828b17062e6c10e85d5001100ce0198b8b00462e14001801516fa00445a68005000e025c005802d16fe38240108b83043a09ac85d4033800e02f45c98023170a000c00a8b7d00222d34000807d00f2025c14887011736010437187cd204d00b67c5937b1eb5008e002800100160a341438b8b170e008c5bf816f1f15008e00a8b7d05f200041438b87000e020471e8b9305022e240018011169a025c704802300422e345c1907d1201000e0088b4d055e00040088b4d00062e2c1418291171205ec5cd40058002001c05c8b8905020a0c5c28b8b005a000e0028002805b001c7b88011169a02e45c4875d001b00041418b8b04fe2e1c1428b9b05022e1403c8007012e021c0088b4d0016175c6ad82ff2502125c9e893f90dc5000600a8b7d000e025c0088b4d000201ec006802d1ee100365c0803317120034003835525762e2a019c00100f600545be8007012e00445a680bd172600b601693f0801b00040068b8f00f600545be8007012e021c0428011169a0bcc0198b85007e107c20c8b9b17220dac6f68e0b040d00fe00a8b7d000e00445a68b931ee202f45c087b3171100ce003802d05a22e4a016c00d171e00445a6841d083e2e5c5cd85d702fd003600a8b7d000e004420d8429084e2e4c7b88b9b001a2e5a002c007010a07d40f786c1010200445a6800b00590006003808100222d340058033000a2e1400081f500060bfc016c2151712002683c806f1719000e0fa8dd8800301340198005170a000400a8b7d000e025c0088b4d005a1e94001802300422f1c5c68b8305e6028a000c01516fa001c04b808500222d3401f804b009201cc0008009170e2dfc020832d0dc61bf41a280ee800b01d4019806d000a0136003801516fa05d45c08f7103062e5c0088b4d07762e349cb83c5171e3a6c5ca4005809a2e2403a801516fa001c04b808700222d340168e0d0f4a411438f8005092e07741c885a9261101b600a8b7d000e025c0088b4d009601240398b8716fe41946f6404d802a2df4003809700222d3405c8b8102ea37c2019c01516fa001c04b808700222d340168b8b030201345c480bd172600cc5c282fb0bc6082438d8b9900da2e0a019c01516fa00445a68007009a2e2405c8b8100662e2c04b90931706008403887d300820024a08407180222d348498b83000e054c05e8b9304262e642e484b6809b00cc03f8007012e00445a6802d002a2df45c58181013e383438f8e010eae1b8c043804d171a02845c282fb1b2a023403885a9001e0ebc15c8b8f092e3a4a050c033002a2df45c5818100222d340168007012e027c3ab86e3009a2e3405080211706028e0038085010200445a6800b03da00741b182210a69028600a8b7d171606040088b4d005a001c04b809f0f4901360088b4d0046013204fc033171600545be8001001201fca08804c811b0bec0ed407f800e02140088b4d03ea08040f68b84809b001c04b801100822d32019cb8b006601fc5c6800b009a2e447d6800680ff001c0088b4d00fe2e2405e83bb172501fe00380a11ee24e0a038c00717263dc405e9416806700545be818100222d3417980330dae2e22036c06d1c1a2f1c38f800f0776078c5c683af0b5215245c7406d800e02f45c98011169a012c0628b86802b001c03680bd172600540088b4d078a2e5425c875c80db00540368b8f09722e540088b4d078a2e4c5c4800701764e12036c011169a001c1d780f0802b002c01f810b00da2e2400a80711709005600a8b8f00222d3403f80a327fd01fe0368b89050200445a68201002a2e3c005803f02161d3c1798007012e0ea40f093b3076a2e341d78df700e62e647b886e3276e2e02036c015171e500400340339012001a00ac007010e00445a68015022a3ad401993d5017d00ce005803f0216001c04393d6802b001c00880151ee204aa00acb9500221cda003c011169a001c5c78015172600cc036843b172e05e40c1868480db)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c49a343279b9246a2158c42905610c8e2a8929485bf17f44ac42b98a0a459a151c36306da124a14dcd8b20ee104214ad13d2549026e04d935e851f0a547c1428d86ca101c1c4423d865a021495e824f01924dea0fbc5031b11068e352830a816702cc71a83b307560e945b140b38166068c1df83b716d5068e68283c516bd02ce0598d0682fb1a8c0be419f81ce02320c4c189143228bc0cf81a30a56280c2948a0f062a271c23a828d057228b428387e71fa217f43048a21122e03e411e923c83470a3c51784970346067c14685e70312286440d851b0a22147418a89e5141e22344e38f1505460a6c6c58a2103ee289a146ca2f031228641468a0309c214ac517819f057228b40c48a190fa20cec4ea85190a3a1f9c28889f5111a3e9450742bb81f6048215cc66d03121b52157c2a9088619fa151c3850d12167c35391608537062450c881b0a3214744fa888d08de45b48ef423d88ea1b0c78f8ef51e9e3f3c2e68f66834727d40c4917c833f1494356818914320a3c26f90bf03120a3c24b854514320aec367851d111a1f743aa87d70ef21f0c3ea8745055e27546e282f7033e0d6428d89e503460c140768197094a153434f843725de04b428641a3855243147df8977055a245c0f482b8833f062414784970a8a0aec36787d70ef20abc6e282f70f860c8c0c48a19033e068c1ab828f092e151415182bb0d9e0abc4ea8dc505e61f5c3bc87d50e8a2074096819306520c9c2a6869f05be105c21f84a5178e0a2c11e8cd5053625da191c1890a8a143421b854d032e0c2436082b9857228ba17bc46721e6030215dc33b055e275215ccdcb144d0abe0c48a190a3a1464446929f13e90a8e0c48a19145a0abc5179109062a271c89887bf1aaa38b491b82a2855f062426f8a18851f280c146c1891432146428e89f51b7a2232143c44b2625062651780a58d5a0abc29286d3145a06244fa80a509ae0bdc27887bf140648346aa84690fa244241439123066e44b4076828c814b06244fa86d3145a0abc29282b91406442418a89c71f9a289c052863f051d0ae615c818913ea137423482af0a4a1b4c8848287062a03b44e3920d06710ae60c489f5035a14844464287862a271c88486d3145a0abc2928a69213218fc15141898576280c14384f30572206c086818885770c544e3910909e60abc29e846d1f9a0d1499542b9862a271c88482af0a4a1b4c516920d09c61f446ab83370c7e0a3618281e9144d0a1e279832301b60a1c09480ed062a271c8888a0322120c544e382af0a4a1b4c516881b057225dc1468a271fce07a436083350bce0aea19ac5dd046e0a649e642b98da60ae415dc6ad055e149415d84e31f621f443df83530eee2d3c1d784a8850f0a1c85e83350646043c27982af0a4a1b4c906833909c6280c361846d09a23f341a2c549091d0ce63e8833706a62ed41828225191d0cd619180e5111a0abc29c8517141d0c8e279881b03110bf6072812a85f73ee436342d189e636ea15cca2d0c0a0b4448b42af85720abc4f242d1945a02942fb82d08573442415c8a2f0576280c18a82fd138e3f3451342bb8da628b451784e3157e289c0fa8315057607a44e342bb945e0c5435686d3145a207490684e322621f1c36f867f0cee0aac15d835706a219043e885331b2a0bec2b7856918ad0bee62a856d19590ae651786ad0da628b490682fb14420c5417e89c7144e3f3450184e322621f1c15c8dd30dbe0d4489542b98da628b422684450886190c3398323145e1ab43698a2d0aa2206440e84e322621f443e485330eaa1d5c38a8359033a06942b8852105710c8e5138337239a44b217dc2fb001a289c17ec6d3145a18fc517920d0d5a0bf450184e3226244bc3e383510f610bf65178315138e1b4c5168f231e6e27d419b84e9225d0bee3698a2f241a1ab4516897705660c544e382fb144e18fc33c87af0f561f0c6aa913121b6138c19b8f3714050bee2be860d03d21b042cf8fcd070248d217cc6cd08ca19ea17bc6d3145a135c89842a3866e0a8a17ac191029d0b460068a20859b0e7469242bd89e2134a15cc4f313e90abe29185150a36147c4468a0f14324bcc4fa42a3a39a289a14dc2c722110a3e2748d56816702cc68d428d856617bc31f8dd522450a262c8873f04210a1e18c908684fb27241878319151109ae1358b490c8a2d2a135c63d0c7e2d1a132c3e10702104a12dd31707ce2412129c1c923163c3c72e919c848b184499942418aea448c80b9042845718f48928fd2845318d4317821b853e19a210cc7390ced012e0258df2842711bc7d784ed0a6e3bac1b291ff1e7a1332108c2db05d1083e1848dd7061508360c8834c8417149483d420983a20baa103c1c30f0e1cec8af8590840b15cc34b8fb30c61080e01f86a71e7d08061bb935883ff0cec71641fd9d0a18d20fcc2a5033205ac21f90ab0696050c2a786c3201e0a940cc816b0696050c84781f90da63ada0fcc2a5033205ac1a58143211e42ac21f832d027e07e42c1863503fa057c3d4841483fb12ec7b483ea83f30a940cc816b0696050c847843f0da6499a0fbc5ed072234a20f9c46f07ca3c4424941518d763e6c2db414b829605440c9850683c70fec61541e19dbe0e620efce171fa5077611f926083b7032c8a441b78a7a15c421784d2836b138c1c8882f1b95) (ReplayFast.packedGroup 6 0x4dca04ec035043e011404293bf03da14d405b8d7b026602740ae8c211846047464f859d074630720aec035043e011404293bf03da14d4099809d016e057408e8c9f0b3a078c61e83a31861078e10f8045013a02dc9dd81e306ae303a0f1c15d0ce600d410f8045010a4efc0f68535023a327c2ce91fb013a16fc36080b7010e1c2435485ab1aa2105425d81e31566144c562415d813a087c9dd8357182104ce6bd8133183e045c66f4133843e4eec04e83571819027610f8d7b27764b5c08b8bb480f3087c0228085277e00d40f685350b7e0bcc6bd93bb0e1201e42f1807d04b202740ae813325ae045c67a828319bd05760ac828517a6349c6418efb023a30120acccdf18c22ef408e8556826730dc1428c1e813b087c0228085277e00d40f685350b7e1b0405b808701064eec26b809c81eb087c0f68045010a4efc36093bb25ae1754092409d8b561aa496885ee80f3087c0228085277e00d40f685350b7e01e49cc809d00fa13641b08d7b07e6189c08b80f4813b00d410f8045010a4efc0f685350b7e1b0403c90af0b5636fc9cc859d016e020c6bd93bb0e1203b42d886a91aa601f426c836102ba0a2c1428c45176632e462c8cb502b204cc04e415d81ea047417640f599da09fc665407d843e01140f69399010a4efc36090bb1b6217547974079806a087c0228085277e07b429a85a905e602dc6bd93bb0e1209640ae8291092e01e403e83571922047464f859d074631ea03ecd3b191a2f5c08e8efb180d01e603e807905e6127c07a87070ec20e941c983ab1a220d6c2ce910303a5125e67383ab0c510a4601a821f008a02149df81ed0a6a1b0405b8d7b050a0a441d583a519b2167424b4291850a057401a821f008a02149df81ed0a6a18ac12c85bf0d820bcc05b8087010635ec9dd870905221aa42d592d10ab6171c25a85d506ce16b4207832d0a9e001a2adc21f008a00d404293bf03da14d42df86c10d5216ac05b80870e12047464f82ed0b3a105425d862f0c964422148c28505222ee462e8ccf1df604745f8415d84b201e46bd862d05220a142ad815d25ae045c667415d843e011404293bf006a07b429a85bf0d8235ec9dd87091846302c5ce811d0d522f6c9688d51004a057427a85510dd9156e3168285043e011412c80b71af6156c1d58c208ab70a141488079043e011405b8d7b27761c2496b810f1772333462e8bf10ab600940ae86ec8c5b087c6bd93bb0c5a309c63492d706a63352316c21f27760a0c323862d25ae0d5c638462d8c5a087c02280b7075630f2323c11706ae305a316cc3f25ae3402315c259043e011404293bf03da0bcc6bd93bb0e124d041b0862b07e6189c08b8c9106ae33b2315c62b05160a1462c8bb319763bec08e8bea8c5718a413f8ccb176e316c08e8efb17dd18a66768bc518d2047477d8bfc8c4f35ec1f9862686c3087c0228085277e16fc0f686c10b5202dc0438d7b006a0d841f986050c4f306c13f8c268c0b135c10f8045010a4efc2df81ed0d8202dc0438083277600d408185ab0d5217be2a78d510ae22b7a1f9cd7b05220a2c1428c1925ae32ca1b0c07d00f20bcc24f80f50e0e1d841c9835b06c20eac2d583f31a620a2c66245e38bc633841458cb68bc709fc1428cc28bb30fdc354404980921b6a2eac6a906e212d22e9cd0b07fa2f4a2d6c62f0b590fde6ae85ab0301001e66f8cdb19d2338c6728c4b07ee001a2e6d02d25a1172615682b71369171e5e08c651df62fe22e0c5c1062a0c4c4a545c192420c7453345bd863a247a2ddc4b5024916c636083088b5f0fec88145ada18a09da2d5cf450d5115ae2b58a81063a249a2b5c315062625722b2c56506260c74453456590be0c54435455d83a615f48bc43fb86e23da20f1c3fb03c62e841fe8c388aaf3bec5fa454b8cea152610b89650632353a04dccdf18c231245de855b0135151e0c581b28a6b1b0481985db03a61614881452f87563382282c9650566240a280cc211df62efa065c0cb01d513fe2bf84fb884e08a2272c48b1b0910e602684391e2513460e4900d0afe4512267c043036202fa266c319142d13261258276898b11f40694031844e172c0188044897b14b44fe44b98b0e455a25bc7e71e2910ae2158d8283db011404281ec896b00d499c44b188ea133a256c1c31fc912968d985210a3e22fa250c3e70941128e5d28346894314e4285449d8d520bb4065907889370bb4354848b1d71125e0e9803905da41e40708eb880cb0194208446587ca3be2231d3310d4e3cea230c6392041116e26b8124873711b404684ef0652455c1b1848e82130e6c0844435a33e21ac15b88f288630924319442f803603aa211c6c3084510ae8eb902c884f197c77c442389a2107606082a10345106685b887c882f0cec44943ed8d8637947a6409981323e8a1f5c5f911e50f6e18c888a87b338dc97743d5953e147445743d39aaa3e221dad14f14610ece18c89e08763257418b8a24875f0c648c443a99672473c59d436b9dd614dc1b54225844a431413943a19372464a1b5c4751e3e3bd42664365839247f21afd0e114450d7619d8fda869f11ac29684a282e70c64505409b82e6026a120c5e904810d2635b91ba868b0eb49b3433987c2475219ac58b0e6503c635f80f0865313bc995417f8d7e35c20b2c16502fd063e0c78ddc8163)) (q (ReplayFast.packedGroup 6 0x5e85980a5002e00d401b881f025206743ef8039060a0cdc179803b1efe203c27191a7102a41842f98dcb16da30d46e987d10f92193c32685330eaa1b5c1ac4017806a029401b83190252067409380d5062e200401c90b3060a0cdc0d180170342469c0d6885101d6123c0618377007200d43ea87dd0f0e1cec3aa8359055208dc11885e703761674174934b1095030e36990db10ad029601b803921660c1419b8dfb0346268c8d3830b0d86046c052831909e602de41c8513108614843fb855f1e41029626b881f102a203c2f98dd30fa213cc31c86450a5a203405288110a3e4084405409d984e338424f8cec811302240408037006a36fc0d98e190251026e81086a71e4901f62ba85e90b1d01e603c85f50c022d0203cc95d0bda2582024c04916ea209468f405b86f604d2024d041068a2dba023c38520ad00c613d8db0805f0ebc8c840278632003a012c5f9154d003e92e84bd1411001e93485fd179618244ad4001806a087c02281ed010a021c9df800100621744003836325a20e62003c6c1006a157476f91028003087c0f68045010a4efc36080b7010635ec9dd8709006a00042e285cf004e00946df85ab25a21aa46a9800f11620bb424e85af023a103c003802f06ae367a017cd151a4a0e8c69c4007800e308a007c00f004b00d410f81ed008a02149df80010b9e35ec05b85c50aba4c3c36081cf0e12009426485ab1db64a142084025843e1c246bd8045016e02149df8001039e074c2e2855d262200d40f686c10b9e00bc12c802705e64eec023802500922f5461d8efb1915012612c82f300920d5c280404998c6152410b86031292144c2d58952804b074c0e7825905e6011404b8083010a35ec9dd8709009201e460a8baf004a01f402d86ef1c023fac1a58c6e80fb0fd41fc9365190901260e7825903a60bcc6bd93bb0e12012403cc3ad0a96056460f404985e6012477d8357178501261ab8c24808f087c3848d7b008a02149df8001039e1714988802727760124096807d008e047403c8be906ae2fea023c035043e07b40228085277e1b0400085cf0b8a157401793bb008d01f602280b71af64eec0f18be706ae2fda03cc167075a055c21a8bf48093087c02280b7010a4efc00085c50aba07b436085cf0091016627886d4809300d46c090790d5212d40688bdd17c20eb45ef4027843e07b40228085277e00042e793bb004d011e6c085ba805f040c2d5939c804f135c36080b7006a16ac96886a91aa22b7c4588570801f043c1764001843e07b40228085277e1b0405b93bb006a14d42df807902ba0004302800f0756009c1d28c74804f16a41798097004e127c9ba87070ec200bc214815b1c0500be1d28d10804f0e94616400f806a087c0f680450002135c04293bf0a6a18142e680b7010e020c9dd800f18fa009c2a885550a9a3472013c21f008a02dc0078d21277631f46bd8cdd006a02149df81ed0a6a000426b85bf004e109468c80f506aa33ca013c035043e011404293bf03da14d40008605016e003c61993bb18fa05d43848bcd008e00bc03c85bf0d820bcc04b8757178e012438a80c318a2069460181550bb1003e01a821f008a02149df81ed0a6a000438486c10b7e057400783b71791003e01a821f008a02149df81ed0a6a000430286c10b7e057400783b71851003e000821f03da011404293bf0d8200d429a85bf02ba4eec00783b718e5003e0008d7b001e0d5c297400f843e1c24022809703da0bcc03c8085277e1b0401a85350b7e057402c800102ea03b40178047083e2f1c02487570df2003c37587150e5a3a7c0aa8027076e3002013c21f03da35ec0228085277e1b0401a85350b7e0574013807d04b23ba41ab8cd6804f087c00084d7008a02149df803503da14d42df86c11af64eec38485b10bb203d4623809b189e09741214001843e35ec9dd81330002047466f835718fd000613f8133013a087c38481ed1af6011404293bf0d8200d429a85bf02ba01e417980b7012e4eec64f91fb004e2eac5e98bbd000205d48c7867301862f1c42c831d0ffd009e13f8133013a01e410f8045010a4efc01a81ed0a6a16fc36082f3012e4eec023802717ca320c061841f178e060c1418c80804f09fc099809d005e087c38481ed1af6011404293bf0d8200d429a85bf02ba01e4179809702ea01646028c0117ea107c1fe80271bb6096412e807d17d901660ba8047018601645e3841f0ba509fe099809d043e011404293bf006a07b429a85bf05e602dc6bd93bb0e1233745e68d1b18fa04746018efb04b2097403e8cc08267087c0228085277e00d40f685350e124eec6bd80b70d8216fc0ae813304fe2efc1ab8bac84ff087c0228085277e00d40f68535277635ec04b80b705e61b042df807902ba027409981e3008e09fc5f38c8d018610a45e3818319120a0e2d592d1116109fe023821f03da0bcc02280b7012e35ec0ba835719ce2fdc214937283c704746728357190d05762ce849b03a504ce1d1815d043e1c240f693bb1af6011404b8079013a04cc1ab8ba882bb087c38481ed277635ec0228097010a4efc03c809d0266106c01a85350b7e1b0417980470746057408e835717c6030c5e3818318f21aa425585ab116105761ab8c76826704cc08e83a319b504ce179813307462eea099c41b008e0e8c62f8bf302ea) (q (ReplayFast.packedGroup 6 0x3e42f3821d0856167c1c0926b0e0214b2215c5810855087603b84c10d8603e42f3821d07021bfc6e780f503ca3cdc23c8701254606642808703087e49142bf84248e07179c34a82cb09560b1c21b80648e0321346b7900b05960b1c032421d82061b0c26080770bce169c2cf8ec70d4e160437f8dcf0612079410e900b254606642808695087e491237fd26b098301dc2be83a700ee47ec26085e71e9636a424d46fd810e02440d944c180ee47ec8c583810d82179c2be84c1246a03d41c284f50002439c25e939d024d130603b91fb0afa1b042f39047222e028c260830a8df7147c45c462b863227ca03bc62b0da601da37ccdb5222d1bde163906e8de31a0c03240778be617f403b86f11b7217d2378c5fd00ee1bc2287c49f0a1d1bd618c8a008de7148c55646f1966a146457d46ef8a3e2bd22a1c4750a851bb612786328dd735b409446e785161aa234fd3250bb51a2e28c851f126d1a163ca890e8d07020c93e462988de1aa21d3c28b1ecd065e08a830a81e30d041a1809480ef1a2c6dc868501e21b0431586eb0cb201dc036854d032e0c2203bc62901e21a1434586eb0c561b0432c81e10dce01dc27a86830836360423d869f1a460e9c68946e78bce1b9c98a46eb8d161b042f3841b0b0a3b7c2ed46e78b0a106a371c28b0dbb1244247837f09691b6e2a681930a191b5e35385850d9312d4248469f8c1217f458689548baf127c28345cf9d72102a078c6850bae03c479b8dcf211e173c97445d78d1603c46e785d71ea211dc20d40f18bce03c420d868b8c520c7418c85fd12251a16369862a8d0718242fe84e9128518a67e6862889831a9c26093148ceb0394016462983d21b045a985e70c5119ce29091ae85fb06b417e46718632286a005c1b1001519be07080f48cd7127498a46678d8207a45a9849a8ccb03b425346518a42144c46944c582821312327c0df01e9193606f80168c97146c28c8aac8c930c644ff464786322222316c49f093518ae2f38007026e1b040f48dcf061603ec314c49d262a3b7c77746278632288a302c8a90a4223722fac319143d115622a85efa57e474480f45e983b647da2f1c28b011117661f180208bab0e5c89b45d382863cac05b8199174917461f2930c831b13cc0c644ed89da3b5a258c537096117361f4862e8b8f018c0b545bf8a4a3d5a109c77d042516ee0738fbc8ab7458c94d45498a92018c2ad42178c7a085a2d7c1ad02d2063c09245ad8cba197c04a45ab8f0a1e64949459d857e0b1404a455d810a35f22adc829092211cc045c08b02d9155e7eb84948aab018c0b6813f0059152e1f28fa48a9312547eb8490855f0abc80f4535a3e63c5207ec6a701f914c60c89258802f005c96f452f802e426a296c0170b99140600b8e5287ef005c1fb44bd802e16aa25cc01709710e6e00b839a851f005c14744b5802e455a12dc01704b512ae00b90a283fb005c0fe418d802e0632077c01701dd127e00b8f448143005c05041db802e076a24ec0171fcd126e00b91de81e7005c0794497802e3812009c0170025002e00b800a805b005c0164435802e4d5a214c0171e2d109600b9118883f005c697441b802e440a207c01725fd103600b8c6a87fb005c86f43f9802e242a1f9c01716b50eae00b87a88733005c4c64393802e4b421b0c0172585057e00b815e86ab005c83c4345802e39da174c0171edd0a4e00b8dfe8353005c0d44291802e361a04ac01701290a2e00b8d50850b04cc78942839b16179213fcee70a1509760718f40820b160c082424380c609e210bc6df19fa19e20f6c06302d9078e1bf8158834b005c79f814707ca36b422c8e5301e6093431941a1802e3cfc0a483e5065a07f2020c0170081067697280af05a5060e1c58dac82bb05741968f3e82cf10fc73e415d87ca00fc31985831d6d056e792932f0d4e0f9401f92410a15007600b8f451fe600720acc0170712433c79f415786320622099c0171d09046e06c80f5802e0072068c017003a161c2d540c380ba132205bc0171e8a3c82052c69d0c41022e87f816e81130dfc2474081865a053a029c0171d29014600b8063108a0b041648f4102da436422992bf07be10dc48482ef0fcd00ee05c829305a900e68988603209d00de2bd840c806b3584621402b88d2121200cc6391eb1005e00b803500560c5400c88211b7e14843f440198032005c27984ef011100ae00b8db91b7e00aa01ac0170032268c01a80370072068c6fd8fd91b7202dc044403585d632fc26b831d1b7e36e401a88330a421fc201acdcb0f821e1c01a87e50a421fea01ac1bb03964a0c41885210fdd006600b808105da0bac01b8035025236fc6dc801900571fdc2908838803332fc01b8039034637ec7ec831d003200ac27484e3105900ae01b8039034637ec7ec802b0a4220b2015c03700720c1419b8cbf007600d401585210ff620cc3f08f1b0be60e444018de90fa2374c5b68bcf00a6014429985310c9e1e9200cc03b00321f943f587f10fda072c274839107161fbc1be8d06810300dc01a8129014a005c01b8035024e06b407380811ee614dc04587f70a2e210a045c3150fd2145c41140818186029400b808b01020064413883f10720c4c26d88011e36201c17581cb10960e2c369837d05a640ec66d40c3862a1fa42908820814b005c01b80352031) (ReplayFast.packedGroup 6 0x13a43e292028f9b1ecc52b8a7d257206ec86647cba1e23ddc159897a8f931f24290851311351f265278517112d1f1618a818d14991f0e529851914e11eee523851b14e11ee619d90f08bff471c28c85fe8f6b18f47ac47b39146148452b47b18a2e148c56147a98c7a0d22345c68b1282146c49a47a7942e14644f947a582862e923cac31514c91d7e44b84dd11311bee3af8aaf0df51dae3b588810a3e21fa3b5c5210a462762393c7270ed5139e27384dd13f91e06434852312711dfe52984dd14bd1dc635886b314c91dae55985231195143e0c88e06828f051c2874765828e48bc285472f828e1432388c7e70a151bce3888a528ddf1cbc379441f8d5e107a062c0c50a522c5a325c64b0dde2b223b0c31509811bce37988c48ebf2abc4634311862218223aeca550a4222823adc1491b4d1d667ba89ef0a3e277a3abc757148a147c52847578a36146451f474fa2ee1d3628c817a8e930c54304c6090a3a148c522473f862a1c7e38f8a510a3a225a39dc51d0a362182397c5210a3e22da106d253041a369a392c523218d182644a851b1139181618c89668983130451f8523112d1306290851f1129114e260852108a50b2e454860515e90b0e39293691281072e0e582c30e5e04dc6e882ca83970b0c0e585f30bfa009c07c873e883f1ac43598a608397107c39785e70e921a2430481cb0cde0bba304c5f30c120b0c013873a883f17cc2fe86090e5e0b0c2f386d30e9a107c39289448e9b181457d47498be617f416180270e7f0c5453d473b862a24a2397c5f30586009c339c319138911ce23980f48c07180c45e851511b1180e291851715890b0e16180270c0619cc397818d04f91cce2be8f088e5f19cc301802714ee179c39782c30afa3c2433987328e6f072c95c47338c06009c18a851b14911cbe2fe86730c06009c8a5472d9a1240c45af83b916d50226277846d011212d404646738da619ca391c5230a2e290a188c31123c519ce33982c30bce15f4784918b01f21824013872303960c5442f852312391c8e18a80270ce603e4391851d02f51c8e18c887c8ce71c8c6df86728e57204c3ea47238da6009c2fe83150e2b227c28e8a7085871cac3918715004e182430182c303960c54495472b8e46009c301827c85870b0c38a47278a42147c45e47238e2a462c39187268e53293c28a8a3e8e4f009c8bb81cb0c124aca392c5210a32219a391c7150da603e401383150e3d1c8618c89bc8e3f148486b4715804e1c542fe860322951c6e27184e915c11c562fe8315004e294c28c86d314e11c4e17680d90bd312742f447118a2629aa339c5fd004e270a2eec49d0bb91026717816e86470c8c4618513134d0b261fe816e857b15f480483632469046633991b1110101de08182bc80b311e408c40278c0601dc01382c906320164204470d8afa07a438690088e1f03d407d80d70989016616480770bce1b040f490090afa0164386d2e31ddd1c2e6aa83488dff473c37f879c8e034b8c07a44098be637445144059859201dc02c81cb004e1c04204470386c614b2204c603081101662f382c900ee168401387010206016421544098be61022380c5e70afa07a40bf911701e90a4614582908dff14948ed45478a26147c56244c1926a148c43144538a3e2182164c02705920b2a204c31914510b2e30486030be6257a164c5e700ee0b2401393350632495a164c2c9081201dc2be86c1097a411c1658d8109ca0bb2204c0770afa0e4a164c1cf05910b2e03b857d24350b2603b82c38afa3ea2158c57d074d009e3698026852312d495b425f8a2e148c560421f81e61a5210ec3051f424b64318416181fe0d0c18241198d860b0a013c11900ee009c07c8161041f0c648f141618bce107a08cc1191b7213048ba411980ee009c07c88b481971a8c10740ab81ea10a497540318bce169c1c080f4804f01dc07c821d0dfe13d43818381015603d407d8031004e049c0928043043e41240d180d2804f01dc37f80ab00621c0c1c085e701ea03ec20f80f9019643040b080431af6087c18280270d2a0a4428488c0804f01dc38183810bce02ac07a80fb0062058410f83051af6046402180f90dfe107c86080cb0392087427a84c125622b7c20184530a1a01b40788db3130e49140138c531a4634cc6578ce9198e350460982b082c301dc38186ff0bce087427a84c125621e9c0558077043a1bfc27a87030702179c07a80fb0252130495880f9083e43040658adf08063b0428685e7004e0582018c0770e060e042f380ab01ea03ec10e86ff09ea130407c85a10d464c945a982c90086088c0188547024900c62f38f0f0dfe03e4018869505224c6c460403195be13d4204803104e6097c2f989ab0a32267a164c23902520b2c2a340ab80ee1c0c1c084c1043a1bfc27a80f925a602aa0f7ceb3176902ae380870702361c1c37f85e7039e43040f781290dd601140558d7b00021a540428083060a09dc7fc824b069507be2f3855d03de0c140c58ed50366140479982c919311c062f385a101ea1a8c3804707824e4eec0924703843a01dc37f84f50bce169c2cf86a30e060d942148b5301f6079400081290612049c6f4818b0e0b140420a4703898201dc2f3859f0d4610a4380c0fb041d1bfe2f380478d1212d4023421d80ee087404fc4ef013d087603b84c10206)))) (q (q (ReplayFast.packedGroup 6 0x151c87d4405956e145c459425f84be22e2168c49f0f050a9e40f85230f89084e10988850a262202109c5210a2e27b2100c8650a26218a0f8c7870f363f4c93292ac838f039416841b58ca22bac28b88c4833f24dc291886681431ac40da4069833e0c5403480e3114602843d985170b7629b20cfc31500d2038c451851d14e9038e6df80a1a2ca01a618a81cb033e01a40e380a103e2038c3e48eeb08ea0f3c86986ad0402084c3d687c10faa3ec436687d304bb0d4433c42138f361e743ae40e3833e02842788069035a084c071873702de05a4384904a842707c40e381cb22ee09f431e84e924de374a100c63d0c8a2a0a0f8c6d3033d02860e38315039607c40508201083e084c290875f0aca1b1c03a87c70f2e1552109c1f100d2071c18a8dd10b7902860f881c700d20c5405080f90aca14842de420183e201a40cf81ad01c61cdc0b4816f1ec24d3a0f8c1c7062a07c48bb8521083107c60e38069033e0c540e581ad1e521c848bb86b109ba11a428986c7227a1f043e386d30ee61e5c36f827d006e19cc2be800d0c1a167c1bb848501aa40443da87ec838f01a40cf8315031a071c40685bb0e45071e0cf8069031a13cc18a88150832148c1d0418d9b7a200a034c19f062a08040c6821309e201a452986f30a3e148429b8eeb148e227c94481ad01c610140b74069862a067c100818d042601a426087c91dd60f8420d406989e206b4071816f038e01a419a882d0b5d071e0d680e302de13c412e81c70da64dec3048f7d0a6e3bac23a8543068e15c48c08497226e4ae40f8866104de09c41534213862a067c100818d0426116c5298521113d116e22d81cb062a067c100818d04261b4c39485210ebe21bc93188a48e530c540cf8201031a1b4c22d81cb14b225f431e8f5910221eb222dc315033e08040c68213063a1ffc39485210ebe116a394c201062a067c0c6875688b72a4c4524213862a067c100818d039606b4071821314be1bcc3bf86b120221b1c36987bf14fe35543d842138402067c0e5841f08b508064e1819f062a072c2bb820109e2084c8bb85130a4244f420c85371dd61b4c94483cf04fa110c31e861e8c134a3439442139b7a13b420c85230a2e26e4109913c8403067c18a87210d6220bc27986090832145c89e820110a5116e0d680e3257205a40dd8f6108b63eda304c4f31b7a039439082010929067e18a8609033e1eec3a7c71f1b7e1d3a3ddc80d070a05ec28e828b2412106238ac97d0a3225fa2e0d0551e76036c214419f862a1eec0cf883f1ac5067e3dd83150396067c38f87c3257206ec7db86af0b821464539831d00ea24922e0c31d0b81067e3dd83150396067c073841f1b7e1c5494c8fb6907f067c6a247bb862a1d3c0bd89c30a3a144420c913d1b7a039439082010fc51d5e78d891e8c130c543dd87570c1220f407286bf232e03d23edc17b0a3626e22e0c315123e01d4812441f8d62170403a841e8f770c540e587570c1236f407287db0d6220f441487e309ae0ddc84e87ba907b492c91447e9a5161fa23e5c7cb0a32148446f480d81ce203241cc14306e520d6292928890671a347fe480786ee201a418c21309d906ae0d5937a905f36ac8bb41239e5200340e482c7233a18447c8406989e206b4071816f02d238bc091882d031e01a404292bb24a520b62788eeb0a6e20d4944482b85264cf404a482781f21b5212ec1ad04b91fde20787f701e9209627484e313d5208e2718ae49043147c4ca481f90fe145444244e789ce27ac27089ee903b273428c89ce90370ddc3f148198c7a2e7a40ac28b266106d62bd81b490271a2414848118f0e21047d5480f8aee379a406c3850be611ce23984929017157c28342d1835a3d04168880989e6155a403c1bb055d200e0d680e509e649b2400c0e31ea91ffe369871e8ff740ac2d3403b908a00ec12147f7827e14c425147f1a03e0eac95f47ef8fc6243a157c2af10891fb64bd90f08fd7112c56447e99562145457747238e46225428a889a8aab229444c8037114110ae2ba922485fb15f421540e981d2155216fc4f305f901e616f8078869f1adc1a7408183220202272c36709c91f9614b8d768d7f006c48345f388e246e20bbc1770c6103be35f80ee836b17cc0da425b88ea096a3f0c4e326b11f7e3398e98806f1aec01b47db9482146c52e47338c1a1cca3e6c4491a991f1628b89dc8b4718342d147b194723c2a3cac1e7057e08c23b8c061267d09e613d8279057e095a39fd1290bc91c4e3d888ba8ccf0afc11940759e364d8c03a448b8d523604245838680eb199c38986d300ea36fc39f4749862a1d5a03ac0e7033e1d2490181cb0d5a1b1c3e087870ee20c5438a828b00ea124a3b8c28b23720e623a4cdbf0e911c4e33387128403138c10047138f8a072c38987711b721e5436387c10f0e0bac6df81bb0f9a1f3a3cad0fd09ba1e523e9c4e914b11f360e587cc8f9f2bf429088e48f9b04d47d5837d160d1f163e2866785da1b040f48307061606545a98dbf0cce03d424e83f706da369c73785e48f8b1c4c3e247cb95ee147446447c58d5a072c3e58db9083608346df801b1b4e023c0a6847b0f8a1b1c3df87611aaa0f84283852520460c543d947cb8d5a072c3e287cb0f9e063418a87cc8f9f072c35686c70f7e355418a8a3b14ea07fc53147c589c6) (ReplayFast.packedGroup 6 0x2d441838337234e065426b80271b9e03d40688edf15be1bbc2f286ad0c7219742d688b10016033c10c43c388b6078426b81011b7e1824176841b10ae127c1e186c31dbe4b821e1c45b020218241758dbf05da215c24f81bb0836078401383c307c2141c38d8ae30dde14944b88faa8c1304040f084d70c121b0c081866f0a5a3b7c07a46098202009c0f0845b1b7e18240da86ad05d606ec57186ef253a0cec424460988b60bac0dd810110ca1ab46df81e1093e1bec8bf83cf15c61c6c013860909d2446a37dc1bb09ae009c06c80fb024e1c6c5718001060a0cdc94e86ef89d2208a337c0d910820bba22dc2eb037636fc20d85870dde21dc0da866f08b61f2c37d46ef8836161c24f83e90dde3c943e786628ddf36fc17581bb07871bbc37d872707860d44858484181f62d4c000812683c336e40f0473182661b9a0f0cdbf03c1194657685130a3e2b02165c841059516d60ec83a58aea16d20f0c101004e0bb420d80d903c21b040f491cd093a3b7c32841e18202078417682eb0376009c1d291bd04761ab436387c10e6221d243bc75d0867198c032c229041a10cc03248758cde098c22d47cf887e08a21d2c10105d6127c0dd841b004e1ab436387c10f0e0e943e788751e622c0a1d2c6ad0d8e1efc6aa87c70dbe21dc37783e10a0e14941d2912311c521de36387c10f0e42b42cb86fb06ee219e1f0802083c3040443386c103d244d48d380751b9e23fc0ca85830b5a0d2c2f2809303c1219e4338101004e212422d87b9067644bc37d87d3165a145c47448678202009c35686c70f821efc3c38d5510ce1c9c3e7887516062a5c19d901d1f12149431c809b082d21d629088eb10e70df462143a58a420e947ac899c90cf1ab436387bf1aaa1f1c36f88730a42219c33e833b203a21bc43a86fa90cf219c4388a9490e71ab436387bf1aaa1f1c36f88730f7219f419d901d0df623a443ac81f1ba521ce43388ad10e318fc7ac486f882e3d644c2867d133d219e43885211309219679b8dcf03ca4c648a88f1e83e3110c0f8445b88b6148428988d88cdf19bc29085171331218e71488631a9519be439851310e917662ec866e90c708ec096820290c347cc99b485f91e2147459d4859a39e191469f87d48987213478a91d709863d7242bcda704a20602428c1330c51212e2558694908739342474251811e09448b5483f8a7a0efa417c1410265207e292863901351dfe3bf86c490232af428f8ae6901b2134747862e900715dc7dd47c389223d1c35289108f674b9416947b18b061ec2378ceab0de11dfe29b801c8e5b2c2c2898b328cd3050c23d83e90a19177e04991548b0b15d42d98f2d0b21150e58485431531105e88d8b00874b2bec31f8afc86eb405c86d42998d4a1a8c1ba41318b0e04c41e0420d810a021c33441019b7e04020f3ce2f023e05ba0a3c29905a5040678d841b0f86203408083630041040640687c3082e106c00d820d0da604040a3872d021611ec28393551006202c04a88110cc601a46e8841b03ce1b14309813704d636046968d43074a345a0f3c525083611ec17581bb1ba236e42c281e7097a0dd42ef86ab06ee179c3bf87d50d961bcc3d9863d0f912046855852f065d202e02181b10251200e106880d082e106c00d81470e5a11ec40547c98a4223ca3bfc7870b2e131e57f852111cd051e20b880d1b7248bc0a384c109670c543e4410189e23bac080872c841b20343e18417083636e478d84b3041a48bc408420d80361cb423d85070a9a024c21f8663041912ce20b82ed0836006c3e18db91e36200c35184b3023a010c080872d056a02543bf824d078112ce20b8f1b08361f0c40182ed03b6203400d84b302021cb428384c7025246fc7608410820348bc08044b3901a105c20d8f1b0f86200c17681db003612cc40f85070e59207e20b880d1b7220460a388c0901b1f0c20b841b00363c6c3ae83e1041a023c3964803962a360401047ff89b62bfa024c56900911fb66dc88b48f970acc85844179e36105a3d9c63d16150de63d9837915fd105e3e187d30f950cf620b852106791f4e3ae841b0b0e0a7a3e5c0690f8b36e42608339083513062608af30a2e23323e1cdb90f850cf619d833d14651f0e3b084a48f774a0c7bd8b46853f18d414f862e86f30de41be8ace8f670dec1be8ab48f6318d4213824e8f3b10a42d2477f80d200ca3b4c60f2192160c985865323d517661bf85d88ebf023c04182d28e5b05345d244cba48e36c411b43c9867203d21e2c24f00090f0e37787271fca1bea1e0c3e30c690ee692d850885970b2c7db87ca876f0ee41db43bd89aa044426543b9a0a20e2a1dbc3b707720f241de83c316c50efe7fa8228876f0ee41e083bf076e2dd21e0cb67078a343a1ddc05f0b590ee639683c107720eec5bc43c196e60f0469c455b8ca64c2c2ad90c8820b194c082475d87c6106a3abc7410ed100160028630853f0a7c1274737826618c2396cd151a1a0f1c5b2472984de0cca2dec4d71dee2d5c2de47239f020dd2390cae31642136c584417d82fa4ac42cf46f391e214845844651866e3b2c2f2409996f202645ec461d9dbe36340f046099f823eaa024c72d009116f65aa8b690c3a2d822ddcff12071155631e82188a8708fc4d044c18a42144c46d44978d8613c408184b088b72bc428b88ca883f)) (q (ReplayFast.packedGroup 6 0xf2a372c0f9007116ae2d58ca2878b0c643ac40cd807203e4066857f0789033606685a1904e00e2066c03900ce0bac0e5857f101a36a436985a1019a180c2a683ab0d8e3cbc3e386390dbe06be0d7825d083d151e072809683bb144c28f89930a8e194494581dd151512c609f80d701f6356406943cb8ca20f2c91084b08b9b2aec56b91b715a50efe18c83be878b36a41e28093075608a21e5c51f0a2a43ec1e58adc819b19a41c340398dca1b5417580670b9a3e6437a86e500ce0bac06685cd1f32180c27980390df2214a066c5cd019a1be61c182908deb0c64374c4e313b6148c44146e585d647d2063c319018d1b1618c82a68c7712d43f144b195a22b0c6818ab882ef25a44f3887113c501de2bf80cd02061b0c27884b102ee0924406807725c24c6406046038d621abc37a45d989d2105a2e6c2eb0b930c643b54127820613c409345ab8a3e0eba2d0d2e9107e01da2a9cca309ba4842248d2b1244611021dec383091d032e30b80ca807300e4301436b82564dc409043458c1a4b12008d0c50b423f0c008419fa3c60c6c0cf41e7823a079a12dce8125c1032e06585a0835f107c897865082a7040c27882fc81c71b0c5558f4c80cf0bac03380e3137206341a240e382a6019c17580e3137203341a287f3001a36a4071857f035e092412d85c8868b146c0bd415382a60bac3ed415380ce038c1a2806705d61fcc0c68153019a40342bf836b0779054e0a985c889170d8414580f5091a4532202c13f15d1096e0d6825b0efe122a12dd37b02d2096c0a086c506a90efe508851513cd0dae06681530afe40346d483c501260eac27f415382860cc424f815309450d1607c806684bf138c49e40a1a1e244bc474403980721c4c12f84050c76028201cc5230a2a00e446a863b11ad031e275924280cf0bac7948069201a4b1c0668067070a031c2bf82eb0b9209fe1f29021009a08a421f809104fd019e3b082eb1e5201a42bf80c7019a0e0c24880f506d6135c9a98f0f258e40341a283bf010e019c13d822f26b51246248836b05d6153618c882489230bac7948069019a0e0c2bf836b258e403436284910c520efa248c4d705163634873849086d70bac794806905d6072c963900d0a99031e0348f0f05d6031c3068f28868b0dac36a40c780d23c3c063861105eb0bac3f940c785d616ac87686ad0b56135c17580691e1e03342bf81cb1e76185c339827d0c7e0bd4063855302f50bd64dc86c50c52145414a40c7901a3ebc1a283bf0126021c29e800509a6043c06382f4868b11b4775834525e901961f28065204117268bb8513052916ae17581cb0a9b3ec43df8d550f8e1b7c339827d0a0b18fc12e8f8889973a0c0b7443393062a347ac41059b160412210c31d25650fd62e4850487af002c93542fb8d620bea1e1c101063a06c21cfc42909790dbe00581d086b7160c9a8431f8b563eaa180c51b0a322642100c3131509007e5bc801f17b106c60d888db0a2a22fa0d8c5230dc9067e39d819e832b1a9c31741018402145c290893e812f0a2c95b400b8016025c08081e9234e0bb4063849b1b7236fc24f84c0812f0f0c00587b302023c6c6e880970726065492f898b026606c20cac101012e0e4c3618dd11e360f0c0ca86f9232a0d5401041958202065404b425182be104204bc7b302020bb478d83c3012e1b4c1288399009e198c1f186550d0e10440b1805f0b9909463d98f1b012e0f0c36982ed0602215c6d38251093e032407a83e106dd0c0608087b3012e0f0c369841b0cc61954180845b093e15347924301812e0f0c20d86630caa0d6c080875d0da63c6c17685d915be186c17983f5001607d41708545165213d41cf8d331a4610841eb8757063d025e6df809683630cd46d28aff02eb144c5954097801636e401987b302020bb478d843310ae0f0c6d380c901ea0f8424f8251001609ac3308dd105e60b849aa84cb068203c40af80970602360420540978362010c04b81f5026e184c64a8c4116f60c7c0ba87410dd1132e3d9810105da3c6c2198dd124a60cbc0f28305021e184c26544339e360f0c20d875d0b0e10ca3e2c87b0a3a26b23d9cdbf00161f141e1476791ce147459b4727a2a23b540b543c39b7e0f0a37dc4490fd51bc6567852311cd1b9628b8ac689ab07fc59043c39b72002c25243bd878a024c1df42f59a9204cc3d9823085971a9c2c38fb4816717b459c400b9e3637440054099822202ca03acd8120bd002e00580990c1e01d408086c103d241aa04cc09902020bd416586c321420cdc1768da7019203d476f81db004e4b841de84d71db10dbe378850685eb0b2c04c82f502010b2e6dc800b05961b4c56f42cb80161b4c0808dbf0132009c35682ca85eb0bac79b8dcf020607940008ed502421be43618f3702064c641c981db01ea0dbc26a40e181c20bb20c0c2f5060902666dc83c3020206546df82eb0016186c01387d305da106c369875d0cc618e432a809902c215342eb818115be0cc41dbc3371ba502661ad83f503ea08840008f8115be13d469a8d2508420f5c3b386e5013200541db466f81e618c21e1cdb9078506566ba81948c1336fc45a45cd81e20cc222dc34326d90f0e6df800b0da622d20f0c6a316a50656099839281a3454498c8508819f04cc2e680f4801736e40f08101078601d40f486c10b06) (q (ReplayFast.packedGroup 6 0x71c2a68fb10f8e1b7c047816101fe483c18281a3066e14c40cc872701a24a2408e859104620aa420f867f0892058c8d645918a9a3ec43df8d550f821e1c0dd826f1f56164410287e88fa700243e7c60f0da91f2e07280ff0a620c120d5c0e5035500262c586130da60024220c00b078900260f0858b0c260b1c36980e50c5e1f2c11081e504ea09ec12b828b002e4a4495880090d1a1a042a28441033620aa3e5c00b018e0394301802702ae3edc84e81bb06ee08c49048495022e068a317c2cb0d0218bc8f880168f6716b41ad41e1801607843e586c103d21ecc3a0865f8426197c3e78339068247323e7c1e90d822d4c24e879d2399197e00582130fa6162c3e7815f07ba173a32ec35b0cbe19743e747d3811e058407f83050346034410947cf82be02542ce8061099d0ede1db91cc8f97162c30986d30f67002c3a681e18eba0782373c4f30d821b5c373479d81260a9487a478183d2469a3bfc46f09351d760f486c116a6158607a828b1ed107862c586130da61d742c58613058e002c3018027018e0c640f08221044e07942b08189213a0ddc44388330c750786013800b058e078411880430efe062484e8377110e1bf6429811d0fc507860058027037608b47db81890ec207842ae422586fe3ff2090c22708de0ce411283c9096a018407d8e71209204822b0d06f05161b741f886a306061c8c07a84b51ce2048437e8561030e3c940a7472386fe198c1f1872287e30a2c39880fb01b60fc4738477fa0de1dae14586dd023a045c2f98305108e03d41e091511ce10786340828503c23c4a2aec0f5096a03ec09083050aba3b523b0c34506fe0f8c13784128ebb162c309800b23e903061a580c0855f180c27386c70f821f1c3c386df06321e9c3ae8f31188614640dd8377055e286a3aec9f713e63cc44038c428eaf4d5404a42138632084a3a6c31902311d0600585c889cf0c64273473ba57e0f8c42287258732074a389d0c90ca64c2c27f8d7f07be0ff2381c37f07c6102a37cc2491f7d07ce20881f30829017e208862f0c6a017c29746e9827e0cca334c669026113ee1f285390a76104402f809509f61b96353813302823cfa328c4751d2e103a064c7cf0c5d00ee031803b048621147a0816b0492447c06482d525421042326c64d01e9181608e811f1e81059e7a186a702cd13fe241847489bb4714890401da2da0072259c5e306c107c631e8f0b0aaa07c43ea4483827e035c0b4426d84da004c89492be88eb198c07a416787ca408499781430eca059a0f9c3e3071500562fe81f31b72005425941f3862a005418c86508083084c18d8100802b13fc2c581f300d2120c23a846f03423cfc0f18149002a0102241c0690fe60bac0d081d088eb002c8bb874d001645dc03481f309fe1df41e581a109ba3ec43e0831508ea181219ec88f0a4227da0f9c4ff00d20f9419e81f3266e3c541bb84d70a4a3ec46ab87c10c72213a19ec33d001615942908420867b01a427f91770a3205ec3be83cb09ba0cf421844758f0e148443e901b0906081a218cdd3103e1f4217ac86320421d2c31c82f481e70f9423a82b51c863c940c986e50822018404a80f308611b9634384310a011b164b5851312dd05660ac81a48d5703cc319465190fa145c4df41e388de078c6d645d7879e3c120d0c3e5009a3c3435381a08b9b284428989f68b4303cc06744ff8b4213fc00585a7862a49e22d0c4ff0016148c2b243d39e620f4c3c244ff93720c6439242a780720a9c27f800b063a1e0227fc2a70072134618c91e085eb1f748a042a785d61724362820f09e6214c23782f5092e009c01c83891ed20a9a229c31d08a50a9e18c86e9054d0fe6021809485eb0fe417a44178476319a1fcc31900161c941d043cb86320c544de43a3a4760e8c82143c1811e0a7433743bf8c720d6a1b7c38f0bc90a9e7d882a706de1f0442985750f0e3c621b7c9e30a46222a02cc01b00b107360e683f886cf0d9426843458b0e0f02177c36f03a905760ae815a847b024c27f422584420892040c23d0101094e308825281bb0ddc00b407781ba0bba033c24b1e2645ac2d68004807300e403382b100ed07be19485cb1b9d01de01c807705d600342d541dd85aa06be458908c80ef019c01c82b100ed05de2378f6680ef019c01c807705d616aa03bd18b0c1a0d140f4923d046a02d40a34039807201dc072919701f20a4436a407780ee00e403380f90daa1fec2d286a30b4e06b43ce80d701f64d345a941638632474a066c31902ed01de03b806705d61be203bc5a100ee36a401c80cd06ee019c17581cb01f21c0c301838722160eac36383670c2e1f1c36f81dd04f2058c1df81af0c7e19420b1c1ad08520eac219853b0a1a157c29c81630b3a07bc09241dd8c061b1c3df87771aaa1f1c3b187c10f361e0c1e54077807203e436a8067007203e406688550afe36a417581cb00ee180c36383ab0f8e3cbc11486df0c7210fc00e81ae819b0bac066803900ce072c37283c503ba1c0c2a641dd8d5636a438186030d8e1f043e387bf0f361b7c6aa84170a4a10cc20f81dd10dd10ce1d585d6882f10cc28f84171aad10ce36387bf1aaa1f1c36f87970b9a4074219470389e2040c38183868d571aac37cd2a70a991aae6d28da906ee3b6c21483930d561b1c3e087c70f7e1e6c3b18d550eee) (ReplayFast.packedGroup 6 0x11488841358d824b4c1844109895203160ec826680b707a40bf822f01e9015e7a683ed0189007e00480270b16007c02b805b02060424278839b194613a41be8d1507160e5c296410980ae445402d8cbd222a146c044802e80b7016c3698057003e002490886b1004e4454270852b0d8e355c3e887c10f7e18e419b87870eee0bdc0848ca306d644247e983770926036c24d4109804e1ac436387bf0eee1b04234883b05f60e3c076869e80b7015c90886b1004e1b5427186c70f821dcc02d8145194636ac1be846922121214290813503760b9c01d885c80b7138c358858b005e147c02d8ca30376071c153408b8a3600ba02bc01f03d2373c004801f03d2015c163823303761b0483580270da6031c7d887c10f0e1f4a02bc01f03d2373c00f86c103d22d4c004858b0daa015c0e3808b093a4c546c58e0f11a1022e00f86d500ae162c0e3854d0d8207a45a98009004e12742ee9315087a058c7d8859d0a621f0202bc6d5003e07a436080570dce197a02bc75d0e8100d636081e916a603f41aa9208803f007c935808b0da6022c00f810309e2202c00480270b1600d46de81ad036e28dc29f809503ca03742118de1108e06ec1c7884d1c1e3a5c174863711a20afc35785850bb2068201ac08b003e125c7cc8212803f022c36986030116009c2c58109003e48441a481c709c6328c363837d0069007e0458109035a05540048259004e162c0fa81c70a9a0e8c0318f4102d6035c7d887c10f8e1e1c3cb86df043e06ec42280dd0596007c302805707160eac3f8836904a21144114813b04f1007e0fa81551a2a007c11183ab011e09421d1c08b0212162c0e3854d004e107c7d882cd8f821e1c62182bf874e147c31542af83ca0afc11b41098c06022c00480270212484427182af06920e448cf82cd0a42328a166c4f30bc60b321a4c319063a2452157c2a703fb06ec0d041098212180c01381fd0a9a3ec43e087c70f0e1e5c36f821f055e0b2e2c6837d0c560e8c8d542afa13a163c2b9821304fe055a10fc21f06fa01ba10fd1ab215a18aa10ec45700c20b1426741fd8116051627985e3052104263a082a70376180c045802709e60a2c24783770b2e1e2c3e386f50d8d022e04581091b7a4be4084808b0daa0b1c0a2819f9f7e067c0f2829d1bc1067e361819f01ee1034280801b0fe1067e03187271e6d051604581091b7a1102084c08b1f321d3206ec1e50ccd03161a5931901220422045c08b25f2037404591152422138401386030d8e1efc3bb8d551c5a14ac19b82f724120ca41bb80c5213a442206ec0270116445490884e10c061b1c0cf87bf1aaa031488483490a3a19141ed40c5869238b431c83370cc603d407d93250439022e3018009004e022c27380c501ba0b1c0a28845037607f47db815683fb0b1c7df806309ce1324124872709ea33fa0a2c08b09ce0024013858b09ea0e3420f8d1481bb03140458027055e0f12062c74d0117180c013814501ca031c36387c10f0e022c0ab80dd1fa5022e0a286d5058e06ac072800901163d047df81a70492140410f408b828a1b540d580e50b16022c3f192cb230a1682045c58b0596031404580171e66013409f83aa818b009c30180c70d8e1efc6aa87c70f2e0b1c004858b0466076400b9185075602a431c83a5018a1b2a045c017230a0eac045826f03f9068636387c10f0e3cc402d83a6828b002401380c70daa0b1c7d887c10f0e05140ab8fab1fa606ec1bb82390dfa052e18c8886828b083c36a82c7001211542378f3f07ca3c940d0814b028a1a0c755821e88ab009c10786d5058e00242a28455047208cc837842f05160bfc36e811f0632003c64944558a8a009c0638fb10f7e35543e08787041e1b541638603001206ec3b0828b096a124c1bb85930aea031467783510d9d10be1f8873103ca2d4a1d3c31913c50c6e18e894683df147c0174009801207bc2c58d9a83df07bc17680d901ce36fc18d86c1093a12f44604083810603fc89941ef8012162c1d392f903de18521d3c00925f20024013831b0d82484488a80c70d621b1c29587bf0fa21ddc19b82f706d644243f083770926123c088830886d7160c1d34329805e146c88a431b8b16002430a428385860c6c08c426d866e4b6a0f0c6c1234e0c1c2f280ff1cdd00260f086d30b16184c7e68008845f041c8d34221a332165a0f0c00b045e49d40f080090d86009c2c586d5058e09b4110822703ca1dc4422828301ee1bdc79b850103660cdc1b587d1085e14941c587e708150a0e13680090daa0b1c1108275218a079479b839306964c643538587012242947a8426d9b9e0022117c00906523c8c7cc85cb2109078622081e11b7a00220f0c009054e08846e74009801207842c585910bde11542c5800903c21644005854d0bde06b47a080d7045e018c01386130d8207a424e8fb1011e1f0432e87870fb621143ca826d050609423edc00b03761f4e7d581568bdf164436a868d0bdd08be117822d1089023e047816101fe1c9c182459180c603947a085f3034e132c16380511f7e088407a83f301f63c74182400983c2002c013858b00121b0430781e90fa6071c2a68fb10f821e1c0b1841f1fa614c416287b302ad14c601381e90d821e1c0058531037608c402187b3083e3f4c0ab45318b2e107e1be837b2359058e013800b0b16))))) (q (q (q (ReplayFast.packedGroup 6 0x1f543c2874303b22a7c58c835d06761adc096820b0d9d076628d8abd03fe2a420e8ca1d038b146c4f441bd8c8a44120dcc3df0dd901be3c3820723ca406a007c6c103d2183c2ee40098012162c007800b0411003e004806f0372003c24b858b0052328c18c831d0a26243a0dcc06f222a162c004800f005232f4037c58b0012003c014806f0372125c10941b980de162c004800f00521d32037c00f033a003c037858b001200a493a8009004e0c6426e8fb10f7e35543e087450d5a047440e833b203a10c429281891e3e36ac09692f712d501be2c58009001e00a42d580090b16079c007806f033b040c278880b1f9a06b40db8a370a7e02540f28dce80df0c642c58009001e1d64014c0891b7a0bbc1534013863a13a412f400f801e002c004858b0411003e0078013005248442a9802719461ac436387c10f0e01bc439834880df002401386b106320c7436387c70dbe1f043c386b11946162c6d5837d0a261484884806f0d0a06f42c183e50cd2408498581830c722464221867682f30c64315896b10e246aa014c00f00260024013802902f2153418c86030d8e1efc3bb87c70dbe1e5c3e087870b1606741be8fd50a2614842cb8c430312283443c8431066e0cec79589d2833b180c31589eb1a06310c94191b713da0ddc16585d1031105e6014800f002607a4369802700121b042a68fb10f8e1b7c0bc83190f821dcc3c38fd50a4206241ad8639033a0cf47ac886c833b06b418c80090d821534013817906fa3f542c781890ae61a6c242835b01aa18e40ce86c51eb217320cec6c106b619a4808923303c105e618c91ab12d63d6404cc6390c7a0d6c0c44029801e004c01480270012153430186c70f7e35543e0874d0632026408e84dc81330c643c387a718860df44f5809913dd04760b3833481330c640ff881c805313d42a681f5004e1b040f486d50c1e32c483580270a9a3ec43e0878709ea0024179874d066a095466481b91bbe1c7438c83190312207411f8fab1fa600a40e2400f81321b4c08e92110d62009c27186c7001e00240bc8349222a1f043c3858b250614740de4179801e052c360846f0efe03ec8ac8b53061207ac068411d81321b4c0bc8603004e031c3638009001e06741bb814b0132003c00980090b1607440ea811c83a311bc0f2863b1ffa0ce41f0872f0a0106763e08787033a165a08ec8530fc6047411a82310d22486420a419d8f821e1c2c58c4310f214742664179801e004c36081e916a605140bc40998132484435880130012009c271814503a102660098145013102be1198235021e010c77083048133087c00780c7004e180c36387c70dbe1e5c3e08787001202bc0ce81bb0296162c30980990aea310c1c883770b6e214c3f181d9023a08d210fc00f0d8207a45a981798efe052a007c0130012009c0bc821f001d04163608713020a4c2a007c6d3018e484435886c70f821e1c88a80e506320c7400782210b2e14441bb87ee84431ac4369911501ca08841bb87e30a221a12110c6c70f821e1c84e858f221215cc288865320421a1210fc01302f2009c00f800f86321b4c06386030d8e1efc3bb821f06321b4c06380e506ee48243f18467044214444fe800f142d08864fd8a0d001f003c6e3421f8d8e1f043a28787213a310c2c78189142e15cc2888a0d08de152c79f803f25e2274a0e8c6c70f8e1b7c0e8911483fb15147e38ca483a30c6418e8919249a23d20ced283013105e60098101828a1b52057cfdf063205e46a6896c81330c6450b8975249a28a200fc0e50d8207a45a9802c8027040400f8012807b183c83540138202172408080270a9a107c01e80130376088201ec41f0a9a180c16686c68027040420f854d0b160e3401385ab001207447d887c10f8e1e1c3b18fd30b1e15cc18c818903d200f411a860f03d208c40d680130ebe47348d38ee1010e02bc0b7816b0222050c2a7908c807b07a4360803d1c5e010c1e6808f0b5a0dba009c1e90d8206b411a82310ebe38ec182875f06b606740b785c3002602620e8c60907890406004858b0202002c0e882f082030404004858b0226079e0ea82a6822706b4072840905bd04066dc8101004e031c0f3860303fa079c30180c70012009c15380e50d8e044c1bb87e31761079e004858b03aa00241538329032f039430781e9046a079c3e141138f821e1c6218597074e146c4d581c3142d04060048101041e087c19486c103d22d4c0898231032e099c243849a84cf03946dd812b0fca4b6a089c0e51c5e079c0b78dbb0226357a0cbc0e52412125496d819726863b8210fc0090343162c0ea41018012162c01386030c26031c10781a103760ca4072810103ce155c6dd4101846a08e40f282d31aee4d0a00fcdbf04f1002600486d3003e009c17682eb043e002406c841b057e002c17b8dbf04ce06ec17d862d00160c7408042fb80161ab417d8fb70636433429088ee85f71ab437787210bb207c47d58351212d0bde1a283e304de092420882510ad215bc07f86ea8107020c1a542bf803e36fc13382798016114a133cdb9003d05fe3f886870cc5002600f82eb001209c417680e71b7e106c0bf88c107c24c1c36a4009803e0bb406c80e71b7e002420d821f02fe230424f83c907c21b5422d92d50a0d08be21f8694843f03642f483d682ff007c6df87ec82c7) (ReplayFast.packedGroup 6 0xb1c05480090d8207a4307927f16a6010c07a800f093a196432d85e1012a00cc0118d8b06da45ba01ec00915ce002400589f91342070c57c80330046047454c82db03fe1f543c387452506319c582803d0a8503f600480a90daa043c090858b09ea2b7c16381870b1642e401985190bde02cc07e418783ea16a436081e90c1e49fc5a98043001e127432c865b0bc2025470780ff02c232ac66d8c2f060a0a0475791511899048657c8ae7058e162c0908181960a17b41c88adf09ea42e401980630bde045c69241218d8207a4307803d16a608cc58481bb1ef6003c3c286390e15043e05486d503022b7c0058009021e00f428c8a1d01662ce458c8121135900f636081e90079043e0198519009e287458c89ad16762a7c0e1810e830302a436a800b001226844fc81c30012060457c8ae70066008c08e8a9903fe1f543c38f7b25062c240828b048303002485c41778856053e3cb87890fb21ebc282414786fa2c2a094c0630456110c2ac402b85ce00aa090c4690d76310c0e18e150f1a0b943ba8484822f362c14d8412821f0b6c35b86d880fb385c03e40fd967213d456f8b191a2a0e449588d2481f71e4401b40dd860220844cd40af841a051a054c0a90da602a40a28009015202bc07d84f30b16071c30980dd01b612d414580fd091e0eac08781b103ca13cc24788610a6a1cbc29c8d81012a0c0c405410f89e6162c11b8043021e0c140d888610a6a14e407840fd8b160a2c24783ab0362218429a872f0a72167207dc58b038e13cc36b8177036102be0548145001202a407e80fb01a2002c2c584f30c2606c4237886123e614d408b81d50e5e14e4057823903ca0fe208bc4f30016214c29a838903aa14e46c080af0606088c147812881fb162c2798fcd03d203ec06d849d02ee03f408b810f0f01045e00581e90b16075411840fd8d8206bc770814725b6210c2f240fb89e61b8c06ec58b10124ada068c145022502a636a80d101ba069c07d8f9901b602a4004921500160f2407a84b706fe48bc7558ffc81f73e6425c84b508e21c8a06ec0d101b61582068c1a70be611cc0d385f30152002406880f522b24852068c0090daa03ec0d381c5034202a490a85f306ee03f416380a900160024237882901a20f24738812d01ba06ec3dd87851aaa1d0c0cd835d07a9037616380dd04ae09d2068c12101a208b42ae40d188de08c408b830501a2371414e8f15080e09ca07dc1a70be603f436a81c503420b1c05480090b16005c0c881810a8a2ca407a828b085e39c407d814f05fe061c48641919e1a092c79984c90322018414686aa830311bc0c08192838b1b040f4860f16a603d424e82a30bc10606351842e81fb02a400480fd242903ee07d81811ce103f60d386d5001202a407e8f990412130c0e241e788de12e40c941c581b611bc00587c523de082c351819310be087c0e281e6843f15dc0e1846f1e220f541e782db047e165487c420b801621441e480f7096e079c7558224841311bc36a81a7001202a407e8f990016162c2f987e306ee0744351819303ce1f148f7885f07aa07860e181e11ef5079e8ac80f483c31e143a181d985b608fc63341939e4a408401f8f3f0d06064c29741d18be620a400581d50c5207440f280f50b1245641f841d18616045c11a868f046107161bf930281fb3f3407e86d4834f002405491ec834311b4277905300b2096a07ec60f01fa1b040f48b53093a3da4777419b943a281c0ff89d6827311bc1dc40a9827202a408fc0e51e82069c03185f30b221b541638fbf07e60d8430282af0592095c2808fc4815304e405480e5002e162c8c283ab037606ac6de800903421b54163811f03363c54905419b99a608bc77e411f802e0ddc14580090b16179c31787bb0f0a3554905858b230a10cc94885250752076442c8208815304e40728dbd0012162c05485451652068436a82c704ea066c06e8239051636ec08f8169038a0b1c96041c5a2a224320cdc2c704ea03946de862f038a066c123868d002e1a04248882a838b03942a490c50f9608c478e81e083431f3c01a40a9827206ac0728dbd0b1620a43f1846f2596461494881a1038a037406881d10daa0b1c13a84330756431429780a8838b1f8c8c28613058e09d431784331b86095a0d0d35d0da9065e0218ee08273065c09c8009040e068400f8511016506862f6801f165d065e005858b03aa0024905813901ca00242c587e308de46140cb81a103cd065e18685ed032e2ce20d0cdbd08de4a4400580090342071416d851b1521079e1d5850c834336f42379291025a06820ecc51b15a907460f082348343146c0ec83d9152104e60e88139001226b41038511135104e600481d103ce068409c41bd8d4e1a940f48d5f239a1e7499141a18016068209cc0e50be60fcc1458dbd003e2ca400580e5092604e41bb81bd00de1f541d48511153a07fc58941398416039421786a3092600b414f8d4702720f7c6b384070956087c04a81e50ed6481210fc043250d082e6de800b003e15142c58b290c2632940e18a31143a0a1c51541e781ca079c0e8420989aa2a92103c0e503cf00b407d84c483c3045c18241bd831228ac47b81bc827b408479f8f250caa195c09e86830129074600481d1135a146c4cb41d18012482c00580e51b7a1f8c237837725220744237806f2036)) (q (ReplayFast.packedGroup 6 0x1e1c509881b17450416007911502b600240ae804f020a34da0aec00f222a056c00492b502ba442428c817719f636f490f41779f561e146aa831702e307fc499415d801e0024082813d862e4402082c6d5001e44540ad8009256a162c0eb8dbd0a3600bc082861503fa11bc79f882f0279056e004800f222a14748b4414792ae147443541298c32326a090c1211282144c4a641218a22146449f407b845601ec30f411583a600ea087cd8b200d031619b80c481870b1c2648f0d1e66092c02e834301fe19ba033cf0d1e660d0407f8067058a030a07fc13f026503b659e8511166502a659e851b15b501f63d687d50a0900f631e86cd0bf2077a012d2711439003e00786d3004a003c01e86c3020613c479b880b01e214f42698d83072a109201ec00f007a009407680a9001201f204cc24b1e1a45ac1a2834101e2057c1ef838b081501f602580990a42147c053807d035a018c97340ed801e1b4c01e8025001e02a400481810012012c28f852100fa026405381ad066a19a40a184b109421942053c58b026e23b44798177119d026602585130b1604dc597872d02ee2c4a03ec58b026e03fa025c58b026e2c14585817715cd00f600786d3004a00f48e68341066e1b040f48b5301ee003c7e680a90012012c290807d0cba057c3f888f30de60fac46786b703e101f631284a502860b4479983731b161cfa025cb0b0bf22b9c35b804b0cba07c4584404b956a18942528449028615547998b08807b003c3698009001602a400786c11f9a07a401291cd066e00f48d380ed06822d4c07b858b0a42012c0af809900fa0fac19a81f3077611d203ec33701da012c0af85130a42029c1be810f00f902660058a31013225e2087c46708d205746d288ce814f13043968e7516261adc19a80fd0c7211d203ec33701da012c290855100fa043c43d81c3119e148419b80a709b61adc84c929d0a4a056c379410f866a13ec94440a791e6136c41a909880fb03b426b81150222048480887510f5a21ec47988cf0ff21fd43de8f591a9a426405386430c8214cc6f7404b90221894252846909b6426429280b6807b2c2c4fc89a115ce1adc2fc81c301fa4a7401e4025801e1b4c012804b0012003c2c581370152002c1be810f092e144c3968b2f00fa2a72087c51f06fa04a4289810f01fd04a65918a9b163e01f603e867c821f0df423486b709b6043c0a3812102521e4c2158aa2828f05dc515412985b604844078de70faa15cc2ba8b2f168e0cec23086cc821f28c4553810f169103fe56a881102ee2b6a025c58b026e02a40048b0516162a6435a863f02ee19f457387d70f1216d46e74025801e1b4c36081e916a6003c7e680250152002402580ff0bce17e428f852115b623cc03181170cd503fe00480a9001e009402581e91f9a1b0400580ff1462275c503833b0d6e147c4f4852103e222440a3818881ff0024054800f004a012c1be81e91f9a1b0407f852102e22c8c4088b210252233a0b8c51f06fa11a426d81210f5a1f5435b817103062a9c552863d04ba3c2a0c1c2db101e379c37985730676018c36681171c6505c656c8a9105b6203a07fc0090152003c012804b03d2003c7e686c10152002429080ff1022233c0a3c65d00c6023a07fc51f001e3f3436081e906b618e41be800908d2136c09087d50d6e1b3419b830501fe0cec32e8a9082431e1c3b9859705ce1212025c1e91f9a1b042c58b0b1532327402583791f9a2b9c35b85f9193a07a436081f11612197407f91a680972b9c35b85f900962c240ef8f0a80972b9c35b800b13f20b6c2fc883704b2186c1ad863904321b34224844d088a1f543ec8ab50f0e1d1436f865d0b1e319c33c81710af20aac0254025801e1b4c012410f8aea0b6c6f34025801600240128a3112f2275c19d85f9013228ac31f86b501f9026600585f90d823f340f48a070d6e026407e40258012003c2c580a90016009409b810f0242051c0c0c497033a13020a3c551028e2a8c0bb8a9a828f16640a389a5163e0cec31f80fc828f11a416d837d09b6379c28f8575030626c2090c58b026e051c5a49251154e15d435a82db051212046f3410f960a2c2c4d08a99067612b2012c009001e02a43608fcd03d2043c0c08025153626942fc82b303864a3c7f483bf1641009600480a9001e3f340c086c103d2043c2a8802502420df42fc84db0a3e14840c1887a804b00944c7837d0566070c841851f0a2618e431e8a91153a1194552412185b60024054800f1f9a11a435b85510016162c1be85f909b6203c28f8513030639d44d98121132d060e35b84690386406c3c2878d0f1e35543ba87550e6a121419d82b30d9e0d6413485330e2d060636081e9021e162c0058b2324a22a9c35b82db0a3e148439686d915b623cc5a5812182620f940c181bd084e45bc22b8756821f2c2c57389a11532327435b85f903864a3c58483bf01fb1ce47ac403d877e2c22007c6d5001202a400780fd007902ce163819e807b003c7e6803d0152002c00490b90066008c28c8fd1023a28740598b39135a2a7c292837d0d6a406c19d86e0807b002405486d5001e040c01e80fd858e42e40cf8032807b002c4fc86c31342070c3c08b050bda1ad47988785217200cc0118d551f9e04742928c9d0d9d003e07e837d01521b5407e858b00120de401e8ae70302) (q (ReplayFast.packedGroup 6 0x198413580af01fa0be41e383ad16e233840cb8cf8815f0cdc19d8f2b154500de01b89a515ce166431f85f10a42144c07e88cf16260cdc19d8f2b153500de01b80c9094a06b435b83910be2189405780ed9eba456c1ce836d0a0d032601b80c9035a02a435b83910be202be159863f01fa0d4c64180af18c103262f884c100ca09ac7ac80fb0de500de4d084db0722032401b851f132d00de07681ad015200fc01b40c99cea389c1a7877b224500de31f83910cc226cc641803706a60dd201fc57f07ca00fc064823d213e093a076c9a10a4221ea054d15b259a02a2025c00f01a213cc40a8113009606c2068c00f01a20e6c0c040d1801e03b4068800915fe1b4c0048b1b135e2d140a580090566136c23486b70a3e144c5678b2b02a2015417c80fd0d9a0eb43eb87810ef219920a8c6390c7a11945a1414b80122d145a081370d76002431f851301fa2cac19b8f2b21ed034600780d101d904e6369800e81db0024263800f001213cc47386e30a462b3a032c57f00c9029e39586cc804703b40114055866e4732007c00f222a00240078055142a029c3388139073603e43a64139814e01540078671001228543088027018e01ac0be9345027213d46928391099904e602a8009001e285405381390ce1007e18c90dc801f003c00f8055073632f2014c31d11f1003e00f80290daa054407c8055001e083c30883930afe054408481071e9a0fb41a1818702950546308805a801f007c01486d501f20154007820f021318440554029803e015428c8028803f015427580270daa007c0ad806b0d5a1b1c3e387bf0f2e35543bb9211069238b41c8852b066e04240a8415b803e01540048157863a4dba00fc6d500aa007c07c874d0daa007c02a81398c2203e4023820e803f0154004815702720154004851d0a36191c00f83b282730154004813902af14644f8413980aa002409c851b076504e600480550daa009c27586ad0d8e1f043df8d5502b617d4237879b02721bfc0ab413988de079c09c819282b7015400490d08293456c054d2b10815015605480a7167a01540ae815b0012052459b415d80122cdc305918b00b6073a0adc009166e03e490a40558152029c59e8009166e01ac02a911500122cdc07680f902b647b2035c6c123f6182c0ae90e280ab02a458c80a7167a2ce41c891150a8a2ca40048b3701f218440be805509ea2b7c69140558c2223844d6804700d62b2c02a8bd083231adc0c8419b8a0210420c8d1cf202e46da0c1c05902e303ac38340ed806605c485c40a98012029c07685190152060c07c91ed02b600ca0c1c51b0a3214740048aff11ce081c56740a9968a02a40ad8b0a81db03b490980f9243905c630892ed0e1d05260b886c30306369c0a4839e830f0ad428092451095060e00786c3073d05c62bf92e882bb07a415e415b88de0e1490488670c7504e635181d0813f15fc04f860d1e11027e04f8138821f0f8408741398afe0e1414580170e4612d2014c009005227c208ec60d0afa4bb4777411591ce36f457f41058d82183438640ef8d8218342be81e90bc22d4438040a78cda1b5202bc57f2041012e237885307061b22007c01b020e11e402b4009801e162c082800901de0f5a004c00f009636fc00482ed01ce036431684c0809704143698009001e0bb40738dbf00961484053410f88f63ff47558506820b00240078dbf1b7200ca03cc66104d633c201dc3e901920072007c009021e003c03c858b020a04540e386d313f20df448d8601146240540f7858b00c604743d687870b2e3f4c0dd803b0311047633c867f0c7a110c0f98188822b002403c810f1122148c4f481450a4227e2082c009001e043c48d8979037e162c0eb8079055a1b4c1678104821f047403c86d300f204e400780090b16043c0e3921f03de002400781390b1601e408781c7243e453c03185132392125c08a8cfb22121adc2348577042e1564350844305c6435208ec00f0b16047400341398012003c8b48139027b148490f413980f2003c0a281298a4600ba08ec6d300f1043e95a858b03ae0b3c1fa8105800e04a203cc00f0012041403c8601123501e6007800902b604f418b800f00124404007815b222a04e403c80e5001e002428d802f1ea6057203cc15b02720414007804f0b1604742f380790d824324087930a8273003c0ad8009027a003c67d8317001e4454004815b126605c419d87d50a221d1428d91c922023f6c01780e508de04b47388674823b162c0034105801204e40078183020a445436a858b0a3627a408e92708307002409c91ee82ef1f747164139801e4454004815b027244240bb81870f32060c67d815d02860ccc2eb8e42830f1e147d58fd303820ddc288910112a603943f14183801e00246aa8e2d066e3cac0ae4177801e00240bb8cfb027b36f409e41778012003c8849115062e05c43ea85110f0e44044a98fd301ca206a09cc15b001e041488a800902723ccc0a1815d8a22472209cc15b020a1b5400481391b7a42e408180631e6e23fc39382a1108e0f0209cc15b001e445436a800919f61adc18b893302e20b6c19d87d50e8a3f6c633812d047643244b085750f6e11a4235894912a603949658138823b03940e98050820b003c0048105123625e488a91ef02ba146c28889e9023a284a0aed2711b7a03940cd87d50a22) (ReplayFast.packedGroup 6 0x3f342fa839b006a13a447d912e8033004436a800f003200a600684f10191006600886d50012239c24b8018804f10740604023a222089c6e7401180561b4c0118027001e00ac1638029039209141b28611233a4b1c01c8771108a1a8c00883850a9a13d407b8ceb03660d5c64740298046003c00480290a32146c28e89f10766047c323402380561b4c007802b058e00bc0e482450c22467496386a70b0208cc86280f503f64c9419680d3096a008a017c00f00122cdc28c851b0a3a2bfc567811f11cd00ae018800f005e003436a802b039200e42e091ab024e00fc0504031801e1b54017800d0056180c01381c9007217042a686c70f7e35543e386df006200ec3158521024e00dc01fc0630082099407a403b804e1412018c00f005e072401580390b821b54006857f06ce0e0407a804104fe084a015c00f0daa00bc00681c9005628c407e803b16922d2c2bd8b23161611a41c886bb04d61984396851f0a4203b456d88f31942010417180311e0100ae00786d5005e00340e4803f009600ac4088b2115ce2c7c2f8852100fa233c3cd824304764982015c26b0cc201540158ad50a3e2c1202ac59900562c142898521165e23b4057884500821b3415480311ba900ae2cc85f1072201542d292b10056328439084db0af606444fc849905c63c0202ac5990ae60152015c59906ee4ac42f88391194201f43b9802b029e46da015c18900562c2202ac14f0b65012e01f86d5001e00bc01dc00d06ce15fc02584a50c4a00ec1c3404b8afe0e0407a804104fe1302020c1ad00e500fe36a80fd005f00bc01f8009006a010428f83b28083147c567402f805e003c01f81c70012134400486f0805f00fc004802f0c9500d64f88afe805f00241af803f001e012c22e81ab001200bc01486fb00821b0401a81e90bce1f2c3d980090d6e14ac3a9851b1599012e004803f23cd01060178613026e012c1c88d1f22b63d7478a8d3d0a4e010201fc065001e1b540d68f4101ae018c08b8009005e071c02c821d03ea00fc36081e9093a023c2f285e10f6618e42f383b700121adc0d68f4101ae0d7c5a180550aaa110c3f840658012040426380790c8d016638d87fe807f00241af804b0c7e00bc1c881370c26003c01f80990cc2350c6968569029100fe00482f3007e27c423480c4807f289457f8aa108d200fa025c5f5168101060b98b2a807f0e4431f85f10d6e19f419d87d50fae1d143bc878906ba3a942538e57017900be3248b1a8053285459b40198a2e2caa007c009001e00bc00c84f1020600a40ab81cf007203ec2318059019603e40b84029801e006408184f11f9a03ac014800f003213c401782a703aa3f340644029801e00641cd8fcd092e13c40048059005206740da402982a6012a00cc00f0da600bc00c8029003e4844358802709c644c43e386df007e1f341d7403f805e00640048157001e01040549211194611a400f86b109c644c43df8d550f8e1b7c014800902ae009c06283490a26015c01f87b5221100fe01f84be80af0c648e14041805e006400f92110d62138c89880290012055c013800f028a328c02080650afa015c31c863d2042442202bc7c70dbe3d6201fc0271e92015c21885c504d9006600786d3003200bc01f800f01de02a42a680271f621f1c36f810501a2147c066403f805e003c00c80ef015215340138fb1023a0344093803f025206243e387970c06009c85a926f1fbe46dc5144129863200ba093c5130a9a009c7d887bf1aaa1f1c36f83191422141450640a98152044a077c019005e003c07785c901fb13cc148828b077903be00c802f004e003c08e806b01a201962a68fb10f8e1b7c290821300ca00dc050c319067900de0508351006d03462a680271f621f1c36f817880d713cc40a4019805e003c004862701a200641d981130a3e27c200cc02f00d6002432489f108d2138c0138513018a17d436081e902e600648e683370862369200cc6490d62138c89887c70dbe25cc00c831903121ee44e8401980320d6a062c6b109c644c43df87770f8e1e5c0138391225e18fc25380c50b710346004802f0c8e034429183b281a30024017864700d601e629089f080d7051400740378cf23ddc31f88e8805f01ac01b800f005e125c6de92fb0a26487a017c06b006e003c03c8113005e147c90f4079801e00dc068806b0152487c07c81ad00f215f43608513097a4bea054c0e5070a4ca203cc3b524921adc1fa82cf0c2e02a403c8443097e19841358c6906a60be203cc61707ea0b3c25f866104d601e467083ad19cd01ae0688037001e03bc03584f1039e03ee081902f1b9e172c296406b81de03440358037234204a401b80d1234203ec0e787fa81f70e1409e40cb8206032a077c037001e03448d086d30252468430b80470279034601b805b80120ec201bc0d1006e03bc306805a8193054c02c80c881df003c068803709e2040c0a98059019203ae0d68125036e28dc29681db211103261cd810309e203ac09380f50a5a0d8c2d2822d0b3d012e1cd84f100964c9c88881ad01d5012e07a92ed070208b42d2403782720344077804b001e034401b80c9035a2c8c5858b4907221cb490380a9007e19841358c8306ae0d4c6708cf90ebe369471d40c98f922c2a01bc03713622c7c58286b70566148428f851311da2b54597803f01da)))) (q (q (ReplayFast.packedGroup 6 0x3e435a8a810aea476400189811b7e00a44e582db0062296c2378f150b2a16fa018c02b005f146453c402b805e006600b88a70032008e0138166802f148428e801714b629e453783e508de1df49aa8f2514ce14940118a85072200bc542866d048208a42bf8a808047147453c801714de148452d846f1e4a14ec1f28ef9084e16b40af82511b5e078c03087b0803f1a7420b82048007229c0318003003e4c1c1f2801714dd007e4968063150213247df873b22c61164346834723b2011400f4003914e018c00582c7139613247df8a3d0476476475286d300061d2c53c8a670fba07fa001c06314f203cc53785290046002c16389cb108a13247df81bb147a476411d824900560b6c3a3874b22761cf43ee863904220c9c00180d50591008e540892d00464afc39d83e300621c94121403187c6092c5ac805100a60c5c4e54023925a018c349868d08b213247df804523b20d1c8b1801f8c022d7200cc66d23b228f46df89cb00620064292801f0da9006600c8dbf13960b6c89d86d104761f543ee87450eaa0d740968203004626040318fbf02d60aa49134031949600d428d92f314f1009e1f28f43265e1d94353856300bd008e543863d047e00dc54080330062292c013802314b500de01485f9063d00c631e803110062a02011c23f0c7a0c8400b8a6f1062008c59283cf23b243a2013c63d0642096428f85210a26292c4538a6f1b7e272c013801e806700c4525823f0c7a29e4225803300fe451c542892d0e66146452d40338c7a1eb43d587450f36355498f82d70f521a74292852914ce0cac8c68a6e806300c453c863d047e00dc31187a30e6a00ec0dd8032807708fc1314037847e0f3c1e88a6f004600d628f8a5a804711bc78a850d004604b43ea87450f36029419540338c7a188c3d0879b0ede1eb440c84490be2181c33d8a85125a09842d18377080100c633685510da900be3698a8880573f6c752812f04763efc4534029838606fc4e5800b1259009e4c080230faa14ec01387a51479009e3a281d88047149429b8b250d95005e288801714f1007e51e801900461f5400f8cd1150e1df4592402385b645b43a2879b06ba319c096823b0a12142c10186a5079e2a1c956839f1501007e00f8a3d23b233443688b250a4a3f8200fcf7d164a1ff200cc6390c7a18fc54384651509005e289851714b606344534013a34a0a5c197401181720b52007c0851d85002627a8bb4800f001c00780092556106a004c00707ae003a003c0190d8200242be800f000e47ec25e904709ca0bb2004c007001e002c00f80e70051001e00c800f003e001c823811b01ce00249768f4a8013179c00780190d82001c00f80d901ce411c6df800b0afa046c1fb84bd0c3a36041fd8009060e179419b86390982004c6e9400985d6411c073800b1e6a0b3c0f585c51e5e36c40008da70012020c2d8810d0022004c5da4011859e0fd45da85bd0e4100266df80e70016044427a80270ad2388420883c2800f003c00f80d900321274360800b0836001c30c9138800f003c0058dbf003e039c01180090022036400c841b0c5a0bac36081eb000200ac0ee8619000e005c76f8d810b7500ae17580010016039c01186c10c323b7c6c080488033003c6df800f003200ac13c8019094a00ae00780e7003d006600c801f001e002c06c80ab0c2e1b4c00c800f003e039c08d8381001600bc0158161021e2302017c339118100a636980238012008c18e92ae8047255428c8942803f0bb40074019801e002c00482ed01ce004418e800f05da039c00484c6802f33ac10a8b78802321a42908942801f003c00480170022008c00f81ad003213c424b810302a644440b186eb0e1202d4944816b04ee02040714019802e0044007801f0012008c00c802f006a07bc2be86c1035a018c020816b005221540a1904700ea0ae44684029835a018c0b580410062407c07a85690dd609940c740198022005c0048023001e007c07c81ad0c2e006401481ef0069007e008801f005e00d40048011004615f436084bd0a2600ca018c57d070204d47b388ff093e361402282bb01e900be0048017002203f4011401f802e004400f84f102063e640c1401f803e1b4c00b401f802200dc01a802f0062007c23480c50a42468201bc009002e004401186d30033185c40940178032209c00b4029a5da01cc07a40178022005c1cd8028802f004401480190562005a018d2112491005e00c8011222a005c023808a802f006436a8011001e00bc88a85e7011600c42e08385002e036c25a8761221200dc2928fc7096e0f2201bc6450322355c92440359946487a019c05725f500c688a80c709be4922017c34921d5007e00f83b480573e846eb832e80530a0c019402382ae0ec200cc0110012055c02d801180321b4c00c802301f2008c00c8011001e00246de80b30c95008e011800f00320b1c008802b0392003412283650c2200e413d8581016204248058028805700240118a150a3a191a011c019004603e40174023801e0064163801100460724006824506ca184413d85810162402c07a80298d2a444c21f8252804700243b340198022003c36a8019004600ac00786d500320044014802389e2040c0d682fd00464cca014c6d5003205540088009022a125c0ba40198daa003c0088029003200ae00880090c4e) (q (ReplayFast.packedGroup 6 0x136c28f83ff004601fa01ec0e50a26012a01cc2e1000e0064369807b007a00fc025804901ae00e40298513013100e6170800700321b4c03d803d007e012c8ec8b250071014e02580530a3e01fa029c06d1dd501260d684cb0b5e05a49658125028220b4085403fa5e603ca01cc00705c200e400c403d800e476417084f309e2012c59280398a3e0df403f803d0a260c3c001403382861db479585d3016e091c0608539035245c4078401d827e01e200cc0530016028200ac015003a006407c8319062a1b4c047851d10f900760348015003a00cc07e80970a3e01d2019c01d002a01ac00e81cb003200cc274807480670c6418a89bb0a42144c43e8099004e020200ec0150066007404f8016803b072c00c801d0d66023c27586c70f8e1b7c024844b002a15fc01986770c723cbc01c803f0c7e02ba01cc0150396006400e86b3011e13ac36387c70dbe012422580330072072433b86391e5e13642bf8abf015e1834344929b096a429c0778310803b006400e84eb011d007600b80150066027c01980150032072c2bf808b03920c4441e801d0a4a355c31c8f2f019e216c06f8ae88093006403d4033806600660058db900ea36fc29080aa802b012400c8dbf0029006600c80490bfa0054034807506320c5427480a50a2602640118081810226da052c51f0149025e03f800b01610066024801501ca012404b8018809301240058052819303248a040ef8516465c40b840501e90266030800701de0264005892281e703942d740ef800e29bc18783131426002c4a940ed81e20cbc198824d02760252071c5f901c503ae2fc802481cf1b4c0d684f10ae211442078663068a11dc2ea821a81c7009419a40dd80ba3c340788f3301fe10e206cc2c10df1035607282c881a73cd4068400380062a1a068c0070245033600092310fcd032e3088f35006103263ec86df0bf5031e2388e86818b002c025402980523a92030c31d00c1030602d849f01ea1e0c8e09290817b001c27c407982660132014c74b02ed006600b8007002a497c00380151b7a01a40478047003248b431c851b014a144403c80988033001c00a85eb0bee0064014807a811b024c0dc408989da3ebc044838309690226044808d01ce02f405fc08f0a3601fa05ec08d01ce01fc27691f11dd6145404c40a18092028451240b9a576468a05ac13f02660cbc28786308167001c20c4061862e0182058c0070b4d02be00386728157001c2b240a5800e26e2050c00721dd026e00392768133001c14a401f8676007a047c00702f5015e160805681173cec01c40858c7a062203fc0070741018618980848003002404587e301ce1b4c045846f034a000403f80610041022e004846f06fe0e140ac80010eb603d2030c0010fce0f941f081f71b4d0026369801680031b4c000809901160024031808f1de601c404480168013000404c800904e20bac00482c70061002604580010a8249cc04986d30132018c3b280610366001c1a6843506fe2b7c004408f893e1432000c00100db0f8407a400187ca022c22783e107ba140c21a922f06660ba4149824700c2116413d87050da6128c047806d25d21b0c08380bf0b363b8c00091a6811f1b4c9178435094643948ac92e90d86166c75c408b811e141c23d808a81331d94208930700ae1402047c3e10117461c07a40258c7a0092042c007139636fc45385211b72296a001c00314dd020e11f808281030cec218407d88ae373203dc00704f901e6372902080e31b6c2a240258aee018c2ac844300f5005e0428313061e0214179801700d200940059100802f01f400b825900e2020403f8078810301e4042807d010201ce1f2833f00e618e404d86330a4a08ec6e08e371a950206042808100160c3c40e4081810a0c4c0404085800e1d3a03ec07d0d160c7485c40838c7a0c940c2874b0d2e1f74785408192621464497407780c63f2404090210d460d5200bc007002e1d2485c4017802e146400391770106005c28c800700ee296a041c0170a3201d600391770016108200bc07500e2001c00b806902f61b541cc801b02fd005e00b830f004a01de005910c80eb47a4038832301ba01fc03a80830a4a01dc17980691e4a1a9c17a4083a3d21ab4038832301ba01fc03a833b0d9e1f543a280070e2a218c0344081828211f479f407f82ce013a03ec00700164b7203cc079000e0c3c2ff407989ba002c0908007062617fa03bc0070e2901d64c28519131101ce35c833f0d9a1f543a2886280e3001c38f8071061e0462038c0070e3e002c18982c280cb200403280f900c603d406b84ca80cb0e042c085a500bf0724018405b827e325c394807680ab001c3ef80550016258202cc0070bbd015e123827680ab001c1004053800e15aa028c6b70c7a48aa025c00722ed012600389c2808f001c1e5910f140d011627b854480832b548918ada807f183427e403b83320ba201bc007068d00d632283d28067001c3f94031800e3ca2017c007021500a601480070ca64c2c017803100661da41638695085a00d41f184030c9900d636981ab08bd00ce018800b0b0600bc98586530da636f46c585db0d4a01c49488f268063160c2ad802f8c1e497c3f9402b800e2e92014c00700d1006600387de802f00bc52d40038006005c45340038056059c51e815507ca0064544930b150a) (ReplayFast.packedGroup 6 0x19c264801105aa05bc0998285000a07e436093ed211a013458a8489007a02fc0518052805f381c142401b804a00040158073066e01f409d86d3001a006400384f91f7e00c400d8089164a00bc1e8863d1e16378c956402f8aee00bc07380d701961f5c064846b0d7a00ca00dc515003500ce04d800b003d00c60128001005601cc09d800709f23efc369807d0a2a033a015c031065e0004044802500fa04ec369800d003208ec12580230aee00cc015879f0fb2145406b8051019d00ce123806302be012420a40319e1a009403e85150a26008c00086d3001a006403c80e301d500be065914101cd009600081ad004900ae3108fa7019500960b5800d00020ccc13782eb002a007a000c02500fa1b540008330804b1b5402b80bc801b01b40668f3500620034036803510aa008c032805501fe19842bd8515019e00ac012823b00361ba404484292562450c0be402b8036022469580d6804b18843cf85130fb203ac028808901ad006e28980ea801b01b442a80650176006c21d800d0dd2145428980eb004a3632006c01b087e10ec29e8091010e024c2af852500da00d442a802300ca08ec015813f0066003416a802f0a2a032a017c00d0a2a035c05c802f013900ce011805501fe15ec28a86211bc6010200dc5670066006c09f86e9081e05ac02e803a806710a42b3805f006605ac02e922f012900ce0368f35003e019409d80c307261454019405f9e6a091c197829700be09d2036c03500fa01b436a8081013e159c0b5805d012a091c19940cd80ca02f205cc0cf056e026a036c07d00b601b404c837101e9016e03e80b880af018c0008057019a016c19887f102761402066c0011e1a033403180570336024409d83fd0b8d02ee21b80ba819718f406740c78a22023a045c0550bda006203ac075011500fe034803e818713dc2a740bf89ee11fa05dc4f707dd026628480988173142c04c40b38a1a0262057c3e5013102b61f3809881570fa404c40a587c2026204fc5390131020629d809880fb050c04c407788f60262035c47d013100961c180c6803f007c03d825900c21b4c0408016803f01ac03080a500c201ac0128805018201dc31c809f0032018c1f28fc9257e0ddc22185f90cee1eb43d587870e8a355400f858e804b0094030407780c201dc012c66d00ea008c04f80190bf201f401280de80ef01840358077014b037c28d851f011e4bcc05a406b8132029404780610a26145405a80df00d612cc2b4901e814b144404c409f813e037c052851f016900c60068030814b03f406886d4813f0194030408b804603049b0808a8103025c369802c80fb17e4224837b0456008c040807c8117001c05b4081866e0cec78680c080fb17e42248fbb0d2e0862030c06100fa148c03f806100fa148c045407d813e01f2030c061028a020204fc00b0155022e00580ba80fb022c18780b280c3001c030807d0a4245ca03ed17b00c3018403e800b0116148405a407d8186148403e408181020184081408180160404003830f011e1474040405980c2027a019c30f01cd004e0138096801f0b6c16c80a48003002400786d30026000407880e922d60ccc070814c8027001c00486d3020e003c3698013006603ca009c0130171003e36980af01de02fc04c80ad015e0cb4007805902d502fe36980af017b13dc07940ad815e1b4c125832d053a002c003834d0bbe066493d80bf013202f405640bf8a16460c28440bd804613dc29483ef088e02ee030809a815f1b4c196800f0b8e02fa056c061015d016612580d1065a0a7436988390d7e0174016871101ea12f41c68199012a10dc21d8298801f062c05e800e806b032c0e680d0801f00dc369818b001e06cc0568277065a001c97e400f801e0cdc02c82a5053a0d0402b86951f7e09d40698dbf02ca179c0dd81d300321fdc307801b00aa1cdc01a802280b301641fe400f8da6062c05d81b302160a747df800e8217001c1a6410980c201f2083c02d01de03c601680bf800203c2016c0bf00c6023c072851102da00b40a0809881630c3c0524085811e146c06f4023800e02c4030830f010a002c0c44015802a008a013c015004d000e00a800280ab005402a4041802a0102082c0151c81040e00a8146820300548f740ff802a09aa07dc01523b103de00a921681e7005490540f1802a4852077c01523d903b600a8a0681d7005455a40e7802a292a06fc01513d1035e00a8abc819f005456d40c3802a21aa060c01513ad02de00a89ca816b00544fc40b1802a2a1a057c01512ad029600a8a3c814300544c0409f802a24ca04dc0151275025e00a8978811700544484085802a258a040c015114d01f600a894880f300545854075810a01ea039c32d22a501b68b6809880d712cc246856d1e8101a6237809880cf030c033404d8d5210e402684bb009a092c8cd4053895e068a00ac007002901261bf848a80870e746c5930a807f141c04c403d80fa03b422883df0b9d008e01182e1007a071c025403d800e0b840118019061e144c28f807f00060b8428f807f0da603ac03d40398a26147c04c807300fd009e00391f8804700e417080190046135c27983ff0096147c289807f004e0262011c2e10136001c01181ad02de05a4092812b02763d840218e2f066a02d427f8f5b0a5e039a011c0e5009600f404c8f7d008e))) (q (ReplayFast.packedGroup 4 0x6e00c82db0d6e000c71680290a221f5400d8069011601ba007c0610002000c0058007164a03ec0078dbf008e003405b80250a8e0b7404780851c5a1f541c8874500aa006c6a54025803e004a007c00300c20394000800701f6002c59282e1001e0054023800d011e38b401487d50e8a146c7ed807f025a0e4402a801b03da004a00dc23f0a22006c011401d9b72000a00bc51b011d00260058069015e01c4002c0af007d000e030800700020014170804b00120014170807b000a003c00b80fb003a0c3c05080830a26147c00180e6803b0024002830f0a3e039c03280150da9005e0588005802e000400280c0803702bc2c18ef90c6a18e411d80a6802f36fc1908009016a02dc00f8097007201d2008c00701f5003606080070161002e6de8060800b002c02c4001801a001400080110035000600686d50002013c00b86870039005e33183f2800b005c000804f017a0012006c00d0a8e144c00d400580fa00143278ae8803b1c0c1f9401b818a0422008c513001b01f4008801b000a003403580f4801b001404c85670019006e0008da680230004027801b002202b402d80b3087e065200dcd7f06650046000804f000a0ff4006c48301e9001603b80ab0165000600680010da6009409d807d027e00ac039801b00460074017834101ba) (q (ReplayFast.packedGroup 3 0xe1406d80f5014a0082002c0610a22000400180a9011d000600e8005002e000403f4005803a0004001800502260182002c01f002a0182000c0610002151c00140018002000c003800d000a497c0078003001603b4060808f020a07fc29584df0faa1f5c3a287790d32319a002c007001a00040018009000900366df801e8013000c00580f7008a1b540008011001e04c4021803719ed001e00080150032001a002c005001210fc046400785c2000c0058007008e0034009808f01f6006a00cc019002a000c03186d501b24c0406a4019802a0b840018023005a006400082e1001a0b84063800300d248241bb81e1004d) (ReplayFast.packedGroup 1 0x3000203f4002800101a61b52002c01d00c2000407c86d50006044c001800500d200041c292090002000c0028069102e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35969 : (runProg 6 (evenMask 217) (s35969,get4 s35969 0) p35969).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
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
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h46 h54 h63 h64 h66 h69 h76 h81 h89 h94 h100 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s35969 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4182 u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z976,Z5385,Z976,Z976⟩,⟨(R Z1947 u54 54),Z7145,(R Z1947 u54 54),(R Z1947 u54 54)⟩,(R u36 Z2682 36)⟩,⟨⟨(R u71 Z319 71),Z4942,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1135 7),(R Z5497 u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u46 Z2143 46),Z7471,(R u46 Z2143 46),(R u46 Z2143 46)⟩,(R u128 Z2909 128)⟩,⟨⟨(R u76 Z526 76),Z5069,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1386,Z5779,Z1386,Z1386⟩,⟨Z2334,Z7793,Z2334,Z2334⟩,Z3425⟩,⟨⟨(R u7 Z722 7),(R Z5220 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1744,Z6886,Z1744,Z1744⟩,(R u121 Z2541 121),Z3757⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4330,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1000,Z5404,Z1000,Z1000⟩,⟨(R u7 Z1990 7),Z7243,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨(R u7 Z340 7),Z4961,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1172 71),(R Z5575 u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2207,Z7551,Z2207,Z2207⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z5093,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨Z1447,(R Z5812 u124 124),Z1447,Z1447⟩,⟨(R u62 (R u46 Z2367 46) 62),Z7826,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3503⟩,⟨⟨(R u32 Z774 32),(R Z5275 u124 124),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1817,Z6911,Z1817,Z1817⟩,(R (R Z2608 u118 118) u122 122),Z3808⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4631,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1044,Z5455,Z1044,Z1044⟩,⟨Z2024,Z7292,Z2024,Z2024⟩,(R u63 Z2833 63)⟩,⟨⟨Z387,Z5013,Z387,Z387⟩,⟨Z1212,Z5727,Z1212,Z1212⟩,⟨Z2230,Z7668,Z2230,Z2230⟩,(R u121 Z3059 121)⟩,⟨⟨Z632,Z5150,Z632,Z632⟩,⟨Z1590,(R Z5855 u124 124),Z1590,Z1590⟩,⟨Z2438,Z7850,Z2438,Z2438⟩,Z3586⟩,⟨⟨Z879,Z5320,Z879,Z879⟩,⟨(R u36 Z1834 36),Z6988,(R u36 Z1834 36),(R u36 Z1834 36)⟩,Z2644,Z3859⟩⟩,⟨⟨⟨Z289,Z4910,Z289,Z289⟩,⟨Z1088,Z5476,Z1088,Z1088⟩,⟨(R Z2079 u100 100),Z7437,(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R Z2872 u127 127)⟩,⟨⟨Z476,(R Z5040 u124 124),Z476,Z476⟩,⟨Z1288,Z5755,Z1288,Z1288⟩,⟨Z2248,Z7717,Z2248,Z2248⟩,Z3341⟩,⟨⟨Z680,(R Z5185 u124 124),Z680,Z680⟩,⟨(R u1 Z1672 1),Z6857,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2487,Z3651⟩,⟨⟨Z942,Z5367,Z942,Z942⟩,⟨Z1902,Z7066,Z1902,Z1902⟩,Z2663,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4254,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z980,Z5390,Z980,Z980⟩,⟨Z1963,Z7168,Z1963,Z1963⟩,(R u36 Z2686 36)⟩,⟨⟨(R u71 Z327 71),Z4946,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1143 7),(R Z5506 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2166,Z7480,Z2166,Z2166⟩,(R u128 Z2913 128)⟩,⟨⟨Z538,Z5077,Z538,Z538⟩,⟨(R (R Z1390 u89 89) u92 92),(R Z5784 u124 124),(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7801,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3441⟩,⟨⟨(R u71 Z736 71),Z5228,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1761 u66 66) u100 100),Z6890,(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,(R Z2556 u81 81),Z3778⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4403,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1008,Z5409,Z1008,Z1008⟩,⟨(R u7 Z1996 7),Z7265,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2758⟩,⟨⟨(R u7 Z344 7),Z4969,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1182,Z5709,Z1182,Z1182⟩,⟨Z2214,Z7603,Z2214,Z2214⟩,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z5097,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5821 u124 124),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u63 Z2404 63),Z7830,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3521⟩,⟨⟨Z788,(R Z5290 u124 124),Z788,Z788⟩,⟨(R u36 Z1822 36),Z6938,(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z2613,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4675,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1053,Z5461,Z1053,Z1053⟩,⟨(R u36 Z2042 36),Z7346,(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R u63 Z2839 63)⟩,⟨⟨(R u65 Z418 65),Z5017,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1224,Z5732,Z1224,Z1224⟩,⟨Z2235,Z7683,Z2235,Z2235⟩,(R u63 Z3231 63)⟩,⟨⟨Z644,(R Z5155 u124 124),Z644,Z644⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z5866 u124 124),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,(R Z2450 u127 127),Z3594⟩,⟨⟨Z903,Z5324,Z903,Z903⟩,⟨(R u36 Z1838 36),Z7009,(R u36 Z1838 36),(R u36 Z1838 36)⟩,Z2648,Z3864⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4915,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5481,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u57 Z2086 57),Z7443,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z2876 u127 127)⟩,⟨⟨Z485,Z5047,Z485,Z485⟩,⟨(R (R Z1313 u30 30) u58 58),Z5761,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u36 Z2256 36),Z7727,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3357⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5197,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u65 Z1695 65),Z6862,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u128 Z2497 128),Z3668⟩,⟨⟨Z952,(R Z5371 u124 124),Z952,Z952⟩,⟨Z1914,Z7080,Z1914,Z1914⟩,Z2667,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4282,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u28 Z984 28),Z5394,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R (R Z1974 u110 110) u118 118),Z7198,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z2705⟩,⟨⟨(R u71 Z331 71),(R Z4950 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1149 7),(R Z5540 u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2185 u110 110) u122 122),Z7485,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z2923⟩,⟨⟨(R u76 Z576 76),Z5081,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u28 Z1398 28),Z5792,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z7811,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3447⟩,⟨⟨(R u71 Z745 71),Z5258,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u36 Z1773 36),Z6895,(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R (R Z2582 u54 54) u58 58),Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4566,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1017 u92 92),(R Z5415 u124 124),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u71 Z2012 71),Z7271,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨(R u71 Z364 71),Z5002,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1195,Z5713,Z1195,Z1195⟩,⟨Z2220,Z7628,Z2220,Z2220⟩,(R u57 Z3021 57)⟩,⟨⟨Z615,Z5108,Z615,Z615⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),(R Z5833 u124 124),(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,⟨(R u63 Z2418 63),Z7836,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3528⟩,⟨⟨(R u76 Z802 76),(R Z5305 u124 124),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u36 Z1826 36),Z6955,(R u36 Z1826 36),(R u36 Z1826 36)⟩,Z2632,Z3829⟩⟩,⟨⟨⟨Z261,(R Z4702 u124 124),Z261,Z261⟩,⟨(R (R Z1072 u69 69) u81 81),Z5466,(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨Z2058,Z7378,Z2058,Z2058⟩,Z2848⟩,⟨⟨(R u65 Z431 65),Z5029,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1231,Z5743,Z1231,Z1231⟩,⟨Z2239,Z7702,Z2239,Z2239⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R Z650 u69 69),Z5168,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z6807,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,Z2454,Z3615⟩,⟨⟨(R (R Z913 u66 66) u81 81),Z5334,(R (R Z913 u66 66) u81 81),(R (R Z913 u66 66) u81 81)⟩,⟨Z1879,Z7019,Z1879,Z1879⟩,Z2655,Z3880⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4923,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1114,Z5488,Z1114,Z1114⟩,⟨(R u121 Z2117 121),Z7460,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z2885⟩,⟨⟨(R Z515 u12 12),(R Z5052 u124 124),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5765,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R u76 Z2275 76),Z7732,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3382⟩,⟨⟨Z705,Z5201,Z705,Z705⟩,⟨(R u65 Z1703 65),Z6868,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2502 u110 110),Z3696⟩,⟨⟨(R Z967 u81 81),Z5376,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R Z1922 u69 69),Z7119,(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R u36 Z2672 36),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4297,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z989,Z5399,Z989,Z989⟩,⟨(R u7 Z1981 7),Z7227,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R Z2718 u100 100) u124 124)⟩,⟨⟨(R u7 Z335 7),Z4957,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1165 71),(R Z5549 u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2190,Z7518,Z2190,Z2190⟩,(R u57 Z2941 57)⟩,⟨⟨(R u76 Z583 76),Z5085,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u32 (R u28 Z1407 28) 32),(R Z5800 u124 124),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z7818,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3489⟩,⟨⟨(R u71 Z751 71),Z5269,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1813 u100 100),Z6899,(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2589,Z3801⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4582 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1022 u92 92),Z5425,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u71 Z2019 71),Z7278,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2825⟩,⟨⟨(R u71 Z368 71),Z5007,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1201,Z5721,Z1201,Z1201⟩,⟨Z2224,Z7638,Z2224,Z2224⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z626,Z5142,Z626,Z626⟩,⟨(R u32 Z1554 32),(R Z5845 u124 124),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2429,Z7844,Z2429,Z2429⟩,Z3563⟩,⟨⟨(R u1 Z823 1),Z5316,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1830 36),Z6983,(R u36 Z1830 36),(R u36 Z1830 36)⟩,Z2638,Z3837⟩⟩,⟨⟨⟨Z269,(R Z4723 u124 124),Z269,Z269⟩,⟨Z1076,Z5470,Z1076,Z1076⟩,⟨Z2072,Z7423,Z2072,Z2072⟩,Z2857⟩,⟨⟨(R u76 Z469 76),Z5033,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u57 Z1239 57),(R Z5748 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2243,Z7707,Z2243,Z2243⟩,Z3321⟩,⟨⟨Z654,Z5178,Z654,Z654⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z6837,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,(R u46 Z2465 46),Z3644⟩,⟨⟨Z917,Z5363,Z917,Z917⟩,⟨Z1895,Z7032,Z1895,Z1895⟩,Z2659,Z3884⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4932,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5492 u124 124),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u121 Z2125 121),Z7465,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨(R u76 Z520 76),Z5063,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u28 Z1349 28),(R Z5772 u124 124),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u46 Z2297 46),Z7781,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3388⟩,⟨⟨(R u7 Z714 7),(R Z5206 u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u36 Z1723 36),Z6879,(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R u57 Z2516 57),Z3719⟩,⟨⟨(R u28 Z972 28),(R Z5380 u124 124),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1928,Z7124,Z1928,Z1928⟩,(R u36 Z2678 36),(R Z4115 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4214,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z977,Z5386,Z977,Z977⟩,⟨Z1951,Z7153,Z1951,Z1951⟩,(R u36 Z2683 36)⟩,⟨⟨(R u71 Z320 71),Z4943,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1137 7),Z5500,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u46 Z2154 46),Z7473,(R u46 Z2154 46),(R u46 Z2154 46)⟩,Z2910⟩,⟨⟨(R u76 Z529 76),(R Z5071 u124 124),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1387,Z5780,Z1387,Z1387⟩,⟨Z2336,Z7794,Z2336,Z2336⟩,Z3427⟩,⟨⟨(R u7 Z723 7),Z5224,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1746,Z6887,Z1746,Z1746⟩,(R u121 Z2544 121),Z3763⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4338,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1002,Z5405,Z1002,Z1002⟩,⟨(R u7 Z1992 7),Z7244,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z2743 u54 54) u61 61)⟩,⟨⟨(R u7 Z341 7),Z4962,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1174 71),(R Z5579 u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2210,Z7563,Z2210,Z2210⟩,(R u121 Z2955 121)⟩,⟨⟨(R u76 Z594 76),Z5094,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1461,(R Z5814 u124 124),Z1461,Z1461⟩,⟨(R u62 (R u46 Z2368 46) 62),Z7827,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3505⟩,⟨⟨(R u32 Z778 32),Z5277,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u36 Z1819 36),Z6912,(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R Z2610 u122 122),Z3809⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4642 u124 124),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1046,Z5456,Z1046,Z1046⟩,⟨Z2030,Z7300,Z2030,Z2030⟩,(R u63 Z2834 63)⟩,⟨⟨(R u1 Z389 1),Z5014,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1215,Z5728,Z1215,Z1215⟩,⟨Z2232,Z7672,Z2232,Z2232⟩,(R u121 Z3060 121)⟩,⟨⟨Z635,Z5151,Z635,Z635⟩,⟨Z1591,(R Z5858 u124 124),Z1591,Z1591⟩,⟨Z2440,Z7851,Z2440,Z2440⟩,Z3589⟩,⟨⟨Z882,Z5321,Z882,Z882⟩,⟨(R u36 Z1835 36),Z6990,(R u36 Z1835 36),(R u36 Z1835 36)⟩,Z2645,Z3860⟩⟩,⟨⟨⟨Z293,Z4911,Z293,Z293⟩,⟨(R (R Z1098 u30 30) u54 54),Z5477,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2081 u100 100),Z7439,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R Z2873 u127 127)⟩,⟨⟨(R u76 Z478 76),Z5042,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u28 Z1290 28),Z5757,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u36 Z2250 36),Z7719,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3351⟩,⟨⟨Z683,(R Z5188 u124 124),Z683,Z683⟩,⟨(R u65 Z1689 65),Z6858,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u128 Z2488 128),Z3656⟩,⟨⟨Z943,Z5368,Z943,Z943⟩,⟨Z1903,Z7074,Z1903,Z1903⟩,Z2664,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4270,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u28 Z981 28),Z5391,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R (R Z1971 u110 110) u118 118),Z7191,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z2693⟩,⟨⟨(R u71 Z328 71),Z4947,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1145 7),Z5534,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2171,Z7481,Z2171,Z2171⟩,Z2914⟩,⟨⟨Z545,Z5078,Z545,Z545⟩,⟨(R (R Z1391 u89 89) u92 92),(R Z5786 u124 124),(R (R Z1391 u89 89) u92 92),(R (R Z1391 u89 89) u92 92)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7802,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3443⟩,⟨⟨(R u71 Z739 71),Z5230,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1762 u66 66) u100 100),Z6892,(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,Z2560,Z3780⟩⟩,⟨⟨⟨Z88,Z4535,Z88,Z88⟩,⟨Z1009,(R Z5410 u124 124),Z1009,Z1009⟩,⟨(R u7 Z1997 7),Z7266,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2761⟩,⟨⟨(R u71 Z361 71),Z4971,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u32 Z1191 32),Z5710,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2216,Z7608,Z2216,Z2216⟩,Z3018⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z5099,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5826 u124 124),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u63 Z2407 63),Z7831,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3522⟩,⟨⟨(R u76 Z795 76),Z5293,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u36 Z1823 36),Z6939,(R u36 Z1823 36),(R u36 Z1823 36)⟩,Z2619,Z3826⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4686 u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1058,(R Z5462 u124 124),Z1058,Z1058⟩,⟨(R u36 Z2047 36),Z7349,(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u63 Z2840 63)⟩,⟨⟨(R u65 Z422 65),Z5018,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1227,(R Z5736 u124 124),Z1227,Z1227⟩,⟨Z2236,Z7684,Z2236,Z2236⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R Z646 u69 69),(R Z5163 u124 124),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5869 u124 124),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,(R Z2451 u127 127),Z3596⟩,⟨⟨Z905,(R Z5325 u124 124),Z905,Z905⟩,⟨(R u36 Z1839 36),Z7014,(R u36 Z1839 36),(R u36 Z1839 36)⟩,Z2649,Z3866⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z4919 u124 124),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1103,Z5482,Z1103,Z1103⟩,⟨(R u57 Z2095 57),Z7457,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z2877 u127 127)⟩,⟨⟨(R Z491 u66 66),Z5048,(R Z491 u66 66),(R Z491 u66 66)⟩,⟨(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),Z5762,(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122)⟩,⟨(R u36 Z2259 36),Z7728,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3372⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5198,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u65 Z1698 65),Z6864,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2498,Z3670⟩,⟨⟨Z961,Z5373,Z961,Z961⟩,⟨(R Z1919 u69 69),Z7107,(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z2668,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4286,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z986,(R Z5395 u124 124),Z986,Z986⟩,⟨(R (R Z1975 u110 110) u118 118),Z7199,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R (R Z2713 u100 100) u124 124)⟩,⟨⟨(R u71 Z332 71),Z4952,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1158 71),Z5543,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7486,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,(R u128 Z2924 128)⟩,⟨⟨(R u76 Z577 76),Z5082,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u32 (R u28 Z1399 28) 32),(R Z5794 u124 124),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z7812,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3449⟩,⟨⟨(R u71 Z746 71),Z5260,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1791,Z6896,Z1791,Z1791⟩,(R Z2584 u58 58),Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4570,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1018 u92 92),Z5421,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u71 Z2013 71),Z7273,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨(R u71 Z365 71),Z5003,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u32 Z1197 32),Z5714,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2221,Z7634,Z2221,Z2221⟩,(R u57 Z3022 57)⟩,⟨⟨Z620,(R Z5113 u124 124),Z620,Z620⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),(R Z5835 u124 124),(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨(R u63 Z2420 63),Z7837,(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3530⟩,⟨⟨(R Z808 u96 96),(R Z5308 u124 124),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u36 Z1827 36),Z6971,(R u36 Z1827 36),(R u36 Z1827 36)⟩,Z2634,Z3830⟩⟩,⟨⟨⟨Z264,(R Z4703 u124 124),Z264,Z264⟩,⟨(R Z1073 u69 69),Z5467,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z2059,Z7392,Z2059,Z2059⟩,Z2852⟩,⟨⟨(R Z436 u89 89),Z5030,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R Z1232 u96 96),Z5744,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2240,Z7703,Z2240,Z2240⟩,(R u128 (R u126 Z3304 126) 128)⟩,⟨⟨(R Z651 u69 69),(R Z5170 u124 124),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z6816,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,(R u46 Z2455 46),Z3616⟩,⟨⟨(R (R Z914 u66 66) u81 81),Z5335,(R (R Z914 u66 66) u81 81),(R (R Z914 u66 66) u81 81)⟩,⟨Z1885,Z7021,Z1885,Z1885⟩,Z2656,Z3881⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4927,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1123 u94 94),Z5489,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2119 121),Z7461,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z2888⟩,⟨⟨(R Z517 u12 12),(R Z5054 u124 124),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1341,(R Z5766 u124 124),Z1341,Z1341⟩,⟨(R u76 Z2281 76),Z7777,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3384⟩,⟨⟨(R u7 Z707 7),Z5202,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1704 65),Z6874,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2507,Z3708⟩,⟨⟨(R Z969 u81 81),Z5377,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R Z1923 u69 69),Z7120,(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R u36 Z2674 36),Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4298,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u28 Z990 28),Z5400,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u7 Z1984 7),Z7237,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2719⟩,⟨⟨(R u7 Z336 7),Z4958,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1167 71),(R Z5557 u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2194,Z7520,Z2194,Z2194⟩,(R u57 Z2945 57)⟩,⟨⟨(R u76 Z585 76),(R Z5086 u124 124),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u28 Z1409 28),(R Z5805 u124 124),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z7823,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3498⟩,⟨⟨Z754,Z5270,Z754,Z754⟩,⟨(R Z1814 u100 100),Z6900,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2596,Z3803⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4594,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1023,Z5427,Z1023,Z1023⟩,⟨(R u71 Z2021 71),Z7285,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2826⟩,⟨⟨(R u71 Z369 71),Z5008,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u32 Z1202 32),Z5722,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2225,Z7639,Z2225,Z2225⟩,(R u57 Z3032 57)⟩,⟨⟨Z628,(R Z5146 u124 124),Z628,Z628⟩,⟨(R u63 (R u32 Z1557 32) 63),(R Z5848 u124 124),(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨Z2431,Z7845,Z2431,Z2431⟩,Z3564⟩,⟨⟨Z864,Z5317,Z864,Z864⟩,⟨(R u36 Z1831 36),Z6984,(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2640,Z3839⟩⟩,⟨⟨⟨Z270,Z4904,Z270,Z270⟩,⟨Z1077,(R Z5471 u124 124),Z1077,Z1077⟩,⟨Z2076,Z7433,Z2076,Z2076⟩,Z2858⟩,⟨⟨(R u76 Z470 76),(R Z5034 u124 124),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u57 Z1242 57),(R Z5750 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u36 Z2244 36),Z7708,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3322⟩,⟨⟨Z657,Z5180,Z657,Z657⟩,⟨Z1659,Z6852,Z1659,Z1659⟩,Z2472,Z3645⟩,⟨⟨Z938,Z5364,Z938,Z938⟩,⟨Z1897,Z7042,Z1897,Z1897⟩,Z2660,Z3885⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4935 u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5494,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u121 Z2126 121),Z7467,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R u76 Z522 76),Z5065,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1358,Z5774,Z1358,Z1358⟩,⟨Z2310,Z7783,Z2310,Z2310⟩,Z3390⟩,⟨⟨(R u7 Z716 7),Z5208,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u36 Z1724 36),Z6883,(R u36 Z1724 36),(R u36 Z1724 36)⟩,(R u57 Z2518 57),Z3722⟩,⟨⟨Z973,Z5382,Z973,Z973⟩,⟨Z1931,Z7126,Z1931,Z1931⟩,Z2679,Z4150⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4235,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u28 Z978 28),Z5387,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1954,Z7157,Z1954,Z1954⟩,Z2684⟩,⟨⟨(R u71 Z321 71),Z4944,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1139 7),(R Z5501 u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2160 u58 58),Z7477,(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z2911⟩,⟨⟨Z531,Z5073,Z531,Z531⟩,⟨(R (R Z1388 u89 89) u92 92),(R Z5781 u124 124),(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨Z2339,Z7798,Z2339,Z2339⟩,Z3428⟩,⟨⟨(R u7 Z725 7),Z5225,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1755,Z6888,Z1755,Z1755⟩,(R u121 Z2547 121),Z3775⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4342,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1003,(R Z5406 u124 124),Z1003,Z1003⟩,⟨(R u7 Z1993 7),Z7246,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨(R u7 Z342 7),Z4963,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1175 71),(R Z5582 u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2212,Z7564,Z2212,Z2212⟩,(R u121 Z2956 121)⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z5095,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5817,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2401,Z7828,Z2401,Z2401⟩,Z3506⟩,⟨⟨(R Z780 u12 12),(R Z5283 u124 124),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u36 Z1820 36),Z6920,(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R (R Z2611 u118 118) u122 122),Z3823⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z4655,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨Z1049,Z5457,Z1049,Z1049⟩,⟨(R u36 Z2036 36),Z7332,(R u36 Z2036 36),(R u36 Z2036 36)⟩,(R u63 Z2836 63)⟩,⟨⟨(R u1 Z398 1),Z5015,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1220,Z5729,Z1220,Z1220⟩,⟨Z2233,Z7673,Z2233,Z2233⟩,(R (R Z3069 u124 124) u127 127)⟩,⟨⟨Z638,Z5152,Z638,Z638⟩,⟨(R Z1600 u96 96),(R Z5860 u124 124),(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R Z2448 u127 127),Z3591⟩,⟨⟨Z885,Z5322,Z885,Z885⟩,⟨(R u36 Z1836 36),Z6991,(R u36 Z1836 36),(R u36 Z1836 36)⟩,Z2646,Z3861⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4913,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5478,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z2082 u100 100),Z7440,(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z2874⟩,⟨⟨(R u76 Z479 76),Z5044,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u28 Z1291 28),Z5758,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u36 Z2253 36),Z7723,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3353⟩,⟨⟨Z689,(R Z5190 u124 124),Z689,Z689⟩,⟨(R u65 Z1692 65),Z6859,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2489,Z3663⟩,⟨⟨Z948,Z5369,Z948,Z948⟩,⟨Z1905,Z7075,Z1905,Z1905⟩,Z2665,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4274,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z982,Z5392,Z982,Z982⟩,⟨(R Z1972 u110 110),Z7195,(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z2696⟩,⟨⟨(R u71 Z329 71),Z4948,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1146 7),Z5537,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2177,Z7482,Z2177,Z2177⟩,(R u128 Z2921 128)⟩,⟨⟨(R u76 Z573 76),Z5079,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1393 u89 89),Z5790,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7808,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3445⟩,⟨⟨(R u71 Z740 71),Z5231,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1764 u66 66) u100 100),Z6893,(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,Z2570,Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4554,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1012,Z5412,Z1012,Z1012⟩,⟨(R u71 Z2007 71),Z7267,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2764⟩,⟨⟨(R u71 Z362 71),Z4974,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u32 Z1193 32),Z5711,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2217,Z7623,Z2217,Z2217⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨Z599,(R Z5100 u124 124),Z599,Z599⟩,⟨Z1487,Z5828,Z1487,Z1487⟩,⟨(R u63 Z2413 63),Z7832,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3524⟩,⟨⟨(R u76 Z797 76),(R Z5296 u124 124),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u36 Z1824 36),Z6941,(R u36 Z1824 36),(R u36 Z1824 36)⟩,Z2620,Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4695,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1064,Z5464,Z1064,Z1064⟩,⟨(R u36 Z2049 36),Z7373,(R u36 Z2049 36),(R u36 Z2049 36)⟩,(R u63 Z2842 63)⟩,⟨⟨(R u65 Z424 65),(R Z5019 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1229 u96 96),Z5739,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2237,Z7700,Z2237,Z2237⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R Z647 u69 69),Z5165,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R (R Z1604 u96 96) u127 127),Z6713,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,(R Z2452 u127 127),Z3613⟩,⟨⟨Z908,Z5330,Z908,Z908⟩,⟨(R u36 Z1842 36),Z7017,(R u36 Z1842 36),(R u36 Z1842 36)⟩,Z2651,Z3868⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4921,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1105,Z5484,Z1105,Z1105⟩,⟨(R u121 Z2112 121),Z7458,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z2878⟩,⟨⟨Z493,(R Z5049 u124 124),Z493,Z493⟩,⟨(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),Z5763,(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122)⟩,⟨Z2269,Z7729,Z2269,Z2269⟩,Z3373⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5199,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u65 Z1700 65),Z6865,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u128 Z2499 128),Z3672⟩,⟨⟨(R Z964 u81 81),Z5374,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R Z1920 u69 69),Z7111,(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R u36 Z2669 36),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4294,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u28 Z987 28),Z5397,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R (R Z1976 u110 110) u118 118),Z7200,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R (R Z2716 u100 100) u124 124)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4955,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z1161 71),Z5546,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2188 u110 110) u122 122),Z7488,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,(R Z2927 u118 118)⟩,⟨⟨(R u76 Z579 76),Z5083,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5796,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z7813,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3469⟩,⟨⟨(R u71 Z748 71),Z5261,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1802,Z6897,Z1802,Z1802⟩,(R (R Z2585 u54 54) u58 58),Z3787⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4571,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1020 u92 92),Z5423,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u71 Z2016 71),Z7274,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨(R u71 Z366 71),Z5005,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1198,(R Z5715 u124 124),Z1198,Z1198⟩,⟨Z2222,Z7635,Z2222,Z2222⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z621,Z5138,Z621,Z621⟩,⟨(R (R Z1499 u89 89) u125 125),Z5838,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨Z2423,Z7838,Z2423,Z2423⟩,Z3534⟩,⟨⟨(R u1 Z814 1),(R Z5310 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1828 36),Z6978,(R u36 Z1828 36),(R u36 Z1828 36)⟩,Z2635,Z3833⟩⟩,⟨⟨⟨Z267,(R Z4714 u124 124),Z267,Z267⟩,⟨(R (R Z1074 u69 69) u81 81),Z5468,(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨Z2070,Z7418,Z2070,Z2070⟩,Z2854⟩,⟨⟨Z440,Z5031,Z440,Z440⟩,⟨(R Z1233 u96 96),(R Z5745 u124 124),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2241,Z7704,Z2241,Z2241⟩,(R u128 (R (R (R Z3315 u96 96) u124 124) u127 127) 128)⟩,⟨⟨Z652,Z5172,Z652,Z652⟩,⟨(R u32 Z1614 32),Z6821,(R u32 Z1614 32),(R u32 Z1614 32)⟩,Z2461,Z3619⟩,⟨⟨(R (R Z915 u66 66) u81 81),Z5336,(R (R Z915 u66 66) u81 81),(R (R Z915 u66 66) u81 81)⟩,⟨Z1893,Z7029,Z1893,Z1893⟩,Z2657,Z3882⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4929,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5490,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u121 Z2121 121),Z7463,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z2897⟩,⟨⟨(R Z518 u12 12),Z5057,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u28 Z1346 28),Z5768,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R (R Z2289 u100 100) u124 124),Z7778,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3385⟩,⟨⟨(R u7 Z710 7),Z5203,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1706,Z6876,Z1706,Z1706⟩,(R u57 Z2509 57),Z3713⟩,⟨⟨Z970,Z5378,Z970,Z970⟩,⟨Z1924,Z7121,Z1924,Z1924⟩,(R u36 Z2676 36),(R Z4113 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z4299,(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,⟨Z997,(R Z5401 u124 124),Z997,Z997⟩,⟨(R u7 Z1986 7),Z7240,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2735⟩,⟨⟨(R u7 Z338 7),Z4959,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1169 71),(R Z5564 u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2196,Z7535,Z2196,Z2196⟩,(R u57 Z2946 57)⟩,⟨⟨(R u76 Z587 76),Z5091,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5808,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z7824,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3500⟩,⟨⟨Z758,Z5271,Z758,Z758⟩,⟨(R Z1815 u100 100),Z6906,(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2602,Z3805⟩⟩,⟨⟨⟨Z141,Z4603,Z141,Z141⟩,⟨Z1025,(R Z5429 u124 124),Z1025,Z1025⟩,⟨(R u71 Z2022 71),Z7286,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u63 Z2827 63)⟩,⟨⟨(R u71 Z370 71),Z5009,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1205,(R Z5723 u124 124),Z1205,Z1205⟩,⟨Z2226,Z7656,Z2226,Z2226⟩,(R u57 Z3034 57)⟩,⟨⟨Z629,Z5148,Z629,Z629⟩,⟨(R u63 (R u32 Z1560 32) 63),(R Z5850 u124 124),(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨Z2432,Z7846,Z2432,Z2432⟩,Z3566⟩,⟨⟨Z875,Z5318,Z875,Z875⟩,⟨(R u36 Z1832 36),Z6985,(R u36 Z1832 36),(R u36 Z1832 36)⟩,Z2642,Z3854⟩⟩,⟨⟨⟨Z287,Z4905,Z287,Z287⟩,⟨Z1079,Z5474,Z1079,Z1079⟩,⟨(R Z2077 u100 100),Z7435,(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z2863⟩,⟨⟨Z472,Z5036,Z472,Z472⟩,⟨(R u57 Z1248 57),Z5753,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2245,Z7713,Z2245,Z2245⟩,Z3326⟩,⟨⟨Z663,(R Z5181 u124 124),Z663,Z663⟩,⟨(R u1 Z1663 1),Z6854,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2485,Z3647⟩,⟨⟨Z940,Z5365,Z940,Z940⟩,⟨Z1899,Z7061,Z1899,Z1899⟩,Z2661,Z3886⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4937,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1129,Z5495,Z1129,Z1129⟩,⟨(R u121 Z2128 121),Z7469,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z2903 u64 64)⟩,⟨⟨(R u76 Z523 76),Z5066,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1384,Z5776,Z1384,Z1384⟩,⟨(R Z2321 u61 61),Z7791,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3422⟩,⟨⟨(R u7 Z719 7),Z5212,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u36 Z1726 36),Z6884,(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R u121 Z2535 121),Z3735⟩,⟨⟨Z974,Z5383,Z974,Z974⟩,⟨Z1937,Z7127,Z1937,Z1937⟩,(R u36 Z2680 36),Z4171⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4246 u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u28 Z979 28),(R Z5388 u124 124),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1957,Z7166,Z1957,Z1957⟩,(R u36 Z2685 36)⟩,⟨⟨(R u71 Z322 71),Z4945,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1141 7),(R Z5504 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2164,Z7479,Z2164,Z2164⟩,(R u128 Z2912 128)⟩,⟨⟨Z535,Z5074,Z535,Z535⟩,⟨(R (R Z1389 u89 89) u92 92),Z5783,(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7799,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3430⟩,⟨⟨(R u71 Z733 71),Z5226,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1760 u66 66) u100 100),Z6889,(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,(R u121 Z2550 121),Z3776⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4362 u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1006,Z5408,Z1006,Z1006⟩,⟨(R u7 Z1995 7),Z7247,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2757⟩,⟨⟨(R u7 Z343 7),(R Z4964 u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1177,(R Z5584 u124 124),Z1177,Z1177⟩,⟨Z2213,Z7586,Z2213,Z2213⟩,(R u121 Z2961 121)⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5096,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5818,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2402,Z7829,Z2402,Z2402⟩,Z3519⟩,⟨⟨(R u76 Z785 76),Z5285,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u36 Z1821 36),Z6925,(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R (R Z2612 u118 118) u122 122),Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4666 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1051,Z5458,Z1051,Z1051⟩,⟨(R u36 Z2041 36),Z7336,(R u36 Z2041 36),(R u36 Z2041 36)⟩,Z2838⟩,⟨⟨(R u65 Z415 65),Z5016,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1221,(R Z5730 u124 124),Z1221,Z1221⟩,⟨Z2234,Z7682,Z2234,Z2234⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨Z641,Z5153,Z641,Z641⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5864 u124 124),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,Z2449,Z3593⟩,⟨⟨Z901,Z5323,Z901,Z901⟩,⟨(R u36 Z1837 36),Z7008,(R u36 Z1837 36),(R u36 Z1837 36)⟩,Z2647,Z3862⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4914,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5479 u124 124),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2083,Z7441,Z2083,Z2083⟩,(R Z2875 u127 127)⟩,⟨⟨(R u76 Z482 76),(R Z5045 u124 124),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u28 Z1302 28),(R Z5759 u124 124),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2254,Z7726,Z2254,Z2254⟩,Z3355⟩,⟨⟨(R Z699 u94 94),Z5193,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1694 65),Z6861,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u128 Z2490 128),Z3665⟩,⟨⟨Z950,Z5370,Z950,Z950⟩,⟨Z1911,Z7077,Z1911,Z1911⟩,Z2666,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4278,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z983,Z5393,Z983,Z983⟩,⟨(R Z1973 u118 118),Z7197,(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z2699⟩,⟨⟨(R u71 Z330 71),Z4949,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1148 7),Z5538,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2183 u110 110) u122 122),Z7484,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,(R u128 Z2922 128)⟩,⟨⟨(R u76 Z574 76),Z5080,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5791,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R Z2347 u125 125),Z7810,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3446⟩,⟨⟨(R u71 Z742 71),(R Z5233 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1765,Z6894,Z1765,Z1765⟩,(R (R Z2581 u54 54) u58 58),Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4562,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1015,(R Z5413 u124 124),Z1015,Z1015⟩,⟨(R u71 Z2010 71),Z7268,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨(R u71 Z363 71),(R Z4977 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1194,Z5712,Z1194,Z1194⟩,⟨Z2219,Z7627,Z2219,Z2219⟩,(R u57 Z3020 57)⟩,⟨⟨Z609,Z5105,Z609,Z609⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),(R Z5830 u124 124),(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,⟨(R u63 Z2415 63),Z7834,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3525⟩,⟨⟨Z799,(R Z5301 u124 124),Z799,Z799⟩,⟨(R u36 Z1825 36),Z6944,(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2623,Z3828⟩⟩,⟨⟨⟨Z247,Z4699,Z247,Z247⟩,⟨(R (R Z1070 u69 69) u81 81),Z5465,(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨Z2054,Z7377,Z2054,Z2054⟩,(R u63 Z2843 63)⟩,⟨⟨(R u65 Z428 65),(R Z5027 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1230 u96 96),(R Z5741 u124 124),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2238,Z7701,Z2238,Z2238⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R Z649 u69 69),Z5167,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R Z1605 u127 127),Z6789,(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R Z2453 u127 127),Z3614⟩,⟨⟨(R (R Z911 u66 66) u81 81),Z5333,(R (R Z911 u66 66) u81 81),(R (R Z911 u66 66) u81 81)⟩,⟨Z1871,Z7018,Z1871,Z1871⟩,Z2652,Z3875⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4922,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1108,(R Z5486 u124 124),Z1108,Z1108⟩,⟨(R u121 Z2115 121),Z7459,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z2884⟩,⟨⟨(R Z514 u12 12),Z5051,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R (R Z1339 u89 89) u94 94) u122 122),Z5764,(R (R (R Z1339 u89 89) u94 94) u122 122),(R (R (R Z1339 u89 89) u94 94) u122 122)⟩,⟨(R u76 Z2272 76),Z7730,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3375⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5200,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u65 Z1701 65),Z6867,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u128 Z2500 128),Z3677⟩,⟨⟨(R Z966 u81 81),Z5375,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R Z1921 u69 69),Z7117,(R Z1921 u69 69),(R Z1921 u69 69)⟩,Z2671,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4295,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u28 Z988 28),Z5398,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1977,Z7201,Z1977,Z1977⟩,(R (R Z2717 u100 100) u124 124)⟩,⟨⟨Z334,Z4956,Z334,Z334⟩,⟨(R u71 Z1163 71),Z5548,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2189,Z7508,Z2189,Z2189⟩,(R u57 Z2939 57)⟩,⟨⟨(R u76 Z581 76),Z5084,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u32 (R u28 Z1405 28) 32),Z5797,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z7817,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3470⟩,⟨⟨(R u71 Z749 71),(R Z5266 u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1805,Z6898,Z1805,Z1805⟩,(R (R Z2586 u54 54) u58 58),Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4581 u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1021 u92 92),Z5424,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u71 Z2018 71),Z7277,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R Z2771 u125 125)⟩,⟨⟨(R u71 Z367 71),Z5006,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u32 Z1200 32),Z5717,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2223,Z7636,Z2223,Z2223⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z625,Z5141,Z625,Z625⟩,⟨Z1553,(R Z5841 u124 124),Z1553,Z1553⟩,⟨Z2428,Z7843,Z2428,Z2428⟩,Z3545⟩,⟨⟨(R u1 Z817 1),Z5313,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1829 36),Z6981,(R u36 Z1829 36),(R u36 Z1829 36)⟩,Z2637,Z3835⟩⟩,⟨⟨⟨Z268,(R Z4722 u124 124),Z268,Z268⟩,⟨(R (R Z1075 u69 69) u81 81),Z5469,(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,⟨Z2071,Z7419,Z2071,Z2071⟩,Z2855⟩,⟨⟨(R u76 Z467 76),Z5032,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1234 u96 96),Z5747,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2242,Z7705,Z2242,Z2242⟩,Z3318⟩,⟨⟨Z653,(R Z5176 u124 124),Z653,Z653⟩,⟨(R u32 (R u28 Z1623 28) 32),Z6832,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,Z2463,Z3620⟩,⟨⟨(R Z916 u66 66),(R Z5338 u124 124),(R Z916 u66 66),(R Z916 u66 66)⟩,⟨Z1894,Z7030,Z1894,Z1894⟩,Z2658,Z3883⟩⟩,⟨⟨⟨(R u7 Z312 7),Z4931,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5491,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 Z2123 121),Z7464,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨Z519,Z5059,Z519,Z519⟩,⟨(R u28 Z1347 28),Z5770,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2295,Z7779,Z2295,Z2295⟩,Z3386⟩,⟨⟨(R u7 Z713 7),Z5204,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1712,Z6878,Z1712,Z1712⟩,(R u57 Z2512 57),Z3716⟩,⟨⟨Z971,Z5379,Z971,Z971⟩,⟨Z1925,Z7123,Z1925,Z1925⟩,Z2677,(R Z4114 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4306 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z999,Z5403,Z999,Z999⟩,⟨(R u7 Z1987 7),Z7241,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨(R u7 Z339 7),Z4960,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1171 71),(R Z5570 u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2198,Z7538,Z2198,Z2198⟩,(R u57 Z2947 57)⟩,⟨⟨(R u76 Z590 76),Z5092,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u28 (R Z1418 u12 12) 28),(R Z5809 u124 124),(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z7825,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3501⟩,⟨⟨(R u32 Z768 32),Z5272,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R Z1816 u100 100),Z6909,(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R (R Z2607 u118 118) u122 122),Z3806⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4614 u124 124),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1032,Z5454,Z1032,Z1032⟩,⟨(R u71 Z2023 71),Z7289,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u63 Z2830 63)⟩,⟨⟨Z386,(R Z5010 u124 124),Z386,Z386⟩,⟨Z1209,Z5725,Z1209,Z1209⟩,⟨Z2228,Z7659,Z2228,Z2228⟩,(R u121 Z3058 121)⟩,⟨⟨Z631,Z5149,Z631,Z631⟩,⟨(R u63 Z1566 63),Z5854,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2434,Z7849,Z2434,Z2434⟩,Z3568⟩,⟨⟨Z877,Z5319,Z877,Z877⟩,⟨(R u36 Z1833 36),Z6987,(R u36 Z1833 36),(R u36 Z1833 36)⟩,Z2643,Z3858⟩⟩,⟨⟨⟨Z288,Z4906,Z288,Z288⟩,⟨Z1082,Z5475,Z1082,Z1082⟩,⟨(R Z2078 u100 100),Z7436,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z2864⟩,⟨⟨Z473,Z5038,Z473,Z473⟩,⟨(R u57 Z1254 57),Z5754,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u36 Z2247 36),Z7714,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3335⟩,⟨⟨Z679,Z5184,Z679,Z679⟩,⟨(R u1 Z1666 1),Z6856,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u128 Z2486 128),Z3649⟩,⟨⟨Z941,Z5366,Z941,Z941⟩,⟨Z1900,Z7063,Z1900,Z1900⟩,Z2662,Z3911⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4941,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1132 7),Z5496,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2131,Z7470,Z2131,Z2131⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨(R u76 Z525 76),Z5068,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1385,(R Z5777 u124 124),Z1385,Z1385⟩,⟨Z2332,Z7792,Z2332,Z2332⟩,Z3424⟩,⟨⟨(R u7 Z720 7),Z5215,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1743,Z6885,Z1743,Z1743⟩,(R u121 Z2538 121),Z3756⟩,⟨⟨(R u28 Z975 28),Z5384,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u46 Z1942 46),Z7144,(R u46 Z1942 46),(R u46 Z1942 46)⟩,Z2681,Z4179⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35969 ok35969)
