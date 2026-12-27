import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s39357 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195149) (lf 90117) (lf 90117)) (node (lf 6509830173) (lf 1080989262411497479) (lf 6509830173) (lf 6509830173)) (node (lf 46734412128261) (lf 8486511196778003169364) (lf 46734412128261) (lf 46734412128261)) (lf 12913153249393488019486)) (node (node (lf 112711552868493) (lf 3506491) (lf 112711552868493) (lf 112711552868493)) (node (lf 8486322024707295297670) (lf 8633886968994110799916) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388921925) (lf 792710508083281932) (lf 44535388921925) (lf 44535388921925)) (lf 57731139264549)) (node (node (lf 14161240211) (lf 3228009) (lf 14161240211) (lf 14161240211)) (node (lf 11745452199) (lf 8486457135990288580660) (lf 11745452199) (lf 11745452199)) (node (lf 15101206673) (lf 118754235842568) (lf 15101206673) (lf 15101206673)) (lf 15906480301)) (node (node (lf 85232590831888008332066826) (lf 981883680853491723) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1107989974220161190) (lf 8855419040162426601526) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9076798002144061472918) (lf 7453250302382673575962) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 7986798647))) (node (node (node (lf 1335431) (lf 3326231) (lf 1335431) (lf 1335431)) (node (lf 6644097059) (lf 8855211860285916020764) (lf 6644097059) (lf 6644097059)) (node (lf 15369543813) (lf 9150593984532266614870) (lf 15369543813) (lf 15369543813)) (lf 8265145767599913156766)) (node (node (lf 647179) (lf 3260743) (lf 647179) (lf 647179)) (node (lf 90068884532266470469812234) (lf 8855355984270085161004) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 130306155323533) (lf 1103503964429336596) (lf 130306155323533) (lf 130306155323533)) (lf 57731273482311)) (node (node (lf 117110136283283) (lf 3506547) (lf 117110136283283) (lf 117110136283283)) (node (lf 16174686381) (lf 9150566944242804670516) (lf 16174686381) (lf 16174686381)) (node (lf 14295916691) (lf 7010438364923710062604) (lf 14295916691) (lf 14295916691)) (lf 1080992568866095278)) (node (node (lf 981886983952629915) (lf 963870384875814966) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1414162721943142426) (lf 9150666024534118629430) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101272277) (lf 7231979450987862016036) (lf 15101272277) (lf 15101272277)) (lf 1153058410315284696))) (node (node (node (lf 10000375941) (lf 3195173) (lf 10000375941) (lf 10000375941)) (node (lf 10773132750418740527108) (lf 8264979100320919928860) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15503843527) (lf 9150666044325327929434) (lf 15503843527) (lf 15503843527)) (lf 123709890961617)) (node (node (lf 927837191354318982) (lf 3391829) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 26941055131685) (lf 9150638997438796218412) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448523) (lf 1103496269726875696) (lf 14027448523) (lf 14027448523)) (lf 135805189808295)) (node (node (lf 10256777044239291965446) (lf 3539325) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12550856883) (lf 7527109351664846848054) (lf 12550856883) (lf 12550856883)) (node (lf 119311307415701) (lf 7231979437793722482700) (lf 119311307415701) (lf 119311307415701)) (lf 974947)) (node (node (lf 121506840682645) (lf 1008922873824018516) (lf 121506840682645) (lf 121506840682645)) (node (lf 105015911309471) (lf 8486511182484352008250) (lf 105015911309471) (lf 105015911309471)) (node (lf 121510733439179) (lf 8191264189316566958122) (lf 121510733439179) (lf 121510733439179)) (lf 2105567))) (node (node (node (lf 1188959098322862084) (lf 3457325) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 125906229502117) (lf 8486529180390187106332) (lf 125906229502117) (lf 125906229502117)) (node (lf 58829979639883) (lf 9150639029324633423974) (lf 58829979639883) (lf 58829979639883)) (lf 6913024067)) (node (node (lf 936845490254913676) (lf 3318163) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 792728653582860428) (lf 8486340042399976734772) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12396716465226540220432) (lf 909804095508938760) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 15906726091)) (node (node (lf 10738647188) (lf 981879282806915083) (lf 10738647188) (lf 10738647188)) (node (lf 4228309043) (lf 8265096208204882935862) (lf 4228309043) (lf 4228309043)) (node (lf 103366625961301253300994070) (lf 7453178242589612261398) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 1728691)) (node (node (lf 4228112407) (lf 1008926169741606923) (lf 4228112407) (lf 4228112407)) (node (lf 5033746499) (lf 8486511192379956658252) (lf 5033746499) (lf 5033746499)) (lf 15101305037) (lf 3195139)))) (node (node (node (node (lf 155659) (lf 3211535) (lf 155659) (lf 155659)) (node (lf 15100813471) (lf 1117018059967332363) (lf 15100813471) (lf 15100813471)) (node (lf 11953940565911115702276) (lf 8486529211176512684116) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 15101321435)) (node (node (lf 112711552966797) (lf 3309887) (lf 112711552966797) (lf 112711552966797)) (node (lf 11812520100) (lf 7822239236948668891180) (lf 11812520100) (lf 11812520100)) (node (lf 1495239061920104516) (lf 1103496267310956556) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 13134604253569890156580)) (node (node (lf 46732801122323) (lf 3441003) (lf 46732801122323) (lf 46732801122323)) (node (lf 1433767) (lf 8043744285419708792884) (lf 1433767) (lf 1433767)) (node (lf 1728595) (lf 6051198665889813790732) (lf 1728595) (lf 1728595)) (lf 16175161551)) (node (node (lf 87421711769747) (lf 1026919677798285319) (lf 87421711769747) (lf 87421711769747)) (node (lf 9076653868811560468630) (lf 8634085132875273601078) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426882133) (lf 8191264180520473935898) (lf 66526426882133) (lf 66526426882133)) (lf 16712130775))) (node (node (node (lf 1597603) (lf 3277083) (lf 1597603) (lf 1597603)) (node (lf 15235063971) (lf 7822230220953321111580) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172895966150788) (lf 9150611998930776129622) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 53332689952801)) (node (node (lf 647215) (lf 3244363) (lf 647215) (lf 647215)) (node (lf 102815948431523) (lf 8486457131592242069548) (lf 102815948431523) (lf 102815948431523)) (node (lf 8117504253868195217548) (lf 1103490771094913056) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 56631493189671)) (node (node (lf 12147925125) (lf 3424633) (lf 12147925125) (lf 12147925125)) (node (lf 1466419) (lf 8855446060660679245876) (lf 1466419) (lf 1466419)) (node (lf 14698569923) (lf 7453178237092054122508) (lf 14698569923) (lf 14698569923)) (lf 202317723664432)) (node (node (lf 18143888236565) (lf 1035927976698888203) (lf 18143888236565) (lf 18143888236565)) (node (lf 102816351084699) (lf 8265096210403906191418) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843417) (lf 7453367402570055188518) (lf 1843417) (lf 1843417)) (lf 140754200461528))) (node (node (node (lf 13221666949) (lf 3211559) (lf 13221666949) (lf 13221666949)) (node (lf 12148056227) (lf 9150503880653881835548) (lf 12148056227) (lf 12148056227)) (node (lf 14027382981) (lf 9150612004428334268512) (lf 14027382981) (lf 14027382981)) (lf 123709622460577)) (node (node (lf 5435957261) (lf 3539285) (lf 5435957261) (lf 5435957261)) (node (lf 1351106279510458404) (lf 7822239241346715402292) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 13893198023) (lf 134703462809670) (lf 13893198023) (lf 13893198023)) (lf 66528037642343)) (node (node (lf 14429642899) (lf 819740903148535836) (lf 14429642899) (lf 14429642899)) (node (lf 12550824083) (lf 8633913996089433210934) (lf 12550824083) (lf 12550824083)) (node (lf 9002984002601856041108) (lf 909804097522712588) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 811059)) (node (node (lf 990879889489084564) (lf 1053958870097805396) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12819292335) (lf 8634103149472806371386) (lf 12819292335) (lf 12819292335)) (node (lf 122610245001371) (lf 7969903271426765963326) (lf 122610245001371) (lf 122610245001371)) (lf 2023615))) (node (node (node (lf 221195) (lf 3309873) (lf 221195) (lf 221195)) (node (lf 1368103) (lf 8855473069064303984668) (lf 1368103) (lf 1368103)) (node (lf 120410416455883) (lf 134700912082952) (lf 120410416455883) (lf 120410416455883)) (lf 15504023779)) (node (node (lf 3422724115) (lf 3490145) (lf 3422724115) (lf 3422724115)) (node (lf 1062946280693858444) (lf 7822338320538517733428) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 123709085573325) (lf 765696601867108360) (lf 123709085573325) (lf 123709085573325)) (lf 15772246187)) (node (node (lf 14496825494) (lf 1053936877918584843) (lf 14496825494) (lf 14496825494)) (node (lf 3691307031) (lf 8855392018564662329398) (lf 3691307031) (lf 3691307031)) (node (lf 122610110881943) (lf 7231871356900223533078) (lf 122610110881943) (lf 122610110881943)) (lf 958565)) (node (node (lf 10805829783) (lf 1117012563415990362) (lf 10805829783) (lf 10805829783)) (node (lf 14161584323) (lf 9150611993433217990732) (lf 14161584323) (lf 14161584323)) (lf 14832738461) (lf 3293443)))) (node (node (node (node (lf 548883) (lf 3326223) (lf 548883) (lf 548883)) (node (lf 15100813457) (lf 1117019159478976519) (lf 15100813457) (lf 15100813457)) (node (lf 117111747289283) (lf 8855473099850629562452) (lf 117111747289283) (lf 117111747289283)) (lf 15101321375)) (node (node (lf 918828892453732493) (lf 3522881) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1400875) (lf 8486322023603420708908) (lf 1400875) (lf 1400875)) (node (lf 114912724082885) (lf 1103469879568367636) (lf 114912724082885) (lf 114912724082885)) (lf 125909316706469)) (node (node (lf 10182836931262867980292) (lf 3285391) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 7583703087) (lf 8634040095779488186420) (lf 7583703087) (lf 7583703087)) (node (lf 6107619411) (lf 7010429357724455305228) (lf 6107619411) (lf 6107619411)) (lf 16175128751)) (node (node (lf 120407060603027) (lf 1053941277911760948) (lf 120407060603027) (lf 120407060603027)) (node (lf 991285) (lf 8634103147273783115830) (lf 991285) (lf 991285)) (node (lf 14564384981) (lf 7674755349754201849888) (lf 14564384981) (lf 14564384981)) (lf 2023607))) (node (node (node (lf 1409359877) (lf 3391773) (lf 1409359877) (lf 1409359877)) (node (lf 12013887651) (lf 8633886960198017777692) (lf 12013887651) (lf 12013887651)) (node (lf 12027736546106338197510) (lf 9150666042126304673878) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1585320401457250336)) (node (node (lf 1433745) (lf 3440973) (lf 1433745) (lf 1433745)) (node (lf 129205167055019) (lf 9150548925446248644652) (lf 129205167055019) (lf 129205167055019)) (node (lf 8707854109071898083468) (lf 1103503965234642976) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 108203214755541699262988326)) (node (node (lf 117108525670533) (lf 3187075) (lf 117108525670533) (lf 117108525670533)) (node (lf 3959873587) (lf 8855464075059188760628) (lf 3959873587) (lf 3959873587)) (node (lf 48933972369477) (lf 7674566187574735667212) (lf 48933972369477) (lf 48933972369477)) (lf 17248952497)) (node (node (lf 1279039888305635348) (lf 1116992771199516683) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 102816283967642) (lf 8855392020763685584954) (lf 102816283967642) (lf 102816283967642)) (node (lf 52232909840411) (lf 8191264187117543702566) (lf 52232909840411) (lf 52232909840411)) (lf 2105565))) (node (node (node (lf 188423) (lf 3326247) (lf 188423) (lf 188423)) (node (lf 125906229436579) (lf 8486457122796149047324) (lf 125906229436579) (lf 125906229436579)) (node (lf 118761216065732) (lf 9150639026026098540640) (lf 118761216065732) (lf 118761216065732)) (lf 9445746397716005191840)) (node (node (lf 5436088337) (lf 3490135) (lf 5436088337) (lf 5436088337)) (node (lf 97318390292645) (lf 8412535051706494795828) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695943) (lf 1103503968455868496) (lf 1695943) (lf 1695943)) (lf 1621361844068098150)) (node (node (lf 100615985488019) (lf 1026906483658555403) (lf 100615985488019) (lf 100615985488019)) (node (lf 3557072917) (lf 7896125297933001785398) (lf 3557072917) (lf 3557072917)) (node (lf 52232775721043) (lf 7453178241490100633620) (lf 52232775721043) (lf 52232775721043)) (lf 2007267)) (node (node (lf 1302559) (lf 1117009264881107028) (lf 1302559) (lf 1302559)) (node (lf 516129) (lf 9150639005135377612858) (lf 516129) (lf 516129)) (lf 999920078253801626) (lf 2105593))) (node (node (node (lf 42334217805837) (lf 3473717) (lf 42334217805837) (lf 42334217805837)) (node (lf 10847144912192639614982) (lf 9150666010240467468316) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 129207314800843) (lf 134704133701640) (lf 129207314800843) (lf 129207314800843)) (lf 15772475619)) (node (node (lf 10134659219) (lf 3424613) (lf 10134659219) (lf 10134659219)) (node (lf 4228259887) (lf 8486421107193269551156) (lf 4228259887) (lf 4228259887)) (node (lf 132506252353743) (lf 909817289648668680) (lf 132506252353743) (lf 132506252353743)) (lf 15906726117)) (node (node (lf 50029859676187) (lf 819754091852234763) (lf 50029859676187) (lf 50029859676187)) (node (lf 105015642841255) (lf 8412679167994082541622) (lf 105015642841255) (lf 105015642841255)) (node (lf 135804653068487) (lf 747680008495218710) (lf 135804653068487) (lf 135804653068487)) (lf 2007269)) (node (node (lf 12819095707) (lf 1035951066443415563) (lf 12819095707) (lf 12819095707)) (node (lf 15235342531) (lf 9150639015030982262860) (lf 15235342531) (lf 15235342531)) (lf 53332690034767) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3162391) (lf 1204357) (lf 1204357)) (node (lf 2885984291) (lf 1117021358502264839) (lf 2885984291) (lf 2885984291)) (node (lf 15369609413) (lf 9150566962934502342742) (lf 15369609413) (lf 15369609413)) (lf 14967070927)) (node (node (lf 385041) (lf 3195205) (lf 385041) (lf 385041)) (node (lf 58827831877675) (lf 9150422824656682041388) (lf 58827831877675) (lf 58827831877675)) (node (lf 112713566560397) (lf 1103489670777962516) (lf 112713566560397) (lf 112713566560397)) (lf 1099004218327990436)) (node (node (lf 12147925139) (lf 3539313) (lf 12147925139) (lf 12147925139)) (node (lf 11879702701) (lf 8412697181293080428596) (lf 11879702701) (lf 11879702701)) (node (lf 102157552558725185994768402) (lf 7674512144379207122956) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 1925327)) (node (node (lf 120409073901723) (lf 1116991672695062580) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638576050203) (lf 8855473083357955145782) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101272279) (lf 7453232293481722200100) (lf 15101272279) (lf 15101272279)) (lf 2039929))) (node (node (node (lf 4630618117) (lf 3522845) (lf 4630618117) (lf 4630618117)) (node (lf 55528357404707) (lf 8486322014807327686684) (lf 55528357404707) (lf 55528357404707)) (node (lf 13893165251) (lf 9150612001129799385178) (lf 13893165251) (lf 13893165251)) (lf 123710025179345)) (node (node (lf 1695879) (lf 3244369) (lf 1695879) (lf 1695879)) (node (lf 1053944579064430763) (lf 9150593961442522431532) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 6376005711) (lf 909820591069544490) (lf 6376005711) (lf 6376005711)) (lf 127008828350631)) (node (node (lf 1237015) (lf 3416479) (lf 1237015) (lf 1237015)) (node (lf 12282405043) (lf 9150620987438333214772) (lf 12282405043) (lf 12282405043)) (node (lf 12544308436063486623764) (lf 7453250294686092181516) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 1153054011597390000)) (node (node (lf 88521223397525) (lf 1035940071326973963) (lf 88521223397525) (lf 88521223397525)) (node (lf 4228341807) (lf 9150548933142830039098) (lf 4228341807) (lf 4228341807)) (node (lf 1558297154224209946) (lf 7453340383171314171946) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 140753864851676))) (node (node (node (lf 1368199) (lf 3260715) (lf 1368199) (lf 1368199)) (node (lf 12148056197) (lf 8412679153700431380508) (lf 12148056197) (lf 12148056197)) (node (lf 14497218758) (lf 9150621013826612281444) (lf 14497218758) (lf 14497218758)) (lf 1859683)) (node (node (lf 14026940557) (lf 3473755) (lf 14026940557) (lf 14026940557)) (node (lf 130303739125901) (lf 9150404814656219037748) (lf 130303739125901) (lf 130303739125901)) (node (lf 62128917192783) (lf 134705073422430) (lf 62128917192783) (lf 62128917192783)) (lf 199018786078794)) (node (node (lf 10805764245) (lf 810742494416699403) (lf 10805764245) (lf 10805764245)) (node (lf 134152566751380) (lf 8633995060882726027318) (lf 134152566751380) (lf 134152566751380)) (node (lf 52232641470535) (lf 7453223277486374420500) (lf 52232641470535) (lf 52232641470535)) (lf 2023635)) (node (node (lf 6375612447) (lf 1053959967663112203) (lf 6375612447) (lf 6375612447)) (node (lf 1597507) (lf 9150539935839179931724) (lf 1597507) (lf 1597507)) (lf 14832853205) (lf 17249018081))) (node (node (node (lf 86321394720901) (lf 3227961) (lf 86321394720901) (lf 86321394720901)) (node (lf 15503515811) (lf 7896017206044386557996) (lf 15503515811) (lf 15503515811)) (node (lf 1053962173398221003) (lf 666609718516678668) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 15772442787)) (node (node (lf 10403111059) (lf 3359079) (lf 10403111059) (lf 10403111059)) (node (lf 11879702699) (lf 7896161325630509187124) (lf 11879702699) (lf 11879702699)) (node (lf 132506252353741) (lf 909834881834975240) (lf 132506252353741) (lf 132506252353741)) (lf 16175177933)) (node (node (lf 32437673615379) (lf 954862082686615563) (lf 32437673615379) (lf 32437673615379)) (node (lf 135802505322663) (lf 9150548930943806783542) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798002144061571270) (lf 7453205266386399789082) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 8121147495)) (node (node (lf 14966841503) (lf 1117015861950873696) (lf 14966841503) (lf 14966841503)) (node (lf 1613893) (lf 8855401042256591503444) (lf 1613893) (lf 1613893)) (lf 52232909938767) (lf 3260681))))) (node (node (node (node (node (lf 155653) (lf 3244301) (lf 155653) (lf 155653)) (node (lf 10625756950164884652048) (lf 1080989262411497483) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 55531042021381) (lf 8634085149367948017748) (lf 55531042021381) (lf 55531042021381)) (lf 12913148743045081579550)) (node (node (lf 95118293049477) (lf 3522875) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879637157) (lf 8855247897879028072492) (lf 11879637157) (lf 11879637157)) (node (lf 44535388921869) (lf 1103478675124649996) (lf 44535388921869) (lf 44535388921869)) (lf 57731139018789)) (node (node (lf 7748434236364146507923) (lf 3309929) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819226795) (lf 8634031088580233429044) (lf 12819226795) (lf 12819226795)) (node (lf 16174948497) (lf 5534689831825006821388) (lf 16174948497) (lf 16174948497)) (lf 8855504637150434525356)) (node (node (lf 85232590957989897477251082) (lf 1008905279020367879) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1107989974220161174) (lf 9150566945342316298294) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9076798001593970114710) (lf 7453340374375221149722) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 7986667575))) (node (node (node (lf 1597575) (lf 3162395) (lf 1597575) (lf 1597575)) (node (lf 11208532131) (lf 9150359765465805717532) (lf 11208532131) (lf 11208532131)) (node (lf 125908377247941) (lf 8486529212276024311894) (lf 125908377247941) (lf 125908377247941)) (lf 1843297)) (node (node (lf 385031) (lf 3293511) (lf 385031) (lf 385031)) (node (lf 90068884532267569981440010) (lf 9150503889449974857772) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121509793800333) (lf 1103492969447112726) (lf 121509793800333) (lf 121509793800333)) (lf 65427989127239)) (node (node (lf 10537312389) (lf 3539315) (lf 10537312389) (lf 10537312389)) (node (lf 132503030833297) (lf 8412724202890844700724) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698602707) (lf 7453160222693544607756) (lf 14698602707) (lf 14698602707)) (lf 1974385)) (node (node (lf 981886983818403986) (lf 1008906381149601846) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 105015911276715) (lf 8633995063081749282874) (lf 105015911276715) (lf 105015911276715)) (node (lf 16711885013) (lf 7453340379872779288612) (lf 16711885013) (lf 16711885013)) (lf 140754200477940))) (node (node (node (lf 11074117765) (lf 3227941) (lf 11074117765) (lf 11074117765)) (node (lf 10773348923200854310916) (lf 8412553052910864777244) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15503909063) (lf 8486529217773582450784) (lf 15503909063) (lf 15503909063)) (lf 123709890961569)) (node (node (lf 1187857) (lf 3424597) (lf 1187857) (lf 1187857)) (node (lf 26941055131661) (lf 9150666019036560490540) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448519) (lf 909831586185822270) (lf 14027448519) (lf 14027448519)) (lf 1108012517094375590)) (node (node (lf 84023517546408279781031942) (lf 3383707) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12282388643) (lf 7822257256844736544822) (lf 12282388643) (lf 12282388643)) (node (lf 121510330671253) (lf 7453340366678639755276) (lf 121510330671253) (lf 121510330671253)) (lf 974931)) (node (node (lf 121506840682637) (lf 1008922871206674443) (lf 121506840682637) (lf 121506840682637)) (node (lf 12819325111) (lf 8634085135074296856634) (lf 12819325111) (lf 12819325111)) (node (lf 121510733373595) (lf 909820590197129258) (lf 121510733373595) (lf 121510733373595)) (lf 2105535))) (node (node (node (lf 145136138895364) (lf 3506477) (lf 145136138895364) (lf 145136138895364)) (node (lf 125905692565637) (lf 8634103132980131954716) (lf 125905692565637) (lf 125905692565637)) (node (lf 99739700883462732043010058) (lf 9150666050922397696102) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 6913024035)) (node (node (lf 1204243) (lf 3375457) (lf 1204243) (lf 1204243)) (node (lf 1062946280693907620) (lf 8633913994989921583156) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12396716473473078771728) (lf 909808493555515400) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 15906726059)) (node (node (lf 118757994446996) (lf 1008900880973791243) (lf 118757994446996) (lf 118757994446996)) (node (lf 4228309031) (lf 8412670160794827784246) (lf 4228309031) (lf 4228309031)) (node (lf 103367511432038939215151126) (lf 6125039690877872898070) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1108019663920054450)) (node (node (lf 6375596055) (lf 1035947767908483083) (lf 6375596055) (lf 6375596055)) (node (lf 97322144410151951708749891) (lf 9150593979034708475980) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 15101304989) (lf 3227907)))) (node (node (node (node (lf 286731) (lf 3244303) (lf 286731) (lf 286731)) (node (lf 10805813393) (lf 1053968765702455398) (lf 10805813393) (lf 10805813393)) (node (lf 13758931139) (lf 8855464092651374805076) (lf 13758931139) (lf 13758931139)) (lf 123710025162959)) (node (node (lf 774704907479523460) (lf 3350935) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1360036) (lf 7896026213243641315372) (lf 1360036) (lf 1360036)) (node (lf 1495239061920104460) (lf 1103500665357533196) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 13134604255219358924836)) (node (node (lf 46731190509573) (lf 3457387) (lf 46731190509573) (lf 46731190509573)) (node (lf 1564847) (lf 8265105214304626065460) (lf 1564847) (lf 1564847)) (node (lf 5839167571) (lf 6124985642184786214924) (lf 5839167571) (lf 5839167571)) (lf 16175161519)) (node (node (lf 102815008792731) (lf 1026919680147488820) (lf 102815008792731) (lf 102815008792731)) (node (lf 450613) (lf 8855446061760190873654) (lf 450613) (lf 450613)) (node (lf 66526963769431) (lf 7453232291282698944544) (lf 66526963769431) (lf 66526963769431)) (lf 16712130743))) (node (node (node (lf 873787397950718084) (lf 3293467) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11476983971) (lf 8264952078723155656732) (lf 11476983971) (lf 11476983971)) (node (lf 1630279) (lf 8855473100950141190230) (lf 1630279) (lf 1630279)) (lf 53332287299617)) (node (node (lf 81605370723245044590002182) (lf 3342667) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 129204227498147) (lf 8634031084182186917932) (lf 129204227498147) (lf 129204227498147)) (node (lf 8707800064226900869260) (lf 1103492970118201376) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 65427854647335)) (node (node (lf 14295408773) (lf 3449251) (lf 14295408773) (lf 14295408773)) (node (lf 3691421747) (lf 9150593965840568942644) (lf 3691421747) (lf 3691421747)) (node (lf 14698569875) (lf 6051252709085342334988) (lf 14698569875) (lf 14698569875)) (lf 202317723467824)) (node (node (lf 18143888236557) (lf 1053942377423388726) (lf 18143888236557) (lf 18143888236557)) (node (lf 104466155454634) (lf 8412670162993851039802) (lf 104466155454634) (lf 104466155454634)) (node (lf 16711950553) (lf 7453376409769309945894) (lf 16711950553) (lf 16711950553)) (lf 3113076))) (node (node (node (lf 13221798021) (lf 3227943) (lf 13221798021) (lf 13221798021)) (node (lf 15369281699) (lf 7896161312436369653788) (lf 15369281699) (lf 15369281699)) (node (lf 14564253893) (lf 8634112177562782056544) (lf 14564253893) (lf 14564253893)) (lf 141302345375905)) (node (node (lf 2214731785) (lf 3359063) (lf 2214731785) (lf 2214731785)) (node (lf 1351106279510458380) (lf 7896026217641687826484) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14966972619) (lf 1103496271471706186) (lf 14966972619) (lf 14966972619)) (lf 66528037642341)) (node (node (lf 12282224791) (lf 1008892087498440732) (lf 12282224791) (lf 12282224791)) (node (lf 1482805) (lf 8855274924974350483510) (lf 1482805) (lf 1482805)) (node (lf 9003002017000365523092) (lf 972854492306014220) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 679987)) (node (node (lf 990879889489084556) (lf 1053958868151468043) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12819292319) (lf 8855464078357723643962) (lf 12819292319) (lf 12819292319)) (node (lf 120410684874907) (lf 909831585313407038) (lf 120410684874907) (lf 120410684874907)) (lf 16577716415))) (node (node (node (lf 352267) (lf 3277107) (lf 352267) (lf 352267)) (node (lf 56628540203047) (lf 9150620974244193681436) (lf 56628540203047) (lf 56628540203047)) (node (lf 120410282221763) (lf 134701985955848) (lf 120410282221763) (lf 120410282221763)) (lf 15772459235)) (node (node (lf 5570207763) (lf 3514795) (lf 5570207763) (lf 5570207763)) (node (lf 1433647) (lf 7896125296833490157620) (lf 1433647) (lf 1433647)) (node (lf 132505178595533) (lf 909811792090447880) (lf 132505178595533) (lf 132505178595533)) (lf 129207851638955)) (node (node (lf 14496825492) (lf 1080958476085461003) (lf 14496825492) (lf 14496825492)) (node (lf 34638307680295) (lf 9150539923744552026166) (lf 34638307680295) (lf 34638307680295)) (node (lf 119311441649815) (lf 7305658333195195957270) (lf 119311441649815) (lf 119311441649815)) (lf 958549)) (node (node (lf 12819112095) (lf 1026943869403299936) (lf 12819112095) (lf 12819112095)) (node (lf 15235326147) (lf 8634112166567665778764) (lf 15235326147) (lf 15235326147)) (lf 8265136760400524181660) (lf 3318163)))) (node (node (node (node (lf 548899) (lf 3178773) (lf 548899) (lf 548899)) (node (lf 1008894837821505680) (lf 1117019160485757030) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 125907840311491) (lf 9150621005030519259220) (lf 125907840311491) (lf 125907840311491)) (lf 122610245099727)) (node (node (lf 918828892453707908) (lf 3547567) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 32438747504683) (lf 8633895976193365557292) (lf 32438747504683) (lf 32438747504683)) (node (lf 121510062301387) (lf 1103473178103300116) (lf 121510062301387) (lf 121510062301387)) (lf 130307497435301)) (node (node (lf 10182981046450943836164) (lf 3408241) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3288702993) (lf 8855401024664405458996) (lf 3288702993) (lf 3288702993)) (node (lf 5839151171) (lf 7231790286609372577804) (lf 5839151171) (lf 5839151171)) (lf 1974479)) (node (node (lf 120409073885339) (lf 1053941275965161483) (lf 120409073885339) (lf 120409073885339)) (node (lf 171531867439156) (lf 8855464076158700388406) (lf 171531867439156) (lf 171531867439156)) (node (lf 136903762043093) (lf 7969903254934091546656) (lf 136903762043093) (lf 136903762043093)) (lf 16577781975))) (node (node (node (lf 2483101701) (lf 3440925) (lf 2483101701) (lf 2483101701)) (node (lf 15235113123) (lf 9150395794262824747036) (lf 15235113123) (lf 15235113123)) (node (lf 12027736550504384708614) (lf 9150593986731289870426) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1585320401054597152)) (node (node (lf 1695889) (lf 3457357) (lf 1695889) (lf 1695889)) (node (lf 129205167022243) (lf 9150566939844758159404) (lf 129205167022243) (lf 129205167022243)) (node (lf 1695823) (lf 134700912672800) (lf 1695823) (lf 1695823)) (lf 13208400238163494748198)) (node (node (lf 117110136348821) (lf 3219847) (lf 117110136348821) (lf 117110136348821)) (node (lf 3691405347) (lf 9150611980239078457396) (lf 3691405347) (lf 3691405347)) (node (lf 46734814781461) (lf 7453223273088327909388) (lf 46734814781461) (lf 46734814781461)) (lf 16174948529)) (node (node (lf 1279039888305635340) (lf 1035930175722176523) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 855786745484361882) (lf 9150539925943575281722) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 50033349713947) (lf 909818391173873702) (lf 50033349713947) (lf 50033349713947)) (lf 2007277))) (node (node (node (lf 319495) (lf 3162411) (lf 319495) (lf 319495)) (node (lf 12148121765) (lf 8634031075386093895708) (lf 12148121765) (lf 12148121765)) (node (lf 118761216065732) (lf 9150666047623862812768) (lf 118761216065732) (lf 118761216065732)) (lf 9445746397716005126304)) (node (node (lf 5436219409) (lf 3359067) (lf 5436219409) (lf 5436219409)) (node (lf 97318390292621) (lf 8486322028001467220020) (lf 97318390292621) (lf 97318390292621)) (node (lf 1827023) (lf 134704133898320) (lf 1827023) (lf 1827023)) (lf 1621361844068098148)) (node (node (lf 118208171532435) (lf 1035913683047514123) (lf 118208171532435) (lf 118208171532435)) (node (lf 11363716796102272647188) (lf 8265060179407863906358) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 52232775721031) (lf 7453205263087864905748) (lf 52232775721031) (lf 52232775721031)) (lf 2007251)) (node (node (lf 2214846491) (lf 1117009263874179083) (lf 2214846491) (lf 2214846491)) (node (lf 4228259873) (lf 9150666026733141884986) (lf 4228259873) (lf 4228259873)) (lf 990912328639266970) (lf 2105585))) (node (node (node (lf 80999653353768227677749252) (lf 3506485) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 10847144912193109417990) (lf 6715425585324827770924) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 129207314768067) (lf 134704670638088) (lf 129207314768067) (lf 129207314768067)) (lf 15504007363)) (node (node (lf 10403094675) (lf 3457381) (lf 10403094675) (lf 10403094675)) (node (lf 3154468903) (lf 8633995059783214399540) (lf 3154468903) (lf 3154468903)) (node (lf 15101206733) (lf 909818389160312840) (lf 15101206733) (lf 15101206733)) (lf 15906726093)) (node (node (lf 32437539397651) (lf 837768495797583924) (lf 32437539397651) (lf 32437539397651)) (node (lf 105015642841239) (lf 8486466144289054965814) (lf 105015642841239) (lf 105015642841239)) (node (lf 122609976533143) (lf 7453250300183650320406) (lf 122609976533143) (lf 122609976533143)) (lf 2007253)) (node (node (lf 14966579355) (lf 1053965465221333003) (lf 14966579355) (lf 14966579355)) (node (lf 14161633475) (lf 9150666036628746534988) (lf 14161633475) (lf 14161633475)) (lf 53332690034719) (lf 3178761)))) (node (node (node (node (lf 1335429) (lf 3227927) (lf 1335429) (lf 1335429)) (node (lf 3422855203) (lf 1117021359509012586) (lf 3422855203) (lf 3422855203)) (node (lf 13758931077) (lf 8412724221582542372950) (lf 13758931077) (lf 13758931077)) (lf 14967070879)) (node (node (lf 647185) (lf 3162439) (lf 647185) (lf 647185)) (node (lf 90067113590792198824411146) (lf 8412634126500250615852) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121509793849485) (lf 1103490770289606676) (lf 121509793849485) (lf 121509793849485)) (lf 9003074083391570215076)) (node (node (lf 14295408787) (lf 3359091) (lf 14295408787) (lf 14295408787)) (node (lf 132503030849709) (lf 8486484157588052852788) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430150867) (lf 7969660049559096819724) (lf 14430150867) (lf 14430150867)) (lf 1925295)) (node (node (lf 120409073868947) (lf 1116991671687872523) (lf 120409073868947) (lf 120409073868947)) (node (lf 32439015923739) (lf 9150620988537844842550) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711885015) (lf 7453250307880231714852) (lf 16711885015) (lf 16711885015)) (lf 8121147481))) (node (node (node (lf 2483200005) (lf 3211553) (lf 2483200005) (lf 2483200005)) (node (lf 55528894275619) (lf 8633895967397272535068) (lf 55528894275619) (lf 55528894275619)) (node (lf 14430036163) (lf 8855473103149164445786) (lf 14430036163) (lf 14430036163)) (lf 123710025179297)) (node (node (lf 1433759) (lf 3342673) (lf 1433759) (lf 1433759)) (node (lf 1053944578930204834) (lf 8486529189186280128556) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 5302214727) (lf 1103492970789290026) (lf 5302214727) (lf 5302214727)) (lf 16577781959)) (node (node (lf 10256632915856606773254) (lf 3441021) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12550840499) (lf 8855491096656953032756) (lf 12550840499) (lf 12550840499)) (node (lf 12544308434414017740820) (lf 7969759128750899150860) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 974965)) (node (node (lf 88521223397517) (lf 1053954470104891403) (lf 88521223397517) (lf 88521223397517)) (node (lf 4228341791) (lf 8634058113476532584506) (lf 4228341791) (lf 4228341791)) (node (lf 1558295504352788506) (lf 7453367404769078444074) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 2105591))) (node (node (node (lf 1630343) (lf 3309867) (lf 1630343) (lf 1630343)) (node (lf 15369412773) (lf 8486466129995403804700) (lf 15369412773) (lf 15369412773)) (node (lf 14497218756) (lf 9150639028225121796196) (lf 14497218756) (lf 14497218756)) (lf 6913040483)) (node (node (lf 11879587985) (lf 3490139) (lf 11879587985) (lf 11879587985)) (node (lf 97318390243469) (lf 7822257255745224917044) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192781) (lf 666609712007053320) (lf 62128917192781) (lf 62128917192781)) (lf 199018786078762)) (node (node (lf 14563860629) (lf 918828891043889196) (lf 14563860629) (lf 14563860629)) (node (lf 1098977826827436180) (lf 9150503894947532996662) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 65427317907527) (lf 7453232284685629177876) (lf 65427317907527) (lf 65427317907527)) (lf 2023603)) (node (node (lf 2080595991) (lf 1117010363385823239) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 8265105227498765598796) (lf 4765294659) (lf 4765294659)) (lf 14832853197) (lf 17248952545))) (node (node (node (lf 112709673787525) (lf 3359035) (lf 112709673787525) (lf 112709673787525)) (node (lf 12282355879) (lf 8264952087519248678956) (lf 12282355879) (lf 12282355879)) (node (lf 1053962173263995074) (lf 1103463281961631756) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 8634112179769926238370)) (node (node (lf 12013723795) (lf 3408231) (lf 12013723795) (lf 12013723795)) (node (lf 11879702695) (lf 8043735278220454035508) (lf 11879702695) (lf 11879702695)) (node (lf 123709085556881) (lf 936859778536783880) (lf 123709085556881) (lf 123709085556881)) (lf 16175177901)) (node (node (lf 50031738740763) (lf 963869285364187188) (lf 50031738740763) (lf 50031738740763)) (node (lf 135802505322647) (lf 8412697182392592056374) (lf 135802505322647) (lf 135802505322647)) (node (lf 8191327264458147414166) (lf 7453223280784909303834) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 8121147479)) (node (node (lf 8191210140627843104918) (lf 1035953265466703879) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 46734412128323) (lf 9150548947436481200212) (lf 46734412128323) (lf 46734412128323)) (lf 52232909938719) (lf 3293449))))) (node (node (node (node (node (lf 286725) (lf 3293453) (lf 286725) (lf 286725)) (node (lf 10805829789) (lf 1117018059967332359) (lf 10805829789) (lf 10805829789)) (node (lf 11953868503918561476612) (lf 8855446078252865290324) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 123710025195735)) (node (node (lf 112710479093893) (lf 3211583) (lf 112710479093893) (lf 112710479093893)) (node (lf 11812520100) (lf 9150395803058917769260) (lf 11812520100) (lf 11812520100)) (node (lf 42336231399437) (lf 1103486371706159116) (lf 42336231399437) (lf 42336231399437)) (lf 13134604255219359170628)) (node (node (lf 1220629) (lf 3359083) (lf 1220629) (lf 1220629)) (node (lf 1433771) (lf 8855392017465150701620) (lf 1433771) (lf 1433771)) (node (lf 132506252353681) (lf 5682263784414951669772) (lf 132506252353681) (lf 132506252353681)) (lf 16175161575)) (node (node (lf 85232590957988797898440714) (lf 1008905281637974068) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1107986125593821334) (lf 8412724203990356328502) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1777753) (lf 7453367395972985421850) (lf 1777753) (lf 1777753)) (lf 2040055))) (node (node (node (lf 1335443) (lf 3195163) (lf 1335443) (lf 1335443)) (node (lf 11476967587) (lf 6715425576528734748700) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289221) (lf 8634103164865969160278) (lf 117111747289221) (lf 117111747289221)) (lf 53332690018385)) (node (node (lf 385055) (lf 3342663) (lf 385055) (lf 385055)) (node (lf 102816082665643) (lf 7896161321232462676012) (lf 102816082665643) (lf 102816082665643)) (node (lf 130305886822541) (lf 1103492969715548186) (lf 130305886822541) (lf 130305886822541)) (lf 65427989127207)) (node (node (lf 12147990677) (lf 3252619) (lf 12147990677) (lf 12147990677)) (node (lf 16174686353) (lf 8486511179185817124916) (lf 16174686353) (lf 16174686353)) (node (lf 14430134467) (lf 7010456379322219577356) (lf 14430134467) (lf 14430134467)) (lf 62129454063665)) (node (node (lf 981886983952621714) (lf 1026920779659116598) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 105015911276699) (lf 8855355991966666555450) (lf 105015911276699) (lf 105015911276699)) (node (lf 1777877) (lf 7453250308979743342630) (lf 1777877) (lf 1777877)) (lf 1153058410315284696))) (node (node (node (lf 13221601413) (lf 3309861) (lf 13221601413) (lf 13221601413)) (node (lf 10773348927598900822020) (lf 8633913981795782049820) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 127008023044291) (lf 8634103170363527299168) (lf 127008023044291) (lf 127008023044291)) (lf 123709890896033)) (node (node (lf 1140957193) (lf 3473749) (lf 1140957193) (lf 1140957193)) (node (lf 24741897609229) (lf 6863008549512073887796) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966989007) (lf 1103492972131467326) (lf 14966989007) (lf 14966989007)) (lf 62129454243941)) (node (node (lf 10671546515) (lf 126452897726475) (lf 10671546515) (lf 10671546515)) (node (lf 12282388627) (lf 8264979114614571089974) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834406084) (lf 7674701295563557027852) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 974899)) (node (node (lf 121506572181645) (lf 1026937272333533268) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819325103) (lf 9150593969139103825978) (lf 12819325103) (lf 12819325103)) (node (lf 122610245066955) (lf 972870984980430890) (lf 122610245066955) (lf 122610245066955)) (lf 17248805055))) (node (node (node (lf 145136608681990) (lf 3522861) (lf 145136608681990) (lf 145136608681990)) (node (lf 125906229436549) (lf 8855464061865049227292) (lf 125906229436549) (lf 125906229436549)) (node (lf 99740291179273090748661770) (lf 9150666053121420951658) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7181459523)) (node (node (lf 1543675923) (lf 3408225) (lf 1543675923) (lf 1543675923)) (node (lf 1062946280693907596) (lf 8855274923874838855732) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12396716473473078755344) (lf 747680004065902600) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 15772442827)) (node (node (lf 118757994446996) (lf 1026915279751708683) (lf 118757994446996) (lf 118757994446996)) (node (lf 4228309015) (lf 8486457137089800208438) (lf 4228309015) (lf 4228309015)) (node (lf 103367511405016791359471638) (lf 7453205264187376533526) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 2007157)) (node (node (lf 6375858207) (lf 1053962166686400523) (lf 6375858207) (lf 6375858207)) (node (lf 13356277955) (lf 8486529206778466173004) (lf 13356277955) (lf 13356277955)) (lf 14832804045) (lf 3252619)))) (node (node (node (node (lf 548875) (lf 3260687) (lf 548875) (lf 548875)) (node (lf 15100813469) (lf 1053968763756265483) (lf 15100813469) (lf 15100813469)) (node (lf 14295802051) (lf 9150611997831264501844) (lf 14295802051) (lf 14295802051)) (lf 15101321431)) (node (node (lf 918820095555379332) (lf 3408193) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1441958) (lf 8264961094718503436332) (lf 1441958) (lf 1441958)) (node (lf 1495237412451287052) (lf 1103503963892465676) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 130307497681093)) (node (node (lf 46732801187861) (lf 3506539) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450033) (lf 8412679166894570913844) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 6272559594774731063308) (lf 6107603027) (lf 6107603027)) (lf 1974503)) (node (node (lf 120407194837147) (lf 1026919677798285323) (lf 120407194837147) (lf 120407194837147)) (node (lf 8120623157) (lf 9150593966940080570422) (lf 8120623157) (lf 8120623157)) (node (lf 66526963769429) (lf 7453250305681208459296) (lf 66526963769429) (lf 66526963769429)) (lf 2023655))) (node (node (node (lf 1089541) (lf 3326235) (lf 1089541) (lf 1089541)) (node (lf 12013854883) (lf 8412526031313100505116) (lf 12013854883) (lf 12013854883)) (node (lf 56630151012419) (lf 9150621006130030886998) (lf 56630151012419) (lf 56630151012419)) (lf 1585320401457315920)) (node (node (lf 1187975) (lf 3375437) (lf 1187975) (lf 1187975)) (node (lf 129205167038635) (lf 9150539918246993887276) (lf 129205167038635) (lf 129205167038635)) (node (lf 8707854109071898132620) (lf 1103496268653133856) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 13208400238713586335814)) (node (node (lf 14295670933) (lf 3473785) (lf 14295670933) (lf 14295670933)) (node (lf 3959857203) (lf 8486529193584326639668) (lf 3959857203) (lf 3959857203)) (node (lf 8043744303020015894674) (lf 7231844329804901122060) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1657386792259289136)) (node (node (lf 15944730714125) (lf 1116992771199516679) (lf 15944730714125) (lf 15944730714125)) (node (lf 104466155454618) (lf 8486457139288823463994) (lf 104466155454618) (lf 104466155454618)) (node (lf 2040025) (lf 7674755353052736733222) (lf 2040025) (lf 2040025)) (lf 2105589))) (node (node (node (lf 1105927) (lf 3260711) (lf 1105927) (lf 1105927)) (node (lf 99517413499043) (lf 8265096193911231774748) (lf 99517413499043) (lf 99517413499043)) (node (lf 14564335815) (lf 8855473106447699329120) (lf 14564335815) (lf 14564335815)) (lf 9445746397716005191888)) (node (node (lf 3288473609) (lf 3408215) (lf 3288473609) (lf 3288473609)) (node (lf 1351104630041640972) (lf 8043600170231632674868) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1695947) (lf 1103503968053215306) (lf 1695947) (lf 1695947)) (lf 1621357445551800420)) (node (node (lf 14429708439) (lf 1026906483658555399) (lf 14429708439) (lf 14429708439)) (node (lf 3557187621) (lf 9150422830154240180278) (lf 3557187621) (lf 3557187621)) (node (lf 9003002018649834291348) (lf 6124994653782087483412) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 13651122103079349665842)) (node (node (lf 990878240020267148) (lf 1080980466318344203) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 860289795624386718) (lf 9150611983537613340730) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 999920078253867210) (lf 936859780147445834) (lf 999920078253867210) (lf 999920078253867210)) (lf 1827007))) (node (node (node (lf 614411) (lf 3375413) (lf 614411) (lf 614411)) (node (lf 10846928735012479320070) (lf 8855491083462813499420) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 129206375243971) (lf 134703462531080) (lf 129206375243971) (lf 129206375243971)) (lf 15369789635)) (node (node (lf 1812127763) (lf 3375461) (lf 1812127763) (lf 1812127763)) (node (lf 3288719403) (lf 8265060178308352278580) (lf 3288719403) (lf 3288719403)) (node (lf 15101206735) (lf 909815090625380360) (lf 15101206735) (lf 15101206735)) (lf 1062978719843958954)) (node (node (lf 1269787) (lf 1116987274648551468) (lf 1269787) (lf 1269787)) (node (lf 34638307581975) (lf 8043744286519220420662) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976631447) (lf 7453232285785140805654) (lf 122609976631447) (lf 122609976631447)) (lf 958517)) (node (node (lf 14966595743) (lf 1026943867054456843) (lf 14966595743) (lf 14966595743)) (node (lf 13624729795) (lf 8855473095452583051340) (lf 13624729795) (lf 13624729795)) (lf 1826911) (lf 3326211)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195157) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 1117019159478976523) (lf 1335331) (lf 1335331)) (node (lf 125908377182403) (lf 9150639019429028773972) (lf 125908377182403) (lf 125908377182403)) (lf 14967070935)) (node (node (lf 139275) (lf 3457347) (lf 139275) (lf 139275)) (node (lf 32438613270563) (lf 8855256905078282829868) (lf 32438613270563) (lf 32438613270563)) (node (lf 130306155323595) (lf 1103478675661520916) (lf 130306155323595) (lf 130306155323595)) (lf 1099008066820260036)) (node (node (lf 10182981059645083369476) (lf 3457393) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 7583703085) (lf 9150548929844295155764) (lf 7583703085) (lf 7583703085)) (node (lf 5839151123) (lf 7305577262904345001996) (lf 5839151123) (lf 5839151123)) (lf 1974447)) (node (node (lf 102815008776339) (lf 1080962874132037643) (lf 102815008776339) (lf 102815008776339)) (node (lf 1531963) (lf 9150611981338590085174) (lf 1531963) (lf 1531963)) (node (lf 14564384981) (lf 8191264183819008819232) (lf 14564384981) (lf 14564384981)) (lf 16577781943))) (node (node (node (lf 4630585349) (lf 3473693) (lf 4630585349) (lf 4630585349)) (node (lf 8338730055520019054755) (lf 7822239228152575868956) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027736550504854511622) (lf 8486529214475047567450) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 123710025212113)) (node (node (lf 1302663) (lf 3490125) (lf 1302663) (lf 1302663)) (node (lf 837765199746654370) (lf 8412724198492798189612) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 5436465227) (lf 909818392046288934) (lf 5436465227) (lf 5436465227)) (lf 15504007367)) (node (node (lf 117110136283269) (lf 3375485) (lf 117110136283269) (lf 117110136283269)) (node (lf 3959840803) (lf 8634112153373526245428) (lf 3959840803) (lf 3959840803)) (node (lf 48933972254741) (lf 7969732107153134878732) (lf 48933972254741) (lf 48933972254741)) (lf 132507057660081)) (node (node (lf 1279038238836817932) (lf 1116994971229945914) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1564735) (lf 8412679170193105797178) (lf 1564735) (lf 1564735)) (node (lf 1558297154224275530) (lf 999890383721447462) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 2007261))) (node (node (node (lf 581639) (lf 3195179) (lf 581639) (lf 581639)) (node (lf 11611185285) (lf 9150539909450900865052) (lf 11611185285) (lf 11611185285)) (node (lf 13960265924) (lf 8634112179761805312100) (lf 13960265924) (lf 13960265924)) (lf 9445746397715736690848)) (node (node (lf 10805715085) (lf 3391835) (lf 10805715085) (lf 10805715085)) (node (lf 95119232770189) (lf 8633895980591412068404) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 1103503968992739416) (lf 1712209) (lf 1712209)) (lf 1925227)) (node (node (lf 118209782145171) (lf 1053928083772227612) (lf 118209782145171) (lf 118209782145171)) (node (lf 99517816152213) (lf 8412634131997808754742) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232775720983) (lf 7674566191972782178324) (lf 52232775720983) (lf 52232775720983)) (lf 2007219)) (node (node (lf 2214846487) (lf 1008923973335646294) (lf 2214846487) (lf 2214846487)) (node (lf 401441) (lf 7896161338824648720460) (lf 401441) (lf 401441)) (lf 999919527894007962) (lf 2105569))) (node (node (node (lf 81000833945388945089052676) (lf 3522869) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 88859811120685952352403462) (lf 7527082324569524437036) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 981897982156300482) (lf 134705073340424) (lf 981897982156300482) (lf 981897982156300482)) (lf 15504007331)) (node (node (lf 12013707411) (lf 3506533) (lf 12013707411) (lf 12013707411)) (node (lf 4228243499) (lf 8855355988668131672116) (lf 4228243499) (lf 4228243499)) (node (lf 16174948557) (lf 909820588183601160) (lf 16174948557) (lf 16174948557)) (lf 15906726061)) (node (node (lf 50029725442067) (lf 918833285130780683) (lf 50029725442067) (lf 50029725442067)) (node (lf 100617327796375) (lf 8634040096878999814198) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804653068439) (lf 7453340372176197894166) (lf 135804653068439) (lf 135804653068439)) (lf 2007221)) (node (node (lf 12819095703) (lf 1080987064931844192) (lf 12819095703) (lf 12819095703)) (node (lf 15235375299) (lf 8412679184486756958292) (lf 15235375299) (lf 15235375299)) (lf 53332690001999) (lf 3211529)))) (node (node (node (node (lf 1597573) (lf 3277079) (lf 1597573) (lf 1597573)) (node (lf 2886000675) (lf 1117024658043895920) (lf 2886000675) (lf 2886000675)) (node (lf 15369674949) (lf 8486511197877514797142) (lf 15369674949) (lf 15369674949)) (lf 14967038159)) (node (node (lf 253963) (lf 3211591) (lf 253963) (lf 253963)) (node (lf 90068884478223274941366282) (lf 8486421102795223040044) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724033677) (lf 1103492969312894996) (lf 114912724033677) (lf 114912724033677)) (lf 1099008066820014244)) (node (node (lf 99516339626131) (lf 3424627) (lf 99516339626131) (lf 99516339626131)) (node (lf 16174686383) (lf 8634058110177997701172) (lf 16174686383) (lf 16174686383)) (node (lf 14698586323) (lf 8191020978444014092300) (lf 14698586323) (lf 14698586323)) (lf 1892559)) (node (node (lf 837756402579759250) (lf 954863182198259719) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1414164371814629418) (lf 8855491097756464660534) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1777879) (lf 7969759141945038684196) (lf 1777879) (lf 1777879)) (lf 8121032793))) (node (node (node (lf 4630683653) (lf 3244321) (lf 4630683653) (lf 4630683653)) (node (lf 55528894341157) (lf 8855256896282189807644) (lf 55528894341157) (lf 55528894341157)) (node (lf 15503777987) (lf 9150621008329054142554) (lf 15503777987) (lf 15503777987)) (lf 141302345490641)) (node (node (lf 1695903) (lf 3342675) (lf 1695903) (lf 1695903)) (node (lf 1053944579064422562) (lf 9150611975841031946284) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 6375989323) (lf 1103490772168654896) (lf 6375989323) (lf 6375989323)) (lf 16577781927)) (node (node (lf 10256777031044682629126) (lf 3473789) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12148170915) (lf 9150639001836842729524) (lf 12148170915) (lf 12148170915)) (node (lf 12544308436063486509076) (lf 7453277316283856453644) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 958563)) (node (node (lf 86322065875085) (lf 1080976068271767563) (lf 86322065875085) (lf 86322065875085)) (node (lf 11732412989545260630046) (lf 9150566947541339553850) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 12765570287405265141786) (lf 7453376411968333201450) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 17249001695))) (node (node (node (lf 1188959098322862084) (lf 3375405) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15369281669) (lf 9150548916650155622428) (lf 15369281669) (lf 15369281669)) (node (lf 1663051) (lf 9150666049822886068324) (lf 1663051) (lf 1663051)) (lf 7181475939)) (node (node (lf 14027071633) (lf 3162463) (lf 14027071633) (lf 14027071633)) (node (lf 130304007577741) (lf 8264979113515059462196) (lf 130304007577741) (lf 130304007577741)) (node (lf 62128917192721) (lf 720652908340805640) (lf 62128917192721) (lf 62128917192721)) (lf 199018785882154)) (node (node (lf 14563942551) (lf 918828887084204043) (lf 14563942551) (lf 14563942551)) (node (lf 134152566636692) (lf 7896161326730020814902) (lf 134152566636692) (lf 134152566636692)) (node (lf 52232641372183) (lf 7453250299084138692628) (lf 52232641372183) (lf 52232641372183)) (lf 1859795)) (node (node (lf 4228112411) (lf 1117010364392734806) (lf 4228112411) (lf 4228112411)) (node (lf 5033730115) (lf 8486466156383682871372) (lf 5033730115) (lf 5033730115)) (lf 14832853149) (lf 3162371))) (node (node (node (lf 95118293082253) (lf 3391803) (lf 95118293082253) (lf 95118293082253)) (node (lf 15503581351) (lf 8412526040109193527340) (lf 15503581351) (lf 15503581351)) (node (lf 1053962173398212802) (lf 1103464381473275916) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 1876069)) (node (node (lf 14161207443) (lf 3457383) (lf 14161207443) (lf 14161207443)) (node (lf 12819243183) (lf 8265096207105371308084) (lf 12819243183) (lf 12819243183)) (node (lf 132505178579089) (lf 972888576092618760) (lf 132505178579089) (lf 132505178579089)) (lf 15906676941)) (node (node (lf 50031738707987) (lf 963869282075574283) (lf 50031738707987) (lf 50031738707987)) (node (lf 135801968320663) (lf 8486484158687564480566) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571222) (lf 7453232287984164061210) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 8121147447)) (node (node (lf 1318945) (lf 1035953265466703883) (lf 1318945) (lf 1318945)) (node (lf 55531042021443) (lf 9150566961834990714964) (lf 55531042021443) (lf 55531042021443)) (lf 105784551419033653416149022) (lf 3326217))))) (node (node (node (node (node (lf 548869) (lf 3162383) (lf 548869) (lf 548869)) (node (lf 123705863954589) (lf 1117018060974129252) (lf 123705863954589) (lf 123705863954589)) (node (lf 11953940561512599404548) (lf 9150593983432754987092) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 123710025195727)) (node (node (lf 112711552835717) (lf 3277119) (lf 112711552835717) (lf 112711552835717)) (node (lf 11812520100) (lf 7527091331768779194412) (lf 11812520100) (lf 11812520100)) (node (lf 44535388872717) (lf 1103492968776024076) (lf 44535388872717) (lf 44535388872717)) (lf 13134604255219359170596)) (node (node (lf 46731190509587) (lf 3391851) (lf 46731190509587) (lf 46731190509587)) (node (lf 12819226791) (lf 9150539922645040398388) (lf 12819226791) (lf 12819226791)) (node (lf 8855446076609906966672) (lf 5903624713299868942348) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 1974507)) (node (node (lf 85232590957989897410068490) (lf 1008905279020367883) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1107989974220062870) (lf 8486511180285328752694) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 53332287348821) (lf 7674755346455666966554) (lf 53332287348821) (lf 53332287348821)) (lf 16712130791))) (node (node (node (lf 1597587) (lf 3244315) (lf 1597587) (lf 1597587)) (node (lf 12013838499) (lf 7527082315773431414812) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311429) (lf 8855464093750886432854) (lf 125907840311429) (lf 125907840311429)) (lf 53332690018337)) (node (node (lf 647199) (lf 3162443) (lf 647199) (lf 647199)) (node (lf 129204361732267) (lf 8265096202707324796972) (lf 129204361732267) (lf 129204361732267)) (node (lf 8707854109071898132676) (lf 792721503199559712) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 57731273252903)) (node (node (lf 14295474325) (lf 3408249) (lf 14295474325) (lf 14295474325)) (node (lf 1080961229026328720) (lf 8634085131775761973300) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14430134419) (lf 7231817308207136849932) (lf 14430134419) (lf 14430134419)) (lf 202317723664464)) (node (node (lf 1286173) (lf 1035927978913873974) (lf 1286173) (lf 1286173)) (node (lf 105015911211163) (lf 9150503897146556252218) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711950553) (lf 7453340380972290916390) (lf 16711950553) (lf 16711950553)) (lf 136905708437720))) (node (node (node (lf 11074183301) (lf 3162407) (lf 11074183301) (lf 11074183301)) (node (lf 11611185315) (lf 8855274910680699322396) (lf 11611185315) (lf 11611185315)) (node (lf 8486466157489704943750) (lf 8855464099248444571744) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 141302345441489)) (node (node (lf 2214731789) (lf 3490133) (lf 2214731789) (lf 2214731789)) (node (lf 26941055082509) (lf 7527091336166825705524) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712335) (lf 1103496271203270726) (lf 1712335) (lf 1712335)) (lf 66527500755045)) (node (node (lf 12282159251) (lf 810733703893778460) (lf 12282159251) (lf 12282159251)) (node (lf 12550824099) (lf 8412553067204515938358) (lf 12550824099) (lf 12550824099)) (node (lf 9003002018649834406036) (lf 7453376395475658784780) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 811091)) (node (node (lf 720662262378037388) (lf 1035944469373550603) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12819325087) (lf 8486529196882861523002) (lf 12819325087) (lf 12819325087)) (node (lf 122610245066907) (lf 7674755366246876266558) (lf 122610245066907) (lf 122610245066907)) (lf 2023647))) (node (node (node (lf 106507) (lf 3178801) (lf 106507) (lf 106507)) (node (lf 8412526040113556504708) (lf 9150611967044938924060) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99740291233317385788735498) (lf 134700106678280) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 7181459491)) (node (node (lf 1812111379) (lf 3440993) (lf 1812111379) (lf 1812111379)) (node (lf 1062944631225090188) (lf 9150422829054728552500) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027448525) (lf 909809593067159560) (lf 14027448525) (lf 14027448525)) (lf 15772442795)) (node (node (lf 14496743572) (lf 1035922479140667403) (lf 14496743572) (lf 14496743572)) (node (lf 7986470967) (lf 8634031089679745056822) (lf 7986470967) (lf 7986470967)) (node (lf 122610110881991) (lf 7453223278585886048278) (lf 122610110881991) (lf 122610110881991)) (lf 991349)) (node (node (lf 10805829787) (lf 1080983764853276683) (lf 10805829787) (lf 10805829787)) (node (lf 13624713411) (lf 8855464088253328293964) (lf 13624713411) (lf 13624713411)) (lf 14832803997) (lf 3260675)))) (node (node (node (node (lf 286739) (lf 3293455) (lf 286739) (lf 286739)) (node (lf 123705863938193) (lf 1080990361923141643) (lf 123705863938193) (lf 123705863938193)) (node (lf 15369543875) (lf 8634112170965712289876) (lf 15369543875) (lf 15369543875)) (lf 15101321423)) (node (node (lf 918828891648401540) (lf 3440961) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1441956) (lf 8412535047308448284716) (lf 1441956) (lf 1441956)) (node (lf 1495239061920055308) (lf 134699570495500) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 130307497681061)) (node (node (lf 46732801122309) (lf 3539307) (lf 46732801122309) (lf 46732801122309)) (node (lf 3288719405) (lf 8486466143189543338036) (lf 3288719405) (lf 3288719405)) (node (lf 5704933443) (lf 6493920523659648335884) (lf 5704933443) (lf 5704933443)) (lf 16175128783)) (node (node (lf 102814874558611) (lf 1035926877187244043) (lf 102814874558611) (lf 102814874558611)) (node (lf 991287) (lf 8486529194683838267446) (lf 991287) (lf 991287)) (node (lf 123709622509781) (lf 7453340377673756033056) (lf 123709622509781) (lf 123709622509781)) (lf 2023639))) (node (node (node (lf 872488965) (lf 3375389) (lf 872488965) (lf 872488965)) (node (lf 15235080355) (lf 8486313007608072929308) (lf 15235080355) (lf 15235080355)) (node (lf 12027664488512300269574) (lf 9150639020528540401750) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 1585320401457315872)) (node (node (lf 1302673) (lf 3391821) (lf 1302673) (lf 1302673)) (node (lf 102816082649251) (lf 8265105209906579554348) (lf 102816082649251) (lf 102816082649251)) (node (lf 8707854107422429315212) (lf 1103500666699710496) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 13208400238713586335782)) (node (node (lf 99516339626117) (lf 3506553) (lf 99516339626117) (lf 99516339626117)) (node (lf 3557187603) (lf 8634103146174271488052) (lf 3557187603) (lf 3557187603)) (node (lf 1744981) (lf 7453205258689818394636) (lf 1744981) (lf 1744981)) (lf 16175177905)) (node (node (lf 18143888187405) (lf 1116992772206690358) (lf 18143888187405) (lf 18143888187405)) (node (lf 104466155389082) (lf 8634031091878768312378) (lf 104466155389082) (lf 104466155389082)) (node (lf 1794139) (lf 7969903258232626429990) (lf 1794139) (lf 1794139)) (lf 2105581))) (node (node (node (lf 73735) (lf 3309863) (lf 73735) (lf 73735)) (node (lf 125905692565667) (lf 8412670146501176623132) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564335813) (lf 9150621011627589025888) (lf 14564335813) (lf 14564335813)) (lf 8302034753247350751392)) (node (node (lf 5435957257) (lf 3424599) (lf 5435957257) (lf 5435957257)) (node (lf 1351106279510409228) (lf 8264961099116549947444) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14966972615) (lf 134703731245130) (lf 14966972615) (lf 14966972615)) (lf 1621361843598311524)) (node (node (lf 14429905047) (lf 1026906486007955484) (lf 14429905047) (lf 14429905047)) (node (lf 3557187605) (lf 7822338321638029361206) (lf 3557187605) (lf 3557187605)) (node (lf 1761367) (lf 7453160227091591118868) (lf 1761367) (lf 1761367)) (lf 2023669)) (node (node (lf 990879889489035404) (lf 1117009263874179079) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 516145) (lf 9150620990736868098106) (lf 516145) (lf 516145)) (node (lf 999920078253867162) (lf 8191327257303536304202) (lf 999920078253867162) (lf 999920078253867162)) (lf 140753998954686))) (node (node (node (lf 1155085) (lf 3424565) (lf 1155085) (lf 1155085)) (node (lf 10847144907794593103878) (lf 9150638988642703196188) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 129207314784459) (lf 134703730999304) (lf 129207314784459) (lf 129207314784459)) (lf 15369789603)) (node (node (lf 5570256915) (lf 3391845) (lf 5570256915) (lf 5570256915)) (node (lf 3288719399) (lf 8412634130898297126964) (lf 3288719399) (lf 3288719399)) (node (lf 16174948559) (lf 855774093314916360) (lf 16174948559) (lf 16174948559)) (lf 16175177963)) (node (node (lf 32437673631771) (lf 819754097288069172) (lf 32437673631771) (lf 32437673631771)) (node (lf 65425170161703) (lf 8265105215404137693238) (lf 65425170161703) (lf 65425170161703)) (node (lf 118211661586583) (lf 7969741119849947774998) (lf 118211661586583) (lf 118211661586583)) (lf 2040053)) (node (node (lf 10671579287) (lf 1035951068658057312) (lf 10671579287) (lf 10671579287)) (node (lf 14161600707) (lf 9150621000632472748108) (lf 14161600707) (lf 14161600707)) (lf 53332690034775) (lf 3482023)))) (node (node (node (node (lf 1106053) (lf 3277077) (lf 1106053) (lf 1106053)) (node (lf 2617548835) (lf 1080992560946429963) (lf 2617548835) (lf 2617548835)) (node (lf 14295867589) (lf 9150666041026793046100) (lf 14295867589) (lf 14295867589)) (lf 122610245099679)) (node (node (lf 253969) (lf 3178821) (lf 253969) (lf 253969)) (node (lf 58826892337187) (lf 9150404810258172526636) (lf 58826892337187) (lf 58826892337187)) (node (lf 114912724082829) (lf 1103486372243030036) (lf 114912724082829) (lf 114912724082829)) (lf 1099008066820260004)) (node (node (lf 10537312403) (lf 3482023) (lf 10537312403) (lf 10537312403)) (node (lf 11216124826914795126800) (lf 8265123228703135580212) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6107586627) (lf 7453151215494289850380) (lf 6107586627) (lf 6107586627)) (lf 1925351)) (node (node (lf 120407194820755) (lf 1116991671687872519) (lf 120407194820755) (lf 120407194820755)) (node (lf 34638576115755) (lf 8634112154473037873206) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101272279) (lf 7969930276531855818784) (lf 15101272279) (lf 15101272279)) (lf 16577650871))) (node (node (node (lf 2483134469) (lf 3490077) (lf 2483134469) (lf 2483134469)) (node (lf 1351717) (lf 8412535038512355262492) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768159698950) (lf 8855464095949909688410) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 123710025212065)) (node (node (lf 1433735) (lf 3539277) (lf 1433735) (lf 1433735)) (node (lf 1053937981860438178) (lf 8486511174787770613804) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 5436465223) (lf 1103492970520854566) (lf 5436465223) (lf 5436465223)) (lf 15504007335)) (node (node (lf 7822230220957683957892) (lf 3391869) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 92484965266054652776169490) (lf 8855473082258443518004) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 12544308436063486623812) (lf 7453232280287582666764) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 141303419117745)) (node (node (lf 1279039888305586188) (lf 1026932871938015243) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 4228341815) (lf 8634040099078023069754) (lf 4228341815) (lf 4228341815)) (node (lf 1558297154224275482) (lf 7969786166841337839658) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 1941725))) (node (node (node (lf 1237127) (lf 3244331) (lf 1237127) (lf 1237127)) (node (lf 15369347237) (lf 8265105201110486532124) (lf 15369347237) (lf 15369347237)) (node (lf 14497136836) (lf 8855473108646722584676) (lf 14497136836) (lf 14497136836)) (lf 9445746396616225063072)) (node (node (lf 11879456909) (lf 3440987) (lf 11879456909) (lf 11879456909)) (node (lf 130303739125925) (lf 8855256909476329340980) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750412365) (lf 134704670769240) (lf 53331750412365) (lf 53331750412365)) (lf 58830516477995)) (node (node (lf 7896026205551422750854) (lf 1116978478555529244) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 134152566751396) (lf 8486421108292781178934) (lf 134152566751396) (lf 134152566751396)) (node (lf 48934106488855) (lf 8191075026037589147668) (lf 48934106488855) (lf 48934106488855)) (lf 2023651)) (node (node (lf 4228128799) (lf 1035945568885194763) (lf 4228128799) (lf 4228128799)) (node (lf 175926021586976) (lf 8265096220299510841420) (lf 175926021586976) (lf 175926021586976)) (lf 15101305051) (lf 17249018097))) (node (node (node (lf 81000834017446539126980612) (lf 3178809) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12282290339) (lf 7822230229749414133804) (lf 12282290339) (lf 12282290339)) (node (lf 1053955576194228418) (lf 16442523656) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 15772442819)) (node (node (lf 14161191059) (lf 3539301) (lf 14161191059) (lf 14161191059)) (node (lf 4228243495) (lf 9150503893848021368884) (lf 4228243495) (lf 4228243495)) (node (lf 14027432081) (lf 909831583300042760) (lf 14027432081) (lf 14027432081)) (lf 16175177957)) (node (node (lf 50031738724379) (lf 954862086109429812) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015642742935) (lf 8855401025763917086774) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116066455) (lf 7674755344256643710998) (lf 135804116066455) (lf 135804116066455)) (lf 2023543)) (node (node (lf 14966579351) (lf 1117015860944044039) (lf 14966579351) (lf 14966579351)) (node (lf 8338874188302428700867) (lf 8486466160781729382484) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 53332690001951) (lf 3227913)))) (node (node (node (node (lf 1204359) (lf 3293463) (lf 1204359) (lf 1204359)) (node (lf 3422871587) (lf 8412490002516081475612) (lf 3422871587) (lf 3422871587)) (node (lf 14295801989) (lf 8855446079352376918102) (lf 14295801989) (lf 14295801989)) (lf 14967038111)) (node (node (lf 385035) (lf 3227975) (lf 385035) (lf 385035)) (node (lf 90068884532267570048622602) (lf 8633995055385167888428) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 121510062301325) (lf 1103496267847827476) (lf 121510062301325) (lf 121510062301325)) (lf 1892455)) (node (node (lf 117108525670547) (lf 3473779) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879686289) (lf 8855419039062914973748) (lf 11879686289) (lf 11879686289)) (node (lf 14295916739) (lf 666609717644263436) (lf 14295916739) (lf 14295916739)) (lf 1892527)) (node (node (lf 981871590655615122) (lf 954863185621057590) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1414164371814629402) (lf 9150639002936354357302) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101272277) (lf 7969786163542802956324) (lf 15101272277) (lf 15101272277)) (lf 13872496543863466164312))) (node (node (node (lf 4630814725) (lf 3277089) (lf 4630814725) (lf 4630814725)) (node (lf 55528357404677) (lf 9150404801462079504412) (lf 55528357404677) (lf 55528357404677)) (node (lf 14430101703) (lf 9150639022727563657306) (lf 14430101703) (lf 14430101703)) (lf 123710025113761)) (node (node (lf 1695919) (lf 3375445) (lf 1695919) (lf 1695919)) (node (lf 1417261) (lf 9150620983040286703660) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 1103492971191943216) (lf 6375989319) (lf 6375989319)) (lf 15503777959)) (node (node (lf 10256777044238822162438) (lf 3506557) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12148170899) (lf 9150666023434607001652) (lf 12148170899) (lf 12148170899)) (node (lf 117112149942421) (lf 7969786150348663422988) (lf 117112149942421) (lf 117112149942421)) (lf 958547)) (node (node (lf 88521223348365) (lf 963886877550231636) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015911309487) (lf 8412724206189379584058) (lf 105015911309487) (lf 105015911309487)) (node (lf 122610379350171) (lf 7674755355251759988778) (lf 122610379350171) (lf 122610379350171)) (lf 17249001663))) (node (node (node (lf 1188959098322862084) (lf 3440941) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 99517413499013) (lf 9150593952646429409308) (lf 99517413499013) (lf 99517413499013)) (node (lf 58829979623499) (lf 8855491124144743727206) (lf 58829979623499) (lf 58829979623499)) (lf 7181492323)) (node (node (lf 14027202705) (lf 3277151) (lf 14027202705) (lf 14027202705)) (node (lf 130303739076749) (lf 8412553066105004310580) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396644407632502292496) (lf 855760899175186440) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 1630361895557480490)) (node (node (lf 14563942549) (lf 954857684640038923) (lf 14563942549) (lf 14563942549)) (node (lf 1499191) (lf 8043735279319965663286) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151174) (lf 7453340371076686266388) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1859763)) (node (node (lf 6375596059) (lf 1117010363385823243) (lf 6375596059) (lf 6375596059)) (node (lf 5570601027) (lf 9150548943038434689100) (lf 5570601027) (lf 5570601027)) (lf 15101305045) (lf 3187075))) (node (node (node (lf 112710479126669) (lf 3473723) (lf 112710479126669) (lf 112710479126669)) (node (lf 15503646887) (lf 8486313016404165951532) (lf 15503646887) (lf 15503646887)) (node (lf 1679437) (lf 720652914045222924) (lf 1679437) (lf 1679437)) (lf 57731139264581)) (node (node (lf 12013756563) (lf 3178857) (lf 12013756563) (lf 12013756563)) (node (lf 1450159) (lf 8412670159695316156468) (lf 1450159) (lf 1450159)) (node (lf 16175079633) (lf 999910174259494920) (lf 16175079633) (lf 16175079633)) (lf 15906676909)) (node (node (lf 85231410240267290920763402) (lf 981883683873701940) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 855784546461073558) (lf 8634058111277509328950) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9076770979996205891734) (lf 7305676349792728727578) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 7986798679)) (node (node (lf 2214830097) (lf 1053967664244621323) (lf 2214830097) (lf 2214830097)) (node (lf 55531042086981) (lf 8412724220483030745172) (lf 55531042086981) (lf 55531042086981)) (lf 12913153249393756454942) (lf 3178765))))))
set_option maxRecDepth 524288 in
private def p39357 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d060ed8f3f86d23a3279ec36306ca35b2455c88b11553cee27a84a6904724c44114f39804e10a279bc02503493cd6079802a9e670cb46f84f3183d20302797c02908513cb60a381029e5705342bf4ebf888615fa406cebf054516ce2d98df0815720340554f298b52195a793c0df09860302792c0df1e4713140604847908e01da790c4d101813c7e27f8656902f244440b4f1d809e3a6a78dc4ff0e713c6644d87f2913b3a4c44e4f178b52193278ac0b301153c4e06c808a9cff0bcc73f4f1181be201e17c80c080c3013c055880712621fcc03080051d010c8e19180c09e1f01140464f0d81be3c2a752c0ab1d4a04f2785c05905f60302781c1dd00d23c0a784c62309bd3c1e02180929e0b0db47464f0381da0db475e4f018546003c0bf4eff89ee030277ec02f00ed1f9606684bb0fc93ace25a804f1d653bee02784309df313f40604ef7860a0af202fc04f000e017a408c811015517fe31485fe9deb01140454ef3809e04f2778c3e708f91f9602787e49ddf201c0554eed809e0192775c5591be13a06740826e80bb013c019805c9cf739ec0324ee981960bbc7464ee7809e017a772c04f006a017a755c62909c53a360278eab11c2213c136800f000a3a32755c04f0ff6207c75548879222221a771cea7104d3a3e00a80ab1d1e1f8242dc8e110b53b8611282e4914b222c452482b91c220aa423c8470155202640480aa9dbf013c062807300be3b763fb88029db703b409d4ed98a2217bc2db4ed7986a117c5f2429b80d60a6a76ac2e905ce0be415e487d927221f2769c91110b1201642d88e110093b4606b82db1d713b3e115830105793b363d58927127224da3f8c7f1118d235649c88d4925324ac494480f901e02aa460c93911813b2e06c87389d9309ec1c04e9f81aa3a7a763c49d011d3b162868df09d87131c0604ec186a2090273cc0af1cf13afe0558e8f10a9214e498885290972494425483d907a1fde49287f69d7b01440558ea5028521ee4a1887a900324cc400486790ce0c5a6f8c74d0f5637c448d4ebb8d0e3a1e3a68e8711d93ae6021808a9d6b091c1434ea19266215244fc0531d69211e40389310ffd1fae022808e8fbf211c42787df0fd61fcc4518ea09017202c05547e58156201c40587df0fca1fcc44f8ea19d42018275bc925113d3ad610e826e9d670f842184eb187c2157421b4eaf86060af2756c051005e031474d481b80a20334055880710161f7c3f287f310363aae02e800302753aa626080c09d473a8c0554ea7924a206a752c81b124a202a751c80d1c4e04ea434c7eb10d13a8600384309d3f06fc73c48199262206274ec0510066032c74dc05d1cf702ac73d87f29d3324444144e899d12211a74bc1db02753a5649888469d2724cc412489b9262226a748c0ab104a3a3e4998808909b1f943fb8064903b2074488884c9d1b04ec02e8e8b90323a2649887f2902b24cc40a4e879286246a742c7eb109d3a0e1838384920f24e44834e81909e02ac3f5880e9cff08741364e7d81f20692433c0ab10ce39ee49888069cf3010404549158e521fbe3f789148f4b1dcc20b85e50a89164e3b985930f4908b6116822f0ec51fc63f8892e926b24d43d54e77829e0e1273ac07f096139ce0bb81b09ce30494735c7751cd539be28180c09cdb03741094e6b86720d623d3c76f0b361e9a72ec7ab0c62397449b4e698f16398a733c76f0fae1e82732c39114f9398e3b787a69cc338740154e5f8c5e1dac28588e7118614e272ec93911c9396e1058127039139663b9851b0b2a179c09385469caf1dcc19d812d06b1247648e874c9cab20cc461c92b1185234e4698943105d1e1e3b787870f45394e46d88eb1101394645f8e4f9286234a726c76f0f41392e2af88cb917e250c4654e49875a0ebc1a382b69c8f39143b1486f925621ba722c025004e19ea721c2331c830c1415b4e3f86060ad271ec301056d10162028015112e24c43ee4e3b8de6176c23784a69c731e7c3168e37925224ac4734e358ee21a543db85449c671f443d14e31844e08941d84e2f875a0ec41128e2d86060ada2c0c3ed0b012fb626483ed08f92f9e5f38bed0d8a1b2c5f74bed97e61b1c5f64be797d22f9c3648be48f531f643d44e2b899e07dc2b986209c532284713c9111039389619d83569c4702e40154e218ed21a2c70fc7ab11e224ac49d4e1d844e08a43b14e1b899611f270cc05b0f421e1c3c484469c2f1ce417f8e1589a60302709c0f70a5938462f084ac9c1f1d5c3ae857c9c1b07b431048dd92622372705c5e10961382605680b50425381e2d387a89c0b1dbc3c287a49c0702ec1094e0181b60c9a2c0c4c908e915ee2c087590af537fe32586450f7118f631e86350f7137f63ba825b0d390996224857a84a3149429387610ea60d5c1328251005537ee38087531bf317a43dc4df788be37d62da8df38f56234c6f8c94312690ae63718305057137be11582b49bdb117c36e48ef927223ba6f5c2c91bd31eac43089171279379e3a98de58e0217843dc4de38ec21d6413f83849bc31d843ac81ef03e20e0a6efc45f0b75377635f8dd4983f13b428080c0980b04040cf4bf997f230142c48c1e97f3162c2c68bf89bb7147c290802a9bb30c543964dd786620edc1ce4dd584560c041404dd38bde14442da4dd1862a0b223cfc7670f3d) (ReplayFast.packedGroup 6 0x216224fc39905ea208c4298dab001e0a8a150c0cb03a6035c0d381a91da2356c6cc8041043200cc045808d1dce0afc16e87f31d3a214c46e80a905ea0a846d38177196e1f0c3dc87cd093e36c42ff8dac8bfb0a346d28d7d196e17f475c8da705163e5e17e80d71da2010c16d8f969d7333cc7d381bf1ab6039c0188dab1f46209a6d5c39903ba05fa2fec28d01ae33cc6d28d7d034e3b446cc80331f4e369c17e81eb0426188c7d08099012e026c0678dad124a18fc3248dab1b6236bc2a980630fe6214c46e85fd1d713e860198219009e3b9c7d08eef9ab6057c0ac8daf1dde35b27d0c7f5108220543f9806901ce0d443ee8241048a045415f83fd1f413bbe07681db1dce1fcc40c813d0aaa3bba7d3ccf31da2366401980d705ea0e6475c8fa590ae3e8e3fb80629f43022c0228da89f3f1ccc6d64f9d85fa07e47924f9b83f236ea2fec1770bf93e662c8851b0f491c2638480c09f2f023c19381c30df23e563e987b89f271fcc7764f9181e2055a7c7c03100c53d1e0fa80571e8d3e3674480629f1700ec1a881109f13004c218437b86f60dcc3b14e1587c621aa6ddc30b1c291f860348053005a010402180451dce35746cd8dbb0fea039c10b8351102a21043f0811507fa09127c3c6ef0dd920f63158eed107a080a7c2c3691d2d201616288049f070cb41ce4f81890e01d27bfc6a71a910b7e16f87b89efb3dac7764f7b8ede1ee27bcc47f080d3dde2ae81429dc7220c3a645f58bea17c409e8ee303013dd625c8cff8f9a33fa7b9c35f0799205e40b87e69ee31bb4335867904cd3dbe1f284469edb05647ad4f6b8fe63da610e8e9510a63bf61368efd054520a60bf882905453d9e70e82669ecb3a143fd8eec9ec70e2c0884f61870e215a7afc4c3088d3d36250808e8c97127c3258f271e9935de7938d769ebb22443d54f5b9e4e348a7acc4190d293d5e27a87389eab3c9c6b24f538de61ee27a8ce1f0d113d3e01280fb06b2099a7a6cca31e9a35da793c3691e0739fc40e8e969dfb0d7c1ca83cc9d8f03647634e9d843200cc74e4efb8dea0b92402c037043201cc402829c9277076c49d8ef389723bbe3e68db08f4302343d082129dd30fac1f48762894b010c16f84a5011d3b7e0ef88a69d633b9c7458e969d5b1f0c3dc4eab8fa2381274ec29d1282215a740c30b0799210e10c8351053a090442188569c332484474862c9c0f12244a1c8b512410e1e4258e7e86ff0dfc3ad838692831fdc7734065809e0192423c067108d24fe0298e808fcb01b43f247df80aa1f7a49ec1d51d3924ee0338eac90b30bd442c493989723aaa49bc2f71e0524ce25e8eb09263019c76f492b8ede3862492c05b1e4d248e0ea8ef2923f0754774491d896e3bea48bc0671df924463b78e0680c7013c03146898ed21a220bfc06902fd09b6029826c80ef019c03b42a180d60a8214ec06b053906060348180830f01a40c3443380aa10ca218c055086101ce033807288cb01b4232442f80aa10ba21bc055086d10d602a8434830701a40c1427180a609c213ac05304e909be029826e84e7014c139414380a2050a09ec051027904fe028813e828301440a0413b80a204ea231c06d08c501d603380749217136c24443538eda0d4a29ec76b0a7914ee3b5853a8a731dac29c42a380d60a8a233c06d08cd14de3b58536853f01ac14f418580d20612345c7690d151a163b486848d0f1da4343459b8ede166a482c92b1239233e49588ce91e324ac47849019272247a457c939115d20c649c88308fc724943f148eb924a240243cc92510f1210e4928842914f24c477747dd92621f72449c931114d224644988909107224c4414875912621d2432c89310c920e6449883891d323ac47448db91d6236a468c8eb11a1231e47588c6916b23ac45a483791d620da1f1c91707c5240e48b890a91fb245c47e48b3922e22ca479c91711e51fb64a187ec91f3250c482488b928623e228cc88b0a3122ee44588ba91c32384481484591c2211219bc911066d237e48888de907f244441f47e192661f8244cc9331131210649988408f5725043d54921927e1eaa48fc9370f55246e49e87aa917b24ec3d5474d92461d3244ac9210e9921ae48f874c8fdb246c3a64519917a14621f1c89507c50cde4358336802b1fb400a47e98fd200523f3c7e700291f8e3f180148fc31f8400a47dd8fba005273fc0531cfd3a5e07680511d2d396e2f38e5a8b271e242c94e338ede38ca3d4c76f0f511a5e3b8869686b71dd41ad4ddd80b23772140c0590501151e3b9854682af015c0ab46958ee21a5234ec7710d391a663b886988d371dc434d454d8ee615322a4c7730a9115163b985448a971dcc2a543598eea0d621aec77506b90d5e3ba83568f471dbc3d14e258eea38926eac0591ba93d3625087b89e9717847a4c7d50f713d1e1858ec29e8b1bf43dc4f0199c606b46704ed38cee00aa430c91710c12136027884d10ad221633586ec8f4312846ff459b8b361e243d0485980d607741cc8ed302fd20ee3148db0904b01ac41f883b122224cc42c88251e01215603481dd07320bdc10e836d05462154499888507793d0e38084a69db70774029836d1db5019606680649d7301ac151829f04320afc75c8d98888f016c2234ed3854620a6769882891132384444484f819a3a32415c82b109d)) (q (ReplayFast.packedGroup 6 0x1d4652849f0a2e1fcc02e8ee71af600d40188f971da236146a88d79038a12940ec87b90f8a362228bc1d105fa0bcc7b4449f81ae0bf47c982f300d6014c74a88a71cfe12cc1b4850f1ac110b6267844680eb01d40e882fd05e63df203ac42d05fa0bcc24f8075015e3df203ac21d05e6213414e82fd1dda1fcc03a84d783ea3da203ac2f3057e3bb43f987f9107e1fd4400805300d6229c7ad8517005e06ac1018075064e135c404449f885a0bf417980db03d63da43ff87f309663b9c017850f1eb510b621682fd01ae0bcc029806b1dda1fcc45384b30a1e0874429829d057e0a8c1ca87f9107e3a5440c8e7f06be145c24f8cf91049127e17e80d70966143c19383cd03f21f4c24f45179e823592287c05703ea030224fc0411cf2071404781a70df21ee46558ca3199a080c07685f4885b0bf417981eb1ed607ac06b82fd00ba3b9c3ff80310966030402b8d6d1f2e3b440df8c9c82df04540b780ef085a360c694802f1dce1fcc243ce95107510b66c18d5b1b060bcc10e83631cfe21247428ea10ff60a7477382bf00623a7c6a842938f1e1f5430687ce82df0454077828d02de035c06d80df0526145c6a18d8f1b8e06ac7938cf9107a35d46af815b1b910f8e01784871dce05e676e807482df045407782f3043a01ac029828d0bfe10b40ee82931986127c6a1802f1dce1fcc3fa8e9510a6200440a8e7f113e0a8c3c0839b02de05e40ac80750fba357c33081130a1e0fec43583e30d4e372a24fc1dd19860a4c179821d00d6014c186806f093e3a7c6af80e700623b9c3f987f51d2a214c3ee88151cfe227c151829d0cc21e041cd816f0226143c3f6885d1f160b3a216c28d01de04542ff82f3043a01ac0298805109a0a8c1cc839b1986350c0178ee70fe61fd43fc8e95114e200440a883f1cfe227c2598781085a357c0ac8d8f035601d4101847f0c46135c6e387330a0d10b6411842c900b0a3407781150bfe0bcc28b8cc5093e20146c78cf91abe0104045808f038a1cc617f83270df21cc43dc4cf981ce00c40d48ee70fe61fd474a88151ec639fa65bc6f30dd9201602b82f300d6014c0f48e9f1abe00c477387f3114e12cc65b451785e608741cc884d054510b607381ad0fba060403a81130cc210b428b83fb1c2917fe179821d19f235d41cc85ff0546069c42b87f700ba3b9c6b3802f100933e61798f40900b3b44691449f857e0b6c74e8da2822b03bc146849f19d60bf408a80af01b6037c6768cfb03a63dd43ff4115822a077c67f411585fa3c9c67381f500ae201201dc1f505fa0bcc0d3815902ba338c7808cfd01ce3b44678803b06a23da44218813057e04540458535008a33e26bec66b0d2935b67938d66904b3e146a748098e6635da402c0c109661ffe179821d00d6014c405880f1096216c77e449f81de0bcc10e806b00a60a3440280d701b6037c6758cf719da33841498cfb073206ac41288290546127c10180031d421ffc40484d700e920164028cea9ab70f446bc4cf39e7a39fa65bc2ff018132d61e88d64900b201449dccf707a233b241dc3631cfd20160c180ef05e60874035805319ee0e640ee82a310ae3a8475388091db612cc67382a180ae3cc214fcf851ae90a4e0ee81d31b1d060e17f828c81df0a3465a8d7d1b4a33cc1508d37005e031414f82fd1b3220146c581d3107624ec06f8dad1dce24c43f987f90526208c41f817f0306080c07786291be924ee0e980c5005e32d477387f30fea1fe44118801107e01cc10182bf05260c9c0bf8183126a1ccc0778e4f1b5a18a42da483b851a35f467982a11a6e0a7c4028d8b03a63664062802f009e01a441d80df1b5a3b9c3f987f50ff2229c400883f00ea135c101483b851a35f467982a11a6e0a7c6cc88051b160bf4017883a900b0a346be8da519e60a8469b829f1b32031401788051276029477387f30fea208c4008073052605fc0768d5a92770a346d282a11a6e0a7c40280db1afa33cc6cc82fd018a00bc65b8da703823b9c3fa880100e60afc193893b1b5a1cd639b87350f7124ee6be893b1ab705646b648059afa33cc6cc80c5005e356c0738da91afa33cc6ad80e701b6366417e80c5005e20146d587f30fea1fec3fe8801102a238445d807300ea044c15f83270e4636cc7cf80c5009e32d449d84871ada36c405384e302ba36bc2c688bd0da61b444788eb98cb61a226d8c0691de6229a6d5c0c5005e3b9a6d4c0a51dce1fcc3fa8823100205fc14980729b4f036c0f582131b320bf4062802f1dce1fd43fe8801117601cc15f83270e46369c27f8dac9b4f07ac1098623018a24ec6b684e300ae12cc0604d99818a00bc0d581ad1dde362a14fccf3054234dc062802f1b4a35f46d3829f093e1fcc773429f9afa369467982a11a6e0314017828d053e3b9a272c5af030d0a7e0d58d8b01b6069c6d381dd07320bd4062804f00d21fcc3fe8853114e22ec14f82bf00e20bfc19387231f3e12e42728db10c4607b410945fd8c7e084a150c28d01ae33cc6be8da5196e17f46c580cb054217fc6d382fd107600cc01a80311b3236a46ad8ed105b612940e287b90e620c9a41dc0cb03a63b9c3f987f91032208c41f8203107635b407689231d2e05fc0c085ef06be0e546d881f9079920ee02b81f51e8e36ec41d8dac90b317943dc45ff893e1fcc7738003000a) (q (ReplayFast.packedGroup 6 0x177467e4d2380d201b4035876b0e7a1cfc4e386df0bb224344f188db0b7532ee65d8d230eca1ee26a7c3a11365348e6798a0d197624d447c886b13fa33fe3b887b899e732ec67987b90eea1dbc4c78391142933f6652895299f724d4196887b074133e6766879e99ef0ab41d54cf399f2254c6798cf699f301a40368ca5106a20bc41c88b31c9e33e44f185bb0e7e1eaa67cc5db1372338c67bc707141d33ce034806d0bce17742f489c713c626e44268ce311662362678c32d074132ee65d8a0f110a1bdc47c89fd19db1da449a4ceb8b46399a673c305199b089415b4cbb9976333467189b90de61bf4506886b13f9338e036806719713336036806b116633344fe86f1141a1b7c39e891a999b22d43b4892090d701b4035886a997701b4033890d120622d465d8cc58dfa27f43b4891a998704cc1ae4cbb937232e626d848a99571f2c1d64ca580d2019c64e4ca38f0a28543c8838f1351327610081b298df230c29b83f907fe1a544fe48fd8a0a030242bc06d00d61c1c42b488580da01ac37b86ef13fa2834435c65d0dbd215e36e8a0c909b14342dd484380a6228c75b8e851016002c137483d81aa0302414c5db0ba5209635788fd10d520561cc83bc8bfb03742fe481387c220363d08430901307b406e8f22900b00d43ffc0cd1dcd1f862f181ce8f433c6477340c7818e33b40628d2e818f032c0638ce08e6f0bfc39984c70e41184e30987318a46173235dc1ef01f20672352c701095d19562e38c048c9f0d9409d464b8b5217fe32a87b10c9d17d63b18e1d005619b4133456983c20db409d45178a46175c30285cc89af055c2b4816a893f03cc0f381b903390e1e378888485bb06740d081010b99044e3ea8112853f1a0c6a442418cf23b4a110c6b50d761d8a0e2c5e70f710606223845482df0bf419341138b2e183432640ef87e20fbc3b1407380d60bd41cc880c80770a3407780730186026401d8cbb1b0233d406580cf018a36346df8d390226010474f81bf05b61e846cd81eb03d2085c6dc80751ae5044e65d81131b363b4416d804302dd044e6ae8031042e044c17e81eb124a36f46e186a700c63a241374113842e35740188db906c63e34136407586da3b6c40e826c807701cc04c80c301de0a3410e803b0196033c0628075194a35e46c38d29022635440208e9f037e0afc14e87a110ae07ac0f4884b19e6360a089c03103020bf40f581128303360c01883631f1a39fa03ac07300760314065809901de0a3403a8d2f1eda06020d5c8df0c01060668b81811a8607ac17e803102273da43f9806280eb01cc01d80cf0196030c07780750226071402081eb037e0564109808d0c9635da089c07500e600ec06580ef043a02640d581131b1d06ae10e8e9f057e0a7442b8ea7109639fc0ac8f3d053d01d6039803b01de0a3403a80cf0196030c0d581c59b223d1c7aa41ab85fa02640f58f690fe63e3c64e8f971ab2039e019806280eb01cc01d80cb01de087404c80751b1e354c1cc8031044101d6039803b019e026406180ef051a071403a824101ce060401881ab0086368c42182bf05ba07a404884f304250b760d38f8b102a1fd403141ab835633141458ed105b60bfc0e187b90e6e0c9a120c21d0226357a03ac075006209047938d74848308741cc82219f4a0a8a03acd5f00ea353a0e2c21d0226371a01dc03b19d505be04781c30e6100ee03980ef051a05bc01d80c31e4e339c0ac8ced01a23d1c67d41ab85ba3d3201dc2fd043a025c04c803b19c63c0467080e70192031c4148cfb19da0e540f583cd06be0e1c0d5403b8132030c671803b19da034467d8f271e8e339a0d5c0990186215c14e82bf022b1ccc193403b98de0bf40f58f9719e23da4793881319ce00ec08a4185920a235c2da416f81de01cc04c816e83030874089416f843a33dc089c39906c63d84151407586da3c0a039c0ef051a0c3403a8cb9093e05bc0c281131a7200bc77387f5100201cc14582371bd5044e0c281131aba360406b8181037e363477681d30fe61fe440c883f1f0a080c6b9805703ea3d1c6dd8dbf0c5237020c2c1131aba36040d381811a7200bc0d58ee71b1a1fcc40c81590a2d06060898d5d1b0232ec06b87e11da2022c0468d9b057e0b7410b803300ba1fcc3fa881910823e141208d73069603c409b85e51d59044e1da8d81061a039c0188ee70fe61fd44118801102a060408a811102260d3c0e28d3900e60b2442e887b1c9e0e740bf818503be087e28685b4838b36040188ee70fea20540c081151b361fcc40c8f851ae60bf406b82db09ae143a0c0c0311dce1fd442081a7035a34e406b87e11da2022c6cd82bf042e3b020b7c49f00ea3604077828d1b8636e417b83630bea3d046b98cb9061a06046ae816f1a7200bc77387f5100207146f58072838b06ac0ac8d8c82df0bdc1b185f51b360b6c74f816e83030bdc1b185f51e8235cc0ee80691972014c18680e700623b9c3f987f510463a544538801102a09b413984b30442087c35282ff038a34e40d6818100e6044c28682c910ca1d320e2c05701ae07122fac21700ba3a2413645179f0a35ca26bc713064d129619c8356893f01d467a41c587a23cc46c6416f87a2363208ac0e71f1501d6077828d022a05bc03a81c51a5200bc17e82f31dce1fcc74a8e7f06d2135c6b041c581ae) (ReplayFast.packedGroup 6 0xaa7d6c0571f593ec629189c69f5f197434444838906120468947a18f4210ba7d6c05b0af53eae06e80d51a313ea625b87a108693e9e35f82809f4b0bf41e64fa391d224827d0c3030181039607280ed1a091286250808f0df6141a752c0511d493e7e025802a9f2f19cc3ca87629f1f0204172429d85da0864160829c9f1b07bc07c81569f1707c41d38f7d86060f327bdc3a71c7d3dd606b808e8f5317a404481ce8b5716ac3d44e5f8b0e397a7b6c65b0d0d3dae28585870a713da644588ec9d77196c75d4f63824a0d627b0c5df0a893d6e3c587a38fae1e8a7aac5230b9d3d36079819c9e8b19ac20e86949e831a541fc85369e7b14742a24f318dde1ee2793c5450eb23932791c6851e3f23c44844f038fae1ee2780c6f70e713bf648d87ef0e593bce06c808e9ddf1d7c34d4edb918e24823ecc7d91c993b4e2ec851d0a8d3b06469884c9d3b08dc1ae4e79918223bc34287470a6d385628e854a9b970cec1ad4dc986760d626e3c5db011236f60c981cc9b7724d46dcc8f90db936ce12d835a9b630ce46bc4daf8f2e0e0a6d6c41d1b53146c2a44da7883a15326d2c25b06b9368e06d864d03da385a6ccc7db0f7136463ed8f1e9b1f246c48186de9b17146c2a34d8986720d6a6c3c8f910b936162cf85449af7108c34d4d798f2e053c1c14d6584c238926a7c2ad076133162ed846f0b9932962ee89c6942b167422d4a0f8cda1a52506c46b0b9927f63cb814f13e316742be49e391ca18b24ebc797029e16542be49c78326173a4dcc41d1c6926ce337802a9353230c29c483590721eaa24ac495106a21ec3e88a150ece24d241ac495106a24a43e88a15131f1d9c45e49678262152a4a2c66f0cda00aa41ac4950fa228544a2883513c618544eb877b0faa27c42c587d3141e0e3c3cf89a90d960e444e389fd1ab2263a4a2c94513c620d64dc84950fa228543b387ad071e26a43c889c70ec6259c4d983c307561b9c41a8a0c98df23e449a49678ece01a4036806b07421d2c4b349c780d201ac19483411a9d26e624a87d1142a1d9c034806d0a12259e6f985ba92a7163429c8537020a0fe40e784b103fa13543194945892a1f544f887b10f5e25144b38a0d1aca14243ae87610a4614744eb89c70b0e31bc4dc846f0ba21bb41828719198a20cc6528953031a030403f84f70959331624a87d1142a230c29c8391198931be24a87d3141e1f544f887af00da019c26d8c6f1162122a6b2c4950fa228543b387d3141e1f544f887b100da019c2e6846f1372136c691c943091532ee28e85cc92cf12543e88a150ece20d649a88f910ad125665d8835141e125446c89031aca283443589fd0ee21ee437f8d2312cd32ee24a88db197627c42ef89c70ed624826b2c495106a283c46d8d651a461bd44b34d658f721d944904d23892a23644308ca380ce01ac6b6485780da01ac36e432386360c8a41ac49511b2240c42b449580d201b441a8509092a16ec4f14495892a32ec4f88d65106a1d6438387130e2a1f3c691894500da019c03585291946174423b84f90ca6354e0f582110181328e29587590e261c543e785cb03e2354c060819d0a0a0e9c329883d1a7120d624a8cbb13e23594691894500d201b465189c7106a254c42689e30b9e06346a9c7150e26030410785050ca520d624a8cbb13e213fc41a48858e2a030241accbb13e2348c6b284950ca607f441a88851aa520d624a806900ce1dc44fe87070366283441a890310d5354e65d89f11a461ee2651ccbb13e235946918d5f092a32ec4f88d6519461c4c38a87cf1a46251428280c103e2173c6a989e2841f083c10380c0910b01a403680670df222144dc890f121a20e445a848b036613540fe86529aef049c2a34d6d862a0b2a6b2c06900da17b4304860d13c6275c28885bc915f0c2c3904495997627c46918d5313c6182424a85d10b9a1d4c3ac87cf061622bc39084c71e2d22be0f8830b197627c44a2806d00ce01ac38c80c10f721b8c69c80d9107a194a24aca0f092a26e445789c70ed632ec4f886091aca1b943708d6d1ef628526b9c10d036935b64808913124e35b439384d50c9a16142cb879f0ef6275a6b6c06d00ce01ac36589fd0d2a1a5c1fc823704ae12344b388b71acf21941664d65997627c4036806700d6283436e890d116a122c6b0c4d51e2d356612d8356998b04141ac898e892b32ec4f88609198a17342378469141e1c8418587cf0e9e1ddc3c284951429331665d89f10c121d643e7830b198a11bc2348720998b32ec4f886090eb21f3c1858509115e271c036806b1ab2283439086dd098e2424481864d1186161429b83f9198a129a6acc7531ea522be65d89f10c12283c3b9851d0b9a35643bb87910f0a26a450a8d671aca249c4578d61092a26e26b3c6cb13fa167c20e85449acb1e7c2c2838d0a8e04b44c74495997627c4304846f141a359448489290f72125437e864d13fa1614365879e9acb21ac7a289fc9ac301b4033848b09aa357e2cf864c9ab332ec4f886090a3a17343b987cf0616133439086e10f71354e65d89f11a4601a4036884d0b7216ec4e385ed0a1214444eb878f0b1e15e43268d5188921512691c06900da175c2ef89e3109a271a67ec3a119e721ec4174cbb99e62834034806d00d632ec69187ab124224d441c88db11f21b7c3a385bb13c6)))) (q (q (ReplayFast.packedGroup 6 0x23644ba84db130e16f4459848d07f20ffc6dc897891b31da4036806b0de636ec4c945bd925a241c48c89950e4a135413287b70f5e16f22c0c919132a241c37f85808b7b182432685850b4e165c4cd897d0ef61e7a132c06b130216f44ba826511b23734481892a9b9b241c48c899521de24344acc86b13261bd42c0c31512b109964c08581130e37344bc859f0f6e1ebc034806d0b7616e428485110bda3d84862897d0c9a19440ac8264a1df16f44ba8581130e1edc0368067116a236c87745bd8b02261c4c08dcd12f2167c3db87af00d201b437e86f30f4a13cc4c689930a12193443585ed121a236c2de4dcd80d201b442688d9120643c4034806d109a236448188b300ce01ac24683ff125726346f686f1132516064c0806900da43cc46c8581109a25e22c0c98100d201b487988d91ba625f43c785b90bda1ebc2dd8509123226543db85a50f4a15144ba840d0af2136c26884430b0224ac224849513361b246e650f392322654459890319c643c64ba86fd0de6263443589929e4f16442a24db98b3e43b248cc6f7131a1bbc4c9886b11f233b2483c06700d6241c4ca86fb0dde1bdc4ac8993131a21ac48788650595241e036806b1232264c36e89071232264c033806b1e4e263437f8959059601b40358db910b93c9e3d786c50d9612543c3899a9233019c03586f512b20b2c37989750de226343db806d00ce217443188651c9e22d448c8f2713361b2c39684db130e43be246806900da0fe41ff89790b3e43bc2a24f2790be23c437989750de226343db87af0f0e125432d86c50d0a0fe41ff89790b463c9a877c5090a3a16ec4c050ed8a3a3d82483c90721d7244c39450e98b3a15ea406c80d04e1439e3ca838521cb1d7c36150e38cd61bc434b49a786d2269a870ce8b1dcd437e2bf90dd8ec20e1286dc33b075943667c8816aa1af133418286e90e411f7e40687dea1ab1e3c29186150af1434e30a8f54a1a31f543e750cf808e04da465c50b0aca162446550cd8632099a865c6cb0d922f1a864c6cb0d923152863c3ff1f5d15962c4850b0ac943162ef8546a187037c06d85fe97d73db4343865d17d5430606b82db064d42fe1d882d11c5d42f660983ff17dd24c601789308b8f04042e350bb8a3a173a85cc1f31e9942de3b18ee9216b19d401550b38b1a3f7a231c3dd0902118a858c6e91f9138f61158e3ca15f3f543b186eb057942b61118280a1570ab417149bfa15627042c589bea15716342c489d4a1530cac6f850a78bd2073a852c5e50a95428e0dd808ca143143429b509f91822394319506d842e41b27e6cfa30c65191e2d786208c83190432387b885370a6c42d8fcc9f170d7c7c54d3780ce01b469b509d8aba04f284dc5db095942661b6891ea12f085c13650958532375a849c05b00ae1d743ab8582922f11fc48b5091843a24fa44fc2f3113d423e37d87b8a0cf064c83350778f2241da846c6690d2d422e3ae87570afd42263ba8df8a10f08044ab50858cb61a12841c2f71e0942063808089096120360098005101941fe37b8694a0fb00d4773840711321fd283dc6ff0f7141e62858536903b09d440e8142a0ef016402b83c306820e2283ac7851c6541ce02c805706720e12838c05b00b241be33486c280bf1fe4450805f085d41b6177893e8fbf1f7c137506b8eba1d8411a5069857a419e1a083aca0cb17740e750638bce1512830c4df1283250445c505f893241761f384748b8f171c0d2505b8b62061a82cc52520af0fd43b150558b921602829c0fd0ade055a309c5db08d2184a828c0470d35413e82687629f5b165c3268fad183d413626686e507ea11da6a8c60d0faa163c326851b1aa215e2825c20f2071412648d89030db1220644088db0b6d411e48188d8a08b117436c4be58cba197c5f250438ef21e7a820c51b207f1e5c3b14f5f88ae3d7c22d503d8b461e9281dc65d0d0940e62f18652a06f07ac7d045338e8e14cc34450358f6e072c0e48041011d40ce23784aea06319a434a502f80e2123e48d88b3091d40b63cb85789e473c8c36c502b9286242a814c65f0db1409e380808905c94096207842100553ce600c8f38a04701140495021805e211a80fc781203b197c6f8501b8cb61da46f8501989b6386280bcfa30c5d405644a9013918e14da808c6f70f71403e2f484aca01b16942a3500b8b3a110c22b50098bda1752438c8f310e1401e08281cca00b1e4c75f50038bbe163c6c550018f5620e40da4fff8cba1a1a7fec45f0db13fee22f85b49ff3143429c48cb919614e27fbc65d0532117c36f4ff58a3a174a7f9c91b0fde1c9a43fc90310fd245648a891a9fe3246c7f7c8f30d09204e25d88129fdb0a647f5cc6f0db53fa648d87ef0e553f9e29186150ba93f9630686509dbb00bc7738edd122d1fc63f885389fc714344d4c9a911793f8676d85369fbf1d9c67c4fdd9d1604ea7edc2991fb324d443d839c9faf1eb47eac23104661d8a7e9c7ad068e3f463b1823307613f3e6e9858b0bde2354472862e9f9b01ac176880e9f97037c2834fc988ee11f42ed8f549f8f0bdc0f2880a9b9f04a41ae4d958ade0fbc2234d939b2a373c3148d929b2b18943158d949f8b035c169808e9f8707c41d3819c9f83036c7dfc1eb01813ef606d8fbb83da03027dcc2f905a23ede11282b49f6b07ac7d24fb38876) (q (ReplayFast.packedGroup 6 0x27244bb876d1a921a744e24cf585aa1a740378cf50ed605b4148845d1a8e34dc67d8a451a92290a6a3c76b02da0a4422e82a5033203046a38d37129e352632e8d8e9a8f34dc4aa4d438722299a69ec39114dd34e61c88a069a6f1dac086900099eb172c67a802503363bda699c6df0e9219741d08ade9a5316342c38b1499ab26641c7896e995f32bc3148cd49a47079c1094cf59f861dac674829108ba1eec7eb802b1b762642674c7b90e9e1f3a673c0cf20c1135e0fb84d680e707740394ce381e23d3a465c77b1195338626690b080bf033c02f4ca380a63f1a50bc0cf1f51205617a881480eb0bdc03a484f85de213a2b2c77b0ac927fe37a90aa93e7077c82d49ed8bb640ca4f3c7732081128606c84a093cb03247c049d985fa3f024dec7d51fc9193e0f0864e93771f6c78d496b8df23d5a1f1c0c907c524e606889389267015449949658bbe36124b0c5dd13c9243e2ec890e88c712d4231495f8bd24202456c78f1aa121763628f6c8dbb0c247d346558bba3ec22fec1ed0bf9171e19d83aa8b7b07cc2e342b983e6195214fc6e71c8509961808dee84071bec37786f9012a080c0598091011e264c00e847a84071bec37786f9012a11e423b8993003a024a04ac96505be023a033c0950dde1b743788a0304ca1bd44b5823d00cd0286021826680cf019c035896b13760b3204ac6dd04ca22b423f876d12be217410185bd012a2584033806b00da34e445686ff05ae280c699886b121a22d414f848c812b080c033806d0b7a01ac69c86fb1c7a34dc04a806d00ce1c3c2688d49092a1a9c6a34095840616f404a8067040601ac03685bd1a721bec71e89d8812b019c03680951a8e016c050409580ce01ac0368d390df638f469b806d00ce025467040a18df601a4033806d1a5201ac69c872f05720c141d380c103ce26f204ac0950142027c03680671efe1f7a4e3c47908ee14741f3854a92c71334483c47908ee00a41f989c7057516f613288ad0eda01b403385bd09aa348a2dec265115a11fc26689e085bf006c00e82b7017e11da101c2650dba257c42e88ad08fe1db42de82df12c2080c06c87b70f5e035432980d710ba0b7c036806700d61bdc4f38dc11b7e36343148963120e27b24f3c0b11c7a20fe15b822505110be63a385ba8407217416f88ad08fe02440d3876d012a000404e806900da019c03582f91b82360467a81bb1b1a3b9c3fc883f040618a469142f988fe023c021801b1c7a0be24f2c1930ba10b7e45687b70f661ebc036806700d61bfc37d82df05b2280c6cd886b121a22d424686831b8516f613286dd12be22b423f85bd016603644f0c47707ce0fb422a45bd915a11fc2de87eb011e007423b84c11397132422a49938f6e25a60c9892b8b9e218e3b083b08b7b21743b685bc90bb22b43db806d00ce01ac50b89690dee27fc11e82cd10ba218c72788b5091a122c1fc83ff09aa272c4ca892b0b4a151428d851d132526563db87af1abd259605880b3056e00a423b495f8dba099445687b700d201b4033806b0bda257c50b89690dee27fc11e82cd10ba218c72788b50b7212344f283f907fe272c28e895892bf099436e85ed115a11fc3b6806d00ce01ac2de899512ca34e44f082370086024c3d58d6712bd2786035806d1b36019c69c876d115a16f423f89e7012601044f049e780da01ac0348d8100ce34e40de89e186a235724ecc0b1056e0894192828892cb09943b686dd0b7a38f44b2872f19ce0a224e6c4d313870c1406049bd80da019c6a18d3d07a634ba17cc2b705f20a224cac2650dba1db445685bd08fe02540068001014201a4036806b099611dc23c802907da17247208d7f19d23b9c3f9889b086225d632f8d8e92cb1db445685bd08fe25864b58703123601b4033806b10c222cc48182cd091a1b7c11b83f90cb21a622dec6ff0df616f4501495f915a1edc034806d00ce26544b586f712ca21ac48688b511b612342dc83f907fe25844ba895e932b22b43db806900da019c37f86fb140621ac48688b511b612342dc83f907fe279c4e689758a3a049c2a54969942e1bec4b446dd84ca1b744ca495d89b618b236ec6dd0bda22b43b6806900da019c4ba86f512ba246c49a88b31c9e338c24685b912560fe41ff89e50b5243b44e549758dba17b4456876d00d201b403389bb194625d448d89351166393c671848d0b7224ac1fc83ff12c236e44af49bb8eda37a24cac2650dba22b43db87af00da019c4ca8ce30916358449549b7899a11da4cac8b31301264e03689d91ba627924c0c76d123525f63ad83aa92f308f4166497592ba2594378896892bb1bfc37a89fe925722b43db806d00ce01ac4f986f50de2258c4f6823d059a21744318e4f116a12341fc83ff138624ac4acc5a50a8924ae034806d0a1214742dd89e0921f064c85d46dd80da01ac36e876d18dd22b63b6806700d622b437f86f70dfa26f4487895c923337a416548ad915a1db4033806b136e1c0437c89651406243e6f48d6c920f21ac11e8d67121d22b63b68907115a1bd438085bd1375241e3b6806700d608f446ccde9059922b63b6895d0de616f44b445ad86820e022c0c5ad1c0909962c0898d0ed209944ba86f3132616f6637886a84cb09942c0898d12322654483806d00ce122c45688f912b109962c0898d04ca24644ca806d00ce) (ReplayFast.packedGroup 6 0x1df4756509f82da0eb2840c201036d418641a81b6a0b7196c3628ff0a083095c34e50339db614ea674c04d19d14086140828aa0030f041c14ce98ede1f442668ce88937133424d4fe580560d247ecc5270ec53f5e1c88c3e89370c8424d4fcf87162d8a674c47d07e60fd43c28fc68937013424d82d519d13f1e3b183a30f9d3f0e1c58b669f831f3c3ad83ac8937013423e802305d2126c152808101823ec61e38bc29a6734cc5374fa98402405a7d3c3911ebb0e2c5bc4f1b963a2c9c59e8fcf16213c0e190815891c7393c4714ce988fa0f9c27a8ce899f71dbc7814ce989621ec439c4cd58fb6194a5e1c7d319d105663e9896a809b0564026494b8eda33ea403c44321a9056623584690bb602240ac8cd5039a072c2e7852b100e0ba411280471785201e4a580db040a201a66ac15908d2063466a4dfba1b205a266ac08919aa0ba41128ef699ab252c18f88069297008405b82bc82b302242ed846908d6064c1548dc70396173c07b81590eb21d846fd83ad129601641c287d119aa0e446f7c38b135d29167ae83d6929700ac4ec804705d101360268a450bb6173c3ae852b1bde252c78d876d1f030a447bfc45d1b753c6e5d78f1b0fa2271278dc5db0b9e1db43ac82910f9e0ed478d494b88d6252a64dc76d1935252e148845d12963572771c65f1dc529166f38a449eaf089434d4de788ba0a446f34f558ea61ee26f3c76b1b7529160268def0bb6173c7aa8a44929733d44a58bc29b9b161c0868201213e3daa5e1c2bd176f02dc0154a459bce1d642ed8a4521a20ed43b5829107222edc78d8bd0976f1f5427985a70c99291652287d11b9a03245db810d1a792ede3b58f4e948b0a443e783b50ed62edc522810d17863d3e76d8f6a97873c6c5e14a459e3629125dbc76b176e3c6e1968fd89bcf14ac3ae87531e361f546f34f1b962226443b5846b164e161c72187d30fa22cf43bd8ead19ea00ac4a5c22512953ab659d8b2f12021b2c4e44e438bb61ee26f7c5db0b9e1d843a98ead075937361c88c2e9b870e446e0c38b172936361c88d7f87162e7a6b3c38f16c535861c78a369a670e3c51d4cff871e2b4267ac42704c61a6a4a7c4f508321152026c94f0099324e1c88c5c94370e4450d494f8faa253a648ca71021a305a520c9051211253e2348c911b1a359c4a749558ece1dac583494f8bb611a46cd830509f20af4329802103ce0302026c16d08d229044a7804d12aa1aec6c68ecf1ace324c3e88cf499fb0e446034cf587220e2c1bf8b8c992711741488add15fa2c9c3b587ab1b1e220c3a483a092ab11a42358955192626143e8839113f1324e154819b0bb633f40158c03884e12c25d5c4f709612556148845d0fa2325442380c987223142026c94f0bb6013467f80c89297106434d40c988ba0322423cdc307223122064c29102da3254064876d19f62f0a064c76d1a9233ec5df404d929e176c148845d0f721d943b8804d17fe3524601404d874e253c234847f057e03242488bab02da005c026805900b626144a58cf51afe043442340c985520e9c0cd894f1482176c235847f057e12c4064841b005503260b68017009a01644c2894b19ea35fc08680c8929f2904649894f0922255427a903121ad32661008fcc92ab32642348d8d1ace11744aa4c9b9a920e4460649c5872230524aac16d0522255476786bb02da0a446998c9b0ed605b41488d49138a04346abc16d1aa9326e3b5816d193604340b68c9b1aab20d464b4d338ed635543d5891b1106240c6994d558ed62b8c3d5888307420cc41bf8ad499fb0aa40cd8cfd0056037c13182e8993306644a7846909ee33f400b8d7f00ae084c0b04bab89ee33f24aacd5d0eda35846a48cfb1755253e4a789549393249c3cf49c599f6290a4aac5cb0f763f5c77b494f8bb612c4235829103360aa44e285db096210643b582a90336176c25883f902da11ac148845d083635fc01580ad1a4637044a7810d193208046ab86251aa9253e4a78d4912a9271622e8419083600ac4bb89c9138a370e3b68d489933043464c4dc1931635244c84c93992236346494dbf946636e61c78a249b371f3c3c690d69b1b02c405782bd004a06726c2cc15071a2d9a6c0c7850f9d35fe07981369a8f0e3451e4cb3967a32861c78ad4993f2b5c1c78b3e992711a42ed8c92993733ec5224c998a7a232441c8c97840206c2649cd6719d132462ed83a719d1319e27b8ba9883612c2529ccb319b218a466948479942325c64c8c931936319c0f2803905ee12fc06288468193328464f8c971926319c25c80c903ca0bdc8104a418b9605b42ed846908d60a4422e806f05aa0b4c24c80870102294c64887ad19ea33f4520869b0ebe1d5c18290ae948332543b68ba90eda34dc5204c95964635445934c9182da0a4422e87b90eca1dc467a8cfd1a8e32445d4ccfb175132460b68cf50eca0a44648810d148333ec5204c919ace325405d8f4d0426324264acd67057a030401281e7026e32466488c9707a632526a3cb231a922c9a67ec2a50332030267ac985129634dc4e04a5385aa01bc67a8d470d3a05b4148845d1aba1db45298d49149e33f45d54caf995e18943158cb094a72ebc5298cfd865a33f464e4d6786063f0c0f8801f018135863b68cfb175d357657f8b031aa31da46a44d47852211740cd82a90056))) (q (ReplayFast.packedGroup 6 0x169e02688b10fa644f42d3890712860e2c51d494388ba22c4386911b0ed6412453049078ed622c422e8a31224628b2458c5dd12d21c4c48345a78fa644f402688b10b4e1174733915507162a4c0388942a2ab0e2c5ac4e6787162e4245bc3ff00e222da2d3c04d11621f4c89e845d07221dac3d58839224604348aa915700e206dc100838b172a2e143c285a71ccd455e1c58a8ea2ab0e2c5aa48b18e1a1f4c22e91410b372bcc5408b2f166a0ffc038865b091a22c447888c30d0a1b1c59e8eab0b36161483c8b10a28311743b5870d2236415e59690498cbe41224dbcce9136d35261ff876b124222f46a488b511e2123416290c692d317744b449438ed60ffc4a1848c9ae70fcc82b48b7821a123445888b7118620e429d8d730a1244fe0b685ce983716242c68c1aa25b0e3c539511b8ed6448a7e0c8f1218d3b2e78f90c699fb0cac1a948d98f2a16b22e1c07111b1170667e8afc8637010c046404d809a44b42e0831b0b861f5c7e0871308ee008c19180c11d960b927e0c0af017a11dc00e808d06420b922e1c5c30fa644f47d8cdbf224a2c1a6dfc39121fd21c64388352938b45041a945c38b821f4c4be913d0b86446c65945c3809a1704896831b0fa625f41e389c50b8644f46df8cd587223ec24e2c5d70e2611dc01180c106461414172883d19a9170e2e0804d0fa644f4386845d138a1dc43dc85c307620d1c1a4871308ee008c89f49c5938a0e447e08de787162e324e2c76b1bce27142c68901071e249c5688ad322a71b1c821431b816202fc18d847705ca007404651518642453e12b82e2a29b20e4448820107620eac0b683b5193a0f5c037830d05c9452e628914987222c9a8a0c74b0a7527163b58b23138a2bb27e0c76b0402379c3d5810d112220e464b81b702da01bc1d782e51abb0ed46ae4de78ed62ccc57b89c59242246c1ff88b511e612344e28fae9abb0c341eb4d43918e14f24e2c23700de0b9a2e0c291009a11746ae87710fa61c342e087b90b86350c8a089c49a871f4c7e08de72292350c59e51498fa644f46f39147872232828a2c38b16b5450e1c78ac6938b27145815141a2821db41c88975182545064aa8975160144fe81286950d3a0fd4131802aa277409434a51398a56066c2e7504f898211da6aec291009a11743e9913d0b821c346ae904f1aa23632827c70d1aba44e488a4d5d9aba44bc67dc76b2276354465045c18fa61dbc3c28d8119f60e8c2e0904ea27b0f0c3c887cea2772cbc4ba8b2ca2731db44ba839118b144de76d853ca26b0ffc83c513387da132423b51318ec20eb2897cb331aa22cf2896c5dd0326173c495852b07e60aa423b8e232257020c09181cca2530e2c893c39116d544961c58b6a9f630e2c51f4f8f87162e0a4bec97d0f9d295e2888df09437162452b498b875607c40cf404d809a262c2ed846b08d224ac0cd81991436016c4a74a1b8646286c12782e29a7319745e1ce1f0d0d286e191802b010e0b924c5c5db19f611a4026845d1f621f4c5e183c50f721d947c78a1b224634e44c551238cba41227c7c3231f1e030272ace551ed544863c78762a23f196434a4f1b84023c6a88ec8f11f5d446e1c88d42a23311f426084b09c6f18bc71b879e9e6b15142a383e71e69445e1c78b84a22b0e4462d49678bca10944b35113871a2e4a888c7670ed22cca729c7d11b01286e50d89909b371d9c3b6899893c716943d2449b9ca60e82064c8d513c50136026849b019201346cd510f871e2e4a886c50b1209442e20c895ea2130e3c5c85107871e2e7287bc02321ed4416292802aa20714f429b83510a6542ae0a790e89b3742ac6cd5101960e43fe1c78ac8a1fb0e3c5664d9b854a02242f484cd21ae11f43c6802307e60fd41f3895f21fa0ea41d387630f5a366a87ec1cb01ba43ee10280c0a15702242f48bc30e263ec41d390ab21f3082c0e550f7817211f24a9c5e9124e24bc46088e912a543d63c9857881930134064849a8dbf231c47a449b899a0c1424d42f985f21cf439f86df208e16ea17cc9351b1e393c17c4ce987ea326e1f3869489370af4014847c8193013424d8ce919360322879c527005543c63649042a1df1d743ab8578a1db106481850b184ae1a5a7ebc3831f0307bc07c819e9b771d2c29c4c9b9b761db47c08c9a9ca3374c7288f6a9eff0e2c5d04dbb99360a4422e89551b753b061c78ad29a7b0e3c5674ad7871e2b5a64dc7711e96326c4e287711e96326c69e87711e96326c1c887711e96326c3b68c51187e0804760878f185e161c78dc5ef202d3b063b884cd21ae11f433483f30ec63ab61a08d7e9a870f0c6bf4c9b8ee211745938b3d1462080478d878f099a11f482c8c9586823282064cce9093601340644bab89e61932423c5850af1032606487d51b360f1c266847d21560f9c27d80811c15032615482a517da0a4422e8bab192a03244238c9b1d5a1db46a48d429d5b1db46a4810d117a363c46187470a723dac2c2858d185215ec0a78dc08193271469e80c9021a3f5c2868ead078641a40b68ec1192d3ab6086876d117a230c29c858d1afd32563d689551efe117464a8ead14620d043c882011e361334857d05908f93f1e3a38d8e9757366c1e384cd0f9211f485583f307ea0f9c0408fc70f6a2eaa855c47d00463e82756c955167a32546ae8ad50b1a) (q (ReplayFast.packedGroup 6 0xd1c33787629e4f146c793519d8bde03246e9519b8bce049c2d2854ca33305b46ef51638d2a458c34e519782da0a4417c51958a1215128c9c3911bcd43b637e90eca3231dc437e8df8a31f05b42dd518d8682241a166c76d117a246c437886106a6401c166518ba0ea2e7a803c06f200d46260fe81c8a25f05b487bc34107860eb285bc34107860eaa7abc4db00e2122a6afc7791fbd1f5e0dc819e836b06d47ab42df824e15320dac04d0bb206d43ed851d0b9e357c87b41b5809a1dcc2ec81b50fae0b7c0da9189009926de2c28ed2836b06d44db8b3d0fa644f465049b7809a243c0da912f0bb21dcc3e9913d136e423c38685d90a3a173c0b6839118b62fc45378c51158231845cf823d22f6196c19590b7106545fe37b869c9c0b08f48bf41b5809a06d43eb85a31c09462628e903ca30f21bc3a48352920f241c1d551858f2a19d43b141b5836a3d5e7ab804d1f2b1dcc37c85e51f29460e71e83aa9c5b0ec471683aca3031d7c1d5517f917a42de43788f106a642dc344499589fe26528bdc071193945be337824b0d2d44be4f1804c836b01340da89e38a3a278a7e7c351059d06d60da89b78dee26da733c66f049e1a5a0dac04d0a3a176448785cf22de3f3c0da912f08ba399a8bcc3f912b145de1c58a96a2df01344878fcf0a3a17642e781b5225e11743b6893511f21c348abd02918b144be0b6845d22222a148ab912f0fb6357e27c8d5ea25f28cc5999111165622f4490912f040223c441b81b103660414162854b07f23eba8abca3302da43dc57b8b2b222b01c449088371939404e3c98762836b0e440da804d121e0e3c51287d3227906d67e7804d0a3a17642e789e30ece05b422e90f7124220dc45a81b5193a448c80950f7a1ee11dc0148023003a168479a50f78fb613046af41b594f62bb4038848d036a42de1fc81050a95404e577807114f93f3e37d804d0bb21dcc7ca4d438f2a42da659c5850a8d264e2ec851d0096011c2a5404d9966264c581804d2026133423e83f307ea350a7e1c6f719d1350e87b8fc2932701346a186f9132644548098cb3009a133423e83f307ea43dc22e876d22463f3a88accb315fe36363b48d8ca1ef1dbc1a0878b0ec53be677c82b6a027404c65987d3227a44a2836c3410765415e19082e8a02732cc58387d3227a43fa659c04d20da1f4c02690f71966360438983c5078e11e406086f922ed32ce026870d0fa644f482b8cb30ed644548098c61173e30fc32d87810a1a42a2809d0570fa644f48a348f5a02623d28a0c50d2203142c60c506d8dee264a82bd0570dee01344c950578fa644f4386845d22821dac891876b126a23e436c838b0cbe2e3a73ac5e91ce93d5e38984789a8701346a14f1f9a7a2caa77cc66f1ead19fe33f8df09b0f0ffc7f04d8587222cba6a1c4cd08f134ce0fe85fe99f70a441d84be58a1a3f8246cc27f11b129261a78df0932733a4266847c92c701c40db48b782da0eba101c58d1709013622e804d0f5e1ecc3db86f70df2080c89e82df116e361458148b7a2020e447338c0c8beb157468e459b91e23db2101c04d0df21bdc37d87b70f661ebc22e870d227a0b7c4b182030b3634cc1c88bf118b622dc560459b8b3628c2101c04d0df61be44b187b70f5e1ecc16f82030bea2f9437c86f708ba0e445338d491491258e3db896313252f96386876b0df611741c88a23157e264c14889748beb1edc3d787b30df20b7c89e870d0dee1bec22e916f0bea2bdc6a48b328beb17d46a491428beb28b44c9829119f50b7e3c28d810e2611dc82683f30b9e0e943b14203834e01343d7870d0ed61be437b820300ce1bec3db845d0bea24d447c8d4305be2f9436c4d43a27a1dac89191569a6f13fc32545f58e1a1dac37b905685bf01c4086876b2272117448d89211a6e2184459883702da122c0db85cf1256074c06883f3052238f416f847712ea0b2c1668137096641b468545a78e960d4a2c0cd4311e9013602685a70bb644e42fa85a70fa645e42c0913d009a3f0c2ed87d31e3e1c5489e8469071611745448b63133e3be46c34f1f83320f1c2e787590f9d361e32e823d0db23c7c6c351798b02169c38a84690fa644f45648977071e2c1c8bc8d808b03169c2ed9139009a17d42c05175872228fa6c6c45d224516062d3917508ba45ec3e9913d1b1a1f4c2c0517b8fa644f483a917aa2fb0cac3c087eca2f71dac8918dc2a2eb1f4c89e84692282264456a91751b020f148bcc3c7018245de27e9172a2eb0e3c59e5173864a1ce282bd12320ad45c62c68b24a2df44b454249b38d3a1a5c21389b2a2db16148b5c4d51f9945a61fc845aa2cf0bfc39c51658bb611a40c989690b9e1d743b08e2f075a1a6c1818499056e072c87c8021206d17d62ed85f4a2c71d7c71751618f2a0e124a7c2370d2d17d620c84f50d2a1d7c4a7805b0be9457e291902c8beb1dc420c84b10d2a1a743ae8757008617d27f0c76b1fc1457603782cea2b70c940604d878cba3ebc1fc84b10e7201bc18686d91b0e0b3a87cc07f21f136ee6dd8352a2b3148c8aac797029e15f288dc4f90ca5412618283aa98cf0c9418e80c092871e4c2218578920f38f42d6407b80f6319a2d3c7d3136e169c89e89071f861db422e89431ccf1db489149438e1a11748248c08920f26dc2d3845d16062bfc458c7692245) (ReplayFast.packedGroup 6 0x44940b681931be62ff2892d0f72249488637c8df8a43f2de46f98b82a427064c86d833b0eea3f443e58ca4912b1e0c1958894a3ff179c0c9851d2416174c4b39212a2471da48ff9122a42317740c9846b242246da166c23d06560b32482c32b0f062412886c32b0f0644326a4c45f1a9146b628891aca43b08dc1ad521b89b63f32907c23706ad47fe22e83150ed21eac43282cf00de246c4798faf07f2483c8ed4e338f1638ca8f5c31507ae47ac8ff8dd0a433197436d4fd19fa238b2731c7591cc5485e70f903aa42b219447b521388d646da908c123010a07322c9c7d10b25483e26a84a89be737cc76c520d882e466a905c5e9241638b41d883ad00420c0c1e390f90181482e30c84690ba1482630e843f0af5481e2668d7308f93bfe2738efea40b411c36c4f2180b63c82901c0290a5948060b68ed89feb179c0c98ff48913117c2444fc19f8222f28ffc2371c4947461ff91d0a3fb1e0c6f851fb87fe2f928fcc45523ef03bc22351f58ed234e28f9c7830ac547c61c789a2812b477404a51ef9f96037c05f8326a3db096c71251eb876a0a442e351e58a4a44828efc52508760fda8eec33b1ec5476e18a8fe8819303242da51c3899611e28d9c25b0d3146c62928762a34b117442651979186414429c5163862a245287fce4f0b6d41460828358812b41d404a4f41a37a3be602281cc941f136c3954863862a1ca23d3c4210d310c4e189830f01551e263c487a68be7253c6e842af8dfa3d6214bc419094d02568dd82af052e17740c985f3141e25544318af7160e2cac59f84db21a634a404a4863a3760a5c0c982af0be6283c4aa886321ee43fc2c68ad72286136c04a4863852e064c4318a0f855e0a5c0c991bb0be60e4450785dd0eda434c87b91251efe451426d80950b0e3d7204ac90111ca064c2ee8fcd0c5a07f42f681cb125602542e84a0f87220a5c0c991ea8be7064c2ee85f2912f132c23b4817820a07222f9d0510dee41fc5078421081e1d841a383491c4611dc2e94297852e17cc590838f236a2b322f9d1bb052e205c58382af15ee2cac4aa8b3d08be2a144cc89211236236c3f7884d02da17cc8b18b3e902f0abc14b91bb12aa225c8dd88171df2465c6f9845f0b1a21340b690510a1a24845f288c707f214e47a0869904ba04148ed519987f22f928cbc58d071e46945634ef995d225dc53b8921126a246c46d88f90fde3be4582916389b60c543954ef988be17cc0b68ddf0e8e1b6240bd1bb160616341c791a515a9044640b8110912f46ec57e850d1242236c8e1816d10c743dc69e45f38dee283c8b1834706924092200c79323bd0a5e1578391052e46d47c7432f8886116214bc76d124222d446d88970a1a17cc2c291971df246648a28ddf08be37dc0b685ed0c4a122424585352362218c1c58a970802117c3b688bd10de0a5c5cd832f12ea0b141a951b18eda46ca8ccd0f702da26b48d8519798a2161c61791839afe26b60a791828be7225c286876d1242236c4638be50a720fe40828109021e465c77c91a5233217cc5518a971bbe117c6fb901f02da374c2f68abf23ca2ac22f9c76d07160a5e286892111b6069c1ca8b5b135a26c48d78ddf07f6117c6fb859d02da17b42f9886302fe2e6c4138975052e1f8a8ccc329065647748cc8b5a9df31db48dd892111b63be40b691eba1ee379a8cbc8970eda46946bf4897a376465c89244078fba225c20351e9846e46a63348698a34b1dc487b816d12422f9446d83f923b217b48d291a8a3cf17b43e751e58b3a218e82884430f261b0c2bc8e3d10c5478e3ca91dea3c337645b451df88861b0a7e3c45f0912123431282c51f8e16d28eed0511c5e38b434d801b23b71edc8de51d98a1a16da77ccbe31df230cc6ef8c50a37b07240e680d5011d465e5fe8c1517b2117c8c8d0f7232e42da8b2c50d1bbd424e3a18fe0941f414471786968f7b097434e42af8f7a0abc32ac6150ca90abe37e8419141e46443de9165055e1a543af866f075646f43e29092a3af104c34d51d58efa1de45b24c038bd21bf40428c02a2cb17a437e801d010a109c88c50518ebe19bc7164ef99866143460347bda32217a437e8ef9032645943e283ad0ec21d7c1a485d30f7a021421390510399474e2628469094d459637e916512c13be620c8ef8a3a3142c7f051cfa36e0eaa8e6cf8d02d1472e02b81669df31bf48dd8a0f1df21bf42f480570042283c88c91cd0376472a77cd1910bd21bf488c8ef9010a1d6c3df82af075547360b081bd23971a543af8e2c9df317a437e9119239602148cf91bc809b013479d42af9df202dc15791bca3971d743b0852d0d36063c7174e5b8bce049c72d87eb03990b7e2f3858505bd472632f86daa38f1df43bd8acaa38b04cc1ac51c3962e2bb46ef8b26a3833e340b051bfa36e0eb28ded1b70056063c71651bb883a466a8dcc0b30c4146de1a38349005546d61a0890787861e4448351b3871646ba8d8cddf1db22f7a8d7cb8316f22d6c5cf91ad8bde37da8d5c6fd0d29446688c84ae9fa7097434c4bb78ef61df45b747bd8326464423587bd0f8a3f4c5db8e48a3070d041e1879123060e228d4c34107861e4414fc3ab053e1d8a8d2c76107860eac18291a4a34f24d47278ddea34b1d843ac87cf07561ebc77c51a38ec21d641e18382a3430f9c23b519f8ee2))))) (q (q (q (ReplayFast.packedGroup 6 0xb7e19d9188859b0b7c166834120ea464c1668341067641d478f82df921e0e4448782df20ea3ab416649c7824e4032487c2df059a0cec83a8c9516791196455846485bf482c4878391121e0b341a0833b225a01344e3890f059a0d0419d8d4905be450a4e3c2cd0ec2064c2ee804d194a174c30c8127138d16e636c90470b71243e0268e5920ea243c166834122ee243c02685e70cba0b3419487610ed238124e3c5e70a96073424c89c6921f01342f382cd06761d8483a8999235e2c8448781930ba618648ff8127138d0b368e282cca16b1e4c3b18fc78ce642d279dc6f9082e3cea166d075059a3f1c8da8de68ceb19d413c86c2a38b0e447e35185a30a00aa8cac277051544be1fc91949f8f01341669075238a46d478f4f8f8822152a166d12f05991f2e72c8b02859b0b348c48f8f0b1616347e387cb009a39645884fc794f2396453b47cb859a3e3c3e59189009a396416fc65d0b161da416f920d07f2248445e8aeb116a236c4788fc70d113e3e3e582cd23121da48e3892111b6013472c838f15aa3e3c58851c7a38e482e72c804ca38f46d43e582cd231201348a1c773238e1da41c78acb0bde14447ef8df70d96450c5668ad6954b162c2c68aa4a25f0e4416647cba36a013416691890f963522166c04d1cb246d41664f8fa25e3b62166cf8f20ea46248d7920b02da0b32905c5af0ed20e2c90f42cda0ea46247c791af009a179c1d8829124022b041668b9ea40319743b48feaa35f013483a8769167a2c542f785111bee483457b4f8fa36a46248d7804d20ea1f2c7c751af809a41d459087cb83260eb43b9851d121e1f2c7e85189a38a01328c1c5911b15457612482590055456e3ca827f0ce610f43614e778f2e39da8a4c6f9096137ce2928673202526b61ff8581218d013602680951be626b48a2d1dd21fb0e445914df3935a025402690fd1be646d4893c38f15a30e445684df38b1a02548da8767117a0e3c19d91271be62dea893c33b242614248cb512387222bfa87ec38f236a2d8a4d6c04d20ea0254606809520ea47745998c490ed6248446d85c1187237044d690f7240230a287cc3c31b8117060c990f71b81013602691dd0b82452432e8769072243e469e45c1809a170483a8c510cba1da487e8b2b0cba1da46f390f9a1f242da87ec5c721f30a447f545c1809a41d41e191dd06cf379c595404d8b824774026836721f21e3c1c8838f231a29ca87cc3c312f30e44896436792f201342e091dd06ce0e443c7918d0b1a1da4480892722a60e3c56a8ec10e1a2b5c3658d3886cf25e402685c123ba19541da83c31a920e442c687691202249c8a98be507fe0e3c5638ec106ce1c3456b43678ed22404446831506ce0f5a6a4c39121f901362e091dd20ea013454289ad22ed01368ad90750b8225e48ee878f0ed2462445e892111e2236c8938d49224643e411e838b1f5e0fe44d69125135e46bc2f486f9009a13d43e9861f1cea385a87ccb3f15ee1f4c56687cf0eaa17b487c83aca24f460c59e51238ed2246c430878f1a92449c11e8dd1052242dc89285e92245449e6a4865d062a1da42868af706ce0d848c68ad886cf17a418a87691242236c48d8861117a230c48089130a1a07f48a28539224e04148ae8dd886c3240444683d706c20d9c6f85189a0ea19548ee878f231a44328add07523ba0f0c8ad91771509456e1e190750b8219544bc91dd221a35fc1e18655076a0f1c1e291890ed222f48d788f10cba352489286f922b608f41c58689135e0fe477f87131cea03028adc7d3133225ac389915aa35f3dfc59f519187fe431c36f90a0a31344348c48d7f9afe2cf28c4c50d0ed20c5449089011236352446388db111a21841eb81fd224a17a48a28539224e041477e915d839218a487c51458c56476a893c5390a6e0414341915d214d44968a28af6a21b3e3c59050f982da47626f9c50d232d34e63b48901126a34e448988f90e520b0490c49798b8241d44bc91dd21f21e3c8c68df2a1f30f0c6f9c38f224e2b2214dc2ed053525e62e0865520ea2ab460a8bfd23ba2c1c11e8769117a246c478886107163ebc5b583f9216e4644148845d08be25e46e88bd900de305c2f486f9095d2b363e99220902f0a4436d45c1a3ba205c83a85c1159a0e448da907523ba205c2e08d3d159b41d46288c2116562b348da8b8c959b142c32e87690f0642a240bc817072247746f98817236a328489691c7221a16343b48921071e3f7c46d896f159a2b2c3658d491db22b5c8a1816d21f144361c8858d032643dc8e3838f1fbe2b2c365850b15ae3f8490583ff2285205e6f991dd20ea443440b91250b0e0e2c8da8b78a24b41d440b91b50ed224844638f8f0a1a14e4082838b16f2487c8d785ef02da17a48c49016902f1da45428b15164234a459e89210bde352446388db202e476457b8f6b03fa05b42f48816a21b37cc8ee9075032643dc9128d7f20ea47746f99225032643dc3b4865d117a23c4892823d1562443454b5125a0ea064c87b85dd1be6431c1c58b5b135e44943b092110ba548960c990f70ed22b6458a8d29167a1e0c285865d1fc237c41ff8329224a2bda87cc7d324421d542f483b1075a0f1c87c87131f413f063b48fc0a4471c4c310520b8fa648843aa91249be741d48ee8df3236a36fa892c193241537ce3b48bfb160e) (ReplayFast.packedGroup 6 0x49c70440b980b2015c0188d4d0b4a057c4e08d630a16015c02c8ce50196161402d8d71051a4a5402b805919ca016c6b5907513f202e42278d6907b61ccc4fa8fcb0d9611fc83e403180b2015c02d8d6b19ca41d44fc80b9020a00c40b385850b4a018c4e087f50a1622646b8828d252e113c6b483db0e6627d47e586cb1ef14a5e02d929588aa0fe47f047f18fe21e7a008c55d00214a3690c823705220b8a92fc9a30f2a41ca8c5c3f9228b135422a5031883a40c288fc54f137e27442c389f8a2230c147ea9068902b077440a484f86d2213a352c0890d4942a62ee91449e77179479d4cf58e0233d2820c6ff208135ee37e8d7a93db1bcc4f64f3d8bba497a733c6ff1ccd3a8e2ec8f3c915b1db488847a18bbe22b2255c76d215112a60288ea280bf12ac3db84a88023017c71389230022000c3d04d999b32013286cc4430b3a1162823c32104a60a3a6cbc7691201354e3ea85d7251926ae12983568c6f1a548b790248abf16ac5cf839115aa16a42af84c70c6e13fc4d581690f1a1e3c86c80bb0e4126ae280816902d63d1c08c829321a218440ab491182ae0cfc1ac455f8faa157c4888b9e8abf26ac1498b750c6e1f542d486570bfe175c2ef85e30bc217b45bf8b67223e28ec5ac85110abe230446a90a10a7216dc2da81a90902365a2afc77b119a157c21584589693184432949ab8c6e1f3432547d981ba3b0a31bd18b1aa61f6486881eb0faa0c2c1e686371356084406084c70c9a057c6e490468fb31f645cf87670c1a2dd43048b7f0a22183c30889ab07222b5410682111476030494a816d02ee2d241e290daa52b2dfc949c5ed1c091f6631d8d530fb1431618282cd075e03fc0cf4e4d82ee2d226a9c9ab1aa62e7410482110c8536062d090c49aa71d643bb878f0f0a2e7c3c68b970d92354c49388ef0eb60e4456a8357046e096c42e8b909aa71e7c2c2911f072243140968ad4910b0c541eb46438e26221231bc5df16ce1dac321863703fa1f549498d81076a07ac1e68d530f921c4c5ce87ab11220f5c18a8e4d15262e7c1c88ad52523094c7124d818c6e177c5b392930faa26ac14990d11b022dd43bb878d173e16245cb82090422030438992909aa718dc2ef8b67252626ac6a9529386161f5414990d11b022dd43bb878d0e2a2e7c2c48b9725232e743648fdea51f0bfc7de528d8c12194a945c2010c5d447e5b3858916e941c60a7859d02cd0d3e45e88c30a723f841a783f9223e37c27e9c34506861e54838866922b640947e99238a51348e49215287828e0e12942c14f22aa1d846d752838eb21d6c0815265a36e00ac08b818f0a4e499220ac66d082a1a52940c32d148134ee057820b1a7534f68c98d3ca38347040e3527f8f2e15fa93ec37f05061a5c93dc75f0eae0e0a93cc277046949de74987f4a4eb1af43b152738a1a14ea938c7950d85047e8db811ea4df05340b4526d8a3a14840d2411f8bce376c08f802aa4d707ac0e352698cde3672933c02b031e46fa932c149020546c63cb91b0a4c7063c930c1171e593f667ed8c2e9e6f0ce47cb4db785320b226cfc7931fb1367637b86969a7f3cdc15a4d3b834a072a69ac1f907590b1e1638db71a7e0b146cf42c79a6a0b041638d3a9a6b34d41618d9ca4bf064464d503f8a4640fa4f2c04b0d2900e601c89e48577089415d525d853237aa92dc1f1034949661f3802aa4af491454252558ec20d6287cc7610ebe43e24aac76d12a9494e23584a6a427177429581912426225c2e9510189f64402909c5dd2426173c23b81911c45494627d910117f9493e0c685ce823f48cc08f818f020605740e4524d8f2a48e43b1524b87ca48fa924c385248f03f43b1524595ce0a6459e52438f2e3f62920c6970ebe0d5a08ec11d005548fe19e833f005548e61a192389d8f0114763523d83ee05a291dc14702c548e61a2802aa46f06ec07c81608313062408b8205038d48d63cb8527068a1d8a919c5e71bb600ac08f85469b33178c6cc5231839e073410281a4a45f0224807522d87162d32915c14f06fd48a6092835ca44f1d841c05225841a17fa07ac0f501ee1d8a910c345070143ee10590faa43f072c0af81cc8d4b17a435252138bba1732039c21d00e5326e29585ce92570ab464d81930bba24ac908c7cd075d326e33586f5055a1bb42669211193611d2908c6f5055a022412b82e6a4171f243b151ff8a5211da584c3911611471e2678458a38b143470251af887611628c4c6c70d962cda8a2c1930ba5450e55f823d167143fe1068656841f193432b860f041d43e61fb91b691fb08f457b44f189e223f284fc65d0db1412627f845894eb0e4453a504787222b52543c38f150d40368ae83569e530e3c5b24f1f8b5236424dec5e30b3208344de4ead958608f459f4e05a1fe24d26efc5a908b53706743885c9a730f1c0c583ac99ff23cc42e4c95809a1f542f1820d121f13cc79444fb8a1a14445fd44e98d8a34e2166c3c52091025627d84e9018101361668095009a41d48a28c48920f411c6ef45c198360b7e2c58bf4809b0b7c04a82cd009a0d0419d912685bf0b7c1c8804c85bf241c02682cd012a462467f404d812a0b3483a82df166601341a08dc0809b0b3483a809505be170461c8b33009a243c72c8c28921f1db449a8e4f1db243e484f45c1812a0b3483a85c11665)) (q (ReplayFast.packedGroup 6 0x16540b352b5804e14a441492b50b990b4e16982fd076207c40605331a65e0aa48e7532f8056066c8df532d855a27fc995c2e701ae0232994c25305c54c9e08293249bd337a416753258b3a05aa991c3ff207531a663483d518d54c8670f885ca62f4c5c583531f846e0a3a98ec38d171d4c6e3b887752633462459686c916614c5e1ff8af6a62b10fc2bf4fad819e03346604271842e09c22cdc3510b3622f2743c32112d538ae1e583c9183d146628c8014995f3a1c3424cad8f6a1eb47d680c08c571614657862b195933463da87530ae638ac7c692ad0ba518ae313862b19a1126624c8428a6271274787531185020a12987c65b1fe14c361c78a3ca61714149785309821a297a982c7710ede1dcc98253078e9e1d4c0f681e90af93eb63058faca60b303460b93038d8a304a980c7710ee64c0436486cb18114c063b8877325ff302c3638c10a5fb1eb43d992fb8a0645ca97cc74f0ea610fc2bc84c508b1368e18e827b051936463da87ad0f6613fc4dd8da31b214bde2818738a5eb0c2406052f38f6a1eb428092f18422195a2dcc45f0b714bbe1d482b9053d4a369469028a5db01f417452eb8cba12aa89fc30d227d07163b981c491b30f0c46c4e79905242e42e649c99cf22722791c65d08be3c8a974c2a907614b9e0208092a5cb095c971c6ff0d2d4b862f284230a894a26944802aa51f134c94752df88de258296ec78f0c3e1f3a69ac1f31a69350e91c8d42a5b729fc570829916694b663db81caa5af00a4010801b239d4b563658a60a5a7146c3cb814f0afd38e63bd85ef1c714b462eb85e3033d497e3db82e4953f179c92f4485890a0b1454f49d78a36275a725d0790a16392a967c6fd0d394b362f3854aa5970bdc13952c988d60fda913c759244d4b1e39092c589a61f3a961c5e50a994b0632680dd0ca14afe3b58900a57b3f5415a52bb83e20e9c16e52b987c212ec21851a181fa055a260c4c123414ade198839ea56b07cc0ce52b38d22256a42acd111a06341468588551a1943e687c83aaa5633b441698234a55f310c604858d18b14ab626483ed088d4aae421843125530034009893ea54f0f9c44b52a58e4e118c84f52a388de20a2950c5d70c12173a94cc38f07222b1a797c14f02d12a86096835c8c5f17bc3174a9d861242b254dc04b1e5e099a53ac6c3247239da3c5d07515461e2c53a4a87896a13824adc04b04cd1e2e3c5907515451e2e3c58a868f4748fc015811906b11e2e94c8aa30f16129473580470f462a8419c895b1ab22a6c3628a9d22b609fc8ae8ce307094a6619c8d5915361b2c94c8aa08d8719cc22286c2a53f1b2c94ec7691fbe1d045e1529b825a16942a452999eb62a8c19c895b1bfa2a6c3638a9d0f2a09fc8ad83850516051c8ae4dfd8dee096c8b78dfd0d2e0d6c1f58049023200aa94bc1331cd50fd63ae85cf0ba60fd444b52958ec21d6c2be4f378eea3cda946c4810e4d497e6ed8544a3e3096c25251e788e617328a2cdd5050d44fe32e88f312064a34343511f866232741db882f10f60e7a873c04b24b142ee5cd838b167142c615882a5009941f60f3819c8387070c3dc47e787ba00fc3f3507786d239fa7d1c30101813de625d83e1085d3dde0ed813c9e8b078c7bb4def81b2130424b808d003a11d26b8c6f50cd642c24fcc4db1cb925ee3788f4492ef37bc4bb907513f225ec4f5805900ae0e2c6b889ae9bdf0e444bb4d71870a1d846b84d778bb242ea4bdd07512ee27ac018911f00b2015c1c8838b13a226bc83b837f070a26d41da8761065225ec3b68057020a04340b0895703fa405c3d585ed0bde220c4f489a30bba44fa4bdc0591ed6232443a8353046e0a2a4bbc97712de0e3c83a899892ef27ac02c8057070a1d844bd89771ae316946b8497b92f600c483a89990b16366c02b8edb1ed641e408283f902c23e8c0fe80310b16016c8a286329ae3015c0b489d51c1135be1da91e69ad71fe47734d6382da268a655c193226127e61c889dc93df1d6c3ac8193195632924f5c9eb0f0a26643c88dee93d70e441c7879112dd27562f38d76938f05dc76c49c1a11e01324dfc5e7138d268e196839e930b169476946b1883a41fa1edc13702cd02e63c7805b00ae148c05c40318062275435889a30f2e41cc4df40b98c2a160a018c0b9130a00c44f786b124bd02e601889ef00b601641ed89c1134500c64f580b913460164018828a93d741d44fc80590d8e27ac6b189851ad3096c1454d638172268c1edd075071a27e205cd07513f202dc0568059051a0a2c1ed832704a602e21edc05905160a3400b802106420f6c4fa826687b741d412d83da9a9b016402b875f0eae0e12672c32d0fd927d602c80570672222e3c883848d6341d41c789f8806308dc018907513f21dec1b4838d130a096c4f5865b0d0e23b4479888b125a1ac42ab91529383015c87348cb86521fb2018d07513f202e44fa907513f200c40af8ce523e100c646589f50b0a00c483a89f90ef6016402b8161020a04b44e0850b0a72231c497828b071e1e7c1aa89a30d4e0e143ca89ee919741d44fc838f20ea27e44d188cb0172339602b81611ce23822465d07513f204141c88985025a232c4e049f580ae05a40b389bf024a38224dfd07507b727e405cc391130900c62a7907513f2016402b80311a9a02e40b48d6f137e) (q (ReplayFast.packedGroup 6 0x340a9b7ce270ff23bb29b6cd1d03f207b42418d068c9f1fcc40c864e9d2f3a5c68253298892344a2fac44b1a2500861158d0d0446342401093290d7e074c2fa8d14a653153c0148939248e345249cc4d1088d210606f84c71e151a8e06d82a0848700cc69787fd11761fcc44d84cd09a6345c68e8eb31ef2154c2ae85590d461a8468d8d03048624e40ae8d06848702cc0198d2f0fea210417d8c790e461b141938df1057e086c12152f59a064b2e1bb8d40a49f01641ba87631dd203f46ed852ca2970c242688720942f0d94681481d8732061a005c1e100a20db4005880b1d7a212c007827480170024005881c8d7b340c10cc3771a21074e66d8219046e1afc68a8d1f0d3e030c05980331dce204c3f987f50ff6345c42981d3108221a468782ed05820a7412183170daa1a0c39283e71a32124423b41d381be34640e984b70d7e34520e9c0db1a0e037c68c80c3015e00cc34f806b18f6452c68a8a170a9e074c17a8d110d6e1af40eb8d03248f15747c341d786ee055c07d924683a7013c49e88a71a06074c0eb8d051a220ddc7c6514b81be34640198d2f0d3e1fcc74a914b23f71afc685514b84320bcc13751018f9a34426bac54f0aba35d26c1c1d91a0e360c66d414191362064880835f06ee050468151019bba375468a90918d3e10d282ac5731a39414e06188549efb0e9c0fc8f7c91273cfc685480d8daa0af226fcda11019120e1e88d1088c7037c68c80db1a0e030c05980af1a26120c77287f30ffa224c45d846309be16bc31186290c4234727b2c4311e333c6477646b580d60bd440545c58296015c1af84b319b6171435a8f6525ea342a2e2ccdb013602a40a7835f0b8a346425b84b51a2a345c22592ad1a261a7c35f8ee51a161fcc74a82728b8b336c259814f0296015c63d844d1a2a3e7c25f84bb1a3a345c31c90530c42342c3c887c10b8a0dd418487630182413437286b709fa4b1a829c4d502960d7c7cf8d111e0a015c7d58f649e230bbc1798d0f1e2234327cfc4bf1f0f1f3468e46b5829e05ac04d80a71f56036c25b84b50972343c68a8d171a3a1ad49564f65813602a425980c1060a343410e8f6504d93c161e88d069d633ba47cf4daf80b231ec02e8ee71a1200b4111803500563ba46894da18d4e347a6c1cd0f01a600cc77387f31136134c2668d1d1a2e3de42ae85531a06057468d4d7582ae340a6adcd0707aa343a2facf9b0be935061e78d109a5f033c7734d2d85e23442271c0d30e4a138a695c14b07052e9603590908983124426046b58d3e016c35f8d0b05de1c7c4048d1919b62e9435a8d16974b01b425a80608d6b336c35f8d0b0d3e07b463d87cd1a222e9468186b506da344c9658e8910092e96221869f1a560d7c7b292ca909f213c6814097812e21567768cda8d6b0f9435f8d030d6a225c82a86d50dd21f3442a46b58d7e342c02d8d1f251e343c177847f0922346406987250f9a34440f086bf1a1607b463d8d11174a341482a86b51a592e9668886bf1a160f9c0f68c7b02da34b42b986b51a56225c38286e91a1a41b41cc8ba49a5b349466d46b58d6a016c1f3841b082e110c695924d01fa17142964d2b82ae414c07d82209a4b3c146814d2187a63442677c3d51a0d33760938f4c996b151c4ea8f4c97930c941474baf8f220f0c383918c818f1afc18484d1018e2ebc223802907960a025ddc6fb06424ca25d7c0c703ea07ac5d1c59d02d1031e35f80c726d64ab2584d0ad051d2aae2bb8762927748e46d74485829a059a1f1c7970af90e762ee924e818f1afc268936b088e0fc47c387d326d61afc18484d1088e00a41408f5b06be3dbc1f8907f003a009c057842b04d21c8c3c887cf03ee07b40f9861b0c2241b49b6838302c205a41948339020a161422685a50e7204dc14183211ab6069c063805f115a240449a88fb11f212141ce83e307222eca242c9a90a1a142c584910087c70e741c88aad17b22ff47fb8c0c873b2c0457f8b07058b196c3bc86b2818f017c45681f303da07dc2f6893b17461eac441890111ca452c80b83d10c5a0e7416280c7090a0f8c67742c59b4244dc1628aaa97472ebc5dd8bc923f62e8a49dc1f303da07dc65a893b19ba34aa66fc6c71fbd33766978d2d19ba00fc4a0493b81a20f4466f8d211a8224ec6924d5b8e660c84047808b1a8b17a42534cb59a620f446a240c7818e356a49dc0351d61031e063893b006a3ac465a8d749ab7356c6c1536d8d7e0c24268844700520a043c88f6f07e241fc00e87b30df61cbc8fb833904ce0a3a9b5c7d325b92a1e1cc82a29283033c4a08a86a6d342f462c5367809610a276ec0c51db9126602287710ee612629b2c049026d12661f38498950f120454353638ff2018a9b0c3b103e20eaa9afc2090bfd4d761048650a6b707cc2df81a0a6b31d8c1d186eca6af08dc4ff535581fe06729a9c2011ce54d462f1820d1e3d4d3e3af83b0a59f1064967534d86620edc7ed534b89ea426a9a4c4db0c650d3e285834ea68f142c2c48538a68b248441b81b0a687178c7a45341883a3c9a902c45f240a16d299fc7011bf14cf613f828ca67721ec6eb53399ed62304472928aa1cb14442db49338eb64392341cd090d06344a44ec933113a27ca99bc5230ba926ce37e89b2a66b094c91449098eda144422f890512121b62999c11b0292) (ReplayFast.packedGroup 6 0x1b543b1846707c234542bb893889c73414204849388fa11dc2ed85ce8813014c36a86e900e701cc68642f598f60bd468e84bf097a345468b822f927208bc55542f598f60df468a84b71a320bd425d8d1685eb0bd427e8707112d0df62b9893885ef1fe407c8d0503ba01a400881d71a16014c17580ab003e002c259905301810bd639082f38dca1f1c3b142eb803e002c06180d10182131c68c42d18daa09cc68642759f1209d2139c3ad0579075e0a381d6842f1ae4360876283af31ec07e80fb004a0266030828080bb119c1ca880c80230bac02e80250022026438b828081330d7c00880a50132038c0ec8d0f05e234441bb8d0303ae336a0ecc00b0506342466d81ab108234620a1c027004a1b7435f86e5068a490c49c40a3842e050a02ec01105d6038c012805d09a2134c2668d151a3a345c051828106be0764681855d1e8a085e7148f7883b3009400882eb01460a0463d80f901fa0df41bb8d11222207620e9c34501f20ddc1d640a38e3a017600882eb003e009400580c100ba0af468682ed1a1e027c0e982831a11027e192872080bb0bac00f800b018200440138019004a31ec8db805d00c20a043908325078634b468740618d6e49d202ec027003e00648db839500220bac071802501fa14ac0808d0308fa341468b805d0d3e1afc68a83ad113a3e1a02ec281078641a4836401181320bac07180270032007c012800b1a160bdc17782f31a22343c68682f51a32027c4ec8d0719b600441ca91b7074e341403082b7217e0c8c68487cd0e4200cc68e87c90c52028c295847d1a2e017493b89f281471a7c054809918f61d8c1108d151026339c68b847f2099018668582f71a223e1c68582f31a1a1ba468b86d505ee344400883a71a0a0e541778d0f013e336c00f89d91a0e02a407185b113e6209c41687f71156119c00380608023342c1778d0f00160bac04f8cdb05ee344400f89d91a0e0bd468c82f31a1a02a404c8027004a31ec15e86e7079a0d1492187cd04e61c5c68e80fd1272340c0088d14813f342c2668d1709a234541f084d31a3a0bcc68682ef1a1e0bdc68880a3013e0bac07180250e320adc15e82d1072a0e9c6848d05042e27cc41387e30066336a17ac00b098e3c42139c7c90dce1d8a117c4cd0dca3f220ebd36f027506ae01980d10016347c0d58ee71e161fcc06d88dd03ae09ac68141d79a0e075c24141d985ea34320ebc309001631ec1bb87cd1a3a1f2425c81d90c5218042a781d7045e1adc140426b827205820e8c3d101b6341a0d5c4d104863452076c7cd1a4103962718d1e81970bfc761406181963b9a010c06b0582219a007cee51a25002e0078d19001612e49b6400b99b6003c68c80d10042342c00580690002002468281ef03e2340c68890e10ad1002e0078d1901a2002c0108d0b03a2018417b8d1103ea07c46818d051dda1fcc40c8f8481a3033c66d400b99b6002c0108d0b05ee09ac688936f26e1002e34f800b1a36102400082728017002c68a81d10896344c01a8f1d00d601b40348d0d1a2e341495690d703e24daa005c00f1a32008468584b70016340c0fa81e91a22341c17b80d119b601d66d087de8017003c68c84b70042342c0e880751a0e0344005855d1a3a07e40f98d111a0a039417b836d00d212a2005c0ed001e346403a8d07001634440fc8d1d0c5212dc0e8843503562282076c0211b42342a005c00f1a3201d468384b701a2008468582f71b42002a03ac00f1a3212dc0108d0b03ce07b40f58cdb1a0a347468880cf0aba24da007ccdb1a3e0084685800f0196341c0f481e703d6340c6828d1106da3a5c03a8e27000a4d8a007c00f0042342c0e880ed1a2a1a9c95582f71a224dbc84e40ed81da345c03684e51a3a003c2048d1b09263b942fa449380da008468587f30fee20646518d1103ea07c46818f851a0910260108d0b09ca347477687f30fee20646518d1103ea07c46818d050aaa03947bb40ed8042342c272800f0892344c77680350fe61fd43fd88231132238413982f305de343468786e901da1cda139c0211a16014c0e88e9b00d234140f781f104e503b6221869f0892344c2268d1b22662fb423f84f3092643b407682250d061b3c60d840881db16bc0e880bb057a0e540cc8d050b9e061c3b080ed075a07d468148539faa0af2007c09b09ca347425f8d15001e3e4a272c0211a1607440fb81f91a06420c68842739a4a3442007ce951046206405480211a16214c34f889f04de09cc6868215001e1394681836d1a2207ac0fc8d071a3a248c2aa844d1a3513960e880bd017607bc0fb8d051a3a12f468b83ed0dd20af423e839509c9214e40c88530136008468581d119c234445438d1d03ee420c6814ce183d607d40f881f91a0e340c0728d1d124612f42a792ad1a2d2a1e04d80a90042342c0e880bd0bda12f468b83ed255a34940f78d051f92338436a8d0d043a2a1a073c7b70e71008607388190042344478281e9142e3a5a031c0cd19b50086073881900c607440fa81f1213a340c0728d15027a008436e509d83a207d40f881f91a06039484e8d1c81cf1fcc66d80651a1e0a0c0738d0880c7336c03182831a1e03347c980630506343c1af937280c7336c1af8d090066018c3f9881926e234441af88191e0a3a5e0f481e71d2d4dce40c8d4126e307d40f88e979d2e)))) (q (q (ReplayFast.packedGroup 6 0xd7c04c400d827a342c039830700a6340c0f180051a2a15740078d05020203fc00880e3004a31ec7a28821114a0bac75e806b00da00346868d17086e0e9c34f8ecf05021bac1bc876280e7007c00580ab1a22001468a80e300a6340c0398f4510422294753813d1a16078c2ae800f1a0a03fc0288011004a3af435a800d1a1a10dc180869f05021e441c1413d827a343c0298d0303c6001468a855d0022038c17f82eb1d4a04fe0078d05004e0094035806d1a1a04fc68b413d99b6018c09e413f899a1ba415e819b08f904f60298d030022078c79f405d90864aa421b400f80ba003c68580531a06076c00882ff05d63cfc66d405d80a6340c0078d0b06d2343c02e800f1a16001468a80531a06007c005813d096612dc0608fab19b6247c683413d9a1e04f4688806300a6340c0ed8069000a345400880e3248e3af209ec05d00c6003c685813d000a34540298d03003e002c25984b701823eac66d90991a0d0176031800f1a16014c68181db000a345400880e3004e02fc18583051a2234341b6839900ba04f40c384bb0b5e345c38d847c801f007c005800f0157030c06880631a32032c687400f80d2014c68181db002201440b6800f027e02ac7139283000a3454071802506120a041af83451e8a34743e68382827f001468a801f001612fc25b8d1d1a320c243ec8f251ab5003e007830705d6014c68181db00d2001468a8051002221543f98f9f114d04f60298d0300d2076c04fc0e3002212a2007cd11000a345400f800b0612003c25984b7018234647d580df1a0e3484687400f80a6001418482eb0d3e340c0ed80691a2a0144008880f10222224452807308620f8468b8815077a34341ca86e91d9d001600791fb00a6340c1b48004801f014c68180e3004e027c223854f043a346466d813f014e026c09e8e8b001d04fe013809f043a346466d84491a2600d402984470a9e340c071813f1a3a078c09e8e2726c504fe10e8d19013e00140298d03003e002c09f8d0f1f3a037c6888f0b06da342a09fc21d19b6014c681801f00c604fc0ea81e11a0e34447d58f9a843b009c04f84470a4e00141af80531a06004400f8c7b043a34742b38571044207540f081db1a0e344468289d901fe343c3b18f7d0cb2343466d8d1b01a2135463c8d1f08b63bb439283f90ff621a44708317058222f4478879d0d121b4a110c027013e111c0298cdb01a2153c68180e326de04f210ec0d100a6340c0f184b919b604fe013809f088e153c07cc0531a060044071813d01f23a9204fc00506be014c6818025017e0a041b48d0a800b134409f8e270ff2336c0028d0b013e077668780fb80c63bb2007c449001d027e0058c7b01f60bec7858925013e3462002ccdb027e389c3fc881f1d0a00440a180051a1e026c07d40058022001477341438ffe0016002826c827f014c681802718f6050c0ed8d0501fe04040ee80531a06038c2a7813e83bb0884223414380a6340c071813a81f70bfc0298d030022038c00f800b0182030c06d8cdb1a0e075409d84a901f3389c0008d6a813f12d468b86bf0286027a039c053142d0176413884b043a0db413640538022038c0138c7b01f203ec07e8d0500d2017403982ff06160c141848d0f1a22343468580630732014c13981dd1a2a0df468e822f1a2e27cc25e8e9083bb01741848d0b061634441828d0d107601741848d0b00a603e4682830b1a220c146868399043a0bfc687806300e602fc034801101c6009c424884b1d423a4c40582a3030e12ec36a81dc84e701741848d0b060a343410e82ff1a1e018c1858d11017e03e468280fd01f6004463d869f0442345417a882b04dd07762d7847d1a2d075e1838d4080e7017405880f91a0a007c0ef81dd1a3a3e6c688405d803e002c02e80c1018601cc68881d71a16014c07c8d0500d203f407d801101c6009c0128c7b0f921f343b18d1d03be09cc68b84bd0b6202ac40788111d32237c74288ab13e6180c1ca854f05a20af46868f731cfd0b4636a867108ce24e41f08d1484e71b94249405d80ba134468a405d83ae342c175805d1a1a0874259805301f23414034801101c631e426984cd1a3a345c0ef80ab101624fc74c8eb70d521aac4f98f7907363baa02ec0f91a0a01740ef84d31a39017625981d71a16014c07c8d0500d2004405588111d3222ac25980e3004a134426984cd1a2a347468b85b113e60f8402e407383ae342c02980f91a0a01a407d801101c600941da81dd05d60bdc74c80730966134426984cd1022345468e8d17115616c44f983e107320b44233407385ee3a6417580f91a0a0ed40eb8d0b01fa03ec0128c7b00e61a7c1108d1505ea09cc68642f583ba00440718027043a0e645d2889f030e12ec42485af1a2e3a8423e86d5054509ce38b827280e7007c00580c105ee3a6417580f91a0a07741da81d71a1603f407d80e3004e009417a84e300e6345c20482731c3634342d7881c80e7009c27182eb01f234140ee81d71a1603ec07e801f0016030417a82f7110e3a641da80e3004a31e463d807304e634343e38399102a1d8c0c3836f06d619642d9407380a631ec36a87c70ec61b9c03944e385d603e46828069002207740eb8d0b00a6009c07d80fd003e002c06082f5102222ac17b8e99076a038c0128c7b1a3a138c68b85b113e60e6468682730dce) (q (ReplayFast.packedGroup 6 0x340c0f080210186336c7ee8ee680c7004c68181e119b60d7c0ec881b1a1d01761118eb080a3004c134837e8027004c0108cdb00c6008400980db00a201cc02e889b0042004c06f8d1900a2153c25b8da1086901ce0b5856b1a29018e04f8d0a80bb1fcc02ad0530041004e02880131a2a15cc68e856b1a36336c68780991172015468c84b90c4a039202acd0f0042037467740139a1e015468582ef00a2153c02e87f311363a546d0826f002610ca02ec1dd19b501560288c7b029e015468a856f0aee08b436e40558042030c66d8f93113601440a7854f00aa347401080b100ba1a7c584405d897e226c21a405580a2153c01080b1000a31ec2b6857509ae08b47d58281096e4242028c0050016055c02a8d0f00a24b2c685405180a234546d080551a1e0bbc66d80511a2a001400581570b8a008406187de80ab014468a80050016055c2e2835f0042030c66d80551a220ddc6858eed0fe63a5426f405583a20082028c05102ba341c24180050016014466d81570b8a0084225815d00aa03842318d17255a1a7c68980c31dca1fcc74a835f06ee0dcc6858e7f04e234346848fb90dd20e9c85f4055889a014601080511f5605aa028c02100aa0144687405599b6346c002800b02ae171401080c31dda1ff445d80e50c4a34743e68d4080a3036c0b5402180a2345426880511a2a0084685806300aa340c0f08d110016016c7d08d0d00ba1fcc74a907680ab01540288d1500b6008468580050016055c1af805d0fe63a5473f89c31a19017666d80fb0155015602a8d1100c6014468a805b00ba340c0f18f9b1a3901760398d1900ba014468a80ab19b615ac2b98d1b1a3a189404c88b901c9015603180511a2a07840f2805480c7025c686805d00a2345402d80ab0042342c1778cdb00c6013c0058075101601b468b84c91385025e02e80ab0042342c1778cdb00c6013c035880b00eb336c04c80aa80e701740288d1500b602ac0108d0b05de336c031804f0016130c06083051a1a01ac039880b0fee01d2039c0511a2a016c261800b01820c2c68883051a1a008468580a31cfe3a2404b405d8196347405580211a160bbc0318cdb00ba01cc68880511a2a016c7cd40cb8156008468582ef00c6336c02e80731a22014468a805b001612e425e8d191a2e0c2c7544075900a4ca202ec0511a2a016c66d80ab0042342c0318005001617140ab85731a3a12e425e8d191a2e3aa47768f47060a1fcc68884871a190146002800b00ea029c028805d0a9e17140ab40758042342c6d080ab05de336c03187de80bb014402b805d097601d468b405d8156008468582ef00c6368402e407580ea34640058ea9015600846858cdb1a3e0c143538d0d113e214474a88a50fe610cc00387fe80a302ac01080511a1501d605580211a160bbc66d8063096e01d2051c02106c6342a010c02103ae02aa010c0211a3201640058ec2804301640558cdb0016030406584d11a2a008426984cd0502347468b835f01da4bd42ae80a31ef2000c09e40cb8196110468a40cb8d3e336c0558063099a345c78c8eb28157343c68f8cdb00160344685805901560a0c68480cb1a2a003c07c40cb8196336a068c0d100161a9c68a82ff1e410346068805700b2340c685813f134e034409f8057001641d4509879d1a36058483885a9042639c44bb413f81a2016c02c893300ae002c0b081670b52084c2ce8f6312ed04f645287fd1a5d03e61218d1881a3336c005800f05fe346406080d10966134426684d31a2a345c68e8eb300da228c75b8e85102600cc68482831a16328c44f8d111a1a1c647dc83a7074642fa02ad0551a05008618684cd1a2e134c68e83e100da085402a80d1096600140058c7904d2088c1158d091a1a0bb41608d830042203c405829b0e4a216c75b829d085e10c436b8d750ab615642ae88251a060e5c10c40ed83c6079435e40cb89a202aa04dc4cf0156032c68d84cf00b2002c184809b0181032e267844b0ace344c95680351a2e347c0558d0f0e4a2502055c00b1e16027e1418d0901be06ac68c409b9a1e16140588b09079e34441bb81668133018c3fb8eec80e7340c0f08d2480a719ac34d4051909e336a008c00d1a3a12fc68a844d0272058a007c0df0195003666d809b014e02a4007800b001a0bfc792400f80b2224a006cd0701da343a002cc7b004e001468a800f1a0a03fc080800d096612fc25d8d1d1a2e1724179847c801b003468e801100c601cc17f8d0e8023014c681800d1a3a04f40088d11001a3e1a008c0051a2a014c68180991a160db404f813f1b42014c681801100a2202c4258eb70132342c00282751a29027e04f806b060a343204fc053013e340a04cc309001a34740078d05020203fc0298d030022038c0128c7b00e60264030813f05020d7c09e8ebc8133336c0028d1500a6340c2a78099001a3474039801101c6009407c80ab027b078488040f9801a34740078d05004e002c03680011a2e3b9c26585c908ea1ff4310847f11763c22055c0510952204478e835f114a001c140869f123902660068d1d00e6003c68280051a2a014c68180510022007c0058d191012131468381d519b603e42a785571a3618e431085c91a2e01b445387f310a901ce00f800b0186034406084c51a3100360078d05020203fc0128c7b027a342c0398307001a) (ReplayFast.packedGroup 6 0x24d4338c87b256d15662ac80a28c9f1bdc97b464b8ee24042322c77919bd18e68768af28c6f136c8ed40e180fa038230bc5030c07116c7b784588ab3156459d46018a3a26fa2fac12b083e15222d5cd97165d029605285ab167917163b589a88b67107c2a6456f881a1512052c56f041a029458185a10aef049c0b540a5814a15bc304820d163a183458885110ece16244d481050aeb16a40b545738b4227522b7c38f15aa1e4405286090ade02943048b1d1462183458885110ece17b42b68ae28ae31e442b7d0f706820f0c7eb456d82ee38122b5c3c5075d139659d80a30d961392052c7d5014915a612b92ce8abb110c3c9851b0af1156e2d48baa8ab31b2c8768b2e8aaf3a8c2608cba8aab1354325453d8e021ee2089c77120f502962d48113014a193432892c11322137e263800c8227394c3e784df167902960528b3b0bbe2c0c3b581130bfe13547558b3d0a7a0bbc0518ff28a7b26441c78e2b15a913960088b2e8227044c7558b3c8227175c2ef8b030ed622f449482110c8a2c74286899102261394588858922d23f82272c00d0525044e0528b3b0e3a2cd4878858916220e3c0728ad4814b02943ed84ff0b562cf438684e5166a1edc37b86f9132a044c3268b2f15e62c0c58885850d8e196c1ff91350dbe1a12272c5a90fb613fc05285ff1376459c06d899126be0304268845883c7092c0f144e38fb6178488d44df8f223282052c4ff0149135e39c83251c2d029605287db132218448b98642814b02943db8f1e814b18443db89910c761c5405244cf886637541d544c9821a06c2261cc9f097f0e2c1c88ba0897b0e345cc44b5868203fc83e44b38f46121e0948e6a890711bc3d887af0dda1d743e085cc88fb185c1ce446780e237a2231c41920fd11369478738889717942a2443787fe14f221ac32d06a510ce18382808863117c48386d8885f05dc95b44098de637e21f1c12502d50ef630a915880a71bc4029439b846e48a21cbc6150a4633121bcc0550eba4a8a1b9c29919e10dbe2c3913486db1d7c1a28343204a41fa1b5c65b0efe1d321b4c5ef1c310d9e28e846f1cf2152a028c66b00aa1bf402989ed044a010c16a805086c70f8c81681551f650c5e2658ef08603016c92542f78ed644da17ac19d034607cc2e642f381aa0242178c4b10bb611f402f42ef8f1a1f3a176ce810f9d0bae2408e1885a3072c02081c88583011c02181cc85470a648e4429d81ee441213ac5df025a151c3b0851f0a4245741ad427386723cdc8c2427188761e5c28d8773083e48e49998e77045a00aa137c94504c2025a136c8351ce509ae079819e848703cc0f3819e845f0354115c0410119088613f879504ba29d210ec59d1d7d086669e8366842b1bb417384cd20bd079601483050569078e4a2869883c31bd415682e683bb136c39341dba5a23d220ecc59d08ad075e37d825520ad075631b916f128a40943de41d182960d0480041ab8e161c220c3d23f06b505763af835a82870ffc34241418cd21e9a09fc7b1096104f63a189a88277011c0b34115867239da07dc44320dd03e6108864a81db0ce44d540e58b2e053c90440d18b2e15ea065cac31572136c55140c389963eea055c4f31c1502a63ac87610705029e63f9060814b1f54389930b0181028e59a86c91675017602c805c813f146c970409d8bb6026e3ba87b88133105c96140978dfe1a6a03ac7570eb226e2039c16d19e101ae1fc82371f5d018e37a82ad0dd901562378cb680a3022c05880d91c760ada027c6f30e02013201ac7b10f5e129c78984ae8067079c69f8dc901e61f5a016c76b23890086380922e80271d7c3ab838080231bfc12b908c801b0c2c7df400b8f62073a004c1f124d5001617f81148007021493340018026340c13580010042036c68782f11a220bb468682ef1a1602a405280131a06000c68a80550fe6491c0a0400380020bc468882ed1a1a0bbc68580a9014a008406180b319b6001463d86bf1bba0dc41bc91f70a9e36bc0a087f28003004c68180210186336c00080a70012000c7d540098002002401080e10026004468140098002029c0098d030042030c66d80df1a32000e44980031a2a336c25c8d1d0d7e026a001c0131a06008425b84bf1a323eac0068d1c800300040098d0303c634743e68050800301440318d0b000201cc68780131a0600840618cdb009e3a6c0168003006a00cc2548d131a120d7c04b40018026340c01080c30162336c005806b00d2027400080091a1a341477383a70fe620647b9813a80c701440098d0300ea018c0f18f8680c7018c01040758026340c01080c319b601ac034809d1a1a34147c58e8c80e7004c681802101b6341c0ea80638186336c0278e7a80a3004c68180210186336c68881e100a2420c68540518026340c66d802100a2343c06d8d071a22030c1418d09006624f477380090c9d014601080c319b6013c0098d031a220784039880b1096229c3f980511a160db40a1405180a2004c6818d1103c2336c0278021018601cc45387f300c6344c03a802d0066342404bc223004202c40568cdb000a0a0434f802b24b20f9468b87e51a2901d60098d031a22078466d804f0042030c0398e9a80c7336c01a806280e734440098d030002002432780638042030c7738cda80a334440288d0b00c60024000835f0026))) (q (ReplayFast.packedGroup 6 0x3d429f86ea955f0f2c9b54aa78e0e0132552caa5155e16245534a7b94f6163453b4bbf988a0a645df4cef8b324d7a673cecf05c5338e3d687b50c990006038800099c31bf48464cdf86ea053c5d8924e99b71e5c2bf908b0ec2324a65dc7690ed63032651c6fb137532866ed854a993f0ffc2474c93a3624a2263fc8210a9131ee0d0810298f30ce41c14bb18ec62e962958ba49757087429290f2974b14a40154b3d97420edc5e948998eba2262055c701015503de07b90ce9677197c90244df8faa434432884df0c99156e86793650d3510b63d2841709e6156c28f842d08a5205e40b90b68947128c7874b35899a018a597c30d26ad2c9e595843517892c765fc8c531862161c60b4b1187222c92581c27705092bce16a828e95c70ab477d4ad584a60d72555c0691dbd2a1e0f883a526a92a0633b8679104129d624086d890b31dcc42c4a318a4615f2512d28f0f9d285e50b81c68e9b102c3a64a17a0ca07ba509c7b70f5e43fa27cc7db0bc213e44f9c739095a035c4f348ab8dfe22ac73390248b030ffc2c081428b7b16f485c935b0a8d279e2568ef5094d275604487012231155e2d2855693931444218c1770861270e266905c93830aac33c927893731e4430490d0935317b46fb49a7855608d24cad2e10eba35ea4c8c3451e5902662d2809892831e0480d493f82ee222249ec769242d189e2868177005a26a4313826c926f136c396492588321ffa1f2c51b23061654408882107ca1512491c58d1ff1247e0a78ba291c74764471928a921f07ac96e4907a47200ac33c89e6920b17b44fe48e78832014a46fc257064245fc78087fd05d123760f582ec915722ac34a48bb804e007409b48a58f2e22921edc017003e0f6a455c94504c61a72453c1770a1a220644092b6914b15fc054830709c9227e91c889e914745d4512485590aa2b141c88b4c9143091c12a802a913f1e5c741893a913b146c7b0489982063f1a449cbb10d922eb2444c3b7256d221e3af8345227521a659182011459219e1c88aee90b71064028485587160e3c57348518a461854869878f0d7615f2427c1f105d9212694c912490873c3c170484198a60804538483b86120a0241acc93166120b63ad87550ec2214a415d1131661209e3ad8761104b3f5477b42f585ea174a411c38f16e1208608d812b0055207e0a38d428aaf17642ab44df81ba137a2adc5e10ab508763c9821c903b11ac95a47d7804a1f5a2fac5a50be903e628080f8813b1c0404e481b8d7e452a002c0df000920662f28f8e902b08a49594813a6024c12408c59525a520362d492f28d871e4c361480580b23e8a121c5911b5908be2ec8cba837f06fc11741b98372090a3ffc6f11af907be0f78e7c8ffb036498947f9878a43123fbc76b20291f963b68a448fbf0d1492447d78032484a3e5c0f3246d1ef63b689048f4f0064671474d8bb6494a3a5c5e1121d1cde2ed91d28e171bfc8a847099a92443206ac0d521451bae0238e608dd30bec7de46398b92386a272c75921b9135e2f086fd09e60a5a1cfd21d0d150bae1ff858d139108860969182814b24845f288db05d616d2051d075167a028c59d839f014a1bdc1108b2e814b028c59d80a50f1e1c4c3e9839f20ea2cf44c8870d166a1b1c59781d50e2a149c0a489f10c3e39bc26b40a5a0ea2cf431c85ed014a2c9c588858b09ca1d9c80b4639a0ea2cf40518b3b0fa60e7c4c8870d166a1b1c59786f7071e2b543c887cf07964bec321439f814a2c9c83a8b3d073e1ae4588439f8b3a41d459e80a5164e0e7c581858d0ece0e3c56a83bd20e22c740828fe2873f18e41da9075167a1d9c7cc851b0b221b0458e8e5914620e3c56a9155078617b457181770f5615b4441874b073d18e60528b2701462cec3868b3520ea2cf43c787d30f9e17b4272899126d6190c3bc8e370b1a2c0c2c28503071e2b5422d827108b113962728b2f01462cec83a8b3d0c72088636382208c73029459386391606028c59d9075167a42cc386877916691b7e84990b28c73029459382011462028c59d9075167a3964588877b09ca2cbc31c870d19be2cd236bc5a51b4d1b4e3b389008d9f18b42da86bd89aa11746a24639814a2c9c1008a3120ea2cf42c5858d0f962c42272d075167a0e3c56a80a316761bdc0528b27040228c40fe899103aa045c0a3816084431c3459a40a38b5608840fe80a28443088431c40a389ca41d459e80a5164e028c581858d0ece3f7c3bd813d264e2c422d5c6bd166a139483a8b3d014a2c9c0518b030b1a0e3c56a87950b561e7c3bd8b11029e378c10e45ab8b56249a110c6bd166a139483a8b3d014a2c9c0518b030b1a264447288e7118224a41c7879f15aa1d0c3bd853716220fe411091a88c731af459a9075167a029459380a3160616349a486388d7b41d459e84e5014a2c9c0518b030ab31de4859431186221ca2272c0a5164e1c8c83a8b3d0ab22bcc26d84e515021d9c8ed40a38e4641d459e89910d7a028c3658b2f0cd210748d4824b04ba376c2d28e348d7b41d459e8767014a2c9c35e8b110a36165472c8a3104023e6457984db1cba17b48aa8ca08d8318542ec90d5226632ea35ed075167a029459386b98b161ade3bd8fde8d6b0c3426a872c8d57196c1b786c50dbe050a353c5dd1381198e37d81c4880f196c33184068d07) (q (ReplayFast.packedGroup 6 0x48c2005c2ff064d002600582ed00121f3a747c1f50b053a3613b802a9d1709dc1334e899bba0d62742c5e3041d024606b809099bf08dc7b64017802e337a681c0171a05328600b8ca0939b005c4e64cdb802e336a5d8c01717612e9600b8ba49133005c44c44df802e137a649c017192531fe00b8c7e9757005c5d54a81802e2a021f2c01707c9241e00b89068dd7005c3754a25802e2892374c0170dd1228600b88a09043005c41048ab802e22aa44fc017113d207e00b881e910f005c44344b3802e12ca226c0170899319e00b8c6684e3005c1384275802e09d21b6c01706d9061e00b818684df005c13740c3802e030a14ec01705393a0e00b904a9cff005c7e34e7d802e42d21b1c01706c509ce00b82728357005c0d54003802e000a73dc0171d6139e600b90e6801f005c007400d802e003249dc01712750b4e00b82d2995b005c6564e6f802e4cc2730c0172499395600b932e928b005c4a24e2b802e3f9254fc017153d38a600b91ce9c4f005c87c4d91802e36423ecc0170fb137f600b8dfc8f47005c3d14643802e190a0eac01703a9385e00b92669c2b005c9324e09802e43ea08fc017023d37fe00b92589bd3005c9194ddd802e48fa04ac0170129376e00b92389b83005c77f4daf802e45726d6c017236d368600b91be9367005c4d94d9b802e3cd26c4c0172049360e00b90369afb005c7de4d7b802e3e824ecc01713b10c8e00b8322907b005c41e4809802e20226bcc0171f3535d600b8f249ad7005c70b4251802e0942060c0170181307e00b8c1e8057005c0154d69802e376a6b1c7d3078644f483392229ab7161417b44f1802e1c4c30682930b321c541e384f1018208442ff4d4d8cee47926a1c701013535061a083c31af1120e15684829a7f142c2c491969a7b1824662420f802e1f541074d2f8a7a102464a4d2d846e47d2692c609254247fc2e84d218ba214a48274d1f8cb61dfc6e042dd85ba174268ec7a912be07f48b54d0f9ac6072247ac7411fbd0bae1ff82eb0e821d0c47a868499bb08dc0828d8891c717bc4714cab81121a940e6845d231d19c60bb8670994b1c0404482e68e531fbc89f872897470a646e8417d811207320bdc17b02fa3a3a52bccb9020a07f403781c6943b00949014a0b8cb6295a503c2ad2302018a049c0932046010c02949f5995642a24f5c761215127a617f80d7064d277666292df0eba27424abc95710c527462ed846f00aa4aec2e849b5802e2e948f3802a935f175c304875d0dca17324d2c2410ec526861c880a28483005c120499f802e182426f49998b2a3b4a4bfc11912e525de1088d5292e7005c806496f8bb63d4a4b6c0170492457433b8bb092d3084c6fd49579b2e244a4a4c6090faa19424a3c6f50f71222e30a857c83c7005c0f146b1802e25a465282a91749171e208844a823b005c097811c8ae7142c2e244b584c21bfc92043db9c9e271a16bcf31009902e63b985df1e9102de28587f6816b1dc437887b8815b176470a40578b5e11d2018c25b21c5008e044870105d1007e46286c50171005e02b801f0ece0e3c1c8802312de0b5c4cf8017129204947b1922902c2059c194825b041a16142ce89a50062268468790b300b7142c02cc67f1fc1005e011801f071e0e444b782d7133e02dc056805b00b2015c0d380170b0a16a42ce80311c122684687820102c2142c0828539118a231c46088f3125e23943cf863309aa0a2c1468455046e096c12983f9134a0c9c7d786c70e1a1c1c5054017803e0e3c011839112de0b5c0d380b5015a015c00b42d78b4a04b48e5401782d2084c3ba8059002e0a2a011c05900ae139401182d70b5227d44bb42d780ae01642728023003e0e443b380b5239605a408281fd0f2241cc1c2897706820f6c106897319ba251c950826d12fd007e83a805900ae007c6cd8999071626bc272802312ee16a41ed91cb02d215cc082888b12ae07f41a084b5136a4a8413689e88047016c02b859d24fd007e83a805b00ae007c4ee859d21d22e8c2e391ca803f41d416b8a1d00ae008c2c285a50b522744018876b0a16007c3588059061a0c54142825312d9008e83a82d7143a016402b91cb02d2041409681fd13a2142c00f8023110a0f5c4b6830d0d27094c14242d7a0ea1a4c16b89dc8d2741d402d805900ae16743498999071627ac86f89ae8d2716748e58ba300b6015c87485c7824a17f422c42d7a0ea153c2e3805900ae0b5c503876905160a3418686930b0a16942d489d10062142c00f86b18d6205840fe8a448d6341d400f8105024a14e484388c911220f5a349c775016a02b402b91cb02d204b409280170425171e02d89770b52412216bc2d7135e35344fa86b112ee16a41ed42d780b20e2c6b489988173196c7f7402380b62234460853b07f2115a00fc775016a016402b83b506fe26bc1db89b51b92389486d85c7020a04940b6826b12ae02e44ee801f0062395464b401f816e02d400f81db05ae1b8c666401780b6008c00b845908ae13cc6ff869308512e8e02b8ba287b7015c1ed81688cc304cc92a92cc87b708341ed44078cc2101a68dc58920f1346632d86c50d09345e15983b09a2b012477c4d138ed2416a688c51d1809343e3bd877d134134363db83058dda0c1495e4d0b88ba0fda684c237259d341e2f3854c9a0b29d43934d038ee6) (ReplayFast.packedGroup 6 0x302424383390eea1e440ad8119070600ac7d58ee901de11527ebc2010fa62c04587850b1b0e3f5c5784fe58b1616345fb43eb9b461f4c55787130b3a3cbc1098f9b18ce4bf422d8fd5051e25ac1f58a9a9e5b16947698f2d1d453f8e2068de89fbb0e445874fd792d60c346b7d0171ade29127eac6fb06461ce27e4c41f08a93f1e2d284589f7f3ce402e44cb9aee132c7de447d8a4611f27dec51d0bb23eee17a80f30ba53ee63ae85cc9f6704b47354fab87960f247cd4fa382420d627d0c177234d3e7e3b98d691cc13e7621585649f3713bc28180c097ff17343da876281c33824060832301c10b7e16f8bfe86ff052c1bf4f9385520b8a1dfc3bf0782030223dc47b0836021c88c4121826a04827c7c5e51f1710942a3854508222082212c5e50a3e35a441084250a993e26104816881cf1f6c861850501ce4b027c2c28900961152651c70d006d31361908ca29823143c0b445ab8a3a16aa216c1231bb500de2168c11189a00da79bc5910a36204472c89d7266617d4797843f087600ac7018d7d04ee0a32626c39123124c6c1f5c14f0b3a121c1f58c370876336a499c40d00551b0e221814f043a42ac3e680a882ab09fc22189330d861e5c1c281551ef1311e7f0918b1f99304601b86cb188e1b1c6268f37182209d47c24577841a15da7c3c1050b893cde01b86c70d96311c615850b0b1231343cc85a91fc2361c1fc8be71e6b13cc22d4d9b8e3a1c7c75e41a381e6068a623cc4d188e31343ea871f1e69313601b86c70d9610b46268c2b1f0e29a42c5876704020e448c48339090e30dc80b8f370bda17bc6088c3b0b4a35a42ec8d771b36173279bc6c70d9630ac3b38f369f0f39c47c2c39123113df60b5845b0a7e1baa7bcc27f051510b601b879504fe3c948ad828b114236bc11b933d061a1c5c46c86cb0ece0e4454180a324ba2b9201bc0371ee610b27bbc43f08b13dce2cb82930c1a0f2c1e48c1f0bfe0394108800c9ec3165c1068f2e9d0b183426f46058c0a457a216c7991d0a10b401b85a90f220e4441a931b067230d61f58c099dd230d21f5cc37090e0fac604802a9e8b3c941458e7b005630d60778456981304640b34121824200aa216c0370d923a143c88c230ece16a44cf8c350a2210b46048391165a3cfe19c8f36885b1e642d487d50ece177c21684df17ce17b43078df71d7a1c6c8644f379a7e22f2742c0370e3e1f547428f349d7b16a43ea8edf183e3af24cfc5d7133d3cd62d4879504fe456c792933d051622841938e011b5e14040b5845b0cae150c86742738f2a09fc7928775090e09ca796c40d10413c961a292869d0b3a147928e711e213c963648f1f9ce23c22742c037188f1c7c4c9c7d50bc616a47428edf183d09161e19066806f09147388036848b091478848458e3e1c740604245806e39c412245ab8ee6264c7b343bb9fda29f2122c2450d9200dc1dd8f090f2a09fc8ad828b267a08dc38b871d0b5648841c0837f244e22843aa83430dd6028438f8e09142d16ae186876707960f24060831f072216ac92e8a7c901f0e445864037806e211462386c91886203c87e4845908a00dc1c88b311d67389412c80ed1b921dd41a0811918f31e441e18eb30ae1211601b86c9108a29844078bcb872228b2422c845006d283673f8bb0908b09140768e2504b20924407884491c714a450648458d922aec6e481051c4a1dd41a082011cae046460488450482324c6118d3f10be223c8f548458ece355c717480f9c4a0964076877506821e5413f83850f4e25cc73f80ef24e1091636488d91e1105560aa8dae806f00dc122879504fe0ce41c280ed0516456c3d38dae87d7121c4714245806e456c13f879518f24cf4145830d048a0eee1c88ade848b08dc3b38391014621a448d8a4510c20ed46db9221114229f201bc3eb0d921e7463c87672192310c4fd849514c2432c49a891b11f22184784839104023264076872509b2137455d8a45053236dc1dc83bb05961b6c40780370cce211412243eb94ca2f2c63c83eb0f2a09fc8ad839116623c6619c8487070a238e61b814700550fae623879d0ece1e441c88b3126360ce42438c371932238c26a867b07d60fc422a4f1187222cc263ccf1918f23c4278ec27f23c531e6364879d0ece1e4438b8a610722080498d8b2d067203b455d83151932291426a83b51b6231e41c0871923ee051c252805d08a93c66788879d07222cc461b848706721dd45328bcb0f22238c33b84b2986f09dc124828a91c71d8c6b48c931762302c6138c3702ee238a788cc470d921c5c6214f0987222cb2782c29d20253bfe3db85449cfb149473e4ef988da00d244ec4db205d09d62d082748b1f163c44e4a318c0a28c277ac0890bd2072a778c6f92111350e2f08d42995717a465541ef8bc608340e481ef02c9126e14c849a9dd70d040f983ac87133e041c440a780e2029a773c7691fe13b9631082ec8937117c2888177093616ea16bc6630ee6179c16b4edf8c224d72761c78f0c2a1f3a75fc29924313af697880c09d6f0fe47104eb392da4632758c65917613aae18c831f0181380e0588e029d5318740604ea78bce3b4c2a38ea58a4248c2750d25b034a18448684e9b8bde397274bc1270bce1f5410685a1039e195c7638d069d2b11bc7fa46b58d6a257a749c16b02ce08140ab4e918112)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf0c08083f90d2203d43b181670a1216141c880a31fc21eac4498a77160a21945d1410186e20d143c8814707060f0c1e58f2504f6009c01b8af5002e0974125868d04ae12843b8876702021d7432c868f149e214c08181610722028c0c087d7143506060c08d2290a700dc57a801704ba092c34682570ee21e442508371068a3c9413d814707060f2c080868f149e196401383c30ece04140798391014622f446188531172286e50d8d8f25b61b2455a8a8291731d747af8585117224e422a48b989aa413c8048e1890a72c2c9a38afc8203009c3b8869501ea1d8c8d587b702c204048de8213030300f406e818086e300dc57a801704ba092c34682570f2226cc0ea87af0f6e060c1e483cb07860dc4146832701661c821b8c945178236243b8837706e22ec4077925b08aa115c779921f219e39b40b041838f224b1c13d81828d1b1e4437b87d306da22e40a38f2507060a0c7d58f00802f00dc967879109422c6c00b875d15ea0a3c145827b04ee19b45ed8a1f028e49ec3b883c310a62f2c3468bbf163e302400c8161020603541734c09822e08ac1734bbf87f22efc700858502c204141c882f716021b245824bcba0822f2a5edc1d51b121bfc5e5c3270166037c0c04017851609dc50f827b051e1dc497286990ec6108400b8ee9174a384c70081609783104c8d54bbf851e38040b44b1f863e0a3a58dc7130e2a1e446ce8bc90ebe0304588c3cb1a552bd67bc80370f221f7e13f86690ee21f7c8ad89b295df0e1c572c71908e92b8620c8474956f161422b4aab9c12073a521cebd0c1e137a250c03714862aac20e84a0956b0a645724a1b8146286c3648af108be2c6a521c03723e22aac5218036955700dc3e98aaf0e261c54553cc670c9e0302521c771029e41c42ce816924121284210840f1276227c4ec8e09051e4d943489234894316740a7920902d241c47b981d908b610ec06e8507259e290c25083cb0425039614983c901ca1c8253fc71314c71c545e480c08a0b319c2828f0081a3053c06844eb8dfa13aa398c6150e61298620e8a6094b7263452d854494c3167c4b2898d14b7147c52cc52113651a7620e85a51ebe19b428f8e348a971a6434e875d0cda19bc3db88210a95294626a91da949f37043024a4d8b123072521c6fd235607540a3927a943f1d7c1a28d890d31181622a92ad23ee351478a805e8a2f145c899860487a70f4c3954a1b95ea028c22f8b1e91ff1e5c3b8866b0de2438c3ff88ff25ca45bc1f4c9b31cf239ec1f48341060927ee3348f1c93670974125802a931b1a6434e875d1dfd12863ff8771008e045c6ed8945005640fc34a91ab1cce1edc2508507009a34ea2e0cdc10b8211524c4c0b1017e141a4a8c37502cd25364108d8091ff1dc4335923491d716342c48bda917336244a2869489f310742d284f8912f167498a4663822e48ea32bca1b1499159e5f685671e791706956805e8a83225c0da431b86360b9227cc4150d2a1d743378c7e89d71a7420989b2813f165404f43fb89fa13ac060403d816602f41094037806e328c01e83fb077512e63c883cb0c221f3a259c6f9208a13e21fdc03d006e2abc321860d0b2e039a1f5c5df0ee61f6c093820d0b42341c32b908f1d8e073a1ddc4ff0b52044622c845b09a23dba069c3ff05ed00f601e80d3022239c487e4111994600f406986c71ce22c4201ec0d3006e1c1c3e98ca3007a4a5c16b8f95022236143e986630ece3c2432f839115be29f457782991b1e180422f8b1882231b1c08889a0866b0e4457841118cba1f4c3318767126a23e425c839114fe2bc45708ff70c022c6a01ec0d3006e1c1c73889a11172197c01b80d307d6150425985c10ef2069c3b383bb07222c3457f898d13122bbc56f850b0b8a3f846f8803d07f603a419a8110877722e432f803701a60fac2a084b30fa61d9c743839107762b7a45cc4b301a6328c78f45418fa60f0c89e8eeb1ac512ce65186c70966034c1f58767117a230c1c88e7115e22c3c1b78b00896700dc651870701a61b1c3e986f91d0e422455389a124020e4496d43eb81a600dc389859d1b46382479740d38966034c1f583911f662c8a270d2ad08a912e68228f3a87d70fac25980d31f662f2a1f5c79d01a60fac10087730f2200dc3e98ca30ece326480b84d50bda1f3c38983cb18ce3f54146828f04ee0dc48fb8fc908b2115413385411cd50fae79b80d287bb3b5c62a40d3896600dc651876701a6310c3838c450cbe0e4459180ed156a2ebc5df8fea81a712cc01b876701a61de438384b9149e25444a68a630b1a197c1f58a590a160e4451680ed175e287c52182991fc217146f88d8f007a0cd407483dd022112e601b84b319461d9c10083eb0b82368c3c887d3202e3f342f684d50f9e1c4c1e580c118ce4bf44b5828d051e0dc48fb8fbf08a90fae1f58036861f04342e240d389661e4401b87d319461c8c3cc876713f629849578f09040203b455d86cd11fe23ac45c8921202e3f346b7883701a60c3c25c84e1155645ea259c4b30d8e328c01b870718960e4459280ed156e2ebc5e08299240112ce25986c719461d9c79b8fb314a20e445878a2f1636162c78d4a518ee61e4428e8f2d04ee387414544b3806e0fac651803707221b1c7f28767096629445178f3f14b512ce3c88fd70eea0ce461b8e6b0966) (ReplayFast.packedGroup 6 0x107482047fd8b3e3d7c28f89648d271a4c00b8d211cce095c82087fd1cda0c648104e6da28a0b82688cd11076138fe0b580f102d11a4e07380110d25359e00b8b690d962d8a690c0e70d25339e5fc86cb05bd1a4e00b879909861b2c89341d7a19e0582073c1d701ce363c3494bdb8b2236a2073c0e70e1a005c3878ec69613107c579c5a508b526b620f80470a9915be6b485a50a8e16942b7882083af039c78180e7135a075c1908253177627867678286935b075c8ee86928fd707dc388c1f50f9d075e07380170e1e339c0eb470f86421bec008825715e5075e76380e706421fac37d87390f621a4c0eb87110e1e03044d68195048e27846908b0893c306345d289e10ba526b607383210fd61a4c0eb89ad17b634862c28c00935b1a4c38789e113592f6e584828e8fd71fac7634b6f9646163457f4af3850e375417149ad8bba192c57947eb8f3a1faa46fc58916dd1fae46f84ef15e6005c07387990df60c843498195046e02ec3f585dd1a4206340f681c9020a449c7d89299135a451a3f5c0e70df60c8400b8195046e1faa46fc4ef11be2bce38880c091bf005c073869303ae237c0fa81f903d606d457982371ace4d841488bda9acf1d843af8dad087a0fdc227816895e7039c190828e91bf1a4c0c580e706421bec00b83af05222bcc46f82e883af020c0eb4ce7815e02cc28187d31fa9300622c845b087a10a246fc23717b51a4e00b80e70e1a237c19086931775237e07388df1de51a4e6ea869297b71e648938fb12532451c7659218961308dc00b87eb8f32449c7d89299228e46446a4464b83320a242e887611a690a260cc85d2832b339c144415384be04a46e541038692149c0a9819502050fae221859d18861d840a68d3521d1039e38983eb0a061c34073864b233639647b78fc687d7039c32585e723360fac09389bf241a18043f5804d1d49192e073870d1612060c3254b098f420eea325c0e71de6192c0598c088c97005c38680e70c963bca23ec78f08f9192e3258c08954f0c94527cb090519192e28185a51ace180a23ec0c10a1e187c2be40e781ce0a5e00681898e1a0eea073c0e70dee1c4c3e9870d08fa075438a8019052e159c060808f0311159e192864e852f1bdc27a85e908320a5c22a845b0ace4ab223ec7d301ce1bdc389847d03aa1c5401384770c9617ac553852b0c36065c2ea4a4d8fa64b74321447d8dee13d4967841908c625ac768866d05e1039e07393510e1a039c23e8a4d1d8e3d8c194801715061d9c49088c7149e0e3c5b88b6317222e3c285901c949f005c3638e6d1c7e293c1b78f28949b1c3407387d30df24224763447d8e1a005c6b343e988fa185417640e78e1a0fa41dd800d89fe183438985970526039c00685fe87d31c3400b83e91ace0b7c3638fe5149a30021f4cef30e1a005c1f4833b1c4a0924267828d063a0c945ed8bad878e190a4bac3c717b50fa6386801707d2359c4ba4aa98e861df43bc91d51e3e2d5a4bac0170ece25d43638a4f1e6e1eac1ff8883175a303c5b29095155125d600b8767071e3b5c5aa8b8f16e22d8c51b8a8f17222d1c2858201053225d47f084811f99359e3e98713121e319c146871516110fa638987d312d6319c19284f50e1a243c78e808b18360fe400b8f370d8e359c3b3838f151e2e441f48b469e6f1d9c71f88bd118641e47944c1b89ea1be402f82f108aa11ac5f6490f8b3a243c93742df98360b7a795c3c726d53c7e6c38b8e95071de45414f1d803a24e420d84548c0b116c2ce86049e2b04cc8c14f058a1a3fea76bc0171dad3bfe2ce91ae9de71c347634ed7970e1b1c5c24ec7802e3b1a270c4f51f32105c2708f3a9d8f449c3638ad3871e0e445694ea1a2e22c0273dcb870b1a2d926fec6f703aa0cfc6fe4e6d871e2e1a71fc38f16e538d654381f11e9a0d626dfcd070fd63a9a6c7c1330cc236161ac8d6f883e10346ee4d2b824e16944df85211d25328e092833f1d250476651825904920472690cf9b031a34841ce421d829a0872691c1252649328e1ab835d025e3772625ce09264931160fc81f50af504766ee811d06b1310e3c984431e55302609685a502d6059c0f4821297b70cec7128ccd0755261609689849797080452249338f26146c22193330bea076433a8932977f04ec1334af58b4a3a8a570c0171b7d169e08688bd061e21bc2d34ab5872229ca07dc79301f52a0e3bd877d16e5293e1c78b5691bf1f4c37d88de86370c6c1714a1f802e4c7250dcfbd1da5224e304889291731e642614893950e4342429c25b24511f5e2ca851b0bca171c347c82123050dce0bb83728d1b1dc437e8f4a8a973a840c6860905d9141612d8ce089430e44565449b8662126a1f4c2991fc21d1c7f543718eea094c9488bbb104e0d5a01bc775067638946e4824904b2046473f8f04802f005c2508791006e1dc420e869d0b4a152c13f8fd304ba092c7a241838dee13e20c0c41d0a95005e01b80170cd61bc487187ff25ca45bc12e866b0ee21e440c0834517621d8c01381470706468c71f83870e322b820c0c6f10cd61dc41f44017806e47c400b415182a20e0a00bcaf5094200dc00b87d5097204042d481830792307c22d8459081e24e2080c7d509721c5438985050181005e57a8791006e1dc43b38017046e095c12e824b0d1a0dc41a281470706)) (q (ReplayFast.packedGroup 6 0xf8e86c83dd89aa1c9a180cd8f04ea085e09685a502ce05ac0f487751812036c06e933d051a2c2457990d91f8e4684180821687b7167c279841708b50ee620f840d024235a46c0420f849203ee13c828a81cf0fe46554059802e0164364820f01ce199456940e781ce083c1f183b9137a005c10690ed0b5200441ed40e780b21b2400b80e709f22b4a073c01707c60e3c073820f09f20f7407d85a70022013402c8ae1228e1d9c00b83911236218445e88c3002229cc5658ac520f20a641fc91e91ba113e6332820e87c7083c8dd84f910460f72107c38f00b21b243658017171e28042d4820f077208341f19126841f28041c78059002e1b2c3648b8f04ea083c1ee4a01871e016400b86cb0d922e3c3b38b8514020ee448d8861224e2e44092933524523724547823717462d1a500ca0100b2005c1c786cb17221b245c7876714262dc4568812d130a02645bd91ad16a928061c780590d96005c2c6858b16c628045b84a138a363e642c8894316aa17b480c4a019cb2146c1ee85f5253604b42068e889267179c78a48b98ce610f42058529259103ee876859d21b203ec2218989098e09e40ec8e091c7e3622411c5a5025a1edc6d343db9402045c0ea8a130a02473481a420f8b3e178c61d871f041d016607380170f32130c0738017071e296c5c98b9d1172016499a882324010166073838f14b6005c70388b917161d9c51e8059130a395c499893517022d2c1ed8b7694b7039c00b87990cca130a523c7a3004a25ca4bfc59d09ce3dda085c767021522e645c838f0b52039c00b86651c0e09d41dc8f6312fe328a51cc7af05c528860969002943f116c77f8428940718342ff4a01841a15d2467c327149d199612d866506ad208e5ce804d152a0a645a5410b8a16042c45e46678e3a1f5438f8e828ccb1d7c19e833f1b1246ca16dc2db1ee915962cb8e848abb16442ae43b987ba12a41dc897f0aca16a4073897f0ece22f446188cf0cca1b2c00b879d0cce208a4bfc57b21b115961dc85a90ac9215e51e8a6d1442425452347e992fe37222b2c767117a230c46785648d9b37ec0fa81688acb1e7407380170aca1994333d34720f204141fc816708ae04e47ce4565871e2dda1dcc3dd077212a63348141236635642078ddc8773016436580171ac2016436580170772436426a879d0ccd0ee602c80e719ce1b2c00b91090cca1b2c1ee80170ece1eac45e8921126a224446188cf11d223e4333872510ae0e3c3b38b8516e2137426c850b1ed608049458105020e311c1eb85f71b9210ac5a38565077212a2333c767071e32645c2405981ce005c02c930c821734fc1948df080b3039c08590d917f219941ee90d901ce005c883838f01ce005c752869f00b22dda332c38f1acd042e26a80e7002e287c1c78eca80b31d9c45e88c301ce142c69f93470652041c0858df100b2199c3328a0314021b3447087e8943f1d9c1c78c9917150f761ee801711721b2456943dd87ba287c690839114c2005c3b388bd1186377c86c83f9071e2b2468d8aca8aaf155c36492d4828309740a04a2f8f1a267a50fc8b90d92005c5698a7911720e4400b879d1b720e3c3b38017159e2b1c46fc4db19311a4e2ce89428b4f169c46f8b608b4f16342c58b5c897b2e2c2c68b6887bb12f42d38a6107ba169a2abca690d8e299225ec5a701ce28bc25e91890aae1b2452d8b2c8aaf039c2d38a5b175512f63ce8a2f0b4e1a4c00b84bd0d92287c2ab8f990d39155e26a8767071a248451c8b8716ae2a445cb88b51c323d5c2f6845f0aae2df250fc6cb0d92287a25eca2f097a169c52dc41d0b4a13e43db8a5a897b039c00b84bd0d8e444a517c5a71a42107481891a90f6e0974125856e8b4f039c53b84f30b4e28bc53c8ea10d923bca517c5a714ee13cc26a876714f62b5c3648b25193228ba56bc0e7002e2b5a2d3ca7709e629ec00b8c2b0d921b2c1c685a71a122e3a615c0e7002e12f46a3838d0d8e08dc9678b9294f729dc53cd0ed1a4129de00b83911b720e440738a7b1e5222e43648ec114ee2c042c48b0e94ef16140738f290d261d9c6908c2b046e29e42c48ae91e3e29da53ccaeb14f23c7e18a84669d830e44051801714f622e43648ec109aa1e643b3878d117a24d449088c31c9e22d47d892990b52267c6a48ff908be3c7c8b24b7396ca16245b94c2b8f1a42343db8c2a94f722e4364869309aa0e440518f371d4229ec79f8a290b1a28aa79fc767124222d479f8aed15fa40bc62f83f920153cfe2c2858d0b162ba457c8f57100e117c57d4f378722005c6dc8391002e1d9c1c784d519322b3a794c4ed0af622ba703c01717261b1c5cc45a7871a28e43b38b651cf6169a6a3cd47071a1d9c5c58b690b1a169a62fc58d184f162458548b9802e039c45c4baba3122cc2415cb8b0b162dda3fec79317550f7661d8f290f4213cc26a80e70f321d9c5f387fd07f220ac36486cb07ba381a415c0e7002e1e84541882b0d8e309c8c44c3b8bbe167c3c68c2b89be184438f8c1e984f317c61d8b99184e30aa794c6090aad2eae22181d90cea102c20d802b02922eaa457c8af05253c7e0d6848a9e3b2d8c2c48b708af7140422182930c1a165c7a3857a984f14449754c0b981616246134ef3965216345824ecb802e359c2c68b8a9d8f1dec3be8b709d4b1dec3be8b769cdb) (q (ReplayFast.packedGroup 6 0xe3c075851907be01647ef87430e1e17140828da48e1f00dc8ea43df8f321d9c10c92991f6242cc36f891b0ef21dec1fc87ef15a60f7c386900b09862edc545451981d60e3c02c86650a31123e1fc848e8a331e643b382192532248448d88b50fde0f7c28c85852376107457a88a31a92116c22f84d5091601c455a45198ece22f4494879920862b4c38684c309b6486c1ea8efc87bf1e6438781dd098503ae1c780590ece2f0448d88bd120624a44db8a130a9e30ec32e91f5127a21ac5aa8237007e38945a08963020a0d6c194803715421e6c5ea8df1133a2d3c54480eb07be08e47fb851895432aa47ef496397821d9c1c7805917ea22f449489b718762d5448d88f3124220dc5508963169e16345a94963a64628d45b08a890402258a61dc38f00b2080c01b9043171d2d565e08059071e26dc3b3891b0fde240c32e91f5127a08dc1ab832915421e6c6f890470a6212f46828b4e954301647ef80371551284e2d38a12936f1d9c1c7805917822fd445e8929124220dc0968e5718562a8451b8b8516aa2a3c5a3803722f62e3c0bb9043136e2dea550d1f5046e2a82615c12d15a9300e01b8a8297eb2f041c780590ece049448d88611ec648a46e48329046e47d45a38ad5151e3f6c1e78db696832d0c5a28b4705d62d02101c20316c52f0602c8bc10ece246c48180592532449c49e83f915ea2f5e6a4845f213d2f563b3891b11e6163429a903b222d2f063cc82192532449c1758fb0976f136c6ec4bab825a0262563c5ed1a6525262eb89489117148c3c7888a92a7163431943f58bba064c1fa44138a16254a073cff921420414073426f89ea116a130c5db0e61061e1308187025204641378413158d061e130870106b6061c3af91d6830f09841ad81870ebe33d2110c5e50441112e2ca851b08950fa63c783e8970f1e3c3ba857d029a3e04176833b1fa113c63ed85990c1a13c427f935e89e31e3c30684f105d92e06134828a812f095c04b4b7d8f3208642c68fb096cb1f4c3e740e19f3603825aec32325da0302213c413084e00aa302cbd70b162f52231c6f70ee243b4231841909ea1d7c3ab8c03221618125abc5110c692d2e62f8af90b162bf2596c12715ae2082584d2ad08a52b865f684528d0b1974342912f0fd9185e059861695af0d1c1548ad187624d841354acf80520c8445086fb1f251b3e2f786ce959317842b24ac79bba0d5a562ce1b03692a563ac90d08d6b257c6ff802080471ad40114a7ba3922d9253cce45224129de3e98ef094e71f4c8474a6d8c3e3aa2161c2c316ed29a65c98863151d292e12d92ce948f0bec1404a219f361ce24bacd69055241aa2b2c78f0ac91fa619d87e887830f0477549658faa3b7a47ac76d19c915de2d0857691271e3c74242eb8b1a0baa42bc5e91a5d20ae2c58e388af71d6c2bd48278bba36f240ec5db103912e63ea84b8904719b45e0481b8ece32ea40cc51f1031166e3b6859a8e770e9c97746df8b1a1b7a09ec73b02791fe605d87f886d71da41b543678bb60d9a3f3d26d1969195e37a932c8c6b1db48be406d80da1f9a1b8cad3217508ae32b858d0b16292a10bc9ab0ec235bc4b24037806e2b54094822b1402085c222840b03b1085e02c803701da094c11583710e021dd47a58ad5025228043b38217051e10f4205830d148e1152115c037002226ac3b08ad50252094c550822b051e110c2ce8c43180218d46ba90f487431664149860d1d0207d494a422b806e0dc40088253154203b402c87670456085c147828b061a208c77e83f909aa206c22a422b806e03b499a825313562b5494887750faa1c742d48b1f0c6a209c11582e70f6e0e82265cfbd08ee02f47a684ca8c6b09f418c82868af71d8444992a089533ba41dcc04908510e8676f80c1042237ea01bc4a90e1a00da165c2591b9d0aee1dc8964806f25d415d8037042e09d475280591fbe161460580590ece0b2c8fa9217046e0fe46cd828f1bbe18d4861800a85970e3c2af42179d4a01647ef838f105500de01b821705261834740857b19dd085e10b82bb006e01643b38935123621ec4308a6d065228847ef8a6911ea1df411b8b9d152a2d2c9148fdb05320e8442b83cf035a0b2a536c2170576288490788f494430e3c25e42179cb2288410b4a698ece22f47ef88c30e861df429c8b6891eb016447a80590ece2f0c8874a6584ea2d7252dc11d08221982523c4d51df90aee15d89758f2a09fc8ad8f18928730dc01542bb8576016409292291ec608dc19f83e31d2616147ef929f1d8d0f8e7b187610b3a436469189430e3e202215dc3e3057523761e383c501810f8e19d87e90052009c00e86730676389471787750f1a2ec40cf871f12e90c063ea86091aa6237486842bb85760c0402c87670b522404489872709aa377c22c83e3087a106c500cddd148d0f8e1ee8c0104b20124147816b01b6002a15dc30100b21d9c480891314020f8c41183f9057616147ef877b0efa0b0e4318a8a857711fc02c845b09aa13dc396830d051e096415d808b14b634046a58dc505863b7252dc315154928061808059140216142ce8a139fbe1dec3be8bb716ba2d441758b7094030c0402c87671202244c1f1882307f2116c22b84410a0e02bc06e8dfa90471d9c45e88f11202249c27c879f0e821d0c3bd86851fc22fd227cc38f0b4d) (ReplayFast.packedGroup 6 0x1b14394453392360bdc7f088f30a65079608e867703ca25da477c45911de0a3a5e0c21102d12ede06f8326973b00cc0f586cc972f05dc88f4b73871e2dca5c8d32b05c52e2645e911d16cd2e1e40e8a0097034bfc60b4b7f867a291a5a3c28f168e0a2a17ac7610eb60cfc17a4b7d91122ff40bb8a5496f700f45bac0dd0c05291e1478a470515284e1ae83570252284a5b3cc1517e247446174b65871e080a449cbb91fb22ac217ac77505ea11cc50042f59a1a0bd236fc7750dbe1bcc182483186b21d7c3ad87610eea151c41887b711260c125acc5d722712d5627986f31c15124e2ea84cd09252d4632d86c515512a2e05d80af15150aee6b482ba968f0bec1934ab58676284e6ee81e514252aa63b48bc28823104477c88589527009c2ec847305e92a3605d80af064d2a2e193931094f73ffc42e8c6094d345042e24a3b888e114a518d1f708a511de23b8c0c8dcb1dd430a8ba5266e11cc3728ddd2241284e3af89771bb927267d7909f07f2342a069cb1d182e31740698bf2937331948fa8c5c936f47d47108beb1eda0ffc60742b187fe4c3a019c33b07560eb41588f8d006605a24ceca5517fa2ecc5ec89c917f526660608c1f088211624c7d09f22ad07e63ad876103f23a3a4bbc46d196d0fb61f68c5292c71644206893d8876115a1f6cc0717c631241f68c4e92232fcc4888c5d12530ffc60b4911982e2f9462048ef898e3f2a465c0ef0afd160e2c1815b0af1229e6cf8e7d0055224e02483e71bba3e8a418d2550a911c3e2f284ae8dbf11b450045819cd613c228cca831fbd13c64888166870b056c1c244bd8eea0cec5d844b58ed6189a024c04900960d72259cd9721d5128614c8aac88ef299c5e68b95114e30e2231c0dd0a0d112e17f872087db1b1432d858087d31e5c2cc814f14610e7e2ee811285bb1e444cf419d8972175c1cf860905ba133423b8d25004e06721cfc3c313710e6e25c871d0e3e02544bb80c0865f3e5c73f8e6084a31e445b2410b827a3f7a04fc09f071e157c085832f14960942197c10b071e027c5c48b9104a22eac5b3858d006e19145cb410b82161994128410b813e0e3c5ac810b14762e2402c876717220bac5b38251025a0cbc549839b0a3616544cc854916fe0fe43d58e21107208dc8bd8dcb1c990e6e1c7809f04a201645c48b751806112a197c05916b22e241758c2b16cd042e04f838f0abe027c0858853228d042e1c7809f17120cbc5ba8e5916ce16340858b9d172209441cd929e865f0e3c04f8b890b16016435b42c39252263a085c09f071e042c5ac8a7704a109be32a83e882170e3c04f8059021639645b38b8905d62e444298251813e451a085c09f071e2dd43bd838f013e01645c4858b0f3e249c477810b16ce46ec09389bf23362e443b083f9073e2682085c77b071e027c02c8b890b161e7c493810b1b2e118c5c8410b871e027c5c4858b0ef601643cf8927118241e41fc8b5905d62e4483f865913421dec085409f87da0cbc161826f013e12d42cc87d50f1e18344cf8251170d0fb616189bd013d0cbe1f682c3013e016425087670f32130c2cc82930c1a0c2c07c8ff3064e13541978a4e894309bc02c8767120223ec008851915a6095c3cd865f17021aba1f6c09f09e20b0e161866504dd0b0e161838f00b21e64250870f1f610b0e04f8a6104df027c161859910620fb41c784bd013e0b0c2cc826f00b21d9c4808913096629a427f82cb143d12ce4d5929107410fb602c84bd23ea08dc04f82c31c4a0e841ab42c3897a09bc1c780591806232c44984bd180609bc04f838f00b21d9c32e8fdf1202246c49e91f51226240c11b92291c4a0fb425986df0b120b0a1f6c4f307f216142f0870101560d5c25380871bba0fb42294893897a300c137838f00b2224c465cf1d1fbd224e1c784bd180609bc04f80590ece19747ef8901123624f42c2891312060fe43a18b4f1a0a2da4435c4ff08b51d0e2c483ff16a11b7e1c786de897b09bc3cc8fb1071e016425e92990e862b2404f48318bc2224a3a1c4a10e1f1dec298c5891fbd12f689383ff127909be04f8275013e0164893826f2532027c02c893d07f20f7e2798dde84df449c2d08767127a246c1fc89031d462f5a075c25b1dde36ca04fc09f0cca027c075838f00b21d9c1ef8531120222f4489892711e230ec81d83f90e861c3c2c2858d151a218c13784bc8e1f027c1ef87671202249c61d80590e1e1d0e04f805907be0e3c29887671202249c61d88bd11e23ffc11b8e251236240c36fca8916860a6401b8a7a8a630f7c04f80eb071e01643b386df0e862e1432e893d0e1e24d4298879b119626aa3a1c38f01d6027c1ef80590dbe16343878c3b15aa4cd494889ab124e04140948a37168e20c49a98ddd103a2dea387d1f51fbe08dc3a18f8706b91b7e3b38b6112422b5499a9291135620dc0828129146a2d0c9a98ddd103a2d7a1efc09f175603aa04fc0eb00b21e6404f83df04322df47d88fdf0dbe1de41fc8ad30cd246aa28cc0111abe2b4a1efc09f071e01643cc912704323ec449e90b307f21de43bd8ad32016128204fc0eb071e01643cc83df013e086435c84a08897162c7ef43df81d60e3c3cc82190896162c1ef444ba24e03ac1c78059127a3f7c1fc877b089612821efcf99094103ae075851907be19945be43df80b2)))) (q (q (ReplayFast.packedGroup 6 0x25a20c4c1891541126e5f48c5b179a299c5ca8c39157a126c6144aa189e22b5401b8b4f0cca41d4532c81b14ca2a54544893510f623e45db8aa116a60ffc82d8bcf127e30f25a9cc5b179a425455e44f19cd613c2345c81b0d162d0c6248c390bde30a2278d07515aa13c41ae835904b21d7c17a4b4397d2317480c8c4889e300dc5a7803109e21c1c56a881b123623cc5a1835d046e1a2c58e885d122330b46098587189d1a2e40d891b11e62444345885d26d11a2e40d891b11e61a2c2999303170113c62d4816b041213c25a7c275111d2d0e5f48bcd14ce2e546248c39157a01c45cb4b418dda1c6c7db4aef95de0f9c1c34b09815e02cc7724ae5a67624d255dcae50dd92a961ff8d1294f31c6406045278a4e29e2550cb4d172a2a5c5c18ff7173d2a565b58bfd17f6304c6068bb3196e13ec1b5c33111060daa416cbbb0e0e1c544164a918ed22e22547c6891f5e196c630463b8c7628f2544ca2314de29ac2748a66908329ac3628a66814f21040534a6598ca2fcc5d08c31158629c4620849b17a528f61768a3783d61f3a51ac8af052602f47404a138fa63cc24e8cff322c6032a4e5c1a103e226de0f987ce806f00dc076809f0e2e00dc428c0ed04a61f865bf835681e300ac14e80f10af90e7630d839c8083195c02081e08e833eec30d87b10f9e38d42ea4037806e47c401b8031013d00de01b870d0fc221443a08db1006e1c4c3e9891f13b225aa4d7c4f51836272c02f4973846e2aa2428c7e11f6621421f8c3f10b0521463f088510e8200dc557871504b216747cd8a1e8e831f8400b88510f2208dc19c87750e82161461a47419fbe1d043bd87791552308a445c3cb18cd214625287e1806e1df6383809e8093387c4db40378092121c01b86af8052280201bc049006e16143c886af090e0ce43ba802b1dd203bc55b46af82321aba388c79107923b22369cbf922c62a92357c14702cd13e612084f90ec600a470944f9848200ac6b986ed05871c6c15a403780923ecc01b42bb8ef61de46114037809239c401b413d8cb61aba01bc049090e00dc6e481191c4a0ce43ba8c78806f04f438b803684073c4c253413d827a012400b87670da6249c821879f0e8222f43d588f110ca129411b8687178e315c55d8ba318a904f60248203002e1d9c16190430f3e1d043bd88bd18462fdc478868719ba04f2101c487067204ce3ba8d4d14010126099833b1ec604cc71282491b92012415d84f902660cec7128249013e012412c88331b922b4414882370ece1dd43f48d4d0e2e080c5b9891b11e621847b68c0b071e374454741338092027c3ba87170266104438847438bc6182479e811d005200744da4711824a48a410682cb0fc104ce024827509f2012404f83a102660e3c78e43a18eea0e82099c4f90ece012404f87170b0a24d472788bd11e22404489820316e642141fc81330de6178427983799612129a099c58502660e3c388874314ca2d3c544851106f212048f0471196be16245b644f9813e012438b820309f21e8428c44f98092027c38b820315422b2428c43a1874235341658a00893f16a4099c7d50c12175c4cf855726ba1d649508f8d1e9a059a079c57b1292267c1ad8759093e4a82024c09f01e6012409981e50e2e080c27c8b650ece22f4478838f1cf6337c91444f984062a82099c09f0e2e04ca1bccb5f168628d40bb85ba8267027c07980490266080c1bc8b650ece22f4478838f013e39ec7b6823714250de610187671fbe1de43be8a9122c62e62101c203071e2e4c3648b8e84071b2c363838f1731050e44483791bad04ce04f80f300921d9c27c8711117a1eac478883902661e6c3ce838f040639ec5a0865b10a2050c5af8b61146a2a240bb917a90a32d3c8598b5282671e640998aa08e2316742abc6150f1e214444587b10e220bb227cca830f321d9c480892709f21e7c099cbe70aae1d9c1c78ed711be381a024c09f01e626144b985e70266330c330835900922f524b9c09f01e6223c418c12d0b2a0d741248830911f16940968c09015e160242fc609135e34f44e88a94906718242eb8b59136910463798f4a81e71c1c19d8f630676223c1da83ad1b9203cc4b98775067635346e481051c4a08dc1da83ab05220eb40b68e5708220e3c5c58b77147a2da464b8d3f106510463ba833b1a9a104427c929e88230cec1c78a8f16e22d8c6e88d3f10bd048609a81210de61042447c77506761fa46a68e571c4a08dc1c785a7111e4a7c7528b8b16d242cc38b8e06911f169c19d8b85151e28dc5c98b7116c60c54100850b232e223c1eb4379852205b41bc423395a208cc1354ce58ed24c3a135ce2d04d60ade05d82b726c132ee8e48c14996f30545568bb3212a2daa320c64109e61c0a65ac071123132ae2f28f52994721ec5db4c5f8b3a4c94242821282bb096c0ae8d9c988f2dfc1ad4c3b89ea25ac8a483251da230ec0454c43988605aa15dc1350575310e7018e01149d30ee00d8a46854303741504c0f88aa300e7e5828e97eb48f46fd4beb979a0a6455e4bd782ae05825dbcbb7174d2f0e0778e2323ed06960d292308fc31f8416dc2db1786023a5eac35504a62ad619f9231156a46f40d2c08f015e06925dbcb5b154642545f846ad8cb61ab47b48686894330542508bb2931311644c48bb7149d2f0e0588a4e8e53) (q (ReplayFast.packedGroup 6 0x3dac52f442f885e11dc313817711122e3223bcc191ed630ca217cbfb17fa271c603442797662ee47b58bc486d7318c6188bd3182e31745d083f10a160daa1f7c3f107432da41f783a087e329c45e98b3d174210bc62043ef90ba0c1c42043a196d20e847b68a6687db2d4c23b43a196d23db4183cbcd172a24fc61c42f5975600c216dc8bd0f56230c4418cb7228214ea0edc03101d71bf46d980eb067a0cfc213415f949600c2099cbb9054630ba07cc2930c1a1c541e681eb09c5029e40d8a691236304c6068cff182d00c605391dd0061034e8e386028063029c99a9075014e39c401b803101a608dc124825b01f204cc5a787d30e2620ec4878c67051904ce07c8933014d03e6069825904b6092411b80370062029c7b181250ec21d6c4df8b4f0fa620ec16d828d23823ed451240d3a452029a018c0a7024a029c018871b0e32312a018c7070061023e41689aa8063029c99a80a71ce200c407c80d3014e00dc7b19229024a0b2c3ad833f046e41d440d8ab71d2624d448d858510f623cc0af87b10bba1c64584808f0265057e19f833d156a46f44da816d0bda22245a18b9b10ba2e82099c71b1c12470207cc0a70bc61dd43a193430dea04941ac835d04b22ad2069cd8f014f03e47128259049204cc5d2825b1b920cec3ba80a722421e3c30a80d307e219ea069c78f04b2092419d877512da066c37240a7a0ea03e46e48133060e3894124833b1356034c15b91b5099e38bc0cd8775006e096c78380a7051a1c4c63340a782da1c0c0ed83a1103604142c2815f07da029c6aa8a8881a71c1c07c81331c4a09641248833060e0cec6e48775023225b417a8291006e03e46e4833b1356389411b825b01a50e866fd8b7b12d1034e08280d285eb1f241d540a794e22fcc0538ac2826703e471282491b92096417a833b135604cc13542f5a0ea0bd21c1c3151bd50bd617a83070bd603e47128249067626ac6e4826b15a215c42d48b9d00663e446fd87191782360a17ac30701f20cec4d580371b922b441488e25049209ac082825b046e1dd4509838301a7206c17a891b1242034c9b488f3118e217427c43838eea03e47128249067626ac6e4826b15a21b8c7a443079cae03e217ac81b16b22fa453385c31579057620e898c82b71da47a840f981f2056c07689ab067a1d8456a82530f1e04a4500843b0b06187430f8eab10760a1207cc38302ba056c07c82f50e261f4c2ce8129121e287c63385031f360a341838a4c870739ac1c1815b01f24c9462f8e03154d0e0e07c800d02b50bd6389825b0dee2f2438a916f149a03041e58a4681f341d407c803702ba19945a78237094a00dc07c866502ba206c49a88f9154221ec49088c702b632dc5db83ff05ea041429d82f70a1a16142ab8b691a26310217ac03701f205743328e9d169d068e3c7883b15160a14176861d089505760ad812d0b22146c6c2854881f3056c3ba80f906723534735812902323a3473b40f981f2056c01b815d006241d440d859d0aae19c449a887b16d2310c09492e703460bd43628b63143e26242248b5e85eb00dc0ae907502b600c407c859d0aae206c338893510f62da448d88f3210a2744494415d9062056a07cc15b0c1a03e451a88af09a2034207cc15b05260c2c306871902ba12e407c80c082bb0e840add07510a20574096811902521dd41f782f506721e4461b8bc31bfa12a422b845502b63eac1c142f587de057409682f5006e127c345881b15221abc11b8a650b0a185c4b480bb017a293c399860294cb24d45b3887b176e3f0465b46af82ba04a43578a468d17096c9348a46893f0eec1f7c03702ba04b408283ef0cca206c0698921118e13e45b6868a87df057409681290eea0fbc19c87910e2212e433285a9183e12a422980ef14010fbe17a815d025a00dc332849f14c90bd6383907502ba04b401b82f504a604a437a8b91052203b41f7866510362adc5728b5b16f22e6c5ca8b6b171a1aac5d043ef85ea1bd44d5815d02521c640768253172237543ad85a9050a3aac10486110d9a434217ad07502ba0fbc17a879106720464094877512da129217ac70707de05740968037020a199424f881b123622f406988f3118613e4345885d046e0464094824105ea0d5a55bcbcf17722e9c5e68bd3178a1aac5d9468b985a304c5f7836f189d13e66148c0d1ed631221f7c15d025a00dc08c81290eea00c45b283390f221c4438384a9048213e43b187b71c260fbc52184a5046e2adc3454b658e0e2d940ae812d0062206c01b81050ce224d4069887b16d22db636289d096d32f3c5358c3d127e2e6a5b2c15d025a00c440d8037020a0eec33887e1046e2d649b4865b16c62aa2494c92917e52d8e9b48be70d8a24a25afcc4114e22fcc5618bd300e205dc6934b599242246c46388f30d121d1c32d853b182519c65e68a67172a30e45a9867112692d4e5e683b717292d3e40d8935123623e44798aa1151e4da442e8c6517e6431c60b4aa198b6316427891c882bb39ac0ae4a438b52290a0aed07502b92a4662d8bcd172a4d3455e44f197d6316a0aec4f102ba36944c2881b006e2b5449a891b10f623cc5db8cb706ba08dc0c483ff151d06265a98b9482bb13c456a8037154241d40ae8b4f10362a5424d8189188e08dc5ac858515220ffc651893496b3185c0b5816703d2) (ReplayFast.packedGroup 6 0x45040a18bb71b0e16140b3816b03d21602035c0310a0a023a02dc717006100d60968ad5006a296c7b186610bce0b2c19f81a51cb500d6447800580621dd400283390f2a09fc01a84871e4a12941248ba5065d00d600280310f2a0ce43ba827f04ea3c94243832f0067456c296400580621dd43ea870d006a14146a1871700b6001401a85e10faa00c43c68f63024a07bc19f8032800b00d401887d51a8600dc282878d014e01ac1808609103a001417782ed03e24a842958daf051d01ae386881b0e2e1eac44183f1117a23c454887d5196e450408a81350e9613cc1088ddf00d62d1a09ac55f14de24fc61f41158faa2f445a68a990cba0c541b081fd0e95029e1ed8035806a4cd4018803513560cf438b8ef715aa041412980370af6029c1658b910f6e004440d87ab1106045438e8a690b0a2594090ceab051d04560ed8bb2814f085c01ac0310e1a1dd438b8035014e4d0c4298702806b1f5438e878d0069029e01b80310e2e1f543c68275011e206c24d87ab110632dc5db914107fe361c16d8585020a05ac0b38209147a055c2fe80191801023e01b803104b646a41fc835d020a0b6c3b5873d133a305202dc78d145e190418040358c12175c692884f05dd00ce31d854b039100c683a805b06763d8c02d8eb300b60cec4d5803100b61dd401987d30df21ee42ed8acd067600d46e4826b00521fa201ac707006700cc8ee805a8067016c94880330f1e016c19d80310eea1fa41ac8d4d23ca416413082328067016c19d8f6300b60cec4d58033011e016c19d8037006a029c1ac8357020a08dc717816d1036248445e88c711e213e424f8d5518a6217462740a78066016c19d80310bc21fa41ac802904d6182447140359cae016a019c05b06763d8c02d92910062016c19d87750fd20b2c1ab8027006625bc3dd896c806700c402d833b06ae08dc1ac8105006e023c3ba8411006a206c05389210f56246c2c28b1d118e224447984f9006621741da86cd157e07f444240ed8d8a255a01ac7750062016c19d8cab082e03b401a82ad09062b42076cdcb103242942908dae806b1dd4655833b026a048401a82b308de2b42047d1ed00b7016c99a805b1ce200dc02d8115011e03b40af881b030e48a41658a01046e22f44788a8f07f210ec0ec408f80b64cd402d8e7100b6049404740eb86622502047c0370062016c53b811501da03ac40d835906ba04743b08329046e023c235882902da061c0c488bd126a23c443d84d110ba22245cd418997a62b0c59e8fdb18c9061e0c4887f1541023e40d8a952282061c45e830703ca0edc4788893011e2a3c3c1867e83cb2e6c5d08d1f16f1045602d8031266a0792076c03114b6016a047ca7b1371016e02d808f0062016c37c87d301da0ce43888221155e0454252828307f61ce2110c05b0fa603b43c8822100620ce43ba8119025212941248bc312d613d4141838508b10bd63c88b10844339ac07640f99ae612ba076c03100b61f4c076878f01f225ac27a859d121e0c9422c8eff04260bb41be816881db016c3e98031006e03b411087070bb60bd40828a4b09ea30ec1f687130c060fe46ad43ef9206427a0cbc61b032e326a1f6c81b17662dac2508ae48443088401b80ed00620bd40828a4b0743206c0d142f580b61f4c018870712d6311c12482591da226bc20587a284430eec02d418790362f3462c8c0d172a062462d91410f020cc477140ed80b61384018405b806200dc3ba805b01da094c4d58ad50e021d7c19e81051e96088461581870596280440d881d05ea1c0448d87ab11e6220c1f88b691a320fe42ce843b23be114c2368def1da90c1e5e78b4d17662ef432d87811d890bd65e68a67187231241838cf326a508860188ad5020a03b401b818717560b2c500881b103a068e45e87ab085e24820a1cc3918520fb4079c5ef1891016e3ba805b0f1e03cc19c8115090e053c13b907102320a74015859d119503ce018814302522e1c0a181290062016c11080370f1e199440d80f312361eac11b88f31206220c1f882f50ec21d7c19e86df15222da468c86c507f2068c01a916308ba40a456042f5806e00c402d82210cca206c90780f283b72df45b541438062016c110803703b6206c1ae823704b22e1c079c91b0f5623cc44183ee80b7016c07982f5023200c440e8487128503ce02d83390e221e44018803705ea041409686651036246c49088f311b60e8411b84d1014e133c079814310ba2c72267c5e114850e86252805a86d71c443c88a4285eb39ac02d414394d630b461e89c7189d03ce5338c391852271c624405b81e600c417a881d00b604646d7405b81e608dc01882f5006e19941d084cf1036246c47984d10f56220c1b5814309c6318c6188ba1163a3db43bf833100b5138e42e8a6b17362afc62783b7062a2f2a0a1cb9502862a42268cbcf179a21745e9436b86d62eca267c98505e90e86079825904920bd45d292a11f1a16a40b340f386ba04140188bab05ea199401b80f30741109e3f788628743206c48d88bd0f561fbc4618891110613e424f842706d60e846188f6b18a50e862678c4f0d8a0e82267c2011ed62ac45bc83b711090e864318ab886d72dac0a18cb681e716a407942f5806e199417a881b06d6246c3d587e111e6220c11b83a0885f230c46d8883084e10bc24fca5514ba))) (q (ReplayFast.packedGroup 6 0x3a8422282eb09062bec1368d4115b511161588afc84d7057c1c88017088a0b740af891f1c0600f4135852d9022275c138843b1afa2c0c1ad426b923e07f400b8afd08ea09ac5578a628a2f20444eb9333025610ec6be8515960600aa16ec15f05ba14163c885df148613e613d82ff0509138e3c88a4301621342270c59914050b760af83911ee63de412cc017000a12e43c8876706aa13845808af90b520eec16e8b0515f614446728901126a406c1fc891311f20ca494687110146290c60f84d10f6a0962270c005002e0ffc222858919ca2c3a268c4b903b5132e1ff853a897b09c42c740638682078432b8d4f19ee27fc031801903e2067c9688b350c0e11c47dc449f8d961b1c261870d15a5126e57e8af5162d057e3be80050f32057c26144878722121a0afc6cb051e0c340af4487871e2b2a1c6c38d0b4d120e51482eb144d11ee11e929c88eb1d9c90d444587fe0d5a21ec5a9133110de3ea8b4888631474549442f8b5221aa0f1c01b03c5103e33b897682f7147c2e3406980d205ea202c769195d09c6138881087e31b1c2cd43ed803a11ea1f1c5e91d210efe0028f6687431da468f439d8ee225ba1c4c76b193d0cf63e689dc85a70d0c443406381ae0b4a020c2ad0cae0b2c0208019003a02b4031875f1316353a031c063166a11d2135cb2905d62c1212dc5ed0aa9004e0098f7904b5085e2cc85168027004c820801322fe096c3b8833d123e0a2c34c828f04f61d7c3ab832701be085a009c01304d60e1612d90e30dfe4b8c733875d0ebe0e1476a81d50f9649821c2c75f0eba498c455426b8026096c2078421070a09ac2c2833d071109ae009825b000a09ac7ef83550b3a053c904889f1c120e263318e8d05150e1658d825a86fb0e4458041f9879209ec915418183f22732009c18100250dde5ee858b17c10d761e18e6f0ae10d6e28d859518fd07d613b89a68027096c0fa90e32082103c2108e6700260f0c72a857080271bfc820842100262e421acc43f077d0d5e3b38901124e424c3cf433f8a1623d20fac00504d61d9c19f81f506ae0d543698fde86af07d412d879121c616a43ea828f067a0a2c17d816906ee4b1a0fac33f000a096c1358d9d0e261c543af835505ea3f7c2c281f4867f096c19f833d123d0cfe6ce917f0cda108419f43558ef61de47ee433f8eae1d742ce814f1c1e247c44b889f1afa0a3a19ec28f05160bec7004339861a0a3a09bc13702d50cbe50d8ed31d460f9c265430781ea156a009cecf25c6399c757801286030acc08f42db925a1fbc0ee4215855a0852165c657008a0782160c1f3018109d601e816484e70e241d6426ba1c6016212dd0e3013d09660598a308087079491880430349094e6e084b084933a7c7974233943a08b2110c9451761085e05991f8841f0f2486841f9815e46e206ac0d502c507d67cd860283df2fa461c845f18b5038638980e083d3082c0ed41e5858246f20edc71b14f106ee37d8b5c83470a440c4c45d070d061e32e833123f9057e3b3891482ab197c21841438a2a101202dc05b17c5045608a8b6a826b11bc2ed87c10ba1045608a8b788253370402f41258f3e365c49341218bde0edc440411d823a2de43bf8b9a823b1e043c18c2c82331c6c26741158b0e2e32053c58716d5023e1fc87fe80d717f4226405b8b0e2f7a01bca5f14aa161c52e40338662406a018cc0707fe2f8a002c0310f1a001419d92910fd23d8c1658dc9005219cc38b84bd04d50016019800502aa00c2019c00500620f8c01880050f2600cc094803704a626ac3b08a01088a160c30e861f024100de01880050e1a00cc01b835521b22d1c06f828e806f00c409480050eea37cc5004033800a00cc9928e03000a4c9401890d906b21d8410e87d880672b5400280310e1a0a4c74081f5151a07c4019833f03f2111435f8daf050d00ce018877506b6092412c8032806b17a44ea40339132229a002c031000a1f443c34005800a0ce4019803104fe1e3479284870eea12941248a0c800b001499a80050066177408e80270a520e740ab8031003a049445c81610e3e1c748de81bb15550016018878d0066001401a825313562b543b0833d067e1c34165802b103a0a3c21e8b1f05161c747858c0f1bfe1d0201ac0310e1a00d4002803700621e34019805b00d6041408c81291cfe023c3b0833d06aa377440e80a710362a441f688bd0f5610f4461888311de2edc2c28436814f42348d487b71bfe3eea047c03300621dd41078bb080d700dc01a805b000a00c43c680331b4a206c54883ed117a1eac47888c3110601ac5db881d06b20cfc6d7808e80d700dc01883ff00d60cfc04782371f8230bc1b78c50811f0a2c5a3828f04fa02bc7008bd680d71dd41ad8237049209647588688806b2614019c0310f1a01ac13f8f25006a00cc139406b806e00c4386803500d64cd47b1871710a648a40928329067e206c11b88bd12361eac54888f11206220c65b914103123a4c2c28d87176e045408e406b806a0014018803700d62b540088105074101ae01b8005006a00c4386805b00d6050c40d88bd12361eac0d188f11206220c08283f1011e029c165835d046e377408ac75f0ec2102c21e8455139213548ed8ac0814f00dc01a800500b601ac40d90510345023e01b8035000a016c035881b034604143d5888307da) (q (ReplayFast.packedGroup 6 0x132024c005009101763b9854d12a20172228c59d029e1e5c21f889721561d4c3b084c509521142104c2771d69012602480e18f2a09fc792915b11423de2055d1f51341012607080491ec20384024814f0b322f0448f82090a5a02ac2ad452d81c2012448f82090632053c2cc8bc100c6091c12a852c80930384024820d0b5205a40a58319183e034c912431984f60c64146420f84461e4452183c90701012607080c301c2018c123825506ee16a43c884b900921edc3da8111183e18f410743778bbe15ba070c3770af603841bb85710aa6169e2ce897f123e133c2e1828e8aa70ddc07085a70ae2005c12a847f029e0afc2ce897f20e2154c68088bb01ee3b7449d8d4b010211f22e1c6e90b85169e1bb891f1c0603844bf85850b4e2c7c1478a6d0b87276494245a786ee03842b8897f099e09dc83888bb123e380c2c28797002e08dc12a80f110123adc22d40e18cfa0ddc2b8801700c6091c12a80e1029e1e5c2c2891f20e2154c45d83b901e2202422d45719f32018c123825507cb0f942ec88110ae210ec2d345b5802e3f7a2d3c02b1ad2169a070c063046e4a72054c6fb0f221f4c38980e103a21ce4704814b07960bd415e816924f609440548ddb018e113c30d91c307ed0dde1bb85ad86aa14c21bbc377084b483421245a7868a051c08d82f518f50dde2d281f500c6091c12a856f0f6e1ec41bb83211b461ce47cd814b02d207ac0f6825086ef07d40318255048e15bc3d88d691e5a08dc2d280170f2215c44e5929d1b2e244c1bb85491322166e20688a086ef16942a1837708ad02ae043841b0155104e209879e8b2f020c0918a1702c1160e00b929c8b031e5c2cc814f1bc618342be437f87960dfa2bdd071123e048c102820b0ab716740a78553241203022a9c89f08762292267c91f0a2e48ac4ec82848187030c13d8791099d030e25c87d50f2213cc2f087010b523c943a583df0c9a0844205860f114213e4061883d1c2114c600b85308a970f0c2d645318a0a3f7a296c597018232b4305843f06c643bc3b08c9284b30e4412c404980c608dc00b84e30ed2012228bc797000a41c479290ce8a0b0e445a544bd9fc62a7a212d19b0b4a26fc20f840d0eba1d842908de9114209dc11a828512ea3f1425e41f5882e2bd438085e5082e169404c854502f6046c3ae8761084a228413b81f5050a4ac488c415181820f2c0a8437786aa10ac356837707222cdc0ee8b24897b16940938ea6894b17a40428ba8893f099c1128f708937099c50e83be8907063c1d844458eba09040c892a2860b11b4015421b8ee61bcc28e8e9508de259c9518cc5032209043e38304826b1bcc2f481351eaa086a09ac19302690f762ee8f3d13690d6627b8e7486af22f48c38aa8843711bc85440d18436385a02cc00501a201643658799088903460688799000a0f7410c83570b1a162c1ac8fb086af0e3c068835707ba1e6400282191f32121c3bd879f125e23a44f184870f32352431782011145111638384c287d31fbc16243578f3200141ee82191f620d5c1fc90b30d721de4243900b06e10f7606883dd07b617843cc80051f6216242b2848687bb034400285e10aca1adc24343599f32121a0ffc1ff20350cf62f285a51f150b763b4823d1bd50b161ee8e3a83c30ab40f080870102103c6d6936103b509c632d863484370acc714421785662b420cec08705d105d6237833d140d03460028799093e027c031823700da1c5c569406d8cb62aa2031c005002601b4433800500c601b4009817501a20e4400b8b0d0d722c8a0bac01300da05d406880630ece0e445168b0d01461f540ce8b190a2237dc7d085ed227a2b7a0bac01300da034400b806307222c343bd8fdf0b122bfc2ef84e280c700141c88217013e018c03680130ece12f459188690b2a275c2f68e5d09b62cc41388174842f018c10d80d1802601b4893406380da004c3b38063013e03441c88a2d16462dbc7d482dd0bda0b12068c063013e01b40098767072228b457f80a3029e166410b8bc1163214346fb8fa10bda2b7c06883592509018e0368013224e0e4400b8aff00c62dbc16e835707f216740ba40638722004c0368a2d224e1d9c1f48b190f5620e4838891f020a07f40db8e7300e22b7c0318a7c85bb2c8c4348b6f08ea2cc2135c2771ced086e408851b20e217d421d811b120d057e0a7859917821342036c06d094a057a036c06d02be005c3b3821b04d63de41c88aed15d62bc42c58ecd20850b1614782510e26222a135c21b00da057c48f90711c0600f428b8f79002e0e445748aed0ab22bc210dc15f0a0a086c036815f002e3de41aa839115d214c4575421b9ee6057a0ffc34d155101b60af84a505ba057c00b8767072209ac2228585090601b42c58f79161e2404987891307f205d40ee8b1282eb0a3c399845a80db14bc3cd839114562c2c3c88f79164a196c4c189870b0a005c1af8767120224d49878aa9111a23ec4898e4f07f2126c2888df106521c4417a833716520c4403685530bf617e41628269212e14b442581ff101501b610d85b51c0a15b40ba806c8a5b0a146ae8380866f3e6c22d406d866e01b2241c48305d6162c57c4483984e2bf2222c15f04d6005c7ef8f7906a909ae0af82dd123e380c01e852d02be0b748388105123e07f4135859d0722005c3b383bd1ef2) (ReplayFast.packedGroup 6 0xfe4805879504fe3c9406583f900620174002804301c24cf47bc915b061a2a3417f8e0121820c9c11b8dc10166116c22a8585085605ac0f282dd219e058409c82ef14be2cac61082f1821a15ca177c00500861da438b82f10f5e248445e891b0f56231c468886f0fde22441778b1514ba04346dd42ef8a1615842f682ef076a0f5c314872a85bb017c2f48359214e1ecc02792d90dd6172c69d41e5861a00140218b07155a236438b84a105b905ae0028b3f182e30c42858573061e04148538a70819738cc002805d0062032c021816b0ed207940559071034a041417b426b8ed2450c488853282d7038499e8f7905fe380411b86c304d600143b487ab10ea14cc2c2828502d6041476d89c484d73de411b933d061a236455687170942305416492151f5d032e018805d000a010c13580cb20e2041405581a50ed20bde2d3823716b1032e0218c17163a010c0658b3e84d701740218c17000a2cfc3618b1d01971da417b83510a6500c602e8e33019603840218301217a001498b8929006219f413540318d8a196c021803106320ffc5ef805b0a162aa41a885c486331b1432d804317b22fec26d877f0ed224845548efd11d20d341ea86311be215447e643019c66017406580e1000a19f418081e504d702ac838891f034a167401e826a83cb344c021891103c90c060218e33000a19f40f28585163a41c448f845104d7118c129c45b1dfe0ee2065c05d008638cc1298929006209ac85e86c50cb6010c71980050ed2246c55487ef046e032c19c872c84d738cc3b488d9267a3de418682370e2e12cc48d886104d62ab41ff878a84d70b2425083ff17e236dc5d342539c66010c3b4826b20e2247c0fc81051c024cf4129426b9c66010c002826b03ca24446898b1c850b2cac6948b068197032c26d88fc83cb1da448d88bd11e6230c1428d1903c90a1659f9103182d09ae71987690cfa1c7499e8f7922b63f2c11b93670e2e116c2c28b8884b33dac5584253a63e2d620f2cc1322062ce20dfc7910a9506e60a58f8880bb017406ec0dd0256177c1b5834306ed03762d085df1b021d643b084b909be1c4430780c1042205aa02ec05d03ca0374095811b01c216940fa8253037e0c8430b828f04120c6404688a10ade3cb492f840d066e052c0b481b903d61c1c83441bf81ba01740f280430b4a03843b481bf04b2103418c845708721c8212cc1e501ba046c41088a12329082e2d28f2d065e00a41ae41bf8f2204ac08d825303ea169473481050ee6001437a820b048e147c38c8431134a0ca445e893510de393c12c81bf046e0d4c5938b15164228cc4e38ae6837f0a141748375037d09660708fcb0221094e0558811087600aa0dfc1bf02d1082e08d812b104222846ed89c081bb079402e80e10b4a059c0b581470296380c01e86a304260374105840d083e228428a424786820f0c67b4229848e27020f2c1e50b4a1e9420b876105ea1c446e0845a84071794101870e83cb017433e87910b4a094c114871503ca04ac12c826b022213bc7cd8fab02960944706816884b3001479685ab232908a612985a50f2219f4002877304b204ac135822904ce0efc014853f1ebd09ae05583e484b316940f2d07103c9094e2d2877304fe1c748ad933d06fe0bfc6338fcb1c02116c0b581690a7e107c40f422985160a3c13b827b10420c9c20680df15e5082e2a48d9508a50176212920d0f22049c2f38229137e14842d2805d02d6489c10583c31b7d08a64df919b0516148428f841f1d19083e3b48eba835709fc8b0413d91d61812085c23d0115011e023826681171da41ab406389e6178437984a716aa11740378df5158e06da024c4d101c9010e002806300862b24045867d0092010c03680170722247c838803d020a133c134827f02161e6c7508d9711f604f2085c10b0c8a0df20d2c14f0f2e41c42ce8117024600ac14e843b0afd02ae1a1826a80c7012433e804300da053c00b808b00c608dc94e858502763a2c28b408b8af6010a036cf990a36165472c8773029e1e5c031813b077d010e0028043002e0e443c8806d0bc2138c52180a31a5a13e2036c1a500863e54024806d0086179400b85a50132105c7c7817b0f4a04ac13b922709ca052c11481ab02de022c142823701561bcc1858252835702cc27b8a3a80db4834021c0050092010c0d580170cfa083c0318237153608d412c806d066908d62178ddf267a1404005420f808606ac024867d041a16a40b581230f22264c4cf84f90e221d5424d41ab800a06960d282370a0a160a0d2cf790b59010e021857700c6177c2d089ad06ee0d0c10740439f661dcc02480170cfa010c2d281a5046e08d430b81ab23ea268437781e5008e099c24f802904464ab47af828d08b2150c39a41e582d6059c0a583008357169409385e7137e07946df8de10356013211ac237002e1c1405541a58092010c03181270bce466c4df8601083e396c2908de11ac60692021c043009208a67bc85a50f2a1dcc13f915b267a3c9417f83271c02037c7be4043809208d42d280490cfa08a40b3816b1da61e9c0a583010bce466c10589ad0086256c206804d01a209dc0b7828c860300f45ba82128453012433e85a5008e099c01482291ebe1e44681423580c6049c2f3919b137e18047a0840d083e1d743b085211ad2069413b82350602))))) (q (q (q (ReplayFast.packedGroup 6 0xaec1c88b0d0b161e7c213892c81fb1dc43ca915b21da3f4c13f866901fa004a033d075001a019c624815120ea00340338c49021227ec47f891f015606940fc803d0e41042683a806716561db40068c49184205040df8c0718a2142c0848c4f236a043c3bf865f25022f12084c7910211043e6288ab9189e46d41518bc480cf019c83a800d021e2ccc0a8c6f706da07543c887150fa61c4c2b38150821f019c3c887150fa6043c099c6f706da159c0ea871302a1043e0339075001a2af4383800d18b61c3462c865f0eda246c481810f102e2f32087c2990db5019e83a800d00ce043c59988ff13f6053c2ce81f924121c82087c06720ea1db4087877111fe27ec8da891f0156053c2ce907103f20414700828f051a24043d5823704ba09a447d887519b610d41a9842b179e1d243a286b2821f1db4006891f015616748388d4103fa06941de8105179a299c1368c3880cf1e44087810920ea043c0338a85167205040df8955014646d432f92451fd5019e087879100ce04263ef8f7880cf043c0df9075236a05040338abf185a24446098bcf02123182033c10f037e41d48da81410f2206ac0338c3118ca2f4c60b8b1d0213142c11d40678eda246c481824b02661db43bf8587069e0794033865f14320422125c4a1197506fe3b887910ffe438c33586f10842106412581d505a62ec40a3876315de468c16141ab8eda2ab455885870efe06ac0ff8ac083571dc43ff90e30cd61bc41fc842104960b4c5f28bb11565043e83a800d115a2af462e8315021e3de446c8717046e13c46f5410f801a41d459988ad18522af45028a0918b206ac60681098a16161c3bf81e50ae63f8408781090c6e101a0d5d075115a00345998abd001a16940d58bcd037e09dc7c7826a8357003462c898112060a8c62d81ab04d718dc5f441ab8b4a105c7c785e50de60de41a1803882bb1e548ad8fd304fe3de433480fd83560e044d980fd06f505062d2869d02ba456c0a0866904963e7a132c3911631096632f8fea84770cb43b685c506a206e211ac50d17ca38646fa83f90d7908a63bd8779183901b6006806d224508260bd899514b24b820ffc65f03c9075e07a91bc83a31dac3b68afe83730a646f583cf1fb505ce38080890bd21ea41fc81fd22d612c20b5c30d1489057e3b48532829705dc59041438dea050c21a823705d20b8c0378291036e33cc7c1414390da21cc43d88371f0606dc148806f1df504ee438885c82230d0c11440f78bce04c468a92cc81db04c420f92cc810b106c04289ec80bb135422e8f4280471da4158400d8046017433e80a901ca003402140e5877616a40dc8111183e13b4280827b09a2112c14640cb847a0e82063cb3f0d8a2ce2054c5a9037200143ca858101c24cf47bc823505fe2a6c20d843d0736203424d404382be0392011c02300ba001433e8043029e02ac838891f0b3a069445d803d099e170c147813b01ee2efc1b1893b0df601ae3e2806a8087008c6d1805d000a1f4c02186fb06423a1c39c828f04120a343838f9b1f5609540a582f504a202a41a281ed03ad010e02e80230e1a1f4c3c880ed008613d44b583250c860dfc17a81d104ca031c22a840b0836376a021cf5b000a010c3b480cb07fe42f498b805b17be196c074c77f03c9032e021876904d6196c0658285162a2bdc76d91348197010c0ad80cb01d103b6021805d00461c343c88da31eb600143b48b07180e2ab411e8c130cb6246c0ad886107f21c1c0a182c9059e03b4250806f17b207442e04143800a1da433e830d07aa0a3c146871304ee099c00e84471ebe45b422a40ed955a1da46f584670e0e295402684a081971da448d88bd11e6230c12c8688807f0d041a286a5011227b4236842d07c500e617a87111b81008e7198022806308f4554402381960fe4018805d004602ac48f859d034a00f426785c3007e00e2074c23d157100fe05581a5000a41c445d859d123e1e5c147845b04aa17f40784039800a02ac0d2859d029e19f45df85a68047017401880cb02d6001402182dd007200fc0118b2b189e3084362850b0efe196c0ff4023800a0b741fc80e90d8a196c1fc800500861da41af891b15521fbc11b802301da266c1c98997050a2c545198879062232647d484d909ba17dc40540ed8ed2246c3f789031242231c41b865b0d8a2aa4021835104763dac52e8201268a06dc0b6806f01da43dc5dc40ed9ed6277c4ed86c508060ff41fc935302e611dc3f189ed11524a9461740e980861da459c8c2d1222142c2b9830f020a3474535403f88fe00140218b07139e274c5fd8c130d8a196c3bf8aa9007e08ec1a6901b0a26050a01cc00500ba05ac16e804301da00e45958c4f18422ae432d850b0efe08f442e88ed11ee23d44328bc51ba20a4485b40398086001402e8031019605ac16e80ed08060ff400280430ed20d7c49088bd118e23c401c885d04b2266c1c98997150a0a1458a88770472142c3bf85730fba03a480d4259847a0d4412c40398ed2246c430840307fa0fe424a8b39142230b44888abf2286142c2b9830f062a37440848a6b059e0a442f490b700de2f3c6db829518c21f8c37989ed100612bc61e803908ba4672076caad01da304a16ec043182e318c6188b1d0cb61dfc16e41e58a16079216ec50b00862cfc3b481e5949215ca0b5ce330196) (q (ReplayFast.packedGroup 6 0xba48a482a91cf1054e2ed8175036a0cec235913907620aa40a9802a845727ac1d840ef81de2e0a07ec5cb1809014607e805084531e6410dc00d0985039e28680e680e717a4044807319490856014801d04cd050e98c81428107020c172420b801a2d841c5800515f907fe7cd83231e0105e617683c90f9d03166d580c502f107e65a5828483eb0fec84d4073839a0a4403941ed801a00147d8405d8bc2017201ccc91167d00d649288230bd2022401c8117039a064420c803483d70aa41598c9483d30ed43e785ed07a639720f2c00d000a0dc20e9c7011b82129435a41d18a221ef20c4c291031216ea0dfc76d120106ae0068fb0834b28fc0868b6a82bb1f6c32685ff04224d7c3db89bb063a3c8422c4151801a449a0a7c00d090e3d7458a41478ed207420a1c0c71665019e28880668283238436840c989aa032202ac6ff0cd624ac1568053042a0154165413f84c6093c0154037845600da02dc05b17b104ce3d7813e8223003402c410f801a027a080c00d06e103be07780f18e0e2e82077c0f101de0fe45ca87690e2e416c5cd40ef8e4603c40778a3f172a11bc3528a9701ba04d45a6800515b20cb438b839704362e6c08e8b7916d61b14285820e81e303c451f841901fb04d423786a501f903c60d3885a81df03bc5c68ba1172a001438b839701e22b645cd8b790a3a1b145b5810d19ca3dac1fc83e9118903c65d08cc50e2e2e6c3e080f107f20e746898b9481e34a8c66281f30de61cdc71d89ed01b21c6c06040ef834e217a074c7550761039665382f3190103863b881750cd60ab467a840f1c5236b46a79361180a482a06ec23d000a2b62055c23d1d710176393805d0db102a64a78dea80d702c405783cc809303bc49c4043868a391a01ec0250032099a006c005001900e6733802b04c613aa00bc6ff0cde093c34d400d801a15ec01c400d8086003437d832100721e5c0a780ab0b3a41c448f828f01ba22ec12a893b00d603c2006c0390092010c01e803f007a1e6401c800d0156005c838891f1e2243f443380dd03fa05442c68474802f00e4055803d002e1e64021800d0fae0384838891f1e1243f40a8810503fa1de42c687f11c6e1424482403d808600e401e814f0dfe095c0ea859d163e0a3c080927c807b00e405480ab0b3a41c448f81a5007a118c12980dd902210ec41040a9807202ac0d2800d0152312401c80ab0fae0544599814f00861c043cb8a67021a08042ce891f20e2380c01e88bb0b4e133c12a828301e224ec0f683b5107a0b946a08bcd02863bda054c7890073010c01c8c4d01ca010c054803f84ae00fa054c0391eb60034054800d00723d6c072810f01b9039602180390df60c84072825725ca410438590e305d219b433782871d9e011401581d3078649ea072c0391eb6003445680430df60c843e987150e1a03940748c5b126a23e451083cb04a2263c30d81ee81d31c1c01c40e580723c0c021403fa59e004a01cc043007e00e400880e4807f010c01c86ff0022095c71981410ad241040ea895500260fe4972828f163e051c32c830d24f604042c2803f1862305c59f80e918c500fe4aa803f17be04cc61041019c7e059c0f58117042500fe4aa8901117a244c4619079180e283c5ec4039808600e407080e48073003471988351c6600fc01c8043001a0384088810101b9044600680a8820300340e8811102021dfc0a8815d002e1e7c433892d125e136c3f788e9126e0f544a9415d8a1600345f48b3309b637345338109187209142ee8bcd0b8a24d490d810510f607f41e88d0e82a3448c606411185be161c606403f8086109471980390086003441a80dd015200fc088886704ca136c00b882a822322b45f48a671872030e26d82011d3500fe57a8f2d083e044410540398086030c02180e11c661c0400681510112483406e810101521dfc01c80170a0a104c8914039801a38cc021815101ba0384080877f015248344568b33181a161c01c81ff18b500e60a880430222091c0ae85970f52045c35a802b0072102c01f415d840a07a20a8c04301c238cc380800d03ea037408080a90efe14c45998a67181a373408682010b0e13547b588c511922304481883911ca4204317806f1872426c22e846f2052316a080cf0918b103764078c28815343f462440678bde4812024c14f0b322f042c08048808702a406e89fb01ba019c054810100850376054877102ba039403340a980ce3dcc03380dd0152039206ec0dd00cd04ce26d8fe8821317bc80c40fd8dfa19ac029846f168101b62c385ef0469019e07e806d00ce00340a890fc81fb04243b880fd0156053c48f859d20e206947018e01051e097466d829d087627f44d98809246a1a4422d40fd80ce042403681410a0a03f411485b4821301b4033800d21f901b603381090e2a1f4c0998713155e319c060864f0e1a005c006806d0ab23c22099c1090fa61c543c8813300ce0034407810f802e1ae2084c109021e1dc4055814f03f2247c2ce90711c020a3c12e829d19b627f421d88091366116c40a9234821f0424033800d1cca01b4055814f03f2247c2ce90711a82163415a8e01177e0924163410980ce042407e806702120d5400b87670d3a141467c410980ce005c3b3800d1cca04247bc88d90e2e4cf411b830d0d7237ac5da8299184904260068f11002e) (ReplayFast.packedGroup 6 0xc8c11380d904ae0ba20ffc7150fa634d40ff40b184ca07cc6b5408d86363bdc00d808d0161079e30f8e8f25b9066e0c1800512aa1c1c006809f01462a145f287ab1fc22c84441850b212a1c4c58a819b15cd029e0538b788337079c0cd41f183e60eca0cdc7d30f1e00342918ec304de3f9c38a81f1150e0f348cf819b0442097453142d3882a208433786951a061a5a131c26319ea004a161c7932016110c33a895a85831dc41834195832a0c4a00ac1950029062643d8e4f02ee062467842bd8696053a15dc6f10cd61ffc5a082af13850a160029075050909d61818d831821099626282c0844b2bdc5198071150907ee0ed87c903f50656006819480ab095c02a4195844a06541c8800512e108961c7819483cf3f0c04e41d9a1ee16fc89e41b18b3e12f20cad075032a41d41c580051335068615683af078e076a0cac00d136104d60028288810b04943cc800d00b2027c00281a1043202140a78e5903560bac2c682bb072e0a1409a892f22a61c5c0804135801a1e6402c8e590356163446388db2142248c07383f920160b0c1f8912c810b00143cc8219001a068404f80590a9e1dec2c5879f124e24bc46088d511d234ac0d5907905d6142c1fc82bb0de61b3c1428085026a11bc4f684450d4a2d04147870713d104960928195000a1e6400681a100b206c40d58e59029e162c23d41b18b1a11ea092c005001a027c0928717058504963cc800503620a240d0800d00b2065409282bb05d6136c0d58e59029e20ac3008284824b003402c80050f3248340d58779034206542c68124836300343be41a1800a1e6436386cb05861c3410d4195800a09920b1c1b111a643920a5c151053a2cca081c14b15cd02c677082e88033258c05880191e4e39643db810317b6046c57a835b11422b5c0ca410380322bcc081843f0032163c7cc83211f95040e00c81d88163006457a85911f32146c08180b118fd040e00c85911279035602c81508033146c2fa8f99081a006406a85d901624ccc01540b18dea19e405840d5a3061dcc00c89470dea103428d85f51cb216447cc800d15021a3c1558abb0f8639bc2ab40b185562aea00cc01902c6146c3b9878f045a0a2a00cc40d0a362534206868f02c60064206851b0bea39642c88f990f6e150c5c88301029202c413a80d481631edc76a82bd0162128a06ac1490a3617d47cc85911b42040c06a8eab05d1058e00c840d083a146c2fa8e590b221dcc0b18da11b5a39bc7c08225200a149a0b1c40d0a3617d42c8877302c6387401588210292059a0b1ce590b220b4c2cd814902364a0c0d081e702c5006600c840d2666228200cce591f321644360840d083a146c2fa800d0ee60c6421f8443003201ac787847d05fa0c0c17040198f1e0f1c00c819f06390c6672c8f990b221b043c7840d0a3617d42bf81491f020c6418ec02b1b5a4ba218cc78f0a3616446228e591f3200343b9882500d63e944214225844a00aa180cbdb083e00aa113c7d31e0108961138225131638c217fc3f90911006601280191c8a38aa17bc9d914490bd63c890d0830343dc85b913d03e60602179c5e71cba38640fe8585039e341c177c06f091d0b7e3ea8611146e10da16ec8dd075508ae0c9822a85ab103c20487c31c5100c632d803085a714743d2832e859f178c08942cb80de497a062c00d1145027604e8540805f00bc06242c7801a121a161c00d15a50aee0069298856b00346a442b1801a464a14ec00d1b850476541811c852b009456741e3804a078a144c229167d0a16006870884431dc411042838cb60ffc202427f87f22f6a13dc2911ba109de12b838484e7197c7fe426d9182235407340e1806a0382135c729123509a61329075165509963cc8218815b147405689ed06ce06f49514219801a086212fc8b11fe6120477342558eda2482129c00d000a2b741c58b448497092c2d48a2e8497092c2d48948849b0f1460f424b8c12175c12590d105261d642e692a1255a079c10881db049a19242608456849b1f5430485d71e2d092e2eb830b0f92290a10bc5450a9a1d8428f82171041092621a800d1699037606e8a96813b027456242458a220e8211dc09f0e12212422f8d7e8463279434b41f58bbe1684328415d83ea057469b41f58e1a18341dd419d868209ca0bac1a515b105762d486f70fb6057431f844c82bb13fc0ae4153871600345cf40e9801a212204ec7d30137176c37c81530e0e027404d81b508d618e40ba409d89ea054c38386f9013a03a42ed89f281d3064c0748d9881bb03745ca417581d21ee20a9c15308de176c37c81750b921ee43ba81b482eb1be404e815308de3904118846b0bb605d43e683ac82eb3d5424941538df2390c37c934b0ea6176c2e6828902a613f44e641538ea642a404e85db0df2279c06b896a813b1be42ed809d02a6192c190817505d20b8c04089cc82eb054c37c85db0fa61ee4325809d02ea0a9416a81f482eb0c843aa86f905ca0eac0408d7882a7027437c85db0b9211a40a9819d02ea1ee20cec755064234d41d683b11af6020427e823a82eb0c840a9846b0df222840acc2e91472021c154802a82a7027423483491a6a0c8c0ac409d813a176c2e6875314e502762ed913902ea1be40da846908d602740a981990646091412f819c848b39bc01583a7049a28e211dc6f905ca))) (q (ReplayFast.packedGroup 6 0x40436480a680bb032c04d800500ba01b43c8878d0f1e1e1405380050e0e4c62065c01f049600143c2809b019601744aa80f1166605741448d71150a0c5487182371bd61ffc1488aee81e3026c002878501962bdc3c681e500ba01b433e87070286008a065c74f003e104402e40a7829e162428c409b87221e1400f824b00ba026c378878f24a201b400289550f221d3c3ff83f9268640cc1c581a48137017438387850f1a0794036801f0f22026c5ca8ba10d8a344c01183f907be2d6a04dc06d003e092c3c2878f24a21e340f2805d0f221ddc3a7800508220cac04d814b05061b147bf409b81362fa202ec791013e029c00f824b0f0a1e3c928878d00da1f5400289550eee1d3c078872300ba2ccc59080a30286458c5428de5262e3c8c57b405d813e0794064805d09562e5202ec09f03ca0324362805d065610141fc83ff07be032c5f8405d8d8a092c04f855f1706458c0198d1319da365c54b8b5b07f223e4489805c81e31e143c6878f003e001407883bb051103c63c28791013e3dfc00f878d0f1e0eea073c45d09ad032e32f84aa814f007c12587850f1a07940028955014e2c84051868d00662bda053c01f04961e143c681e5000a25543c887570716157c5c18033055e2d6a019cc6f04e500c62f18946803f1e140f680050f0a1e34053801f006600c495f89268067007c3c88032816f00140a84033813e1e140028707043500c68788100803f00c400f80b70b5e00cc3c280a7000a25543c88b6b01de1e143c681e50cbe1e3c3c88b790a161ddc07382e8816f00cc3c280a7000a25543c8875700622dac5c68b5b016e2e540658ba125ca18dc54b40e793de3ccc5a640cb8f0a1e445ad80b7172a1e3c5bc875720fe0fe476d9078816f1e3c3c2879116f21e340f2867d0cb60ffc1b786ab118a22fc5d088f3044e1a245a6823701ba0a541908715262101b63c281ec80630e2c019401f80661e143c681e5014e00144aa87910f1e494400f803117f62de4195806d0a6e231c12a406d97be0fe41ff8c290ffe407c6174031803e1e143c792510f1a0794053879100622dac5c68b8316b617bc0368537117e230472788e51e0a25740788b9e80db0fe41ff8b950ffe2cec5cf40318f0a1e340f280310cb601b401940318f0a07b4142803100660cac00f87850f1e49443c681e5014e00144aa87770bde02dc5f480cb0e0e406462e40cb83de03240c240b78f0a00cc018832b003e1e3c92880a7000a255405b87850f1a079406586f7203e2fc40848c6481971d5c8cc8694816f1e1401980310bde0cac3c792510f1a079405387910eee1bc43ff916f07f220ec3fb8e4b0f8e1aa43508db4806300cc00f87850f1e49443c681e5014e1ddc1058c3317c600c432d865f189231443c28c330416029c8cc87fe80630cac3fb83f907fe31243ff890918a1007e3c2878f006600143c8814f1bce1e143c681e5003e00c40648033014e00144aa87910f1e02dc5b58b830bde032c534832d169a2dac0d2804f0469032e3c2878d03ca007c01880c9016e1e445ca878f24a200144aa87770fda33b2064c65b0cbe316a05bc0330f0a01b63c7925106561e1400289550eee37c2018c757055d007e3ab86f31eb2007c37987850f1e4944019878d03ca029c00289550f221ddc018870718a62e846188c5d18820cac32d85ef0f7a22543fb88d7118e23441fc8ed91ed6158c0b68c9102721f1c38c871b06b238240fd4031803e1e143838c16803f1e143c7925100661e340f287910eee1d5c00f8b6b065600c480d8c0c80631bcc7ac401f8f0a1e3c002814f0eee1e143c8800512aa029c3c681e500661e3c928801f0de600cc3ab8f590f0a0a7200fc65b003e0a141fc803100da17bc187809b147e1a944af845d0191026e195901a80db2e343de889511ae231c29c80e7261100c60188b8d15720cac06540318d8a1bcc187803100da288a019c7850f1a0794053800512aa1e3c1348b15160e00cc144809b1666050c3558af7003e0fe405b8a8509d2028c379891b0fde066c132806d164109963ac87c71989066e0028a33027a0b14590413d8bde00b42b981a9202d02de3c2878d03ca1e3c0028b1516661aac57b879115b21ddc1758701123623cc394885d014608dc09e401f803e41e204dc75725ca1e14019800505122c1c3c78b150a161e340f280a712aa1d5c542809b0146197c7f0893523b60fe447c8a7523562bda04dc6f104d2255431b8f5915ed00ce3c28005160e1e4456c80a70eae02dc0198b3320fe0fe40cd4033800a1e1405b87d30f1e1e3405387910eee1c1c0f28b07162a142c56c809b00662b9a04dcb1504d225540268a3304ca026c78d8b2084cb2c54583850b1b0e2bda05bc7d30f0a0014583878f162a1e4456c82690f1a079405387770eae1d6c97286fb06422ccc32d870701463a1c57b93170e721c5405b8f9b0f920cc40338ae704ca2c82175cae70662142c80d40ef81de2e7a174cb7905e228fa09ec7570eb627fc1569361166a3aaa053c785027a029a137c005043104f63c78785000a07e43c8838c814f1e3c00281f90f2204f41c580a6827b1e143c7800503f21e446f3405b827a016a119c233107504de71f813681f33ba407c426583320eb2113c77f067d0886385832104ae27820ffc6ff0fa64b943af87570e2607fc3e783c711ba) (q (ReplayFast.packedGroup 6 0x297205fc17707162de45c685ef0402058a05ec28504d228cc5738ad9162a040c09040b3813a0f6c04c812d082e0cf400b800d016e48b404c812d067a105c00b814b0bca16942a2850902f6046c19688a101f6406c0f240a1809e42c465290cd05c90276906800513c6105c2f285a5013215140bd8761165a02cc04e80a1059a2b4466683271c7a0a1a059c9e30bca105c2d28216813b027479d40a1882e13dc22d40658bb60a1201ec0ed036100be0868353046e46a40f18a468017140c3214007801a001c005828f051a1c3454e400780160a34005828f001a088c41d803d18ee002c0178fad007a334c35f8cc908aa1a7c77687f30fea226c40092b9123a333c1ec800709320194647407784523ab201ec6bf005e002c01e8c6b1982115465e84b7019e1a7c7b28eed07b2001c1f087f5197e200424c8c8300cb002c3b887730eea09e4147895b26ce0afc23f8076807b1a7c017800b0ee21dcc3ba803d1f5a028439286bf198e115413c828f12b60afc03287f30fea226c40092b919960f9c24c9367122e3222050c03d0d3e1dd4032822902821fea01ec02f18e21c9401e404b8d8a0792017c02f00160a3a017c0a1005e08dc05987750ee21dbc3b984570b0a052c0af81aa805f0034005804b089202f4636802f0052009c05f883b051902fe224800b197a113c146827d098e033470483d5195102f6025800b0ee21dcc05e80bf089e0a34639827d098e034c79c80cd1c1231a2069c76f0eea1dcc0d584f30ffa0864065c587029d02fe006800b153a0a3205ec00d001600bc014828d1076002c3b880bf051a113c3ba802f042a0afc1ec8027009602f43da869f04fa131c06681a71262032c06c8ebd0a0d03363b9877526ca04dc15081668197002c6418c87019a12ec7b240bf881600be0258775001a002c3b8876f0ee61ecc214844f08fe127427b84f309ce0a34111895b057e0b944508edd005e375413a8805028a322c3fe8c8518fa1e741b28114817b1dc43b983e7092210a2050c00b051a02cc26383f909aa1ed43b887510e9e1eb43b787650eea1d4c1118309017e036405080c1017a0fdc22b81e7114216140cb8285029e16a41b48218817b125c05e40bf8612088c05f845d0ee21dbc3b98775001a0a040a8814a817b1dc43b787730eea02f205fc3f90f6a1dc43b787730f661dd425780bd829606ac1ff80e88167002c1468223001a1b72017cc771dba323a005c0cb001602cc3b980130016133400584d3017e1614065800b005e02f43da87530b9a003c22a83f90e3a032c389876f03ca1dcc928828501ae03cc0698ce481af3364069cfe1102502fe065800b017a02cc00784588167110421c8938807f13148e3402f817a02cc05f84ed0b5226640698ce2801700bc2d48d91101a1ed43d6800b1dbe3aaa017c74f0f5a1dbc3ba80db18ce3aac01782f70016037c01e82190eea1dbc2f6877114a6052c2f6874f0eea1dbc3b980cb0ea21d543a986c503ca1c5c0a785ef050a00fc6c68bfe807b1dbc3ba821a805f1dbc06d8c671d561dcc065874f0f5a1dd417b803d02de035c0a781ab0432086c3e685870eca31d46588c8d0ae640640d7802e807b003406d8eab0e9e1eb406587cf0c420bdc3ba876f0ee6032c3da87710ea6053c0a581ab0432161c0808f8d02ae174c012803d08ba291c0a8c8b10e2e00fa080c76f0eea1dcc0d58161020a15ca06dc00d01b503ce3b8876f01e630a206dc74f0f5a0bdc065874f0f5a1dcc06d80130f9e07dc5fa861b02c21614082876f0ee61dd453481aa81eb0d948f940db815e02ec2878161020a1dcc3b787650eea053c0d58f4f0431032e06580db01961d443a9840121b208742698f0c81b71d4c34940d581b6084a065c76f03ca032c3da87710eea15940a5865b01ea167466b80d512e60a2a07ac76f0eea079406586c50435032e2ce80cb25f2319a06ac00d0ede4be417d877501963c3475584591c0205a4668862b0431032e983926e811f197412f403f800a028c009907502a5004e0878013007e032a02fc05f21360fe48508284807f1e6401f8707000a035410c81ab043604042c686c921e2023c49388c10b1a1c1c00287990436428416d9079056a03a41cb82c681ab1c5c08740cb800a003406a4013801a027c009803f010a00144928150814f0d1c68b4013801a027c05386f10026009c0ea401380ba003404f80cb0026057471880a70ee219ac12e871b1c2e26cc1e380f50e2e1c640ed818501ae293a0c2ce09038d004e01f8085000a004c0a8415d801a027c065818f014e1bc40ea413980fe1bcc18284f7201d04262f486f3031e0b5415983a901f200aa078c10915c60c7c078410980fa03c60d0818b03b5032e002803f010a0544065800d013e19ac37880f1021211bc5a088e68213017400680cb01e2027c378866b0ee217740098b4108e626cc12e819103ad03c604f866b073e00d41318013049e1f041ee40cb819609dc05340cb807e02140028151001a027c15d90e2816f02140a840a7807e021405b403f801a027c01f805d0e36178c521409b800a086a04ac7710de24d0a036c0951d0640e426681c3201d00fe002803f00ba003404f805902a20574378866b058215d4108871b0e2e233a01fc00d000a016401f815080bb032c00f809b000a01b43c8878d0f1e1e1402e815d0512) (ReplayFast.packedGroup 6 0x5429a84b502ba15ec07581d6802b005c0e4850d03b2248446389351c9e16bc36a847f04523fe4034815d020615b4083884d0be2119400a4069802e07244808913126a393c3798229046a17c46ec831109aa13746a28069234903560e4850d04d208540fc86cf0179032638b80c4815b1c5c05681e507f2108c6898136818b0afc12f8151240204dc00b895504b243b40f240b199c2079204ec4db03f5024600681d6811b002c546800502ba0894100809101aa47bc698408b821a01261a581aa808f0e248208136808700140ae401f8716031200dc38b0411002e005800d0119002e00d87d300161bec19087388037010c00d82970b4a007a021c01b00161e3c38687130c05006e3e9800b00861c4c39c82f70fa6002c0218739064a1c345d7801b0ec202741a48347052e1c1c026828b008e05843f58642808f00140238183219d010e5d787150e5e1c34527401b80161c1c00d8e41175e1c3441d8297009a001405880430f6e38b415b83ab01161c4c63387cd036a17343988ba500923e12021c00b0e0e006c72087d30e261ce41928c6700860f1c0f840b180161c1c00d8e410e2a1f4c37b8f01064a010c5d680b10765006e38a8baf0e1a293c1928043052e1c1c0268bad0035010e3e98bad0f9d006e014801b0756035c6d0400b801a002c38687d300861c5441d834701920f1c4db83ac81931c348568a7e8087010c00587070e1a37543e9875b033e0eac1e28f9a8087032437d871500161c3438380430e66375485682e281931c5408d800b0e1a0a5c3e985dd05ae1c4c0648f2b0376003454e40c980ba0604095400b8e1a0a5c3e9800500163cac1e380ff0e0e07fc0f98d3902160b5c0c583290682051c1d7829120ea05440f28137019204741198a41243107ce07f800b03e61ccc3e986fb10b20f1c383800503fe02bc386831b052208ec729822084771c3400287c719d608860f28151115a03247f541f3852e002c1e380ff02361f4c02e87cf0e66186c4b585ea81ff1ccc07f419f878e02ec72481f312f903fe0058707078e02ec3e98e4903e625f405d883e8117067c60280ff1c8a022a04ec09d1075023683a808d0e0e05420dcc01302c502360468005044208ec4568279065a09f40bd80dd037109f61c58279800a08ec456808d04f108ee110808d0e1a079432f86d5000a060c4aa823b04be3faa11dc18300261c340f2800512aa197c7f64221800a2152046c0050daa088409b87d30df60c844b587390a061b5404c808d0bba08ec458427983ae07649a6816284ef18541424275800a03a207dc70101f509960fd823d0405098e1a4848283870e2c0c841598e022284755815882a300340e1838b000a028a009c01302a102f600980bc8193004c06440ef802603ba08ac01302290896009822482eb004c0ba41038026040a06ec01301b909260098248834b004c0d24039802600e212fc01324ad031e00980c684bb004c648425180264c5a127c013125108ce0099250845b004c27d42298026265a113c01313ed088e0098c30843b004c5bc421780262ee210ac013162908460098bd88413004c5ad420380262a8a0fdc01315ed07de0098bde83df004c5f941e78026297a0f1c01314e107660098ae683af004c56c41c980262c1a0e1c013173d06c60098ac2835f004c55c41a18026314a0cec0131719066e0098ba6832f004c5e9419180262d320c2c013176505ee0098a9682df004c5d0416980262ac20b1c013150905760098a3282af004c51f402f8eda22741fc802e80871e441e1825107821c343e98341075a07fc08d82b903b2010c0cf4061878612e43ea824b06821e441d687f9033a301403092c68223248445a816d039a072403781fd197216c44fc409f9e7a0a12042c51d0509016618a80a88027003404f80590f3204dc4bd801280b304440068085013e01643ea803082a7173414241259aee0a12088c153024a044474b801282a700140068978829716a400685e3041a26f40a54151801a45da0a5c9651bf505160b6831c82831db449a40a58a1a029209bc005029503e61258284800f001c07c412b800e08ca084c007021101b6003806c8063001c0184049800e0122021c0070085048600389468237001c539410f800e4d0a085c0070d4d0406003885681f7001c7a540f3800e2ec2076c0070a790186003806081bf001c9ac40db800e3d2206cc0071c55035e003873a81a7001c99f40cf800e481a066c007053d02fe00390ae816f001c8f240b3800e37e204ec0070459026600387b88117001c3b14017802e168c731903c802f0f6c906809d13c60a1400684170bca3e642d28099025a15140828509002e1bf438086f3021e22b449089350f5622f446d887b10ea02cc05e808b016e0d4c1958248816f037411e86810f7a2ac2045c08b021602dc06e8783156102f61348a3315ce271c58a40b7917a23c449a808b02160374560832b0d0902ce62d8b3314ce2f341b98abc802f005c04c812d0b4a0f6c10480b6802f027404c812d241a179420b85a50a8a14241ed89e3001a3e6405e85e5082e16942a28017013204b4906876d13c60f6c095820308ba14241428f99043237d42f782bc802f179420b833d0b4a15142848099020a04b41ed920d013a278c142800d1f32005c05b80bd0166033405f8b4d0f062ee2066ca3f0f06)))) (q (q (ReplayFast.packedGroup 6 0x2c1448885062a0ed400681d7002e072428683610cb20ebc43182af052204dc34082c88073017c0b1815d04d208043d58839123622cc430816d00d607640fd8225036e00e405082911ada028e00581348073049401c806702161174245848d09aa0fe450a403984d207e490d8038814307ec0ae82690402028410a85ef1e36144474d8df701c216140fc84d5014604d422d8705081a24e422c40a182ba09a4100805f0f5620e411281b7020a07ec0b1891b116602840ac8f57007105660ae82690402017c3d58839044a06dc0fd85b101c200e60058038814305b40ae80a108ba117c2d880a301c204d4377934f0dd9028613f848c80d7057402f816312021eac4468839072a09a4100800b002a0a240fd8885062a32d41cc917a80bf057402281d900160a2405081fb126a21ec0b0817902e209a446f85850302064c0ac816d0256042c3d88087020601740fc87cf00be27f4035847c82b301140ac81d882f3002c14480a103f6057402281d9126a393c2f680e104d203e4306817721ca08520b0c04502ba002c144890111ca02840fd818702c203e40c6826902f205320b0c04502c207620c6c78d008a05740058289014207ec07c826911be161400881370326063422e902b07f2094404385448327019c04281f8831b161408581530d76021c2be81f8830f028c005828912361fbc05081fb126a23e40f28259052209cc07c826909b607743958143061a1bfc8a74179810e02142f6895d0b0a16f42a292a70235053607c826900160a242f6827703f22572050c1790f56220c0ae890111ca09a40a6818100ca060c05085ed2516005c0fc40a1829a05e402281d90f56220c0c080650306085448d8903117a230c380812b025214243ae83f3010a028422e8107114207240fc80a320f240a41fc81e50d363de409b818703ad060e03382770255060602281d902ba05dc0a34179808a07640ae817181f205860bb81598f56220c0a3414d808a07643d5888302da051e4448090828b16bc2f5413d8b5e11e2095c5cf050904a62e882848237174c142410b8baa0a12083c46f0509040e238828481ff063414240ed83320a1206bc4730509033e30d8284817f186414240bb83260a12056c529050902862958284811f177414240878bb20a12040c5d70509019e291828480c3091c030405f817605e2022c04500be176c07680670c2a098430990d3227211ac0cc815880cf011407d805f0bb6005c4aa80670f5620e40ae81c901da09a4380821503f2142c64c8fa91fc213542f683f90e9a44e4099806f010e051464e4067808a03ec02f8017039209a43808dc7032619540828ef5042a07e47b581fd1182397c47285ed0c661ac426a84a480bf0114056828500ce0174047805f0b0a033c06b80a112be0c5c04040a18bd21c041f68bed011200d407d84e709ee02fc3b083470af2028453640d78d4a0084205841b09ce13dc70a8dad03d60b72067c04501f609a414280670392023c286895500160a240568151072a0afc114815d0402033c7028df51cba05b40b8846109aa137487b81d701ae43640f240d78cbe096480f836106660a6a067c04501f609a4142800b051202b40338955011e072402f87ab107224d447c8e4f02ba4afc48982010b0a01740a885ed0c4a020406785b1036601bc06b84430e4e15a40a140d7a1d215e40a4814d1f021d8429283b1063a0a9420d8128819f2134814816d03ca43b422190f5026e1d8467d8d5081032fb42bc8761019d017e142808f00ce0724286805d12aa011407d8269015a035c0ae80ff09aa3ea445e87ab1fc2230c41c83f90b3a2b842f684d501f61c0402f8f4300de02043d88c9d0f9e16c41e382131b2503fe0ae806712aa011407d8c9904d1035e14280670392011407d8269015a035c8cc86a481af0a142868151006a04dc13688e5011217a4380845d01ae18cc0fe8f870f51035e26a84b107f242841f788c4811f019c0e48955008a03ec134821503f217bc09e815d04da2394316862f09aa07f401087a908ba04147284067802e0116005828903f6035c13480ad02a2011409b865d011e427c48688b512160fe41288019042a019c079caf50509023e047878d00160a240fd80d704d2011445680ad02a2117422f828501fe040c46f815d07ea27d485489610bba08ac3e2876101320b6415480f30246209a081c585100e07e207fc1fb015a054422f828508ba035c1348045115a002c1448ff5045e0574075c5ed01c308044fc408f80160a240fd80ad02a2011409b88ad0286023a06bc0ad02a2011409b81fb0193092c142804788be22c2022c0510dfe07ec0058289015a054473689550392095c064826909b6035414280d72052472422e829104562e44173804500de011a06bce6d12aa31ba06ac273121a22d417f9040819302b40a8824b00660a12056c0ad00aa22b2056c0ad0e2e1bd4480891300aa03160fd81e500160a2409b81431a26077412880b904d102b600582890e2e079407081e1026e22b411b932080a300440f240158192031414480d5124200544638285072e02b410a81f9039241e41fc80511c76050c26a8ff281ab005c4aa401583ca031400a892502850056062801500d3249409b4015802e072428681d9117a23c449088e9126a393c06286f3051209a442e9085047e08e41fc83fd01aa) (q (ReplayFast.packedGroup 6 0x96003814b009a1c5c0028029046e04dc0f2865b0296013c003804d0ed2099c053816d017600944908b5102b61edc37788db03420fe41278ed91e4e088a014c00b0105009601280290cf200aa041c0071c4a07940a5804f006604dc3b4891b01521fbc10d8b510106099204ac289049e02aa041c315009624da027c14b009d01fe04e8288809f013c001407b815e081c0c5903480af1c5c0f2403b87fe132c803848c805700ac15986ed099a015a019c007000a06e200ec0070de6325200dc0f9012a0f0c17a89a902a1003e00187af020208f433e834b0ed614bc003891b071623cc10483ff02be02ac0f2814b022a0fac16190d9001e0a3a001c007021e013400180bb011e029c04c801b003a040c01380d10105009e858856a803b023c05d813b02361f14898401b815a035c08d4003800e006c0448033021e00144aa805d001a0134013845d00761d843af83470dda037c14883a900f6025c00e85e91c2e000c68a84ae80f700ec1a481d48077001c087804d00760a4400d8089006600144aa800d001601ec1d687c30dce02cc04b8955043601640dc407b800a006c4aa810f1242236c003804d00760acc69c808900ba05b47bd85b70bda1f3c0ed87b1013e01fc03d8108813f00ec003810f009a006c044800512aa002c37382910066003404b809f034201640d7409f800e0034002801b12aa043c019808900760a4402682b31ef6248446d816d012e1b9c76c8005029e02dc1188e1680fb05ec0b7807d033900ee013845d000e006c044803303ca043c0028955001a013400583870dda0eac1d881370cb20ed40b680a91236240449089350fde223446d80c10b6d009e013800700360224019810f000a2554006804d0daa002c6fa891b1202248449a87ef111a236c2dd816d014e0ebc1da843300761c643e180b300ae079467481370cb60312013c09f004e075400ec01d004e001c087804d05660a4400d8089006607940028955001a002c09b80970272076c69c832920361e0406e8b5102dd027e002801b12aa001c044810f1bea17b449088db0b7605b402e90b1009a027c1d18dad0f9e1c643d880d19c120b4204fc00500362554044892111b616ec0b683ad013e1f0c05940c58152030609b81e509862d4406080dd0c6a058a060c04b110a18a46ec40a9834206bc134823d16a1027e087801b000e022400289551242236c2dd8df503be017402682b3052200cc00681a7072a1b9c04b823101b200ac071817f1d32053c2f785f9044e06bc0ca80a8812f246c3f7893503ca002c0028137018a09c40bd80dd070605ba044c50d03d9020e068802b0f8a027a019c007021e1c5c026401b800e043c0268717000e006c009801b021e001c026800d006625ec09b407d8c6e0822019c1e5000e0134019800b047a396401ec65b0eda2d4449a816f16ae088a019c5e70176021408d80a701ee035c08f401b9cb207143e1801a805b002c0028289115a050c8b1401b821e0014134821500360eb43b089be8037179c0b680bb1db2236c49081270dae22b2003c00d003600b438080890bd2034c3df8033031e0e9c1d28ca5000e2282019c02d0bd202240e6801b078e0f1408b8123063a00a40e9402d803600f41e383c5012e03c400280330176023c05f802c807b03c40028097006602ec047812b013e02b4895831c806704dc02380e8805b030403e8e090395008610481d103ed006e04b813701e2197400d82910db623e400281410089006e04b813701e2197436a800b04c60ebc1d592d702da062c05d876106521d6c00d902700421ebc3d88a3901060b9411b88a100fa06f406a884503ca00b41fc8e271942093c21d804b023a08b4107402d8cba056a010c7cf258a17b42dc802d0422006401e864680370eac3ad83af017605b404b813701e21974002804500421ebc38087cf0bda16e400d402180160ebc05d818b012e04dc0788005008a1da4755831f108a133400781e5004200cc13581ee81e303c40a840d5899a04f204bc92b1aca07fc0a886ff021e025c01a8219043603a400884db01aa079204bc92b006a02ec0478113027e1f141d687610ebe046c9538096827f023c05d813b013e04ac3ae83f3027d00ce3b68032827f1bfc18e813f1a2a1a6a09dc0bb011e04a209ac1ef04ca07ec006813b06560822099c17b00e20822076c769000a1c5c07641078342374c11140fd810e054a076c1510cba056c48d826511661222066c085010e151a050c04b043500e602f81630072002c14487ab11220284051c88503fa15548ed40a180720ed405081fd0faa43440fa805c81430ed4005828900be058c18a80a1044a00e40ae87ab123220e414881b302da0e640ec83b30eb64342050c0a100160a22050c0390bc2017c0b187d5120222348ed84d50ca619340fe8885076a43442d0805c80d71f5452886528073028c134815d0072017c100806b03b202843d58839193a01bc49a8e4f02c624044468885002e0ed40e4805d0f9e1ebc3d891db09aa12b4099845d0836102c4268dad1b42033407680fc81430574134805f02c644540fd403982da01ac0ec815d04d2080402f81631202246c4468861007202840928065039204a409581070a121d840c981b50b8a0a240d688851ada0ed414883b28143017c0b1815d04d20804480888d12362184489806b03b2) (ReplayFast.packedGroup 6 0x11c02a800d0082001402280070eda335448d890307160824048800501f208646aa80e102da17b40924061a2f240aa02ac04702a2041400c8005008a1db4005892111b609d402a808100c2053a040c0190b4a033422f810680c3001c00280450eda248413a805511b60184040845f0a22374c8d381a903cd020608285a50199018600280450eda2484474827500aa041410c84db26923a6c0474055820a001c07c80b908be1bfc09b8d510522177c2d08d8112ca1d846884047801a001c00280450eda011c07c8921118e0174005827504de0154899806122523dac66a838b02de087446f806704ee211a030c007000a02040224055800e03e41378005008a1db449088c7106e0154045801e80ab001c002804522523dac1c58157043a325c03382770105011e0a88055008e117c13a4047800e0014022876d1236240c0a28047026e044c13a87c30db237b43a38291116e469a02ac15100aa1bfc09b8047808e09d202ac00b000e01840a880db01260152048c45f0121024e22f8005008a1db448d8903012322c41398051026d015600581ef0052082201ec00b0dea024c04a803d00aa008c06d40558e2e015409b804100960242020c0050016086a01ec6f500060014022871703ca091c0058019008208dc01e8055026d02560028094812f00340c84057954a015a049cd71000a024c04ac1d9001a070a049c13701f2002c00287170142024609b871703ca196c00288ad0016086c074821909b6246c47987ef0d0e2cbc396404d80b2001c026408f810a021c659408382da042a040c38b02e901de00281c880eb46a40f2402f805e01644de804c805f002c0178081005900be006802d06961db400c803f00ea05d40bd8157033a00bc100831506524d1448d87e502da21841a683b504f60eca03ac02d002600b4195834b003e00be00c81ed007e0d2c3b6810d043222f44378353046e08f409b802f259e03a201fc76d00320a4c1da8565005205ec18a91db0fca13540fe84e080531784014402d800a00640ae816312aa00e42f6800b0c1a09dc144826901120c5407082011cba07ec00684d503ae43641b0802d0cb20aba00cc00b0f42164403a84430032107422b40198106164403a812d0aba006400b90d9058600fc60140758106164403b93410f6e01d416940778b22146c002808f20c6164c00c88ad026e07940418105002e003445e80a910de01dc5a8813501ba0e2c0274077826e01dc1448cfd02dd023e1fc859303ca04dc32d8005115a3d4400c83f90b2604dc002808e8107164c00c8591048636a409b83f9000a020c0f2865b02b6023e6898076810716446c580871b520fe42c98243026e006400b90d909aa03b2040c34b043501fe0b18769126a23e43b482891d7e458c0a88717018d01b60b18395002a1f542f082890dfa01fc2f6801712aa01743e7830b007201b452882de80ff058c1ca8015002e03e4044895501ce37d407c407d80ce27f202dc955124223a4005814d051200e4012805b012101ee04886f5021e09a40e4800b12aa01640ec88bd11860a2449a887b004a016c444850d0222041409181170996090497281368077054422f81c90a1a009423f8955126a246c45e91a710f623e445988c302da40a40f2805d00f207646eb825f002200ec09b4079800e000c026807b21a20934333405b8392255449088e9117a230c48d88b3126a21ec391847f01f20534134802b00b6060c094821503f211747b58a571f99016e0b680bb1112076202cc00f0de2000a027c15d01d600e2014c00512aa0094040838b02ba07ec02f8039126a058c04485ed1c9e0c542db856d196a05b40ec82912421008e0028029026e086c00280e9000a1c5c0f2804b004606aa014c001000a0094014815d051207ec134802b0402013c0498163044a023418a8c810c6d013e0028269008a017c4aa80870032085405e85ef11aa2394318403389b603a2014c0011ae21db4006838b00f900062ef8081011200cc01480010716003402a8190800300cc3db80050cd600942ef805d0582024c02781ef03c6097400081b0809f00142ef89550f56224402e87b1009e1f3c1da80a30025013e040866b0bda37d422e83870522004c3db80588067020400285df12aa009402f8289007202240b182250bda0c5448c81a31be900a600285df12aa0204012802902ba00e40448177252500a63db80050cd600942ef805d058202040d5850d003e05dc0c4882f099207f42ba4025800a179c2f1808f004a00a44aa81ab043202942c289351c9e3c140a887b700161c5c10d81e513f22a940fe81371c7e0752015c07f04d100a600285e901d100962f68025000a178c0478027843217bc0a740258bce1ec402e87b7000600940e0891f121e0bb2012c59d20e20bb43f5820502c9003e0018025001e04bc6e4400f800e052c02687b7004a003c05d82d1004e00a405f8e0880531b8409d400f800e00a40a5804d0f6e009409b8769029e2484474800f026200ac0fe82190c5e16142d9402b82621edc16881cf031601e40ed400f806604dc00387690296013c49088e911b601343778029029e1edc3d78025005607f4168816d21ca3b642f68269041644f4007402b843218bc74d8b1d09b6016a014d1dd000e052c02686ef009e04dc0198e5903da015c3b488bd11e20254552826516a1))) (q (ReplayFast.packedGroup 6 0x12fc003834b0356001c3b680111236218449a88f90002006400a838b02f60a6400d8dd0802b001c3b6891b00021c0401a80fb026e1ca400a81e4803708dc15f82a30162037200cc0070eda1eac43a891b10c2000401281510de60e2c00c8291129605b400d8237003a05ec06e866b0be50076148894b02da1db449a887b000201cc15582a71dea045c10281d2803710d46e8810502fa05ea00cc0010e2e079400c8b5100d1006611b8ca521c6037200ac0070eda24844638001071606743fe8fa7022a142c7b58fe1020a05ca008c1c3000f0044003800503b1001e0088003800600740034011800a075c1db8955126a1a0c43d816d1bae0a4400880011dea409c0fe816a8023075c0058955126a21ec6eb839502c6097c00a8289000201b40084015872a002c00a80008027043400f400f80ba0004032827700ce060c35d89f080132b24000c0010c46001c1ca800500120064007801311ca23546cb81bf017a46ec09b4013800a004c0048019029e000413a80410eda248446d800f09b6002474d8ed903fa05b40108127003500860008005000e1db449088db001e271c00f401ba3360bbc0e34013801e0004020827509b6002400c8005042a17bc318820102ba049c8dd88ad05e5003e0008275001201040038395010e0214007845d01fa046c2f680cf002623944ae85850fcd004e0048087010a003c22e811b02da0014003887d037e051a007c009000209d40208005010a021c0308085010e22b420e8958801300140748007001e00140008955117a230c437891b120622cc02084db001206ac00981050716006a009c50d086a49cc265823707f204dc009805302a1006e00280010082001c1ca8955124223a4004801b0b3a00340d584db123622cc02e932502ce12140fe814913f217b417687af03aa04dc1ff80570912054200dc00d0c46009c08a895c8027122422f83f907fe40a403a8136801300140d58009001e001400080130402007a009c005000e00044aa893510f6003c0098f830522006c0b680090f5620e4448804124360f5c4428587001a007c1c5830d0372053c0ba818305964202009c01b02da000402084db000a255448d87ef00ba07a400987b12436060c065401b800e003c00080090082136c00289550c461eac41c893510f6268c4448013243627e426480370bda01f40ab4013800a255448d87ef07a60102004c001008200144aa892111d200242f6827712ba032c0f64009800a06ac007838b001a004c01280010082136c0078005000e0e543118955126a21ec48d87ef1166017408a821d243615cc0fe8105001201bc65c845d025205b41e989a28027001c0078001004a00141ca8955126a21ec48d88b300ba0104033818313fa054c0b680ff08ba252c44482ed0c6e32e4815829102f61ebc03783ff05ce095c09b400f800a07ec02d800f000a006c128813707f207240008955008e07ec49a8e4f043e17b400681d70ffe00ea007c0050002255402381fb0082003c22f801280370004311800512aa011c005802b03f6246c4598041001e1224009c15100f618dc0b1400f800a016c0fd40018016001410d800f000209bc0a88013026e032413a4013800a03a43ea82cf02a2014407c845f000a001c81489031302246c0ae873f02a9003e0008005043200140dc800f02a203e40038299000a26044818ded01d1003e07c8007072a00140a8816303f6097c22f82f902ee057401280f9000a08342bb8955011237dc2f6806a800309bc000800f000e004609b80f9001a00140dc871703ca0044196803f047a09140a740118016001403f400f800a0004456813704de03e43ea800d000e00c402f832d0e2e003c0f2811d1416053a000c00104dd003e005801900460482000c7d50016000405a4007800a003c07c82190082003c07c8095000a001c0268011123621844908837008e09d4009801f00e2006a008c095001e03e40268007000a1db4022815c801f00cc002802102ba0254007804d000a07ec00380110aee2552010c0330042001400f4021804217b404a805902a201343b682751bee15dc0444021812a016401e809500061ebc89e805902a21db4003802f0cbe246c45e890304e6008201ec1e50f1a01e2019c00d000e0254017803d008a00cc02083150406030c0b44033800a01040198041000e01147f4404780160014144804f03f5011631181a7001600143b6816305120894015831504020234072403d800a001c04a802f007a058c0fd821504d2144402288ad14c22552022c00500160a2418a81a70072246c65a85ed0fde0a446fa8df708ba05441c38717026e07940a18d130902376201ec007012a00bc005876d071608240bd813302de08740ce831504aa144465a8467106e22d414880dd06a206dc0fe803d08ba117c1c38150807b37d412d848a80370c547e790808023013407c802f000a0854288805902a2006c6fb81d70bda15dc01d4007807a001c0cd800503b21db40058151008a094c48d87ef032e136c00881e504b21c9c148872b00960c3409b825720820bbc1704011800a07640058151008a094c0cb8151002204dc32e876d1242236c45a84db008e01540ad82371ef2070a02ac3f907fe03cc0c2404788be12246e983f92016085a022c00503b21db407c845f126a23e481481e5002222c409b400782a2) (q (ReplayFast.packedGroup 4 0x3740f08063032212d4158400f800600141a5801f0eda001c0068001071622f443787ab034a1bcc12483530652003c15680fb229a0ac2007c0070daa00340008005071603bc00181a500120d2c00f876d117a230c93983f90a1a17142c287ab107200bc031811480130124002c0770006010c002876b0006017c01c85ed001200b410a850b001e4afc001876b00be00b410a850b02c600e42f68007111a2334442800d02ea03d40fc860f00521c6c75e4009800e1dac00180390bda017c02e802d042a002413481f92671002608c8000800f000c00289551242231c00481c900be00b410a850b0022171429d858503f20fe4003401182a2000c002800902ba07244aa805f000200b410a850b02c60c5401c85ed12022334446800d02ea003c442836101ea19742c281f9026e1064003400f800a080413481a91c0a03e2004c0050356000c002895500020024285850d01f20194007801f029e0ac46ab8182801f000c00280128013000c0028013000a000c00f800512aa000c49088c70a760fe43d5838b1072004400480150562003c9a98096802b00144aa81511236000401787012082402c09b872903c90046002814f000a255449088c70a7617142c2800512aa24844638f6b07f20864003cf350001000e0068007072a000a003c0070016) (ReplayFast.packedGroup 1 0x41d400180170001000e005809b0012000c002876d0696001c36a8001001a0e2c00f81a501de143445e87ab0b8a230c41c858524e60fe4007823700a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39357 : (runProg 6 (evenMask 217) (s39357,get4 s39357 0) p39357).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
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
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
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
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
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
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h32 h46 h54 h61 h64 h69 h76 h84 h94 h96 h100 h116 h119 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u100 (R u84 (R u76 Z187 76) 84) 100)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s39357 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3373,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u32 Z774 32),Z4681,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1730,Z5769,Z1730,Z1730⟩,(R Z2426 u63 63)⟩,⟨⟨Z289,Z3595,Z289,Z289⟩,⟨Z969,Z5204,Z969,Z969⟩,⟨Z1925,Z6057,Z1925,Z1925⟩,Z2564⟩,⟨⟨(R u65 Z431 65),Z3795,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1167 71),Z5377,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u100 Z2074 100),(R (R Z6879 u68 68) u116 116),(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R u126 Z2818 126)⟩,⟨⟨Z621,Z4283,Z621,Z621⟩,⟨(R Z1389 u92 92),Z5485,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2240,Z7337,Z2240,Z2240⟩,(R u57 Z3033 57)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3430,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z827 1),Z4934,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1754 100),Z5800,(R u100 Z1754 100),(R u100 Z1754 100)⟩,Z2449⟩,⟨⟨(R u7 Z310 7),Z3647,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1048,Z5265,Z1048,Z1048⟩,⟨Z1966,Z6158,Z1966,Z1966⟩,Z2616⟩,⟨⟨Z476,Z3840,Z476,Z476⟩,⟨(R u84 Z1221 84),Z5395,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u121 Z2119 121),Z6908,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u119 Z2874 119)⟩,⟨⟨(R Z649 u69 69),Z4334,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5506,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u76 Z2281 76),Z7531,(R u76 Z2281 76),(R u76 Z2281 76)⟩,(R Z3118 u116 116)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3489,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z885 u20 20),Z4972,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u100 Z1797 100),Z5835,(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z2491⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3708,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1077,Z5308,Z1077,Z1077⟩,⟨(R u71 Z2007 71),Z6514,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2659⟩,⟨⟨(R Z518 u12 12),Z3879,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u121 Z1274 121),Z5420,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2177,Z7001,Z2177,Z2177⟩,(R u57 Z2939 57)⟩,⟨⟨Z691,Z4562,Z691,Z691⟩,⟨Z1591,Z5567,Z1591,Z1591⟩,⟨Z2326,Z7675,Z2326,Z2326⟩,(R u127 (R u119 Z3245 119) 127)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3531,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z908,Z5042,Z908,Z908⟩,⟨Z1885,Z5864,Z1885,Z1885⟩,(R u57 Z2521 57)⟩,⟨⟨(R Z386 u68 68),Z3756,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R Z1123 u94 94),Z5335,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2053 u36 36),(R Z6725 u68 68),(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u119 Z2748 119)⟩,⟨⟨(R (R u76 (R Z593 u68 68) 76) u92 92),Z4223,(R (R u76 (R Z593 u68 68) 76) u92 92),(R (R u76 (R Z593 u68 68) 76) u92 92)⟩,⟨(R u28 Z1342 28),Z5466,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2211,Z7182,Z2211,Z2211⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z722 7),Z4623,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1672 1),Z5733,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u126 Z2388 126),Z3319⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3384,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u76 Z791 76),Z4687,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1738 u36 36),Z5774,(R Z1738 u36 36),(R Z1738 u36 36)⟩,(R u127 Z2430 127)⟩,⟨⟨Z293,Z3611,Z293,Z293⟩,⟨(R (R u84 (R Z1019 u68 68) 84) u116 116),Z5212,(R (R u84 (R Z1019 u68 68) 84) u116 116),(R (R u84 (R Z1019 u68 68) 84) u116 116)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6082,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R Z2585 u54 54)⟩,⟨⟨Z450,Z3805,Z450,Z450⟩,⟨(R u119 (R u71 Z1174 71) 119),Z5382,(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨Z2083,Z6887,Z2083,Z2083⟩,(R u119 Z2854 119)⟩,⟨⟨Z626,Z4289,Z626,Z626⟩,⟨Z1393,Z5490,Z1393,Z1393⟩,⟨Z2245,Z7385,Z2245,Z2245⟩,(R u121 Z3047 121)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3446,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z847 65),Z4942,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1763,Z5805,Z1763,Z1763⟩,Z2463⟩,⟨⟨(R u7 Z316 7),Z3665,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1054,Z5272,Z1054,Z1054⟩,⟨Z1972,Z6322,Z1972,Z1972⟩,Z2629⟩,⟨⟨(R u76 Z480 76),Z3860,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1235,Z5400,Z1235,Z1235⟩,⟨(R u121 Z2126 121),Z6926,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R (R Z2900 u54 54) u55 55) u64 64)⟩,⟨⟨Z653,Z4351,Z653,Z653⟩,⟨Z1490,Z5544,Z1490,Z1490⟩,⟨(R u100 (R u76 Z2286 76) 100),Z7606,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3500,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z892 84),Z5010,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u100 Z1845 100),Z5841,(R u100 Z1845 100),(R u100 Z1845 100)⟩,Z2498⟩,⟨⟨(R u7 Z338 7),Z3715,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5317,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2016 71),(R Z6646 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2671⟩,⟨⟨(R u76 Z523 76),Z4062,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u121 Z1280 121),Z5427,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2186,(R Z7025 u116 116),Z2186,Z2186⟩,(R u57 Z2946 57)⟩,⟨⟨(R Z701 u94 94),Z4574,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u127 Z1597 127),Z5573,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2336,Z7783,Z2336,Z2336⟩,(R u127 (R u119 Z3255 119) 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3550,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z917,Z5048,Z917,Z917⟩,⟨Z1899,(R Z5970 u68 68),Z1899,Z1899⟩,(R u121 Z2535 121)⟩,⟨⟨(R u1 Z395 1),Z3762,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1128 u94 94),Z5363,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2058,(R Z6767 u68 68),Z2058,Z2058⟩,(R u119 Z2761 119)⟩,⟨⟨(R (R u76 (R Z597 u68 68) 76) u92 92),Z4239,(R (R u76 (R Z597 u68 68) 76) u92 92),(R (R u76 (R Z597 u68 68) 76) u92 92)⟩,⟨(R u28 Z1349 28),Z5470,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2222,Z7219,Z2222,Z2222⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u71 Z736 71),Z4642,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1694 65),Z5741,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u126 Z2394 126),Z3325⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3390,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u76 Z802 76),Z4701,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1743,Z5780,Z1743,Z1743⟩,(R u127 Z2437 127)⟩,⟨⟨(R Z297 u69 69),Z3619,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1023,Z5217,Z1023,Z1023⟩,⟨Z1951,Z6110,Z1951,Z1951⟩,Z2596⟩,⟨⟨(R Z461 u12 12),Z3823,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u32 Z1191 32),Z5386,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u57 Z2095 57),Z6892,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u119 Z2858 119)⟩,⟨⟨Z632,Z4298,Z632,Z632⟩,⟨(R u32 (R u28 Z1407 28) 32),Z5495,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨(R u100 Z2270 100),Z7474,(R u100 Z2270 100),(R u100 Z2270 100)⟩,(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3452,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z854 65),Z4948,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1788 u36 36),Z5814,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R (R Z2478 u46 46) u64 64)⟩,⟨⟨(R u71 Z321 71),Z3674,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1064,Z5283,Z1064,Z1064⟩,⟨Z1976,Z6338,Z1976,Z1976⟩,Z2637⟩,⟨⟨Z484,Z3866,Z484,Z484⟩,⟨(R u57 Z1248 57),Z5405,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2138,Z6941,Z2138,Z2138⟩,(R u119 Z2913 119)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4363,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5548,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2310,Z7620,Z2310,Z2310⟩,(R u126 Z3202 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3506,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z899,Z5016,Z899,Z899⟩,⟨(R (R u100 Z1865 100) u116 116),Z5848,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,Z2503⟩,⟨⟨(R u7 Z343 7),Z3722,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1103,Z5321,Z1103,Z1103⟩,⟨(R u119 (R u71 Z2022 71) 119),Z6678,(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,(R (R Z2691 u20 20) u36 36)⟩,⟨⟨Z531,Z4099,Z531,Z531⟩,⟨(R u28 Z1302 28),Z5455,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2190,Z7062,Z2190,Z2190⟩,(R u121 Z2951 121)⟩,⟨⟨Z705,Z4582,Z705,Z705⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5582,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,(R Z2345 u125 125),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨⟨Z267,Z3568,Z267,Z267⟩,⟨(R Z941 u20 20),Z5054,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1911,(R Z6010 u68 68),Z1911,Z1911⟩,(R u121 Z2544 121)⟩,⟨⟨(R u65 Z415 65),Z3778,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1137 7),Z5368,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2064,(R Z6800 u68 68),Z2064,Z2064⟩,(R u126 Z2803 126)⟩,⟨⟨Z603,Z4255,Z603,Z603⟩,⟨Z1378,Z5475,Z1378,Z1378⟩,⟨Z2232,(R Z7225 u116 116),Z2232,Z2232⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z745 71),Z4655,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1701 65),Z5748,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2403,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3422,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z817 1),Z4713,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1750 100),Z5794,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u127 Z2441 127)⟩,⟨⟨(R u7 Z305 7),Z3633,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1032,Z5233,Z1032,Z1032⟩,⟨Z1957,Z6138,Z1957,Z1957⟩,(R Z2610 u116 116)⟩,⟨⟨(R u76 Z469 76),Z3832,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u84 Z1209 84),Z5391,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2105,Z6896,Z2105,Z2105⟩,(R u127 (R u119 Z2865 119) 127)⟩,⟨⟨Z641,Z4306,Z641,Z641⟩,⟨Z1461,Z5500,Z1461,Z1461⟩,⟨(R u76 Z2275 76),Z7495,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3071⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3458,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z871,Z4961,Z871,Z871⟩,⟨(R u100 Z1792 100),Z5826,(R u100 Z1792 100),(R u100 Z1792 100)⟩,Z2485⟩,⟨⟨(R u71 Z329 71),Z3691,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1073 u69 69),Z5296,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u7 Z1986 7),Z6469,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2655⟩,⟨⟨Z493,Z3875,Z493,Z493⟩,⟨(R u121 Z1265 121),Z5410,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2159 u46 46),Z6976,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R Z2930 u116 116)⟩,⟨⟨Z679,Z4535,Z679,Z679⟩,⟨(R u32 Z1555 32),Z5557,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7654,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3522,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z904 84),Z5023,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R u100 (R Z1869 u68 68) 100) u116 116),Z5855,(R (R u100 (R Z1869 u68 68) 100) u116 116),(R (R u100 (R Z1869 u68 68) 100) u116 116)⟩,Z2507⟩,⟨⟨(R u71 Z364 71),Z3738,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1112,Z5325,Z1112,Z1112⟩,⟨Z2038,(R Z6702 u116 116),Z2038,Z2038⟩,(R (R (R Z2740 u54 54) u55 55) u61 61)⟩,⟨⟨(R u76 Z573 76),Z4191,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5460,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2200,Z7089,Z2200,Z2200⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z714 7),Z4607,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1659,Z5715,Z1659,Z1659⟩,(R u126 Z2380 126),(R u126 Z3302 126)⟩⟩,⟨⟨⟨Z284,Z3583,Z284,Z284⟩,⟨(R u84 Z947 84),Z5199,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1921 u69 69),Z6029,(R Z1921 u69 69),(R Z1921 u69 69)⟩,(R u121 Z2551 121)⟩,⟨⟨(R u65 Z424 65),Z3784,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1158 71),Z5373,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2070,(R Z6857 u68 68),Z2070,Z2070⟩,(R u126 Z2812 126)⟩,⟨⟨Z611,Z4275,Z611,Z611⟩,⟨Z1385,Z5479,Z1385,Z1385⟩,⟨Z2236,Z7301,Z2236,Z2236⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z751 71),Z4666,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1712,Z5758,Z1712,Z1712⟩,Z2412,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3375,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z780 u12 12),Z4683,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1732,Z5770,Z1732,Z1732⟩,(R Z2427 u63 63)⟩,⟨⟨Z290,Z3596,Z290,Z290⟩,⟨(R u84 Z997 84),Z5205,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1928,Z6058,Z1928,Z1928⟩,Z2576⟩,⟨⟨Z436,Z3799,Z436,Z436⟩,⟨(R u71 Z1169 71),Z5378,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u100 Z2075 100),Z6884,(R u100 Z2075 100),(R u100 Z2075 100)⟩,Z2821⟩,⟨⟨Z623,Z4285,Z623,Z623⟩,⟨(R Z1390 u92 92),Z5486,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2241,Z7364,Z2241,Z2241⟩,(R u57 Z3034 57)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3441,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z840 65),Z4935,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1755,Z5802,Z1755,Z1755⟩,Z2454⟩,⟨⟨(R u7 Z312 7),Z3649,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1049,Z5266,Z1049,Z1049⟩,⟨Z1968,Z6210,Z1968,Z1968⟩,Z2621⟩,⟨⟨(R u76 Z477 76),Z3841,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1224,Z5397,Z1224,Z1224⟩,⟨(R u121 Z2121 121),Z6911,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z2878⟩,⟨⟨(R Z650 u69 69),Z4342,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1484,Z5538,Z1484,Z1484⟩,⟨(R u100 Z2282 100),Z7533,(R u100 Z2282 100),(R u100 Z2282 100)⟩,(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3491,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z887 u20 20),Z4973,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u100 Z1799 100),Z5838,(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2493⟩,⟨⟨Z334,Z3710,Z334,Z334⟩,⟨Z1079,Z5310,Z1079,Z1079⟩,⟨(R u71 Z2010 71),Z6577,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R Z2663 u116 116)⟩,⟨⟨Z519,Z3881,Z519,Z519⟩,⟨(R u121 Z1276 121),Z5421,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2180,Z7003,Z2180,Z2180⟩,(R u57 Z2940 57)⟩,⟨⟨Z693,Z4563,Z693,Z693⟩,⟨(R u127 Z1592 127),Z5568,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2330,(R Z7676 u116 116),Z2330,Z2330⟩,(R u127 (R u119 Z3246 119) 127)⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3533,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z909,Z5043,Z909,Z909⟩,⟨Z1893,Z5866,Z1893,Z1893⟩,(R u57 Z2522 57)⟩,⟨⟨Z387,Z3758,Z387,Z387⟩,⟨(R Z1124 u94 94),Z5336,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2055 u36 36),(R Z6742 u68 68),(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u119 Z2749 119)⟩,⟨⟨(R u76 (R Z594 u68 68) 76),Z4227,(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨(R u28 Z1346 28),Z5467,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2212,Z7189,Z2212,Z2212⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u7 Z723 7),Z4631,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1680,Z5736,Z1680,Z1680⟩,(R u126 Z2390 126),Z3321⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3385,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u76 Z795 76),Z4694,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u100 Z1739 100),Z5776,(R u100 Z1739 100),(R u100 Z1739 100)⟩,Z2432⟩,⟨⟨(R Z294 u69 69),Z3613,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116),Z5213,(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116),(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6086,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R Z2586 u54 54)⟩,⟨⟨Z458,Z3806,Z458,Z458⟩,⟨(R u119 (R u71 Z1175 71) 119),Z5383,(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨(R u57 Z2086 57),Z6888,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u119 Z2855 119)⟩,⟨⟨Z628,Z4290,Z628,Z628⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5491,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2248,Z7417,Z2248,Z2248⟩,(R u121 Z3048 121)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3447,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z849 65),Z4945,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1765,Z5808,Z1765,Z1765⟩,Z2472⟩,⟨⟨(R u7 Z317 7),Z3670,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1056,Z5273,Z1056,Z1056⟩,⟨Z1973,Z6326,Z1973,Z1973⟩,Z2633⟩,⟨⟨(R u76 Z481 76),Z3861,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u57 Z1239 57),Z5401,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2128 121),Z6932,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R (R Z2902 u54 54) u55 55) u64 64)⟩,⟨⟨Z654,Z4354,Z654,Z654⟩,⟨(R (R Z1495 u94 94) u125 125),Z5545,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u76 Z2287 76),Z7612,(R u76 Z2287 76),(R u76 Z2287 76)⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3501,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z894 84),Z5012,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u100 Z1846 100),Z5843,(R u100 Z1846 100),(R u100 Z1846 100)⟩,Z2500⟩,⟨⟨(R u7 Z339 7),Z3716,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5318,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2018 71),Z6654,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2677⟩,⟨⟨(R u76 Z525 76),Z4094,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1288,Z5428,Z1288,Z1288⟩,⟨Z2187,(R Z7032 u116 116),Z2187,Z2187⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z702 u94 94),Z4575,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u127 Z1598 127),Z5574,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2339,(R Z7785 u116 116),Z2339,Z2339⟩,(R u127 Z3256 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3559,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z935,Z5049,Z935,Z935⟩,⟨Z1902,(R Z5986 u68 68),Z1902,Z1902⟩,(R u121 Z2538 121)⟩,⟨⟨(R u1 Z396 1),Z3763,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1129,Z5364,Z1129,Z1129⟩,⟨Z2059,(R Z6773 u68 68),Z2059,Z2059⟩,Z2764⟩,⟨⟨(R (R u76 (R Z598 u68 68) 76) u92 92),Z4243,(R (R u76 (R Z598 u68 68) 76) u92 92),(R (R u76 (R Z598 u68 68) 76) u92 92)⟩,⟨Z1352,Z5471,Z1352,Z1352⟩,⟨Z2224,Z7220,Z2224,Z2224⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 Z739 71),Z4650,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1695 65),Z5743,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2396,Z3326⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3412,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z808 u96 96),Z4702,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1744,Z5781,Z1744,Z1744⟩,Z2438⟩,⟨⟨(R Z298 u69 69),Z3620,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1025,Z5218,Z1025,Z1025⟩,⟨Z1952,Z6118,Z1952,Z1952⟩,Z2605⟩,⟨⟨(R Z462 u12 12),Z3827,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u32 Z1196 32),Z5387,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u57 Z2097 57),Z6893,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u127 (R u119 Z2859 119) 127)⟩,⟨⟨Z635,Z4299,Z635,Z635⟩,⟨(R u28 (R (R Z1418 u12 12) u20 20) 28),Z5496,(R u28 (R (R Z1418 u12 12) u20 20) 28),(R u28 (R (R Z1418 u12 12) u20 20) 28)⟩,⟨Z2271,Z7475,Z2271,Z2271⟩,(R u121 Z3058 121)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3454,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z856 65),Z4950,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1789 u36 36),Z5821,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R (R Z2480 u46 46) u64 64)⟩,⟨⟨(R u71 Z322 71),Z3675,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1067,Z5290,Z1067,Z1067⟩,⟨Z1977,(R Z6342 u116 116),Z1977,Z1977⟩,(R Z2639 u55 55)⟩,⟨⟨Z485,Z3868,Z485,Z485⟩,⟨(R u57 Z1250 57),Z5406,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2145,Z6953,Z2145,Z2145⟩,(R u119 Z2914 119)⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4403,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1499 u125 125),Z5549,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2313,(R Z7621 u116 116),Z2313,Z2313⟩,(R u126 Z3204 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3517,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z901 84),Z5017,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u100 (R Z1866 u68 68) 100),Z5850,(R u100 (R Z1866 u68 68) 100),(R u100 (R Z1866 u68 68) 100)⟩,Z2504⟩,⟨⟨(R u7 Z344 7),Z3733,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1105,Z5322,Z1105,Z1105⟩,⟨(R u119 (R u71 Z2023 71) 119),(R Z6682 u116 116),(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,(R (R Z2692 u20 20) u36 36)⟩,⟨⟨Z532,Z4103,Z532,Z532⟩,⟨(R Z1313 u30 30),Z5457,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2194,Z7076,Z2194,Z2194⟩,(R u121 Z2952 121)⟩,⟨⟨(R u7 Z707 7),Z4583,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u32 Z1614 32),Z5584,(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R Z2346 u125 125),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨⟨Z268,Z3569,Z268,Z268⟩,⟨(R Z942 u20 20),Z5193,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1914,(R Z6014 u68 68),Z1914,Z1914⟩,(R u121 Z2547 121)⟩,⟨⟨(R u65 Z418 65),Z3780,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1141 7),Z5369,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z2067 100),(R Z6812 u68 68),(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u126 Z2806 126)⟩,⟨⟨Z605,Z4258,Z605,Z605⟩,⟨Z1379,Z5476,Z1379,Z1379⟩,⟨Z2233,Z7232,Z2233,Z2233⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z746 71),Z4659,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1703 65),Z5750,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2405,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3425,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z819 1),Z4714,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u100 Z1751 100),Z5796,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u127 Z2443 127)⟩,⟨⟨(R u7 Z306 7),Z3642,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1044,Z5262,Z1044,Z1044⟩,⟨Z1959,Z6142,Z1959,Z1959⟩,Z2611⟩,⟨⟨(R u76 Z470 76),Z3833,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1212,Z5392,Z1212,Z1212⟩,⟨(R u121 Z2112 121),Z6897,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u127 (R u119 Z2866 119) 127)⟩,⟨⟨Z644,Z4307,Z644,Z644⟩,⟨Z1464,Z5501,Z1464,Z1464⟩,⟨(R u100 Z2276 100),Z7506,(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R u28 Z3081 28)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3470,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z873,Z4962,Z873,Z873⟩,⟨(R u100 Z1793 100),Z5829,(R u100 Z1793 100),(R u100 Z1793 100)⟩,Z2487⟩,⟨⟨(R u71 Z330 71),Z3696,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1074 u69 69),Z5298,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u7 Z1990 7),Z6470,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u119 Z2656 119)⟩,⟨⟨(R Z514 u12 12),Z3876,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 Z1268 121),Z5412,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2161 u46 46),Z6978,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u57 Z2933 57)⟩,⟨⟨Z680,Z4539,Z680,Z680⟩,⟨(R u32 Z1556 32),Z5562,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7661,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,(R u127 (R u119 Z3242 119) 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3524,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z905 84),Z5024,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R u100 (R Z1870 u68 68) 100) u116 116),Z5858,(R (R u100 (R Z1870 u68 68) 100) u116 116),(R (R u100 (R Z1870 u68 68) 100) u116 116)⟩,(R u57 Z2509 57)⟩,⟨⟨(R u71 Z368 71),Z3739,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1114,Z5330,Z1114,Z1114⟩,⟨Z2044,(R Z6713 u68 68),Z2044,Z2044⟩,(R (R (R Z2741 u54 54) u55 55) u61 61)⟩,⟨⟨(R u76 Z576 76),Z4210,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1339 u94 94),Z5462,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2206,Z7101,Z2206,Z2206⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z716 7),Z4613,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),Z5718,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u126 Z2382 126),(R u126 Z3304 126)⟩⟩,⟨⟨⟨Z286,Z3589,Z286,Z286⟩,⟨(R u84 Z948 84),Z5201,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1922 u69 69),Z6030,(R Z1922 u69 69),(R Z1922 u69 69)⟩,Z2556⟩,⟨⟨(R u65 Z427 65),Z3786,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1161 71),Z5374,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2071,(R Z6869 u68 68),Z2071,Z2071⟩,(R u126 Z2813 126)⟩,⟨⟨Z615,Z4278,Z615,Z615⟩,⟨Z1386,Z5482,Z1386,Z1386⟩,⟨Z2237,Z7314,Z2237,Z2237⟩,(R u57 Z3021 57)⟩,⟨⟨Z754,Z4673,Z754,Z754⟩,⟨Z1717,Z5759,Z1717,Z1717⟩,Z2414,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3378,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u76 Z785 76),Z4685,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1734 u36 36),Z5771,(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2428⟩,⟨⟨Z291,Z3608,Z291,Z291⟩,⟨(R (R u84 (R Z1017 u68 68) 84) u92 92),Z5206,(R (R u84 (R Z1017 u68 68) 84) u92 92),(R (R u84 (R Z1017 u68 68) 84) u92 92)⟩,⟨Z1931,Z6066,Z1931,Z1931⟩,(R Z2581 u54 54)⟩,⟨⟨Z440,Z3801,Z440,Z440⟩,⟨(R u119 (R u71 Z1171 71) 119),Z5379,(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨Z2076,Z6885,Z2076,Z2076⟩,(R u119 Z2852 119)⟩,⟨⟨Z624,Z4286,Z624,Z624⟩,⟨(R Z1391 u92 92),Z5488,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2242,Z7371,Z2242,Z2242⟩,(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3443,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z843 65),Z4937,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1756,Z5803,Z1756,Z1756⟩,Z2459⟩,⟨⟨(R u7 Z314 7),Z3651,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1051,Z5268,Z1051,Z1051⟩,⟨Z1969,Z6270,Z1969,Z1969⟩,Z2622⟩,⟨⟨(R u76 Z478 76),Z3854,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u84 Z1227 84),Z5398,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u121 Z2123 121),Z6923,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z2897⟩,⟨⟨(R Z651 u69 69),Z4346,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1485,Z5539,Z1485,Z1485⟩,⟨(R u100 (R u76 Z2283 76) 100),Z7572,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,(R Z3120 u92 92)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3495,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z888 u20 20),Z4975,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1805,Z5839,Z1805,Z1805⟩,Z2495⟩,⟨⟨(R u7 Z335 7),Z3712,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1082,Z5313,Z1082,Z1082⟩,⟨(R u71 Z2012 71),Z6578,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2667⟩,⟨⟨(R u76 Z520 76),Z3955,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u121 Z1277 121),Z5424,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2183,Z7004,Z2183,Z2183⟩,(R u57 Z2941 57)⟩,⟨⟨Z696,Z4566,Z696,Z696⟩,⟨(R u127 Z1594 127),Z5570,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2332,(R Z7683 u116 116),Z2332,Z2332⟩,(R u127 Z3247 127)⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z3534,(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨Z910,Z5044,Z910,Z910⟩,⟨Z1894,Z5869,Z1894,Z1894⟩,(R u57 Z2524 57)⟩,⟨⟨(R u1 Z389 1),Z3759,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1126 u94 94),Z5337,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2056 u36 36),(R Z6751 u68 68),(R Z2056 u36 36),(R Z2056 u36 36)⟩,(R u119 Z2757 119)⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z4231,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u28 Z1347 28),Z5468,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2213,Z7196,Z2213,Z2213⟩,Z2965⟩,⟨⟨(R u7 Z725 7),Z4635,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1689 65),Z5738,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u126 Z2391 126),Z3322⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3386,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u76 Z797 76),Z4695,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u100 Z1740 100),Z5777,(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R u127 Z2433 127)⟩,⟨⟨(R Z295 u69 69),Z3615,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R (R u84 (R Z1021 u68 68) 84) u92 92) u116 116),Z5215,(R (R (R u84 (R Z1021 u68 68) 84) u92 92) u116 116),(R (R (R u84 (R Z1021 u68 68) 84) u92 92) u116 116)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6090,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z2592⟩,⟨⟨Z459,Z3808,Z459,Z459⟩,⟨Z1182,Z5384,Z1182,Z1182⟩,⟨(R u57 Z2089 57),Z6889,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u127 (R u119 Z2856 119) 127)⟩,⟨⟨Z629,Z4291,Z629,Z629⟩,⟨(R u28 Z1398 28),Z5492,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2254,Z7428,Z2254,Z2254⟩,(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨⟨Z35,Z3449,Z35,Z35⟩,⟨(R u65 Z851 65),Z4946,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1777,Z5809,Z1777,Z1777⟩,(R (R Z2475 u46 46) u64 64)⟩,⟨⟨(R u71 Z319 71),Z3671,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1058,Z5275,Z1058,Z1058⟩,⟨Z1974,Z6330,Z1974,Z1974⟩,(R Z2634 u55 55)⟩,⟨⟨(R u76 Z482 76),Z3862,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u57 Z1242 57),Z5403,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2131,Z6938,Z2131,Z2131⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨Z657,Z4361,Z657,Z657⟩,⟨(R (R Z1496 u94 94) u125 125),Z5546,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u100 (R u76 Z2288 76) 100),Z7618,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,(R u126 Z3200 126)⟩⟩,⟨⟨⟨Z88,Z3503,Z88,Z88⟩,⟨Z895,Z5014,Z895,Z895⟩,⟨(R u100 Z1849 100),Z5844,(R u100 Z1849 100),(R u100 Z1849 100)⟩,Z2501⟩,⟨⟨(R u7 Z340 7),Z3718,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5319,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u119 (R u71 Z2019 71) 119),Z6662,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,(R (R Z2689 u20 20) u36 36)⟩,⟨⟨(R u76 Z526 76),Z4097,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u28 Z1290 28),Z5429,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2188,Z7040,Z2188,Z2188⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R Z703 u94 94),Z4579,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1600 u96 96),Z5575,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R Z2342 u125 125),(R Z7835 u116 116),(R Z2342 u125 125),(R Z2342 u125 125)⟩,(R u127 (R u119 Z3257 119) 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3563,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z938 u20 20),Z5051,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1903,(R Z6002 u68 68),Z1903,Z1903⟩,(R u121 Z2541 121)⟩,⟨⟨(R u1 Z398 1),Z3775,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1132 7),Z5366,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z2061 100),(R Z6787 u68 68),(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R Z2770 u125 125)⟩,⟨⟨Z599,Z4246,Z599,Z599⟩,⟨Z1358,Z5473,Z1358,Z1358⟩,⟨Z2228,Z7221,Z2228,Z2228⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u71 Z740 71),Z4651,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1698 65),Z5744,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2401,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3413,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z811,Z4703,Z811,Z811⟩,⟨Z1746,Z5784,Z1746,Z1746⟩,(R u127 Z2439 127)⟩,⟨⟨(R u7 Z302 7),Z3627,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1028,Z5219,Z1028,Z1028⟩,⟨Z1953,Z6126,Z1953,Z1953⟩,(R Z2607 u116 116)⟩,⟨⟨(R Z464 u12 12),Z3829,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u32 Z1197 32),Z5388,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u57 Z2099 57),Z6894,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u127 (R u119 Z2860 119) 127)⟩,⟨⟨Z637,Z4303,Z637,Z637⟩,⟨Z1447,Z5497,Z1447,Z1447⟩,⟨(R u76 Z2272 76),Z7476,(R u76 Z2272 76),(R u76 Z2272 76)⟩,(R u121 Z3059 121)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3455,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z859,Z4956,Z859,Z859⟩,⟨(R Z1790 u36 36),Z5823,(R Z1790 u36 36),(R Z1790 u36 36)⟩,Z2482⟩,⟨⟨(R u71 Z327 71),Z3677,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1070 u69 69),Z5292,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u7 Z1981 7),Z6425,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u119 Z2651 119)⟩,⟨⟨Z486,Z3873,Z486,Z486⟩,⟨(R u57 Z1253 57),Z5408,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2151,Z6955,Z2151,Z2151⟩,Z2920⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4414,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1553,Z5553,Z1553,Z1553⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7630 u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,(R u126 Z3205 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3519,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z902 84),Z5019,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R u100 (R Z1867 u68 68) 100) u116 116),Z5853,(R (R u100 (R Z1867 u68 68) 100) u116 116),(R (R u100 (R Z1867 u68 68) 100) u116 116)⟩,Z2505⟩,⟨⟨(R u71 Z362 71),Z3735,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1108,Z5323,Z1108,Z1108⟩,⟨Z2030,Z6690,Z2030,Z2030⟩,Z2719⟩,⟨⟨Z535,Z4106,Z535,Z535⟩,⟨Z1322,Z5458,Z1322,Z1322⟩,⟨Z2196,Z7077,Z2196,Z2196⟩,(R u121 Z2953 121)⟩,⟨⟨(R u7 Z710 7),Z4594,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5708,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,(R Z2347 u125 125),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨⟨Z269,Z3570,Z269,Z269⟩,⟨Z943,Z5197,Z943,Z943⟩,⟨(R Z1919 u69 69),(R Z6018 u68 68),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u121 Z2548 121)⟩,⟨⟨(R u65 Z421 65),Z3782,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1143 7),Z5370,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z2068 100),(R Z6823 u68 68),(R u100 Z2068 100),(R u100 Z2068 100)⟩,(R u126 Z2807 126)⟩,⟨⟨Z606,Z4271,Z606,Z606⟩,⟨Z1381,Z5477,Z1381,Z1381⟩,⟨Z2234,Z7259,Z2234,Z2234⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u71 Z748 71),Z4662,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1704 65),Z5755,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2406,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3427,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z823 1),Z4722,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1752 100),Z5797,(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u127 Z2444 127)⟩,⟨⟨(R u7 Z308 7),Z3644,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1046,Z5263,Z1046,Z1046⟩,⟨Z1963,Z6146,Z1963,Z1963⟩,(R Z2612 u116 116)⟩,⟨⟨Z472,Z3837,Z472,Z472⟩,⟨(R u84 Z1215 84),Z5393,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u121 Z2115 121),Z6898,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u127 (R u119 Z2868 119) 127)⟩,⟨⟨(R Z646 u69 69),Z4329,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5503,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u100 (R u76 Z2277 76) 100),Z7508,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,(R u28 Z3091 28)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3471,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z882,Z4963,Z882,Z882⟩,⟨(R u100 Z1794 100),Z5830,(R u100 Z1794 100),(R u100 Z1794 100)⟩,Z2488⟩,⟨⟨(R u71 Z331 71),Z3706,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1075 u69 69),Z5301,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u7 Z1992 7),Z6506,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u119 Z2657 119)⟩,⟨⟨(R Z515 u12 12),Z3877,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u121 Z1270 121),Z5413,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2162 u46 46),Z6986,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u57 Z2935 57)⟩,⟨⟨Z683,Z4543,Z683,Z683⟩,⟨(R Z1579 u63 63),Z5564,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2321 u61 61),Z7667,(R Z2321 u61 61),(R Z2321 u61 61)⟩,(R u127 Z3243 127)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3527,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z906 84),Z5027,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1871,Z5860,Z1871,Z1871⟩,(R u57 Z2512 57)⟩,⟨⟨(R u71 Z369 71),Z3750,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1118,Z5333,Z1118,Z1118⟩,⟨Z2050,(R Z6716 u68 68),Z2050,Z2050⟩,(R (R (R Z2743 u54 54) u55 55) u61 61)⟩,⟨⟨(R u76 Z579 76),Z4211,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5464,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2207,Z7112,Z2207,Z2207⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z719 7),Z4614,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),Z5720,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u126 Z2384 126),Z3317⟩⟩,⟨⟨⟨Z287,Z3591,Z287,Z287⟩,⟨(R u84 Z950 84),Z5202,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1923 u69 69),Z6034,(R Z1923 u69 69),(R Z1923 u69 69)⟩,Z2560⟩,⟨⟨(R u65 Z428 65),Z3789,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1163 71),Z5375,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2072,(R Z6870 u68 68),Z2072,Z2072⟩,(R u126 Z2815 126)⟩,⟨⟨Z618,Z4279,Z618,Z618⟩,⟨Z1387,Z5483,Z1387,Z1387⟩,⟨Z2238,Z7326,Z2238,Z2238⟩,(R u57 Z3022 57)⟩,⟨⟨Z758,Z4675,Z758,Z758⟩,⟨Z1720,Z5766,Z1720,Z1720⟩,Z2423,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3382,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z788,Z4686,Z788,Z788⟩,⟨(R Z1735 u36 36),Z5772,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2429⟩,⟨⟨Z292,Z3610,Z292,Z292⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),Z5211,(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨Z1937,Z6078,Z1937,Z1937⟩,(R Z2582 u54 54)⟩,⟨⟨Z447,Z3803,Z447,Z447⟩,⟨(R u71 Z1172 71),Z5380,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2080,Z6886,Z2080,Z2080⟩,(R u127 (R u119 Z2853 119) 127)⟩,⟨⟨Z625,Z4287,Z625,Z625⟩,⟨(R Z1392 u92 92),Z5489,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2243,Z7383,Z2243,Z2243⟩,(R u121 Z3046 121)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3445,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z845 65),Z4941,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1757,Z5804,Z1757,Z1757⟩,Z2461⟩,⟨⟨(R u7 Z315 7),Z3661,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1053,Z5270,Z1053,Z1053⟩,⟨Z1971,Z6305,Z1971,Z1971⟩,Z2623⟩,⟨⟨(R u76 Z479 76),Z3859,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1232 u96 96),Z5399,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u121 Z2125 121),Z6924,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R (R Z2899 u54 54) u55 55) u64 64)⟩,⟨⟨Z652,Z4350,Z652,Z652⟩,⟨Z1487,Z5540,Z1487,Z1487⟩,⟨(R u100 Z2285 100),Z7599,(R u100 Z2285 100),(R u100 Z2285 100)⟩,(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3498,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z891 84),Z4976,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1817,Z5840,Z1817,Z1817⟩,Z2497⟩,⟨⟨(R u7 Z336 7),Z3713,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1088,Z5316,Z1088,Z1088⟩,⟨(R u119 (R u71 Z2013 71) 119),Z6634,(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,Z2668⟩,⟨⟨(R u76 Z522 76),Z4058,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u121 Z1279 121),Z5425,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2185,Z7016,Z2185,Z2185⟩,(R u57 Z2945 57)⟩,⟨⟨(R Z699 u94 94),Z4571,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u127 Z1595 127),Z5572,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2334,Z7782,Z2334,Z2334⟩,(R u127 (R u119 Z3254 119) 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3545,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z915,Z5045,Z915,Z915⟩,⟨Z1897,(R Z5958 u68 68),Z1897,Z1897⟩,(R u57 Z2525 57)⟩,⟨⟨(R u1 Z392 1),Z3760,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1127 u94 94),Z5338,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u100 Z2057 100),(R Z6758 u68 68),(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R u119 Z2758 119)⟩,⟨⟨(R (R u76 (R Z596 u68 68) 76) u92 92),Z4235,(R (R u76 (R Z596 u68 68) 76) u92 92),(R (R u76 (R Z596 u68 68) 76) u92 92)⟩,⟨(R u28 Z1348 28),Z5469,(R u28 Z1348 28),(R u28 Z1348 28)⟩,⟨Z2220,Z7209,Z2220,Z2220⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u71 Z733 71),Z4639,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1692 65),Z5740,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u126 Z2393 126),Z3323⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3388,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z799,Z4699,Z799,Z799⟩,⟨(R u100 Z1741 100),Z5779,(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R u127 Z2435 127)⟩,⟨⟨(R Z296 u69 69),Z3616,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R (R u84 (R Z1022 u68 68) 84) u92 92) u116 116),Z5216,(R (R (R u84 (R Z1022 u68 68) 84) u92 92) u116 116),(R (R (R u84 (R Z1022 u68 68) 84) u92 92) u116 116)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6094 u116 116),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z2593⟩,⟨⟨Z460,Z3809,Z460,Z460⟩,⟨(R u32 Z1184 32),Z5385,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u57 Z2091 57),Z6890,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u119 Z2857 119)⟩,⟨⟨Z631,Z4295,Z631,Z631⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5494,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z2269,Z7455,Z2269,Z2269⟩,(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3451,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z853 65),Z4947,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1787 u36 36),Z5812,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R (R Z2477 u46 46) u64 64)⟩,⟨⟨(R u71 Z320 71),Z3672,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1060,Z5278,Z1060,Z1060⟩,⟨Z1975,Z6334,Z1975,Z1975⟩,(R Z2635 u55 55)⟩,⟨⟨Z483,Z3863,Z483,Z483⟩,⟨(R u57 Z1245 57),Z5404,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2136,Z6940,Z2136,Z2136⟩,(R u119 Z2908 119)⟩,⟨⟨Z663,Z4362,Z663,Z663⟩,⟨(R (R Z1497 u94 94) u125 125),Z5547,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2295,Z7619,Z2295,Z2295⟩,(R u126 Z3201 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3505,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z897,Z5015,Z897,Z897⟩,⟨(R u100 Z1855 100),Z5845,(R u100 Z1855 100),(R u100 Z1855 100)⟩,Z2502⟩,⟨⟨(R u7 Z341 7),Z3719,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5320,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2021 71),(R Z6666 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R Z2690 u20 20) u36 36)⟩,⟨⟨(R u76 Z529 76),Z4098,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u28 Z1291 28),Z5454,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2189,Z7047,Z2189,Z2189⟩,(R u121 Z2949 121)⟩,⟨⟨(R Z704 u94 94),Z4581,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5579,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R Z2344 u125 125),Z7837,(R Z2344 u125 125),(R Z2344 u125 125)⟩,(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨⟨Z247,Z3566,Z247,Z247⟩,⟨(R Z940 u20 20),Z5052,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1905,(R Z6006 u68 68),Z1905,Z1905⟩,(R u121 Z2542 121)⟩,⟨⟨(R u1 Z405 1),Z3776,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u7 Z1135 7),Z5367,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2062 100),(R Z6797 u68 68),(R u100 Z2062 100),(R u100 Z2062 100)⟩,(R u126 Z2800 126)⟩,⟨⟨Z602,Z4254,Z602,Z602⟩,⟨Z1359,Z5474,Z1359,Z1359⟩,⟨Z2230,Z7223,Z2230,Z2230⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z742 71),Z4654,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1700 65),Z5745,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2402,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3417,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z814 1),Z4711,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1749 100),Z5786,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2440⟩,⟨⟨(R u7 Z304 7),Z3632,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1030,Z5220,Z1030,Z1030⟩,⟨Z1954,Z6134,Z1954,Z1954⟩,(R Z2608 u116 116)⟩,⟨⟨(R u76 Z467 76),Z3830,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1205 u20 20),Z5390,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u57 Z2100 57),Z6895,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u127 (R u119 Z2862 119) 127)⟩,⟨⟨Z638,Z4305,Z638,Z638⟩,⟨Z1458,Z5499,Z1458,Z1458⟩,⟨(R u100 Z2273 100),Z7479,(R u100 Z2273 100),(R u100 Z2273 100)⟩,(R u121 Z3060 121)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3456,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z864,Z4960,Z864,Z864⟩,⟨Z1791,Z5825,Z1791,Z1791⟩,Z2484⟩,⟨⟨(R u71 Z328 71),Z3679,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1072 u69 69),Z5293,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u7 Z1984 7),Z6426,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u119 Z2652 119)⟩,⟨⟨Z491,Z3874,Z491,Z491⟩,⟨Z1256,Z5409,Z1256,Z1256⟩,⟨(R Z2157 u46 46),Z6965,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z2924⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4531,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u32 Z1554 32),Z5555,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7639,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,(R u126 Z3207 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3521,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z903 84),Z5022,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R u100 (R Z1868 u68 68) 100) u116 116),Z5854,(R (R u100 (R Z1868 u68 68) 100) u116 116),(R (R u100 (R Z1868 u68 68) 100) u116 116)⟩,Z2506⟩,⟨⟨(R u71 Z363 71),Z3737,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1109,Z5324,Z1109,Z1109⟩,⟨Z2032,(R Z6694 u116 116),Z2032,Z2032⟩,Z2738⟩,⟨⟨Z545,Z4114,Z545,Z545⟩,⟨(R (R Z1336 u92 92) u94 94),Z5459,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2198,Z7079,Z2198,Z2198⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z713 7),Z4603,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5710,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,(R u126 Z2377 126),(R u126 Z3301 126)⟩⟩,⟨⟨⟨Z270,Z3581,Z270,Z270⟩,⟨(R u84 Z945 84),Z5198,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1920 u69 69),(R (R Z6022 u68 68) u116 116),(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R u121 Z2550 121)⟩,⟨⟨(R u65 Z422 65),Z3783,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1146 7),Z5371,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z2069 100),(R Z6850 u68 68),(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u126 Z2809 126)⟩,⟨⟨Z609,Z4274,Z609,Z609⟩,⟨Z1384,Z5478,Z1384,Z1384⟩,⟨Z2235,Z7278,Z2235,Z2235⟩,Z3018⟩,⟨⟨(R u71 Z749 71),Z4665,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1706,Z5756,Z1706,Z1706⟩,Z2408,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3428,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z825 1),Z4931,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1753 100),Z5799,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u127 Z2446 127)⟩,⟨⟨(R u7 Z309 7),Z3645,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1047,Z5264,Z1047,Z1047⟩,⟨Z1965,Z6150,Z1965,Z1965⟩,Z2613⟩,⟨⟨Z473,Z3839,Z473,Z473⟩,⟨(R u84 Z1220 84),Z5394,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2117 121),(R Z6899 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u127 (R u119 Z2869 119) 127)⟩,⟨⟨(R Z647 u69 69),Z4330,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5504,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u100 Z2279 100),Z7518,(R u100 Z2279 100),(R u100 Z2279 100)⟩,(R Z3092 u64 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3472,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z883,Z4964,Z883,Z883⟩,⟨(R u100 Z1796 100),Z5833,(R u100 Z1796 100),(R u100 Z1796 100)⟩,Z2489⟩,⟨⟨(R u71 Z332 71),Z3707,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1076,Z5305,Z1076,Z1076⟩,⟨(R u7 Z1995 7),Z6510,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u119 Z2658 119)⟩,⟨⟨(R Z517 u12 12),Z3878,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u121 Z1271 121),Z5415,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2171,Z6988,Z2171,Z2171⟩,(R u57 Z2936 57)⟩,⟨⟨Z689,Z4554,Z689,Z689⟩,⟨Z1590,Z5566,Z1590,Z1590⟩,⟨Z2325,Z7673,Z2325,Z2325⟩,(R u127 Z3244 127)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3530,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z907,Z5040,Z907,Z907⟩,⟨Z1879,Z5863,Z1879,Z1879⟩,(R u57 Z2518 57)⟩,⟨⟨(R u71 Z370 71),Z3754,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1121,Z5334,Z1121,Z1121⟩,⟨(R Z2052 u36 36),(R Z6722 u68 68),(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨(R u76 Z585 76),Z4215,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1341,Z5465,Z1341,Z1341⟩,⟨Z2210,Z7139,Z2210,Z2210⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z720 7),Z4615,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1668 1),Z5723,(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u126 Z2386 126),Z3318⟩⟩,⟨⟨⟨Z288,Z3594,Z288,Z288⟩,⟨(R u84 Z952 84),Z5203,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1924,Z6041,Z1924,Z1924⟩,Z2563⟩,⟨⟨(R u65 Z430 65),Z3793,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u119 (R u71 Z1165 71) 119),Z5376,(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨(R u100 Z2073 100),(R Z6871 u68 68),(R u100 Z2073 100),(R u100 Z2073 100)⟩,(R u126 Z2816 126)⟩,⟨⟨Z620,Z4282,Z620,Z620⟩,⟨(R Z1388 u92 92),Z5484,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2239,Z7336,Z2239,Z2239⟩,(R u57 Z3032 57)⟩,⟨⟨(R u32 Z772 32),Z4679,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1729,Z5768,Z1729,Z1729⟩,(R Z2425 u63 63),Z3372⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39357 ok39357)
