import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s25259 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 117656804655190) (lf 155653) (lf 155653)) (node (lf 95119232770189) (lf 8412634126500250615852) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750363153) (lf 7969741112153366380552) (lf 53331750363153) (lf 53331750363153)) (lf 1693419988264353848)) (node (node (lf 1663115) (lf 6443040792) (lf 1663115) (lf 1663115)) (node (lf 9076626847213796245654) (lf 8633941017687197483062) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348809) (lf 7969885229540465754124) (lf 53332287348809) (lf 53332287348809)) (lf 3326241)) (node (node (lf 1677910025) (lf 8633995046589074866204) (lf 1677910025) (lf 1677910025)) (node (lf 13356277955) (lf 1117009263874179144) (lf 13356277955) (lf 13356277955)) (node (lf 6510288977) (lf 7453376406470775062560) (lf 6510288977) (lf 6510288977)) (lf 3178841)) (node (node (lf 1319068) (lf 119859653066816) (lf 1319068) (lf 1319068)) (node (lf 99740291179273090748661770) (lf 1103490769752735756) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1941733) (lf 7969885253729721565240) (lf 1941733) (lf 1941733)) (lf 10470121500))) (node (node (node (lf 1204363) (lf 1117021359777448042) (lf 1204363) (lf 1204363)) (node (lf 16040452267) (lf 9150638997438796218412) (lf 16040452267) (lf 16040452267)) (node (lf 14295916739) (lf 7305793433487435923464) (lf 14295916739) (lf 14295916739)) (lf 991329)) (node (node (lf 9961593097067841011718) (lf 1053967664244621336) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 136352328261814) (lf 1053942375477149750) (lf 136352328261814) (lf 136352328261814)) (node (lf 103971162662587912732344344) (lf 7305658333195195957270) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3211569)) (node (node (lf 48930482233353) (lf 1116978477548699676) (lf 48930482233353) (lf 48930482233353)) (node (lf 55531042054213) (lf 981896875395989580) (lf 55531042054213) (lf 55531042054213)) (node (lf 15772442819) (lf 8781478931584518651940) (lf 15772442819) (lf 15772442819)) (lf 3539301)) (node (node (lf 15235113123) (lf 13690994764) (lf 15235113123) (lf 15235113123)) (node (lf 44535388872717) (lf 1103490772705525816) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943823) (lf 8781623065464292442182) (lf 16040943823) (lf 16040943823)) (lf 13691314252))) (node (node (node (lf 9463472261) (lf 13690830872) (lf 9463472261) (lf 9463472261)) (node (lf 3959857203) (lf 1053947873035026484) (lf 3959857203) (lf 3959857203)) (node (lf 1098997070630109380) (lf 7305586270103599759372) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3326217)) (node (node (lf 5436219409) (lf 7084324429206577840156) (lf 5436219409) (lf 5436219409)) (node (lf 104466155389082) (lf 7896125303430559924288) (lf 104466155389082) (lf 104466155389082)) (node (lf 1558295504352788506) (lf 7674737329858134196246) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3457347)) (node (node (lf 1946378253) (lf 12214255668) (lf 1946378253) (lf 1946378253)) (node (lf 1026937276495052932) (lf 9150611997831264501844) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 61029808365639) (lf 7453313359374526644262) (lf 61029808365639) (lf 61029808365639)) (lf 3252619)) (node (node (lf 1035923583015338118) (lf 126458467762266) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121509793800333) (lf 5682272789415183171592) (lf 121509793800333) (lf 121509793800333)) (lf 1666396739890462770) (lf 136347495333895))) (node (node (node (lf 40133852274697) (lf 126450682724376) (lf 40133852274697) (lf 40133852274697)) (node (lf 34638307581975) (lf 119853210615860) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441649815) (lf 6789167508031340363788) (lf 119311441649815) (lf 119311441649815)) (lf 3162391)) (node (node (lf 5704687641) (lf 7527091322972686172188) (lf 5704687641) (lf 5704687641)) (node (lf 35737953509409) (lf 981890278326222912) (lf 35737953509409) (lf 35737953509409)) (node (lf 14832853149) (lf 7969732118148251156512) (lf 14832853149) (lf 14832853149)) (lf 3342667)) (node (node (lf 2080595991) (lf 117659958689846) (lf 2080595991) (lf 2080595991)) (node (lf 48933166964805) (lf 9150639022727563657306) (lf 48933166964805) (lf 48933166964805)) (node (lf 61030076604459) (lf 7674737340853250474026) (lf 61030076604459) (lf 61030076604459)) (lf 85763786211335)) (node (node (lf 102816082649251) (lf 819749696624312364) (lf 102816082649251) (lf 102816082649251)) (node (lf 6375989319) (lf 7305604282303086018568) (lf 6375989319) (lf 6375989319)) (lf 8121147495) (lf 1026926277217255488)))) (node (node (node (node (lf 286739) (lf 1117012563684425818) (lf 286739) (lf 286739)) (node (lf 130303739076749) (lf 8043735273822407524396) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396644407632502259728) (lf 7231916385199915925512) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 2007261)) (node (node (lf 81000833945388945089052676) (lf 954875276826345496) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 35737953558581) (lf 918834385984782390) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106505241) (lf 6051252714582900473878) (lf 48934106505241) (lf 48934106505241)) (lf 3260711)) (node (node (lf 31338296188951) (lf 954848889352650780) (lf 31338296188951) (lf 31338296188951)) (node (lf 13624729795) (lf 119853210615880) (lf 13624729795) (lf 13624729795)) (node (lf 6913040483) (lf 8191327234213792120864) (lf 6913040483) (lf 6913040483)) (lf 3440987)) (node (node (lf 1335331) (lf 128655746220096) (lf 1335331) (lf 1335331)) (node (lf 120410282221763) (lf 1103490770423824406) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906676909) (lf 8191327247407931654200) (lf 15906676909) (lf 15906676909)) (lf 1116978478823964700))) (node (node (node (lf 1597587) (lf 864776894657298456) (lf 1597587) (lf 1597587)) (node (lf 1450033) (lf 1116992771199516724) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 8191237149027105013768) (lf 14430134419) (lf 14430134419)) (lf 3195139)) (node (node (lf 1695879) (lf 10469408796) (lf 1695879) (lf 1695879)) (node (lf 16644571321) (lf 7896071256936496496698) (lf 16644571321) (lf 16644571321)) (node (lf 136354006221012) (lf 7674638250666331865110) (lf 136354006221012) (lf 136354006221012)) (lf 3424565)) (node (node (lf 85231410240267290920763402) (lf 9150638988642703196188) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 97926681079912863791333380) (lf 1053954470105055308) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 195719848542276) (lf 7674728330355460833316) (lf 195719848542276) (lf 195719848542276)) (lf 3441003)) (node (node (lf 10773348923200854310916) (lf 14227865684) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 114912724082885) (lf 1103500669115629636) (lf 114912724082885) (lf 114912724082885)) (lf 16040960177) (lf 14630838362))) (node (node (node (lf 13221601413) (lf 786456) (lf 13221601413) (lf 13221601413)) (node (lf 12282388643) (lf 6443040820) (lf 12282388643) (lf 12282388643)) (node (lf 52232775721031) (lf 6789095450437302304780) (lf 52232775721031) (lf 52232775721031)) (lf 3293453)) (node (node (lf 417811) (lf 774704904257503260) (lf 417811) (lf 417811)) (node (lf 106115691405495) (lf 9150503900445091135552) (lf 106115691405495) (lf 106115691405495)) (node (lf 121510733439179) (lf 7969930271034297679894) (lf 121510733439179) (lf 121510733439179)) (lf 3342661)) (node (node (lf 121506840682651) (lf 14227767348) (lf 121506840682651) (lf 121506840682651)) (node (lf 56630687899719) (lf 981902372954128470) (lf 56630687899719) (lf 56630687899719)) (node (lf 13208400238163494748198) (lf 8781478932684030279718) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3473785)) (node (node (lf 1400875) (lf 15704342624) (lf 1400875) (lf 1400875)) (node (lf 8707800064226900869260) (lf 6493929528659879837704) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2007219) (lf 100064618414134))) (node (node (node (lf 9740205143286557491204) (lf 1116992771199516696) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 105015777091763) (lf 128649974775860) (lf 105015777091763) (lf 105015777091763)) (node (lf 135804116066455) (lf 6789194529629104635916) (lf 135804116066455) (lf 135804116066455)) (lf 3293463)) (node (node (lf 10182981059645284696068) (lf 7822257242551085383708) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 106115691323553) (lf 1026926274868412480) (lf 106115691323553) (lf 106115691323553)) (node (lf 995415378645057692) (lf 7305676353091263610912) (lf 995415378645057692) (lf 995415378645057692)) (lf 3178833)) (node (node (lf 6375596055) (lf 126456051843126) (lf 6375596055) (lf 6375596055)) (node (lf 48933166964745) (lf 1053968763756265568) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407411962059) (lf 7305793455477668479024) (lf 131407411962059) (lf 131407411962059)) (lf 9060286488)) (node (node (lf 8633913991695816810634) (lf 7527136367765052981292) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14027448519) (lf 7305631303900850290696) (lf 14027448519) (lf 14027448519)) (lf 7986798647) (lf 112159514787912)))) (node (node (node (node (lf 1106053) (lf 128651921014880) (lf 1106053) (lf 1106053)) (node (lf 1062944631225090188) (lf 8634031084182186917932) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5839167571) (lf 7231952413996934955016) (lf 5839167571) (lf 5839167571)) (lf 16577847487)) (node (node (lf 774704907278172292) (lf 1026937269984591896) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 66524816023607) (lf 9150539923744552026166) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332287332377) (lf 7674566193072293806102) (lf 53332287332377) (lf 53332287332377)) (lf 3244331)) (node (node (lf 48932092846103) (lf 8043744272225569259548) (lf 48932092846103) (lf 48932092846103)) (node (lf 15235375299) (lf 136347495694408) (lf 15235375299) (lf 15235375299)) (node (lf 7181459523) (lf 7969759141945038684196) (lf 7181459523) (lf 7181459523)) (lf 3318163)) (node (node (lf 6644097059) (lf 14362001480) (lf 6644097059) (lf 6644097059)) (node (lf 8634004080183119200394) (lf 1103483074781839396) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943847) (lf 7969885257028256448574) (lf 16040943847) (lf 16040943847)) (lf 425995))) (node (node (node (lf 73733) (lf 1035913683047514136) (lf 73733) (lf 73733)) (node (lf 167130062790672) (lf 105557948629044) (lf 167130062790672) (lf 167130062790672)) (node (lf 1744981) (lf 7969885227341442498568) (lf 1744981) (lf 1744981)) (lf 3318163)) (node (node (lf 2214731789) (lf 116558702215196) (lf 2214731789) (lf 2214731789)) (node (lf 1414164371814629402) (lf 9150503897146556252218) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 16644776150) (lf 7674674279463350894614) (lf 16644776150) (lf 16644776150)) (lf 3522871)) (node (node (lf 120409073885339) (lf 11543314476) (lf 120409073885339) (lf 120409073885339)) (node (lf 125908377182403) (lf 9150548947436481200212) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789637) (lf 7969903257133114802212) (lf 15369789637) (lf 15369789637)) (lf 3309935)) (node (node (lf 125355869642914) (lf 136353669906516) (lf 125355869642914) (lf 125355869642914)) (node (lf 130305886871749) (lf 1103512763877933126) (lf 130305886871749) (lf 130305886871749)) (lf 1941713) (lf 15301959780))) (node (node (node (lf 73735) (lf 16643981336) (lf 73735) (lf 73735)) (node (lf 837769598262853778) (lf 1117004865827602484) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 103367511432038939215151174) (lf 6789122472035066576908) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3244303)) (node (node (lf 12013723795) (lf 954848888547082268) (lf 12013723795) (lf 12013723795)) (node (lf 12953575599) (lf 8412670166292385923136) (lf 12953575599) (lf 12953575599)) (node (lf 122610245001371) (lf 7674566195271317061658) (lf 122610245001371) (lf 122610245001371)) (lf 3260743)) (node (node (lf 120957017759898) (lf 15301640244) (lf 120957017759898) (lf 120957017759898)) (node (lf 118211393151171) (lf 1117010363385905238) (lf 118211393151171) (lf 118211393151171)) (node (lf 16040911015) (lf 7969876236634862157862) (lf 16040911015) (lf 16040911015)) (lf 3416479)) (node (node (lf 10994736881380184383498) (lf 136355146301546) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1695823) (lf 7305586267904576503816) (lf 1695823) (lf 1695823)) (lf 1859795) (lf 1116992772206690358))) (node (node (node (lf 1122438) (lf 981890277923356696) (lf 1122438) (lf 1122438)) (node (lf 105015777091735) (lf 1053968763756265524) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076770979996205891734) (lf 7305739392490930634764) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3244315)) (node (node (lf 84023517438318590189256710) (lf 7527136358968959959068) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106115624206496) (lf 8486529200181396406336) (lf 106115624206496) (lf 106115624206496)) (node (lf 105784551419033653416149022) (lf 7453313356075991760928) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3391829)) (node (node (lf 35736342732825) (lf 12482838586) (lf 35736342732825) (lf 35736342732825)) (node (lf 48933703852041) (lf 9150639028225121796196) (lf 48933703852041) (lf 48933703852041)) (node (lf 1071986469458690218) (lf 7969885249331675054128) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 117656804573208)) (node (node (lf 26941055131685) (lf 8412580083304722071596) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972619) (lf 7231862342004387381256) (lf 14966972619) (lf 14966972619)) (lf 16712130743) (lf 9328918600)))) (node (node (node (node (lf 1597573) (lf 1117018060974129252) (lf 1597573) (lf 1597573)) (node (lf 12819243183) (lf 981879283209945132) (lf 12819243183) (lf 12819243183)) (node (lf 5839151171) (lf 7969822176946659196936) (lf 5839151171) (lf 5839151171)) (lf 16510730430)) (node (node (lf 7527046286980775231620) (lf 1117010363385823256) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 66524279119897) (lf 981884780768084022) (lf 66524279119897) (lf 66524279119897)) (node (lf 66526963769417) (lf 7305649325995941199894) (lf 66526963769417) (lf 66526963769417)) (lf 3440941)) (node (node (lf 3825410057) (lf 9150566931048665137180) (lf 3825410057) (lf 3825410057)) (node (lf 46734143692867) (lf 954875277631717452) (lf 46734143692867) (lf 46734143692867)) (node (lf 15369789603) (lf 7305739405685070168100) (lf 15369789603) (lf 15369789603)) (lf 3391845)) (node (node (lf 11476983971) (lf 15704342600) (lf 11476983971) (lf 11476983971)) (node (lf 1679437) (lf 1103483074916057126) (lf 1679437) (lf 1679437)) (node (lf 1958119) (lf 7969930296323065118788) (lf 1958119) (lf 1958119)) (lf 12483354682))) (node (node (node (lf 2483134469) (lf 12214255640) (lf 2483134469) (lf 2483134469)) (node (lf 12953460909) (lf 981890277923356724) (lf 12953460909) (lf 12953460909)) (node (lf 119311307530437) (lf 7969930263337716285448) (lf 119311307530437) (lf 119311307530437)) (lf 3211529)) (node (node (lf 3288473609) (lf 125354795368476) (lf 3288473609) (lf 3288473609)) (node (lf 105015911211163) (lf 105559559307328) (lf 105015911211163) (lf 105015911211163)) (node (lf 50033349713947) (lf 7453367393773962166294) (lf 50033349713947) (lf 50033349713947)) (lf 3506491)) (node (node (lf 981886983751221386) (lf 11543511084) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 125908377182341) (lf 1035944469373648980) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906676901) (lf 6789194543922755797030) (lf 15906676901) (lf 15906676901)) (lf 3424627)) (node (node (lf 125355869642884) (lf 128657222615126) (lf 125355869642884) (lf 125355869642884)) (node (lf 121510062301381) (lf 5903588682303826657288) (lf 121510062301381) (lf 121510062301381)) (lf 974899) (lf 1116987274916986924))) (node (node (node (lf 1122439) (lf 94564442800152) (lf 1122439) (lf 1122439)) (node (lf 34638441930791) (lf 1035944469373550644) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311441748119) (lf 6789140486433576091660) (lf 119311441748119) (lf 119311441748119)) (lf 3195157)) (node (node (lf 3556974611) (lf 1035913683047710748) (lf 3556974611) (lf 3556974611)) (node (lf 12819292335) (lf 963875879816708160) (lf 12819292335) (lf 12819292335)) (node (lf 990912328639266970) (lf 7305793443383040573466) (lf 990912328639266970) (lf 990912328639266970)) (lf 3162443)) (node (node (lf 2214846491) (lf 102266795671606) (lf 2214846491) (lf 2214846491)) (node (lf 1035945575395639430) (lf 1053962166686449754) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2040039) (lf 7969786166841337839658) (lf 2040039) (lf 2040039)) (lf 1105931)) (node (node (lf 129204361732267) (lf 94564442865708) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449747535) (lf 8191029983444245594120) (lf 7449747535) (lf 7449747535)) (lf 2040053) (lf 105562176553024))) (node (node (node (lf 614411) (lf 1116998268757737496) (lf 614411) (lf 614411)) (node (lf 135802505322647) (lf 7822284278442500816950) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332287348821) (lf 8191183108030599725068) (lf 53332287348821) (lf 53332287348821)) (lf 3178785)) (node (node (lf 117657878806662) (lf 8633941003393546321948) (lf 117657878806662) (lf 117657878806662)) (node (lf 5033730115) (lf 9150639008433912496192) (lf 5033730115) (lf 5033730115)) (node (lf 122610177982670) (lf 7305766425083811184672) (lf 122610177982670) (lf 122610177982670)) (lf 3359063)) (node (node (lf 87045020344130017658339344) (lf 12885491776) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 58829174317131) (lf 1103489669972656136) (lf 58829174317131) (lf 58829174317131)) (node (lf 1941739) (lf 7674728341350577111096) (lf 1941739) (lf 1941739)) (lf 136348502523928)) (node (node (lf 1351106279510458404) (lf 1116987273641525292) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16040845519) (lf 6789149491433807593480) (lf 16040845519) (lf 16040845519)) (lf 16577781975) (lf 116557293027412))))) (node (node (node (node (node (lf 286725) (lf 119855827910746) (lf 286725) (lf 286725)) (node (lf 130303739125901) (lf 8633995055385167888428) (lf 130303739125901) (lf 130303739125901)) (node (lf 101553310987325458780586000) (lf 7231889363602151653384) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 16711884985)) (node (node (lf 1155085) (lf 125351037042712) (lf 1155085) (lf 1155085)) (node (lf 9076653869361651826838) (lf 9150449851752004452406) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769431) (lf 7231817313704694988822) (lf 66526963769431) (lf 66526963769431)) (lf 3195173)) (node (node (lf 3825410071) (lf 9150503880653881835548) (lf 3825410071) (lf 3825410071)) (node (lf 13624713411) (lf 117654187327560) (lf 13624713411) (lf 13624713411)) (node (lf 53332287299617) (lf 7674737335355692335136) (lf 53332287299617) (lf 53332287299617)) (lf 3227993)) (node (node (lf 12886220956) (lf 12885688384) (lf 12886220956) (lf 12886220956)) (node (lf 99740291233317385788735498) (lf 1103500665357533196) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1941709) (lf 8191246182614638837816) (lf 1941709) (lf 1941709)) (lf 864776899422322716))) (node (node (node (lf 1335435) (lf 10469212184) (lf 1335435) (lf 1335435)) (node (lf 12819226791) (lf 864791188308672564) (lf 12819226791) (lf 12819226791)) (node (lf 14295916691) (lf 7453367386077380771848) (lf 14295916691) (lf 14295916691)) (lf 991297)) (node (node (lf 1433739) (lf 1117018059967332376) (lf 1433739) (lf 1433739)) (node (lf 136352328261814) (lf 1116992771199860790) (lf 136352328261814) (lf 136352328261814)) (node (lf 103972048106303450790821912) (lf 7674593214670058078230) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3309873)) (node (node (lf 1269787) (lf 8634103132980131954716) (lf 1269787) (lf 1269787)) (node (lf 55531042086981) (lf 9150566957436944203852) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772442787) (lf 7305766427282834440228) (lf 15772442787) (lf 15772442787)) (lf 3359079)) (node (node (lf 8338730055520019054755) (lf 125358016593996) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1495239061920104516) (lf 1103500668310323256) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 16040943791) (lf 14228185172))) (node (node (node (lf 11074084997) (lf 14227767320) (lf 11074084997) (lf 11074084997)) (node (lf 3959873587) (lf 1116998268757737524) (lf 3959873587) (lf 3959873587)) (node (lf 1098999269653364932) (lf 7674521151578461880332) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3178765)) (node (node (lf 1204243) (lf 774704902646890524) (lf 1204243) (lf 1204243)) (node (lf 102816283967642) (lf 8043699256020504772672) (lf 102816283967642) (lf 102816283967642)) (node (lf 122610379350227) (lf 7969885235038023893014) (lf 122610379350227) (lf 122610379350227)) (lf 3178821)) (node (node (lf 2214830093) (lf 12885426228) (lf 2214830093) (lf 2214830093)) (node (lf 1026937276964839556) (lf 8634112170965712289876) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 56631493189671) (lf 7674674288259443916838) (lf 56631493189671) (lf 56631493189671)) (lf 3375481)) (node (node (lf 1035927981061849222) (lf 136354072559706) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130305886822541) (lf 5903633718300100444168) (lf 130305886822541) (lf 130305886822541)) (lf 2023669) (lf 136348502523956))) (node (node (node (lf 9739988966106397196292) (lf 136347495333912) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 65424633159703) (lf 1117012562409111604) (lf 65424633159703) (lf 65424633159703)) (node (lf 122609976631495) (lf 7305676342096147333132) (lf 122609976631495) (lf 122609976631495)) (lf 3211543)) (node (node (lf 5704687645) (lf 819740900531290140) (lf 5704687645) (lf 5704687645)) (node (lf 4362477601) (lf 8412697187890150195264) (lf 4362477601) (lf 4362477601)) (node (lf 14832804045) (lf 6789149504627947126816) (lf 14832804045) (lf 14832804045)) (lf 3440973)) (node (node (lf 4228112411) (lf 119858981978166) (lf 4228112411) (lf 4228112411)) (node (lf 40136939708425) (lf 1035953265466703968) (lf 40136939708425) (lf 40136939708425)) (node (lf 1630363545429098570) (lf 7969885246033140170794) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 85770966892568)) (node (node (lf 129205167055019) (lf 9150404810258172526636) (lf 129205167055019) (lf 129205167055019)) (node (lf 7449731143) (lf 6051252706886319079432) (lf 7449731143) (lf 7449731143)) (lf 8121147479) (lf 1026926277485690944)))) (node (node (node (node (lf 548883) (lf 125353386082400) (lf 548883) (lf 548883)) (node (lf 792728653582860428) (lf 954857685445673004) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027448525) (lf 7305703361494888349704) (lf 14027448525) (lf 14027448525)) (lf 1941725)) (node (node (lf 81000834017446539126980612) (lf 963882476215304216) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 31339772813337) (lf 9150503894947532996662) (lf 31339772813337) (lf 31339772813337)) (node (lf 66526426882073) (lf 6789122477532624715798) (lf 66526426882073) (lf 66526426882073)) (lf 3309863)) (node (node (lf 48930482233367) (lf 8412670146501176623132) (lf 48930482233367) (lf 48930482233367)) (node (lf 14161600707) (lf 1117012562409111624) (lf 14161600707) (lf 14161600707)) (node (lf 7181475939) (lf 6789149506826970382372) (lf 7181475939) (lf 7181475939)) (lf 3473755)) (node (node (lf 2617548835) (lf 136352327729216) (lf 2617548835) (lf 2617548835)) (node (lf 129206375243971) (lf 1103500666028621846) (lf 129206375243971) (lf 129206375243971)) (node (lf 15906480301) (lf 8781623057767711047736) (lf 15906480301) (lf 15906480301)) (lf 11543863340))) (node (node (node (lf 1597603) (lf 954848888546885656) (lf 1597603) (lf 1597603)) (node (lf 1369129474381414416) (lf 864793387331960884) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 14698569923) (lf 8781532959386884407304) (lf 14698569923) (lf 14698569923)) (lf 3227907)) (node (node (lf 1695919) (lf 100066027552796) (lf 1695919) (lf 1695919)) (node (lf 1531963) (lf 8412580091001303466042) (lf 1531963) (lf 1531963)) (node (lf 14564376788) (lf 7969786155846221561878) (lf 14564376788) (lf 14564376788)) (lf 3473717)) (node (node (lf 85232590831888008332066826) (lf 11543150636) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 97926681115943860034904068) (lf 1117004865827766348) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 195719848542244) (lf 7969876235535350530084) (lf 195719848542244) (lf 195719848542244)) (lf 3457387)) (node (node (lf 125905692565667) (lf 125358553464916) (lf 125905692565667) (lf 125905692565667)) (node (lf 121510062301387) (lf 1103492972668338246) (lf 121510062301387) (lf 121510062301387)) (lf 1958097) (lf 1106016))) (node (node (node (lf 13221798021) (lf 15301640216) (lf 13221798021) (lf 13221798021)) (node (lf 12282388627) (lf 136347495497780) (lf 12282388627) (lf 12282388627)) (node (lf 52232775720983) (lf 7305604284502109274124) (lf 52232775720983) (lf 52232775720983)) (lf 3326221)) (node (node (lf 679955) (lf 8633850931400998748188) (lf 679955) (lf 679955)) (node (lf 106115691405487) (lf 7896161332227578953792) (lf 106115691405487) (lf 106115691405487)) (node (lf 121510733373595) (lf 8191327228716233981974) (lf 121510733373595) (lf 121510733373595)) (lf 3162439)) (node (node (lf 121506572230797) (lf 14362001460) (lf 121506572230797) (lf 121506572230797)) (node (lf 98530627489893313900199942) (lf 9150566962934502342742) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15504007367) (lf 7305766428382346068006) (lf 15504007367) (lf 15504007367)) (lf 3506553)) (node (node (lf 58827831877675) (lf 16643981408) (lf 58827831877675) (lf 58827831877675)) (node (lf 8707854109071898132620) (lf 6789077433839769534472) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2023651) (lf 954863185621057590))) (node (node (node (lf 9740205143287027277830) (lf 105557948629016) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 101717107957927) (lf 136347495694388) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061571270) (lf 7305703363693911605260) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3326231)) (node (node (lf 47832447000599) (lf 7896044218846057807900) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115288670369) (lf 1035933474257371200) (lf 106115288670369) (lf 106115288670369)) (node (lf 1826911) (lf 7305703374689027883040) (lf 1826911) (lf 1826911)) (lf 3244369)) (node (node (lf 6375858207) (lf 128655075131446) (lf 6375858207) (lf 6375858207)) (node (lf 48933703852101) (lf 1117019159478976608) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407411962027) (lf 7674728336952530599984) (lf 131407411962027) (lf 131407411962027)) (lf 9328721944)) (node (node (lf 8633913990596238000266) (lf 7822284272944942678060) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14966989007) (lf 7674566185375712411656) (lf 14966989007) (lf 14966989007)) (lf 7986667575) (lf 116557292929096)))) (node (node (node (node (lf 1138821) (lf 128652189450336) (lf 1138821) (lf 1138821)) (node (lf 1062946280693858444) (lf 9150539918246993887276) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6107603027) (lf 7305739390291907379208) (lf 6107603027) (lf 6107603027)) (lf 16577716415)) (node (node (lf 918820095354028164) (lf 1035944469373550616) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 66524279136281) (lf 963870382258569270) (lf 66524279136281) (lf 66524279136281)) (node (lf 66526426865737) (lf 7969714098252183502870) (lf 66526426865737) (lf 66526426865737)) (lf 3309867)) (node (node (lf 2214797321) (lf 9150548916650155622428) (lf 2214797321) (lf 2214797321)) (node (lf 8338874188302428700867) (lf 1117018059967332424) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504023779) (lf 6789194542823244169252) (lf 15504023779) (lf 15504023779)) (lf 3342687)) (node (node (lf 11476967587) (lf 14630469704) (lf 11476967587) (lf 11476967587)) (node (lf 8634058124478226456714) (lf 1103489671851704356) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1958123) (lf 7674737355146901635140) (lf 1958123) (lf 1958123)) (lf 1138740))) (node (node (node (lf 2483101701) (lf 1116978477548142616) (lf 2483101701) (lf 2483101701)) (node (lf 106114751783085) (lf 918839882200645684) (lf 106114751783085) (lf 106114751783085)) (node (lf 5973385299) (lf 8191246156226359771144) (lf 5973385299) (lf 5973385299)) (lf 3547567)) (node (node (lf 3288473613) (lf 117658213859356) (lf 3288473613) (lf 3288473613)) (node (lf 1414162721943142426) (lf 918839882200711232) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 16644776148) (lf 7969822184643240591382) (lf 16644776148) (lf 16644776148)) (lf 3359035)) (node (node (lf 837755303000948874) (lf 116559775957036) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 125908377247941) (lf 981901273442500692) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789605) (lf 7969930278730879074340) (lf 15369789605) (lf 15369789605)) (lf 3482023)) (node (node (lf 1026915284114751620) (lf 119861129461846) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 112713566560397) (lf 1103500669920936016) (lf 112713566560397) (lf 112713566560397)) (lf 1941681) (lf 15436144742))) (node (node (node (lf 188423) (lf 94561490010136) (lf 188423) (lf 188423)) (node (lf 3557187621) (lf 963886874261880884) (lf 3557187621) (lf 3557187621)) (node (lf 103367511432038939215151126) (lf 7305631306099873546252) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3260687)) (node (node (lf 14161207443) (lf 963856087936040988) (lf 14161207443) (lf 14161207443)) (node (lf 105015911309487) (lf 8486457142587358347328) (lf 105015911309487) (lf 105015911309487)) (node (lf 999920078253867210) (lf 7969714100451206758426) (lf 999920078253867210) (lf 999920078253867210)) (lf 3342663)) (node (node (lf 990879889489084556) (lf 15435874356) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 127008023044291) (lf 9150611998930776129622) (lf 127008023044291) (lf 127008023044291)) (node (lf 16577781959) (lf 7674737338654227218470) (lf 16577781959) (lf 16577781959)) (lf 3383707)) (node (node (lf 10994736881380117200906) (lf 864785690750517292) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5436465227) (lf 7453160220494521352200) (lf 5436465227) (lf 5436465227)) (lf 1859763) (lf 918836587893719098))) (node (node (node (lf 106507) (lf 105559559241752) (lf 106507) (lf 106507)) (node (lf 135802102669479) (lf 1117021358502264884) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061472918) (lf 7453313345080875483148) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3277083)) (node (node (lf 84023517546408279781031942) (lf 864776896805077020) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115221553312) (lf 8634103152771341254720) (lf 106115221553312) (lf 106115221553312)) (node (lf 14967070935) (lf 7674674284960909033504) (lf 14967070935) (lf 14967070935)) (lf 3424597)) (node (node (lf 53328528777241) (lf 119859250413626) (lf 53328528777241) (lf 53328528777241)) (node (lf 12101460473106039095364) (lf 1103464381204840456) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1071986469458493610) (lf 7305766438277950718008) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 9060483096)) (node (node (lf 26941055131661) (lf 8633941012189639344172) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714443) (lf 7305649318299359805448) (lf 16040714443) (lf 16040714443)) (lf 2023655) (lf 136348770959432)))) (node (node (node (node (lf 1204359) (lf 1117018061242564708) (lf 1204359) (lf 1204359)) (node (lf 16040468655) (lf 9150566939844758159404) (lf 16040468655) (lf 16040468655)) (node (lf 5839151123) (lf 7231979435594699227144) (lf 5839151123) (lf 5839151123)) (lf 16510599358)) (node (node (lf 253969) (lf 1117012562409111576) (lf 253969) (lf 253969)) (node (lf 66524816023577) (lf 9150566945342316298294) (lf 66524816023577) (lf 66524816023577)) (node (lf 53332287234073) (lf 7674584207470803320854) (lf 53332287234073) (lf 53332287234073)) (lf 3457325)) (node (node (lf 5972893705) (lf 1026906483659112476) (lf 5972893705) (lf 5972893705)) (node (lf 55531042021443) (lf 9150539935839179931724) (lf 55531042021443) (lf 55531042021443)) (node (lf 15772475619) (lf 7453313358275015016484) (lf 15772475619) (lf 15772475619)) (lf 3424613)) (node (node (lf 12013854883) (lf 16643981384) (lf 12013854883) (lf 12013854883)) (node (lf 44535388921925) (lf 1103490771497566246) (lf 44535388921925) (lf 44535388921925)) (node (lf 1958095) (lf 8781623064364780814404) (lf 1958095) (lf 1958095)) (lf 12886007872))) (node (node (node (lf 4630618117) (lf 12482723864) (lf 4630618117) (lf 4630618117)) (node (lf 105564995961004) (lf 105559559241780) (lf 105564995961004) (lf 105564995961004)) (node (lf 121510599237829) (lf 8191327221019652587528) (lf 121510599237829) (lf 121510599237829)) (lf 3227913)) (node (node (lf 5435957257) (lf 128653330300956) (lf 5435957257) (lf 5435957257)) (node (lf 102816351084699) (lf 1026926274868215872) (lf 102816351084699) (lf 102816351084699)) (node (lf 1558297154224275530) (lf 7674728322658879438870) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3309887)) (node (node (lf 1286173) (lf 125355869110316) (lf 1286173) (lf 1286173)) (node (lf 1026937276964839618) (lf 1053958868151566420) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15369543845) (lf 7010591501604692099110) (lf 15369543845) (lf 15369543845)) (lf 3473779)) (node (node (lf 1324087979878400006) (lf 136353804124246) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 114912724033677) (lf 6789032397843495747592) (lf 114912724033677) (lf 114912724033677)) (lf 811091) (lf 105562176487476))) (node (node (node (lf 1237127) (lf 100059182432280) (lf 1237127) (lf 1237127)) (node (lf 34638441930775) (lf 1117009263874179124) (lf 34638441930775) (lf 34638441930775)) (node (lf 122610110881991) (lf 7969732107153134878732) (lf 122610110881991) (lf 122610110881991)) (lf 3227925)) (node (node (lf 3557007385) (lf 1053928081825628188) (lf 3557007385) (lf 3557007385)) (node (lf 864796144299327662) (lf 8412679173491640680512) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 999919527894007962) (lf 7674737332057157451802) (lf 999919527894007962) (lf 999919527894007962)) (lf 3195211)) (node (node (lf 2214846487) (lf 105565330604086) (lf 2214846487) (lf 2214846487)) (node (lf 1035945575865442438) (lf 1117012562409160794) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 2040037) (lf 7969822195638356869162) (lf 2040037) (lf 2040037)) (lf 100064618266635)) (node (node (lf 102815948431523) (lf 1026915279751774252) (lf 102815948431523) (lf 102815948431523)) (node (lf 5302214727) (lf 8781325793804024987656) (lf 5302214727) (lf 5302214727)) (lf 2007269) (lf 954868683179196480))) (node (node (node (lf 1155211) (lf 112155286896664) (lf 1155211) (lf 1155211)) (node (lf 7010591510958326464662) (lf 8043645207327418089526) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106603593) (lf 7305766414088694906892) (lf 48934106603593) (lf 48934106603593)) (lf 3211553)) (node (node (lf 963870385950048390) (lf 9150449837458353291292) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 5033746499) (lf 112156629106760) (lf 5033746499) (lf 5033746499)) (node (lf 53332690018385) (lf 7305793446681575456800) (lf 53332690018385) (lf 53332690018385)) (lf 3424599)) (node (node (lf 87046200935750735069642768) (lf 112163071557696) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 58829979623499) (lf 1103490769484300296) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906726117) (lf 7969876246530466807864) (lf 15906726117) (lf 15906726117)) (lf 10469212167)) (node (node (lf 1351104630041640972) (lf 7822338316140471222316) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1712209) (lf 7231871349203642138632) (lf 1712209) (lf 1712209)) (lf 16577781943) (lf 116557561462868))))) (node (node (node (node (node (lf 548869) (lf 119856096346202) (lf 548869) (lf 548869)) (node (lf 97318390243469) (lf 9150503889449974857772) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396576851988690042896) (lf 7305676339897124077576) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 1121531563521802424)) (node (node (lf 42334217805837) (lf 128649974579224) (lf 42334217805837) (lf 42334217805837)) (node (lf 9076653868811560468630) (lf 100062001168438) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348761) (lf 7305604289999667413014) (lf 53332287348761) (lf 53332287348761)) (lf 3162407)) (node (node (lf 5972893719) (lf 7896161312436369653788) (lf 5972893719) (lf 5972893719)) (node (lf 14161584323) (lf 1026938369496236104) (lf 14161584323) (lf 14161584323)) (node (lf 6510223393) (lf 7969885240535582031904) (lf 6510223393) (lf 6510223393)) (lf 3277145)) (node (node (lf 12886220956) (lf 125357211287616) (lf 12886220956) (lf 12886220956)) (node (lf 120410416455883) (lf 1103483073842315286) (lf 120410416455883) (lf 120410416455883)) (node (lf 1941677) (lf 7674755362948341383224) (lf 1941677) (lf 1941677)) (lf 85770967449628))) (node (node (node (lf 1597579) (lf 774704900767711256) (lf 1597579) (lf 1597579)) (node (lf 16040452263) (lf 100062001020980) (lf 16040452263) (lf 16040452263)) (node (lf 14698602707) (lf 7674728314962298044424) (lf 14698602707) (lf 14698602707)) (lf 794689)) (node (node (lf 1695883) (lf 1117021358502264856) (lf 1695883) (lf 1695883)) (node (lf 16644513974) (lf 9150611981338590085174) (lf 16644513974) (lf 16644513974)) (node (lf 103972048137830297449857048) (lf 7305676347593705472022) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3375413)) (node (node (lf 50029859676187) (lf 9150611967044938924060) (lf 50029859676187) (lf 50029859676187)) (node (lf 55531042021381) (lf 1026932871938179148) (lf 55531042021381) (lf 55531042021381)) (node (lf 8634112179769926238370) (lf 7305793448880598712356) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3457383)) (node (node (lf 1351717) (lf 136353133035596) (lf 1351717) (lf 1351717)) (node (lf 1495237412451287052) (lf 1103490773510832196) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 16040911023) (lf 14228217940))) (node (node (node (lf 13221568645) (lf 14362001432) (lf 13221568645) (lf 13221568645)) (node (lf 3691405347) (lf 116553870278708) (lf 3691405347) (lf 3691405347)) (node (lf 1098999269854716100) (lf 7969669056758351577100) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 3195149)) (node (node (lf 188435) (lf 7527046286976412385308) (lf 188435) (lf 188435)) (node (lf 1564735) (lf 918839883542921280) (lf 1564735) (lf 1564735)) (node (lf 122610379350219) (lf 7674755344256643710998) (lf 122610379350219) (lf 122610379350219)) (lf 3195205)) (node (node (lf 1279039888305635340) (lf 589876) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 47834058006599) (lf 9150621005030519259220) (lf 47834058006599) (lf 47834058006599)) (node (lf 61029808136231) (lf 7969822193439333613606) (lf 61029808136231) (lf 61029808136231)) (lf 3408249)) (node (node (lf 1035927981531652230) (lf 15301640288) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8707854109071898132676) (lf 6051207670890045292552) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2007267) (lf 136347495333899))) (node (node (node (lf 79791760533807327459983364) (lf 864791188308672536) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 93696104730989123407855638) (lf 125351037239348) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122609976631447) (lf 7453250294686092181516) (lf 122609976631447) (lf 122609976631447)) (lf 3227927)) (node (node (lf 10182836931263069306884) (lf 8633895967397272535068) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 106115691389105) (lf 8634058116775067467840) (lf 106115691389105) (lf 106115691389105)) (node (lf 14832803997) (lf 7231871362397781671968) (lf 14832803997) (lf 14832803997)) (lf 3457357)) (node (node (lf 6375596059) (lf 12214599734) (lf 6375596059) (lf 6375596059)) (node (lf 48933703852103) (lf 1053967664244621408) (lf 48933703852103) (lf 48933703852103)) (node (lf 1630363545429098538) (lf 7305739412282139934768) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 1105944)) (node (node (lf 6862972516324592599178) (lf 7084387488397454164012) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449862223) (lf 6789122469836043321352) (lf 7449862223) (lf 7449862223)) (lf 8121147447) (lf 1116998269764829248)))) (node (node (node (node (lf 548899) (lf 125353654517856) (lf 548899) (lf 548899)) (node (lf 1062946280693907620) (lf 8412670155297269645356) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14027440332) (lf 7674638242969750470664) (lf 14027440332) (lf 14027440332)) (lf 16376496348)) (node (node (lf 112711552835717) (lf 1117004865827602456) (lf 112711552835717) (lf 112711552835717)) (node (lf 66524279136309) (lf 954863183003811894) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332287332425) (lf 7231844335302459260950) (lf 53332287332425) (lf 53332287332425)) (lf 3162411)) (node (node (lf 31337759301641) (lf 8486457122796149047324) (lf 31337759301641) (lf 31337759301641)) (node (lf 15235342531) (lf 126450683084872) (lf 15235342531) (lf 15235342531)) (node (lf 7181492323) (lf 6789167521225479897124) (lf 7181492323) (lf 7181492323)) (lf 3490139)) (node (node (lf 2885984291) (lf 13690830920) (lf 2885984291) (lf 2885984291)) (node (lf 129207314784459) (lf 1103490770692259866) (lf 129207314784459) (lf 129207314784459)) (node (lf 1957999) (lf 7305793463174249873470) (lf 1957999) (lf 1957999)) (lf 425991))) (node (node (node (lf 7158066364012550996100) (lf 85768349646872) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 167129056116752) (lf 102261024309300) (lf 167129056116752) (lf 167129056116752)) (node (lf 14698569875) (lf 7453376393276635529224) (lf 14698569875) (lf 14698569875)) (lf 3260675)) (node (node (lf 113261375733894) (lf 105563585773596) (lf 113261375733894) (lf 113261375733894)) (node (lf 34638576050203) (lf 9150449853951027707962) (lf 34638576050203) (lf 34638576050203)) (node (lf 136354006221012) (lf 7231952421693516349462) (lf 136354006221012) (lf 136354006221012)) (lf 3522869)) (node (node (lf 102814874558611) (lf 100067101294636) (lf 102814874558611) (lf 102814874558611)) (node (lf 117111747289283) (lf 9150611993433217990732) (lf 117111747289283) (lf 117111747289283)) (node (lf 1603336999258325028) (lf 7674737337554715590692) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3506539)) (node (node (lf 125905692565637) (lf 126458065109076) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912724082829) (lf 1103496271203270726) (lf 114912724082829) (lf 114912724082829)) (lf 1958065) (lf 1138784))) (node (node (node (lf 882795696314450053) (lf 15435874328) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 12550824099) (lf 112156629106740) (lf 12550824099) (lf 12550824099)) (node (lf 48934106488855) (lf 7674539165976971395084) (lf 48934106488855) (lf 48934106488855)) (lf 3162383)) (node (node (lf 1812127763) (lf 9150359765465805717532) (lf 1812127763) (lf 1812127763)) (node (lf 12953575611) (lf 8043735284817523802176) (lf 12953575611) (lf 12953575611)) (node (lf 122610245066955) (lf 6789122479731647971354) (lf 122610245066955) (lf 122610245066955)) (lf 3211591)) (node (node (lf 121506840682637) (lf 14630469684) (lf 121506840682637) (lf 121506840682637)) (node (lf 98531217785703672605851654) (lf 1026938369496318038) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504007335) (lf 7305793449980110340134) (lf 15504007335) (lf 15504007335)) (lf 3187075)) (node (node (lf 10994520700901422022666) (lf 136354743648356) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 8707854107422429315212) (lf 7010438362724686807048) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2023635) (lf 100064618610742))) (node (node (node (lf 9195012228) (lf 918839882200645656) (lf 9195012228) (lf 9195012228)) (node (lf 101717107957911) (lf 1053967664244621364) (lf 101717107957911) (lf 101717107957911)) (node (lf 8191327264458147414166) (lf 7969786150348663422988) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3162395)) (node (node (lf 47832446984211) (lf 837755299040804892) (lf 47832446984211) (lf 47832446984211)) (node (lf 106115624272048) (lf 1053947873035288640) (lf 106115624272048) (lf 106115624272048)) (node (lf 53332690034775) (lf 7231952427191074488352) (lf 53332690034775) (lf 53332690034775)) (lf 3342673)) (node (node (lf 1318945) (lf 136351656640566) (lf 1318945) (lf 1318945)) (node (lf 44535120437257) (lf 1117021358502264928) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407411765419) (lf 7969876242132420296752) (lf 131407411765419) (lf 131407411765419)) (lf 112159246352408)) (node (node (lf 8633913991695749628042) (lf 8043645201829859950636) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16040730831) (lf 7969714090555602108424) (lf 16040730831) (lf 16040730831)) (lf 2040055) (lf 117656804573256)))) (node (node (node (node (lf 1204357) (lf 136348502524000) (lf 1204357) (lf 1204357)) (node (lf 11879702699) (lf 963864884700430380) (lf 11879702699) (lf 11879702699)) (node (lf 5704933443) (lf 7453313342881852227592) (lf 5704933443) (lf 5704933443)) (lf 16040845503)) (node (node (lf 918828891447050372) (lf 1117009263874179096) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 35737953542169) (lf 8412679167994082541622) (lf 35737953542169) (lf 35737953542169)) (node (lf 48933972287513) (lf 6125057705276382412822) (lf 48933972287513) (lf 48933972287513)) (lf 3326251)) (node (node (lf 3825475609) (lf 8486484144393913319452) (lf 3825475609) (lf 3825475609)) (node (lf 1613893) (lf 1117019159478976584) (lf 1613893) (lf 1613893)) (node (lf 15772459235) (lf 7969786163542802956324) (lf 15772459235) (lf 15772459235)) (lf 3514795)) (node (node (lf 12013838499) (lf 786504) (lf 12013838499) (lf 12013838499)) (node (lf 8634058123378647646346) (lf 1103496268921569316) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040943823) (lf 7969885260326791331908) (lf 16040943823) (lf 16040943823)) (lf 12214919222))) (node (node (node (lf 4630585349) (lf 11543085080) (lf 4630585349) (lf 4630585349)) (node (lf 11879702701) (lf 954868679756480564) (lf 11879702701) (lf 11879702701)) (node (lf 5973385285) (lf 8781541966586139164680) (lf 5973385285) (lf 5973385285)) (lf 3383707)) (node (node (lf 5435957261) (lf 119857237147676) (lf 5435957261) (lf 5435957261)) (node (lf 105015911276715) (lf 963875879145504832) (lf 105015911276715) (lf 105015911276715)) (node (lf 1794139) (lf 7305766419586253045782) (lf 1794139) (lf 1794139)) (lf 3440955)) (node (node (lf 981870491076804746) (lf 117659287601196) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 117111747289221) (lf 9150566961834990714964) (lf 117111747289221) (lf 117111747289221)) (node (lf 125909316706469) (lf 8781623046772594769956) (lf 125909316706469) (lf 125909316706469)) (lf 3359091)) (node (node (lf 125355399856260) (lf 14362083414) (lf 125355399856260) (lf 125355399856260)) (node (lf 121509793849485) (lf 5534653800828964536328) (lf 121509793849485) (lf 121509793849485)) (lf 1712305) (lf 16644137080))) (node (node (node (lf 319495) (lf 864785690750451736) (lf 319495) (lf 319495)) (node (lf 1387139475112869924) (lf 116554675683380) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 103367511432038939215052822) (lf 7674566187574735667212) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3293455)) (node (node (lf 12013756563) (lf 85768349843484) (lf 12013756563) (lf 12013756563)) (node (lf 12819325111) (lf 8634031095177303195712) (lf 12819325111) (lf 12819325111)) (node (lf 999920078253867162) (lf 7305649328194964455450) (lf 999920078253867162) (lf 999920078253867162)) (lf 3408201)) (node (node (lf 120956816408716) (lf 15704342580) (lf 120956816408716) (lf 120956816408716)) (node (lf 963883583311200390) (lf 9150639020528540401750) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9076870067985174806694) (lf 7969885243834116915238) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 9059893259)) (node (node (lf 96218878664867) (lf 918828887084269612) (lf 96218878664867) (lf 96218878664867)) (node (lf 5436465223) (lf 7674521149379438624776) (lf 5436465223) (lf 5436465223)) (lf 1728691) (lf 1053944576715079738))) (node (node (node (lf 221195) (lf 1026926274868150296) (lf 221195) (lf 221195)) (node (lf 105015642841255) (lf 837769592691966006) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076798001593970114710) (lf 7674674273965792755724) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3293467)) (node (node (lf 118209782145171) (lf 8412580074508629049372) (lf 118209782145171) (lf 118209782145171)) (node (lf 1597507) (lf 9150611986836148224064) (lf 1597507) (lf 1597507)) (node (lf 14967070927) (lf 8191183119025716002848) (lf 14967070927) (lf 14967070927)) (lf 3473749)) (node (node (lf 53330676293661) (lf 12483035194) (lf 53330676293661) (lf 53330676293661)) (node (lf 12101460473106039078920) (lf 1103472077786349576) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1062978719843958954) (lf 7305793459875714990136) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 9328918552)) (node (node (lf 24741897609229) (lf 9150449846254446313516) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972615) (lf 7674584199774221926408) (lf 14966972615) (lf 14966972615)) (lf 2023639) (lf 1117004866834595916)))) (node (node (node (node (lf 1335431) (lf 1117019160485757030) (lf 1335431) (lf 1335431)) (node (lf 11745452199) (lf 1053936877919010860) (lf 11745452199) (lf 11745452199)) (node (lf 14430150867) (lf 7305766411889671651336) (lf 14430150867) (lf 14430150867)) (lf 15973728446)) (node (node (lf 647185) (lf 125351037239320) (lf 647185) (lf 647185)) (node (lf 136902151184567) (lf 1026920777310273590) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526963769369) (lf 7969732112650693017622) (lf 66526963769369) (lf 66526963769369)) (lf 3522861)) (node (node (lf 5973155865) (lf 1035913683048071196) (lf 5973155865) (lf 5973155865)) (node (lf 46734412161093) (lf 963882476886474828) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007363) (lf 7674674287159932289060) (lf 15504007363) (lf 15504007363)) (lf 3457381)) (node (node (lf 15235080355) (lf 116561923440716) (lf 15235080355) (lf 15235080355)) (node (lf 44535388921869) (lf 1103490772168654896) (lf 44535388921869) (lf 44535388921869)) (node (lf 1958063) (lf 7969930297422576746566) (lf 1958063) (lf 1958063)) (lf 12886040640))) (node (node (node (lf 303109) (lf 12885426200) (lf 303109) (lf 303109)) (node (lf 1466419) (lf 1026926274868150324) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406084) (lf 8781623031379431981064) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3260681)) (node (node (lf 3288604689) (lf 136349911810076) (lf 3288604689) (lf 3288604689)) (node (lf 104466155454634) (lf 1116998268757803072) (lf 104466155454634) (lf 104466155454634)) (node (lf 1558297154224275482) (lf 7969876227838769135638) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3350935)) (node (node (lf 2214830107) (lf 128654404042796) (lf 2214830107) (lf 2214830107)) (node (lf 954875284410613892) (lf 1117009263874277460) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9003074083391570215076) (lf 7231952430489609371686) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3506547)) (node (node (lf 1324114368157466630) (lf 14630518874) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 121510062301325) (lf 7305541231908302716936) (lf 121510062301325) (lf 121510062301325)) (lf 811059) (lf 9060483124))) (node (node (node (lf 1368199) (lf 105557411659800) (lf 1368199) (lf 1368199)) (node (lf 31339772698647) (lf 117654187327540) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804653084887) (lf 6789149493632830849036) (lf 135804653084887) (lf 135804653084887)) (lf 3277077)) (node (node (lf 5704491033) (lf 1116978477548339228) (lf 5704491033) (lf 5704491033)) (node (lf 1581121) (lf 8634040102376557953088) (lf 1581121) (lf 1581121)) (node (lf 14832853205) (lf 6789140497428692369440) (lf 14832853205) (lf 14832853205)) (lf 3244363)) (node (node (lf 4228128799) (lf 12214403126) (lf 4228128799) (lf 4228128799)) (node (lf 8486466157489704943750) (lf 9150612001129799385178) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16644882660) (lf 7305793452179133595690) (lf 16644882660) (lf 16644882660)) (lf 112159246352395)) (node (node (lf 129204227498147) (lf 1053936877918650412) (lf 129204227498147) (lf 129204227498147)) (node (lf 6375989323) (lf 5903651732698609958920) (lf 6375989323) (lf 6375989323)) (lf 2007253) (lf 981890281211904064))) (node (node (node (lf 1269899) (lf 116553870278680) (lf 1269899) (lf 1269899)) (node (lf 9076653869361651925158) (lf 864791190456238134) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426882133) (lf 7305793435686459179020) (lf 66526426882133) (lf 66526426882133)) (lf 3244321)) (node (node (lf 117659959222406) (lf 85768350007324) (lf 117659959222406) (lf 117659959222406)) (node (lf 6644392003) (lf 1117004865827602504) (lf 6644392003) (lf 6644392003)) (node (lf 53332690018337) (lf 7674728328156437577760) (lf 53332690018337) (lf 53332690018337)) (lf 3490135)) (node (node (lf 87046201075363972785569808) (lf 116561118134336) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 58829174300739) (lf 1103500665089097736) (lf 58829174300739) (lf 58829174300739)) (node (lf 15906726093) (lf 7453376419664914595896) (lf 15906726093) (lf 15906726093)) (lf 10470088732)) (node (node (lf 97318390292645) (lf 7896125292435443646508) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750412361) (lf 7305658325498614562824) (lf 53331750412361) (lf 53331750412361)) (lf 16577650871) (lf 1117009264881107028))))) (node (node (node (node (node (lf 155655) (lf 1117012563415990362) (lf 155655) (lf 155655)) (node (lf 130304007577741) (lf 7896161321232462676012) (lf 130304007577741) (lf 130304007577741)) (node (lf 12396644407632502292496) (lf 7969759126551875895304) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 2007277)) (node (node (lf 80999653353768227677749252) (lf 136347495497752) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1515577) (lf 1116992771199664182) (lf 1515577) (lf 1515577)) (node (lf 66526426882121) (lf 7674539171474529533974) (lf 66526426882121) (lf 66526426882121)) (lf 3227943)) (node (node (lf 18143619768329) (lf 8043735265026314502172) (lf 18143619768329) (lf 18143619768329)) (node (lf 15235326147) (lf 1117010363385823304) (lf 15235326147) (lf 15235326147)) (node (lf 1859683) (lf 7969930276531855818784) (lf 1859683) (lf 1859683)) (lf 3359067)) (node (node (lf 1573025) (lf 126456722931776) (lf 1573025) (lf 1573025)) (node (lf 129206509478091) (lf 1103489670912180246) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906676941) (lf 7969930289725995352120) (lf 15906676941) (lf 15906676941)) (lf 1026906486007955484))) (node (node (node (lf 1335443) (lf 819740897712504856) (lf 1335443) (lf 1335443)) (node (lf 16040583343) (lf 1026920777309929524) (lf 16040583343) (lf 16040583343)) (node (lf 14430134467) (lf 7969876220142187741192) (lf 14430134467) (lf 14430134467)) (lf 3162371)) (node (node (lf 1433735) (lf 94568469331996) (lf 1433735) (lf 1433735)) (node (lf 136352328261814) (lf 9150639002936354357302) (lf 136352328261814) (lf 136352328261814)) (node (lf 136903762043093) (lf 7305703369191469744150) (lf 136903762043093) (lf 136903762043093)) (lf 3391797)) (node (node (lf 50031738724379) (lf 8634112140179386712092) (lf 50031738724379) (lf 50031738724379)) (node (lf 97926090784102505085681668) (lf 1035940071327137868) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 7453367401470543560740) (lf 1876069) (lf 1876069)) (lf 3359083)) (node (node (lf 55528894341157) (lf 117661971955796) (lf 55528894341157) (lf 55528894341157)) (node (lf 1495239061920055308) (lf 1103496271069052996) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 1958125) (lf 14362402902))) (node (node (node (lf 11074117765) (lf 14630469656) (lf 11074117765) (lf 11074117765)) (node (lf 12550856883) (lf 117653516124212) (lf 12550856883) (lf 12550856883)) (node (lf 1761367) (lf 6272586616372495335436) (lf 1761367) (lf 1761367)) (lf 3244301)) (node (node (lf 221203) (lf 7822194192156302082076) (lf 221203) (lf 221203)) (node (lf 1432179870104207390) (lf 8412634137495366893632) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 122610379350171) (lf 7969903249436533407766) (lf 122610379350171) (lf 122610379350171)) (lf 3227973)) (node (node (lf 88521223397517) (lf 13690830900) (lf 88521223397517) (lf 88521223397517)) (node (lf 56630151028807) (lf 9150639019429028773972) (lf 56630151028807) (lf 56630151028807)) (node (lf 13208400242012121219142) (lf 8191183122324250886182) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3449251)) (node (node (lf 8486322024707295297670) (lf 15435874400) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8117504253868195217548) (lf 6124994647185017716744) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2007251) (lf 136348770959412))) (node (node (node (lf 9740205138888510980100) (lf 100062001020952) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 93696104703966975552176150) (lf 126450683084852) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 122609976533143) (lf 7969759128750899150860) (lf 122609976533143) (lf 122609976533143)) (lf 3277079)) (node (node (lf 10182981046451145162756) (lf 9150404801462079504412) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 106115691389089) (lf 9150566950839874437184) (lf 106115691389089) (lf 106115691389089)) (node (lf 14832738461) (lf 7305658338692754096160) (lf 14832738461) (lf 14832738461)) (lf 3490125)) (node (node (lf 4228112407) (lf 125356540198966) (lf 4228112407) (lf 4228112407)) (node (lf 44535120453641) (lf 1117018059967332448) (lf 44535120453641) (lf 44535120453641)) (node (lf 1630361895557480490) (lf 7969822198936891752496) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 1138712)) (node (node (lf 8633859947400709554314) (lf 7822257251347178405932) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027448523) (lf 7231844327605877866504) (lf 14027448523) (lf 14027448523)) (lf 7986798679) (lf 1116998270033264704)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126452897726560) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1062946280693907596) (lf 8486457131592242069548) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1728595) (lf 7969786148149640167432) (lf 1728595) (lf 1728595)) (lf 16577847519)) (node (node (lf 112711552966797) (lf 116554675683352) (lf 112711552966797) (lf 112711552966797)) (node (lf 35737953558553) (lf 8634031089679745056822) (lf 35737953558553) (lf 35737953558553)) (node (lf 66526963769429) (lf 7305631311597431685142) (lf 66526963769429) (lf 66526963769429)) (lf 3195179)) (node (node (lf 48929945346057) (lf 9150539909450900865052) (lf 48929945346057) (lf 48929945346057)) (node (lf 14161633475) (lf 128649974775880) (lf 14161633475) (lf 14161633475)) (node (lf 6913024067) (lf 7305676355290286866468) (lf 6913024067) (lf 6913024067)) (lf 3211615)) (node (node (lf 2886000675) (lf 14227767368) (lf 2886000675) (lf 2886000675)) (node (lf 8043708269824413548682) (lf 1103490771094913056) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 201218077802574) (lf 7674737351848366751806) (lf 201218077802574) (lf 201218077802574)) (lf 1105972))) (node (node (node (lf 872488965) (lf 1026906483658555416) (lf 872488965) (lf 872488965)) (node (lf 1369129474381414416) (lf 1116994970222805044) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 8043744303020015894674) (lf 7674737322161552801800) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3293443)) (node (node (lf 1140957193) (lf 10469572636) (lf 1140957193) (lf 1140957193)) (node (lf 1414164371814629418) (lf 1116994970222919738) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 136354006221012) (lf 7305739397988488773654) (lf 136354006221012) (lf 136354006221012)) (lf 3359031)) (node (node (lf 120407060603027) (lf 105564659515436) (lf 120407060603027) (lf 120407060603027)) (node (lf 125907840311491) (lf 963886874932985940) (lf 125907840311491) (lf 125907840311491)) (node (lf 195719848296484) (lf 7969885242734605287460) (lf 195719848296484) (lf 195719848296484)) (lf 3285391)) (node (node (lf 94569074278532) (lf 128657088397396) (lf 94569074278532) (lf 94569074278532)) (node (lf 121509793849541) (lf 1103500669249847366) (lf 121509793849541) (lf 121509793849541)) (lf 16040730801) (lf 15301927012))) (node (node (node (lf 1105927) (lf 15704342552) (lf 1105927) (lf 1105927)) (node (lf 12550824083) (lf 1053954470104891444) (lf 12550824083) (lf 12550824083)) (node (lf 52232641372183) (lf 7969687071156861091852) (lf 52232641372183) (lf 52232641372183)) (lf 3211535)) (node (node (lf 10403111059) (lf 864776894657495068) (lf 10403111059) (lf 10403111059)) (node (lf 12953575607) (lf 954868680561950784) (lf 12953575607) (lf 12953575607)) (node (lf 122610245066907) (lf 7305631313796454940698) (lf 122610245066907) (lf 122610245066907)) (lf 3227975)) (node (node (lf 87971467575436) (lf 786484) (lf 87971467575436) (lf 87971467575436)) (node (lf 98531217821735768159698950) (lf 1053959967663194198) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911047) (lf 7674728331454972461094) (lf 16040911047) (lf 16040911047)) (lf 3219847)) (node (node (lf 10994736873683535806474) (lf 136354877866086) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8707854109071898083468) (lf 7231799291609604079624) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2023603) (lf 1035927978913873974))) (node (node (node (lf 9195012228) (lf 954868679756480536) (lf 9195012228) (lf 9195012228)) (node (lf 105015777091751) (lf 1117018059967332404) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798002144061571222) (lf 7231952416195958210572) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3195163)) (node (node (lf 84022336846697872777953286) (lf 8412553052910864777244) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106115624272032) (lf 1116998268757999680) (lf 106115624272032) (lf 106115624272032)) (node (lf 53332690001999) (lf 7305739403486046912544) (lf 53332690001999) (lf 53332690001999)) (lf 3375445)) (node (node (lf 35736342749213) (lf 105565599039546) (lf 35736342749213) (lf 35736342749213)) (node (lf 48933166948361) (lf 9150621013826612281444) (lf 48933166948361) (lf 48933166948361)) (node (lf 1071986469458690250) (lf 7674737344151785357360) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 116557292929048)) (node (node (lf 1417261) (lf 864785692898099244) (lf 1417261) (lf 1417261)) (node (lf 13893198023) (lf 6789140484234552836104) (lf 13893198023) (lf 13893198023)) (lf 16712130775) (lf 9060483144)))) (node (node (node (node (lf 1335429) (lf 136348770959456) (lf 1335429) (lf 1335429)) (node (lf 11879702695) (lf 9150548925446248644652) (lf 11879702695) (lf 11879702695)) (node (lf 6107619411) (lf 7674674271766769500168) (lf 6107619411) (lf 6107619411)) (lf 16510730462)) (node (node (lf 918828892453707914) (lf 117654187327512) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 66524816023605) (lf 9150548930943806783542) (lf 66524816023605) (lf 66524816023605)) (node (lf 66526426865689) (lf 6272631657866327261206) (lf 66526426865689) (lf 66526426865689)) (lf 3375405)) (node (node (lf 5972959257) (lf 8634058096983858167836) (lf 5972959257) (lf 5972959257)) (node (lf 42336097181763) (lf 1117021358502264904) (lf 42336097181763) (lf 42336097181763)) (node (lf 15369789635) (lf 7231952429390097743908) (lf 15369789635) (lf 15369789635)) (lf 3375461)) (node (node (lf 15235063971) (lf 15301640264) (lf 15235063971) (lf 15235063971)) (node (lf 8634058124478159274122) (lf 1103500666968145956) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943791) (lf 8781541999571487998020) (lf 16040943791) (lf 16040943791)) (lf 12214951990))) (node (node (node (lf 106501) (lf 426008) (lf 106501) (lf 106501)) (node (lf 12953460911) (lf 963875879145439284) (lf 12953460911) (lf 12953460911)) (node (lf 1531272257522516036) (lf 7969903241739952013320) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3178761)) (node (node (lf 2214731785) (lf 10469769244) (lf 2214731785) (lf 2214731785)) (node (lf 105015911276699) (lf 981890277923422272) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232909840411) (lf 7305793441184017317910) (lf 52232909840411) (lf 52232909840411)) (lf 3473723)) (node (node (lf 981886983818403978) (lf 119858310889516) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 125907840311429) (lf 1026937269984690260) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906676933) (lf 6789167522324991524902) (lf 15906676933) (lf 15906676933)) (lf 3391859)) (node (node (lf 1026915284114751620) (lf 125358687682646) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 130305886871693) (lf 5682227753418909384712) (lf 130305886871693) (lf 130305886871693)) (lf 130857723101360) (lf 94567060471852))) (node (node (node (lf 581639) (lf 954857684640038936) (lf 581639) (lf 581639)) (node (lf 1499191) (lf 1026937269984591924) (lf 1499191) (lf 1499191)) (node (lf 122610110882003) (lf 7969714092754625363980) (lf 122610110882003) (lf 122610110882003)) (lf 3178773)) (node (node (lf 14161240211) (lf 1026906483658752028) (lf 14161240211) (lf 14161240211)) (node (lf 12819325103) (lf 9150539929242110165056) (lf 12819325103) (lf 12819325103)) (node (lf 999920078253801626) (lf 6789149501329412243482) (lf 999920078253801626) (lf 999920078253801626)) (lf 3490121)) (node (node (lf 120957017759884) (lf 16643981364) (lf 120957017759884) (lf 120957017759884)) (node (lf 1035941177349128326) (lf 1026940568519573594) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1892581) (lf 6789194546121779052586) (lf 1892581) (lf 1892581)) (lf 85771235328007)) (node (node (lf 102816082665643) (lf 954857684640104492) (lf 102816082665643) (lf 102816082665643)) (node (lf 6376005711) (lf 7969669054559328321544) (lf 6376005711) (lf 6376005711)) (lf 1108019663920054450) (lf 1116994971498381370))) (node (node (node (lf 352267) (lf 1053947873035026456) (lf 352267) (lf 352267)) (node (lf 105015642841239) (lf 7527136373262611120182) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777753) (lf 7969822179145682452492) (lf 1777753) (lf 1777753)) (lf 3375389)) (node (node (lf 100065692762246) (lf 8486367050803601473564) (lf 100065692762246) (lf 100065692762246)) (node (lf 4765294659) (lf 9150620994035402981440) (lf 4765294659) (lf 4765294659)) (node (lf 14967038159) (lf 8781478929385495396384) (lf 14967038159) (lf 14967038159)) (lf 3490133)) (node (node (lf 53330676293657) (lf 136351925076026) (lf 53330676293657) (lf 53330676293657)) (node (lf 1663051) (lf 1103483072902791176) (lf 1663051) (lf 1663051)) (node (lf 1071985919098699946) (lf 7453367412465659838520) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 126452897726488)) (node (node (lf 26941055082509) (lf 94564443029548) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714439) (lf 7969732104954111623176) (lf 16040714439) (lf 16040714439)) (lf 2023607) (lf 1117004867103031372)))) (node (node (node (node (lf 1597575) (lf 1117021359509012586) (lf 1597575) (lf 1597575)) (node (lf 12819226795) (lf 1116987273641721900) (lf 12819226795) (lf 12819226795)) (node (lf 14698586323) (lf 7969849198544423469064) (lf 14698586323) (lf 14698586323)) (lf 135255903944894)) (node (node (lf 647199) (lf 136347495694360) (lf 647199) (lf 647199)) (node (lf 12886417590) (lf 1035927976699232310) (lf 12886417590) (lf 12886417590)) (node (lf 66526426767385) (lf 6789149499130388987926) (lf 66526426767385) (lf 66526426767385)) (lf 3178801)) (node (node (lf 31338296188937) (lf 1053928081825988636) (lf 31338296188937) (lf 31338296188937)) (node (lf 55530505183301) (lf 9150548943038434689100) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007331) (lf 7969822192339821985828) (lf 15504007331) (lf 15504007331)) (lf 3506533)) (node (node (lf 12013887651) (lf 119860458373196) (lf 12013887651) (lf 12013887651)) (node (lf 42336231399437) (lf 1103500667773452336) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943847) (lf 8191327255104513048646) (lf 16040943847) (lf 16040943847)) (lf 1105992))) (node (node (node (lf 565253) (lf 589848) (lf 565253) (lf 565253)) (node (lf 3691421747) (lf 1035933474257109044) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269854716114) (lf 7231799293808627335180) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 3293449)) (node (node (lf 5436088337) (lf 774704901304713244) (lf 5436088337) (lf 5436088337)) (node (lf 104466155454618) (lf 7822338327135587500096) (lf 104466155454618) (lf 104466155454618)) (node (lf 1558297154224209946) (lf 7453376400973216923670) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3547567)) (node (node (lf 18143888236557) (lf 136350985551916) (lf 18143888236557) (lf 18143888236557)) (node (lf 1026932878448541828) (lf 8634103163766457532500) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892455) (lf 7305739406784581795878) (lf 1892455) (lf 1892455)) (lf 3539315)) (node (node (lf 819750800901554310) (lf 125358956118106) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 130306155323533) (lf 7969624018563054534664) (lf 130306155323533) (lf 130306155323533)) (lf 679987) (lf 9328918580))) (node (node (node (lf 1630343) (lf 125351036878872) (lf 1630343) (lf 1630343)) (node (lf 30239992635415) (lf 1117010363385823284) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610110881943) (lf 7305658327697637818380) (lf 122610110881943) (lf 122610110881943)) (lf 3326229)) (node (node (lf 3556974597) (lf 7084369465202851627036) (lf 3556974597) (lf 3556974597)) (node (lf 35738356162593) (lf 9150548936441364922432) (lf 35738356162593) (lf 35738356162593)) (node (lf 14832853197) (lf 7305649331493499338784) (lf 14832853197) (lf 14832853197)) (lf 3293515)) (node (node (lf 6375612447) (lf 112162400469046) (lf 6375612447) (lf 6375612447)) (node (lf 44535120453701) (lf 9150621008329054142554) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925227) (lf 7969876238833885413418) (lf 1925227) (lf 1925227)) (lf 9060483083)) (node (node (lf 129205167038635) (lf 1116987273641361452) (lf 129205167038635) (lf 129205167038635)) (node (lf 7449731147) (lf 7231817306008113594376) (lf 7449731147) (lf 7449731147)) (lf 2023543) (lf 105562445185088))) (node (node (node (lf 1400971) (lf 117653516124184) (lf 1400971) (lf 1400971)) (node (lf 9076653869361651925142) (lf 8412580088802280210486) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106603545) (lf 7674737324360576057356) (lf 48934106603545) (lf 48934106603545)) (lf 3277089)) (node (node (lf 2214797335) (lf 1116978477548503068) (lf 2214797335) (lf 2214797335)) (node (lf 97322144410151951708749891) (lf 116554675683400) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 53332689952801) (lf 8781532972581023940640) (lf 53332689952801) (lf 53332689952801)) (lf 3539287)) (node (node (lf 12886220956) (lf 117660629778496) (lf 12886220956) (lf 12886220956)) (node (lf 99739700883462732043010058) (lf 1103472078054785036) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906726061) (lf 7674737348549831868472) (lf 15906726061) (lf 15906726061)) (lf 10469212171)) (node (node (lf 97318390292621) (lf 918828888426643500) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750395977) (lf 7674593206973476683784) (lf 53331750395977) (lf 53331750395977)) (lf 2039929) (lf 1117009265149542484))))))
set_option maxRecDepth 524288 in
private def p25259 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1af438946ed8d7a1bb2364c6bd0d911c1639787048cff1cbc33f46298e9e18a2362c74f0d891a0e3a786828b831cfc2e047358e7a1702360c73b0b8118be39a85c085ff1b0417f400f8c5e003a316c62d001d18ae315800e8c5318a400746278c4e003a723c0b700a2391a70ec0551c3938be06680531c5d3a460ac8e90833b17bc0ce4deb80fe37aa6f1c07f1bc5379603f8de49b6f017c6db438f81020e3a04cc07b0131025603d8094837f01740df439181020e421cac0810729070e02e81c2838301740e041c580ba07120f6c07f03d9079603f81e483cf01fc0f341e980fe07a26d7c07f1b5d07ae03f81ea887f177421f435780be0d5a07ec05b01f9024e03d8092812301ec048409780f6025a07dc05b01f503e602d80f88a7b176c29e44458bba1112220c5dd088110f62ee843c8887177422146058bb218126d5c07d1b5504d603e8134826701f4099435980be0d621adc05f06b50d5602f83549b970c246e541c780ba071a749c12102f5391e72380629d2301d4063813d02513a3e290802c8d371ccc34d4e438172390a746c13b03013a2e2c3860c80db010402d806c9d1314ec19f46e98dd2101a1aec05f06b93a1e30184b08e23164c30e46bb8e221aea370c6bd0dc119b63a6866c9d0b01cc05981f70072021a741c0c501fe03ba73ec22500ba39f26d8c07f1b61194e1f585b68143194c0504e81808201ba73fc3e9015939ae1f580ac8cbb003c735864685bf1cbc32e417985be05e273ec551038139ee16e81869cf30bac0c346db8e9e1b6a73bc07f042a02b21c9c081072538ce0508e3301e10e5e04083969ceb0db42014e7382c601d4739400384c2000a739c0cd04c23912738c5450ca939be1cc84048e6300bc0454655814219542c7c7110e62163a736c63b0d211a2634480a09cd71d043154e6980a2041c07843838ac20e0a733c63b0dd539460838e508c9b1934050475183de08b239bc7510e6e1702732c0510066018a71cc23905e138ae08380b700051a2e27f84088007014471c87110d1606ec00480031c5538e6028863f0cd238e2731c1ef04751a4e38886929c5b01fc7164e6180b6117c07c46c78e821b1a72fc193041d1b4e35e86d28d4f1a9c7254e3f9c7e028272ec0470402396e0c981ae8c9f193c0504e23855a028471181289c8f391c0bc4e598bfe0a9207bc05b01ed395e02880af010e019472ac63b0c8d394e20b84ed0979073603b81cc9ca3014405b815b02f203bc332867c9c9f1bb435e864a840b081411d492991f2188c4944e4180f6081472046f18ea21bc2726c2410561392e12082548cb319643a786389c930fb40564e1f80b6387a39cc2410e711a363a6868c80e3016403846878e821a1a723c67d0c771d0431d4e4380aa390a722c053014238cc079473984aa1ce415846b38ea61aca721c03100c519163a786449c4b170471287169c83011c048468f8e9e1a3a71dc0551c7504fe0ac813f0142022471fc64d0e9a190a71ec07b00820242328c65101411b3e3a086ce9c77063c0de4e3980c600040774e37808601ba350c087045619143a786a09c6b02041f380ac8d471a8c05046658e821992719c6650e821942351c6531ba203ba318c6310d4519863a686609c63018c70dc0a11c3618da339c72f0ce538be0b080ee8d0b1d34342466f8e9e19ba716c19303d91b2e3a686ca9c4719bc3a7864e8d13388c32a413780fa04da333c6670e5e1a22715c0ef00c619843a686369c5319ec713c74f0cb138963a98734837301fc0dc4dc981023722711c1bb1c4318c43454e1f84e203da0dcc21f03d106c60d88017037104e603e81389c3b063c0dd4139819e04e234fc22b01421a7c70dc74d0c99386600c802b035d385e022806e9c2b01f409c46b18b321862319c6330d611ce639c86b2833b177425386048337066c0ce85d68d4f1d143a886a69c27179c1a484509c2317c42ec829d0c09383e02381b28d5f1d4c35747398ea61a92383c7390b811bce3a386f28cef1c1c3a986769c1b17b430c4e0b8bda166c30c4e098b5a0bb231ac6350e0e12ea703c4bd05621c3438a86b89c0b1bbc701c7530e0d38062e1860c9bff12f46fec5c10e121d1c39c4dfb88a21bbc37cc7530df137e615f82c1049a079a6fbcded0bad1aa63a386a89beb0bc46f9c237015937c620b84bc9bdf169c3064ded804e00a42924deb834208840f34de98bd6121407584529bcf17146d94de5843e07926f1c21d03cd3786271858706660f126efc47b1bbb104421b4ddb802a00a419e4195832a064c1614dd9857e0b0c03f8193043e079a6ebc2cd057d11ce18484729bab02041f78309072d373e27c8dcf08e1374e3688dd18e5e199a2a9c54b0aa6175a6e7c5f509f1373605280a90059065e0ca81970bad372e02f83ef06a937261f883969b8f180c2594dc587f202b26e1c5cb0ba211ba6e0c3eb09f136fe2c5860c9b7b17642f6860488e702041f7838e88db11cc2e6846c9b7302041818db89b770fa402f830106ad01be02c806e9b730ea41f3838e9b6f0fa41aa4db58b16171c6d9c4e70c1936c611081e89b5f06640f247198ea21c626d6c37b098136ae06b81349b531084211802c838f066410e81c69b4f13b420b84ba9b4712041ff8da2956b2ad4241848715712ad655a849915b1369656f8aef09022af26d1c34906e5) (q (ReplayFast.packedGroup 6 0x3b7a358c5f30d613f7616286189fb701ec03e84e102a93bce2bc8ef28f5b18843d64fd986463f5e39a8fd58dee10da7e9c5810c193f462958fcd8e3a1aaa7e1c07b00fe08e47e1474b8dee1d2c30047818f021e4c03d807d1f9a13940aa4fcf8a16072c2b24fcd8f4a03843b347818f021d9c06d87929f97020403e8fc589ba3f127e4c50b03963f1e1bd85669f8b107c26c4e1d80f6004c03f80230c1a38741084fc38b0a083a7e0c50b0a553bce040807f1de51f7e31087de8e9b1d341324fbf8fce189440b4c4d828604f46264fbd8b2616da62bc14118ad3eee10e819903813ee60248094935726ac4ce831f131d3ede35982ae9f6b067c0d085d69f67175c0d082c280ab01540c58626869f0f7c17d8545069d3ec615c81329f5f0fdc1ad4fad842a07f47d5c19303c93ea610c82e905b53e7e02d8f9e9f4f109479e4fa58a1614b27d1cf8d015a01f41614fa1853e18127cfc05f08d93e761fb86169f3700bc1ce80889f330dc41b68cbc9f2f190c0434f958ac20e027c9c21905b53e4672a80869ddf02bc0178185081a04ec7774f8f81760f4c7194eab807e3aaa7c6c07f1f17087c0564f899baa11cc2be85708cb30dbc21a865900c93e1e2798e148cb3196407343bf877e161404a4e3380a638ca736ce6d03993e160f98f83831e07327c0c51d1eff17ec2eb4f7d831a07c40e74f7b819e03ea7bcc45b1eef0fd41ad4f6187de3d827bac2b9043e0b6a7b9c2b91bc93dc610380949edf0b2412382bc9edb139c04781569ed714242954f698e261c5a7b3c42509a93d9620f843c9ec7129c7ab4f6186120d5a7afc5291ebb1c0c39443438afe183219dc33b00320d0a7adc04907660c0c19e4f598d5a09527abc4dd083e10fa7aac6f10e3214a42dd84369ea7107c2214f51826205527a7c5fd04fd3d3620e84409e971c9c2b34f49883a10fa7a3c3330a793d160ef82c29e8714542b74f4189be0e342694f3f89c23cf609884d49e77146428b802c9e73107c2694f37846a02b279ac59d01593cce0ef85709e63077c15e4f2f847216da796c19303cd3cae30982be9e53142c2b34f278b0a1832792c41309813c8e03d80ac9e43137c26c4f1f8092024a78ec6450d9938ee33086429c3b176c0da4d6d8a3615ba39cc7391ae20dbc6b4473986c60da46b646858082024a287c0cf01ed133e0678132882b133c6d540ef8bea1862074c16704c203ba019c033031e014403b80311c86031431b86390c4e1a143468e271c3a38ec0e985e904ba097c130850f0e720ac407486b5082a1c1a766c30108ce3b3278dc0b500760e8404540d7826604dc06b84d29d1f148c7474f19843602b278bc5250bad16a62d4860c9e2b138c789c5dd0c193c46272860c9e1f17dc30b430d861a0c2c2eb4e2380ee388a786c3bd029a024a785c3e906ad3c262cd86169e0f0864174823a9e0b0fd41ae4f0389ce160c30685db03613c0601780629dff00bc1b683a100ca3bf672a808888130dc403286410dda102277dc5b30c193be62bc860c9dab15e476a4ef7802601ba77ac5791de7164c2b94ef180b602b2777c39901113bb617481869dd702ac2064ee9855a058c0944ee7843239aa772c5831b653b8e17b834a9dc316540564edf8b06183276ec0f900520d5276dc17b0112191433d4ed9860a0d0276bc27904ee175a17fc2ff0d8137161138dc49dab14542ba4ed38cb6191a768c5790ae93b3e180845b1d9b0fd41aa4ecb8cda04aa715c63b0cb6199471580649d9309041574ec787420222762c01500dd3b0e271843e9d83140c0bd4ebf832e06d2316c0f11ba218b275ec14d1d713aee1f4840c9d7316c43064eb78ab606c275ac25705413ace180833c9d6300ac19f4eaf8bb21832756c73901c93aae21a80e69d333a6416d4ea988be03f2753c2df0c593a960f780949d47009c00a81ae9d43138c3064033817207c40194e9f8c5e1a9274ec257053d3a6e16d85f51d33089c30b46e98c9a1ba2717c5f50c2d199e12e8e1d0cce38ba74bc53b06811bf637e87349d2b0ef43064e838c76018a73fc3bb012939d629d8e6986020d02019c18d0066073c73680629caf15fc1074e2b81ce11ec0784da5829a1832183c2090c190c1618383050bad08260238209078602523a9c3c30c191d3e17381868e9b1abc352474784121832350c0b3007207dc350474181f20a0e2fe827c84f709ec2e782828d4301cc350413f816204fa39fc0bb1ce91a2e1eb868a870701e41c1473d80e6395a39dc4e703011cce55a8da48e63056c741472f80be39fa395c15b1cd11c6e0ad8e2a8e2b01cc398406780a2019a031c05100c501a6028806880cb0144032406b80a201aa094c075025106ee02a81ba811701cc04541cf80ee073a095c07502550d3602b834c810f01cc043438180f20e021a5c05706950d3e02b834e837b01540de40f380a603ca078c05301e103be02980ee86ff01e41bf408980e602220e9c07703a5074603b81d08e0f1d1c38346fb8e8e1bea381c7470e3518ae3a0862a8db31d04381465b8e82196a326c74d0c99189e3a686268d7f1d3436c46ad8d7e1ab234ec6bf0d391c3638a870c8dfb1c5437e46f78e2a1bda373c7150dcd1b5e38a86d685ff1ccc17f47278e661caa392c7330e491b9639986e48e3b1ccc38e462f8ea618ba391c7530e4d1c4e3a987228d7b) (ReplayFast.packedGroup 6 0x13c03a81611ce6306c30a8e7118550d3e02c8b791852047c20f84dd0962111c1a784d90c1a2f66054801f0f1d0d3e25a805916f201745fd84d118460bec1bf86dd0d9e0d3c6f78c2a977301641af836706ca12cc613481d85f60dfa344c11f177212cc3444801803636cc09a4689803e00445dc83410a76155c1b3836507fa100408f805918762fdc02c805d18021a2430a88010c422072344c05d00b230040c5805b17ae013c60f816704c21d643444bb98f520d9405485dd176e30ec5e38bb909f1195602e80591802013c61e88010ca92f1e2fa8c32977313743064bb78f5210ec78947e58c4218943f247d98fb22ee40a08bdc8fb3050c09e8bb68f9f069c29747a9803e00442c18537067d1e9e0448ed301cd1e3e2c185790721096602c807300f21d745dd83b31829047e08f878f04b2180c3e787d9178e129c0c387a70f2a156481947a78c0601642ec805f18261ea43d787a7179b10ec3064bc780be016400f8011178e304c82687ae978f016400f801106ce0d7c8268c108fdb1ebc60947d984b240ba3e7c2590fb11f2601a806506521b1431c47b384720bca3d7c36706da35d212cc2590ec91e9e3b983ff0b061db212cc78f0c0640a412c47a380b601646088103179d1e5602d904484b31e3c301811f04b21e7c1b3811900be016c0808cae84b31e3c301805d00b601645e3878f0f2a129c3d187c904b21fb23d1c78f0f2a129c301805f00b21e9c12c85590f9e0d246728c1284b303ac3c7860300be016c02c8bd917a22f2c12c8bcd0ab218545ed85450f651e566c890410f1e007c008855b0682180c3cf805b00b21e543d187af0642304412e8bcea083047c2ad878f0c06007c00883410f3e017c1b3836d1aea4104086805f00b632dc1b3879ea083007c008904c9b231e3c301811f1b22111c820904b0232017400f80111a7a41362ad8340a097017402d904b0202327a825c03506da02ec02f805d00b60434650806707aa0bdc824c6370d960d2a820c05d00b2016c5e3cbf902062f1a6cfcf1d01113646255878e8fdf1bb4202479b8b1218323c7c79f00b21fbc08f805f00b636f42f690411c2236445eb8c3106be309c00f80110f36156c3c74d919c22017c02e805b06ce367c6618d5505ce36441308794a083061c6cf805f00b2007c0088c3106be309c82085590ab61e3c8195041830e01645f6805b01fe2f5a6cfd0410ec930ee02f805918760d9c6cf504180be016c1b38cc3020e34123f7c5ed0fdd40b602f805d00b20d941b88bfc9a133a7c12a4ccb9eb23daa400c05f00b230f42a28c308f1f30cc1a0411fa05a047c2f6878f0fdf1fbc61987698ed24134400849b0fd91da63b9876909021dc2619c05f00b6107423847ef8fde1dcc3b7848d0ed11fbe619849509221fba619c7f909361faa3c7d049023e01643c78c3900b601645eb876501fe2fb417385ab1c191e3e08f805b0f1e3424664478f9866047c2ec80a91996017c02d85ef08e210743b2878f01c21e8a684c1010ec9332e82084f89867412408f805f00b611b48278ccb18660a743cd4c33823e413c02d8ccb209630cc0c38d09020e1d92827d04b0eca413624287aa9867017c02d805918762f642268c32a097047c02d805f08da1e9a824c11f1b794116821904500b6016408a904781fe2f2a822c05b208601645e1810317c9410e08981010232322a820c0a9081a137c75c4cb182320404658473b8152103439d8eb8823f180c08f503f8772183281ec60d20771394273833ca0730b34178503789c2183281ac05d00b60b541238284823f33fc08f47998b1606ca08fc799033a17640548559023e10342d88ea08f53017c02d8059195e304c0838cee823f017c6bf87a9030e047c819c7770ed20d243b847a980b632c4814879b8eca1e9c07587948f3333fc02f8059003e00442ad83410f3235fc60b8d7906c61e7a3ccc5ed0ab6156425585d90b56383430b845709e61e64167879a8f3316c4054840d003a006c81982cd04a2175c2838de70f461ea43d987950f321df420985e90ced40ce2d5879aa063139c75c479b830e1e6c3b24cffa05e40a4672c7950eca0a2c3c7479b803e00441a0805f00ba1eac3cf87a30f5e1ecc3cd832102ee33fc672854519f540be3b2879b052a1e3a08fc05b00b2047c6588c17020e33ca08fc05b00b2047c5ea810917d5047e08f810d19211f663f786250fb1384e2f386fd1c2540b63d586250f3540ae2ad81b4a053017402d82cf04f5001631e86d106ce0d2c0028064a04f118407c502585ee0d841a5502389ca10f2810cdcd06ad407e1fb8356a03b146c2bb501b87664066181838ea02f031c0a0812aa02b17dc30c4f87859a3e1a809c19b037d4046213900f8622175a806c29512ad402e2eb900987e615a41888390a00f1c9c3854a578e461a92485c0f90509224652b8891105e0384485489181b6038c4484a5790be235c06e8a568cef090c0938dfe828b12f433b8144a00b1664801c5f30c2d400620e8fff8bfa175a7fec3211ff7142c2944ff98bee0b3c30d4ff7884a134c7b084749feb0c7c2944ff38a1214a41d18ff18dce1c7a7f7c51503b215c27f6c5fd08d53d7e2858f5f0ac53fae38b87230ac53fa62c5808f041d3f9e5fc8d3d06c634fa7f2cd371a8215846a44fe38a163f862958f599eb21c827efc4e30bba))) (q (q (ReplayFast.packedGroup 6 0x33a47b98150800303cc02f805d00b602dc0898001006608140b7815b19423304653868f1c8618f433f82e302f905be079811300be017402d825f1aa633046b780c51c8618dc330872b20ce36743ac816e84bf03cc08980b700621a3c0bd8e830cf908ae21880e6840b1df412f868f01e60db41158033022602dc027837d02b60814172817b0cfa199474e8730840b08ac079825f06da0bfc1be80c50066044c05b8031014e017c13182dd083210c427280e702ae195c16f82050cc218f40748e651a451066079803304be0db411582ff06fa031413182dd02b6044c05b805f014e013c00f8011047616b47b6833d1b1a365c13083d90d461a3c3af42ff80be017400f801117360bfc6a6437d80be016c00f8011171232dc17fd03b1df5098e089803102b6391a12fc22b00660004079805f00ba016c6bf8d531982031412f82dd05ca39cc728425f84be029c11d858500be2eb4301860d09ca12ca12fc05f175a029c00f80111b3a16cc1b7823b0c1a364c7b684e5067908ae01980f302261d8a0b7c15b018a044c05b8031009e18dc31c863d0cc21934713867f0e56039c0bd8447086213bc08f84a8806700040798113016e017c02e805b0036004409d8143027a00cc6a98cc118fe336c0ad8091026607bc155816f1c8207fc6968d611cca062c736416f803604cc155805b00be330402e8d531ade390c00186371b1e1a347d88f831ac100ce0a1813b01e6044c05b805f00ba016c027801106da00cc5c48ca1188232dc049809107820ecc0f78efb197e329c03c83d31c8618dc31f864d0c6205bc1154033803604ec079836d0f4e04d40a1800100be017400880331ce2317c6a680930786017c02e8bab17361832019c15b018a04ec00d80f306da1e9c09a8371027a050c08980b70062017c0278b7b18fa2e046408bab1df631ac721871b000618dc31c826304be31ec3308fb10e56318c03b80330d76193420c837d0a220bfa5d5c01f0022137c5cec43b06792e3626f83ca96f700040798b7b0022024c048858b003604d426f805f076640bc3064b7b8022024c048858b003604d426f905507891e9e09e813b00be00445c685b919b2414c04947858d1e1e123bec00101e6044c02f8d7f0cd31a3c3b940018002056c02d805f02b2321402d805f171202a420685b117723ae2000c0f3022602dc01880a900be006c20685b107320004334860d09ce137c09a85b90ef91e1e72a8e428cd3017c02d85db0c1240a45c48ba51702055c06281430f4e0c843c34001815216c4206811300be016c02783bb075a0ef430685dd0bb22e245d28bab06de01e45d784a90b6a16ac2238b9d17620f7c00043fd877a3ae2079c05900be016c5e88c131d0e03cc5f4815b018a03fc07886650cfa19a4318866316f630bc05f868f02f604ec0a183fd17791a3e27f82a287fb016402f805b17a2056c06280ff01e219a43188011012207bc1fe8c1d18090ff605f805900be016c5e8815b018a03fc07886650cfa198c347805d17fa006c03b818f1c6607341fe82ab02f604cc09e8be096f7016402f8be9015210345bd8c2d006e00fc5de83bb184130b61cc864500b2017c02d8bd1018a01745fe804f058e2ef41dd8c21075a30746168c0505f21aea60ec011012207bc02f805903fe302c05e822c858f050c1634b7b80b2017c5bd90308d7701dc0c78628858f02c404440f380be016402d8bd1018a061c16e805900be016c5e882e7183a059c02e8bfd04c203cc33486bb058d41d62728f48a0e71fe424c87fca0e300dc0a080e6a0df196c338506d82863b6a835c03701621e9a743c05900be3a1c60950698ba2110a833c44b0902121c08f88149d0f111c02c805f0ed23a1c618506589c6418e20e8442a0c3017c02c905f97ce2fac1af8be8a0bb016c02c8bcf20b70d7c5ea505983ee022a35ec4f10d7a19aa82bc0a908194156814860ca0a70f043a950518a7606ca827c0a9209b103481487a9207d412e2ea85cf08e935d68258c1306de35d2825c36906c23042000c0b90c9a38cc31b800100c541068208369208b0d9c6c350419b0240d61b88d7ea0672ebc1b78ba4a05f2eb41b68ba4a05b0d846055029803e00442ee85db06813e1e2fb90349da733cc1b38cee99fb33ec1b38cfc9d2f176c2c38db29ce709846c74e7180be01746aa902d1aa5391669783711a593646300862f0e8533962e885cb08e1333e03a813e986717e46194c4b89c63d2261dc3ab1d7130a61dc8eb88a0b0d8c6bc434f803e004474b42a38546016402f834f1826016c65781010a091e9e0a187a68b7316e4667814118a516e60a1813d189511462df85b908a12f7e2ed8fd2869f14141a7836d06e20a8c08f805f00b6044c60d818102022e246618cb7096610e45ef84e5184714dc3064c1b80be016c0808c8e97bf177400f8011030213942218bdd8c1a160c19f4bdb878218325dcc4df10012de63ac864c8d130e342b74505823e11763108778869f047c1a7849909361de21a7c05f05460164618805d17fa016c5e883fd0802047c25884470a0a2fa40c0818705ce30740b382611ce62f840a38bbd00e6031472242a386be0d9c1b283fd07fe100408f80a900b2006c3448c27182230a45bc8bb9069e13e4223845d17b62f7c09a8e1509ca40d430685a705463e1c30c4bdb80b2016c5e7805d17f6) (ReplayFast.packedGroup 6 0x24c3ec4033806612c2183c101060d0c5e2098436806700cc08f430788ba1dca17fc03720d90b8e0b3803d176e371a02ac64305f60152151c4d10269097e0d7853c84b310bc2eb422b828604f4627416782ce0404000822b09d6113c7cf8770845708ac0b38101023e1de2115c167020218843b942058ed2007c008822b178e0cf20b3c167040a0002115c05f00b611b462584eb023e41cc246849310290816082844d00be016c3b8846d09d61dcc08f84990ef1059e062800100b208140b38bed02b608ac1ea8347068a0f6c61c87770ee203c461b8c330cc6097c3b78645184e0c7401f876d058e0eb45df422b840a01640b3875517da08ac02c8bed0cd230e2115c15b00b216d460780bd0b5619520b3c059007a03141028001045630e41ea818700ba0164600804f05d60b9c6078c1f018209840b387550d4508ae02c8b7d0e75081602c8b7d000203fc5f68205184e0d7c39d8c38840b016407f8bed16fa007c00881810f5240f20e6c5cd0baa0a1201ec0590eca00f40e68101020a30620e6c03d0002016c02c8bcb06d232ca01ec76500b2000402d803d17962e141b18367195a0734658403d8eca040401e805916ee1d943ca80010f460d7c39d8c16807b017402c876502022fe45bb81cd182e08ac5f7818b007a007c0088259067a0cfc21d8537040909663b281010732096406287950002016402781810276139c10283c307622eec60a80b501120bec32e4231a07e1032115c011003e14ec19f834f087600743cc820580b21d940808b770c1900f602c876502022ddc01b803f007a2eec6088bef01e60c1a0e6cc2920ad03ce00f801107822e72053c33d067e10ec611408b875e1832019c44f0ee1000e0b4844f01e10006054805f00ba016c079800100662e8469f8caf0202022c3d78d7f081a16d46b280b91c8618fc318823105ba000c75c408b81e600cc02f80310002016c6578101014e35fc05d805d1a7e013c0e68d8302d20f5c0458d651c862de431b408b806603cc02d805f195e040406280310002022c0538d7f017607346c1816907ae08145d082e90f52061409d822b01e2111c5e6801f00220d04131c55b095108ae079803300be00c4000805b195e04040538d7f017603143318dd11c4e18f40738e6508620d3c68c420580b6017c657805d1a7e013c13d8d7304c21d6c35141cd81e6016c02f8033195e04040188001014e35fc27582a30f55029e02f80a9039a31c42da80af00c6359431c863f0c8a18c411882dd1ddd022e079805f00662e84000873b208100ce00080f30152017c73c8033014e022c6b88371209a35ba045c0a7006640a400080f30062081408080c5011607347388e430c72389c829801f0022024c19e813b0455097e00f8011045b0ea46dc80e99eae0cf2045c205020202e4018805f209e39c472186370c7219843228683045a39140458c7f06e23202045c18b003e004404581f7073206a4293833e8117017c00e80890116050482c81ef03e603a466a8f731a1d08b6008801d040f14ec0da4205817200c402f805b0022007466183710236330403186390c7e191431881cd188208141cc808b03de07dc8288c98840b016c02f801f00220cfc29d822d03ee32620e6d029002206ee7868eb8814f00cc07980011cf2017c02d860302de1d940808061194e32643a78cb5037631040c080a7028e031c64241bb80b6017c02e8101194200c4746818b0d4205f416e86470d0e3ad40dd40a780b6017c814873b1982013c0088181028e029c64286750ce601d40b1863101420f4c1168cbf03de0ecc04a40a780b6017c05480a7009e007409d8147190a01d40b18ee9025604a465284b50556406c0f28cbf03de0f4c73d869e831f0f0c19f417d83ee021a0b7d029003e00441a7853b08762f72074c05f00b6326469180c501d100ce00080f300be05bc01986031b8e060425884e520c505be02f873b0bba371c819403380660dc41b78d92806736541b68d9c8007139c0c2400181e6017c0008cef006633ac001816f00be02a43d0840d0f560ffc681416f82fa081c02f8b8f0c1a0ef41e0816e82fb017c5c78011012202542738efa8007017c02d8c8f018a01746738c1b0062013c00f801118a601cc057800302fa191c043808903de0e640c78cdf1cca062c31c86291c4e0c5c0738cfb08620cf20c7c011003a06ba0bec00300be314c057805b191e031460d80310c76196c73280e719be10c41a785b502df33ec1b68d028007017c62980af00b6323c062805d19ce306c018813b0b7205bc67c8167000505be00d81330556029c02f82e51f6233a4731805d00be339c0c780af00e6013c00f8011039a1a44349863b0c561924732871519be0e6418b8e8919f500ce02f805b0002323c062805d19ce03cc60d801b1c8618dc346866101d233e4019813b02de314c2dc8fb1026633a41558f8482df03cc000805f006604ec60d805d19ce390c31f8631017200443a880908067017c02d8c8f018a306c02e8ce71c8618dc33080e919f218e43418e270c8a02e4018804f01ce10c40198d0302de33ec18e831901121aec6298ce91cba337c02a80790eba0eb4680416f80be007c008833d07320eec0448c528067017402f8ce70172007c008801d07f60db467e834f067a0d0466f83990a4e062c04481a918a607bc0f883c10122)) (q (ReplayFast.packedGroup 6 0x20416b82d5015a2e147848b89076a173c2fa8bbb030a08441618f7b054238dc25487330c46189459e87a1113d1e0e00d84df0c1a176c2e482bd16f63abc1c2808105ae02b43f287bb0f06188c40a47838f06038c3ed47bb8f76188c3e145378a6e186a3a3c239041a083c5bc83b50e8e0e5c2e48029026a0b0a5bdc4df070a020430682390b92083410782bd011a0b2c056801d036922762d58616910717d42eb486f82ea05c444e43cf872e0f9c1e747778eee23d202ec499093a220a00dc01b00ba2ef45bd886f17831dbc3cc4bbd96f62ef40e4837710de40145e085df0bea17dc5cecb9d0c42188c53e8ad915da2bac11f8411179314345234b9d977e2bdc3128b5b16d62a8c209850d047e291a57bcae715ee2bbc56f8a8308262e725e3c23f1bf92f060eb80a91e12186c15a8fa2977f2be43128b6c977b21bc5ddcbbb0c42188c51d4bbb94d618945214bb9803206d2054c01f01512ede273875e815302a41cb4bb585aa17dc30f4bb18dee1c7a02ecbab0c3a087c0f6802b072e102c797805c97570fcc11081ed00560e5a5d0c0cf02692e766d3823f0a1a37f25cdc30f005217642f784752022091c07b486f8bb217b430b83f3072e0c3c188886e971f10a42eb4b898bda3c225c3c4131e4a381421b4b859c023c22437c5ed0bae0ad430d48298a122da2399c4b10e6608c443780e310512e067a5870a96f7075c040823916f20e5c00f80ac96f3102c5bbc3f30b6d006e00d808f070a02045bb8b7903da087c110861c96f300740c98f3704252dde26f81311b6a13525b9c6251671291e38387290acd22e60c9853c900329743128a368037006c40048a794821894534480189be1eae26a87a98b8e18323d3c1ad0a791e8e38387288f4304441184799967a188c56747959622188c55c47878c462bb2088c111110211ec44b478581c2038c416477d9eba14aa3bbc17310e91dce1468771853220e23b7c6250c422b5a3b6c48d08f2291a3b4c5ed0c351d96246848f08f22c1a00dc38509be006a3b1c1930369006e040801b0ebb1d74306401b843e3ec400d80ac8ebf176c306475d8b86186a3adc48f08f2297a3acc48f0922218a3aac1631c450bfe05882fe800b02ec0024753863e3fca3a8c0b71d25063e03d818e8e9f031c83840398072416239ec28719fd0a6e14d900c8e7717748004731816a3b1a395c21901591c6e05a8efe8d1702fc345438387be0e0a38ac02f0e7913be26e84ee827f0f4c09f42c7806e0b1a35dc57f1fdd1a8e2708fa68d4302bc38a46938af63d0a01ec54d007915ae2b58dea8d1f08746d746878b0a15e42c18669012e025432a8019072919a633480948d070e4c1c8841f0606110a33ac393072200ac1878f3d03d519a600b801903ce02ac1c8465d8c16185c30e85cd0572135232ac60b0c7f04c426a85d5058518a61fc8221015914de2e782bc8a23069c0fd44ef826205f223fc24704f91176381852a88330b3c80a438b842e07121bec027002a06d21a7c4f31ecd0c1e1918fa4845708ac62b8cd28463410c60c820582062f5a088d043022204745e54111a08604440858be483670b0c0fe8dd883530c8c190898c80c700bc031418f80b237120c5c193036505f620f84d482df147c0164167860236da09fc2f907360dfa079c54f203d029e0cc8de280c702bc7c8806280bb3c3c16d405b8afa14841c5856e80ab229c45c81a71151013e0278acf08fa2bba027c47909062b5a01ec5cb0b8a17440cd8217038100ce0248090802311fc242848b16790006054805b000200cc008803d06d20d8c1b38b8b197a33243d48230807b016c02c8bd706c208145e7401180b60164019803d0002007c008804f00aa2dcc5e1873b030e06040b382dd05d604ec5e48dc702de10ec5e2860d0d4214dc0c78bb480ab02a400f801106c60c1c02a840d014e059a02ac363060e0d9c02e8eb906c60d9c02e818b00a9017602d84e700ba0604648405d860e016c39d83b9191901561b183071d720d8c183836700b6059c6488c4302de061c0c08efb19360b7409d86a11951013e02d8033000201741be803106c60d9c089830702fa0e64079804f1d72328c6218efb058e1e1c654404f87320c1c02d804f0c16137c400805507720eac61f8c83197201cc09f405589c60e6402e805b02ce328c6218c87075e0d3c03982c7018e331402a8c9a81e705f40d480f3077a059a0d4c363060e3ae41b1818b860e1d4c0b3417d86c60c1c08980b706ce00c402d80a900ba007c008840d02ce328c19e833f0876149c29d8efb193632a40c58e650c721914341817d03523a94621437d82da00cc00080a900b6016400f801106fa2ed40a18419081a059c5ea833d0f0a10ec0ab44198066016c02c837d176a050c01b807316e605b4000804f07320ec43c28bd50b62106426f83ab10022f4c5e0813f87b604fa20cc05900b62dcc30643b189ce055a1bec0590066016c1be8bd50d1e1eaa1bec05900b62dcc05483fd081905f60a1817c860f016c8148b8682cf016c82e836306ce32ea019c167007a00cc3018306868f177418cc5d909650b8e271844280670b8c0b3803d006603fc18c4345828e024a18cc603096202a430184b3083a110c27284e303021034830403385c6059c01e80010066371c02c801b0022107422184e509c613740c08763026a) (ReplayFast.packedGroup 6 0xfcc1c940a98fca401400f8dd506ee284c2c1801b11be02a42ec85ed171236cc30b83970b1a0c3c18885d7047a2e6c40087a30a16158c39486a90e0628d42958a57834e24ba51ac62501c6015448088e28f471e8c31289848f472a745b18b57169a17ac28684130f4520068028377151e200451d8a3d147e288c51c84111b4e142c2f48dfc8153007c3f28dd5015217d4784839700520c3c491491996ce189457a40a9946a007c509801b11be1f9480280a906ee2e741cb8b7b005616342ce81e7170a295c28585630e5a1c345df80e3122624846d3891894af293c52b8b6f0bd22a925cec5830f412e162c18db30a6e17247d14b7b8152020430e8a6d85ae02b251aca13003e006c5dd88df859a187429b83f30b3a237c1cb401b8b06007c05480810e66006c5c28f3694271f94802801f06ee0e4c1ca80ab07e63c245c4802b0c3a173c2ef85f5059a2eec509858503ce0b0c0918a570a1628d45368af70c4a2d6c5518413178e3c92536c6210c4611f456c4a35946a2bdc5ee862506462e1c5ad4a358c42188c5708a351589295e5278b670c4a2bda527c6210c462ba251ac323170d284e00f839317120fcc30e82cd17760e54015801906ee2ddc3f28f090bea0b342ef85c30b9e2e2405590050476183427481b5142608440e48b9c9427052c0ff82c293d706fc2aa49db9c4a3e9245cc519117124a62468321086d1cce2738732924f012c1a04925976e1cca481c3231ea923c619188e794da1bd421b401b8e66006c7f448df8056079a46dc25f0f420e5a466c0ab0475195601381e6803f007c303860b0b0a16042c186550fca0adc47282cd200a1a1c4658b451522284c5a088f115ad232e31189eb15a22b4c53c86e3834e08fc1468cca8d0f296c3118a348cbb295c12a4655803e160c2c085850c16181c1bb9005056e239416686550cba1a1c07189288d0f1b8c46d465d803e16142c186550c1623941668607056e1f942c088cb124e1a1c32e89251206239c47d81a7060e19d67e689008cbb188c46f88f48cab182c32a867507e61972343c6870b0a182c4ed8f511199276e2c289d58c4618844f749278c16239416686070b060adc5dd48cb803e182c47282cd0c0e160c15b837701c6232a491c0f708e9232e2c185810b0a232c6168a51184629ba472cbd9010218741f98f349197232c4ef42b78bda1da45c486170722402418784d5056e175a465c9db13aa0c8c6168ffb059a1c5c29b87230ebf0724794463f864614a200fc63f09be1d7c00f47838c4a2cea00fc63f09be232c5bd87831686163400f837711ca2b4456a877d13d5239631f88cb0f06007c4d784df16861634757837711ca1df43118b408efb142c0d3877c91cb188c50948cb92921e0e31f84df0ebe1e0a461c50d18391e0e31f84df0f062dec3f29005003e293c46188db1196248c47c892711e22392461c4df168616343c18b7b06ee22a461f850b0ac61ca43818bbd1ffa230a61fc78311ea188c7578924949f18fc0718a4e986f1aac38e8f6a8f471e8c2b14c1f847e30762f4862e9837278c5dec1a71f812d0e7008616949f137c7578a4e951f18944a74a4f96f62eea508c29310b91fae00087ea93bb08fc12a48fd8926123c47e48cf9546238450f477d8efa158a462c5ed0c2d18fe00f8b7b0d8218fc3f29005118a233c5088b43151e2cfc56a88f1834e14247e88900919f2dec4be87e5119e189450581a711e21aac5468901847e0a2412a48f18a162ef2470c23f0512069c12a48cf8c4a2cda462c01f16f61b0431f8a350c4a2952360c25f183918fe00f863f16f61f9480289dd119e1b0448088cb124e239449188f90646069c284823f05123d6429646c18c7e2dec3f2837718361b0447a88fb118223c428585ed034e185c183858d1fd51b061bb87e516f618fc60d862511c2142c462832301c229b441281a7060e1c5c39185630b1a185c2ef85ed0bea239c489823f08221b02470c63f1235231628588c511c2240c0d3823f051217b452782549837188c47a88c111bf23c460d88de919f18fc5bd88cf0c4a235231fc4e10c7e2e1433a4a71874a3fc429649dd803e038c4ee4a6d8e3a3fea527cc370d5527765bd900506ee307c371ca4f13ba29b45388323010a14243714c1f86ee30fc62083231886021460f4c4393a618944ec4c41946618945264c3f947a18945324c378e4e30ce30b858d0ac530b63118a33147a274c611c0850646307e1d28ff11ff530763d083909837069c11f828d1eb20c1a31fc4e10c7d3056187900e977b1c74295425f8056006412f47a181561e82371c3a5177a1b8a5e9c24705920afa3d0c23b16ed097e188830304bd1d1e19e853c8993011c049401f81021d1c26487a11d5e132c161824d17120e4400f80191e6e40ac10647a18f423052479c6210c4623ca264c74717a6132460acb7b17812f5652d862114a92f4e3a384c90f412efe310862317a51e863d08b7b17a91e1e5df86210f0d2f565dd8bd501c62f86490862511f52f76564862516552f56311862117762f4e07188f2977b1c0c2944b7787ce2dda3a9c3ff0ea52dee166875d0c36132c5bcc5cf1bad13262ec85ed0ed23abc30b82b50992402a3f2c2d50fb717dc30d47bb848e3e023d5c30907de0e423d0c4e10f0704c43d5474789be006c31f873380361e0c05487470a6e)))) (q (q (q (ReplayFast.packedGroup 6 0x3f5c2088c1d16951b963108b730dde1d2c658823f0826189431089d106f61b9455e82cd0d622c542f4850d18fd1d2e2098aa7150e32b466d46ef8c42038444644938f963a5c65f8b7309262a8c5958b1119522d6c5b6823f063a1bbc6588316874b0e940fa85668ddf2cac1bd86ef1c0612ec275900511862daa249c9bd0c462dcc2098493168e08fc2f2828d0fd6104c3118b790e960c7455c8c7f0aae14345864b79961e0c743a5c74b062d2d1e2098ca715422a1453e837b063a2d1621b8b870dde048c7018b7909d612ea249cb2915f62b145448493059a08fc2f2828d0d622c9c2868d908f973a5c65f8b730f962f7c67486210ede1ffc5488b35168e2c6c166823f0d622d142f4850d18fe105c5988c1d8bea03bc5bd8c1d07f205246fa4c7f86f61c1c3848c7e99d32dcc4d44ce788260dec24686e5863a0ffc3724c7f98fe36b266dc31d07fe0dec372c43707461b9437a4cd9882612f266ac09502a9334e00b802b067932fe2ed8cb9977e1ccc2fb82d5048e1f9480a859b0ad613e423285d6996b176c2898f7e8d4713cc3514cb19962328a508c48f0fd7124c24b8880852325041488a108f971fac3e5828d0ff932c62488495162132b6551848d150d32a65ad841316791d663ac8a4b14d6123452d475999521d6424c8a44995329242498a54994f2a342498a84994b0a5c41e4ca3913e221c246889490b7324442d885d0522218a650c29713952bde57b8c2c991f317c15e41e1803a068c0f080ac8ecb323c3b2887f112a00445984c8f994632846474ca3965e2cf42438afe994311f42498b02993701f40118ad2992330fc434c8691315323e588847b16a1323607c827a990f0d246604c858bda0b345bd8c6b98d63832641c39319030fc41f988c498ff12ec63dc12318f510f6258843c98fb0afc160807f18bd31ee2758b7898e301f403f82c098d70fe427c487f893a120c24c887e912f1074441412d91be04b4635448b912e122c24f8b02912f2204243889698d703e45df4c639436394c50b4c5f849a093c0164c5780f23e3a4adc83d0516256a629ca81051621da334c2c10cd2061c0a94c4f85820afc03f85cf1839248e6ea892296f32de45bd4869852e21a2621c2cd05dd21a6144829510d131060c38150987f0a3414c829710c90f3e1e783cc985b2a8c1448aee984708540f34c1d859a37e41608be1844218625e3c5e30bca2a4a5dfc24705aa17dc56a8284977b13e41fc8618976f02ac27c4b9d848e2ed416a85f717370af42b585d6970b039c714817a96f70b3430d4867851a0a644334b7389ca2f7a5a1c5190a26408257bc28d052e29f257ac197035d29e62f88247057a0afc053812d1215237e12382d5057d20060e48733848e0b5415e46fb8e121bec6f446e386060e5215bc6fb0e11006e00d8a7907261b8c15b8b8907260fcc1f381b30f0d0ade00d8a790dc6237c400401b803613742ee82b70e6522e62c18eae8e67006c26e85dd0e661e1c371c6e300362bd47ef88b895eb1b8c00d85dd09ba0ade76f82b6959b069c49c46e38dc629e41c983f30c3a0b345668aea919f233c5774aeb931618944e54ad796b61894573451f8bf6147c2eb4ad5814e0af2569c2c3057e087c0f34acd8dc6006c5478fdf07260f9c1f981b311bd2b2e1468966956b069c49b4a8f8c4618844c14a799fbe006a51ac5831d41284e2e982bc924b121c5a646e38036177426e86e30e671ccc30648e5847e0a2c12a48cb8e061df63d0852c8e670b3447246c18b021b02371c01b0dc6160439646e380361ccc3718bbb1196249426e8a130efa27d2509c4dd0c4a287c3bec58306ee2d0c2c6877c924b006c27786e317c2006c20f84dd1196142c39986e317760ddc5098ac9124a27d2509c01b083e1374465850b0e661b8c5dd83770c4a287c5958925834e02143d08a7091971b8c48c47a38bf2175a371c7331776188c5278621200a1f944f78aeb0dc629f23d0c31508851e0e12382d305791cce2c2801b0e5b1374789425f89ba107c054c04b0885006e054801b0f461e0c56a401f8b02097a00dc7a30e66232c00d80a9003e40142c187a1072e37541bb89250b1a2e6c3968b7315a51cb628685630e5a1c344d48625159a369c56549258b061e845bd47339196160c00d85d90e661832465c01b003e22e65c48392914f176412385f10bad006e3d1801a8e6b22e40f34687882e281a0d9c5851e5d006e054801f0d0e40143f288a715ae2b4c53c828d0a1a08fc46581b300361cd2465c0a90fca29e411f900515a61434146801f0e6a006c46547358bca2b341bb839307e63c2430e85f5058a2b2c20b87350b8218bc38686330e8612ec132844b0c01229e05488a691f3069c33ac6751f81229e311862516791a1e054868690030e4c5c48786815302a43d1801f100217645c483930b0636cc453892501c623e2492c6251391236e11f8d08900302a43c387a3803e0b3446f861d00361e8a118c41102230c847fe8fd50e3d02a600f80a9100206cc00d8393171204420d9c58111b504460548801124a16042ed87e5200a007c1bb8393072a3c245bb802906220c0c30685cf0bbe17d429e84e901f60a8471b84a90366048c0a4811115ee2ad4310823110e50446311862517ba2d6c5888111063a2e1a492c55b177620062c0801f059a237c30e89250f47) (ReplayFast.packedGroup 6 0x2a1218dc23f051a364215bc41108fa29a4473832114910a260aa80e5023e29ac070889e82ab013c3a5813101ca04b408f8b3b167a282c5978b33151a142c5e3841714aa069c076c23f051a3422072c04f025a1d2c0988123023e04ec31080ed01ca0554070889882ab1d2c098812302aa038445241558822142c4e18e530e121c0c6b28c1a81db18840aa8a9081cb297c53187c50f8229cc514875b082213b4729850b0bd60a2437982b70e120c6c19280ed01ca1c1a2b5cd650e11013e08f804f0f0e1e645dd850b0ad62bdc3348623178e27bc56c8a7d034e104446d466996a210440f0456b91be04c41d241e19546363c467404f823e15ac3c386210c4a2eec2858adf13ea013c20881a703c20e94541823f0bd617042ddc6ad10d209520f0c4110262078446f8ac915060c8c11f85eb1fad15ae08f876e874b0b542fb8bbd0fc9078677285c90262138466c8c9b1bb20b0c56980a703420782144c5eb01d632fa0aacb31166a22540088cd4823f0a242f781550e960b345bd807d1c1a382c275811f1e690c1e1bd8a22851305543a58131190905560aa828909262712144c49302aa189467c83070d4635841444307892605542ec856b0c4a29fc51e823f19f22b1c5798adb060e2b8c1bd8a230a1a156457843078c4a05542498adb060e2aec67c8b8709ca17642b58a7f0fc61f84098841f09de136433487ab10ea340416b855901d62bc47358c86860f124c3128155147a2b44070887485132b8c63d8ad082ab05543518cf90e9a1764249856b190635843e789391ac20e941448683034e0cec3af83070e421ab42dd8d8c860f0c1c6f1475f91862a62341cd61074a298452a833b10da16ee191837b0362349a1d2c9ff11c22c6452681a70d5621ac38e8fa48513142c4f78ac514762b3c53e8ae1034e0c8c11f830710ba1c7c23b86f7062d055667c85d90e9a15ac0aa8a1d15da2ca45348aa1161e069c18f875e82ab33e42ec856b0e9a142c341887702aa276450c8a1513c227dc11f85eb082e0c7c31787171ff505563a68cf90bb215ac285868310ee0e94272828915322894542837b034e0c7c7d28a710e2e020c2dd812302a90a263a68cf90bb215ac285868310ee124c4388c830511230e5308dc7034e240433acfcd1f490a260d8886d0cea0dec4a78289053e346a33ac67514c121de4ff88e1163a2a245908daf149921c628589ef158a28ec56c8a7d157221c40d385eb082e08fc18f89da8d070e9467c84e50262107c27784d909ea1a0a436c1a7129d0e9667c874d0bb215ac1d287cf943a2bb459d8b2914d22a8419181a70ebf2404355871d0f9d0e9646184930e9a33e42ec856b1906142c6da81b10676268449c886b0a161d7c7fd87170e3e1c8c373886d06f60e94693486d969211ec584475f90d6142c4de875f06f608f469381a71b0521ae191886a856f0adc25e486b86422bea42ec5ed0c0a0a1c7f0474d8c4a21ac55985d90ad6124c6b08a6d10e2320c6808c6b058a21744f98a8110ee290456e8c53034e08fc07585eb0e9a095242ec6250a1621b41bd89ed10b9288e2f5841719fd27b60d8829f12b6295c68d485d90ba288c51b8a311bea03ac1ff90051b823312436ca77158228cc2f58417047e3a7c4364871958629ec4f68ae514722adc0d3850b047e0c7c29687210d5a0954145887094db21ac55985d909ca1834098841f09de3f2c26c84f50cd22f645364df594621d4c51f4ab390d6139445c46358c6a1c5a435c8c31bd633e431289890c4a21ac4c084130c4a313c4788ab29bd718944be4de982621d2a656c37b1959378e7d2831f15fd23865268ac511c22a226c6cd8d14a92b561238ad508fd371e590831f161131ae63587689b6b2ccc52a8b2f151a36346d7c4171b1f17ac11f8e9e9b1b282c56788e11519360e5308a2514ba295452484170bd611ec1908fd69ae33594465c40f1195359611f85eb0e0d35862728d23883a129c21f4d0f81ee11c236bc6d70e3d34067bd80fb004e093c5694cff9bfa369a4adc95b052a0a2441c4cfb9f662b4a67cc5d91dc933ae0d38fe290d71234248886a99d308847064cdb8aca142c2868af099b313d41c284d699ab03ac2f58417197f13b472982b7856e114a656cf25200e158a4f4c02b085d1bce3798cd887470dec1d1486d90da27a453b828b194f069c4ee4c7b958e2aec6738af2970f2b1c1ff8aba86eb1c7c36b83748ebf0dec1918317170e1bd409187270ebe0b0a627c48d022131062f68fa08df7105c27686fb1ca530ce186835c8b77380c39185ba8927156c2494c1d97ba2f563118ac496f3126c5804b47815608845a2c0ef09f21872591c2b71b4d2c361f8839294f3109c2eb46cd9c4e1b32379c7090de60c5a461c13109c231023f5ccd5009205523e5c41709da37a22ddc37b1b5a12fc2dd84eb0ac616344624733814e09be13782bc8ad7091c16a8bbf0e661f947068a790ad6119444144938dde124a3a5c2cd189d1bbe2708bde8dcb0fc41c8424589d630ca072c2451d4e0392132c23f04c9124e74b8b7309261d645ea8bbb0dde188452886e514951bbe5268a4914c229a418e841306f62d12372ca6314e6104c66d44c18bea2dea25dc4bb18f61302249ccbf1d2e1f2c24986210dca2c2c54d8b61100e2b5c5918809091a0c7411f82cd17be1ac45af85e90a1a)) (q (ReplayFast.packedGroup 6 0xa4c42f412d8326383a053c621003a047c249804f103620642ee8a6f12320b343a581311dca03943588b5d165a17d42fb8b6f06f62d4c552850d047e288a00ec11f003a173c09680a71022204c3c380e5859a0912053c483009e1394096801d048e173c11e85d5014e039418d82cd0e962dec0aa80ef00fa13dc4338443062a12fc0d387b71e6912fe33a82548637120c31180e50a1604b400e82470b9208f408f8af713de3b940d38c1d04aa1aac38e8ff50f290396053812d003a173c08f87bf0f7a03945dd40a7890604b4098874b0636029c2dd431b82621d2c18d4483803a047c0968a6b143e069c1238aa3102a205c2e7823d090612fc1668b7b02aa03bc27b889f051602b466585a516d512fe096811f003a29ac50f81a7009e139412385d5119e1aac38e87a11f49120e08f812d14d6287c098874b014d04b6310812d023e207c00e88210b9e120c3c380e5859a2dec0728154890704b408f81310e961e1a15bcb0d124504b6310850b003a173c08f804f056e04b424182cd0e962dec077807d024613ac27b858d0a3a15942b19007097d15962e78b7b09ee0b34077837b1fbe1fd479a451d900e3cd2241c6a3056f00740968de903c3173c0aac2cd177a2dea096c11f063618944fa80a7803a08f40d38247023e32447f1401d809e17740aa85650906029c00e8a1d034e013c0aa82b716b2047c5b68b4f082e178c09682cd0d622a845b4850901d9007602781550bba15940f0850b014e013c0aa82b7090604b45e3801d142a28644f08417047e3f7c63f89fe874b2e046d6401d8906078405388670906069c0278155056e139464d811f059a0af40e48b4703ce00741d2856b0d3207e411484ef854a0bb21d2c5cd048b0a2430c41e1814e047c4e54155823e1e1c02782b70906029c27285dd023e142c0f0862313de2b8477281a7183a0dec1d2841d0bea055467d8af704890e963118ae1074a2b6420b868283c3142c02782b70906029c27285dd023e287c0d38b5b1dca2cac1bd81e1083a17d40aa8cfb185a0916091824483c32d6c2858b51074a105c0f0416f8bf2175c28e816e8907029c4a7432d865a110a053c621014d05562ee8154860f120c2478a06814f013c2ee8307083a13bc02780a7096a177465c804f060e107405384e50bba047c5dd8c910f0e189428585f51dca27d467d8bdd034e048c1bd82458ad61c243948245097d15ae38186a904aa16f43be4307825a0c1c05384b5009e047c6eb81230ebe197451089e3142e318c28584170ad5197609181a70e162d5454b850b059a08fc7ef82bd163e07241bd88990ace0a2c32e470b9ca61c2438587270ede2a9c37d88a48edf105c2858d65059a3f7c15e8a8b03923f1a3afca2914be1bec4314307814e12d41d2811f014e1e1c18d804f0bba047c28586251dca2b7c5418bdd047e0c1a18dc11f1775029e02785dd0636029c2b2c41d09df0b342fa8b9b01dd029e18d811f009e0adc5b0850b1696201c50d84e5193613bc0d38dd7059a04b47bd82bd153607240538b471ae2079c39481930aca226c056858d01d6187430c8c9507ea17cc64c854516bd1d7616a85f715a913be027811f056e298a25ecc9110b60a6c521431b809e047c56b82b782620afc2ee841f09de184c67d415589ca2efc096841d1e92117c5ce404f8926013c0aa831b16ca2cdc532875f0e96048c0988b57097a0adc54e44bd88260b342f2823f0d622d8c286870718fe1c2459284bd09ce160c275875c8ebf013c2498a4f02a90c6e3108154856f0c6c09642898b363cd20aac04f023e124c5a08a6f01c2228a027c04f0bea1a8c0aa82b705121d7c3a582cd16f603bc03e812309d613dc18d8779143a276450c89e10a16104c2f2876e8ef31de44088f348ef3142c79a86b10f7a200c3e6880f034e104c2f2823f1c4a3daa3b7c23f1bfd1d7e0aa8289056e047c3118bbb0eb70384439468394fa2bdc2f288da8b77188c4f74289809e05542fa87f90ff60a240aa811f0f310ade02786a302aa17d408f8817143e2d6c65482b70b761d2c5bd80ef024613ac27b8a6b063612f40d38aa30e1208fc3548255050e0a2c3af45bb823e2db4285881714d6186430d858d0b3a13ac6fc8123097a1c2438586a90e4e233c4008564856f055408f8b6d143e0b3416a8aef154623e453541558c42047c49f85bb009e0adc0aa86250d05055615b804f0b760554209811f0bea1d2c5bd831b01de01f409184eb09ee12f438486a90eb6069c070875f050e095411f87d11e691d7e176821b0ef202b23adc7c31e691a0e0aa8413023e1a8c2fa84930fce2be430c861b0d6216742c684eb1bf2048c25e86830e16172439382bd0392336a0aac11f0d462b5c3518809100e17d40aa45bb823e0b34334811f0c4a0b541668a4315f22a0c0d3823f1f8216ec390474d97620c5a379c6bf0c851a0e2858ae71dca1864564858d195919a631289f4864b13dc30b42b78c420ada18dc5f516f613dc16686190e9601f47c38f34856f013c2fa811f0ffe1ff43b78289859a05565bd80e58c3213dc79a404f809e1d2c098812d01ca05541448bc7056e2d3c50a8a5d15262d2428581a7047e0a342098d08856f013c09680e505122f1c0aa82cd08fa104415b832515420c6c3588828864b03940aa8289056e104423e812d178e142c18d88e70642) (ReplayFast.packedGroup 6 0x3140b480f09657134427c4acd959a2712592c6cb0e012c7658e8b25092e127c24e85dd15fd2c962ec85dd0f6d2c7658e85d90bba328a590c1b300392c7e02581b500560d0258ecb1d0bba18844474b1d891e212258cc645058d128e250862109451b0e36586c2961f0eec78f4afb816a29041ce8d9e93c302ec4f04af989ee3c2257bc92101c62cf2578c5db0bba39a2576c90f01c22372541c625150528de01f8a3695cb09040e582b293b30b3470589d91c190aee15d841517352b7e2ee8f1095b708fc7f142758aaa2b6c13a85d695bb116c6e54adb8446404a56cc2c5055d2b5e2c68fdc95ab2fd41b48d2c95a7005c75847758eea00b2568c3f91e312b3e1fc83f11ad92b2e212830e9593137c2694ac7818a056c5c24ac58c16083a31ac041012914a6209850b064614a41bd8634958737742088dfa956f15fc0ef82c1057a174c06a82a30ae9233e28d88ce95272adc549814119992b062728442957716446b64ab782862a4a3ccc5cd0f31113622689e2956702bc0334aa7844207b2552c3e906b52a8e4ad861a9537138c2224a97803201ba549cc51027a3122548c9cd0b76255a085c04315e9041e0858121020d042e5fb810b178909ce0e281c104e6066a545c02f010d033606680f0950b0fc480c4a819f6a379253fc02f00c929f600a8a7c8563090c15841b7809600b419881b694fb00a419f4a7b805600a4128830484c301dc0f8869e84b7096c69f82611ae5096e12e825b1a950876364864a837f02fc7604199833208740df4a79819e03e253bc3ef06120d7253ac3030dc928a62bd8a2894e716141064a71871a3c82112c225038929be26e834e94db0f4c20241b7809606da535c5d109aa136418886e494d317d430b84f314c30fc41c74a5f8afa3aba2cacb770b2a15ba529c4f30f9d030606084048f1701fc03d820b0f15240601880c7027a02dc095890100c9293e0b4844b103129161f0902494870f54226902480b301647354a4187b60bec1a54a3b818e056409541a183d207940d0856e8ea313f40af87509473033c15146598062196251bc2f706c210d41934a3187ce0eb40498019071d28a628a857082fb13740be46d58de21b52083c1071939289e28d89f488a7173c2e681311e563cfa20dc0c50836114a510c42509e611d250dcd3f089e351a50cc5d30b960a02317c2410c5d285e2c98692940f174c14249ff8b1241a429e49f793ea077c50949f58afe3cca002c3d50009278e07f89e2919f15e446745bd89c216f24f9c56d175502ce2c38f46807302cc01c412f89c204ba4f6c4dd1ec90f260828e2a849b093415e43c78792182c1e349e382b620624f0c36d006a0192119c233015916962f985a50c31276e30c8221014e0b0406a813493b33c64176495b85a202b2491c2051832040465949198ae21a3c2aa47f180f602041e647e181ea11c4403846e8eeb1f143f0476b8eea126424e876a8eeb1dd424f87f0920319bc31c48f9883e108c70a48e7849638523a3c5190e8d0c4e2138312901717f453c478794aa0c5c530470b8422084c11a81ec85370a6c405870b0f0d21b62cb886d0b6d07e60e581f891c3410c8238be491b70cc42108442919f16442b848c38bf22e3a451c07d00fe0b0a3a3c5810e8d21fe6ab8d0d03ee318243bcd5b1ace07cc63b481f8102207a25ec4bd1ab231b40fa8d14897b12f40f881f718cd12f662d81f31a21028e051823a825f04bc25e4875884a3ffa439c01f072d21c600f839090db085410d857090d708540f2486983960aba398c03b0e61219e0c981ea840b0464102485f8156216e20685b69053160428a85ad0ae1207e181802c90370c0c5bb838e8e8f005c01587469033031407848178472084a40ac239041a0bc4409c21f03d920462b081ce861f0c3c1c7480f81f20a022b2c5d50ba61592406c2230381202e3858942900f0fd41ab47418e8209ea401cc0d1ad60d8c6b747fd9da62f92216c4e1085a04bc3fe88018dca13623fec4e10ede13541c8812f1b991fee4cd89cb07fe26923fcc0c502b638ca3fac3012041122e43f848a852f0a5c4bf47e785021f8e06985d68fc317f45c747c584921f123e8c0491cfd1f3e212876e8f9b0fb420647c5849600b23e1c3eb08191f0611281c08f7b1ef443e849d15fd1ef624b848f11010a5e14b894a8f6f32c46518b7916791aa6354894e8f571d143788437062e10445a447a18bfa10a412585d68edb1db4529848114891e662ea827c8f2b09442eb429b93160a6c4284787853620da147c95b1282250c14788368efb17c43bcc24b04f91dbe27084d28ebf090411f8a748e170a6465246a99942260a351c6031af11a661ff8698897b10b426a4291852212f234cc31d091a366233cc68d0cf11a1e2c98570852330fc14846838bb640da33accbb179e0d9c65b465d851621422dec13109b1018e0fb80628b77069c49f456b9a2234c42b08d348acb0c4c62f45639a1a34842b08d1a8a3b0c041ac4493859a0af2241c7450c010c6e191831a874b1c0c7e0431b86422bf208fc2d70b3a1862072c4130d0d029e16b8be10579013e272843e803b007424980a716ca202c406811f16ce013c2ee8a4f0e960b3477280e50d62048c0988b250b9e17d45b18b5706f60af45a6850d0392105c1d240a78926047c00e80a70c422dc2122cacb144e))) (q (q (ReplayFast.packedGroup 6 0x248a183c307142a11f45054d118c422652566cacd129d31560a0813d18a9343603e80ac83f31a740fc480b83e23162187c4cd07e20c3a247c5fd08e233942ea848e8eeb36a4221448f90161dd2008c011091d07762bf852303ba15c2684c1df1cad340650f8f1d1e3518a603f86288d4f1a9c3004cff8036329265dccbb1b8533ee49c8621127d1b5630c8ad10c35055e0a7815709c23852242c44709162c4424288868797122c44c8b0709362d42019c3cb00660f121b9c47b1bbe1b541b94cdb8a2a157266cc3f3203133562848ff4999b120420b84ed1c252d5e3128b56998b17d41808ca906ad32fe1f9838e9977201c6724aed88e60c3c2384a5b809639d244ac0af1e01218e4318aed01ba036c52d4863912a20cc07188629973295c6fb8132996f09b42384a65996e261246bca6511ae05d451e434f884a13cc1a785f5099e11ba658ccb11fed32de4a88295109532c622f84cf1ecd32b62c98b4e995313dc7ce4c9b81a203ea63dcc711bf12dde63d8c9a920305644804ab38bba2dda060c3d9018116562bc8594885b009c216481d87b6207250fc3d5143d04b6100812c865b138c1964a7f815e29fa539c23914e5293e0178ab2820b04145274a458892291251dc13d14751a1e2bc8686902f161440b4ca589ba3ce257cc5f515f1328e2bc8aba93b70b5c4ed48158b0a20521e4c0c507911f9e12587e6985f1614385442d802a10b25a3c2d1168d21b62bc886c8cbb0a3432e4b438a2e2d0a28fc2490a3d1af635e8818984b372c0b383ca819b05840664a8b83e62a2a610c04906060ecc19f47b789a237222b6c2210ada3cb22bbc5770f6e0da41b28361184915de2bb8c2106de0dac6174c219b260dc461045778aee36523f6c7ed1afd088e11181c48daf1b5c6d14ca18b0a2b7a64dcb6b003932467fc82cf053a384422f8c9104963d3a1bac3ff06e932662cc8418986313d47844c1b8b0a08e460d881686eb3fd418f8374976b10542384bab8c061eca3c7c5090a8d187e181878e8aef30c46ce40d7815a13d42d080d70c162eaa06bc4d709a6035c2e685d116f62ed430f8f750aed1e8e28987a2992b2d841864c918be2384414e8ff908320b3c2ac8e6104fe09ec12487c0990f09fc1408223033526ae4d581c504463832642cd37055a34ea63fc5090c7d268e4d1861a98f715f46d94bc3859a268c5bd47378af62f0a10ec2430e6d00ee01d8327043a022260dc1b1036a161472f41bf9d1e3b4208bc117037d296608b8eaa9203044c48045c18a12179c2e049ab8aa208924d1c2ed15a21862430c3df183506a60d488611345224e04181f310fd21864d581a9063a265a0d4c1a9135520c6418889301ba038c43048939126036c52c4c6d8b26106204ec4a10e021b64365867d0696027c04e817a964b0f8427e844906962c942504c6b9d32186a633c3e7071d13c61ee84fd09e1318e08b81bf1c523aaa32cc0c70cb12f1e5e383d5209131862bf8eae98bf16143964c5b8ab212c2629c59301dd1a262be8688989317cc2f6855c965f0e3477a4a2789c622e2351c6a31b31248e2c986188b2f1644513449d8b2e3b8219ac33505c5125e2c58212802300444918497093a2cba5e5c3e7075a0e4a598c08107e202b2491c01116a200442488b3091cf091c473411d92460474082811b1795311e2e685d504fd1e6e2ed879a987f08e41764c318f6e0db46184ae595ca072c0a08510985b196c073443d89ca10f2102c57f03be15d208ec11d0409309e1eb816b0c99307605e865098370be47ca4c0d8092207a5f0c57d1ad92f661cc8eba979f116c2a7c54f1f5d081e0258206978f0d9c033405f80be02b401283568337066c0e04bc5952e03ca5e1c5150a792efe18080f296570fc459545698ad20e5c1c884df09a92eae30b85cb0add2e4e27d83d708112dfe10d8e48824302dc0908064943f0d7c7714a119f6a07b24ebc9750c4a25ba1fbc3f706b9231e1e982f9070122fe18683568fc703443f1488f87ce0ea4206407780ee1942416c3091b6d20ae22f8a7880cf02ec03347bd89a23752329c0ad0512194c78447b78f6e309c1b38d988f6f0d7c1b18c3889331edc3de8a11093e1264447448f905620b424788328cd319a450f4857972a2e4c1d08b7e90a7214c42b88c701c222fa42bc0db01ba275a429c857104a038c4294ba38bb208e415485d90bba2eac58e84b317452eae2ec823905352e7631089c494db0e6c5364b8f80f62db410842918bb20a841488ba295e320dc42180e31045102605d8408880b393c202490d80922bc246cc00b069520c6418890d01c223625c3c4c7026d2e161de87c297032e045c2817702e622b25c2c98302e222da5c0c849107a05d44114a5781aa04ca08ac94314ae2612081d04311c204540818bc296f30ebc2628a8496ef10743d140ed8bca03b25b7c58716dd1f7e31187de8fab072c040807b00fe01f40428c65188e0dec09387d496df138c19987f096db004c01181b496d7162c6d94b67810201fc80e4b65810a0e9a5b1c42509b52d86015802904a12d7e2c28eae96bb138c199906901652d6603f80811da91e9e2c483390f4d2d56049821096a714640d580b2969f13cc717403d9f7600f42b84b4d9caa1a825a5c3870add2d262ee84ae967b18845124b37859e0bb259ac62110912cce02581b481e3) (ReplayFast.packedGroup 6 0xdec4cbc1cb010a31924c9c3f71e0a185a4bccfbb12f1242e2fb890a932313cc26e8ff6931f0b642ce90148edf1dbc267498d8c42271a4bcc1c1042e08324b8c5ff05351e862ed85150f41257631088b68fc317f43f049458dca006a498c4c9041d23c619c8dc29197145c65d48af881602b2407c625130d066e623819a8fe7107423a41a1834215ca3e7c7cf099e2d8a3f3c62115991c3655a894c8e0717742eb46b98bba107c2eb42d385a602b2140c27d05020b4c77846b7848e25e415f4511841a1444107469b9ff20fe420c448f81ea123a34bc24711be0b5433bca790509187e1fc80ac887b0694725416f8fce203a0a9c42702dd03fe07f8ac6811f023c273815283f707ec4788d830879169e2d3872c8bd3093c63d45678af23c52296c20f032e144602381b4887b10f4457894501b620fa21ec98f0bba13946508ef9003a263c2ee84e51df207ec2f68d23194206c421e841f01fa24c4288899712e225744a2883f132226640d380eb0396325a288cfb503d510f64c781fb19f217742728ef91a46265c65084e5126225140d3897112ba264c4c88999131a09042f5852c85772e8414242b3859a17dc7fc82bb08310ac62c9857918a6248c38885cf0b9635b415f41fb95723454688843d11fe0ac44fc8b11155e2c4c55c898f1fbe2bf45258dcd03f62c5c63685e9150d07ee12080850a16072c0fd85110d2e0acc3918123024e159c58583771f8917a67ef8aaf0af21cb45858acf19122c5458385090bd213b420b8676887b344415889f9155e2c4c55c898f0bba139456f8fdf1df22bf458b8a4b1b9a10f46f18a86887b072c2888ec9058a1ac458a84e504860acc09185e90a5a2c2c20f8a6f1aae136430f843c8a5b072c2858fc906f61ca44658a468a23142c35a86b70e061a6c393852d0a220e7c2b342b19a222c445578b130fe62ae44c785dd18be32845cd8b0b1fbe23fc5438afd04862e1458a850905621ae458b837b1bd2090c51146b98b26314c3888dc103650ac65578b0b11fe049c16282b10d721c346f94b85959e2e126f9c7f31616394c6f4cb21160d0aee15d8f6e9bc710644c785a715bd2e1679382390b0a2e126bbc621110132262c985dd0bea10746298617150212125c2c5f30b3240143588d7703660b442078b8519112c0e3108b02923315e42c985f30a3624646514d858396291a6bcc23f19952e6e1678b9a9acf32842ee84e51acd35de09390050d6213ac1628e06998f17d4279861a976f2edc16d434f89e60d3a644ca11041d2f8e27c862902620b02087c4f70159041e0838be319c2043c6444be3820e2f8a36ac2e90da931d66648cbd0736331a639c60305e531be63a8c73073a0e6c6374c739aee0e846394c7598ea36141cf8d789bbf29ec1288f169bb31e044ad4bbd977a186a6ebc4431a4e10742584dcd9496069c4fc4dc7830238e268ac2cd17371ac42ae4453859a31c42298b2195f23452229c2cd18e22c8422982890c312c861668c71051205545a2861d0b960fac2ca8b208eeb18642e78492849f105409a824f1735000600087748c5300043144d0d80023432247c001091d2f0e0008bc28dab000436a49d9800227624d1c001134506fe00081be96630004598416f800205ba24ec001093934560008d149b8b000471a4c0d800230325bfc00116fd194e00086529b87000479d4aa380022a8a0dbc001036d323e0008c8e84670004119495b8002256a144c00105112b460008ad08acb00042b2481f8002207a3e2c0010f8936d60008f3498fb000463e4db3800239da6d7c0011f1936b60008fa28e5700043954da980023cda6d1c0011e45367e0008dc49b3b00047734d99800239aa6c9c0011be502b600080ac805b00040164d8f800236a2658c59303be32c26c6c59313ea077c2e985cb1dea0b0c59586169963121430b452989d614a24bcca7904fd23c64ca862512f111e6208847911e1035e0008ef3071a2cbc65881d901ad32c62c18593071a2cbc34481a10b962aee10f89228aab2aec28d8dcb0aa90d3e2fa8cb1069d240e26f8dbe8907240c2414d7f8b163aba4c7cd7f131d360e14e82cf1c1210626bfc94501c220fa6b8cd730b6d171614686a6875700047e182390b06164c2e285b70c1a102c1d5895b1ae215ba6b9c5990ab917160008ef30b8617145d189230d0e16547c541ed83da2a9c10f86189613328c2ae4a5f89ce297a48ccdcb123107e67e081f90e41121677a84850d0d2b3e00090050d6215e44678acf1f192c063108b0893d715e428d8ca3159e11cc1c7802b13d52af61bd8f5e95732c0455e8621157135c62e58922960318943118b1093d3009c4f44a71800229c47a0838d0af20ae46e285729427077c509820486372c0418d8b129adf00047474d6d965615ba242c52114c10f2e24283ca8bf7167c8014469857204da1aec4690bf60d72680c44f1a011f8e3f180f89a9f0d8c6a74d6b8a8a362a6b3cef9003935961b18d029ab713747a94d21896a04aa3cfc58915bd125e04784968e7b026c03240018f3e1cf40004c0f981240b46074be782122f9a572cd191a161514690469d8e2e1c84359869d15c9356620f8daa97870b346388bc29aaf13d40be4d4b87e6185a69ac6211379289612182411449349e2728444942b17dc50a4d1b998a11c268ac28912b603ba50ac01d05aa)) (q (ReplayFast.packedGroup 6 0x3fe42fb82cf131e16042ed82b303d21cb4178809705c21074139889b097a117c5038c1283d307a46d8885e897b10ec5ef42b385662f4a0f5c325097a07ac2c482130b12176c3a386f083d70c9425e801d052617fc25985810e8e07ac4c785f70f16194a3bcc2c910251dc63bc8c8c897b0c941498771097a1d1c0c08814897b17fc14983250ee21d1c0f584b3012e12f4429477185921faa2bdc2cf0bee268a149c57b05261dc459e4293852615ee4328cc116e621ac6608787151e15ec2c485db0c1a205c3a3814d102921ae660857b08a62a3a2bdccc116e615ea377cb4703d115ee2bd823f0dde33043c3801d0bca155c3108d35135227244d0893912ea271c2098bc88ddf1bbc6604787864a2a3a3acc4e513fd15ee6608b730af51bc66d28c088af717fc3ac8cc10b02176c81b85e50c021d14378862114aa2934524831d0f0d0c96660857b15be145439b857b0bb640dc2c9886b0ade06cc00f832518310a4e146829299f717fc3ac4cf581c62572192c2cd0649130627984c099e70a941794a298b2628a2672c2cd056133065a68621116e036c4244b4d8c42253a44acb4d112931de2bd85930e5a330260cc57b0e6e14546698ddb1966168c63b81e518310aee15d82be84df3eec1374cc5919a16da660c6930af621ac2db88cd203121ae2d58db90d2520a643588288d7b05a435e4cb394521a4c0f280ab203132c65478aea995316ac2bb478b80f61e2a64dc54d0e75152e2a58ce48f1712f43c547998fbe3efa232c5f70f3211941424c978a661cea0d1c1a30bad322e01180250a49311e26f8ede8347068c6c74ac589922b12577c59315de3bd244dc4bd19f5223644d837b111911be6d58ba108dd0fb61f683eb0c392c9e45e89a5010a24fa58dc5ad0c3915562c985f30aa9283e26f8e8a941b077c6458cb0941318844644803832e3c5a10ec5eb100503965068a09141e039410e4abb8af23ef2482cfb503d9169616885a4877b161411a821f150e083c1de85b6913f2bbc30648099012241420b890691331dcc300486f8c422a32432c62112c920863108b269013104c208891090071bf43e5400190de00023fbc5930af23bd42b785cb0fed1fae0c082f085c30b9c27c861a84bb38543f5410985c2042412e886485c3200c44f82e10a09200e4018c4711311fde63d8abb0fed151e1a4854686372c6c18d47f785b6248a13fc5f701f209fa3eac8210f121f5c3dc87f70faa20225e4c1cb06f62f22647c4111fb1322e2e5868699132b4c182852498f736c40dc861898ef006400b85a30b4207941c7857497cb15c42b98521071d119621484651c3e186a12cc30504b12d463078a610add0c961c78a8506491fc601283410fe12bbe262861682e305dc0b848fb9f9623ea1a7c4dd069d0876284821c82e305c4464487995de21e40bb892091f735bc35c487990f22bbc47d489fa0be33f41b68d649067227c4194b418a1e3aa40be4b2d97ca31dc67645478a12151c7b4852a84bb141412e8b5096372c6c5a0831d06422cb258dc31f06422c6a577c17302e22bba44fc89f02ea21e263bc36319dd2d4e5a98be4864b168430e410d8bea168419241098a0a04340844c658a7615725b1c3631a592a263108a88943b188450e42b7856e00a41ca48c396c627420a9c8c302a600b2623c36d06ce35a2559c51b1565305e01483409827160429e4bd199923e645eb4b8f966a21423f6c393161a3c223d7c14d05e109d62ae82750d6119d65c78c168903304c5fc425d84ba19d43d784808213417c3f681090903416c5e843cb8796122c2404bfd89c60f325fdcbfd06c22fea60cc737103e3b5260bcd81208a3062609cd3f06ce350a608c23705ca079c15e4c0b97ee34cc1b38d2e981320541668e389803188449c4bff9a320d9c68e4b5396a633ca5facd0b18ba07d469b4be785a2194a5cdcbe718012d465a88b9a97cf35441b18d5490ef21dc6598d8918ee36046c38d011af52f1e5f98bf506be2fc25cdcbff17f60d7c5fe4b5196a20db41b38d4c96a3353c6a9489998120d7c605410d821a1ebc33a47ed97ce19d23d7c36d06c63302282c7ed0f5e141460b448196a2126c240889896a3227c2448b50971f2e3c60b836518252e3e1b490348b0f161c78a4b859eee3ebc4624b63934a0dec4e148db91b635ea3d7c7af06be30425a9c36d19d9236e60c83631b010dce18e8372879f370c3e2873a80032d745b7833309c6161c46d83cf008e00045a98090967314343174ae98ba211024f7c07f00f60842465c58500fe2e3a341c5890d0521be1998d5a890f06947f14231890e08c2417c17313dd0e2e6e4801a844b0e2c0e2822510bd03fe05f80fe8eef20bc437877715d1144e28988ca962f331428e4a8b815e2a2a2b4c5d10ad12c562708f50962717d4654442d805210b2210c27719350cb6210832c9623014471843c980620f2248dc367178d224e114889289e3057c2784659823619622b4c3110ad123d66388c8e905f23d44178177123513de16b8dac81df03bc27b895a952b11f452e45e38bc6179454a4afd99ea33cc6288ced19de340464549318b0a24c45394ac781c62ce23b9c77312820a4e1498836884f00a42138d0e91c718844714ab5859a1ac2557c2431b09114e11c8452950f24c41064a47961e084a511c2a5178527e62c58f149333) (ReplayFast.packedGroup 6 0x7c53044cd929e0a6442443378bb617dc2c989231452185c34982d515020fc426684f8855f0cdc15745558a2a1a2219bc58b066d0a4e4788292866f0a542ad8a64865f0cbc19b87c4852b0a542c887b50aa917c607189b08aab0a54157c58b05350a5615787930ece0a543ce82870aaa03843d245559f9606743c34547908e260414a894c855f0abc2c58546855f0abc143857b0fc2155431289428aab3284143819d0ab2155414a80db115915562ec8a3504f515263128988855f15546c182af0a8f1f84312883d128603844be42af850e06742ac87e10a4e07ec5c287e30ab2149c0d882af02ee0a544a589530692061c66f42af850e17c42ac860508ee211441b884d0bce14247b5854706921c5c2c686b30df21c4c80a88c50a920b1416a84eb055e20ea3f1c287033a149c0fd85d912fe261c36b8a3512f51f86424894f052a260a3dfc625107915566c185270aaa1eb63128acc84f72124422884d107e1b5c420419b8be217640cd827a8b7f16fc41a427f804e092413f478f8fc637b407c4395982a0e523bcc20f0426064c3bc47878d3613e47fc477d8efa3232228c1a70a8d05be2e885d502dd0c8619084508daf0c7c36b8cd48ebf3b0c19f84408223104423d81108e4b368c10744518692179c6ee8ac30dea13ac39284510c2d1d266e58c2507991d162908cba8e3334946948367178d1a3e7da8b548ccf02445fe45e5863e2af22c8c7ad0b2116fe0d388368b2325c42c5c2870af511561c381a088a316343c742af88aa11447268667055d155629381148a5f0c8418f8abe8a57004c3f844bb915e2aea183c773060d0eae5988d4a860f039418384e70bfe21942c58dbf1c3a38042e484970756162c6f384e71c3a121c121895a892f0b340538b7b0c3e18621d5c4e70b16380470e83ab0daa3db21d5cfe90756125a243c2a5187d08ce1198d0888fb27dc5d7402b80562ee21f6cad314fa3032183c5ff0a4e214c1838b6d047213bc168889b0b0a08e432943ab832607b2183c1b110a5090e2be849d169503963b980e4825b164c6298ef9077a0b6a072c0e5151d035e779859301ae1a242e885cb14e2248a072c0e51fbe04b2072c0e504860c1c1f68cf50c422a341d5823f090d0fb6183824301ca2cf42f283ab034a3f0438e874919f618021d5ca7307da205a183c0e507560c1c437823f0c4233ac505430781c60c1a1d5c24301ca17fc59e85e50c420eac40a8a228757149c30087450e322b347e042438486257431080e31351090e072850b167a179431087bf04850c1e471823f19d62822121ca55145a289423e8b2114b9039609680e50b163c5407283070486188459d80e3123d0c1e072895504870eac09640e5825a3f7c072824319ca28740d38621156a21aa121cce512a9039625d824301ca18840718b3a81cb1e0409685270a5e17942c8852b1642246418380e30c02279c07287448a5708fc3c08583194e069c31086ab19961c7429585070d0e1a3c5908555158d164606b812c8a5f038c43742438f02255459e85e5164224643108a55145a29741218a668977235447185e50c42242446488ed034e23f43534483871a081450985d114e104b62938483093212ec241869d034a14bc11f828d1996208409686211fc62ca2096c8cf194616440d8812d0366306c00c8c67169e1f82297c483151112ee24186211499120e547877309061a745a681b1034a18842978c5f097616fc3c389dc8b7f2a7c2f985a50d62401416689eb0ebe3f8c55044bb8bfe14fc6658f6b0b7e08fc3af8717153220546c68e0309760dec435452f8c4214bc0718a8c8907235441388f311aa1a740d288e3047e120c7f18621123d120e34e81a511aa120c471823f19961774310891d0af2164c80285f30b4a328c44f89ea8907120c413c28d0532209a241c8e30bca188448488fd090514be4ee86ab0e3a281c29748d58c422352511ca9514a90b8616a82e08f0f1aac38e87870a5d1f862bc88cf0332155234eca8f03d22e7434e8c9914451a7642982870fc2214c0f48a23169a188414385f717862b3c45b893912ea1a7463689c8959f2b34524cf6b138d288e3b98852940f149c3c348978bba225a2b4c3f30ad10fe61fc8be293d716444f54931847224c24c8c5f5132127fe167890a93ef0d8c5d4485390a6268634d84190f5a36d2429c1e90bfe214c2c282391f8613bc1688653113717cc2ae487583963eda29bc1df156e14da1f6c2cd03ae368c2cd83ed0365214e429886590ea2d344328c01034e33ac3108ccb13922b3c4e34875859a0ac43588b4d1802069c310886b15b62592435caa11af22da2432c23f04822562121c2430a1211f2429c1e9173920562fa8a2288fb11f42088d908fc306043d94233942627dc1f982328f4317fc2ae4787863e07ea3b5cbef06c63462378c027026919de5b08c14884b01f404084d685e321d421282f083d307a4547462f848e19dc15f44998c422f521a7c34f09e633fa1e7cb590e6e1e840f54325882218ba178c27708e90b862fb89228527174456041e98aae0a4c0f484770bfe12643b5848b1e9a09ce20e83310fc207ae19c8331079d07a614981e90b5a10620f4c55703d1054e0a9802d0baa0d4c23a41e983d22dcc0f541e9852607a42c4820d0426106434d82211b4507a61498b37052607ac19285ff0d36))))) (q (q (q (ReplayFast.packedGroup 6 0x8b208bc159022e350c22580b70ea219646a38d3d1d9a36e469f84b506d22402225c159018e327c2258bf9016e0f2432c86711a7a04ac226c4b51b71112e64f80c7005e385c69e8eab0cae198422680cd1a7e111c4164179817a05e2202ca450d9a3aaa1ecc399073a0cf40248c5c87872784733873e806b00d409043ab8b6a34e2156cd37151634e2141cd4317f20dc424084611a8909860b0864c845f11cc235421594fe02bc77e42099c760332101c02f107d07ce7f2888482df111c225835507ea351a08dc3f509f1044e46284b0810f0f9c20640399a1600bc5fc85b51a7207dc44a402f8226338c0c0813b023631740388bf9005e02bc01c8d430226338c2da8d3902de021c32486311cf608ba0b7c1ef03e607dc69b818b1a1505ae25984e51bad046e0898ce3055a053401c8d4301f32e6475c40679d022fe201cc11319c606040338d3f07aa015c01c811319c6051c0a68cd701f22fe4080811b193e35140c3816f02d634f417b80310406111c48d42038f6203f20b7c11319c6061c0b281631a8e34ec1678ea882d70b745fc80bb1732183402482090786342c7dc8f71040634e41308d3681f33a0401c406780723a045fc80671a7a040408d8c9f1a8a118450980f900522e6407e816f06da0d6465a81fa80cf2e64080811b193e15b46a240398072101464f403980ce044c671803902d62fe408d8d45096203f4776877c82d73b1407c4039807203dc00a816b08c2351408d806f17f105ae62e8039006e143c66b814100ce03dc01083d9002a111c05a83fb1a7e015c0b58d4115f601bc240416b806e143c66b814101ee030c0148015004e05ac69d81630eaa34dc10a8c7d143905ae07b802104321cac2fa83aa8073317401c8d3d00ce0ab409d8037088e02d403983fb0226338c70b8bf900a2046c6a2846108b2117c69f84811a8e0abc57d8d4101020c0c23f8eed1a760a0c0b5804b0c9a2fd47cb447f8276317401b85fd0226338c5cc82151f6a3bb469d847f02d62872033c0391a7a385c5fc806702363512033c0391a7a385c1fd8b99080a327c03384810adb0c04509846106b203f40b7855280cf0ab409d8c5d007234f470b8bf9005e34e42b68d0b1d0a3954033456d855a00e469e856d1a820c0c025853b03620cfc3b18fe88adb0ab409d8c5d007234f470b8bf9005e0e741e981e6880b00e469e8e1702022fe20f3c0b5080a022201cc03906da288a01ccc5d07420c541fd811319c600e42b68eed03cd15b61ec83a1016a0ab409d84050e610ab608982218302338a0f3cd3b00fa01fc0408c7119ae34dc1e382ad0fa500e60388bf91a7231744fb83a10c8e1b7437586a1007203040f781f31a16352469b81930ada08840f38d410abe231a4fbc9f717f1289607c8c9e87b30f641eb8d4915a2351a01dc3a10075044e0898a2380e22fe250ec07303ca07bc71f808694270344813442182ba056c69d8421193d282e70b8bf894132e64306432991e20ca23f7c7ef0c8127de31d8a4e93d7350c2408d3f06be27a670b8d3c8dbf0dbc1b48d3d177e34fa2c7c58f0dbd20ae66b882b193d279e22f8c9e848b17b416d8618845322bc5c641f9852a0c1c12241cb8482069c7e081cb03f23f8c38b8229050e1acc56c82ec93bb0a9438948b19162252406d88429313040444a42838f8a0a0a343c5d305620ad43434983931e1a6c0f68c7b0326368c40b4149803a38e40a48f26930304641ba495d8a760cea432c4d114c1095e12b80eb0c06219407e895c90cb219428e8359154a00a407d8bd092bb180c6614919923225745f5836517d925761b383691a0d24666818be906e2341247fcc6d003923f62dd89cc8af70a742bd48f391e22c142ad8b03160d23c629381fa90db0d9c03547ad8f5a04520d6cc0b15aa0dc41b28bf2835706b40d5802c86230c4438883f10a2a0204478886d015923c6188871107e21032262c58107e738dc70b853c862323c4181831107e62c342628bde87e7160429e88f30356187400d83f3154e16b41c986830b022a1a478c8f1072123ce70c887111e31b941f9861c90cf015c03c83db0ca1108e02580490e1509762728f57009e349c211825c8b1719d40fd418b8326219c2bc8f030b1637940c5853317be164c166856f09c23864633838f119a2aea0c5c1930b1637947b98f0310ce3adc0c58019008e2c540a788f118ce2c22478c5790b263c1c2db458b90ce164c2c584e117be162c78188670af2064c0c58047162a07947d6885e8b17219c781858b036123b646685948b171a4c2c5861c91c72f7c0d84867803a219a119c2cd046508167a285d3040904c6098903711b71724161420795a6081a46cc55b03f51cfe1e9839b0e7d235635f813e87c31984365844f07c2236400148cf93d2065a464c1d9042122b66038d6306c6357a44fc7c30c2d226e00a8c1690df259407589b490d7363c22047d98fb21f841b385b890cb2a5c1ac48279aea236a410c8ff110e036c52548159eee3ebc30b476b8ed6345a406c24b1bed1ec62fb82cf0ee11e4e5ae81e882df17340b742af9a7e0f846a342999c2e110a14ac2af052a1e4c3b382990f690a562ad82950f620aba3f1caa506b63ebc6624297852e26ea3f0cc55189a33423d2c80d0f823832389c18105dd1be62c48519035614f2344c4df1afd16462ec8b6a8b17) (q (ReplayFast.packedGroup 6 0x75c6cf82190d761442006c09d1a86351408b8c5d01ca351c1f884d1203634f41b58435007e0204056802f0252327c0628eab0cae197c34686cb0d92290c69f84730f7a0e64193800d025e04dc0a38ce30a0603fa097c55f0556078c0e98d36825303946a384d107e20204067813901ee091c169874081cb02746a1811718ba351401784fb01ca04a40a38ce302be02fc0bd86810dda04bc69e803b0d1504be05f84fb005e057c0bd86810dda0dac345412981ca045c62e8377013a350c08d8d4509f61a141d98d3d153610d448440e5822e31741bb809d1a86046c0208d4509f60f5c040802f02761a141cc83b31a7a00fc21a836b0252100c37586cf0cca1b1c36c8a45020a0c9c19584a51a7e327c17a80e507de133c1ae87c5050104a604e8d43027602fc110409d822e31745cc83e7075a0824265809d0276024c04b801906860e4204ec20909963d5c08b8c5d075a0f9c6a28dc5013a024c04b8b0f0992006469e869d072210d4630890e813b082408b8c5d0252351c1d683e71a8a02041bb8147025e338c0af809d0722046c2af80410c6a00b40f781d90312077469b81cf0cf2086a04ec4fd005e0bd418183091a7a34fc21a836108920272104c11718ba04a46a383ad07ce35140178a31203611cc1c781471a7a34fc17a8ce3086a0d845924129875a02042688865179600a400c85211c2a025424e89f4822f351401780830252338c0a182830016351c1f3811719ae13446dc8dc51a7a10d41048c9f018a41ac1cc8b2b0bea2bb2104c4d107ce0ec409c839303c6121208bc12919c6050c0058d45018e05640bc865b14b2045c69e867b1b7219bc69041798cfa05e2094cd45010200bc0388bf9015e04a469f836914fe082466b81410cb20ab4005844d1a7908260388bf9005e35140948d3f06d229fc31e870506ee046c6a384d1041236e46e08d3d088e10d4251420986ee01c408d8d4709a204a41f8800b027636ac51c8dce82530ddc038811b1a8e2fe46a2812919ae1ef40408b2b093a03bc0c34129861202bc0a086590252082469e428386ee046c01b8d45005e02c40af814309fa3b6c005817b073208b433e8d3d0d9e29141418d3e85bf0eb4141c3ef0819079e7408c5c827f02bc511411b9a8a35045fc8031005e046c5c98d4282370f9c2068b99187503a61b7843510f9022618180e908e500ee1b282091a7d002e6a180b5006e00bc0448d45023634f41b584350e6200ec323800b1859046e0448d451a8600dc08d8d41073a0f4c0f383711415046e08d8301011235146a18037005e082409f8d4709f60f5c0f3840907322fe4239804501d104fe08d82090602282c094c081006e00bc53f8215073211cc43282de823702246a28d43016a00dc0178d3f06ca0f540f38399073a3504040830302362de4432830f150a335c21f84b502522fe4156886c82530c0c318411b9a8634fc1ea8d45005e351c27d8409141502266a180370252046c0448d3f13d20f541a54089816a00dc017845b08c2351c64f80f1018a198c3228e270e6202240738d3d073210c40228eb2823704a46a180b5006e020c1418d3f1b9635041ce83d30112190c32586bf0dda101c70b8dcb1a82350c0178d3d078e04fc25a811b1a8e13b444542839a8600dc1ea82831a7a0d2e1d0835f03cd0a0e70b81299a8600dc0178bf90e3634f40948a7f042a18dc3208399073a1bb46a08081000a372c69f82831a8e2cac54282df99ae12d41564283805e1a2c1f08ce30896327a094cd43005e2fe438d8d3d016a12041048ecf1a82351c7cd86470cca03c462d851c81e300bc223846101e2327a031cbf91a1600bc0318d38819b10041d98f5b097a0fb2002c447005e00141048add08c2351c64f81691032374431e8a7f14150016002888f1a85001650580b5050634fc1ea80370606111c017800500ca0b7c33986370c72190436586450dda0d2c00580cd193e117c6a3845919ae05940a0874f202e022438a8129086212d41cc81ef05561b8c669833b19b232ca22cc447060634fc14180b5005e00dc03286410dda0f5431b86cb0696002c0668c9f08be351c22c850f1a7e00bc01b80b500ca18dc02b807308d6309c69d446b97323b5c29881fa819b00bc0028dd107aa03340018cd71a8e39bc432440187663c7c83a8f5a85070fec70b8480841308242358a0a8413351c1418e1704110a0e18183ef1b9615b423984b509960a0c2068d428507111c01783fb07ae0a0c64f86bd080213fc2598ce318ba051c78f428388c20a0c7a48631808a0cf22b6cdcb088e0ea41d98d4318ba02d41eb84b3193e385c14144b380e600bc062847f82d238ca104cbf908d6372c2238031005e335c23f839907520ecc6a1828318ba02d464f81410412022223fcf6108e605f42ab833a88d72b746a283711a860ea43e142ad8282031c31b86390cda1914156812a810f335c0a08bf9005e34f438d80871a850ab60a0816502c6351c69d83f11b5e1cac156444b81fa1ec40c343b187622e821f1cebb0f86286a08bc13d018e00bc6a281171d562fe41168d3c844f0b1c62e41799b8a0f9c3388e9102f234e46d98219190905e606381590ce204ac25a8dc50436352401781791a76087c1138d3f061237547c4851b1e15089e0ac807500ae0f8c60e421b805e086c1138d3902f234ea116c303008a) (ReplayFast.packedGroup 6 0x34fc1e98d4307be35240048d45010e2fe401881210c7a19fc31c86c50c6e1a3404f83d1086a0be41938399073e0de462e807b0c5202b45bf8d37043634e409d8f7d0992342a043cd47001a00146a0800707b634fc1ef8d491c2e34f403b84670a9d01de6a28435000a35040178c9f018a022201bc08718b900266a286df178a2fe2003c0091a7605740068d45000a350403c80071a7a02f462e80370162032c505805100ed032e05e8c5d028602c40038d3d001234ec0ae800d1a8a351c0028d4100f2032c5fc805106d2194469f83c91d9a327a065c00713d102f60038d3d001a351405e806706e20da46a18d3f01930eec75d40bd801234ec0ae800d1a8a00146a080791d022fe40288031016e01de70d8120800f002469d815d001a35140028d4100f200bc21a803517f201dc003808983ce021e1cf906a80ef00146a08079001a35140048d3b02ba00d45fc8e8118ba02c41cf80739632193a01ac05106de02dc70d8034801300346a28d47000a350403983eb1b5e34dc0048d3d007e10d417c808717f201441b780b7006a18dc31c863b0d7e1b14193839f18ba01ec6cf8d4900ee0e0c0ac815b096a335c64f8139019e0b4c07b4087801a35140048d3d086a351c0028d41005e021c6a4818f1b3e317403e839f20d6031c66b4087801234f401f8d4700e60fac6d7816d000a35040438d9d00fa01ec66b814f152631743ab839f199d021e0028d411a6e158469e8d391c6e342c7be86950dc221841cc840c8013282c6a38073001a35140028d4100f200bc05b800906d234fc0b38ecd088e1fe464f40098062351c03983eb1b5e34dc0068d45024218e4322800918ba050c54583aa801318e471386370d1a18ec05b803100a20fac6d78d37058a00146a0802f00f61f445878d9f1b3a07bc09d8d491fca34e4408807703a23df400481591d5901ce0068d45005e350c281807317f200c42044073813a079a006cd4700e60034043809d03ce1202043c00d1a8e00146a080731a7e0f6c02b807907d610341cc80b51fce02242da8d39017a021c32740b59a8e01d61f5840d077203e2006cd47005e01d405a8bf9006202dc03286390c8a00341f5840d07320eec113400d805e351c05a8bf9006202dc032863700e634fc0068c9f02b60332006cd4700ea027462e804900f6003447980731a7e00146a083db05f600bc05a8bf9006202dc03286370d960d342f3805708ee01e45cc80cd02b210840ae8cd71a76033c7bd8d9f04f235241828541005a062431380c901961bf420d40cd800a35041ed805700f2193205ace1700e902760a1800a80eb01d404dc0b1016e019c62e4075800a35040398d3f07b60bec69e807500ae01e4327808982b2056c41540878c8a0b1c0f340758d8a00fc0028d4100ea350c1f5840d07320ca203ac6c507360ca2006c0731a7e00146a0844708be29040068c9e80e73de42ac845b096101062ac84a8807700bc3b0400d9ba6278a002c04118ba00141f383ad081900166a1800d007600bc0028d3d00e62fe44f0863b017601440068087193e29e407e8cd700ea02240b281631a8e34ec16c8b3081130f54328408787aa0034043802f000a34f40398bf913c218dc330863b017601440018d471656335c03a81610ca1021e06180c5144900360028d3d005e003431b89e100e62fe2006c447000a34f400686cb0cc2287c69f845b01e2351a039c1e7008301c4020844700e600340178bf9015e021c184845b08c2351c64f80c502d238cc1f280f31a91021e5fc8447000a34f4006802f1a7e3f9c03586370d961984771809f055e20644f34041800a01c40208dcb1fcd0106002804119ae05040388bf91a7a00fc01782150732021a020c073005e29e464f80c51656351c0b48dcb1a7e0abc227813f1c6500ee6e58d3e8023000c227866b0da63b8a002c00d005e004462e80051b9634fc4478d43001602d40a08cd71c2e2fe4240806b0c6e29e464f83e11656351a008c0490766024c7dc8303067a1e7c610400d822e317407280410076003469e83b301110036008813b01ca003466b809b1a8e031c08b8c5d1a8a00bc755809d0cad004608b8c5d01ca010404d8d47001a335c6a2802f01260eb41d98a9b1a8634f41b584fb086a033425084a5088e17fc0088181027a338a066c701013b1984082809c8077045c62e80e50082026c6a38d451a7e112401d809307320eb41d98d431a7a287c3618a368077026c6a38d451a7e1124072800d19ae031c08b8c5d005e04ec2028d3d019a08b46a1803b11e5039604d8d4706ee046a04ec06d193d026e04d811718ba0edc1da8a0881370fc40068cd7018e045c62e8d45005e027469e80e5012e025431a813b00322fe47558659071e195c04d84b51d95039604e8d3d007e003466b80c700ea045c62e802f03de039400c8041008e1b945fc8d0b0abe014459881d91a6e06340e786910c7618ac4f082f71a860b7c69f40e5813a34f418783f1001a335c063811718ba35140178b99012604ec75586570cda03fc671814d01ca0e4c2168a6b096a04ac0b08163193e34ec76b80f681ff35140068cd7018e00bc755865b02b2318c0bc8d4281cb2e641a1409d822e31745cc8fb916f20d0c53a400d822e317404080e51a8e0fc426880ad001a04ec1518137004e005401480d5012602443db8f31076e))) (q (q (ReplayFast.packedGroup 6 0x2fe4001802f08b6118c6a2844101d1001e00380111a86000c005835506160d6c0048d3d00e22fe41b78d451d760b8c02040078022350c001800b06aa00640388bf9000e338c0178b99006229fc0dd8c5c806300146a08035001234f417c807117f200c431c86c5065100d60088d4317b2000a008c0051a82002469e82f900e22fe401780bb06da0e6c47887c88017002469e807117f2000c0028d41005e0fa41fa8d431a8e0db44f083c311e618dc27688d48013000c1808009088e0d5428e800307ea4012004c07117f2000c0028d41005e00246a1800b002200246a1807117f200bc6a28371006a351c27d8880806b00246a1807117f235141b880350016000c180800719c600146a0802f08c621ec0c0804f07b100d6005807117f200246a180bb000a35040018bbf1a920f7c1808031005e0e6401a8d4506e2019432086ed0182100c69c84fb1a8e0fd44038db317c207ca01ac07117f2350c0028d41000600bc008cecf08c2351c64f80c502d2315a005c0091a86000c5df830100e22fe41aa88f307ea0dc40898d448013000c75d8003019231740b383e90732004464f80090016296c03880388023000c0648c5d000a35045df8d4907be02d40388bf9015e12ca005cc4b0819000e038800317322fe40058fe718522e640038ce3006a000c5fc800b1fce3af462e813b0b6216d456f895d00c5002e0188011000a350469f802f14821b4c3208068800727ac01a813b001631746a18003007602ec01b403b800a35040088d3f14821b4c32080350276002c62e8003005e01ac01bc06d17f100d600382208023111c0038ce30896000e0388002801b04d409b8015005223d2001cc9f1a7e00146a0802f17f200c401a8003006e2902001c03500222fe4018800d193e03140028d411a7e0bec1ed805700f200bc24085ab00ea351c0b480030c5a198c0c486db0702157c7f28e33017202bc69c8c5d03fe308a01ac01117f2003464f80051a8234fc1ed8447089e351c01a84810692370425a85ab103a163c6a44035806200146a08d3f07b600bc01a8d4301761fbc03240359a7e00146a0802f1b821f0c25a83bb103a317436e863b14fd00465fc8031001a327c06280051a8234fc17d83db005e34f47f380110076351c22380351a86370425a881d0dba1b1c1944035800a350401789e1017619043768a6c801b327c06280051a8234fc1ed802f073200346a180351a7a0e7c62e8e811fce00443e18d46807700fc77180378da21b4c6e886410e7a206201acc9f001a350c1cc8d3f006a317450580af018a00146a083db00f200bc3e183e308fe351a01acc9f001a350c0038ce317323af4587400d873200146a0800719c60e741cd8c5d1a7a01241a28cd7001a02ec505400d87f600146a08d3f07b6015c03c802f1c2e2fe4240803100ca098431b4007805e001c0af800d1a86027405f84ff18ba00d469e803b07323c7c09d817b0cfa00dc0068d43013a317401a8d3d00760e6478f8049012a00146a0830107b21e7c19f403b801a027462e803b00a2019a01dc007001a350c27f80bf000a35041ee815f00f21ba201bc00d013a317401b8e81090100de31d800d1a8602fc017807100d62fe201ac00d013a31740038d4309fe00146a0802f0786019a006c035010e34f4003815f000a3504017800d00a631741cf82c7006e191c32284ed0cca00ec4f18d3f193e0fa40788edc80a7021c0298d3f00fa3a047f34053806a00146a0800707ba057c03c8b9900ee11840788c9f1ba2014c03980a080fb021c69e803f000e057c0028d41005e026c433863b013d00360068035000a35040438d3d05f200fc00383dd02be00bc03e8c5d011234fc04d8867007618ec36d837f063a027e0328a22811300146a083dd173201dc07886630db62f641bf407d85f20e7c16386f306fd01de6db8019077e3a5475d403b800a350400383dd02be01e402b809b0c9d00360438d3d007e001c0028d41005e003466b80c7027a12dc04480e6806f0e7c17f400d806a021c69e803f000a350400383dd02be01e4017800d006e00ec62e807300ee2fe402886510c7619940328fe707d203c4020835a80ef00ec0f34073816e019a01dc0871a7a00146a0800707ba057c03c80b102860e7c01d8072806f34f40028d41005e356c6ac813505c600540618093006d0036043800d00ee2b046b388f8801b021c69e803f000a350400383dd02be01e4017800d17f101de0438d3d000a3504017807708163a0462e839f111101de0438005081a160c2738e81079900d60028d41010e34f400383dd02be05b403c8b991a8a10d401a8bf9013e335c03e80bd096a01dc5d08d2701960d8469f83e9015a3bac1fe83b08197001c6a284fd15fd02f66a280cb0e0200146a08007010e34f404f8cd700f20f740af803517f210d427e82f9005e01dc06684f109421c3c1b086db0179033627580051732111c2248f7b1a7e0fa46db835b06163e043dd876f11cd032e0028d41010e34f400383dd05f21b2c35f8a45017b0dfc5ec8d3e813f031c09e84b714b202268378a3a810f00146a0800707ba057c03c802f1c2e2fe4018800d816e2c42004c46102cd001e0028d411a8e00346a2800707b60f7c69f8d490012021c5fc8031024218dc33080891a7a3b341808c9f02de278a044cd47001a00146a0800707b6) (ReplayFast.packedGroup 6 0x3844012855912d21b5c05f4025804a252c039802901c2269a014c02909ca36f4012894b1c22258411f82870bb23be44dc8b5f17be24d467589b680530094039894b01b622ca012c02500e600a462580b6805315642ad8e110bde01cc05b8f4d02ce057453e8ad302b100960148073004a03846b089a8804b030c67c855b1b7a01cc05f849b050e38446b0833b035226741ff86a30b563bac2ac80251b3607144d68f0b1aa215146ca40c38052020e0708072805301cc2ec80290106251c4a785590ab6254c6b08951017e252419d850901861a644a684e11d71020e67c802980e201cc708815b016e02fc2f78c4b128e253c1ff849b010600a407b415b82c62c3c05f88a90bde01cc708816502b6059c4a48495030208aa0b3c41d1a1e00a423841658ab236ea0b1c0731e9a02da0b0c55b12a1057e6978d2b06be34ca0adc50f176a11b2014c0d1005105660ad87f4805310a4014801502b23d320aec41d1a363d320adc01501ed056638185310ebd054e70b8444804b17bc2ad8e110bb200940148019084e0d44015830d16c2054c0ac801d047229cc40b82b50f5d05667b081bf03c6017a0a9c5d91df22d7c00e414f97362fec1b783691a9905360a68da11b360d8c61e414d829a365c1b48c2a829b0d841b78c3480bb017449281fa82971bec04a84b90439051e14480ad0c3208642db4143962622fa09fc13f104a21540ba8858827f05c441788c0827b23dc312891c827716b47068219048904e639c8c0e826f02942d08006825f008c00981ae825732041c8412995f204864c780ac823718944ba41178c4225d2089c813050904060fd855b1aee221a07fc49b092a26a205bc8b101ba03844544083987204046644073971e044c05b847700e603c442580831086210441b850918fe1c5c2198c1f1072384407f4083971e03c4425855900e609ec078884b016e15644268073108202fc66a871f0dce0c7c6b08823010620d4424850116c902de5c7807301e2212c08b8af10236210407884a71ec602dc7a68083108e213c641820700d20dec6984117971e01cc4208117108a02fc6b088491086044c078884b063e33543a9871f06ee1bdc5298317108d045e08b8b8e8237156413d411780e6210442480f1109602fc36b8112810703c4425808302271564426410599ca007207fc83d0c4a2122039c8490f7e01cc07f883513f22bc207fcb3510a217b407f883b0bb207bc03982cd1c1a2dec08f801b056217a207fc83701e2212c0d38b3510a217b41208559109a142422e885d0d6a1ca4050884f0ace03bc255407381e2212c07f8a5f00e6214207fc0f1109603fc00e883b106a213c0e5883681ff2124310859110a103e623d832081e3156c5c740b7816e159c42040b78ab6212c2ac884d017e0c7c66a8d610e3e208c373884907fe2d9441a8083906e1d9c0788845033a17bc69180bf050e137418f8cd51092211c38f87210ea60ffc37386ad06f60e9c312884f010620f405b8817087a20ea078c3990a7e111c13d4087810e2512002c015000903be7798b2081d315fc46440e78a361d12072c49917b9034e0fc8970819f17e40a940cd849e04da065c5fd05e101fe03f878a8193172c5a840c784d609ba062c8750d49030e248863f06461d32060c5ab113d02fe46c80bd9a22266a05dc29d0339027e2ad89cb0bfe3f0c4a782a5187e155c16289c7109217844b28995093e22643a186af013e2c8443740b988760cea05bc1df16f60b341198ab702960b0205acaf90b26248c1de8da9097502ce5ff8bee816307a418882d11f5502be2ed859314522f7c3498c3b075e2aec7d68736814f28a40c5803a81433f3c56b8868813f0a34132409d8592018a04dc16b0305025659187ca811302cc0f4408780360e2a03ec01d04b901e645382d5048e11940e680d3121501de5d88cd480eb1ec413f87c080e731b4183406d9f9e2552035c88d1149018e12382ba80af0a543b94051803e3722027c5170a7900d64e789bb0692266a00dc03509be238c00d40338bb61e8a00dc4df17be013c597803309be160c00d83890f6e236c30640338066160c26f8056806700cc457804f09be160c01a88b90c1a1e0c03182cb00a101a62df884a80cf01545668175022900ce0278b2f0b0600d400e84df0065019640789c680c718342e482bc80af004c7e587f080a70aa413e404f809e0e3426f858300a600d445c860d0e96237c028c29b054201445c8405389a2006a027c58309be013c30640519522188c08a404f8b86172403f804f014e22ba027c5c70b7a00d426f8583006500d62c184df009e2f7c30688cb1746014410681d70c5200d2028c0510b06137c3068bdf1196013c02981d7040208a2029cba30b92232c2c182bd1b3e16dc20584f680a3013c2c184df09a20e1430685c9057e36bc161404f89be109402784df0b061ea4269404f8906006a020c2950ee6255c32e896c807f0a54496403b9d2e07a201cc603035900de2d5898f0b0600d645785b68063160c2db8e0d0816256a017cacb045d004611c85850d3617dc4c78c6d13061c92005c3f716c230ca004c7e71521001e0778e2e800b0084013848e800701c45fc8003000a350403c802f001234f400384470016351c1ee820306de0db46a28d4308c2327c06281690b6a38cc05c8d388017001c0048d3d00e2)) (q (ReplayFast.packedGroup 6 0x12406e8949033a252c36b8fdf128d012601f828b129d00fe14a8041007e15644b4403f8092036c020803f052a00cc143879713b100fe0208295050e17b40198797115625644b289a3007e01ae11c858517cd00fe024803300820a1c6de8477052a00fc035895f0ab6259c284811906ea2362035ca5f1d2e25ac0e5896680930a544a04033852a0a3a003c007019e0122003c049000a00bc2ee812d009217742bf860d000e004c019402f8092159c024857f15be01242cb8005005e28345a08990805f107401784dd087d00be02481df0afe17d4086853717ca1854237802f04090136296820c8093001402284a7001e3102022c005083a17d40228a8f13f232842ee82a5009101166508005054a01144fc85f5083a1774024cbc3120a24c2022c5f5000a107415381830092143c0268fdf0b0a1cb415b804500de040a026c0150b0a1cb409a40498bba107453780050bea28d409b8183054e0a6c15b88c319e1011e72f8212808b0a9c14d8183151e01ac09b8cf08067008c5ac804c800b027405d80050092011420e873b01ce00cc02580a9008e3d34560860b01d208e43bc8dc681d30aa450c845f200900ce20e85dd006617f475f80ba81cf012464d40bb8b0a27bc094409d806600142ae40958bfa1774644873a80c71c645e3836d16c500ce024873b012a16244f7803301ea0a4c0318e1f000a0604073403380921cec289803308761e6a019c049083a00cc39d80950b12018c28c8005008a17f43ac8d5b055225e4539809d022502560248c9680c7012439d841d0066001428b85dd052a17f464380f50f36138c0318071035607ac2728f4d0f2611840c087b300f7208409b8b2c80c7162400980a51dee27bc5a1840d0a6a0252002c0050b1202ec2538049083a1cec019853513de09ca002cb5f0176129c02480450bfa10742ee860b09c6139426e819d0e760c14031851f000a108c3af40638a4a200c00b868e800b17f42a9854d0a96001470f80628093030c03d80490177129c7a6407b80f6328405d8b6d0251039e71c82a88177012420e8443052a091c02280490d3a208405d82490c161c2c4f78e8101ce07fc0748931055103a607487b3026d03a65a98b2d1dd61cba073c60b0492091c02285fd083a17742888a11154e217a03dd0650093161439680bb11ce012427281508093161402482490496039c03d802d06023a040f5841d0bba2c3c5e685fd052a11c4136858a81cf01141238249185e14ec1248045048e30bc0da80498492091c022804b009230ba05dc58515be0602026c60b036a27ba022c57f0e5a01142bf80e70ba6107405d833508e615bc00c80f2808b039c05d85d30f4e107419a80190afe05740ac804d008a07f45848595071d01162bf80e70ba602ec00c841d066a056402681d902ba033c009869d008a1a14024882101d215bc3e685fd052a1414136861f08e903a614a8a6118ce412c1368504809b15c465f8574808b107405d833501ce033c34e815d01d2052c02280710099011600985fd052a1074022843b10423fb4238826d1b3219d20acc57f0e59033e2bf8ade817715fc56f80e70492092c2bf815913de00b4067830102ba174c40f856f065a1a7405d8183104204dc0ad415d8bfa10742538cb7033902ee073824904960564067881f079e02ec584415b8afe056c2d78a4682b715fc2ee8def0b5a10ec1098e811231033e0738249049615fc0ac89ef005a0cb41e785d3052a10742ee8d5b10d62b04253869d1042056c037815d02c6033c2ae416384ee09b4389415d83060aa409b855d06a62cb20adc24716aa092c12489ef005a174c22d831313e617f413a415981ce030c0ac41018a0a040c0804159849206d20a5c5dd0685039e07384a70295039e39d85210a2a148c2bf8f4d01ce03d459989ef005a0124109810d1b51039e073873a82972acc66d873a82831a740c182a9026e33b46788c51073e269209bc879106504964a78e4b12e903ae27987cf1441037e29d81e90ab62baa061c0c3025103661b2822a8187030c06c82cf08323a5c2d687ea81b3030c3ef855b16de1f1c3ff80e31d2e1e22061c55b0f32156c7e1812f03d21ed204ac08100f631bc28287e8800f04dc2fa8aa3000e168c0874085816e01a203ec53915bd018609a819480532b34034817300a900960378576801f0094039807d018605647ab808503de003c0148dbd00e6009416e809501d6036417580db13f232ac3c68791129a02fc0388bd700c2037c0a08125188a1a7c78f83d1081a2f4206fc6fb129d02567088073012a003a042c00f00e63844042809581b62502042ce111b7a0094223802902b2003c07e807301d6025406d80d905d632ac0428c45012e02440248a9a810b02140fb8947193a161c0d840d981b6324c0b9894e812b01cc06d892a801f36f401488a91c2222ac11f802500e605647ab88b501be036445b80eb0bd61dfc3bd8447050e1f2c0a580950dfe0bf431982670322003c71081bd0a7e150c12b80be82b300a405b8072818700942238e1101f900a60128073005201f624480be8053156c67c8029128e01cc03e80e1133900a667c8029067633e403ecca10bb2139477c807c805300a47088025088e33e407e85d9197a06a4272902313da3be42e685d5072a3ae463a4029804a01cc0758e1112ce33e44af844710de) (ReplayFast.packedGroup 6 0x155c1ab80c3004e059c01280c300160a8414d801f151e3f7c013804315f221c403880511d5203dc30d801501a23a6c44b801d013214c40a04051830e0562021c557001600940618a8f083a2be401385db032e3a8c0858e19036e3d345608357094e026c14d82a700f50096028855b1fbe009c00585810aae1f8c02b8089018216dc55c8043002e12c40124043835e010c04540898b02015c2ad853d09622ba202bc00b1fbe037a028c027001616042d688cd0c2e1cb427c40279fbe16042f9800b0bea1f8c00f85f7151e17b42e686c1004e137426c8ca51ef6184c11282a10536272c01a8caf04b62a0a013c01f00161b042f985f50bee17b42c087e305420a6c54788c3006a35f2005c00b06660ce42c08adf003e176c2ab855b0a62319404480270b9a175420e841f02aa02ac37787d503461e1c0e240278ab6002c298855718ca02244288e17162e0cc419c85db17be10ec01385f70bae1e043e24027854a047407e85f502cd002e2c08adf003e155c005834f13da156c258400b816201442d580ab003e01442cd88730b021cd402b87810122029c6c980270aae176c167800b0c2a2b7c2ad8cf3012e0b9c07e8041079612c443b40a7915e3782048cbbd004f160400f80ab0e6a014402b85570b96177c2f685f518263ebc0d2802713360fcc045c4b11951015e00681e10925014600f858101561cd402882cd0ee9009e245802680a316040288c130f02156c05885571c320d640458ea31c6e1064055861901f602bc329405180ae156c055801f0b021cd456f85db0ba2172c57a861700a2199c04880a681631e045904057803e015c2e5861700a21e042ad80ab0b021cd456f8d991bc214cc04b80a783d2039a02bc419002e005412880190ab6160456f8557003e304c44b83591c6e000405380fb015e16dc3e1808b0c2d009e02b8026815f16d417482e502b2015c08040a78832156c00b801504a2225c30c808b8b9a12c42204027969a1a9c08b401f8a2a28a404580a719ca007c6098e5b1f56097c5a3401f8a2a164c0538ce5098a31b42c0808b15be156c50b801f14520ce41998a69062202c46f28027033e03ec7d880af103605f430988fa815f0ba41728158814f022c053833318ed029e0458a17003e28a428a8b59182623b472d825f071e02bc0f1816c811705bc1318a170b2628a428a80a719ca022c60981931f5637945a385550621022e2ad8263142e029c6728a290aae16042ed8c6501762aec414808b0e8d02ee1d48eeb19a60792053c3370b26156c1508a290aae071c14d8003142e29dc05389cf0eca02ea053c55b014e1d945148557066e071c50b8a770b2617fc4b882a1000636046c58545106105be50b801f16b2164c5148c5314d2087c077816d847612ea055c0ab05a216745a2416b9c323a8c21741638e6618ba006c5f50e960b34260801d13b604d432a800c82b3040c42840db8152121a019c6f90e6e204a018c94d01b600c4386815902c63dac39086ad0066151c653896281b700c438681591ed61c8435682951c9625cc42382e1003a036c45a4163806224da0a1c5ed0bb2050c5c241598ab227020a8c5e708a100ce2ac80310e1a00cc4a689c112c63dac39086ad11ca211a019cc910f0d00c60b1803304723f0c14480308067056401941118ffa180c48c403382c616442c281510bda15640a380ab08162be45c48c811c160fd40bf865300663bd423481ff1fbe0f1c70b87d91222241c07c89148067058c0a88147081616142c8817f17120fd46408af9006605ac1e38e1702c616440a885271fbe226c09a87d91222241c088891682d717647408bdb02d315dc0b2c6030a09051e0568da90b0a17b42ec859d028e383410f83fd041d058e0b1855902a226cc4de899f0dae27020b1c16115f2161429388cb0bda051a0b0c40d0f862e220aec00f1f41056e3018bc282a32c040a881fa82b31f74312880482a3156c58540a9815200420a5c37d026905262fb8247092d051647f82b2825b17b413f87a50ee101d61678419053a01d2093c87f112607d468941198be222f2089c5f70bda0a9407a410d89ea364a07ac7810b861734176808301ea08dc08984df0622043430e84db0b36343207ac08301ba0bb42f685c301ea046430684df187e025c0d8885315222c9c62c41198b660bb2089c2370b521874086c4f5015903d62e185b3206d03b61838b9c8107020c17684eb163503264e189cb09da26ea041c5ed0106255c06489b101c22142064c5ed010603744ab85f712da0bbc61f893f02da03a407a89c31396032465389cd082e161c5b98b27012e22f463c8145024e13e430783f1024625dc349874a819317b44ab85f712da08fc20b86a50d5a380c60f85c11b4e14344e68377142e2742041c5f70c4225944a785f7187e17b407483070c4226f420b89c501ea032404189a88193172c2c38089034a3864076850d139215e4064871081eb17b42f980f3931a273a074c9bb0c4226d2073c8bd127e269446189d1132e25da06ec03f00e5033e4aa8a5111ba298c517899913bd02ee6b58d808153176c5e98c6d059205246e3409d91be131c3f240498b262be46568c531b5e2f9201fc0bf013a00fc1458041050e36f423b80490ab2156c4a989510a12260467c8946813b00fc145804102c200fc1458041050e15644a980bf1152)))) (q (q (q (ReplayFast.packedGroup 6 0x29c570862115cd029e312862316b500be0178d8c807f00fc42840018002270c018855b137d014e0388b1d00a60d1c5be4053815e014c2ed85dd0186029c05d8b9f17520cec48683011d9a0e645c18927171602f45cb40bb81a202ba053c0c3017e0db406380bb0b5602bc06885dd0bb6181c304852b07ea029a068c5d90bba116c25440c7815e014c30385b7179e2eca061c0c7017e176c2ee833b0632030a063c0c7068e2eba063c5dd0bb6181c304852b017e0d9c18c8bb30b5602bc1f580a78b86029c01b8290818711f41b78369174902be2e1889d015d02f60fb8988815f014c30385b70b3202ba029cba300e2176c0d880d10b6a014c0638dcb0c12176c2ec85dd0c0e15745d18ca30362030c3a4833b017a002442b40bd817a02fc02985db0bb217744fd8a051402280c11889fc818f02fc02985d90bba16d406d8bad06e2031a06dc5b5017e176c2ec8367174606c40048b94817b176c0f781b1017903462ec800916e9030e2ed80530c12177430380c301a2372c48683c503522e9a068c0bf00a617642ee8bad06d212bc5d940c3817e014c2ec85dd06ce0db41b880c3018f12bc5d740c380a617642ee890d095e2ea205ec0bd03de014c2ed85d90bba1d940048b96817b17640298b488177176c2ec85dd01260c6a058c09310c5014e058805317461764150829b0bb606c40048b9080a7170c2e485d90176086410b805281772e8c11d40b7822a01a40bb8acc815f176c2ec855c815726bc45d80e312a902a604989d0814715244e4409f8afa168422a40999b5216143294035806a024e0008a8e8083172c2e78040811300ec621407d8a1214345b84035806a17b44ab40419e6218444fa4035806a17b44d84035808217b42f989cf00fa17dc2fa85df0b9a0224048807f12da08fc4e589bb127e274401a80bd12ee10442868aaf199a384c1bb89c309d62b22048c07f003d0226020807f003e00742f68862808301042f689cc808317b40488041047e17b42f989cf0a1201f42fa85df0b8626ec4d88411012604644bb80891fae1a941918255134a2dac2dd40938bda26c42fa89bb047e01f42e18093134a2ddc43140938bda17cc4e785090bbe323a048c5ed0bee25b203ec5ed0bea1d9202ec5d514ae2d84400403b80760b3463885f50daa009c0a484ee8077009c166803b1ff201745bd403b859a00ec2fb84190d6e18bc2a880c68077009c166803b07f2186402ec09f09dd00ee16689dc804f003c2f6815b0ab600ec2ac800f004e3de43e181fb00e201cc01f81650bda003c2ec8ad3067629f4253843900ea377a01dc8c50f020a22013c0270be6167c5b386d50bf6169401d40038a8a000a027c87f024e202c6344027809e009c2ae404f801e17b40ad859308323834462878105a23ea401dcd991575009e019801e801702dc0784001800200cc04940018126008400080270f02002c57c85ab014d002e049800b0076013c74b805d004e176c03e80911bc2026203ecaf90003024c0058e9700021e4c04c4001809e024c0058e97000200ec04980270bb601744d085330145013e00f80928017024c027805d0bb6002c2748fd28017002c049404f8126013c04981e90a6601f2051cea3014501f604981e900fa017404981e900763a8c09780270bb62c84051c8cf02d61e5201dc0271786024c2ed81451cb1009e049801f0be617d42ef809300ba122c0138621129e028c4ba84cd0d4e02a40d2803a815326a4245860101c61d0c404891d1672247a051c093004e18844d4805d015616042fa848b0bbe173c0418493050e1cd430083150f55024e04980ec813f17d417580f481372b340924083859a020c5e1409399321e82048c677072d01762ff80911ae6027c279809108320c1c02e809f014613cc0488419060e178c62f80930c422b3404d894e8147028c04c40a792b61862051c0a31fb6027c27a85ff12b602b44c784ee81473f6c086809f9ff20c1c0488b9c81372a742e2897481270b3463884c10bfe044c0498619054a31b47b782470d2e058c0ed8e7c8127044c4d140918bb6024c0488539206d024604880998c42253c3c289a88127176c50781e8812313743cd800a811737ac4d440898bce0c9201bc5b5006d01fe2ad8033196101ee5478862808f2a1c55380170126011a019c04f0066156c243403380661a0c2ed890318be0b44166808b195a01fa019cfc31642156c06d82cd0aae024411c858915be156c027807b006616dc02082a500e212c47d78675104100ce04882390bb63c9c2c48adf0ab6036c2c380ab011200cc71685150b2a1032019c817161e00ca048c09900f6024204cc0ab0bb63c9c7e184e9115e08e47e185890b6e156c2cd895b01b5024674b85570ab600d2045c5db1206317c2ab855b00f600d2044c239158a29ca03fc931102638b43a3407b809e188404f404f81520082021caf9028d00862ad804f131e030c01285810eca155c021802100ad008e2bb80be8043008c010812f038227fc051807e808716042e983f30bee030c2ab8815008614ec05f85f7052a32a441382690c31010e06185d30f02304c197804280af263c2fb80ad0ca61a6c466405193aa19a2027c025018612b2021c0250ab6155c0f48035817e26c44dd89a50ff600d41b9402580162a3c2ad8fbf0b02010c0128331009d00962ad802515f2) (ReplayFast.packedGroup 6 0x2fc01f829500222054047849b03062e04043880f06920132047c183138e2e044da84890692021e67786031a0901ee4aa807b010e2cfa00fc08f0c4a24bc4a1801f12dd023e4a78975003e24e2043c0e1114101ee051807313ae007c070893280d706340bd801f031500be0178051003e2eea029c5f718620482023c0a9032e05f40bc801f0321009e09a8dab01aa014a009c07f119500260048013004e011c03d404d8c4a25fa009c027001217b401f8af902ba0134009845718d5013608e835680272be400485ed0ab6004c2c288cb1b52010c024810d0099004e00485ed004e057400980bf0ab6180c0d880dd030e01c459680b70ed5004e0048087004e17b42ad803f067603b444d83410b06005c00982510086036c06189230fee01ac1d4819e80bb103c231813902b60172043c027001217b404384a71f41021e0138047001201ee2f68bbd176e31aa035c02702760022013c00900f6003c25380fd0f0201ac6c98087144e009a035c00f0c0617b406e803f094e2e1405f855b1e12382c03883eb00d614140d8843b016601a408180c7004d01ee004800f0f022c8425540539bda034a023c0090bda057400485ed186202447068781008e364c7c94047801200fc2f6807b024a014c04784ab007e00244d58603008e17b403d812500a6023c5c280bf0ab6107c26e84d901fa03d4216809302c2061c14c81091f72055a049c02705e502462d3803f001217b403d812500a612ac047cb4f011e03aa029c5ed00a604aa02ec933127a24e4627893a808f049402381610011011e02e80090bda00fc048808f008d017603d80090bda156c01f8ca1083e137407a8a6b09aa017435c408f823a407a023c0090ab60cec05f8091008e38dc04740918b0a00240d985b7046a0912047c0dd011d011e004855b067602fc02380911d02008e0a28022812329cc004820b046a16b4122404780f600242f6810d18f61614023876909863aba047c1651951011e092807b001217b40868c7b03da075404782450c2a3dd42c2842b0256135c27085ad008d023e0078689004e2eaa03dc0090bda3bcc618814100f5021e639800e80f700242f68aef01e1009605780d6803f069c72586ab0d4a1c9c3598241014100260458009003e002e01f855c801305cc01f80f3015214340048025032e06547e8807a8013002401880b0801305d4004809100fe02fc01280a90b0206040b68ce7000204040054009810e0024045c0331961021e0cb803f01e630dc0b9807b82ee0374725403f8b3201ec2ab8087017e022c2ac8197001200fc0778b4f015200047e0871f0dce05d40c98126807f155c3588087059e156404581b1001200fc15284b10796347a045c0870ab200ca043c559196101ee2c18559010e00cc057807a810f156435880870432160c80285991e2a022c1668dd9013e06e457c83f10aae02a42548765036200242b5408b8ab2031c273858300f73c5403d40878b061ac42cc85b7081615646ec8cb080972dec0668618808b18940c0402f8236063a016c19900661614045802d005e02a403f82d5194201144fc80e5009608445aa8685002a0a8407d815880971614396800106f600cc6508197034a024c11e8a071f4a2eec38b84bf1c061aa46d38296805f00bc016c02d01160b5c02580a900fe065c4658087006a00cc2c280e51782038c0478131013200042948f08811f05bc23c8188810f232c01a806195f20262025c58500923632016c0af011d00ae03f88cb00360df40158061010e00b4046804b078d024e0a582c2811f00cc03d408b833200cc15c81df0152068c047801b000227e403f81970116104c05f8c4f0126253a0d1c03301ca02fc0ef80a900fe065c28582b503923fd438b872309ee3f1c0008c491861067e16d859d0b6d038e5dd80e3178106660c3803380662e3c0b980e102d900ce11c80330b0a35c401989f90f8640142ae409381262bda0cbc093139901f6049807c819f024c067415981260562064c093019104de0498136832b024c47e419381261fea0c8c0930f8d063e0498aac831b024c502418b812629420c4c0931241060604989ca82fb024c3dc417b81262ac20bcc0930fad05de049897682eb024c4d241738126255a0b8c093131505be049891282db024c4d841178bee0b543ed86b1048e0afc03f80df082a027408b813482d706640e182230499059e27480d082c7105c6f885e71bf9057e0b38bf0810b06c406e8085016503663f080d90b71056e0ad815f02c607c40b3cd2506d234aa0b1cd5d06d222b20afc15b06de0d8c45681f11a5d056e0ad814903e2301c1b08c0482b72fc40f88c0282932fcc1b08bf6828f057c0a38d2906c234b20a3c36506d634920a2c0dd02c905060568daf19d104be4708072824f0c7c1d1405380a619da092c053188d0136029804c823b014c64a411980a637ba08bc0531019044e029878e8197014c065410d80a62412085c05304b104060299036819b014c06640f780a63b5a07ac053197103c60298ef881db014c53d40e780a63b6206fc0531e4d036e029888281a7014c2eb403f81a600fa068c0530c19031e0298ede8187005c00c8524817b014c2fe8cb70bad02ee2c98616815f014c5b540a7929e123421b403180a63b92000c001014e156c5ab8031014d0006053855b000200c457140a78002)) (q (ReplayFast.packedGroup 5 0x4427187c3047616da008c891015617dc14a801e801700fc0058af9131e017a005c011000e000c01085f7007e004c01388df0046002c7ef802908be00ac30a855d131e00fc301819a8057000c2fb800718f6008414a8419005a180c0d8807100f6060c47080690ac500a60058fdf0046000c2fb8007007e00840088013004e237c63d80bf005640540168605005206c403882710b6a0ee402e8470805b1064658402b8006008401f80bf0b561574014c00300420a546c181b100e2060c0888025805206b2005c003007e001c01085f70022004c01388df000202fc14a84e9083a009430c858d0b56002c01584a7017a0672015c0a9032e1794035400b8ba6030c04a800a804b004400984e9000600fc00380210bee009c46f82cf012e00942e980951e9a129c6584025859e001c00180210bee31ec14a873b047a09a40ce80a9032e033c67580508047004400980bf0bee1f6c011802509d2107407b87f2804b3fe47ef8cb10bee185c2d58ff90006008414a81b100e2060c0888085005200e2011c0070006008401f8c8b0251004e2fb809d01d5004601f8f610022331c2798b4f099615a40654011807e3d840408af9000e000c01085f70fda0e5c01b83af0032002e05f82950aba01bc0b44007800600164c785f70af2164c77982e1017606841f880ac800716140688007002231b4170898f052a002c05d8923058a3bcc2c9807f0b0a00fc5c38003004a12ec02d80b51fbe00dc27c817f13260e1c12185730a0e07240ff83c71c2e02fc2ae81110fb2202409e8013000a253c3b688d311ae0c84468401391d623bc07c88e8800b090476486b50e0e179c4594003800e00447798053000a001c0088c6d131e0a5400580bb0b263bcc2c2803f09f2194c0c283f5007a004c0798137055233dc0018cee8027001c00580bb0022263c779800509f20fd463681851b320a5405f807117020442002c011000e161465680048023001c0058ef30b0a002406f8d8d016a0122005c5f700820022003c07f0b0a00fc00385cf0bee17d401a85ed001200b407980a9032e01f415f872d02460004074818102e6032472981630e12094c1d240078016002408f801301be01fc2c2803f000e006c7ef80110c32185c01688af004e16dc0158043102a13e46408023058607fc1e3889b01ce030c0854023856a021c108808d0ac900460098288800f002c00480df000e13a4618811f002602b2003c00b00121614003872d02aa002c003808b018202fc01f8b8501be01fc00880710045004605c8fa0801701fc008800a800b00140b34011822e0134008408787822c7c108404d80fe232c094401180e6) (ReplayFast.packedGroup 4 0x647d0860308c203740c1806f025d000e006855b002216ac001800b0026180c00a80bf036203740c18e170166019c3fe4015817e06c43d6807100c5004e00685ed000e002c7d0401181ba00342ad800300161eb400685ed0c2e00fc003800b00223de47d04011801a000c2ad81b1007e001c4d5800b053e2b92007cae50c06003c02c8146801f1dac301814d02be05240a7854506de34ba006ccb10017001c004800319ca0b343a5800b001a00ec81c85ad0b66034430c861d098e173c3788c10801b001c0048ce500061d2c166801b1fbe00d4025400b8006001c0048ce5001a020c0928088800f002c08c80070832028c2fb80030042001c80a82d50016106414a80bf001e06c400887ad030601cc3bb8cdd0c0609c40838ce102a603fa008d01505aa0a542fb84190006007a007c0a9005e065a005c60b0006263c2fb800b001e106430b80111862049411d885a802313e40528056801f000c2fb8007001e00fc010855d0c061d7463d81b10016205405f82950b5616b42558075030604b421d861502ca044c71e804f027e2bf2007c5f7007e002c40a80070006008400885ab017e06c42ae800f0306004c70b8e3d00de051c00b80150186015473e807902660362009c1b1004a2462008c60b000e000c010898f0bee405420c861705aa))) (q (q (ReplayFast.packedGroup 3 0x2e00589290eb5002e37a871d130e31fc4bd40078ab62612002c55b000e002c6c1800d001e00141628115052a00444a181151ed61c8435682951c9625ba008caab147a27c45798241018a392a007c0071b06156c4c280070016360c2ad85ed124640542c6800d022a3dac38b8723001e28ac03689d2801f001c00582950ab6360c08a800d1ed61c84356879d202a16343ed898f017e392c4f28151021e2aa2006c03f130d002e50a8002800f156c0d880bf0bda000c01f800902d600c4082801d1ace047c34388a3022a164c05d833b0286037400789868007002c01f8065001a00fc00385ed001600440018815203e) (ReplayFast.packedGroup 2 0x44d48d6719422b3404d86ab0e3a29244e240018c4a0002003c0010c4a253c0708848800b0114000c00102e2000c019810500120a542fb898f00421a6c636804701590006001855b000a232c00084530af60022000c003000a328405780bf000e14bc2c28101000225f4209803f001628fc5198077014d)) (q (ReplayFast.packedGroup 1 0x17b42ad8003000200246b3811f000e232c0ae80610955001e0028009000600742f680bb1de6359c08f815d021e12aa000c0050ab6000c01f8295000e) (ReplayFast.packedGroup 0 0xa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25259 : (runProg 6 (evenMask 217) (s25259,get4 s25259 0) p25259).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h10 h20 h23 h64 h72 h76 h79 h84 h90 h94 h100 h112 h116 h120 h127
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s25259 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4594 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1108,Z5262,Z1108,Z1108⟩,⟨Z2048,Z6814,Z2048,Z2048⟩,(R (R Z3095 u52 52) u58 58)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4842 u76 76) u100 100) u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1391,Z5439,Z1391,Z1391⟩,⟨Z2247,Z7018,Z2247,Z2247⟩,Z3475⟩,⟨⟨(R u10 Z548 10),Z5008,(R u10 Z548 10),(R u10 Z548 10)⟩,⟨(R u65 Z1689 65),(R Z5670 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u64 Z2471 64),Z7468,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3725⟩,⟨⟨(R (R (R (R Z806 u72 72) u76 76) u79 79) u112 112),(R (R Z5119 u20 20) u84 84),(R (R (R (R Z806 u72 72) u76 76) u79 79) u112 112),(R (R (R (R Z806 u72 72) u76 76) u79 79) u112 112)⟩,⟨Z1894,Z6074,Z1894,Z1894⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7750,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,(R (R Z4052 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4716,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1171 71),Z5308,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2117 121),Z6856,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R Z4890 u76 76),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5490 u112 112),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2264,Z7220,Z2264,Z2264⟩,Z3546⟩,⟨⟨Z564,(R Z5040 u112 112),Z564,Z564⟩,⟨Z1726,(R Z5725 u112 112),Z1726,Z1726⟩,⟨(R u121 Z2550 121),Z7530,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3783⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5141 u20 20) u84 84) u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1937,Z6542,Z1937,Z1937⟩,⟨(R u127 Z2865 127),Z7829,(R u127 Z2865 127),(R u127 Z2865 127)⟩,(R (R Z4146 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4757 u20 20) u76 76) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u57 Z1242 57),(R Z5348 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2186 u74 74),Z6910,(R Z2186 u74 74),(R Z2186 u74 74)⟩,Z3359⟩,⟨⟨(R u7 Z344 7),Z4924,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5599,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7273,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3627⟩,⟨⟨(R u10 Z657 10),(R (R (R Z5073 u20 20) u84 84) u90 90),(R u10 Z657 10),(R u10 Z657 10)⟩,⟨(R Z1762 u100 100),Z5777,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2625,Z7591,Z2625,Z2625⟩,Z3854⟩,⟨⟨(R Z966 u84 84),(R (R Z5167 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1968,Z6748,Z1968,Z1968⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4305 u90 90)⟩⟩,⟨⟨⟨Z159,(R (R Z4794 u76 76) u90 90),Z159,Z159⟩,⟨Z1358,(R (R Z5390 u90 90) u112 112),Z1358,Z1358⟩,⟨Z2224,Z6972,Z2224,Z2224⟩,Z3422⟩,⟨⟨(R u10 Z456 10),Z4955,(R u10 Z456 10),(R u10 Z456 10)⟩,⟨Z1623,(R Z5625 u112 112),Z1623,Z1623⟩,⟨(R u126 Z2384 126),Z7407,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3670⟩,⟨⟨(R u7 Z716 7),(R (R Z5093 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1820,Z5833,Z1820,Z1820⟩,⟨Z2735,Z7668,Z2735,Z2735⟩,(R Z3973 u76 76)⟩,⟨⟨Z1060,(R Z5215 u112 112),Z1060,Z1060⟩,⟨(R u7 Z1995 7),Z6772,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3020 57),Z4446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4644,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1121,Z5269,Z1121,Z1121⟩,⟨(R Z2055 u56 56),Z6831,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u126 Z3205 126)⟩,⟨⟨Z269,(R Z4849 u76 76),Z269,Z269⟩,⟨Z1395,(R Z5457 u112 112),Z1395,Z1395⟩,⟨Z2251,Z7188,Z2251,Z2251⟩,Z3503⟩,⟨⟨Z552,(R Z5014 u112 112),Z552,Z552⟩,⟨(R u65 Z1698 65),(R (R Z5680 u100 100) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2509 57),Z7483,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3737⟩,⟨⟨Z811,(R (R Z5123 u20 20) u84 84),Z811,Z811⟩,⟨Z1902,Z6206,Z1902,Z1902⟩,⟨(R u126 Z2816 126),Z7763,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4116⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4738 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1182,(R Z5325 u90 90),Z1182,Z1182⟩,⟨(R u121 Z2125 121),Z6860,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3319⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4905 u20 20) u84 84) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5512,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2289 u100 100) u112 112),Z7243,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,Z3566⟩,⟨⟨Z620,Z5052,Z620,Z620⟩,⟨Z1735,(R Z5734 u112 112),Z1735,Z1735⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7541,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3805⟩,⟨⟨(R Z887 u20 20),(R (R (R Z5150 u20 20) u84 84) u112 112),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1951,Z6614,Z1951,Z1951⟩,(R u120 Z2908 120),(R (R Z4158 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R (R Z4761 u20 20) u76 76) u84 84) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u121 Z1276 121),(R (R (R Z5356 u90 90) u100 100) u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2194,Z6922,Z2194,Z2194⟩,Z3378⟩,⟨⟨(R u10 (R u1 Z395 1) 10),(R Z4930 u112 112),(R u10 (R u1 Z395 1) 10),(R u10 (R u1 Z395 1) 10)⟩,⟨Z1580,Z5606,Z1580,Z1580⟩,⟨Z2326,Z7283,Z2326,Z2326⟩,Z3641⟩,⟨⟨Z682,(R (R (R Z5078 u20 20) u84 84) u90 90),Z682,Z682⟩,⟨Z1773,(R Z5789 u112 112),Z1773,Z1773⟩,⟨(R Z2637 u52 52),Z7596,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3862⟩,⟨⟨Z1023,(R (R (R Z5174 u20 20) u84 84) u112 112),Z1023,Z1023⟩,⟨Z1973,Z6753,Z1973,Z1973⟩,(R u121 Z2953 121),(R Z4322 u100 100)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4811 u76 76),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1368,(R (R Z5399 u90 90) u112 112),Z1368,Z1368⟩,⟨Z2235,Z6982,Z2235,Z2235⟩,Z3428⟩,⟨⟨(R u10 Z464 10),Z4969,(R u10 Z464 10),(R u10 Z464 10)⟩,⟨Z1640,(R Z5632 u112 112),Z1640,Z1640⟩,⟨(R Z2396 u112 112),Z7427,(R Z2396 u112 112),(R Z2396 u112 112)⟩,Z3689⟩,⟨⟨(R u7 Z723 7),(R (R Z5097 u20 20) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1827,(R Z5843 u112 112),Z1827,Z1827⟩,⟨Z2757,Z7705,Z2757,Z2757⟩,(R (R Z4002 u76 76) u100 100)⟩,⟨⟨Z1073,Z5236,Z1073,Z1073⟩,⟨(R u71 Z2010 71),Z6786,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z3033 57),(R Z4472 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4658 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1127 u94 94),Z5273,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2086 57),Z6840,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u127 Z3255 127)⟩,⟨⟨(R Z294 u72 72),(R Z4862 u76 76),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1401,Z5471,Z1401,Z1401⟩,⟨Z2255,Z7197,Z2255,Z2255⟩,Z3521⟩,⟨⟨Z556,Z5021,Z556,Z556⟩,⟨(R u65 Z1704 65),(R (R Z5691 u100 100) u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2524 57),Z7508,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3756⟩,⟨⟨(R u1 Z827 1),(R (R (R Z5129 u20 20) u84 84) u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1920,Z6362,Z1920,Z1920⟩,⟨(R u120 Z2852 120),Z7778,(R u120 Z2852 120),(R u120 Z2852 120)⟩,(R (R (R Z4127 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R Z4746 u76 76),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R (R (R Z1207 u20 20) u23 23) u56 56),(R (R Z5340 u90 90) u100 100),(R (R (R Z1207 u20 20) u23 23) u56 56),(R (R (R Z1207 u20 20) u23 23) u56 56)⟩,⟨Z2136,Z6865,Z2136,Z2136⟩,Z3326⟩,⟨⟨(R u7 Z336 7),(R (R Z4911 u20 20) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5540,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),Z7252,(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,Z3579⟩,⟨⟨Z635,(R (R (R Z5061 u20 20) u84 84) u100 100),Z635,Z635⟩,⟨Z1746,Z5759,Z1746,Z1746⟩,⟨(R u116 Z2589 116),Z7553,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3824⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5155 u20 20) u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1956,Z6650,Z1956,Z1956⟩,(R u120 (R u116 Z2916 116) 120),(R (R Z4168 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1282 u90 90),(R Z5371 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2210,Z6936,Z2210,Z2210⟩,Z3385⟩,⟨⟨(R u65 Z427 65),(R Z4942 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u127 Z1588 127),Z5611,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2336,Z7302,Z2336,Z2336⟩,Z3647⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R (R (R Z5082 u20 20) u84 84) u90 90),(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨Z1802,(R Z5800 u112 112),Z1802,Z1802⟩,⟨(R u116 Z2646 116),Z7608,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3875⟩,⟨⟨(R Z1047 u23 23),(R (R Z5188 u20 20) u84 84),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z1977,Z6757,Z1977,Z1977⟩,(R u121 Z2961 121),Z4362⟩⟩,⟨⟨⟨(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R Z4830 u76 76),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100)⟩,⟨Z1373,(R Z5408 u90 90),Z1373,Z1373⟩,⟨Z2239,Z6994,Z2239,Z2239⟩,Z3445⟩,⟨⟨Z515,Z4980,Z515,Z515⟩,⟨(R (R Z1656 u94 94) u128 128),Z5638,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2423,Z7447,Z2423,Z2423⟩,Z3708⟩,⟨⟨Z770,(R (R (R Z5103 u20 20) u84 84) u100 100),Z770,Z770⟩,⟨Z1836,Z5858,Z1836,Z1836⟩,⟨(R Z2767 u125 125),Z7714,(R Z2767 u125 125),(R Z2767 u125 125)⟩,(R Z4014 u76 76)⟩,⟨⟨Z1077,Z5241,Z1077,Z1077⟩,⟨(R u71 Z2018 71),Z6798,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z3048 121),(R (R Z4488 u100 100) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4686,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1163 71),(R Z5285 u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2097 57),Z6844,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨Z298,(R Z4874 u76 76),Z298,Z298⟩,⟨Z1410,(R Z5481 u112 112),Z1410,Z1410⟩,⟨Z2259,Z7208,Z2259,Z2259⟩,Z3530⟩,⟨⟨(R u10 Z560 10),Z5034,(R u10 Z560 10),(R u10 Z560 10)⟩,⟨Z1714,(R Z5710 u112 112),Z1714,Z1714⟩,⟨(R u121 Z2542 121),Z7524,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3776⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5134 u20 20) u84 84) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1924,Z6410,Z1924,Z1924⟩,⟨(R u127 (R u120 Z2856 120) 127),Z7808,(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩,(R (R Z4134 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4753 u20 20) u76 76) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u120 Z1223 120),(R Z5344 u90 90),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2164,Z6874,Z2164,Z2164⟩,Z3352⟩,⟨⟨(R u7 Z340 7),(R (R Z4915 u20 20) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1487,(R (R Z5591 u100 100) u112 112),Z1487,Z1487⟩,⟨Z2313,Z7266,Z2313,Z2313⟩,Z3595⟩,⟨⟨(R Z651 u79 79),(R (R (R Z5066 u20 20) u84 84) u112 112),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1758,(R Z5769 u112 112),Z1758,Z1758⟩,⟨(R u116 Z2599 116),Z7578,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3837⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5161 u20 20) u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1961,Z6716,Z1961,Z1961⟩,(R u57 Z2941 57),Z4248⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4777 u76 76) u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1346,(R Z5377 u90 90),Z1346,Z1346⟩,⟨Z2219,Z6949,Z2219,Z2219⟩,Z3413⟩,⟨⟨(R u10 Z443 10),(R Z4947 u90 90),(R u10 Z443 10),(R u10 Z443 10)⟩,⟨(R u127 Z1597 127),(R Z5618 u112 112),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R Z2346 u125 125),Z7370,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3661⟩,⟨⟨(R u7 Z707 7),(R (R Z5088 u20 20) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1815 u100 100),(R Z5819 u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7639,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,(R (R Z3903 u20 20) u84 84)⟩,⟨⟨Z1053,(R (R Z5201 u90 90) u112 112),Z1053,Z1053⟩,⟨(R u7 Z1987 7),Z6761,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4422 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4836 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1386,Z5433,Z1386,Z1386⟩,⟨Z2243,Z6998,Z2243,Z2243⟩,Z3469⟩,⟨⟨(R (R Z541 u76 76) u79 79),Z4987,(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R u1 Z1666 1),Z5648,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2449 u79 79) u112 112),Z7454,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,Z3716⟩,⟨⟨Z779,(R (R (R Z5115 u20 20) u84 84) u100 100),Z779,Z779⟩,⟨Z1874,Z5998,Z1874,Z1874⟩,⟨(R u126 (R u120 Z2800 120) 126),Z7743,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,(R Z4042 u76 76)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z5256 u100 100),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2023 71),Z6808,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z3058 121),(R Z4562 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4622 u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1112,Z5264,Z1112,Z1112⟩,⟨Z2052,Z6821,Z2052,Z2052⟩,(R u116 Z3117 116)⟩,⟨⟨Z247,(R (R Z4843 u76 76) u100 100),Z247,Z247⟩,⟨Z1392,Z5441,Z1392,Z1392⟩,⟨Z2248,Z7180,Z2248,Z2248⟩,Z3489⟩,⟨⟨(R u10 Z549 10),Z5010,(R u10 Z549 10),(R u10 Z549 10)⟩,⟨(R u65 Z1692 65),(R (R Z5673 u100 100) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2472,Z7469,Z2472,Z2472⟩,Z3727⟩,⟨⟨(R (R (R Z807 u76 76) u79 79) u112 112),(R (R (R Z5120 u20 20) u84 84) u112 112),(R (R (R Z807 u76 76) u79 79) u112 112),(R (R (R Z807 u76 76) u79 79) u112 112)⟩,⟨Z1897,Z6086,Z1897,Z1897⟩,⟨(R u126 (R u120 Z2812 120) 126),Z7751,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,Z4070⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4733 u20 20) u76 76) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1172 71),(R Z5314 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2119 121),Z6857,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨(R u71 Z325 71),(R Z4892 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5492 u112 112),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2266,Z7222,Z2266,Z2266⟩,Z3550⟩,⟨⟨Z599,Z5043,Z599,Z599⟩,⟨Z1729,Z5730,Z1729,Z1729⟩,⟨(R u121 Z2551 121),Z7532,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3784⟩,⟨⟨Z859,(R (R Z5142 u20 20) u84 84),Z859,Z859⟩,⟨(R (R Z1945 u46 46) u54 54),Z6554,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u127 Z2866 127),(R (R Z4150 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4758 u20 20) u76 76) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u57 Z1248 57),(R Z5350 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2187 u74 74),Z6912,(R Z2187 u74 74),(R Z2187 u74 74)⟩,Z3372⟩,⟨⟨Z387,(R Z4925 u100 100),Z387,Z387⟩,⟨(R (R Z1498 u94 94) u125 125),Z5600,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2322,Z7274,Z2322,Z2322⟩,Z3632⟩,⟨⟨(R u10 Z663 10),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u10 Z663 10),(R u10 Z663 10)⟩,⟨(R Z1764 u100 100),Z5779,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2629,Z7592,Z2629,Z2629⟩,Z3858⟩,⟨⟨(R Z967 u84 84),(R (R Z5170 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1969,Z6749,Z1969,Z1969⟩,(R u121 Z2949 121),(R Z4306 u90 90)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4797 u76 76) u90 90),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1361,(R Z5395 u90 90),Z1361,Z1361⟩,⟨Z2226,Z6975,Z2226,Z2226⟩,Z3424⟩,⟨⟨(R u10 Z459 10),(R Z4959 u112 112),(R u10 Z459 10),(R u10 Z459 10)⟩,⟨(R u64 Z1626 64),Z5626,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u126 Z2391 126),Z7413,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3674⟩,⟨⟨(R u7 Z719 7),(R (R Z5094 u20 20) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1822,(R Z5838 u112 112),Z1822,Z1822⟩,⟨(R (R Z2740 u54 54) u61 61),Z7669,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z3974 u76 76)⟩,⟨⟨Z1064,Z5220,Z1064,Z1064⟩,⟨(R u7 Z1996 7),Z6779,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3021 57),Z4448⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4650 u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1123 u94 94),(R Z5270 u112 112),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u120 Z2059 120),Z6832,(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u126 Z3207 126)⟩,⟨⟨Z270,(R Z4850 u76 76),Z270,Z270⟩,⟨Z1397,Z5462,Z1397,Z1397⟩,⟨Z2252,Z7192,Z2252,Z2252⟩,Z3505⟩,⟨⟨Z553,Z5015,Z553,Z553⟩,⟨(R u65 Z1700 65),(R Z5685 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2512 57),Z7491,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3738⟩,⟨⟨(R u1 Z814 1),(R (R Z5125 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1903,Z6218,Z1903,Z1903⟩,⟨(R u126 Z2818 126),Z7765,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4124 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4741 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1203 u20 20) u23 23),(R Z5327 u90 90),(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨(R u121 Z2126 121),Z6862,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3321⟩,⟨⟨(R u71 Z332 71),(R (R Z4906 u20 20) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1447,Z5515,Z1447,Z1447⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),Z7244,(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,Z3568⟩,⟨⟨Z621,(R (R (R Z5057 u20 20) u84 84) u90 90),Z621,Z621⟩,⟨Z1738,(R Z5736 u112 112),Z1738,Z1738⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7542,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3806⟩,⟨⟨Z897,(R (R Z5151 u20 20) u84 84),Z897,Z897⟩,⟨Z1952,Z6630,Z1952,Z1952⟩,(R u120 (R u116 Z2910 116) 120),(R (R (R Z4162 u20 20) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u121 Z1277 121),(R (R Z5361 u90 90) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2196,Z6925,Z2196,Z2196⟩,Z3380⟩,⟨⟨(R u10 (R u1 Z396 1) 10),Z4933,(R u10 (R u1 Z396 1) 10),(R u10 (R u1 Z396 1) 10)⟩,⟨Z1581,Z5608,Z1581,Z1581⟩,⟨Z2330,Z7287,Z2330,Z2330⟩,Z3642⟩,⟨⟨Z687,(R (R (R Z5079 u20 20) u84 84) u90 90),Z687,Z687⟩,⟨Z1787,Z5794,Z1787,Z1787⟩,⟨(R u116 Z2642 116),Z7598,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3863⟩,⟨⟨Z1032,(R (R (R Z5176 u20 20) u84 84) u112 112),Z1032,Z1032⟩,⟨Z1974,Z6754,Z1974,Z1974⟩,(R u121 Z2955 121),Z4330⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4826 u76 76) u100 100),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1369,(R (R Z5401 u90 90) u112 112),Z1369,Z1369⟩,⟨Z2236,Z6985,Z2236,Z2236⟩,Z3430⟩,⟨⟨Z503,Z4970,Z503,Z503⟩,⟨Z1649,(R Z5633 u112 112),Z1649,Z1649⟩,⟨Z2401,Z7437,Z2401,Z2401⟩,Z3691⟩,⟨⟨(R u7 Z725 7),(R (R Z5098 u20 20) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1829,(R Z5845 u112 112),Z1829,Z1829⟩,⟨Z2758,Z7707,Z2758,Z2758⟩,(R (R Z4004 u76 76) u100 100)⟩,⟨⟨Z1074,Z5237,Z1074,Z1074⟩,⟨(R u71 Z2012 71),Z6788,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z3034 57),(R Z4474 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4660 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1128 u94 94),Z5275,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2089 57),Z6841,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u127 Z3256 127)⟩,⟨⟨(R Z295 u72 72),(R Z4863 u76 76),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1404,(R Z5474 u112 112),Z1404,Z1404⟩,⟨Z2256,Z7198,Z2256,Z2256⟩,Z3524⟩,⟨⟨(R u10 Z557 10),Z5027,(R u10 Z557 10),(R u10 Z557 10)⟩,⟨Z1706,(R Z5696 u100 100),Z1706,Z1706⟩,⟨(R u121 Z2535 121),Z7512,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3757⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5130 u20 20) u84 84) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1921,Z6370,Z1921,Z1921⟩,⟨(R u127 (R u120 Z2853 120) 127),Z7798,(R u127 (R u120 Z2853 120) 127),(R u127 (R u120 Z2853 120) 127)⟩,(R (R (R Z4128 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4749 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1210,(R Z5341 u90 90),Z1210,Z1210⟩,⟨(R u10 Z2140 10),Z6866,(R u10 Z2140 10),(R u10 Z2140 10)⟩,Z3339⟩,⟨⟨(R u7 Z337 7),(R (R Z4912 u20 20) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5587 u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),Z7253,(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,Z3589⟩,⟨⟨(R Z646 u79 79),(R (R Z5063 u20 20) u84 84),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1755,(R Z5761 u112 112),Z1755,Z1755⟩,⟨(R u116 Z2590 116),Z7557,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3830⟩,⟨⟨(R Z913 u84 84),(R (R Z5157 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1957,Z6674,Z1957,Z1957⟩,(R u120 (R u116 Z2917 116) 120),(R (R Z4170 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4768 u76 76) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u10 Z1296 10),(R Z5373 u90 90),(R u10 Z1296 10),(R u10 Z1296 10)⟩,⟨Z2212,Z6939,Z2212,Z2212⟩,Z3386⟩,⟨⟨(R u65 Z428 65),(R Z4943 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1590,Z5612,Z1590,Z1590⟩,⟨(R Z2342 u125 125),Z7303,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3651⟩,⟨⟨(R Z702 u94 94),(R (R (R Z5083 u20 20) u84 84) u90 90),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1805,Z5805,Z1805,Z1805⟩,⟨(R u116 Z2647 116),Z7613,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3881⟩,⟨⟨(R Z1049 u23 23),(R Z5195 u90 90),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u7 Z1981 7),Z6758,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2962 121),Z4380⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4831 u76 76) u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1376,(R Z5413 u90 90),Z1376,Z1376⟩,⟨Z2240,Z6995,Z2240,Z2240⟩,Z3446⟩,⟨⟨Z519,(R Z4984 u112 112),Z519,Z519⟩,⟨(R (R Z1658 u94 94) u128 128),Z5639,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u127 Z2439 127),Z7448,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3710⟩,⟨⟨Z771,(R (R Z5107 u20 20) u84 84),Z771,Z771⟩,⟨(R Z1839 u52 52),Z5962,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R Z2769 u125 125),Z7734,(R Z2769 u125 125),(R Z2769 u125 125)⟩,(R (R Z4022 u76 76) u112 112)⟩,⟨⟨Z1079,Z5243,Z1079,Z1079⟩,⟨(R u71 Z2019 71),Z6799,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u127 (R u121 Z3055 121) 127),(R Z4508 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4688,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1165 71),Z5290,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2099 57),Z6848,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨(R u7 Z304 7),(R Z4881 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1413,Z5486,Z1413,Z1413⟩,⟨Z2260,Z7210,Z2260,Z2260⟩,Z3531⟩,⟨⟨(R u10 Z561 10),(R Z5036 u112 112),(R u10 Z561 10),(R u10 Z561 10)⟩,⟨Z1720,Z5715,Z1720,Z1720⟩,⟨(R u121 Z2544 121),Z7525,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3778⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5136 u20 20) u84 84) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1925,Z6422,Z1925,Z1925⟩,⟨(R u127 (R u120 Z2859 120) 127),Z7814,(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩,(R (R Z4138 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4754 u20 20) u76 76) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1229 u72 72) u84 84),(R (R Z5345 u90 90) u112 112),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨Z2173,Z6878,Z2173,Z2173⟩,Z3353⟩,⟨⟨(R u7 Z341 7),(R (R Z4917 u20 20) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1490,(R Z5592 u100 100),Z1490,Z1490⟩,⟨(R (R Z2316 u46 46) u61 61),Z7267,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3611⟩,⟨⟨Z652,(R (R Z5067 u20 20) u84 84),Z652,Z652⟩,⟨(R Z1759 u100 100),(R Z5770 u112 112),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 Z2602 116),Z7588,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3839⟩,⟨⟨(R (R Z938 u20 20) u23 23),(R (R Z5163 u20 20) u84 84),(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨Z1963,Z6721,Z1963,Z1963⟩,(R u57 Z2945 57),(R Z4262 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4784 u76 76) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1347,(R Z5380 u90 90),Z1347,Z1347⟩,⟨Z2220,Z6955,Z2220,Z2220⟩,Z3415⟩,⟨⟨(R u10 Z452 10),(R Z4948 u90 90),(R u10 Z452 10),(R u10 Z452 10)⟩,⟨(R Z1600 u79 79),Z5619,(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R Z2347 u125 125),Z7378,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3663⟩,⟨⟨(R u7 Z710 7),(R (R Z5089 u20 20) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1816 u100 100),(R Z5821 u112 112),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7648,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3915⟩,⟨⟨Z1054,(R Z5202 u90 90),Z1054,Z1054⟩,⟨(R u7 Z1990 7),Z6763,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 (R u121 Z2996 121) 126),Z4430⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4838 u76 76) u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1388,Z5435,Z1388,Z1388⟩,⟨Z2244,Z7002,Z2244,Z2244⟩,Z3470⟩,⟨⟨(R Z543 u76 76),Z4989,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u1 Z1672 1),(R (R Z5656 u100 100) u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2459,Z7461,Z2459,Z2459⟩,Z3719⟩,⟨⟨Z780,(R (R Z5116 u20 20) u84 84),Z780,Z780⟩,⟨Z1879,Z6002,Z1879,Z1879⟩,⟨(R u126 Z2803 126),Z7744,(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R (R Z4049 u20 20) u84 84)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z5258,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2030,Z6810,Z2030,Z2030⟩,(R u121 Z3059 121),(R Z4564 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4624 u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1114,Z5266,Z1114,Z1114⟩,⟨(R Z2053 u56 56),Z6822,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R Z3120 u128 128)⟩,⟨⟨Z267,(R (R Z4845 u76 76) u100 100),Z267,Z267⟩,⟨Z1393,(R (R Z5447 u100 100) u112 112),Z1393,Z1393⟩,⟨Z2249,Z7181,Z2249,Z2249⟩,Z3498⟩,⟨⟨(R u10 Z550 10),Z5012,(R u10 Z550 10),(R u10 Z550 10)⟩,⟨(R u65 Z1694 65),(R Z5674 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u64 Z2474 64),Z7470,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3729⟩,⟨⟨(R (R (R Z808 u72 72) u79 79) u112 112),(R (R Z5121 u20 20) u84 84),(R (R (R Z808 u72 72) u79 79) u112 112),(R (R (R Z808 u72 72) u79 79) u112 112)⟩,⟨Z1899,Z6194,Z1899,Z1899⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7754,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,(R Z4094 u112 112)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4734 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1174 71),(R (R Z5320 u90 90) u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2121 121),Z6858,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨(R u71 Z326 71),(R Z4899 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5497,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2268,Z7231,Z2268,Z2268⟩,Z3563⟩,⟨⟨Z603,Z5045,Z603,Z603⟩,⟨Z1732,(R Z5732 u112 112),Z1732,Z1732⟩,⟨Z2556,Z7539,Z2556,Z2556⟩,Z3789⟩,⟨⟨Z864,(R (R Z5146 u20 20) u84 84),Z864,Z864⟩,⟨(R (R Z1949 u46 46) u54 54),Z6602,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u127 Z2869 127),(R (R Z4152 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4759 u20 20) u76 76) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u57 Z1250 57),(R (R Z5353 u90 90) u100 100),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2188 u74 74),Z6913,(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3373⟩,⟨⟨(R u10 (R u1 Z389 1) 10),Z4926,(R u10 (R u1 Z389 1) 10),(R u10 (R u1 Z389 1) 10)⟩,⟨Z1553,(R Z5601 u112 112),Z1553,Z1553⟩,⟨Z2323,Z7278,Z2323,Z2323⟩,Z3633⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R (R Z5076 u20 20) u84 84) u90 90) u100 100),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1770,Z5781,Z1770,Z1770⟩,⟨Z2632,Z7593,Z2632,Z2632⟩,Z3859⟩,⟨⟨(R Z968 u84 84),(R (R (R Z5172 u20 20) u84 84) u112 112),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1971,Z6750,Z1971,Z1971⟩,(R u121 Z2951 121),(R Z4307 u90 90)⟩⟩,⟨⟨⟨Z163,(R Z4800 u76 76),Z163,Z163⟩,⟨Z1364,(R (R Z5397 u90 90) u112 112),Z1364,Z1364⟩,⟨Z2228,Z6976,Z2228,Z2228⟩,Z3425⟩,⟨⟨(R u10 Z461 10),Z4962,(R u10 Z461 10),(R u10 Z461 10)⟩,⟨Z1637,Z5628,Z1637,Z1637⟩,⟨(R u126 Z2393 126),Z7415,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3675⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5095 u20 20) u84 84) u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1823,(R Z5839 u112 112),Z1823,Z1823⟩,⟨(R (R Z2741 u54 54) u61 61),Z7690,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R (R Z3978 u20 20) u76 76) u84 84)⟩,⟨⟨Z1070,Z5222,Z1070,Z1070⟩,⟨(R u7 Z1997 7),Z6783,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3022 57),Z4462⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4652 u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1124 u94 94),Z5271,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u112 112),Z6834,(R (R (R Z2078 u72 72) u100 100) u112 112),(R (R (R Z2078 u72 72) u100 100) u112 112)⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z292,(R Z4857 u76 76),Z292,Z292⟩,⟨Z1398,(R Z5466 u112 112),Z1398,Z1398⟩,⟨Z2253,Z7194,Z2253,Z2253⟩,Z3517⟩,⟨⟨Z554,Z5016,Z554,Z554⟩,⟨(R u65 Z1701 65),(R (R Z5688 u100 100) u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2518 57),Z7502,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3739⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5127 u20 20) u84 84) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1905,Z6266,Z1905,Z1905⟩,⟨Z2825,Z7769,Z2825,Z2825⟩,(R (R (R Z4125 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4744 u76 76) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R Z1205 u20 20) u23 23) u56 56),(R (R Z5333 u90 90) u112 112),(R (R (R Z1205 u20 20) u23 23) u56 56),(R (R (R Z1205 u20 20) u23 23) u56 56)⟩,⟨(R u121 Z2128 121),Z6863,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3323⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u79 79),(R (R Z4908 u20 20) u84 84),(R (R (R u71 Z333 71) u72 72) u79 79),(R (R (R u71 Z333 71) u72 72) u79 79)⟩,⟨Z1461,Z5519,Z1461,Z1461⟩,⟨(R (R Z2291 u76 76) u112 112),Z7249,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,Z3570⟩,⟨⟨Z631,(R (R Z5058 u20 20) u84 84),Z631,Z631⟩,⟨Z1743,Z5741,Z1743,Z1743⟩,⟨(R (R Z2585 u54 54) u58 58),Z7547,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3808⟩,⟨⟨Z909,(R (R Z5152 u20 20) u84 84),Z909,Z909⟩,⟨Z1954,Z6634,Z1954,Z1954⟩,(R u120 (R u116 Z2911 116) 120),(R (R (R Z4164 u20 20) u84 84) u112 112)⟩⟩,⟨⟨⟨(R Z87 u74 74),(R (R (R Z4763 u20 20) u76 76) u84 84),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u121 Z1279 121),(R (R Z5366 u90 90) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2198,Z6927,Z2198,Z2198⟩,Z3382⟩,⟨⟨(R u1 Z398 1),Z4935,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u127 Z1583 127),Z5609,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2332,Z7297,Z2332,Z2332⟩,Z3644⟩,⟨⟨Z693,(R (R (R Z5080 u20 20) u84 84) u90 90),Z693,Z693⟩,⟨Z1788,(R Z5796 u112 112),Z1788,Z1788⟩,⟨(R u116 Z2643 116),Z7605,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3866⟩,⟨⟨(R Z1044 u23 23),(R (R Z5181 u20 20) u84 84),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1975,Z6755,Z1975,Z1975⟩,(R u121 Z2956 121),(R Z4342 u112 112)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z4827 u76 76),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1370,(R Z5404 u90 90),Z1370,Z1370⟩,⟨Z2237,Z6988,Z2237,Z2237⟩,Z3441⟩,⟨⟨Z509,(R Z4972 u112 112),Z509,Z509⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5634 u112 112),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2402,Z7445,Z2402,Z2402⟩,Z3696⟩,⟨⟨Z758,(R (R Z5100 u20 20) u84 84),Z758,Z758⟩,⟨Z1831,(R Z5848 u112 112),Z1831,Z1831⟩,⟨Z2761,Z7708,Z2761,Z2761⟩,(R Z4006 u76 76)⟩,⟨⟨Z1075,Z5239,Z1075,Z1075⟩,⟨(R u71 Z2013 71),Z6789,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u127 (R u121 Z3045 121) 127),(R Z4478 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4666 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1158 71),(R Z5278 u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2091 57),Z6842,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u127 Z3257 127)⟩,⟨⟨(R Z296 u72 72),(R Z4866 u76 76),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1406,Z5475,Z1406,Z1406⟩,⟨Z2257,Z7202,Z2257,Z2257⟩,Z3525⟩,⟨⟨(R u10 Z558 10),Z5031,(R u10 Z558 10),(R u10 Z558 10)⟩,⟨Z1712,(R Z5700 u100 100),Z1712,Z1712⟩,⟨(R u121 Z2538 121),Z7518,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3763⟩,⟨⟨(R u65 Z845 65),(R (R (R (R Z5131 u20 20) u84 84) u100 100) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1922,Z6382,Z1922,Z1922⟩,⟨(R u120 Z2854 120),Z7799,(R u120 Z2854 120),(R u120 Z2854 120)⟩,(R (R Z4130 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4751 u20 20) u76 76) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u120 Z1212 120),(R Z5342 u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u10 Z2151 10),Z6868,(R u10 Z2151 10),(R u10 Z2151 10)⟩,Z3341⟩,⟨⟨(R u7 Z338 7),(R (R Z4913 u20 20) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1484,(R Z5589 u100 100),Z1484,Z1484⟩,⟨Z2295,Z7258,Z2295,Z2295⟩,Z3593⟩,⟨⟨(R Z647 u79 79),(R (R Z5064 u20 20) u84 84),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1756,Z5766,Z1756,Z1756⟩,⟨Z2596,Z7563,Z2596,Z2596⟩,Z3833⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5158 u20 20) u84 84) u112 112),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1959,Z6714,Z1959,Z1959⟩,(R u120 (R u116 Z2923 116) 120),(R (R Z4184 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4771 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5375 u90 90) u112 112),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2214,Z6941,Z2214,Z2214⟩,Z3388⟩,⟨⟨(R u65 Z430 65),(R (R Z4945 u90 90) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u127 Z1592 127),Z5613,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R Z2344 u125 125),Z7313,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3653⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R (R (R Z5084 u20 20) u84 84) u90 90),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨(R Z1813 u100 100),Z5812,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2665,Z7614,Z2665,Z2665⟩,(R Z3895 u76 76)⟩,⟨⟨Z1050,(R Z5197 u90 90),Z1050,Z1050⟩,⟨(R u7 Z1984 7),Z6759,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2963 121),Z4408⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4832 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1378,(R Z5424 u112 112),Z1378,Z1378⟩,⟨Z2241,Z6996,Z2241,Z2241⟩,Z3447⟩,⟨⟨Z535,Z4985,Z535,Z535⟩,⟨Z1659,Z5641,Z1659,Z1659⟩,⟨(R u127 Z2441 127),Z7450,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3712⟩,⟨⟨Z774,(R (R (R Z5108 u20 20) u84 84) u112 112),Z774,Z774⟩,⟨(R Z1844 u52 52),Z5974,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R Z2770 u125 125),Z7741,(R Z2770 u125 125),(R Z2770 u125 125)⟩,(R (R Z4024 u76 76) u112 112)⟩,⟨⟨Z1082,Z5245,Z1082,Z1082⟩,⟨(R u71 Z2021 71),Z6801,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u127 (R u121 Z3056 121) 127),Z4546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4702,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1167 71),(R Z5294 u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2112 121),Z6849,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨(R u7 Z306 7),(R (R Z4883 u76 76) u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1427,(R Z5488 u112 112),Z1427,Z1427⟩,⟨Z2261,Z7211,Z2261,Z2261⟩,Z3534⟩,⟨⟨(R u10 Z562 10),(R Z5037 u112 112),(R u10 Z562 10),(R u10 Z562 10)⟩,⟨Z1723,(R Z5718 u112 112),Z1723,Z1723⟩,⟨(R u121 Z2547 121),Z7526,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3780⟩,⟨⟨(R u65 Z853 65),(R (R Z5138 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1928,Z6506,Z1928,Z1928⟩,⟨(R u127 (R u120 Z2860 120) 127),Z7823,(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩,(R (R Z4140 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R (R (R Z4755 u20 20) u76 76) u84 84),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1235,(R Z5346 u90 90),Z1235,Z1235⟩,⟨Z2183,Z6880,Z2183,Z2183⟩,Z3355⟩,⟨⟨(R u7 Z342 7),(R (R Z4919 u20 20) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5596 u100 100),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7268,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3613⟩,⟨⟨(R u10 Z653 10),(R (R Z5069 u20 20) u84 84),(R u10 Z653 10),(R u10 Z653 10)⟩,⟨(R Z1760 u100 100),(R Z5772 u112 112),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2611,Z7589,Z2611,Z2611⟩,Z3840⟩,⟨⟨(R (R Z940 u20 20) u23 23),(R (R (R Z5165 u20 20) u84 84) u112 112),(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨Z1965,Z6724,Z1965,Z1965⟩,(R u57 Z2946 57),(R (R Z4286 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4786 u76 76) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1349,(R (R Z5383 u90 90) u112 112),Z1349,Z1349⟩,⟨Z2221,Z6961,Z2221,Z2221⟩,Z3417⟩,⟨⟨(R u10 Z453 10),(R Z4950 u90 90),(R u10 Z453 10),(R u10 Z453 10)⟩,⟨Z1606,Z5621,Z1606,Z1606⟩,⟨(R u126 Z2380 126),Z7401,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3665⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5090 u20 20) u84 84) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1817,Z5826,Z1817,Z1817⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z7660,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,Z3931⟩,⟨⟨Z1056,(R Z5204 u90 90),Z1056,Z1056⟩,⟨(R u7 Z1992 7),Z6764,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 (R u121 Z2997 121) 126),Z4440⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4839 u76 76) u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1389,(R Z5436 u112 112),Z1389,Z1389⟩,⟨Z2245,Z7009,Z2245,Z2245⟩,Z3471⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R (R Z4995 u100 100) u112 112),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R u1 Z1678 1),(R Z5661 u100 100),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2461,Z7463,Z2461,Z2461⟩,Z3722⟩,⟨⟨Z784,(R (R Z5117 u20 20) u84 84),Z784,Z784⟩,⟨Z1883,Z6014,Z1883,Z1883⟩,⟨(R u126 Z2806 126),Z7748,(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R (R Z4050 u20 20) u84 84)⟩,⟨⟨Z1103,Z5259,Z1103,Z1103⟩,⟨Z2035,Z6811,Z2035,Z2035⟩,(R u121 Z3060 121),Z4582⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4642,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1118,Z5268,Z1118,Z1118⟩,⟨(R Z2054 u56 56),Z6825,(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R u126 Z3204 126)⟩,⟨⟨Z268,(R (R Z4847 u76 76) u100 100),Z268,Z268⟩,⟨Z1394,(R Z5452 u100 100),Z1394,Z1394⟩,⟨Z2250,Z7183,Z2250,Z2250⟩,Z3501⟩,⟨⟨Z551,Z5013,Z551,Z551⟩,⟨(R u65 Z1695 65),(R Z5678 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2507,Z7479,Z2507,Z2507⟩,Z3733⟩,⟨⟨(R (R (R (R Z809 u72 72) u76 76) u79 79) u112 112),(R (R Z5122 u20 20) u84 84),(R (R (R (R Z809 u72 72) u76 76) u79 79) u112 112),(R (R (R (R Z809 u72 72) u76 76) u79 79) u112 112)⟩,⟨Z1900,Z6202,Z1900,Z1900⟩,⟨(R u126 Z2815 126),Z7759,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4098⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4736 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1175 71),(R Z5321 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2123 121),Z6859,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3317⟩,⟨⟨(R u71 Z328 71),(R (R Z4904 u20 20) u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5504,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2271,Z7241,Z2271,Z2271⟩,Z3564⟩,⟨⟨Z609,Z5047,Z609,Z609⟩,⟨Z1734,(R Z5733 u112 112),Z1734,Z1734⟩,⟨Z2560,Z7540,Z2560,Z2560⟩,Z3801⟩,⟨⟨Z882,(R (R Z5148 u20 20) u84 84),Z882,Z882⟩,⟨(R (R Z1950 u46 46) u54 54),Z6610,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u120 (R u116 Z2905 116) 120),(R (R Z4154 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4760 u20 20) u76 76) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u121 Z1274 121),(R (R Z5354 u90 90) u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2189,Z6920,Z2189,Z2189⟩,Z3375⟩,⟨⟨(R u10 (R u1 Z392 1) 10),Z4927,(R u10 (R u1 Z392 1) 10),(R u10 (R u1 Z392 1) 10)⟩,⟨(R (R Z1578 u23 23) u63 63),Z5602,(R (R Z1578 u23 23) u63 63),(R (R Z1578 u23 23) u63 63)⟩,⟨Z2325,Z7279,Z2325,Z2325⟩,Z3635⟩,⟨⟨Z680,(R (R (R Z5077 u20 20) u84 84) u90 90),Z680,Z680⟩,⟨Z1771,Z5784,Z1771,Z1771⟩,⟨(R Z2634 u52 52),Z7594,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3861⟩,⟨⟨Z969,(R (R (R Z5173 u20 20) u84 84) u112 112),Z969,Z969⟩,⟨Z1972,Z6751,Z1972,Z1972⟩,(R u121 Z2952 121),(R Z4308 u90 90)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4806 u76 76) u112 112),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1365,(R (R Z5398 u90 90) u112 112),Z1365,Z1365⟩,⟨Z2233,Z6978,Z2233,Z2233⟩,Z3427⟩,⟨⟨(R u10 Z462 10),Z4964,(R u10 Z462 10),(R u10 Z462 10)⟩,⟨Z1638,Z5630,Z1638,Z1638⟩,⟨(R u126 Z2394 126),Z7416,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3677⟩,⟨⟨(R u7 Z722 7),(R (R Z5096 u20 20) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1825,(R Z5841 u112 112),Z1825,Z1825⟩,⟨(R (R Z2744 u54 54) u61 61),Z7693,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R (R Z3980 u20 20) u76 76) u84 84)⟩,⟨⟨Z1072,Z5225,Z1072,Z1072⟩,⟨(R u71 Z2007 71),Z6785,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z3032 57),Z4464⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4654 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1126 u94 94),Z5272,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2083,Z6835,Z2083,Z2083⟩,(R u127 Z3254 127)⟩,⟨⟨Z293,(R (R Z4861 u76 76) u112 112),Z293,Z293⟩,⟨Z1400,Z5469,Z1400,Z1400⟩,⟨Z2254,Z7195,Z2254,Z2254⟩,Z3519⟩,⟨⟨Z555,Z5019,Z555,Z555⟩,⟨(R u65 Z1703 65),(R (R Z5689 u100 100) u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2521 57),Z7505,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3752⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5128 u20 20) u84 84) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1919,Z6322,Z1919,Z1919⟩,⟨(R (R (R Z2850 u23 23) u56 56) u63 63),Z7777,(R (R (R Z2850 u23 23) u56 56) u63 63),(R (R (R Z2850 u23 23) u56 56) u63 63)⟩,(R (R (R Z4126 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4745 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1206 u23 23) u56 56),(R Z5338 u90 90),(R (R Z1206 u23 23) u56 56),(R (R Z1206 u23 23) u56 56)⟩,⟨Z2131,Z6864,Z2131,Z2131⟩,Z3325⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4909 u20 20) u84 84) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5530 u100 100),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2292 u76 76) u100 100),Z7250,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3572⟩,⟨⟨Z632,(R (R Z5060 u20 20) u84 84),Z632,Z632⟩,⟨Z1744,(R Z5754 u112 112),Z1744,Z1744⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7548,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3823⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5153 u20 20) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1955,Z6638,Z1955,Z1955⟩,(R u120 Z2914 120),(R (R Z4166 u20 20) u84 84)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4764 u20 20) u76 76) u84 84),Z88,Z88⟩,⟨(R u121 Z1280 121),(R Z5369 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2207,Z6928,Z2207,Z2207⟩,Z3384⟩,⟨⟨(R u65 Z424 65),(R Z4939 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u127 Z1586 127),(R Z5610 u112 112),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2334,Z7300,Z2334,Z2334⟩,Z3645⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R (R (R (R Z5081 u20 20) u84 84) u90 90) u112 112),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1791,(R Z5798 u112 112),Z1791,Z1791⟩,⟨(R u116 Z2645 116),Z7607,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3868⟩,⟨⟨(R Z1046 u23 23),(R (R Z5185 u20 20) u84 84),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z1976,Z6756,Z1976,Z1976⟩,(R u121 Z2957 121),Z4350⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R Z4828 u76 76),(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1372,(R Z5406 u90 90),Z1372,Z1372⟩,⟨Z2238,Z6993,Z2238,Z2238⟩,Z3443⟩,⟨⟨Z514,Z4973,Z514,Z514⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5636 u112 112),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2406,Z7446,Z2406,Z2406⟩,Z3707⟩,⟨⟨Z761,(R (R Z5102 u20 20) u84 84),Z761,Z761⟩,⟨Z1833,Z5855,Z1833,Z1833⟩,⟨(R Z2766 u125 125),Z7713,(R Z2766 u125 125),(R Z2766 u125 125)⟩,(R Z4010 u76 76)⟩,⟨⟨Z1076,(R Z5240 u112 112),Z1076,Z1076⟩,⟨(R u71 Z2016 71),Z6796,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z3047 121),(R (R Z4486 u100 100) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4668 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1161 71),Z5283,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2095 57),Z6843,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨(R Z297 u72 72),(R (R Z4869 u76 76) u112 112),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1407,Z5479,Z1407,Z1407⟩,⟨Z2258,Z7203,Z2258,Z2258⟩,Z3527⟩,⟨⟨(R u10 Z559 10),Z5032,(R u10 Z559 10),(R u10 Z559 10)⟩,⟨Z1713,(R Z5703 u100 100),Z1713,Z1713⟩,⟨(R u121 Z2541 121),Z7523,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3775⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5132 u20 20) u84 84) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1923,Z6386,Z1923,Z1923⟩,⟨(R u120 Z2855 120),Z7802,(R u120 Z2855 120),(R u120 Z2855 120)⟩,(R (R Z4132 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u120 Z1217 120),(R Z5343 u90 90),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6870,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3351⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4914 u20 20) u84 84) u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1485,(R Z5590 u100 100),Z1485,Z1485⟩,⟨Z2310,Z7265,Z2310,Z2310⟩,Z3594⟩,⟨⟨(R Z649 u79 79),(R (R Z5065 u20 20) u84 84),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1757,(R Z5768 u112 112),Z1757,Z1757⟩,⟨(R u116 Z2598 116),Z7568,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3835⟩,⟨⟨(R Z915 u90 90),(R (R Z5159 u20 20) u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1960,Z6715,Z1960,Z1960⟩,(R (R u120 Z2928 120) u128 128),(R Z4226 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4774 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1341,(R Z5376 u90 90),Z1341,Z1341⟩,⟨Z2216,Z6942,Z2216,Z2216⟩,Z3412⟩,⟨⟨(R u65 Z431 65),(R Z4946 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u127 Z1594 127),Z5615,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R Z2345 u125 125),Z7322,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3658⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R (R (R Z5086 u20 20) u84 84) u90 90),(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨(R Z1814 u100 100),(R Z5817 u112 112),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7633,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3898⟩,⟨⟨Z1051,(R Z5198 u90 90),Z1051,Z1051⟩,⟨(R u7 Z1986 7),Z6760,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R u121 Z2964 121) u125 125),Z4416⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4834 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1379,Z5432,Z1379,Z1379⟩,⟨Z2242,Z6997,Z2242,Z2242⟩,Z3451⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z4986,(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R u1 Z1663 1),Z5645,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u127 Z2444 127),Z7452,(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3713⟩,⟨⟨Z777,(R (R Z5113 u20 20) u84 84),Z777,Z777⟩,⟨Z1871,Z5990,Z1871,Z1871⟩,⟨(R Z2771 u125 125),Z7742,(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R Z4030 u76 76)⟩,⟨⟨Z1088,(R (R Z5251 u100 100) u112 112),Z1088,Z1088⟩,⟨(R u71 Z2022 71),Z6802,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u127 (R u121 Z3057 121) 127),Z4548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4714,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1169 71),(R Z5296 u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2115 121),Z6852,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u7 Z315 7),(R (R Z4887 u76 76) u112 112),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5489 u112 112),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2262,Z7217,Z2262,Z2262⟩,Z3545⟩,⟨⟨Z563,(R Z5038 u112 112),Z563,Z563⟩,⟨Z1724,Z5723,Z1724,Z1724⟩,⟨(R u121 Z2548 121),Z7527,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3782⟩,⟨⟨(R u65 Z854 65),(R (R Z5140 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1931,Z6518,Z1931,Z1931⟩,⟨(R u127 Z2862 127),Z7827,(R u127 Z2862 127),(R u127 Z2862 127)⟩,(R (R (R Z4142 u20 20) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R (R (R (R Z4756 u20 20) u76 76) u84 84) u100 100),(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨(R u57 Z1239 57),(R Z5347 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2185 u74 74),Z6909,(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3357⟩,⟨⟨(R u7 Z343 7),(R Z4921 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5598,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7272,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3620⟩,⟨⟨Z654,(R (R Z5071 u20 20) u84 84),Z654,Z654⟩,⟨(R Z1761 u100 100),Z5775,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2613,Z7590,Z2613,Z2613⟩,Z3841⟩,⟨⟨(R Z964 u84 84),(R (R Z5166 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1966,Z6727,Z1966,Z1966⟩,(R u57 Z2947 57),(R (R Z4288 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4793 u76 76) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1355,(R Z5388 u90 90),Z1355,Z1355⟩,⟨Z2222,Z6964,Z2222,Z2222⟩,Z3420⟩,⟨⟨(R u10 Z454 10),Z4953,(R u10 Z454 10),(R u10 Z454 10)⟩,⟨Z1614,Z5623,Z1614,Z1614⟩,⟨(R u126 Z2382 126),Z7404,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3668⟩,⟨⟨(R u7 Z714 7),(R (R Z5091 u20 20) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1819,Z5830,Z1819,Z1819⟩,⟨Z2719,Z7663,Z2719,Z2719⟩,(R Z3947 u112 112)⟩,⟨⟨Z1058,(R Z5206 u90 90),Z1058,Z1058⟩,⟨(R u7 Z1993 7),Z6771,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3018,(R Z4444 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4840 u76 76) u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1390,Z5437,Z1390,Z1390⟩,⟨Z2246,Z7017,Z2246,Z2246⟩,Z3472⟩,⟨⟨(R u10 Z547 10),(R Z5000 u100 100),(R u10 Z547 10),(R u10 Z547 10)⟩,⟨Z1680,(R (R Z5665 u100 100) u112 112),Z1680,Z1680⟩,⟨Z2463,Z7467,Z2463,Z2463⟩,Z3724⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u79 79),(R (R Z5118 u20 20) u84 84),(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z805 u72 72) u76 76) u79 79)⟩,⟨Z1893,Z6046,Z1893,Z1893⟩,⟨(R u126 Z2807 126),Z7749,(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R (R Z4051 u20 20) u84 84)⟩,⟨⟨Z1105,(R Z5261 u112 112),Z1105,Z1105⟩,⟨Z2041,Z6813,Z2041,Z2041⟩,Z3071,Z4584⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25259 ok25259)
