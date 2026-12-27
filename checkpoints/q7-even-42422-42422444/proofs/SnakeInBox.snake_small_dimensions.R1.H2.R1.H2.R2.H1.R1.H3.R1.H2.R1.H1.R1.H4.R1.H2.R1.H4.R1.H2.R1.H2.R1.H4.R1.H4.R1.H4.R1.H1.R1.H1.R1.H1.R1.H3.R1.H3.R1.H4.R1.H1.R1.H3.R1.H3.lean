import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s39363 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162443) (lf 6493920523659648335884) (lf 90117)) (node (lf 1318945) (lf 1117018061242564708) (lf 1318945) (lf 1318945)) (node (lf 5436399685) (lf 9371864818334892130348) (lf 5436399685) (lf 5436399685)) (node (lf 7181459491) (lf 8634112170965712289876) (lf 7181459491) (lf 7181459491))) (node (node (lf 352267) (lf 3187075) (lf 999900282278887444) (lf 352267)) (node (lf 1035927981531652230) (lf 8264961085922410414108) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5302214727) (lf 1008918473160097844) (lf 5302214727) (lf 5302214727)) (node (lf 1630363545428901930) (lf 9372026979807314968678) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 10805715081) (lf 94561490010119) (lf 8191237162221244547104) (lf 10805715081)) (node (lf 106114751783085) (lf 918828887084204072) (lf 106114751783085) (lf 106114751783085)) (node (lf 65426780905495) (lf 8043744286519220420662) (lf 65426780905495) (lf 65426780905495)) (node (lf 1859795) (lf 1103503965503078436) (lf 1859795) (lf 1859795))) (node (node (lf 14564139169) (lf 1035933474257109003) (lf 8781541999571487998020) (lf 14564139169)) (node (lf 12953510063) (lf 1080983764853276712) (lf 12953510063) (lf 12953510063)) (node (lf 15101305051) (lf 8486529200181396406336) (lf 15101305051) (lf 15101305051)) (node (lf 3211529) (lf 6125012661583527231496) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1138823) (lf 3359063) (lf 7453178237092054122508) (lf 1138823)) (node (lf 123705863938193) (lf 1144050653250650123) (lf 123705863938193) (lf 123705863938193)) (node (lf 729169) (lf 8265123224305089069100) (lf 729169) (lf 729169)) (node (lf 1099004218327990436) (lf 8855446079352376918102) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 112710479126669) (lf 774704906874748956) (lf 891813891356016662) (lf 112710479126669)) (node (lf 11745468587) (lf 8412634117704157593628) (lf 11745468587) (lf 11745468587)) (node (lf 123709085556881) (lf 981902372551442484) (lf 123709085556881) (lf 123709085556881)) (node (lf 69826572574823) (lf 1103490769484300296) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 12013723795) (lf 1116987273641295883) (lf 828759099599880230) (lf 12013723795)) (node (lf 3691405331) (lf 125351036878888) (lf 3691405331) (lf 3691405331)) (node (lf 135804116066455) (lf 9150611981338590085174) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986798647) (lf 134704671424600) (lf 7986798647) (lf 7986798647))) (node (node (lf 120407060603027) (lf 1080976069815566412) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115221553312) (lf 1144040757645852712) (lf 106115221553312) (lf 106115221553312)) (node (lf 53332690001999) (lf 8043735291414593568844) (lf 53332690001999) (lf 53332690001999)) (node (lf 3195157) (lf 7305649318299359805448) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1409392645) (lf 3473761) (lf 891813890684928012) (lf 1409392645)) (node (lf 12013854883) (lf 774704901304713244) (lf 12013854883) (lf 12013854883)) (node (lf 1053962173263995018) (lf 9371972904725949218860) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 1108016365720846502) (lf 9150593986731289870426) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 385035) (lf 1026906483658555403) (lf 7453223280784909303834) (lf 385035)) (node (lf 3020201997) (lf 8634040082585348653084) (lf 3020201997) (lf 3020201997)) (node (lf 14295916739) (lf 1035951066443415604) (lf 14295916739) (lf 14295916739)) (node (lf 140203773485231) (lf 1103464382010146836) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1237015) (lf 126450682724363) (lf 7305703380186586021930) (lf 1237015)) (node (lf 101717107957911) (lf 918839882200645672) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120901717) (lf 8855355995265201438784) (lf 8120901717) (lf 8120901717)) (node (lf 136905708437688) (lf 5682227753418909384712) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1946329101) (lf 1117009265149542484) (lf 1946329101) (lf 1946329101)) (node (lf 5167947843) (lf 1053936877918650412) (lf 5167947843) (lf 5167947843)) (node (lf 1144037465621479638) (lf 9150593979034708475980) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3211553) (lf 7231916385199915925512) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1105927) (lf 3285391) (lf 7969687075554907602964) (lf 1105927)) (node (lf 1026915284114751620) (lf 918820090991247388) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121509793849541) (lf 1053942375476805684) (lf 121509793849541) (lf 121509793849541)) (node (lf 925797) (lf 9150621011627589025888) (lf 925797) (lf 925797))) (node (node (lf 783713206245867654) (lf 112159246352424) (lf 8191246166121964421146) (lf 783713206245867654)) (node (lf 7449468971) (lf 8486529180390187106332) (lf 7449468971) (lf 7449468971)) (node (lf 117112149942421) (lf 1144042956669141044) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507124760752) (lf 1103475377529241626) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 12416376981) (lf 1008906378532012043) (lf 972885284000301124) (lf 12416376981)) (node (lf 16711688377) (lf 1117004865827602472) (lf 16711688377) (lf 16711688377)) (node (lf 1558297154224275482) (lf 8634040102376557953088) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162371) (lf 6493920521460625080328) (lf 3162371) (lf 3162371))) (node (node (lf 2214846491) (lf 1144034160575987723) (lf 2214846491) (lf 2214846491)) (node (lf 954875284410613892) (lf 8043645201829859950636) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 123710025179345) (lf 9371909876321398472788) (lf 123710025179345) (lf 123710025179345)) (node (lf 3178801) (lf 7453376393276635529224) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 286727) (lf 3375437) (lf 7453151215494289850380) (lf 286727)) (node (lf 10625612834976808796176) (lf 1080990361923141643) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 5973352519) (lf 8486457131592242069548) (lf 5973352519) (lf 5973352519)) (node (lf 15369789603) (lf 9150639019429028773972) (lf 15369789603) (lf 15369789603))) (node (node (lf 1400971) (lf 3383707) (lf 7969885233938512265236) (lf 1400971)) (node (lf 2751782949) (lf 7527136358968959959068) (lf 2751782949) (lf 2751782949)) (node (lf 7449731143) (lf 1080976068271767604) (lf 7449731143) (lf 7449731143)) (node (lf 131407411962027) (lf 9372063010803357253738) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 14027071633) (lf 918828887084204043) (lf 8191246169420499304480) (lf 14027071633)) (node (lf 132504104607917) (lf 1026915279751708712) (lf 132504104607917) (lf 132504104607917)) (node (lf 119311441748167) (lf 8634040096878999814198) (lf 119311441748167) (lf 119311441748167)) (node (lf 2040053) (lf 1103489672254357546) (lf 2040053) (lf 2040053))) (node (node (lf 972878685320429716) (lf 1116998270033264704) (lf 8191327254005001420868) (lf 972878685320429716)) (node (lf 1499311) (lf 1035951066443415592) (lf 1499311) (lf 1499311)) (node (lf 15101305045) (lf 9371972915721065496640) (lf 15101305045) (lf 15101305045)) (node (lf 3178765) (lf 7969687068957837836296) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1204363) (lf 3359067) (lf 6125039685380314759180) (lf 1204363)) (node (lf 15101075617) (lf 819740897712603164) (lf 15101075617) (lf 15101075617)) (node (lf 1663051) (lf 8855419034664868462636) (lf 1663051) (lf 1663051)) (node (lf 7449927751) (lf 9371972927815693402198) (lf 7449927751) (lf 7449927751))) (node (node (lf 112711552835717) (lf 85765396856843) (lf 7305793441184017317910) (lf 112711552835717)) (node (lf 11745452195) (lf 9371864809538799108124) (lf 11745452195) (lf 11745452195)) (node (lf 123159329734800) (lf 1053959967663112244) (lf 123159329734800) (lf 123159329734800)) (node (lf 110621361578709332567834670) (lf 1103503963624030216) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 7748434236364146507923) (lf 105557411659787) (lf 891813892429758502) (lf 7748434236364146507923)) (node (lf 1466531) (lf 136347495333928) (lf 1466531) (lf 1466531)) (node (lf 9076770979996205891734) (lf 9371981917422762115126) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712130775) (lf 1103496271069052996) (lf 16712130775) (lf 16712130775))) (node (node (lf 14698111123) (lf 1117004867103031372) (lf 14698111123) (lf 14698111123)) (node (lf 5033746499) (lf 1117024657037197352) (lf 5033746499) (lf 5033746499)) (node (lf 69825364418639) (lf 8043744298613848326220) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211543) (lf 828753600028393480) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4630814725) (lf 3391845) (lf 999900281742016524) (lf 4630814725)) (node (lf 8338730055520019054755) (lf 7822194192156302082076) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388921925) (lf 9150638997438796218412) (lf 44535388921925) (lf 44535388921925)) (node (lf 9076870067985174806694) (lf 9371972930014716657754) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 647199) (lf 1053928081825431563) (lf 8191120065332397817882) (lf 647199)) (node (lf 95119232770189) (lf 8412697168098940895260) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430134419) (lf 1144037459110920244) (lf 14430134419) (lf 14430134419)) (node (lf 1144046262788341934) (lf 134702523645972) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 84023517546408279781031942) (lf 131948911951883) (lf 7674737340853250474026) (lf 84023517546408279781031942)) (node (lf 101717107859607) (lf 1008911876090232872) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564384981) (lf 8043735284817523802176) (lf 14564384981) (lf 14564384981)) (node (lf 2007261) (lf 6272523563778688778248) (lf 2007261) (lf 2007261))) (node (node (lf 86322065875085) (lf 1026938371845161046) (lf 86322065875085) (lf 86322065875085)) (node (lf 6778626117) (lf 7084369473998944649260) (lf 6778626117) (lf 6778626117)) (node (lf 1144036915530088606) (lf 9150621000632472748108) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3227941) (lf 891813890416492552) (lf 3227941) (lf 3227941)))) (node (node (node (lf 581639) (lf 3482023) (lf 828750302298767380) (lf 581639)) (node (lf 30239321546787) (lf 1008892084880834588) (lf 30239321546787) (lf 30239321546787)) (node (lf 114912724033677) (lf 954868679756480564) (lf 114912724033677) (lf 114912724033677)) (node (lf 827433) (lf 9372026976508780085344) (lf 827433) (lf 827433))) (node (node (lf 3288473613) (lf 123154362794024) (lf 7305658338692754096160) (lf 3288473613)) (node (lf 1450159) (lf 9371972895929856196636) (lf 1450159) (lf 1450159)) (node (lf 121510330671253) (lf 7896071254737473241142) (lf 121510330671253) (lf 121510330671253)) (node (lf 974899) (lf 1103472079396962336) (lf 974899) (lf 974899))) (node (node (lf 14563942551) (lf 1116992771199516683) (lf 972886383511928902) (lf 14563942551)) (node (lf 1400987) (lf 1035944469373550632) (lf 1400987) (lf 1400987)) (node (lf 122610379350219) (lf 8265123235300205346880) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227907) (lf 7453151213295266594824) (lf 3227907) (lf 3227907))) (node (node (lf 6375596059) (lf 1035951066443415563) (lf 6375596059) (lf 6375596059)) (node (lf 1026937276964839556) (lf 8633941012189639344172) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 123709890961569) (lf 8855419056655101018196) (lf 123709890961569) (lf 123709890961569)) (node (lf 3375413) (lf 8781541966586139164680) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 286739) (lf 3490125) (lf 8781316788803793485836) (lf 286739)) (node (lf 123705863954589) (lf 1117019160754192486) (lf 123705863954589) (lf 123705863954589)) (node (lf 5973270537) (lf 8043744281021662281772) (lf 5973270537) (lf 5973270537)) (node (lf 15772442819) (lf 9372062998708729348180) (lf 15772442819) (lf 15772442819))) (node (node (lf 42334217707533) (lf 3506559) (lf 8191291198819703324692) (lf 42334217707533)) (node (lf 26940786647049) (lf 8265006121918684200988) (lf 26940786647049) (lf 26940786647049)) (node (lf 7583965263) (lf 981901273039798324) (lf 7583965263) (lf 7583965263)) (node (lf 130857656139946) (lf 1103464381204840456) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1543675923) (lf 1026915279751708683) (lf 7674638258362913259556) (lf 1543675923)) (node (lf 1080969475564880044) (lf 1144008871808172072) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 135804250415303) (lf 8265123229802647207990) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523817079) (lf 1103489672657010736) (lf 8523817079) (lf 8523817079))) (node (node (lf 1269787) (lf 963882476215304203) (lf 8781587036667273412678) (lf 1269787)) (node (lf 2089119) (lf 1035953265466703912) (lf 2089119) (lf 2089119)) (node (lf 14832803997) (lf 9371981922920320254016) (lf 14832803997) (lf 14832803997)) (node (lf 3293453) (lf 7231844327605877866504) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597587) (lf 3490139) (lf 7969714092754625363980) (lf 1597587)) (node (lf 2617548835) (lf 963856087935942684) (lf 2617548835) (lf 2617548835)) (node (lf 99740291179273090748661770) (lf 8486511174787770613804) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407143526599) (lf 9371981935014948159574) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7527046280383705464964) (lf 918820090991050763) (lf 8191246163922941165590) (lf 7527046280383705464964)) (node (lf 1417261) (lf 8634031075386093895708) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 1008926169741606964) (lf 1728595) (lf 1728595)) (node (lf 132507192090855) (lf 1103469879031496716) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10182836931262867980292) (lf 117653515960331) (lf 999900283486847014) (lf 10182836931262867980292)) (node (lf 1387137825643986964) (lf 963870381587218472) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332287348821) (lf 9372026953419035902006) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114783927) (lf 1103496271203270726) (lf 17114783927) (lf 17114783927))) (node (node (lf 18143888236557) (lf 1008922873824018516) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235326147) (lf 864785690750517292) (lf 15235326147) (lf 15235326147)) (node (lf 140202833862875) (lf 9371909871923351961676) (lf 140202833862875) (lf 140202833862875)) (node (lf 3326231) (lf 7674593206973476683784) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221568645) (lf 3359083) (lf 7969885229540465754124) (lf 13221568645)) (node (lf 55528894308389) (lf 8412490002516081475612) (lf 55528894308389) (lf 55528894308389)) (node (lf 1495239061920104516) (lf 864791188308672564) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 6913040425) (lf 8855491117547673960538) (lf 6913040425) (lf 6913040425))) (node (node (lf 1187975) (lf 1116978478823964700) (lf 891813891624452122) (lf 1187975)) (node (lf 96768634470540) (lf 9150566931048665137180) (lf 96768634470540) (lf 96768634470540)) (node (lf 1744981) (lf 1117018059967332404) (lf 1744981) (lf 1744981)) (node (lf 7584210993) (lf 1103500665894404116) (lf 7584210993) (lf 7584210993))) (node (node (lf 12282224791) (lf 136348770959412) (lf 936849889374634032) (lf 12282224791)) (node (lf 12282388631) (lf 1080969471201902632) (lf 12282388631) (lf 12282388631)) (node (lf 136904298930389) (lf 8634031095177303195712) (lf 136904298930389) (lf 136904298930389)) (node (lf 210015244697710) (lf 7305541231908302716936) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 121506840682637) (lf 1117010364661170262) (lf 121506840682637) (lf 121506840682637)) (node (lf 117111747289283) (lf 8264961094718503436332) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332689952801) (lf 9372062994310682837068) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260711) (lf 999900281473581064) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1630343) (lf 3506547) (lf 7969714097152671875092) (lf 1630343)) (node (lf 88858040197222780681601030) (lf 1080949679992504348) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 936861435992506508) (lf 1026926274868150324) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 991273) (lf 9371981942711529554020) (lf 991273) (lf 991273))) (node (node (lf 5435957257) (lf 125353654517800) (lf 882806692772347936) (lf 5435957257)) (node (lf 16040452267) (lf 8855491083462813499420) (lf 16040452267) (lf 16040452267)) (node (lf 9003002017000365523092) (lf 9150449851752004452406) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1666396739890462770) (lf 1103496268653133856) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10805747849) (lf 954868679756480523) (lf 972888582535184458) (lf 10805747849)) (node (lf 532509) (lf 1008923970718318632) (lf 532509) (lf 532509)) (node (lf 122610245066907) (lf 8855419045659984740416) (lf 122610245066907) (lf 122610245066907)) (node (lf 3318163) (lf 8781316786604770230280) (lf 3318163) (lf 3318163))) (node (node (lf 1319071) (lf 1117015860944044043) (lf 1319071) (lf 1319071)) (node (lf 5839118407) (lf 7822338316140471222316) (lf 5839118407) (lf 5839118407)) (node (lf 1013431976714764448) (lf 8634085149367948017748) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3408183) (lf 8191291192222633558024) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1138821) (lf 3391829) (lf 6272586616372495335436) (lf 1138821)) (node (lf 10805813393) (lf 1117021358502264843) (lf 10805813393) (lf 10805813393)) (node (lf 5436383241) (lf 8634040091381441675308) (lf 5436383241) (lf 5436383241)) (node (lf 1603336999258325028) (lf 9150566962934502342742) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 81000834017446539126980612) (lf 116557292929035) (lf 828753600967917590) (lf 81000834017446539126980612)) (node (lf 1400875) (lf 8855301932278463594524) (lf 1400875) (lf 1400875)) (node (lf 7584096337) (lf 1053958868151468084) (lf 7584096337) (lf 7584096337)) (node (lf 1957999) (lf 1103475376321282056) (lf 1957999) (lf 1957999))) (node (node (lf 10403094675) (lf 1053936879865249836) (lf 999900283352629284) (lf 10403094675)) (node (lf 1466419) (lf 116553870114856) (lf 1466419) (lf 1466419)) (node (lf 118211661586583) (lf 9371927874227233570870) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523800679) (lf 134703329247300) (lf 8523800679) (lf 8523800679))) (node (node (lf 10404368998033136959498) (lf 1026932871938015243) (lf 7969930299621600002122) (lf 10404368998033136959498)) (node (lf 12953526449) (lf 1144039658134208552) (lf 12953526449) (lf 12953526449)) (node (lf 53332690034775) (lf 9150666030031676768320) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260687) (lf 6125057697579801018376) (lf 3260687) (lf 3260687)))) (node (node (node (lf 872488965) (lf 3342687) (lf 7969759128750899150860) (lf 872488965)) (node (lf 11476967587) (lf 1035913683047612444) (lf 11476967587) (lf 11476967587)) (node (lf 129207314784459) (lf 8486529189186280128556) (lf 129207314784459) (lf 129207314784459)) (node (lf 135805726941351) (lf 9372062999808240975958) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 253969) (lf 981870486713761803) (lf 7231844337501482516506) (lf 253969)) (node (lf 24741897609229) (lf 8043744272225569259548) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107619411) (lf 1080983764853276724) (lf 6107619411) (lf 6107619411)) (node (lf 132507192058031) (lf 1103490769752735756) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10537312389) (lf 123154631229492) (lf 8191246172719034187814) (lf 10537312389)) (node (lf 1396180759362289702) (lf 1035927976698888232) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 66526963769431) (lf 8265060184905422045248) (lf 66526963769431) (lf 66526963769431)) (node (lf 2039929) (lf 1103503968992739416) (lf 2039929) (lf 2039929))) (node (node (lf 1946378253) (lf 1035944469373550603) (lf 1946378253) (lf 1946378253)) (node (lf 14161633475) (lf 981879282806980652) (lf 14161633475) (lf 14161633475)) (node (lf 140202833862815) (lf 8855419052257054507084) (lf 140202833862815) (lf 140202833862815)) (node (lf 3277083) (lf 6494019600652427411464) (lf 3277083) (lf 3277083)))) (node (node (node (lf 11074183301) (lf 3506539) (lf 6125012668180596998164) (lf 11074183301)) (node (lf 125905692565667) (lf 9150359765465805717532) (lf 125905692565667) (lf 125905692565667)) (node (lf 1495239061920055308) (lf 981884780365135924) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 991335) (lf 9150612004428334268512) (lf 991335) (lf 991335))) (node (node (lf 1433739) (lf 3489988619) (lf 7305793443383040573466) (lf 1433739)) (node (lf 3288719403) (lf 8634085118581622439964) (lf 3288719403) (lf 3288719403)) (node (lf 1531272257522515988) (lf 1117019159478976564) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 132507191877809) (lf 1103490770423824406) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 118209782210711) (lf 954863185621057590) (lf 7969903263730184568880) (lf 118209782210711)) (node (lf 9076626847213796245654) (lf 1008918473160097832) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1117015867454570708) (lf 8043744292016778559552) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 17114783983) (lf 5534689829625983565832) (lf 17114783983) (lf 17114783983))) (node (node (lf 990879889489084556) (lf 1026940568519524363) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 117111747289221) (lf 9371765739143089799212) (lf 117111747289221) (lf 117111747289221)) (node (lf 1585320401054597152) (lf 8486466160781729382484) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3195179) (lf 7674728314962298044424) (lf 3195179) (lf 3195179)))) (node (node (node (lf 79174032212100) (lf 3424633) (lf 8191120062033862934548) (lf 79174032212100)) (node (lf 127005875364007) (lf 7527091322972686172188) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436465227) (lf 1116998268757737524) (lf 5436465227) (lf 5436465227)) (node (lf 61030076604459) (lf 9372026978707803340900) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 9731940489) (lf 131950724382760) (lf 999900283084193824) (lf 9731940489)) (node (lf 1450033) (lf 9372026939125384740892) (lf 1450033) (lf 1450033)) (node (lf 52232775720983) (lf 8265096208204882935862) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007219) (lf 1103489671851704356) (lf 2007219) (lf 2007219))) (node (node (lf 14563844233) (lf 1008911878707740736) (lf 999917876880851032) (lf 14563844233)) (node (lf 1581239) (lf 1117010363385823272) (lf 1581239) (lf 1581239)) (node (lf 999920078253867162) (lf 8486511185782886891584) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3514795) (lf 7305586267904576503816) (lf 3514795) (lf 3514795))) (node (node (lf 14966579355) (lf 1035953265466703883) (lf 14966579355) (lf 14966579355)) (node (lf 117661100425350) (lf 8412634126500250615852) (lf 117661100425350) (lf 117661100425350)) (node (lf 1859683) (lf 8486529211176512684116) (lf 1859683) (lf 1859683)) (node (lf 3211591) (lf 5903624713299868942348) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 155653) (lf 3195211) (lf 828743704692031500) (lf 155653)) (node (lf 53328528793629) (lf 1144039658134208523) (lf 53328528793629) (lf 53328528793629)) (node (lf 5973270597) (lf 8043735273822407524396) (lf 5973270597) (lf 5973270597)) (node (lf 15504023779) (lf 8855473099850629562452) (lf 15504023779) (lf 15504023779))) (node (node (lf 614411) (lf 3219847) (lf 7305793440084505690132) (lf 614411)) (node (lf 8486322024707295297670) (lf 8412535038512355262492) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6375989323) (lf 1026932871938015284) (lf 6375989323) (lf 6375989323)) (node (lf 1630361895557480490) (lf 9372063008604333998182) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 11879456905) (lf 94561490010123) (lf 7453376406470775062560) (lf 11879456905)) (node (lf 132503030849709) (lf 954857684640038952) (lf 132503030849709) (lf 132503030849709)) (node (lf 103367511432038939215151174) (lf 8265105215404137693238) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1859763) (lf 134702523793446) (lf 1859763) (lf 1859763))) (node (node (lf 14564139145) (lf 1035933476740448320) (lf 7969903274725300846660) (lf 14564139145)) (node (lf 12953510047) (lf 1117012562409111592) (lf 12953510047) (lf 12953510047)) (node (lf 14832853205) (lf 8634103152771341254720) (lf 14832853205) (lf 14832853205)) (node (lf 3227913) (lf 828747002958528520) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1204359) (lf 3408215) (lf 7969687071156861091852) (lf 1204359)) (node (lf 123708011454621) (lf 1144050654123114616) (lf 123708011454621) (lf 123708011454621)) (node (lf 5973352457) (lf 8412697176895033917484) (lf 5973352457) (lf 5973352457)) (node (lf 134155788124324) (lf 9150593984532266614870) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 112711552868493) (lf 774704900767711243) (lf 936849887629803542) (lf 112711552868493)) (node (lf 11611234467) (lf 8486421093999130017820) (lf 11611234467) (lf 11611234467)) (node (lf 132505178579089) (lf 1008923970718318644) (lf 132505178579089) (lf 132505178579089)) (node (lf 69826438324327) (lf 1103492968507588616) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14161207443) (lf 1116987274916986924) (lf 7305703377987562766374) (lf 14161207443)) (node (lf 1499315) (lf 126450682724392) (lf 1499315) (lf 1499315)) (node (lf 9076798002144061571270) (lf 9371972910223507357750) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986667575) (lf 134705074077790) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698127515) (lf 1080976068271767563) (lf 14698127515) (lf 14698127515)) (node (lf 1597507) (lf 1080992560946429992) (lf 1597507) (lf 1597507)) (node (lf 69825498701911) (lf 8265096220299510841420) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227925) (lf 7674584199774221926408) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2483134469) (lf 3490145) (lf 909828289194442764) (lf 2483134469)) (node (lf 15235080355) (lf 6715389547731715719196) (lf 15235080355) (lf 15235080355)) (node (lf 8634058123378647646346) (lf 8634112148975479734316) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1071983720075411622) (lf 8486529214475047567450) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 647179) (lf 1035913685262712860) (lf 828753601236353050) (lf 647179)) (node (lf 11068262641749675245580) (lf 9150548916650155622428) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14295916691) (lf 1053965465221333044) (lf 14295916691) (lf 14295916691)) (node (lf 1144046262788374758) (lf 1103472078591655956) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10256632915856606773254) (lf 126453166161972) (lf 936849888971980842) (lf 10256632915856606773254)) (node (lf 12416639143) (lf 954868679756480552) (lf 12416639143) (lf 12416639143)) (node (lf 8120967257) (lf 9150503900445091135552) (lf 8120967257) (lf 8120967257)) (node (lf 1121531563521802424) (lf 5903588682303826657288) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10477894764999764770828) (lf 981902372551442443) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 5704818755) (lf 1080958476085526572) (lf 5704818755) (lf 5704818755)) (node (lf 1008928926708973726) (lf 8486529206778466173004) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3244321) (lf 7305703361494888349704) (lf 3244321) (lf 3244321)))) (node (node (node (lf 73735) (lf 3309935) (lf 8191048004439824875540) (lf 73735)) (node (lf 125355399856260) (lf 954848888547082268) (lf 125355399856260) (lf 125355399856260)) (node (lf 112713566560397) (lf 1080963973643681844) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584129065) (lf 9371981940512506298464) (lf 7584129065) (lf 7584129065))) (node (node (lf 1187857) (lf 116557292929064) (lf 7305649331493499338784) (lf 1187857)) (node (lf 7449468967) (lf 8634103132980131954716) (lf 7449468967) (lf 7449468967)) (node (lf 121510599237829) (lf 1117024657037197364) (lf 121510599237829) (lf 121510599237829)) (node (lf 16174940336) (lf 1103489671180615706) (lf 16174940336) (lf 16174940336))) (node (node (lf 14563860629) (lf 1026920777309929483) (lf 999906881764573252) (lf 14563860629)) (node (lf 136352328261814) (lf 963886874261880872) (lf 136352328261814) (lf 136352328261814)) (node (lf 1558297154224209946) (lf 8855401031261475225664) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3187075) (lf 828743704423596040) (lf 3187075) (lf 3187075))) (node (node (lf 2214846487) (lf 1026943869403299936) (lf 2214846487) (lf 2214846487)) (node (lf 1026932878448541828) (lf 8265006130714777223212) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 123710025179297) (lf 8265123246295321624660) (lf 123710025179297) (lf 123710025179297)) (node (lf 3211569) (lf 7674737322161552801800) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 155659) (lf 3391821) (lf 7674512144379207122956) (lf 155659)) (node (lf 10625756950164884652048) (lf 1080990363735162982) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 663623) (lf 8634031084182186917932) (lf 663623) (lf 663623)) (node (lf 15772475619) (lf 9371999948313946046548) (lf 15772475619) (lf 15772475619))) (node (node (lf 1663115) (lf 3408255) (lf 8191246162823429537812) (lf 1663115)) (node (lf 26940786663433) (lf 7822284264148849655836) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449862223) (lf 1117004865827602484) (lf 7449862223) (lf 7449862223)) (node (lf 131407411765419) (lf 9372063014101892137072) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14027202705) (lf 954857684640038923) (lf 828753601907441700) (lf 14027202705)) (node (lf 132503030833297) (lf 1035922479140667432) (lf 132503030833297) (lf 132503030833297)) (node (lf 122610110881991) (lf 8855401025763917086774) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007269) (lf 1103490771766001706) (lf 2007269) (lf 2007269))) (node (node (lf 972878684649324680) (lf 1144019867529101376) (lf 8781623064364780814404) (lf 972878684649324680)) (node (lf 1499295) (lf 1080987063388209192) (lf 1499295) (lf 1499295)) (node (lf 15101305037) (lf 8634112159970596012096) (lf 15101305037) (lf 15101305037)) (node (lf 3195149) (lf 6125039683181291503624) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335435) (lf 3391835) (lf 828750301761896460) (lf 1335435)) (node (lf 123708011454609) (lf 864776894657396764) (lf 123708011454609) (lf 123708011454609)) (node (lf 58829174317131) (lf 9150566939844758159404) (lf 58829174317131) (lf 58829174317131)) (node (lf 7449927719) (lf 8634112172065223917654) (lf 7449927719) (lf 7449927719))) (node (node (lf 112711552966797) (lf 85771235524636) (lf 7674728322658879438870) (lf 112711552966797)) (node (lf 15772016811) (lf 8043735265026314502172) (lf 15772016811) (lf 15772016811)) (node (lf 131955422757008) (lf 1080981565829988404) (lf 131955422757008) (lf 131955422757008)) (node (lf 110620845065368920025317422) (lf 1103512759717183496) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1220629) (lf 112155286732811) (lf 909828290939273254) (lf 1220629)) (node (lf 1466515) (lf 139646432870440) (lf 1466515) (lf 1466515)) (node (lf 9076798002144061472918) (lf 9150639002936354357302) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130743) (lf 1103500669115629636) (lf 16712130743) (lf 16712130743))) (node (node (lf 8043492070650799079562) (lf 963886877550231636) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13356277955) (lf 1144046255204073512) (lf 13356277955) (lf 13356277955)) (node (lf 105784551419033653416149022) (lf 8265105227498765598796) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227927) (lf 7231871349203642138632) (lf 3227927) (lf 3227927)))) (node (node (node (lf 9463472261) (lf 3424613) (lf 7305793435686459179020) (lf 9463472261)) (node (lf 1351717) (lf 7895981168451274506268) (lf 1351717) (lf 1351717)) (node (lf 44535388921869) (lf 9371999926323713490988) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584145509) (lf 8855473103149164445786) (lf 7584145509) (lf 7584145509))) (node (node (lf 647215) (lf 1080949679992307723) (lf 7453277323980437848090) (lf 647215)) (node (lf 97318390243469) (lf 8486484144393913319452) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569923) (lf 1035953265466703924) (lf 14698569923) (lf 14698569923)) (node (lf 1144045712696983726) (lf 1103489670777962516) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10671546515) (lf 131950724382772) (lf 8191264189316566958122) (lf 10671546515)) (node (lf 135802102669479) (lf 1026926274868150312) (lf 135802102669479) (lf 135802102669479)) (node (lf 136904298930391) (lf 8265096213702441074752) (lf 136904298930391) (lf 136904298930391)) (node (lf 1999068) (lf 6493884492663606050824) (lf 1999068) (lf 1999068))) (node (node (lf 121506572230805) (lf 1035945571099918422) (lf 121506572230805) (lf 121506572230805)) (node (lf 6778691653) (lf 7527091331768779194412) (lf 6778691653) (lf 6778691653)) (node (lf 1843297) (lf 9371981929517390020684) (lf 1843297) (lf 1843297)) (node (lf 3162407) (lf 909828288926007304) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1122439) (lf 3359091) (lf 7231844334202947633172) (lf 1122439)) (node (lf 56628540153895) (lf 1026906483658752028) (lf 56628540153895) (lf 56628540153895)) (node (lf 121510062301325) (lf 963875879145439284) (lf 121510062301325) (lf 121510062301325)) (node (lf 991345) (lf 9372063005305799114848) (lf 991345) (lf 991345))) (node (node (lf 5435957261) (lf 123151745089547) (lf 7305676353091263610912) (lf 5435957261)) (node (lf 16040468655) (lf 8634112140179386712092) (lf 16040468655) (lf 16040468655)) (node (lf 9003002018649834406084) (lf 8412580088802280210486) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 811091) (lf 134702523744288) (lf 811091) (lf 811091))) (node (node (lf 12416376969) (lf 1116992772475125814) (lf 999907981276201030) (lf 12416376969)) (node (lf 11946770586) (lf 1080980466318344232) (lf 11946770586) (lf 11946770586)) (node (lf 122610379350171) (lf 8412697187890150195264) (lf 122610379350171) (lf 122610379350171)) (node (lf 3252619) (lf 7674512142180183867400) (lf 3252619) (lf 3252619))) (node (node (lf 6375596055) (lf 1053965465221333003) (lf 6375596055) (lf 6375596055)) (node (lf 1630279) (lf 8855301941074556616748) (lf 1630279) (lf 1630279)) (node (lf 123709890896033) (lf 9150566961834990714964) (lf 123709890896033) (lf 123709890896033)) (node (lf 3391797) (lf 7674755336560062316552) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 548899) (lf 3244369) (lf 7305586270103599759372) (lf 548899)) (node (lf 12953329823) (lf 1144040758250029158) (lf 12953329823) (lf 12953329823)) (node (lf 581641) (lf 8265105209906579554348) (lf 581641) (lf 581641)) (node (lf 15772442787) (lf 8265123247394833252438) (lf 15772442787) (lf 15772442787))) (node (node (lf 42334217805837) (lf 85770966892555) (lf 8191327227616722354196) (lf 42334217805837)) (node (lf 3288670245) (lf 8412580074508629049372) (lf 3288670245) (lf 3288670245)) (node (lf 6510223437) (lf 1008922871206674484) (lf 6510223437) (lf 6510223437)) (node (lf 130857655943338) (lf 1103469878763061256) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1812111379) (lf 1026915282369413164) (lf 882806693040783396) (lf 1812111379)) (node (lf 1080961229026328720) (lf 100059182432296) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 119311441649815) (lf 8412697182392592056374) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147495) (lf 1103490772168654896) (lf 8121147495) (lf 8121147495))) (node (node (lf 10404098780955983101962) (lf 981896874993221643) (lf 8191327255104513048646) (lf 10404098780955983101962)) (node (lf 1144019870683611294) (lf 1053967664244621352) (lf 1144019870683611294) (lf 1144019870683611294)) (node (lf 14832738461) (lf 8855491103254022799424) (lf 14832738461) (lf 14832738461)) (node (lf 3162383) (lf 7305631303900850290696) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597603) (lf 3211615) (lf 6494001588452941152268) (lf 1597603)) (node (lf 2885984291) (lf 981870486713860124) (lf 2885984291) (lf 2885984291)) (node (lf 99740291233317385788735498) (lf 8634085127377715462188) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407143526567) (lf 8855491115348650704982) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7527046286980976582794) (lf 954848888546885643) (lf 6051252716781923729434) (lf 7527046286980976582794)) (node (lf 26941055131685) (lf 8855392004271011168284) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839167571) (lf 1026940568519524404) (lf 5839167571) (lf 5839167571)) (node (lf 140203907735787) (lf 1103472078054785036) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10182981046450943836164) (lf 119852807651339) (lf 1071957877524906022) (lf 10182981046450943836164)) (node (lf 1499191) (lf 981884780365135912) (lf 1499191) (lf 1499191)) (node (lf 5973401685) (lf 9372062982216054931510) (lf 5973401685) (lf 5973401685)) (node (lf 16577781975) (lf 1103500669249847366) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214830107) (lf 1026937272333533268) (lf 2214830107) (lf 2214830107)) (node (lf 13624729795) (lf 918828887084269612) (lf 13624729795) (lf 13624729795)) (node (lf 123710025195679) (lf 8265123241897275113548) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162395) (lf 7969741112153366380552) (lf 3162395) (lf 3162395)))) (node (node (node (lf 10000375941) (lf 3391851) (lf 8191264172823892541452) (lf 10000375941)) (node (lf 55528894341157) (lf 8486276978811053899804) (lf 55528894341157) (lf 55528894341157)) (node (lf 12248998395249496195084) (lf 918834384642424884) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8121098343) (lf 9150639022727563657306) (lf 8121098343) (lf 8121098343))) (node (node (lf 1302673) (lf 1144000075715018763) (lf 936849887898239002) (lf 1302673)) (node (lf 95119165653132) (lf 9371927859933582409756) (lf 95119165653132) (lf 95119165653132)) (node (lf 46734814781461) (lf 1144039658134208564) (lf 46734814781461) (lf 46734814781461)) (node (lf 62129856716849) (lf 1103472078725873686) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14429708439) (lf 139647037456436) (lf 7674737344151785357360) (lf 14429708439)) (node (lf 100617327796375) (lf 1116998268757737512) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272277) (lf 8855392024062220468288) (lf 15101272277) (lf 15101272277)) (node (lf 210015244697694) (lf 7674476113383164837896) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 121506572181645) (lf 1144031962157006934) (lf 121506572181645) (lf 121506572181645)) (node (lf 125907840311491) (lf 8633895976193365557292) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332287299617) (lf 8043744303011894837332) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309863) (lf 1071957875511640072) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1122313) (lf 3252619) (lf 8191075026037589147668) (lf 1122313)) (node (lf 88859811084653856798556166) (lf 1116978477548339228) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 990906280989769868) (lf 1035933474257109044) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1925227) (lf 9150639028225121796196) (lf 1925227) (lf 1925227))) (node (node (lf 3288604689) (lf 126452897726504) (lf 891813892027105312) (lf 3288604689)) (node (lf 1433767) (lf 9150638988642703196188) (lf 1433767) (lf 1433767)) (node (lf 9003002018649834291348) (lf 8265060179407863906358) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2023669) (lf 1103500666699710496) (lf 2023669) (lf 2023669))) (node (node (lf 12416458901) (lf 963875882433953856) (lf 999910180299456586) (lf 12416458901)) (node (lf 434221) (lf 1026938369496236072) (lf 434221) (lf 434221)) (node (lf 122610245001371) (lf 9150566950839874437184) (lf 122610245001371) (lf 122610245001371)) (node (lf 3350935) (lf 5903633718300100444168) (lf 3350935) (lf 3350935))) (node (node (lf 14966595743) (lf 1117015862219309152) (lf 14966595743) (lf 14966595743)) (node (lf 6912925767) (lf 7896125292435443646508) (lf 6912925767) (lf 6912925767)) (node (lf 1013431976714698912) (lf 8855446078252865290324) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3424567) (lf 8191327221019652587528) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204357) (lf 3424597) (lf 828747003226963980) (lf 1204357)) (node (lf 12953329821) (lf 1117021359777448042) (lf 12953329821) (lf 12953329821)) (node (lf 729157) (lf 8855401020266358947884) (lf 729157) (lf 729157)) (node (lf 125909316706469) (lf 8412724221582542372950) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 81000834017453136196747268) (lf 123154362793995) (lf 7305658333195195957270) (lf 81000834017453136196747268)) (node (lf 10994466657705893576714) (lf 9150449837458353291292) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6510223377) (lf 1080980466318344244) (lf 6510223377) (lf 6510223377)) (node (lf 62129856929895) (lf 1103478674856214536) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 12013707411) (lf 1053936877918584843) (lf 7674737337554715590692) (lf 12013707411)) (node (lf 3691421747) (lf 117653515960360) (lf 3691421747) (lf 3691421747)) (node (lf 135804653068487) (lf 8855446061760190873654) (lf 135804653068487) (lf 135804653068487)) (node (lf 8523800663) (lf 134703463465030) (lf 8523800663) (lf 8523800663))) (node (node (lf 10671595675) (lf 1035940073541779532) (lf 8781623070961850581072) (lf 10671595675)) (node (lf 12953526433) (lf 1053968763756265512) (lf 12953526433) (lf 12953526433)) (node (lf 53332690034767) (lf 9372026958916594040896) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293455) (lf 6272631650169745866760) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1409359877) (lf 3375457) (lf 8191120057635816423436) (lf 1409359877)) (node (lf 12013838499) (lf 1080949679992406044) (lf 12013838499) (lf 12013838499)) (node (lf 129207314768067) (lf 8634103141776224976940) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407143297191) (lf 8412724223781565628506) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 385041) (lf 1008892087498440732) (lf 7305631313796454940698) (lf 385041)) (node (lf 3020251149) (lf 8265105201110486532124) (lf 3020251149) (lf 3020251149)) (node (lf 5839151171) (lf 1117012562409111604) (lf 5839151171) (lf 5839151171)) (node (lf 140203907735727) (lf 1103496267310956556) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14295474325) (lf 125351036878859) (lf 7969903258232626429990) (lf 14295474325)) (node (lf 1396180759362289686) (lf 1080963973643681832) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 8120901719) (lf 8412634137495366893632) (lf 8120901719) (lf 8120901719)) (node (lf 206716307161176) (lf 1103512765488545886) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 18143888187405) (lf 1053958868151468043) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235375299) (lf 1008900880973856812) (lf 15235375299) (lf 15235375299)) (node (lf 140202699612375) (lf 9150566957436944203852) (lf 140202699612375) (lf 140202699612375)) (node (lf 3326235) (lf 7305676339897124077576) (lf 3326235) (lf 3326235)))) (node (node (node (lf 13221666949) (lf 3162479) (lf 828747003763834900) (lf 13221666949)) (node (lf 125905692565637) (lf 9371720694350722990108) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912724082885) (lf 1008906378532012084) (lf 114912724082885) (lf 114912724082885)) (node (lf 8121016361) (lf 9371972933313251541088) (lf 8121016361) (lf 8121016361))) (node (node (lf 1302663) (lf 9328558120) (lf 7969876230037792391194) (lf 1302663)) (node (lf 3288719399) (lf 8855446047466539712540) (lf 3288719399) (lf 3288719399)) (node (lf 1531270608053633044) (lf 1144040757645852724) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16175186128) (lf 1103496267982045206) (lf 16175186128) (lf 16175186128))) (node (node (lf 7896026205551422750854) (lf 954863182198259723) (lf 891820490707484740) (lf 7896026205551422750854)) (node (lf 12953526455) (lf 1026932871938015272) (lf 12953526455) (lf 12953526455)) (node (lf 1794139) (lf 8265105220901695832128) (lf 1794139) (lf 1794139)) (node (lf 17114783967) (lf 5682263782215928414216) (lf 17114783967) (lf 17114783967))) (node (node (lf 990878240020267148) (lf 1035947767908483083) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125907840311429) (lf 7527136367765052981292) (lf 125907840311429) (lf 125907840311429)) (node (lf 123710025212121) (lf 8634040113371674230868) (lf 123710025212121) (lf 123710025212121)) (node (lf 3244331) (lf 7969876220142187741192) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1138699) (lf 3449251) (lf 891813891221798932) (lf 1138699)) (node (lf 819750800901554310) (lf 7822239228152575868956) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5436465223) (lf 1144019866924613684) (lf 5436465223) (lf 5436465223)) (node (lf 58830516477995) (lf 9372063007504822370404) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 10805715085) (lf 136348502523944) (lf 7305793446681575456800) (lf 10805715085)) (node (lf 91880723694654925561987088) (lf 9372062967922403770396) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 48934106488855) (lf 8855392018564662329398) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023651) (lf 1103490771363348516) (lf 2023651) (lf 2023651))) (node (node (lf 14564139157) (lf 1026926274868150283) (lf 7674737355146901635140) (lf 14564139157)) (node (lf 1581231) (lf 1008926169741606952) (lf 1581231) (lf 1581231)) (node (lf 999920078253801626) (lf 8634085138372831739968) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3547567) (lf 7674521149379438624776) (lf 3547567) (lf 3547567))) (node (node (lf 1302679) (lf 1035953267949748324) (lf 1302679) (lf 1302679)) (node (lf 126457193447558) (lf 8486421102795223040044) (lf 126457193447558) (lf 126457193447558)) (node (lf 6913040483) (lf 8855464092651374805076) (lf 6913040483) (lf 6913040483)) (node (lf 3227975) (lf 6051198665889813790732) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 286725) (lf 3260747) (lf 7231790286609372577804) (lf 286725)) (node (lf 53328528777233) (lf 1053968763756265483) (lf 53328528777233) (lf 53328528777233)) (node (lf 581701) (lf 8265096202707324796972) (lf 581701) (lf 581701)) (node (lf 15772459235) (lf 9371981933915436531796) (lf 15772459235) (lf 15772459235))) (node (node (lf 1155211) (lf 3416479) (lf 7969876226739257507860) (lf 1155211)) (node (lf 26940786663461) (lf 8855256896282189807644) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449731147) (lf 1035940071326974004) (lf 7449731147) (lf 7449731147)) (node (lf 13355938164155175485482) (lf 9150666053121420951658) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 14026940553) (lf 94567328546860) (lf 7674737335355692335136) (lf 14026940553)) (node (lf 132504104607919) (lf 981879282806915112) (lf 132504104607919) (lf 132504104607919)) (node (lf 103367511432038939215151126) (lf 8412679167994082541622) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1728691) (lf 1103489671985922086) (lf 1728691) (lf 1728691))) (node (node (lf 828750302433935496) (lf 1053947873035026443) (lf 7969930296323065118788) (lf 828750302433935496)) (node (lf 17114341551) (lf 1144034160575987752) (lf 17114341551) (lf 17114341551)) (node (lf 14832853197) (lf 8855464081656258527296) (lf 14832853197) (lf 14832853197)) (node (lf 3260681) (lf 7305604282303086018568) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335431) (lf 3424599) (lf 8781343810401557757964) (lf 1335431)) (node (lf 12953329809) (lf 774704900767809564) (lf 12953329809) (lf 12953329809)) (node (lf 663561) (lf 8486484153190006341676) (lf 663561) (lf 663561)) (node (lf 1892455) (lf 8486529212276024311894) (lf 1892455) (lf 1892455))) (node (node (lf 95118293049477) (lf 774704907143184412) (lf 972878684648833046) (lf 95118293049477)) (node (lf 129204227498147) (lf 8633995046589074866204) (lf 129204227498147) (lf 129204227498147)) (node (lf 132506252353681) (lf 1026938369496236084) (lf 132506252353681) (lf 132506252353681)) (node (lf 69826438324303) (lf 1103496267042521096) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12013756563) (lf 1144008871808172043) (lf 7674638259462424887334) (lf 12013756563)) (node (lf 12282388643) (lf 128649974415400) (lf 12282388643) (lf 12282388643)) (node (lf 8191327264458147414166) (lf 8855473083357955145782) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17114800375) (lf 1103490773510832196) (lf 17114800375) (lf 17114800375))) (node (node (lf 10671579283) (lf 1080976070084001868) (lf 10671579283) (lf 10671579283)) (node (lf 4765294659) (lf 1117021358502264872) (lf 4765294659) (lf 4765294659)) (node (lf 69825498701855) (lf 8486457149184428113996) (lf 69825498701855) (lf 69825498701855)) (node (lf 3277077) (lf 6272640657369000624136) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630618117) (lf 3514795) (lf 936849886958714892) (lf 4630618117)) (node (lf 12013887651) (lf 7084324429206577840156) (lf 12013887651) (lf 12013887651)) (node (lf 1053962173196812426) (lf 9150620983040286703660) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1108012517094375590) (lf 8855464095949909688410) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 385031) (lf 1035913683047514123) (lf 7453232287984164061210) (lf 385031)) (node (lf 97318390292645) (lf 9371909845535072895004) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698602707) (lf 1080987063388209204) (lf 14698602707) (lf 14698602707)) (node (lf 1080995317913796782) (lf 1103475377126588436) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10256777031044682629126) (lf 128651921014836) (lf 999900283755282474) (lf 10256777031044682629126)) (node (lf 12416639127) (lf 963875879145439272) (lf 12416639127) (lf 12416639127)) (node (lf 123709622509781) (lf 9371864829330008408128) (lf 123709622509781) (lf 123709622509781)) (node (lf 1121531563521802424) (lf 6051162634893771505672) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 88521223397517) (lf 1008923973335646294) (lf 88521223397517) (lf 88521223397517)) (node (lf 55531042021443) (lf 1116987273641361452) (lf 55531042021443) (lf 55531042021443)) (node (lf 1144037465621479582) (lf 9150611993433217990732) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3277089) (lf 7453277314084833198088) (lf 3277089) (lf 3277089)))) (node (node (node (lf 188423) (lf 3342703) (lf 6051252713483388846100) (lf 188423)) (node (lf 1026915284114751620) (lf 963856087936040988) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121509793849485) (lf 1116992771199516724) (lf 121509793849485) (lf 121509793849485)) (node (lf 991333) (lf 9150639026026098540640) (lf 991333) (lf 991333))) (node (node (lf 1140957193) (lf 117656804573224) (lf 6494001599448057430048) (lf 1140957193)) (node (lf 11879702699) (lf 8855464061865049227292) (lf 11879702699) (lf 11879702699)) (node (lf 121510599237781) (lf 1144046255204073524) (lf 121510599237781) (lf 121510599237781)) (node (lf 974947) (lf 1103490770692259866) (lf 974947) (lf 974947))) (node (node (lf 10805764233) (lf 1035927978913873974) (lf 909835988728627270) (lf 10805764233)) (node (lf 1466539) (lf 1008922871206674472) (lf 1466539) (lf 1466539)) (node (lf 1558295504352788506) (lf 9150548936441364922432) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195139) (lf 7231790284410349322248) (lf 3195139) (lf 3195139))) (node (node (lf 6375612447) (lf 1026943867054456843) (lf 6375612447) (lf 6375612447)) (node (lf 1026937276495052932) (lf 8412580083304722071596) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 123710025113761) (lf 8412697198885266473044) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244337) (lf 7969885227341442498568) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 286731) (lf 3440973) (lf 7969660049559096819724) (lf 286731)) (node (lf 10625756967207516225552) (lf 1117019160485757030) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5436399625) (lf 9150539918246993887276) (lf 5436399625) (lf 5436399625)) (node (lf 15504007363) (lf 9150666041026793046100) (lf 15504007363) (lf 15504007363))) (node (node (lf 1155085) (lf 3441023) (lf 8191264177221939052564) (lf 1155085)) (node (lf 3288670247) (lf 7896071240443822080028) (lf 3288670247) (lf 3288670247)) (node (lf 1712209) (lf 1144026463994478644) (lf 1712209) (lf 1712209)) (node (lf 129207851638955) (lf 1103458883646619656) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 7674638256168252833928) (lf 981879282806915083) (lf 7305658340891777351716) (lf 7674638256168252833928)) (node (lf 132504104607889) (lf 1080958476085461032) (lf 132504104607889) (lf 132504104607889)) (node (lf 135804653084887) (lf 9150548930943806783542) (lf 135804653084887) (lf 135804653084887)) (node (lf 2007253) (lf 1103500667370799146) (lf 2007253) (lf 2007253))) (node (node (lf 972878685320429704) (lf 1144019866924613643) (lf 7969903275824812474438) (lf 972878685320429704)) (node (lf 2089143) (lf 1117015860944044072) (lf 2089143) (lf 2089143)) (node (lf 15101304989) (lf 8855473088855513284672) (lf 15101304989) (lf 15101304989)) (node (lf 3244301) (lf 6493974564656153624584) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597579) (lf 3440987) (lf 7231844329804901122060) (lf 1597579)) (node (lf 8265006124671624773776) (lf 918820090991149084) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 58829979623499) (lf 9371927868729675431980) (lf 58829979623499) (lf 58829979623499)) (node (lf 6912794663) (lf 8855473100950141190230) (lf 6912794663) (lf 6912794663))) (node (node (lf 6346382602072256233604) (lf 864776899422322716) (lf 7674737329858134196246) (lf 6346382602072256233604)) (node (lf 15771984035) (lf 8265096193911231774748) (lf 15771984035) (lf 15771984035)) (node (lf 1080987069898653840) (lf 1117010363385823284) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 110621361578709332567638062) (lf 1103463281961631756) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 46732801187861) (lf 116553870114827) (lf 936849888703545382) (lf 46732801187861)) (node (lf 29140480991253) (lf 864791188308672552) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798001593970114710) (lf 9371999931821271629878) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783975) (lf 1103503967650562116) (lf 17114783975) (lf 17114783975))) (node (node (lf 1286173) (lf 963886874261880843) (lf 1286173) (lf 1286173)) (node (lf 13624713411) (lf 1144050653250650152) (lf 13624713411) (lf 13624713411)) (node (lf 105785658223678075989245982) (lf 8486466156383682871372) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3277079) (lf 7305658325498614562824) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10000343173) (lf 3457381) (lf 7969876222341210996748) (lf 10000343173)) (node (lf 29140078370853) (lf 8043555121041219354652) (lf 29140078370853) (lf 29140078370853)) (node (lf 42336231399437) (lf 9150666019036560490540) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121016421) (lf 9150621008329054142554) (lf 8121016421) (lf 8121016421))) (node (node (lf 81605370723245044590002182) (lf 1116978478555529244) (lf 7969786158045244817434) (lf 81605370723245044590002182)) (node (lf 792728653582860428) (lf 8634058096983858167836) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698569875) (lf 1053967664244621364) (lf 14698569875) (lf 14698569875)) (node (lf 1974385) (lf 1103490770289606676) (lf 1974385) (lf 1974385))) (node (node (lf 12282159251) (lf 136348502523956) (lf 7969930282029413957674) (lf 12282159251)) (node (lf 135802102669463) (lf 1035933474257109032) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101272279) (lf 8412670166292385923136) (lf 15101272279) (lf 15101272279)) (node (lf 2089087) (lf 828739306377019400) (lf 2089087) (lf 2089087))) (node (node (lf 121506572230797) (lf 1035945568885194763) (lf 121506572230797) (lf 121506572230797)) (node (lf 55531042086981) (lf 7822239236948668891180) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332690018385) (lf 9150639015030982262860) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211559) (lf 936849886690279432) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1237127) (lf 3391859) (lf 7305631310497920057364) (lf 1237127)) (node (lf 30239724199971) (lf 1035913683047710748) (lf 30239724199971) (lf 30239724199971)) (node (lf 121509793800333) (lf 981890277923356724) (lf 121509793800333) (lf 121509793800333)) (node (lf 8121098281) (lf 8855473108646722584676) (lf 8121098281) (lf 8121098281))) (node (node (lf 2214731785) (lf 125353386082344) (lf 7969759139746015428640) (lf 2214731785)) (node (lf 11745452199) (lf 8855473069064303984668) (lf 11745452199) (lf 11745452199)) (node (lf 9003002018649834406036) (lf 8486367065097252634678) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 811059) (lf 1103489671583268896) (lf 811059) (lf 811059))) (node (node (lf 14563860617) (lf 1144014369970962486) (lf 1071965575314260038) (lf 14563860617)) (node (lf 532533) (lf 1117009263874179112) (lf 532533) (lf 532533)) (node (lf 121510733439179) (lf 8486484164185122619456) (lf 121510733439179) (lf 121510733439179)) (node (lf 3260675) (lf 7969660047360073564168) (lf 3260675) (lf 3260675))) (node (node (lf 10805829787) (lf 1080987064931844192) (lf 10805829787) (lf 10805829787)) (node (lf 5302181955) (lf 9150449846254446313516) (lf 5302181955) (lf 5302181955)) (node (lf 123709622460577) (lf 8412724220483030745172) (lf 123709622460577) (lf 123709622460577)) (node (lf 3473717) (lf 7969903241739952013320) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342673) (lf 6051225687487578062860) (lf 77978150488493595035746308)) (node (lf 15100813471) (lf 1144040757645852683) (lf 15100813471) (lf 15100813471)) (node (lf 5973352517) (lf 8412679162496524402732) (lf 5973352517) (lf 5973352517)) (node (lf 1876069) (lf 8412697199984778100822) (lf 1876069) (lf 1876069))) (node (node (lf 80999653353768227677749252) (lf 9060024331) (lf 7305631311597431685142) (lf 80999653353768227677749252)) (node (lf 2751766537) (lf 8486367050803601473564) (lf 2751766537) (lf 2751766537)) (node (lf 7583965261) (lf 1026937269984591924) (lf 7583965261) (lf 7583965261)) (node (lf 129207784521898) (lf 1103472077786349576) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1812127763) (lf 1035922479140667403) (lf 936849888569327652) (lf 1812127763)) (node (lf 1080969475564880016) (lf 105557411659816) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 122609976631495) (lf 8855419040162426601526) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121147479) (lf 1103500667773452336) (lf 8121147479) (lf 8121147479))) (node (node (lf 85232590831888008332066826) (lf 1008918473160097803) (lf 8781623065464292442182) (lf 85232590831888008332066826)) (node (lf 1581121) (lf 1080989262411497512) (lf 1581121) (lf 1581121)) (node (lf 8265136760400524181660) (lf 9150639008433912496192) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3211535) (lf 7453205256490795139080) (lf 3211535) (lf 3211535)))) (node (node (node (lf 7158066364012550996100) (lf 3277151) (lf 828753600296828940) (lf 7158066364012550996100)) (node (lf 2886000675) (lf 1008892084880736284) (lf 2886000675) (lf 2886000675)) (node (lf 120410282221763) (lf 9150593961442522431532) (lf 120410282221763) (lf 120410282221763)) (node (lf 127008828350631) (lf 9150639020528540401750) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 7527046286980775231620) (lf 963856091224653852) (lf 6125039693076896153626) (lf 7527046286980775231620)) (node (lf 26941055131661) (lf 9150539909450900865052) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107603027) (lf 1035947767908483124) (lf 6107603027) (lf 6107603027)) (node (lf 132507192090799) (lf 134702523580428) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10537312403) (lf 119856096297012) (lf 7674737338654227218470) (lf 10537312403)) (node (lf 30239992635415) (lf 1008906378532012072) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426882133) (lf 7896125303430559924288) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577781943) (lf 1103503967784779846) (lf 16577781943) (lf 16577781943))) (node (node (lf 15944730714125) (lf 1026937269984591883) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161600707) (lf 954857684640104492) (lf 14161600707) (lf 14161600707)) (node (lf 140202833862871) (lf 8412697194487219961932) (lf 140202833862871) (lf 140202833862871)) (node (lf 3195163) (lf 8191102041038283653128) (lf 3195163) (lf 3195163)))) (node (node (node (lf 11074117765) (lf 3441003) (lf 8191029990041315360788) (lf 11074117765)) (node (lf 55528894275589) (lf 8633850931400998748188) (lf 55528894275589) (lf 55528894275589)) (node (lf 1495239061920104460) (lf 954863182198259764) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 925799) (lf 9150666044325327929434) (lf 925799) (lf 925799))) (node (node (lf 1433745) (lf 94560953106443) (lf 972878684917268506) (lf 1433745)) (node (lf 96768634421388) (lf 8412724189696705167388) (lf 96768634421388) (lf 96768634421388)) (node (lf 48933972254741) (lf 1053968763756265524) (lf 48933972254741) (lf 48933972254741)) (node (lf 7583965233) (lf 134702523662358) (lf 7583965233) (lf 7583965233))) (node (node (lf 14429905047) (lf 139646432870411) (lf 7969885249331675054128) (lf 14429905047)) (node (lf 12282290327) (lf 1144019866924613672) (lf 12282290327) (lf 12282290327)) (node (lf 16711885013) (lf 9150539929242110165056) (lf 16711885013) (lf 16711885013)) (node (lf 210015244632158) (lf 7969624018563054534664) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 720662262378037388) (lf 1008926172358901850) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125908377182403) (lf 8855256905078282829868) (lf 125908377182403) (lf 125908377182403)) (node (lf 1585320401457315920) (lf 8265105231896812109908) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326247) (lf 7305793433487435923464) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9740061023700435124228) (lf 3375481) (lf 6494001592850987663380) (lf 9740061023700435124228)) (node (lf 88859811120685952352403462) (lf 1144000075715215388) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 990904631520952460) (lf 1053947873035026484) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 61030076801099) (lf 9371999957110039068772) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 5436088337) (lf 126450682626059) (lf 936849888300892192) (lf 5436088337)) (node (lf 16040452263) (lf 9371999917527620468764) (lf 16040452263) (lf 16040452263)) (node (lf 1761367) (lf 8855355989767643299894) (lf 1761367) (lf 1761367)) (node (lf 2007267) (lf 1103503965234642976) (lf 2007267) (lf 2007267))) (node (node (lf 14563942549) (lf 963875882702389312) (lf 972891881070067792) (lf 14563942549)) (node (lf 434205) (lf 1035945568885194792) (lf 434205) (lf 434205)) (node (lf 120410684874907) (lf 9371927879724791709760) (lf 120410684874907) (lf 120410684874907)) (node (lf 3449251) (lf 6124994647185017716744) (lf 3449251) (lf 3449251))) (node (node (lf 10671579287) (lf 1144037459110920203) (lf 10671579287) (lf 10671579287)) (node (lf 98531217821735768159698950) (lf 8043699245025388494892) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1013431976446263456) (lf 9150593983432754987092) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3522871) (lf 5534689831825006821388) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1335429) (lf 3473749) (lf 7231817308207136849932) (lf 1335429)) (node (lf 15100813469) (lf 1117024657037197323) (lf 15100813469) (lf 15100813469)) (node (lf 5973254153) (lf 9150548925446248644652) (lf 5973254153) (lf 5973254153)) (node (lf 134155788370116) (lf 8486511197877514797142) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 112709673787525) (lf 126452897726475) (lf 7305703369191469744150) (lf 112709673787525)) (node (lf 90068884478223274941366282) (lf 9371810766343270563868) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 101553901350691461298487312) (lf 1117009263874179124) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 69826572574827) (lf 134702523547656) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14161191059) (lf 1080958476085461003) (lf 8191264186018032074788) (lf 14161191059)) (node (lf 3557187619) (lf 119852807651368) (lf 3557187619) (lf 3557187619)) (node (lf 122609976533143) (lf 9150593966940080570422) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523800631) (lf 134703731900490) (lf 8523800631) (lf 8523800631))) (node (node (lf 120407194837147) (lf 1035940071326973963) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953460897) (lf 1080990361923141672) (lf 12953460897) (lf 12953460897)) (node (lf 69825498701915) (lf 9372062987713613070400) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326223) (lf 6493992579054663139336) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2483101701) (lf 3408225) (lf 828759097855049740) (lf 2483101701)) (node (lf 15235063971) (lf 1116978477548240924) (lf 15235063971) (lf 15235063971)) (node (lf 981896882577490058) (lf 8855464070661142249516) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 135805189808295) (lf 8486511200076538052698) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 647185) (lf 1008892084880637963) (lf 7453205266386399789082) (lf 647185)) (node (lf 26941055082509) (lf 8412679153700431380508) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430150867) (lf 1144034160575987764) (lf 14430150867) (lf 14430150867)) (node (lf 140203773485287) (lf 1103500665357533196) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 14295408773) (lf 125353654517812) (lf 8781587019075087368230) (lf 14295408773)) (node (lf 1396180759362191382) (lf 1116992771199516712) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 6510288981) (lf 8486421113790339317824) (lf 6510288981) (lf 6510288981)) (node (lf 136905775325369) (lf 5460866824533992112136) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 2214830101) (lf 1117009264881107028) (lf 2214830101) (lf 2214830101)) (node (lf 8338874188302428700867) (lf 1026915279751774252) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 122610245099679) (lf 8412724216084984234060) (lf 122610245099679) (lf 122610245099679)) (node (lf 3391773) (lf 7453250292487068925960) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221798021) (lf 3211631) (lf 7231817312605183361044) (lf 13221798021)) (node (lf 94569074278532) (lf 819740897712701468) (lf 94569074278532) (lf 94569074278532)) (node (lf 121510062301387) (lf 1026920777309929524) (lf 121510062301387) (lf 121510062301387)) (node (lf 843817) (lf 8634112177562782056544) (lf 843817) (lf 843817))) (node (node (lf 1433735) (lf 100059182333963) (lf 7674737332057157451802) (lf 1433735)) (node (lf 7449485359) (lf 9150593952646429409308) (lf 7449485359) (lf 7449485359)) (node (lf 1531272257522401300) (lf 1080992560946430004) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16175186096) (lf 1103500666028621846) (lf 16175186096) (lf 16175186096))) (node (node (lf 10805764245) (lf 963870384875814966) (lf 909834889216999492) (lf 10805764245)) (node (lf 136902151184567) (lf 1035940071326973992) (lf 136902151184567) (lf 136902151184567)) (node (lf 52232909840411) (lf 8412679173491640680512) (lf 52232909840411) (lf 52232909840411)) (node (lf 17114718431) (lf 5903624711100845686792) (lf 17114718431) (lf 17114718431))) (node (node (lf 990879889489035404) (lf 1117012562409111563) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 125908377182341) (lf 7822284272944942678060) (lf 125908377182341) (lf 125908377182341)) (node (lf 123710025212113) (lf 8855401042256591503444) (lf 123710025212113) (lf 123710025212113)) (node (lf 3309867) (lf 8191237149027105013768) (lf 3309867) (lf 3309867)))) (node (node (node (lf 106507) (lf 3506553) (lf 936849887495585812) (lf 106507)) (node (lf 1035923583015338118) (lf 7896026204447548293148) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6376005711) (lf 954875276826345524) (lf 6376005711) (lf 6376005711)) (node (lf 1630363545429098570) (lf 9371999958209550696550) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 11879456909) (lf 136348770959400) (lf 7674728328156437577760) (lf 11879456909)) (node (lf 91882494582086001678942224) (lf 94561490010152) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 47834326425623) (lf 9150539923744552026166) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023635) (lf 1103496268921569316) (lf 2023635) (lf 2023635))) (node (node (lf 12416458889) (lf 1026926277485690944) (lf 7969885260326791331908) (lf 12416458889)) (node (lf 1581215) (lf 1026940568519524392) (lf 1581215) (lf 1581215)) (node (lf 990912328639266970) (lf 8855446067257749012544) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3383707) (lf 7969669054559328321544) (lf 3383707) (lf 3383707))) (node (node (lf 14966579351) (lf 1053967664244621323) (lf 14966579351) (lf 14966579351)) (node (lf 126458200121478) (lf 8633995055385167888428) (lf 126458200121478) (lf 126458200121478)) (node (lf 7181475939) (lf 9150611997831264501844) (lf 7181475939) (lf 7181475939)) (node (lf 3293511) (lf 6124985642184786214924) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 155655) (lf 3342667) (lf 7305577262904345001996) (lf 155655)) (node (lf 53330676293661) (lf 1053968765970890854) (lf 53330676293661) (lf 53330676293661)) (node (lf 4765294601) (lf 8412670155297269645356) (lf 4765294601) (lf 4765294601)) (node (lf 15369789635) (lf 8855491114249139077204) (lf 15369789635) (lf 15369789635))) (node (node (lf 1269899) (lf 3359103) (lf 7674737328758622568468) (lf 1269899)) (node (lf 22542605918217) (lf 9150404801462079504412) (lf 22542605918217) (lf 22542605918217)) (node (lf 6375989319) (lf 1053954470104891444) (lf 6375989319) (lf 6375989319)) (node (lf 131407411962059) (lf 9372026982006338224234) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 11879587985) (lf 864785690750451723) (lf 7969885240535582031904) (lf 11879587985)) (node (lf 106114751766673) (lf 1008900880973791272) (lf 106114751766673) (lf 106114751766673)) (node (lf 122610110882003) (lf 8486466144289054965814) (lf 122610110882003) (lf 122610110882003)) (node (lf 1108019663920054450) (lf 1103490771497566246) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 972865490509791368) (lf 1116998268757737483) (lf 8191291225207982391364) (lf 972865490509791368)) (node (lf 17114341535) (lf 1026943867054456872) (lf 17114341535) (lf 17114341535)) (node (lf 14832853149) (lf 9150611986836148224064) (lf 14832853149) (lf 14832853149)) (node (lf 3293449) (lf 7453178234893030866952) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597575) (lf 3490135) (lf 6051252709085342334988) (lf 1597575)) (node (lf 15100813457) (lf 85765396955164) (lf 15100813457) (lf 15100813457)) (node (lf 729097) (lf 8634058105779951190060) (lf 729097) (lf 729097)) (node (lf 7449927779) (lf 9150611998930776129622) (lf 7449927779) (lf 7449927779))) (node (node (lf 112710479093893) (lf 85770967089180) (lf 999900282413105174) (lf 112710479093893)) (node (lf 15772000427) (lf 9150503880653881835548) (lf 15772000427) (lf 15772000427)) (node (lf 131956429430988) (lf 1035945568885194804) (lf 131956429430988) (lf 131956429430988)) (node (lf 69826438324271) (lf 1103500665089097736) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14161240211) (lf 105562176487476) (lf 882806693175001126) (lf 14161240211)) (node (lf 12282388627) (lf 131948911951912) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061571222) (lf 9150620988537844842550) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130791) (lf 1103492972534120516) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698143899) (lf 1117004866834595916) (lf 14698143899) (lf 14698143899)) (node (lf 5033730115) (lf 1144042956669141032) (lf 5033730115) (lf 5033730115)) (node (lf 69825364451415) (lf 9150539935839179931724) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162391) (lf 6494001586253917896712) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630683653) (lf 3375461) (lf 972878683977744396) (lf 4630683653)) (node (lf 15235113123) (lf 7527046286976412385308) (lf 15235113123) (lf 15235113123)) (node (lf 1679437) (lf 8855491092258906521644) (lf 1679437) (lf 1679437)) (node (lf 1108016365720617126) (lf 9150612001129799385178) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 385055) (lf 1035913685531148316) (lf 7453250302382673575962) (lf 385055)) (node (lf 97318390292621) (lf 8265123215508996046876) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430134467) (lf 1117015860944044084) (lf 14430134467) (lf 14430134467)) (node (lf 1144046262788374702) (lf 1103478675661520916) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 10256777044239291965446) (lf 128652189450292) (lf 7969876238833885413418) (lf 10256777044239291965446)) (node (lf 16577405111) (lf 981890277923356712) (lf 16577405111) (lf 16577405111)) (node (lf 136903762043093) (lf 7896161332227578953792) (lf 136903762043093) (lf 136903762043093)) (node (lf 136905573990584) (lf 6124949611188743929864) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 121506840682651) (lf 1008923970718318603) (lf 121506840682651) (lf 121506840682651)) (node (lf 5704884293) (lf 1144008871808237612) (lf 5704884293) (lf 5704884293)) (node (lf 1144037465621446814) (lf 8855473095452583051340) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3326241) (lf 882806691161735176) (lf 3326241) (lf 3326241)))) (node (node (node (lf 319495) (lf 3457393) (lf 6125039689778361270292) (lf 319495)) (node (lf 125355869642884) (lf 981870486713958428) (lf 125355869642884) (lf 125355869642884)) (node (lf 121510062301381) (lf 918839882200645684) (lf 121510062301381) (lf 121510062301381)) (node (lf 8120999977) (lf 9150666047623862812768) (lf 8120999977) (lf 8120999977))) (node (node (lf 2214731789) (lf 119855827861544) (lf 828753601639006240) (lf 2214731789)) (node (lf 11879702695) (lf 9150611967044938924060) (lf 11879702695) (lf 11879702695)) (node (lf 119311307415701) (lf 1144050653250650164) (lf 119311307415701) (lf 119311307415701)) (node (lf 974931) (lf 1103492969715548186) (lf 974931) (lf 974931))) (node (node (lf 12416458903) (lf 1116992772206690358) (lf 936857586492899398) (lf 12416458903)) (node (lf 1466523) (lf 1026937269984591912) (lf 1466523) (lf 1466523)) (node (lf 12765570287405265141786) (lf 9371909865326282195008) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3219847) (lf 7305577260705321746440) (lf 3219847) (lf 3219847))) (node (node (lf 2080595991) (lf 1035951068658057312) (lf 2080595991) (lf 2080595991)) (node (lf 8412670172895966150788) (lf 8486367059599694495788) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123709890961617) (lf 8486484175180238897236) (lf 123709890961617) (lf 123709890961617)) (node (lf 3309873) (lf 8191246156226359771144) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548875) (lf 3457357) (lf 8191020978444014092300) (lf 548875)) (node (lf 10805829789) (lf 1117019159478976523) (lf 10805829789) (lf 10805829789)) (node (lf 729159) (lf 9371900847131911159852) (lf 729159) (lf 729159)) (node (lf 15504007331) (lf 9372026969911710318676) (lf 15504007331) (lf 15504007331))) (node (node (lf 42333143965709) (lf 3473791) (lf 7969930269934786052116) (lf 42333143965709)) (node (lf 2751782921) (lf 8043645193033766928412) (lf 2751782921) (lf 2751782921)) (node (lf 6510223439) (lf 963886874261880884) (lf 6510223439) (lf 6510223439)) (node (lf 130857656139978) (lf 1103463281693196296) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1204243) (lf 1008900880973791243) (lf 828759099465662500) (lf 1204243)) (node (lf 864788446912544912) (lf 1116987273641295912) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122610110881943) (lf 9371909859828724056118) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023543) (lf 134702523875376) (lf 2023543) (lf 2023543))) (node (node (lf 972878685320413320) (lf 954875280248963148) (lf 7969930297422576746566) (lf 972878685320413320)) (node (lf 2089135) (lf 1144037459110920232) (lf 2089135) (lf 2089135)) (node (lf 14832804045) (lf 9150620994035402981440) (lf 14832804045) (lf 14832804045)) (node (lf 3260685) (lf 828750301493461000) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1335443) (lf 3473755) (lf 7305631306099873546252) (lf 1335443)) (node (lf 1335331) (lf 954848888546983964) (lf 1335331) (lf 1335331)) (node (lf 99739700883462732043010058) (lf 8412724198492798189612) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61029808136231) (lf 9150621006130030886998) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7526974222789667537028) (lf 864776894657298443) (lf 7969885235038023893014) (lf 7526974222789667537028)) (node (lf 8633859947400709554314) (lf 8412670146501176623132) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 131956429430928) (lf 1144031961552699444) (lf 131956429430928) (lf 131956429430928)) (node (lf 110621361578709332299202606) (lf 1103466580496564236) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 46732801122309) (lf 117656804573236) (lf 972878685722574886) (lf 46732801122309)) (node (lf 3557072917) (lf 954863182198259752) (lf 3557072917) (lf 3557072917)) (node (lf 1777753) (lf 9150666024534118629430) (lf 1777753) (lf 1777753)) (node (lf 17114783959) (lf 1103512763743715396) (lf 17114783959) (lf 17114783959))) (node (node (lf 18143888236565) (lf 981901273039798283) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161584323) (lf 819749693805723692) (lf 14161584323) (lf 14161584323)) (node (lf 123710025195735) (lf 9150548943038434689100) (lf 123710025195735) (lf 123710025195735)) (node (lf 3293463) (lf 7453232278088559411208) (lf 3293463) (lf 3293463)))) (node (node (node (lf 11074084997) (lf 3506533) (lf 7674737324360576057356) (lf 11074084997)) (node (lf 55528357437477) (lf 8264916049926136627228) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535388872717) (lf 9372062976718496792620) (lf 44535388872717) (lf 44535388872717)) (node (lf 843877) (lf 9371981937213971415130) (lf 843877) (lf 843877))) (node (node (lf 1187979) (lf 1116978477548142603) (lf 882806692369694746) (lf 1187979)) (node (lf 96768634470564) (lf 8855419025868775440412) (lf 96768634470564) (lf 96768634470564)) (node (lf 8043744303020015894674) (lf 1080989262411497524) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7584211025) (lf 1103492969312894996) (lf 7584211025) (lf 7584211025))) (node (node (lf 14429642899) (lf 136347495333899) (lf 891813893100847152) (lf 14429642899)) (node (lf 12282388647) (lf 1053947873035026472) (lf 12282388647) (lf 12282388647)) (node (lf 16711885015) (lf 8486457142587358347328) (lf 16711885015) (lf 16711885015)) (node (lf 1720444884563640414) (lf 7231754255613330292744) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 121506840682645) (lf 1117010364392734806) (lf 121506840682645) (lf 121506840682645)) (node (lf 55531042021381) (lf 8043600165833586163756) (lf 55531042021381) (lf 55531042021381)) (node (lf 53332690018337) (lf 9150666036628746534988) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227943) (lf 972878683709308936) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1368199) (lf 3424627) (lf 7674566191972782178324) (lf 1368199)) (node (lf 56628540137507) (lf 1053928081825628188) (lf 56628540137507) (lf 56628540137507)) (node (lf 990906280989769924) (lf 1008911876090232884) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 925737) (lf 9150621013826612281444) (lf 925737) (lf 925737))) (node (node (lf 3288473609) (lf 125351036780555) (lf 7305703374689027883040) (lf 3288473609)) (node (lf 1433771) (lf 9150620974244193681436) (lf 1433771) (lf 1433771)) (node (lf 9002984002601856041108) (lf 8855301946572114755638) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 679987) (lf 1103490771094913056) (lf 679987) (lf 679987))) (node (node (lf 14564139159) (lf 918839882200645643) (lf 936859785516154954) (lf 14564139159)) (node (lf 532525) (lf 981902372551442472) (lf 532525) (lf 532525)) (node (lf 121510733373595) (lf 8634058116775067467840) (lf 121510733373595) (lf 121510733373595)) (node (lf 3285391) (lf 8191020976244990836744) (lf 3285391) (lf 3285391))) (node (node (lf 10805829783) (lf 1117015861950873696) (lf 10805829783) (lf 10805829783)) (node (lf 5839052867) (lf 9371810775139363586092) (lf 5839052867) (lf 5839052867)) (node (lf 1013431976714764496) (lf 8486511196778003169364) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3506485) (lf 7969930263337716285448) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1106053) (lf 3375445) (lf 6125012663782550487052) (lf 1106053)) (node (lf 123708011454623) (lf 1080992560946429963) (lf 123708011454623) (lf 123708011454623)) (node (lf 663621) (lf 8486466138791496826924) (lf 663621) (lf 663621)) (node (lf 6778560549) (lf 8486484176279750525014) (lf 6778560549) (lf 6778560549))) (node (node (lf 81000833945388945089052676) (lf 112159246352395) (lf 7305649325995941199894) (lf 81000833945388945089052676)) (node (lf 3288670217) (lf 8633941003393546321948) (lf 3288670217) (lf 3288670217)) (node (lf 62128917192781) (lf 1035944469373550644) (lf 62128917192781) (lf 62128917192781)) (node (lf 1071985919098699946) (lf 1103473177297993736) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 10134659219) (lf 1035922481624170540) (lf 972878685588357156) (lf 10134659219)) (node (lf 1080969475564863632) (lf 112155286732840) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 122609976631447) (lf 9150566945342316298294) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121147447) (lf 1103503966308384816) (lf 8121147447) (lf 8121147447))) (node (node (lf 10404368998033204142090) (lf 1026932874287022156) (lf 8781650087062056714310) (lf 10404368998033204142090)) (node (lf 4362477601) (lf 1117018059967332392) (lf 4362477601) (lf 4362477601)) (node (lf 1826911) (lf 9371999937318829768768) (lf 1826911) (lf 1826911)) (node (lf 3244303) (lf 7674566185375712411656) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1089541) (lf 3318163) (lf 7453250294686092181516) (lf 1089541)) (node (lf 11208532131) (lf 1026906483658653724) (lf 11208532131) (lf 11208532131)) (node (lf 129206375243971) (lf 9371954890327439704108) (lf 129206375243971) (lf 129206375243971)) (node (lf 135805726941383) (lf 9150666042126304673878) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 139275) (lf 963856087935844363) (lf 828750302701420570) (lf 139275)) (node (lf 3020251173) (lf 9371900838335818137628) (lf 3020251173) (lf 3020251173)) (node (lf 5704933395) (lf 1053962166686400564) (lf 5704933395) (lf 5704933395)) (node (lf 140203907735783) (lf 1103489670241091596) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14295408787) (lf 123154362794036) (lf 7969885243834116915238) (lf 14295408787)) (node (lf 1396146124410372118) (lf 1026920777309929512) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 6510288983) (lf 8043699256020504772672) (lf 6510288983) (lf 6510288983)) (node (lf 16577650871) (lf 1103500669920936016) (lf 16577650871) (lf 16577650871))) (node (node (lf 1946378261) (lf 1035944471588290644) (lf 1946378261) (lf 1946378261)) (node (lf 15235342531) (lf 963864884029063212) (lf 15235342531) (lf 15235342531)) (node (lf 123710025162911) (lf 8486484170782192386124) (lf 123710025162911) (lf 123710025162911)) (node (lf 3244315) (lf 8781397851398063046664) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13221601413) (lf 3457387) (lf 6051225691885624573972) (lf 13221601413)) (node (lf 88255274378863047984037892) (lf 8855211860285916020764) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1495237412451287052) (lf 963870381587218484) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 7584145449) (lf 9372063002007264231514) (lf 7584145449) (lf 7584145449))) (node (node (lf 1302667) (lf 94567328481320) (lf 999900282681540634) (lf 1302667)) (node (lf 1433647) (lf 8486511165991677591580) (lf 1433647) (lf 1433647)) (node (lf 1531272257522516036) (lf 1080990361923141684) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1657386792661942320) (lf 1103489670912180246) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 118209782145171) (lf 918834384642424843) (lf 8191246178216592326704) (lf 118209782145171)) (node (lf 16577388695) (lf 954875276826345512) (lf 16577388695) (lf 16577388695)) (node (lf 16711950553) (lf 9371900858127027437632) (lf 16711950553) (lf 16711950553)) (node (lf 140204310388959) (lf 8190984947447971807240) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 990879889489084564) (lf 1008926169741606923) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 125908377247941) (lf 9150404810258172526636) (lf 125908377247941) (lf 125908377247941)) (node (lf 1585320401457315872) (lf 8412679184486756958292) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3162411) (lf 7453367386077380771848) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9731907717) (lf 3408249) (lf 828753600833699860) (lf 9731907717)) (node (lf 127005875298467) (lf 7084369465202851627036) (lf 127005875298467) (lf 127005875298467)) (node (lf 990906280989720716) (lf 1080969471201902644) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 61030076801067) (lf 9150666049822886068324) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 5436219409) (lf 126453166161960) (lf 972878685319921696) (lf 5436219409)) (node (lf 1958063) (lf 9150666010240467468316) (lf 1958063) (lf 1958063)) (node (lf 52232775721031) (lf 9150503894947532996662) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007251) (lf 134702523777060) (lf 2007251) (lf 2007251))) (node (node (lf 12416360585) (lf 981890277923356683) (lf 999913478834339920) (lf 12416360585)) (node (lf 368669) (lf 1080981565829988392) (lf 368669) (lf 368669)) (node (lf 999920078253867210) (lf 8412724209487914467392) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3482023) (lf 7231799291609604079624) (lf 3482023) (lf 3482023))) (node (node (lf 1302683) (lf 1035953267681312868) (lf 1302683) (lf 1302683)) (node (lf 127008023044291) (lf 8265060173910305767468) (lf 127008023044291) (lf 127008023044291)) (node (lf 1013430876934635680) (lf 9371954912317672259668) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3350935) (lf 5682263784414951669772) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3490133) (lf 7305604284502109274124) (lf 1597573)) (node (lf 106113677893777) (lf 1117024658312331376) (lf 106113677893777) (lf 106113677893777)) (node (lf 565257) (lf 9371909854331165917228) (lf 565257) (lf 565257)) (node (lf 134155788370084) (lf 8634085150467459645526) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 95118293082253) (lf 85771235426332) (lf 8191147084731138834454) (lf 95118293082253)) (node (lf 10994736874783047434250) (lf 7896125283639350624284) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 132506252353741) (lf 1144030862041055284) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856929839) (lf 1103489669972656136) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10403111059) (lf 1116987274648551468) (lf 828755801064947750) (lf 10403111059)) (node (lf 3691405347) (lf 123151745187880) (lf 3691405347) (lf 3691405347)) (node (lf 135804653068439) (lf 8486529194683838267446) (lf 135804653068439) (lf 135804653068439)) (node (lf 7986798679) (lf 134704134553680) (lf 7986798679) (lf 7986798679))) (node (node (lf 10537361555) (lf 1053954470104891403) (lf 10537361555) (lf 10537361555)) (node (lf 106115288670369) (lf 1117019159478976552) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332690034719) (lf 7896161338824648720460) (lf 53332690034719) (lf 53332690034719)) (node (lf 3178773) (lf 828752500516749320) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630585349) (lf 3440993) (lf 882806691430170636) (lf 4630585349)) (node (lf 11476983971) (lf 1144000075715117084) (lf 11476983971) (lf 11476983971)) (node (lf 1053954476615417994) (lf 9150611975841031946284) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1108016365720846534) (lf 8855446081551400173658) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 253963) (lf 1026906486007955484) (lf 7969714100451206758426) (lf 253963)) (node (lf 3288702989) (lf 8486466129995403804700) (lf 3288702989) (lf 3288702989)) (node (lf 14698586323) (lf 1026943867054456884) (lf 14698586323) (lf 14698586323)) (node (lf 131407411994799) (lf 1103503963892465676) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 954848892909928580) (lf 126452897726516) (lf 8781650069469870669862) (lf 954848892909928580)) (node (lf 101717107957927) (lf 1144014369366392872) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769429) (lf 8633995066380284166208) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905708437720) (lf 5534653800828964536328) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 2214830093) (lf 1117009263874179083) (lf 2214830093) (lf 2214830093)) (node (lf 1613893) (lf 1035922479140732972) (lf 1613893) (lf 1613893)) (node (lf 140202699612319) (lf 8486511192379956658252) (lf 140202699612319) (lf 140202699612319)) (node (lf 3178785) (lf 828759097586614280) (lf 3178785) (lf 3178785)))) (node (node (node (lf 7231862348606289805445) (lf 3244399) (lf 7305604288900155785236) (lf 7231862348606289805445)) (node (lf 125355869642914) (lf 864776894657495068) (lf 125355869642914) (lf 125355869642914)) (node (lf 114912724082829) (lf 1035927976698888244) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121098341) (lf 8855473106447699329120) (lf 8121098341) (lf 8121098341))) (node (node (lf 1433759) (lf 105562444922920) (lf 7969885237237047148570) (lf 1433759)) (node (lf 3154468903) (lf 9371954881531346681884) (lf 3154468903) (lf 3154468903)) (node (lf 119311307530389) (lf 1117021358502264884) (lf 119311307530389) (lf 119311307530389)) (node (lf 132507124760752) (lf 1103469879971020826) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 10134659209) (lf 1008906381149601846) (lf 936856486981271620) (lf 10134659209)) (node (lf 16711622839) (lf 1080976068271767592) (lf 16711622839) (lf 16711622839)) (node (lf 1558297154224275530) (lf 8486466149786613104704) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 140204243271902) (lf 6124985639985762959368) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1302559) (lf 1117012563684425818) (lf 1302559) (lf 1302559)) (node (lf 1026937276964839618) (lf 7896071249239915102252) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 123710025212065) (lf 9150548947436481200212) (lf 123710025212065) (lf 123710025212065)) (node (lf 3391789) (lf 8781532959386884407304) (lf 3391789) (lf 3391789)))) (node (node (node (lf 221195) (lf 3539321) (lf 972878684514615316) (lf 221195)) (node (lf 1035927981061849222) (lf 8043600157037493141532) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449747535) (lf 981896874993221684) (lf 7449747535) (lf 7449747535)) (node (lf 1630363545429098538) (lf 9150666050922397696102) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 14026940557) (lf 139646432772107) (lf 7969876233336327274528) (lf 14026940557)) (node (lf 91882494649641645491159056) (lf 864785690750451752) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 52232641372183) (lf 9371900852629469298742) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023603) (lf 1103500666968145956) (lf 2023603) (lf 2023603))) (node (node (lf 14563942537) (lf 1035933476472012864) (lf 8191246189211708604484) (lf 14563942537)) (node (lf 2089153) (lf 1035947767908483112) (lf 2089153) (lf 2089153)) (node (lf 999919527894007962) (lf 9150593972437638709312) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178761) (lf 5903651732698609958920) (lf 3178761) (lf 3178761))) (node (node (lf 1826975) (lf 1080989262411497483) (lf 1826975) (lf 1826975)) (node (lf 1035945575395639430) (lf 9150503889449974857772) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7181492323) (lf 9371972926716181774420) (lf 7181492323) (lf 7181492323)) (node (lf 3342663) (lf 6272559594774731063308) (lf 3342663) (lf 3342663)))))))
set_option maxRecDepth 524288 in
private def p39363 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa0a13fc06f04fd09f6037827c850301bc14042af81120aba276c70d09d9056e036815a815f021405740ad810a02b2059c08501651876385861c8c471c2c31146218e161882279c70d09e513be38684ee89d71c3427544f18e1a13c203cc06b00f11d0638487408e871c243a14e21810e38820d5c08703550ff603883fca5d71c9c39f52e98766475a8e3c04f238d469603791a4a5cf0bdc070529ba53601d2972c07f022606bc0c952e38c2200d293fc0ef24fd0ffe03883fea5c317142e392df898a15f2403c7f7100d1ece44087b2a5bb04440a152db810e07e43d552d9837a082a96bc11900694b560f780e0a5a708dc13152d1829a04a2967c2f10d951e66035804f00f103363cc80cca56315342fb47ab821603823d2c8610f491e5e03180cd00c61e5c43987ab2562050a966c0e101fa041c0ee52cb82164b223fcc7f91007220c40152c981120b94070444181161102963c30b01c11f9e06687e702894b165ce8ba30d462eaa961c06f05ce038295ec49f0dc5111695e8444a58300e404c52bf8f061f6a95ec02701c14aee07e86e2a573128c07052b785e24ad632286ca8f3b1e7406652b380c60512958c33304f51e4e3c980cc84cf099c139486d910a21b437852af80c60a1c01e8074a55b11a4254526d81da0a2c16d87d2a4b30e5418a47d380c649b441b87d304e200440029258a4db018c3c387af24d94aae158830ea55349943db525d802a033492e8764a54f0bac36552a584720b423ffc7f70ffd4a8e02a82c9254308e412e47958f2a033294fc2eb0db54a7607e830ea5374a041045299846e1ee294bc7830f194a5625c85990ac14a4e2cc8e5a90cf01bc4335291896a135a14dc08105351f76184825c8f231f7441b8790a4fb021407e82cb24f94a3e10d81d68ee71dcc40a528d85ce09ea433c2e710cd4a2e445882b910a20aa43cc87b10f11e6e3cd80cca513209c42288909033221440c52878a9a17c2942c71b0b461d4a922c0d301ae49123ebc8810fad4a0e5e3836d17dd1f3e43987cea5031f0c3c1c8730f0549fe033828b24fd49a603280cd0fce05223ecc7d924d20bf293fc03b00e91e2e441878a8fc31f8417e527d80aa02b293dc7cd24f3220c3ec526f80ce49ba93bc1e10362033404b879311021e2293ac0e9057a0bf2939c04b009a076a3b9c0cd0ee61e72938c79701991fee43987faa4df08d4139526d80ea000c0a1526b8f1649a644187e2a4cf022c070476f8ede0332932c8730f551f9e3d588730f2d1dbe3b787988ee31dc43f347a791021e9a3b1c0650ec54956032803d01da491e03a80cd248e1dfa3dcc2f300de0d0c13d47ad90c21ee23b7c76f0f5a050a3e5d2550f95498e0f38142a4c30bcc1ac525f91021f2a3dac8830f6949764418794900b1ee443088048ed71efc105476781a60c3a3b1c115019a1e4c3ca87970ec61d9c3b587bf0f6a1eac10581950b32051292dc7ad10c21f4292cc14300ea495e3d3925591021dfa929c7c10f43220c3d0525181161112927c7710fa5493633e924b9116214e4428852a49305841d042678fa603343b8879a84bf097c00e82668fc303343f0924791021e4a922c0530159490e03782f310cf08dc13d47778eee219a920c01f247f00cc12e523d80a246f291dc10306251fd6246846e8ef71dec3fa52398482090c38351f78b2647da443c4d90ef3207c39d877910f91df63be8886a46f05541ac5235814211da919c12b030d1fae44287ea8efb1df443a873aa4630424116522f8e3e48b61f98502a4571c4439d5229847a00d2913c5d7096620fc912c81b09b1488e38e8752a443175440c88851079487e10c921d8276075a90dc4b90ac1486638684bd0a92164409d84eca42f2f9490ac36d1779484e24686daa42312d426c520f8b0a1d2a906c6a107e64642905c7292413153c39f486f90de1bc2903c4a30dbd206e43d881aa40b205c414c8891051480e414888910e94806083830e8e7f1c2439f47758eea1fcc19d51ff8de220b443d886ea3fb140c40b8821911220828fdc30d060a03828fcc593014208840ec51f7843e02840ec51f585da0aba8f9c585087211ba8f8c5d510f221ec41f43398e3a0ce28f7c53323db12cc26b51eb803600c41f051e9847608e41b551e786d6022411c82ef055d479628e85150251478e1d9843ca3c3022c1d98444a3bf477c7f7840b1fc9477e210840f1fc5477617e87cb11021f821fdc1fd0a3a170a1fcc07107f61ccc1fc51db90c21eb211ec23b047a1c1a8ecc07107f5475e03883f8a3ab1c9439485c0a3a71b6c37182eb01c147462c58472a1271bec3808526a0ab424c82a84fb2115473e0f985c28e8b1c9c3a251cd806204fa8e5c58b08ed472606880db04591d1e3848746a38f01ac08180788a570bac364443d811610f2292c52b0dfa14928e2c5eb0e95470e2ee874aa383149c2928733237d46de04583ad236d46fe03883ab07f546f6035810500f146ee0f985e50b8946e603583faa36f116c21e45178a2e141c0c451b58b261d2a424c885109146ce37b91b18b161d2a8d7c42d0ac946b631d91a4a3571d4443a91a99112221a710c127035537766ee8df30a6a38826eec5390a7e37728d3c7170e75130e26084c30069469611f82ed0505468e2cc84b90abd468629d85431ab5467e6b285371afd467624a84991b81) (ReplayFast.packedGroup 6 0x14e44e69219276107260e189b9113a01ec03e8081082e436c4ed8a090b2e174426f8583097e15e42bb805b09ce0eb408c803503920da481c41c9875a016c0e48463015e03ec21f82ad21d9137e246889d00f601fc041807d01024f9c82684df0af215dc08c84930cca26744fc8477086a187402992458c1200d2504c48d275228543888a090e75436e9d48a150e2201fc041859d273a158a826d1472306413486d84eb00a607242ba84c31c420a8c92253e780fe01f427285830b1e164482690db00a602bc08c80d30355282643a91a90e9e1a6436786db14114f362ce8562a3e701fc04184b1097e4f320e1c48d0256020c040853f27d6276c0e1883d1032214c26c84dd0dd60efc8f941c3a7ce070a9f5c07f01061ff425a9225a44a20b28f9d3e9133a47cc9f153e78ba214fc9d48a150e224f9c39d53e9877e020c04083cd0d0627e49a48a04a7cf4ea450a93e58e2221d48d48752a7c71a0c50241c38a7e175c9d48a150b4627342ce89db0a7e1c440e193e190ee1cea3dec70b0e95070e2628597025601fc03e87bd038623149efc58727bb068c2bc53db907a20fc40c887909b21b9c39d53d98c12181c01a53d7891a17529eac53f09b2135c09583bf27a7077423b8201091a17629e8c4bf0aed4f3e04180810d014b1e18192c6a79b15944ed53cb894a17ca9e4c6bb01c14f1e110821101c14f1643c91a6a78704ec2765393a72617ca9e0c6f70e954ef603f80830b0216249de53bf80fe020c2c88587277b276c3fe89b8a7770a9c34853b986121b8a9dbc17b03ad4ed6302861ea75325041b693a8a7634ec446253b3901e20ba9d8c37512814ebe18486dea75b08e415753ab810601f49d053a986fe26029d3c08301024e529d2c37312814e8e43c8854a743125c22a539fa52a4e769cc882ca73704b44a0539990f21cea9cbc4a501c14e562fe86828ffb12d42b247fb80ce1ff43fd924f24e200341395393810a03ec0705391803609729c7c5850af94e361d591d6a64b08249928094a717015c0575389888249441d691caa70f0164131533d82124cf29c2c1f327070424070538180820194073937d10de4dfe3d38788a6fb06ec04a537b8e16098a9bcc60b0d1d4dde2c681dca6eb16042c581ab003602ba9b9c04b015d4dc617586d90d894dbe26285768ae315c4710536d81aa4bf430586c6a6d70254992820aa6d30eac9b3c51d23ad0a76159823305394d962f3874aa5c7184c97153638c6218dc38353618db20c529afc58f26bb1c343a5535b810a076a9acc5910e950ede1db83b50e0d4d5e2c5846ea6ab0ec41f0535389f205129a8c85b269f20b42af439d85d2041c1ce830e8f9712d42af427184624abc3e58270a69b11f43c9534b80da07ec070476b8f4e1daa9a4c6050c394d1e3598692a68b0bac18752d580da4b529a1c447012d4d06083933fa38a12a299ec5e504594cee1c9933986460daa99bc37d01c14cd617481ff0f554cce0ff92e6a6631b24363932f8c161a52996c11702b54cae02e83e0a65307ec03692e6a64f082c04b93258f161f02991c3b107c94c861ab83510e0d4c7e16d862b0da21aaa98ec51d07f94c6e3028694a6331e8c3c653178f4204ca940d28104154c563ae92fca4db1e8c932926ca627113c04b53118b1e13b2987c03900e94c360198262a4b7174c1054275828a496c13a530b828a476c00a530987560f82983c03307c54c16384874aa3bb0b6c31586d123ba09ca981c14526031e9c3cf52ff8f261daa97ec2f70d914bee26a8132a5f347a412e52f7828a4aa40ca47a58f4a005297ac3ab07fd4bce012825c8fb31cbc3af429d85b21f6414e52f18eba0bdc1c952ef8a064bb641386f0a5bb11ac3a552c1822a07843c487b303254ace04a919f0f1949de1d583e4a4db04cc2998144a4af07443a552558b1608b21d8c3b1075e1c1a8e6c07524ae498a8d0c72f0b6a1d7a8cfc78300e9222642185d4910b04242544883896a0f1c26b479780de1e5a3b1c1e90ec5099e03382669103039c93b487b80b64732439c1e324a921c68d0919e90df078c96e486b80e21eaa434c1e3256521960f1926c90c701f4960407580c601d20c9c07f032509c60338270813301f404c409b80fa026a14ec0810539065603f8194833301fc0cc409580fa0252218c08308610fd603483f4832f01fc0cb427580ce09d2139c06704e505260328148828b01940a2414780ca051a0a1c065028510be041842e812f01f404b4861892e114214fc081053d10ce041843290b721ec437482590f620923f9c87b0fe5212e43d884a9017221440547df910a1f7a3dec8850f791da643987688f9321cc3e447a390e61e8a3c9c8810f251d864408760908b220442d480191022002421c845108520c64228830904f2114413481f908a207a408c8451021215e4348856901f21a4407484d90d221323b6c8890ed9214644488508fef1fdc43248398fee20e240ac7f7102920de41b8862906b218441a47c590c21f123b2c8830ec91bc643886f08edb21ac37840158eda00523b4c76900291d963b280148ec31d8400a529b81da018c94d5263822a0194931521f8b22487a972c1e125c94a36037928ca3eb02248fa47458e121d1205ac085016902c604280b08c3f1c2c30f51ad80de46b213dc06f04f510fe045843e8887022c221428380de)) (q (ReplayFast.packedGroup 6 0x492c3a754cd8b3a503ca6244d38dd6134c30c54cb8c061872a64c811109d531e30f861d00ba27e2a62c59d0abd530e34d85ff0cf9530605582d0a97f015c05a532f8116022499754bd9f52449c2039128a977284432b88fca9731fac19854b78aaa1d0aa5ac7270e8152ce015827aa963124c1e3915ea95f152ca3854938b16524aa56c3cd29571bc4a54c81f09ad529e21691a2a94b164c23954a38d621b7282dd06920b606c480154918b025242a50c08500320224015826305a5527e042808905a15276042808906120b42a4dc085010e164409d81daa91f0214043948ea93316242a288f4a92f121435788370f35525683281b11ff5524e0458085093e11caa48c08b010e16c42bd548f8b1a088c0ec548d885a157aa45c54729131ca439f54878116021c2c184bf0af9521600c802b04b9520e33188fca903021404390b520b206ec80b547fa6f60b4aa3ec0190056098a43fc4c50b7615fa3bdc08b01124d1a19dc71706751dd63ba888c86770cec39d877b10fd51ee40f947990fa469aa3bc59d0ac151d6045808725bd51ce04280870b1a08740ec54718e521d0aa37c85b111951b606c80cf062551ae35986dea8d31ca42a78742a06306d4818546785da08fc13e546585ce516aa31c057016151865b383c916ad517e12282470e0d5176383824706d5516e11b827ca8b312041d483f50ff210caa2bc5e30b8d515603382310ec1514e083839f061d514624283a90c5e0fd2a27c1150fcd513621f92510b0a114a880c08309061e4a7f8c5cf0ba63fc287fd0ff0b9a174c88050ffa312174487f544b81fa0b1c05854498e321d42a23c107288b07c40705443820e07cc070544185ca1a3c157543f896a1582374c06d0dd150f626293dca87717f430c5439a8620384043836a932f0f1c1e58996a86f4a2c2b046e980e2149219ec10901f6402a19bc3370dd20cf23c8c235012a1e4414d54358f5a1e3c04b419383ce04540c9543385d20c3a9a1c0e500724cf42f284a9035a4d0a97dc04725f550c604482ef01c150be34891e0a85b0bcc13d542b822204547fb47e780ca1f9aa14c1e703264aa40a252bfa57e0a6aa13c2b5284b08d414d542380ba00d2a10c23305720a6aa0fc60d283b1cd4383541b81aa1d743635419860e505e05182d0a82b07d408f815aa827142c1fe54118baa20f440c840509b9503e4188891105e215c34e867d281b1b943a743178a8a0f82188c31701aa0c42a05c59301560772a04d40928162ca43318cd0a81719b432f8b20a813338c5938667199d5006a0083a0a80f46a43a7540586c24ffaa01c3610aaa1d1aa00d3350bed4ffe2ab8746a7fb12cc29884d8a75312cc9d453f98a624fae2d1928527d3175c9d8c84311214ea6298928509b2285640d888c941f155c2c685f093d316243a549db8b1213aa4e6c72b0e81114e262857883874ec40e1845293731c0430e41c3a7d2276c0e18a0f1372155c4f449b9a752285429781c3141e01fc041859d279a20b4415881b104a20f42ea85550a9e26e44e684b523de1c6c2008502a7d3070c50793e38b0e4c129e9c2ef07254efe041807d092a11524cec3610e8523161d991d888a74ea450a807f010601f49df89e9118a114c4dc858f0b0626749e989daa77f23142c4845313710fa6425885487bf0f7c00f83e8a77b03fc058539b80ae118c4fcc3ad07c123160e19305141d114e22989e9277a162c2c0858d105a26744ed88c510360f1c25a939b09b5114e03f808300fa14f44fc87fd277e276c4628585133a124c1e38453101a206c9cd84dc93f3020c03e882f101e27e44ed8585133a124c1e3845293f320b440d853d0386283c25a84d7077e0f2c4fc861d0df61cfa9e9c493279a20bc4078454a74b203c22b489d8b0612fc27641c3838622744fc51f3879a115a2b3c5a70acd2506259881909ad245625f84f08387250443b882b038627a49de87bc8387250443b88531056202c0e191f313724f8c48a899d077e18742fc93e8922b4f8c1df8083128221dc415807f0386202c8f989b90ffa276c29f887d108616149d28915276202ac9e953e38106250443b882b00fe070c40591f313721ff44ed853f10ea46a442988192752285404084d709621bac9fc899d27c616143888605087215dc9f5868ea7f71a643a753f9928221dc405808300fa115a8f9d3a9142a01fc041807d23e64f344ed858309e20efc1eb899d0926114a9fbc3d709e125069d48a150e2225044f493f58a861cea9f9c80b10794fc60aa93ef8e6e14b29f6c4bd09dd4fae34c85970e9d25069d48a150e22250439d53db90ae1a0a4c0c7010c3e187402e83af07c125060e1852f0a8214ec4dc89cd0b1223d625e84ec913b199c47a41c3a76222744ed81c313d204ac2c6874b0e1a26e42a093ea913b070c4f485810e96227403d807f00fa25041b6837506e62604462891503463abc1be837b013e0382876c2a706d5413634e8680940b181434744df8df21d2a0e1c4df137214fc09593db0256070c26f89b90a7e41349f589db010601f404085d50b2e43b443b880b1032214c26c86eb08aa1a0c4ce8a0527cf161421c8576a1db4ea450a84df137214fc91550db8c0e1872826d3eb13b64ea450a84b1098a13644e690399032168c504c83d0ba9137e09d93b083931cdc0aa85490a4d070e0e189b90392) (q (ReplayFast.packedGroup 6 0x18b47b283e52a2654ea4b3c06b00de3d7c0388f670ff218b44fb8a0c929b25942e5864700e201ac4a68fc902f63f924b2c5cb127e191c06d807100de01b4035852f0a8614f429b8ecd137a273c50685251efe25942e28737113a259c4a68fad04d623ea4a6c93f129a26daa08c4051fb13f7e2028fde936f54f43238335127e0344037806b02f63fbc7f98fb3095e12a4202862d088e3f6c22d8fed0ff22834a0889f707ae26daa9ec06b0c8e0cd47e7806f1f5224fc0138017080a18b47e384e70ab20f94356953ba82226daa9cc6030c3d27de32c866513ed54de01180170b1e164c09f50a18e021bec294488180fe22024a6c5430a7a26f409d894d06ea2332766c5430a7a14dc4e789bd0e6625924b6c0db01a201c48c9918f095e54642e3873312d9191e32390a1066a03440388413084e107c0bd8f3322fa54c48c746478826191a3fcc3a90902036c31295190b8e171427a855b0ff20fd2323c33501a201c48438ecd0952107ca8b90828c87191c37d8642aa6b163c47a50a180e24284a99c41320f542868508175066a034403895331e4245a48ba84070952545c8b0553380e20cd40688411083a459c78d915b2a63545c25450a180da01ac0c690a1127e01c42ac84e72a5f107c209915aaa5b459c203915ea1430cd4209904189ea0344038806d22ce428487984a901da54b4868811510d2476c3c2952f00ea00e401f904108d2456aa97c07100de0a3c894552d81a212a40388f1b2a4e01c478d8958866b01c4035840b066a54962128fc8a7ef06eca9250bba7ee42ec0da902ea7ef06ec0d7901ea5ef11b43a549a7897a163c9fb46ad8e66544a25dc7110e9d123e21c868e866b10942058493127e01c403583350a5e150c29e85d30a6e269c4e789bd1f26163c0b988f4866b1264249840b00d601c47f3952d00de3eb40368f79091e126c49f80db00c2009c7f2817b03023d9c7c9811103c64bdc27a85590b86171c2ad84bf0b061d34278952f0ede49c43ca879d066a200c3fb875d1fd21ab435786730bfe09bc97684bb0ed210bc0208fe11ea2118c21f552f80de01c40358fad05c61d747f452f780d601c40368f7903c604440378fad01b61f9c17182df1fd23eec3ae85c50ab60da497b8f84aa5b01ac0388ea1010601fc44b8fe11f0a15cca93552b815611daa8cc72d2a311fe63fc842eaa530ea4217544f83ce513aa93c0db004646d40d54f7f8e5e25927adc5830e953d0e7a08f5d1e7a06c47ad4f419e823d0c0da8f7e9e8306ec0d78f40aa4b025c98cd3190265274e89f8fc8933701c4035840b1f91262e038806b08163d9a4afc07100da01ac2058f78927f24fc4e980db1316153c2e1952512be266c47489a12a2619a44f149a191d219744f3499b8932124ca9389a111c2546432e899aaa4f1c249075525931624fc4e980db0a9e171aa91c7250e8154461008184a8e312cc917519786120e8289fc40d0832456a1aec72b06ba1d024e9c07100d6102c2128fe69317262c4e9893f00e201ac7cccff3081a464a4e9c421127d272e1288f989317257c39f497f8a7a14cc4e248e38a6e14f4472896511c525b606d807100da171c4b685c492cb01c403684bd0a51257e06d872912bd24fe4b28361127e259406e80db06be0e4c4bcc7250e7d259649f896500da01c4292806f22f245ac853913109f61d0c393872b12bb272c4ae826b11c925b6262852892cb036c3a1947112bf1c942e3495981a2483c254495392a644e4314913e92a718b43159196927f2564297807100de15542a7952306c21cf41af951112fe257c49f864712a61a644e989c50e3a547a4a9c72300e201bc323869912ca262c1b6895292cb547c4bc836d126d257e038806f12be25744b689650e36191c2ea8699280e20ea4bfc62512fd548e06d89590a9e171ca92852f0e821c9ca9383f313a6548c4e255279426548c4f3552580e245aaa91c70f2a4354743a9551f8e9e54764448890aa37161c0d181d6aa3301c403786b70c8d545e233874a9f1b01c40378413051e44d27c5cf8b051a3e329b0c0dd01a24d82872c28f052e4392a8ac2c5061d44962c3874a9ec33d841479074a223488426b4fa385160a1c88749598e4a1d042a785550e4a14bc06e80d100e201bc035836106be54444ac897f0c8e1adc25783151f620a5c892497f8cba279c4db89cb12ca12cc39185d5107a20fc40c882509ae10142814959aa2225fc49f826b12be2574a85895892ff0374068807100de01ac00b80250c8e544c35b8263095e0c541449111052e3e8a49fc97f06da24faa89c07100de543aa88c07100de23a447288e30966175441e883f103220948f7922f079623cc476950f8c061912a86c02504c54bb638f92ed245d542e259922f0baa208441d55098e6e0edaa83c2db04cd5416118950385c609caa80c59109d553fe3058696a9fb03543ae86caa9f7118ca7cc3ad087953de08981b5032953d691c827aa9e702b48da80b0a9e315740cc54ef80ca07ac3cd54ed81f6071405654eb87761c1aa74c57323c54bde0f38115035e4bdaa73c0f900f15396a708706a9c70db463154e18d0e537e1dd843ea78f12849e394cea9bb215c41754db80da01ac1148186a9b31adca6bc72d0ebd535625e94d38e6e1c1aa68c72b0e7d533e2c685f2a99b07c4a1846e78b3a533437586e70cfa) (ReplayFast.packedGroup 6 0x4ac4d089e30cd223a24d0c0d1095201c4035806d1ef223947f284f5134215642c783d7137213c24d0c73d134124de03580711f9201b47bc88e51fca06047c98027002e3f8c49b85d113ce1cf42aa908307ca2686a8989a093cf01ac0388fe31f9201b47bc88e51fca06047c989370ba227bc33888e8926f01c403584f501b63f9c49f83350b8e27bc33589ed0cb254644f348e589f214dc29d893f13dd0c5e038806b126e0c5c4728f771eca05ec7b34f6580d610147b24f7791ca0c5c038806b1eed420e038806b20ff3d647ea84171fc53d960bd8f649eef3da47e44f6f80e201bc39986449ed701b40358f7708023dea7acc40b282127562028f7693174a0403a48e5883e239204cc2bd013123962098317126e01c48ad817b2105191e2d588390f610c5e49b86471ede2754209806b004e005c1f084e701a201b47ac898b09fe3dac25483170aa2273c33888e493ab275449b817b20fe3dbc209806b131e545c7b5507f88163dba3b9c77309393dbe0388f6f20fe421c038806b084a3d9a83fc9d502f624da83dc07100da1c0437d852c9edf24dc7b6cf6d0bce3d727b6c0d10952119c7ae49d593aa3d764c7874a93ab263c49b864700e2009c00b84e307c2162c233858508c2549c7b68f5d20f6459c8b290d10aba05d44ea85d121e53db60358027002e138c1f0898f0b0a549c23084670b163f347b18fcb1f0615740ba89d50ba23e3a7aec027002e24dc27183e10b26119c011840d027e41f24b6c70512cb1bfc296493781a2009c00b8f5d126e25944b68f6d08ce0f842c484a89edb01c40358f6d1f9210748ad4f6d8822100c7e3496d92ca24dc7ae807100d641fc7e7916912da101c8b049659eba009c011801712ca162c2c6858907c23dbc09f8f6ca0831c5439d4f6f8046005c09f807100d63dbc7b3841d21053dbe20884031ec9259649b8f5d0c8e165c37480d100da01ac25484670b1e164c7b78f6d12ca061c1b091c89edb01c40358f6d2112101c8424f6f9eba24dc0689537095125964bf9041135524de323859700e23dbc4b2952d02e624daa96c1730be9525e21390aea84303bc14582db0f261f9c3bf800300e944fe3bf8074a11f103c20d8fd492cb01c44b2908f2112108c843508f88221034847496580e201ac4b28f669edf01c47b7913f082210348ba513fa2d2108c8b34ff1883e109c8be4f5d80e21d2c4c78f5d1f67104c799841d1e4924de49b8f7f882601c403591de926f259c2cb86e900e201b40358f931fca3fc47bc84f91389191e49b84130c8d253611a82668d5b0b7ca104647929a191c356893700e23ecc89f841d084645ec7bf9166a27f01c48b4918f08323dfc8be4fb38c8e1ab449b8fb300e2177489f8f330e9549be16f926ea27f109c49b4271850e09c2820c53b0a6626f27d9c071084e464a49bc6ad0c8e2534038806b126e3dbc7d98fe51fc610547bf8fd49f673dbc0358fb31fde10047bf8fda9f673dbc035840908063f647bfcf7f02e617da7bfc027002e13a47b8c58b07c13dbe038806b1f923f3c2048fcc932f3a9c3a549378c8e1ab449b899723863d76038806b1d4e3a842018e9e9d9b3d747f249b3850a541a4cbc6470d5a24dc8e1898f804e005c386870b07c925b6013801708ce13a41f0493780d601c47f3840f1fe51ab6356894d00d624dc0bd8fd0926f253432386ad00d6176c0bd8e9d0e951fe64cb898f079226ca356c647129a1ab42038419077e01c43fc85e112d91fe603889368d5b191c4a68071004e005c35685e10bb605ec2a987f9227e457a4dbd0f5081a43ca356c0710d5a25b60bd916a8d5b103435685e70aa625b40bd916292db009c00b87f98f7a0f92356c17b22ed191e323893f13de3b343fc896d0c8e2534356893f00d626dc0bd8f69880a3f1a4dbc9ef09ce26dc2ac46ad927e01c4013801702f654bc27385590d5a0f924fbc287222924de0bd952c8ff324dc4b68647127e27bc03589b10a8227dc3fc8f5d880a3f6a3fcc647127e27bc4d8854100d627dc7f9896d00e2009c00b83e123be111c03580d1095e116c7f6806f00d63ecc3fc862d13cd27de209896c936f19644db496d8c8e25344b68937091a24fc4f7807100d626c42a089f700e201ac0bd952492db191c49f89ef129a01c40358937136215044b6817b0ab205d48208fc892db24fc4f7896d1d9b19644f349378c8e253409d88bb06ea24da4fbcfe512cf1094213918e929b01c4035894d1ece259c212908692cf191c4a6806b00e23d9c84580db01a2109c84485e1127e27bc25786590cca279c4f195190d5a171a4a6c413129a259c49f854b8e52152c39f4967929a01ac0378f5f1ede191c4b389ef0c5a26de33289e70d5a278a4b3c06d00d6259c2a6818692cf178c2f289659eda10247b5494d80d63dbc0368f591ec6191c4a68f5d03023db420484fb1ed617944e2494d80d63dbc0368201030e25342f08964929b01ac7b7864701b624fc44d89c50b8e170c2ac83f3097e160c4f384f1129a25964c58f6a929b1d34036806b1eb2078c0378f5f01a2018425784a90d9a1adc22d84691ee23da479e82e301ce525a323c0db01a201ac2e583350c8e24fc4b2894d1ed63dbc7b684af0952111c4db85590b86163c25f84f108b60f5c4b38f68936f01ac7b6806f1ebe3dbc0388f67004e005c2a4850d080a)))) (q (q (ReplayFast.packedGroup 6 0x374068807107320da487592ab00de01c4874823505be039414d87db11271e0c147807487870c5c038849100de43a405c927f05b61dfc3eb83c3112640bc85d8369284e43aa449c3170172124403883c3035a01bc874927f0f0e1dc416d828b01de034400b80ad05620dc417d4791884a107c882846921f50f0e038806d212a044403790e924fe1dfc3c087a10f1603bc01d80610266134421291050f2243ec1e383c3012e3d9c81790eb2546438ca2a8083112e117c881479180e2009c00b83e1088e11a404b902e892302e4038806d092222ec3c8889303c61094856489381720c5c076803b00e201bc0368ed9226a42b48a9811124fe0a2c16d877f13161e9c2e5886911ca463c44a8ee48f233b643c888bb092202e418b807122ce0e64095806d00e242b408880ed007603740688027002e0c3ca05841f1f1a45ec03a83e10f02134498b47919176124405c8317025601c4036806b030e1e4476c90ad21ba064c0f1811101da00ec3db87b30f461efc098836d04111e4605c8317084a224c038806f226a1e4416f836922911e460368071215a01bc89a80ed0076005c0128ee5255e446c12e82b105960b14827879122913b960f1811101da00ec030877f0f021e143d387930f421f144348133041613d426885cb0b4224fc2ac48bb892202e418b80ed01a201c40378017035a06ec0d78ed9226a413c86e80ad056222ec93e82c722364524957823105be4afa45dc07100de44d48a988bb24fe1dfc3eb8369284a452276cc425017126f627183e091cf161423948bb80e20b6c16f836922810cd619a88ba917f0c5c095806d00d60612248c49103c601b403881e5216202e418b806b025622fc466c5e1030d22fe036807100de426c076803b01a212a4223841f051e42a403a84690f02404c3c58a12892302e418b80ed0076036c0688071004612442548447119a22fc3a585930b0a119c0d590bb083e01c4036904b215243649608a12917f04ac038806d0e161d244c78ed91e4a3ae40ee811103764fdc1e588be919b0344254807108d211ac3a5889b883e3c92248c0b9062e239c3e1889b09221e0c01d807100de01b4466909b1e0e04449369365226d2336076806b025601b495788cd26ca061a466c071002e00949bd8efa913702e418b80ed00761f0c3c18075025601b403593771136061c2ab8671119926c600b92f291cf172c05c80ed0416226e06d81ad004601c418b80b9092242ec0d58581037601c475c874a892306bc0d6807101b603440118017015e162c23484910356226c792874a9137034400b80af08be162c038841d11361bdc79985e10aed226e0688017236202ba248c0711dca1d2a05cc07100d60c5c7e488e701723f944de8f930922226c7f185e71361226e2e5806b00e201b47bc81e30222051493287c31d42036c06880f5041606b40dd81af1ea23e149ba874a892301ac038806d1ef20c5c7e488e7137a3e4c0f18111028a49943e187af0ee2476c3d48f711fc603d419a820b035a06ec2488f50866b174419a449181ea01ac038806d1ef2078c08881450f5e1dc48ed806f1f5a03440308017015a0ac48428fbb1eee0b1c24c84911f86226c16d80cca10b01ac038806d1ef2078c08881450f5249e40378fad05be50927b8c06b00e23e4c06884a9095e1b347b890850082011c7a884691fa94216223878b00d601c40368f79022201bc7d6806114263d442348fd508be3ddc7f08fbb074e3d9a7bbc0d1002e02b4158806f00e201ac7d68f77058e3e847e1828505b603cc17e4a138376284a7bbc0d1002e0b240564f71888e1e2c035807100da3de47c9811100de3eb409580dd00c2005c01281ad28163d947a8846908be3f547f08047074e3d9c04180151f7608c41578fa1269209927b3c081046a1d927b2c0411427039c04b49bd80e201ac05c81811fc902e6035807101b6034401380170172134429e84d50a823f541f089bd142626c42c5822d06c227ba509c06b00da14bc91949bd81721344013801700e201ac26a8fd507c2164c4d8c07100d63a843a540b980d601c409589b101723d4475080d1002e26f4057874b00e201ac235846d1fc610547ea49bd80d601c403680b91ea214bc095818700d601c47509256817301ac038806d1ef2044405c8f8503ce4c0c50640b9808201ac038806d1ef2044406e80db004606ac0d681330f3e1e8c3d3878d028a02e40f18369012a3e4c7dd82b1056a514c7e149b18a5e01c4036889d135614942cb85af127e23b64d885431379239e035807111da3f8c47384211fc9283602081b5026527b609989e78f461eda4dcc027002e16247b848e791ce154c47388ed00d601c475091b11371278e0dd93269373009c00b83e1210523b6473806b00e23a8418b812b26ca23b24d0c04101ce4fda476c8ed126f01ac036818691db01ac038806d1ef217942f68fe709f23f92473c9a1126e034425784a900d601c47e4806d1ef223947f284f511ce15644dc88fb0cca196447688f307ae532a4dcc07100d601bc7d686710cba0a345068fc30db2190a473c07100d60344257806d1ef223947f2806f1f5a3a8449f873d0aaa165c2cc85a31372544c473865d051a284c7e186d90ebd239e4ac88e6937301bc038806b1f5a009c00b802507ca098c7ea8fa10512185c47649a1926e0c5c03580711f92) (q (ReplayFast.packedGroup 6 0x3b969d1873a9db31c0c3224ea3a65a063a059c0ff016527be178868b0d89278e0ff875d0b8927562dd8452939f016409f49cb879a50ea4e4c37506ee2f123b2c765206242fa4e2c58909d926f6330899a93731cd44d9c6030c7d259e4b391de9363040c18a49ab86d60b148f349678826259a4cdc66f0cd62e5a49bc039126d265e07c937284c308e4130497f897e15e24b9c7070762257e307803492bb08fc8fa493781ca4aca476c5730b89224e44988ed1482094452848ed849a093c5354893944a28dc1298a2690df16343a5479183f60e4a248c23705050cd615382ce862f4aa40cc40b980ae02b2030c62f2a05005e05c8061002e104c036806b081e3df200bc06d00d6018444980b9002e104c0c08f72802f02e420982010922018405c831702560344036806b004e005c3c88f3f037623b4254886f1ef60f8419a84e303b923b618b806100da01ac3c88f3f0376080424880b90256225c19a8f7b11da119c4ea48ed80d601b4748874a912f164c0ee479180d6018403680b9112e01ac036879113a9124605c8413092201b403580611d224d92248c06d00c201ac248889792be3dea437c06d1ed6101c20690aa8f63163c27846e98dee1bcc29643c38e1646c2136c77d0e9d064e02089e2828708c44d9406181720c5c44986e90922064c44b840b03020444037806b00c2009c00b83c300fa01047b68feb1f623e5c24083a903c606ec0738143088e0f8426885530aaa04cc3d8879f0f4e1d84136886e8287010403e811103c6039c0a18a1287873db41e148bf8ab6170a1e1c06b1ea60f0c7ae4897802e064c01388bf0dd20f842718896917f064c230889682871e343c5926511da051406583ef0285225e7ae81928ff307740d5446b8ae606aa0c9c4910dd2224c0c08317022202e4068806f00d6018445f8937112e064c23581e30ff212a4223845f080a3eac7e08f4f05b603cc0dd8f650f1623b244cc52d0ab11fe60c0889708d604442e585e10aa625741d28047113222d43fc489983c601ac223845f113202f424389e31ead2266037806b00c222647d381431e9522660f1811100de01ac07989e31e8e22647ab495d83c601bc0358fab1f823f7416d80f309fe121c3f3446b80d610147c8419381721ba42488937112e22fc4498181062e0444037806b00c211ac7ca8faf1fae3f140f183a5008e03cc16d88ed0f6a3d9c7de83691f0e06bc0c9495983c603cc3f348e384ba1882235c0b90752120444986e9092224dc44b88bf03020c5c068846b11c6256425448e38bce154c471874a92b3111c202806f00d601847d58f9102863d3a471c06b0e163a7c23a87f888d71204088806f00d611ac2f093651d523a4c74b8e9b113307ac27f80f305b61f9a235c0d1095211ac471489792b2020c035889708d6117c751874a912f034403584a9112e154c9b28899078e3a7a4acc07d00d610147a748ed8f5223b43ca49378922420a497c58503551ec608887e70f2613d43cf87b091db0fc40a248bf89221ba444980b9062e22fc84148e5808223860dd88c381ce4c9245fc18101a201c4037806b117e238436c86431fbe238c2f389590952549c2c9846b1e8218a446148e380d622fc3a548e181a24d9425748bf880a3a7a45ac5e70f791e464c787908f6304cc2688558841302541b782088ecb06ec0d790228dd302e420980b91efe0c5c3b280b909f6224c09587b1117e1794a6d821d0dd225cc1b888b4917f0344037806b002e009425488bf12fe27144d585430b1e13b44e784f30dfa0d7c97583d7125e098c471895d1396272245fc07100da1494a9a8597127e23b429e854113dd1ec609589368ecb0c5c095806d00d6061c05c8f7f11260e6c03580b901a20c5c3d884a90eca265a3d8c11101b603440358023002e172c2f286e91fe607ac24384ff07821ec410e8839116a16ac2ad81ab1f1206d42ae8f551fda117c057489380d61244449899b1f9922ee230874a912702e4035889309223da2449c06b09223a74a8b88928287010403e811103c6284c073878d0f1249943b4879304da050a449c31702560344036806b095222fc2f6818a8f23034423484a913721d2a248c41301710f0e013801708da26f21e0c1eb09fe051205cc07101720f0ca978491017201c41e18f1b0782034421291670bda54c2248c31700da0f0c035812b03150f0e1e080b900e20f0c4498491084e4552248c8930f22263c1e08317017222ec03880d109224cfc4b348bb917604ac038896711ca26c421380ef01b60344038806f00c244dc8c682db24fe0e6c3bf87810f164d0c47091929363009c00b898b88b646dc474c89d07c12396213905091c307ac88048bb80e201b4a4b489383020f023c8c3c1017201c40c08ff087870f0c3c847db883e10948bd479180e21e440c0934112cd1e461cf874b0ecb036c068859324a912464b384691fe10f0e038898f11350f0605c831700e201bc24890f321d20f0c87783c10eca1e4416590e3050e034400b80af00e23bbc3a588e10b1a12a4474849322091e4603887908ecb01c406880170f2202c21e0c07100da4254088806f21d200ec0308027002e40bc03e80e50fb6224c3c68095012e0ac422389b121c64abc11887810eca1e841e0813321f6225626883e0912701c481780e500de43a401d88928fb701c4817803b2176) (ReplayFast.packedGroup 6 0x4e7464f5313a62632fc663865f19894c4e98995270cbe32cc3738cd2aa5f1ff40db84d8aa4f32ec3738ce6a62732e46728ccf26264fda98bccdf199a197c66e51f5a3ea0e449289527075a128405191caa3eb0dfc54591f52a560e341bf8429262e1d7c387872f06ea0db453b8a8d151e2a4c18d84b30bfa1bc441891a322054c5e8fa952b07220dfc14c84290eb24944a9383b907760eb405193170e9211dc08582d504960dd41b690ad152547d61bf91f506e229c4a96ca730cbe29aaa95c37f124d549e928802728615096a1291c8aa07180c85554e786ea2b92a6dc657196953561b08740a8231c64350874ea5e70d74979539d99361b9c649536b86ea2ba2703c5fd0d060dd442c9411159d38067008e06a5e709ec32150e982160c5255bd28103661c243a5858b08ca2ada855c7270c7d2ade55b9251003e0eb41dd936b05460a848f082990852187413182d5062a034c9798927273a43a2493d0ab124d511e1ba9446a92f0dd4a2bc36d153138063508e0095e32bc40968e06a88f0db4547542586ea0db454e4ab7a4a2009ca12830706fa4b22555caab156e1b9c559543d8d3a1a8c72f54298d3a1a8c70154278b3a168c6e95425a4a2009c150808b06fa0384112836107414dae384925107720eec9b5541190624fde25a94c4a78f135c28184010ba94df629e853319454bce2a792f2a67b00d4195932589921c1a979c7290e8614941a28392a40b12d43fe920509ad41a61aa8184a0a3169c70e41b3a5024bcc045842924a2009c1dd83ad20d20b1c18582c5258e4cf431093250e9211749be81b307220e2c8285073a0e63992828d0ab06da41420d9d2510062007c09f83ad004e0a642148391071653340d9539d86da4e749d185fd0d060dd442c8a8f151a20c48d153a386ea2a4a9bed25107720eec9b5836527461c1a9b5c725262d4c9692883ad07760b1431082c7267a022c18583b925e60a848f093050e964d2c9be936b21c541a69409251075a0eec30e82a32502494400f826320d14c5e1b28706a0e71674729506988524a049799251004e0eb4018801f027e4c5c16a845f08ca022c15080a301c24f1c8345051a0e60c6c1ba8a768367249c0d993f706e2299c5398a7514ba298c82884b5234e480ca625073a2062a2c1ba8a8f15362a7454984b50e2217f48ff94c4836731b452f8c6f18f64c942ce81b3036e41ca9e3d4cd0be541a616a80a3299a0a641c8838b06c641a487193f728220dc49e38a72a82332cc669941114d541a68348a8aa823081c2ce90f8a0d342ac1b6910320a241a42fe868306ea215454d93c514ed41a6549812d20d14fde1b88a68a62f4c5c982537d86da4df29eeca7327b729ac9e3c667144d4e8e39392cf0db54e761ba8a90a6fb0dd454d93758cca2a4a9b9c82910754dae379852d0ab20dc45348a6b14c614f41e58f2aa6870d8c0c2533f803e098a992d32518d14cf624f9388a64b31b463887fd262717f49ed882ea5e70a84045830924a2009c1d692f326264c5e22e86e2a62711dc981c4a3266d4bce04580a3266d4bc617793c728614b0629f84dc9d473a8c0c652bf860e0b528a4d1490d09381634d8e04a5674f9439d46858bfe1a8c34252ab8e22221a954c12d27f94a8e1e591eea5030da42c2926da78215e23bec77d25094956538837118ed48ce826869d241b215c4478750a3bb330c5378c9919c24774654506fa0de469a8facc7118f2197c63b51df98de297c63591dda75206f49fc51c994ea0dc463d518d87b6461e12d8620a2a72bdc0968e0ca293216c42a51418d42512288dc1ed01c1440e1ba836d152143fe534837118dd43f61ba8ab0a1f70b9418a50f3a7c2206442984d70dd61a0a834d07d20d2174484050ef98e243ae1b88a6a951743ac1ba836d151543ae531837118d143a6874837114d6198453850e998ee1984638492794de0dc463a48ad915a249a871cc710cca31e286cc2f10db942fe6708cdd19aa32a424c920ca16307b411650ad8bfa1a0c42a884b07961862842c6650cc22bda56cc37515b13bd684285cd0ba63bd2456c37506da22b2855c36d06ea2a5a854c2f10d8d424600b80e0a0a314bc82885cd0ba643fc26a9072a0a341448c385cf21f9421e29f85311959421677985d11e71420e3338b14a0df4e8c341505189aa42442e7906e924f229c1b88926a097039c9b5419381ce064a818c0ed041540be14691dc9e0f041c7834a0d8226283204cc04301313d662098f589fe3104c7f846e78d3a1b9a811c1e929e1404e38694d4941f08745074ff381d64c4a7f2c2e9288d3f7e0f994569fbb0454a144fd780824df22b3c4b90acd3d5e2c18f569e7f090479f48ed83f223b2235c1f908d5284e0208a129f93164ca954fc586c252da7dec1ff25e13e9e2c3943c9f2b07cc99e486381ca218a7c8c04b29cd3e1e1b094688ae307e42b84f779eee3e1a7c6c441087e12fc1d684f09f13110421f83b927b93e1e0588f7f803e10fa7bec1a31ef715e47bcc70506d53dde06a82af006610fa7b9c2f101c13dc6285938c9edb04ec2784f6b892e1752483c36d06e6241a7b2c3751ec93da611485f09ecf0dd44644f6586e6228a7aec223299d3d5e0d1897e9eab08dc13d491d86e624727a9d39d23453d3e17382809e8300bc00d82629e7f0cfc13f4f07873e08b2777c23704fd))) (q (ReplayFast.packedGroup 6 0x14d4abc8abc8d031cec43b88532ade1a02879c71121fa1a12447d0ef06120a6421490f323ba326464f939510ae223c1bc92f32adf1a6436e52f3a92e31528eecf7b2aaa5524ab78a6f19c2321cabb8cdf260a16048ee52b78e4e4adc97951dd9f0e4772abbc3cd0e22193466a95770a5e14d46549579898a2b6aabbc42927c2559e40588192acd55be184829908524e5442a885910962044ab79575879a272c22b824b011a0b52ab7c42905324e5442b888f05460a84aaa8c8d0cca322cab79577190943ce2148f7b21de0a8c15095551906325466990f319a255d466595778e4e4bcc1ae92b7a9c209ec95b5575999a0a6435186852893215c4479448a1e7334c666829908521c442a083c721e5472696786dca1df3decaa491c929b25394877836d06ea2a4c54a864d153555ce3268d8aa1df2a1487795718c9a3f72ab6c64d19a953963848725260a1d7c1b2856d29c94726aa48a8b23920a647bd95490852249c1b6837515262a249ca88551096272c1288a2aa44f168c91355699cb214c471351c985323decaaa954908522a2cab493050ada4724394854f0a45472649391c921de4e5442a88571036223cab6852f25d63f74ab7c6a3289155b6ab6837118ce55ac635556d94c22994ab5c3cd23d955a6aa48a8521c60dc49ed556789ba070422b55658646507aaadcccd0cce2c92aaac3b3087d55262c3926d834649b27bdc58503663df4054c0a91ef6552423095549ef706cc054955b2a5a022caa4846508ba0b4416983031e823decab181f724a247a499f556383564cea7bdc3911ef5558637f836a92cb07dc0fd896506d5557e25a84b31c295526aa481b303ee5572aa4c1b32a92557626f836aaa9302a4aa44e1f8a6a387aaadc30905a211943a592510df200c4a86c36b282f07dc0d540a98b0a1ef40544f7ba58e5434a0b40a9811606cc2c28f7b0152069c45692c7282e0b4422f950d85ee1b7a054c58501161d2c18494190dee0b3c16885790152069c1bd950d01c1505e963941701c1556622e874aaaaf01fc03e81c328ce18bc80b48b98ffa22e2aaad25107761872aa9c0d32a9155463978706aa9f19c432c8b90aa9b169c2af554b95662a1296bc08b09d613b41d692d6aa9306ac0189250a8af168c70a43e987d250ea940c82b141106ce0d9928128ad551e1b68d6aaa8b0db46b84ee58a7e3b926c3c36d1b0d550e72a86631705550618d8330aa7f0db46cb553d86fe54ee1b68d94aa6f0db46a6552f893e17ba912c4b524493b967728682aa5b009c928552b8256502a6b7c36d1add549e2c99304a92f1c743a85457854202ac2c9808b24a2009c1d68fc906d20764084820f841e03829eac49f0db54e763338b1ca62f02ac2c9808b24a2009c1d68fc9094603840cd81f103b14c4e10c81d8a44b1cec43b8819105613643fe812b0322076a901c5930f7947d625a859327ee20b4415881b107a4f528d9d3f70b3a45264188af991221d3a56dc7330a452ade2ff871922912ac640f884e95571cb43244a8f877639420dbc2470472187a0d9d281085206cc55b81b70e162a3c56d91b115f20dd45558ab095f332449ce8c9895b72be456d50fd90aa15049cc49b38e6626ca57cc70b0cd62be27eeca6d06e231ca57ccaf906ea2bcc91291b115b92be666f95272362331a56dc70b21fa3f741ba8af9159e1c442a09399105a4fdc8d88ada9fbb46c47ee50fd9c0e338a856c7010df6148a7eecce5198a32e479dc53f0b3a4fdc25a882d1056206c41e84d71d0b105c2ea4ad983ea047c0d54a8f8e1610a41bf91b115b20dd41b6910315162a6c7428a8e9d0f17fc8ff4e858a7e0e3453b831b0e2e0cec39d887710561ff48d18fdc9ca30eb430e4e338dde136256cd52b06fe2a14545870b23620dfc15182a123c20a6421492551c66299c534853f15b21cbc3988a6514ba468c90191a695b3478414c84291ca20e3452e91a710ee214ca61868315b229b2728c70b053210a434c89ef0d0249443018855077221e438391a706462972719c37118de31b429f8ae529861a043418c730d322b662fc8ad895cb12d442a8859103620c4a974ad98e5a19241c6827a836f2adc0d982a12502478421491f50d8e06da559c37506da2a6a542ca7306e231e2443d49724a906de14c8ad90b1646cc3a586f3036e221c5428ab306ea2ad432f8aae95672acc1ba85412a7a41343888ee495671bcc1ba8ad115ce2bec25a904d0d3a215479d881b0b4e2b0c291852f09b20cbc8564a859c0e2a141ba8ab2950b0a641ba8af928ae2b9456787110bfa12d4341885510b60c6c1bc8a849c0f0dd457b4887a1fa46cca9b888695e30dd457948879d0e39445788e850e2212d4443852f0a6a148c71941b795b24c5c0db8c9b193a197c64a41b7a3664c4ca9691b3036e381c826869d0e224832703c65f19a506de65d8ce7096a413442a8859103620c43fe855f036e169c26c8e0719594c4e65c8ce514e2333c25a85fd0d06215442c881b10621ff42af81b70b4e13646558e078a5e148a56cd31315b2381c1ba8aab95562ab2703ce0706ea2b7456a865f15b5381e7038375244a54ec373953d8cbe2ba2a9dc65f1591489656886e715f5381e1ba8af91c0e2b9256cd0fd15b24894a9bc37515e6197c57152259d0e39445788e8527ee12d429f9224a6274c5c9898c91273b) (q (ReplayFast.packedGroup 6 0x41bc2b6858509a649b42c2808b06e62284522874b0dee15e40d391fb06f64ae4371531386e62f9252fc36d114d29061b78c74914f41bc2b684d32626161493694eb0b0a022c52088a714be1d2c37b8579034e47ec371845b08be0f2c75b82bf1e2153aeaa48a6aa627134c332836f17794bce979867c8143028498953db8e6e0554293506f89a615b41ba906ea3bb127c2f9506fa3ba1614a588a5186ee41ba408c7250ebd15b6269856d10224f6c1bf91df14a153261b98a44a7b7477c1bf92b594820dbc52f50f388ae532430c481189a615b41ba837f153515b64088f7d09a615b487990639492298a521cc0b06e632624d9c48d0d321b7a2b6c8111efa134c879856d20c6134c4d98a4294c30dcc52c4a5186e60db45224a4389a620447be90f30ada555495a856d2aaa0dcc5214a478d32525a521ca4714a2296452d836d260a29142b7837914c20dac521888b0e061c743a886990d4642ac52952b586e63df45238a5114b61c443268a5314c221dc39d852f0a6a55e45254a61909229822b6ca4113664f6c53987092aaa0dbc9828a5f0ada15bc1bc836b0dfe1c0c1bd8741073253d495a86dc9efb161c7be50f389a643cc87ec37521f953961dc94eaa1e70dd487954df8a6a14fc70d50f389a626cc87948e38066007c471524d8bfe1a8c33e50f390225554269842921e6537c2b7836b0e060c8c8ee85fd06ee27245e38baf0e3a493434c86a321562efaa6fd0f309a652c698289c8a727042c18750f389a643ca926d24d0ea14bce34c86daa3bb0ddc5de4a9b86e22a6a408c4d3102247749c992f2a7bb0dcc6055393aa9229261b98a48a6eb0db45eec37317b94bce53191df8b0e3e228eec37509a62044560c3771769204626989b3053210a45609549228a55244088f7f272a21541b9884b148e298644989ca902329845208a6b079a4e54160c85510b2212c40889cb0582115a8a2ca6f20c70dcc52a4f7f86e62942560c4d3158226cc7bf8299035a04fc8a2837521fa10a41bb89c9177a2ecc9829395079a16042b7885510b22eec40d881108ae11440dc81c120c6173426e514586ea43ca87ec377178143ce1bb8bbd20df199c57e4f7b86e62fa2551c36f17812a7e2c0930495370ddc5d849b39efe10fc01988e387760eb4471467780aa02ba269c08b1ef6552426991450cee4c142b7836b0e060ca44d9843f004e4b1c07091df05a126ce069843f003e0eb405782d312cb187413146778cee3decaa484d325e62a2a33bd5490cee0dfc4938f7b09a655248a28677072226cc1bf838d29b210a44b28a9f1536297c5488a9514ee14fc2ff871306361cec43b885310da19f425986990fb22a3254fcf7b09a655248a28677072226cc4b2837f071a022c1b1843f004e0eb496380e105a203fc1b68a69296229824d9c08b0b0210fc01380e1258e12949c982d092cb19dc269837f071a53647bd9549228a0dc4140843f075a0dd41b18c6718e6314458a826b078e449a33bc6771ef6552426992f312ca26cc54d8a91111e1c2c9ba49b3a3ba223c385836d27b925967bd954909a64bcc1b88965111e1c2c1ba90e292cb0dc433b8f7b2a92134c97990fc8cef3decaa484d325e6249c2698f7b2a924bcc2e5906f228a43ccaaa8aa313662a7454d8a5f0e2214fc39d887523522a7c53b8363063619dc54689650725451606a8303087e0b4400f80ae8cef46a438884b30b461db425d867722894bce18492b7859e0b4402a80af23bf03fc37150f38e0a15d41b54a9f95361c44191836b0aea4a143a88a8d0d462a7c54a49b393660db453949b38a7e0db453a87110e7621d48d490f314ba525c94286990d4629944d98a6ca1e70c8c1b58575250a1d4453286a3153e29b2551c4d320de3decaaa954906e243cc1ba853f085231ec6338b15154631448d388772ace0efca6591de95470c8c1b585751546477e32d8fdca3bb2a44881c36d14d143f61ba8c6ea0df5524837954aa1e70dd463c506faa922b8e8378ae327b543be07f80aea0df0dc41ba908318e13b9634c921295c70db49ba4aa3a3be2a7e39a81550a59134e7bd954909a61c2c4478a9f29ca0dfc54589272a9653641c6829908523b945518a5d14d22b8c5364ee586ea0e34a6c829908520dc47ee8c6f18a22b8e2ff853f20dd2a7e2698f7b153d2b6e64e837515692a7e54f91c9058a537c30f4ac1806210fa551caa3154b0db454a4aa38bfe1c4c7729102953f180c30e8a79875a10fa447c5810e951a0626681a90af1134e15182a11ef643bc184837f14f2134c34090ef06fe223caa483750cca2ad2269d0ef06fe0c2415182a11ef6134c53cc37921e64722269c68121de0dfc447830905323decaaa9549085229e454f83cd15462bcc57a87110c9a2bac552873b10ee206426e832f09a52a9629785352af22b02269c73b10ee212440c84d309ad2a8e877837f06ea223a54fc375154929e69ca837510aa216442588112aea21e42fe8aa715521c443268aa306f229e418d885b0e7612c4259852f15b62a7a340d0ef06fe223caa4868106ea2b8a340d0ef06fe223caa4868106ea2aba340d0ef06fe223c15182a105323decaa484290d020de4879837515d22a0c570831b156e12cc7c38abca1e7555495b4681a1de0dfc447830905323decaaa954908520dd45738ae90e2243cc57086810a5e) (ReplayFast.packedGroup 6 0x55b62d3859d1c4522864508bbe94eb2f1c1bb8a74aaa7334c9268cca9edb16447b646498e021bf432454ed86d60bbc1575449a89253b4220553f89261752a9dc37317cd54b61298b04a9db4d7c054464984ee19228bdc4210836103c8bd4e1b8b4e386aa64c53b1c35512626980a8939327245394a6186ea29829eec24f16554cde1b98a529b971c443898dcaa62f1ccc3834f5b849a2e1a269c70d1eb506ce2c184bf00ba016427840a9815206cc64c931727b906ceacb81b309a654b40459449260a117494f9336a893565c0d98709236a02a4545524d8d46512492654a98e120c8c3958706a607324464f8c932952325a0d9c1b32b2e134ca96808b06f64c0c99bc6e3061a4cda978c37b266d47d61b98c0c9aaf0dcc60141b38152134c6ab91f51aaa06cc05494d91a9e19346a64d578152134c21492f129da47d46a48d571a96167422094c9015a353aa64c6030c3a0f4c92854a98b3a02b28fac36d23e94bc605491f525e20db46aa80a90cce2d0a978c0a92a6e47d27a9c5391ea547d626991f501523274542c665192902b6926924b2b2502a626980a9036602b4054837f09a62a143848441236a249a95ac36d148329045e05235863652b2542c0ad015253641bf8a851b2a55cc6c14a8581525364056836d199a55b466f41b3aafa06cc22040ad89a62a14a5880a92b2e162c0d980ac909f52a4427522589663862542ca8509a647d6acb91f52af92a16054959703660dfc5428709236a2a6e91a8a9aa28b094c1288afe95372a6c95a4a85950a134c054959703660dfca969251075a451435d9225246b0db41ba94c89eff0dd47bf5225a36a1be41c89439094648d28a2d25100664892542c0a906fe134c0549597228a5364a96808b24a20eb497886bb072203842518a85246b164c91a4a85aae22a12978c4d324a200cc054959703664896a96808b0ebe0e3c1c886ff0de6038415791b52aa60daa0d9c4d32a5a022c0d98391258d45161c694d9085232fc6688cb31996317429f85ff0e263d4c652872f0ebe1a648d3887710a619f27aec1cd05a535be1ba8a5298730dcc1ba8a5495cb0db45ed4acd86e62ff242cc37318710eee639836f177d02a626983bb01521c2442c8acd228a46d42204acd89a602a4384959881532b9426980a929624bc2054c4d310b20eec57294b12a7e2b3426994b10152337c5798f5d2a7502a626994b108521c44220858b015202ac2f7852f24492b3665b8acd1eba35baa9fcce115ea3d74a9f4ae58776134c98b8ae4ab3f335432d8b2495cb10a4ad095a315ca569cacf8e64ab4f569438893f70b3a14fc418882b112220f4772c74f1dca1752572cae52b4556961b98c32ab47309c1b98cb6ab4333841b98c4aab3f3cecacec37318912b9666f8f3b19850eee57284d308820eec22e930487771c248f086db253e1b2c928872700660ee41dd95652b3709ec32246858d461c64342888b0ea156663a584410b2602a2a76c70b0e96162c22052f18882162c0564bed86da2fb2572d31715ca134cacb858b093e02b62f9952d011649449c4801f01f653cca7680ad0df20dac10892f0ab2f134c22053fb843a533a871c05d07c92b9626990e327f655f2526c37314991a162ff84b51056214c43687fd15ca1a12acac8912b255626ac48c6eab271a8c38c874ea7f7438c26991f508860eeca6351f5a40602a287ed399101a1142871c85909a610a498b90e321fa47d49fd95932b2a12d4acb837314a1565e2fe883106e60de45eb831b0e3a1bc2acac3731855564e1b98c3ea7f710a433293faa7c30c6c43693e0ab1f0dcc61053fba73a3cec1b98c2ea73b0dcc61151f5a1fa10a48fa8cbb198e4fdc2ce883106f222449118c64a3eb10a422091f5273a3cec97951f58e2210a45358cb3197e4fdc2ce91f51062117c44893fb0db543f687e958f2b230dcc627558f8cca0dcc62050fd99a643f4673558586fa50c2871d31709a6438a5f6c37317d9438e214958521c656341b6837317c63cec5f6558d86da0dcc5f050e3ab0e438cac48f3b2b170dbc5e2558986de2eeaac3cc6d06de2ee2ac2d4c117df0db41b98beea9832f1c1b78c7a836702a40d994c0a62f134c22084d3015206cca608303262d560e1b68d7eaaff32fc979c667163d43f63338b2a90b34bcc42c90fca963127c22052f3835a134c054844095cb0a64ac1485986ea2162528cc2b27ee30d242cc1ad09a610a4528844101522b942fe837729622f1c22e885925e555ee37986f50c7d2b962698a51088206b4054837729622ef422e84610db6532c9534a51835a134c22080a914a255fa42cc3771772216457288310a5e55eca97c58b2a5d560e0c8958186320daaabfc1ad09a611040548377177a55f64719250aaf72ee49fb8bbaaaf313fc8074a63976a0ddc531557785324e52abac25116210b061e682c0a9d7007494653c786de319a831c72729a92b062d1874e91430ddc536456d86ee29aa269cac1114215b42c284d324da418a922c6230c3e0f6c9224ac186ea134c4508ac0a53f4a7c37152a7a54e1b8a413c843104e207c38d84b30b464f1a837c70323cd22862b685850f7a22822bac5750e0d2286450906f0ada134c2c2926d29d5559e5f6954986e631e2a75c58529d60dcc9828a58a9d74c145394a5f98920dcc66f48a786da29aa450ca5f114e))))) (q (q (q (ReplayFast.packedGroup 6 0x52e419d93b78b0e068ca9193b712f10cee62994b924061a14ad8833b12f1530602b81da867714bc1b9836d26ea3dec5f0833b17b552e662993e30d0a314cad8837306da2fbc9ba8f7b17c21674a938bdb085a4fdc056882d17ce206c97594cb0a5e0efc948547bac0653b48f3801d00660f843104de180ba2604ade825c9b634a546d896191bc151e602e923fa47e0f829e9d3d306d5518e41895948d0b1a141bf95a2a76f06049db46858d0a30c2837d4b9111530c6b01906f0c3e017497c4c218d36398a342cc532b62068cad192032b4a581c1b98bf7186e3084216868520c630c29e2c1a30b0e3e267c4857aa7331a7438e874ea583161c3de50fd8256075a6abc3c723dd316621f857c98a756c404892030346580c2c394c7130215f23d2c19112311de63d281308d4f0bd413d44b78c061882215c2992b0102469018d572b6257e4a6087790122322c64e8cbb19be0cee25a96228123355c90195b129821de4afc90fd18a631645dc8cb706de31b4048837f1979024663f8493078e24cca3d84d723de1bac37784b7258210ac38b873b10ee21f44058853108611642ea80910576169433f86a70fce0cea960c3c708a24f144064c5398a612d41e39613252210b440f947918c1282625a83c70926584c948842d1032518c5044c5398a651ec94883bf2996196464250fd9aae480cad894c10ef257e463e8c9119322ed4249842d21fa1bac96088771016214c22a82bb0d0543f664c842d176a43f464f836f06fe31a2960d1a718a943f62ce928129891de6afc8c8118b6331c64987791961355ea609203035a355c87e939906e64b046158c4917fe589625a842d2c3b14f4b09c3c709265872960c36d06e614fcb098bf5179e1c5c1e384930e7621dc43e880b1032210c22c92c10baa176402081e51185584e29f836d06e6584c3bc84b517a6588e1e38493085a587626b84512c37203c40e561386fe2f6a9ccc373186a2fdc5e88c210a821de61e387170ef143f66ab95b106fe4dd26abd5b1035a355cb0d837321fa30ac6248bff2c3a313a87ec36d06e614fc87e8bcf17ea30b438b83c709261cec43b887d101620644218459258217542ec80410b4a230a87ec53f06e64e64b098bd918961c5c1e38493085a43f2b09c53f0e221674b095399896a14fc1b98bcb18022ff418d87171e7616749cc873b111a21dc3a7867510d9588633a874eac3756c46ab8373186a2fdc61b8c210e2258562a083c70ef31de49484d57ac0e355c1b98c0f17e23034388859d0a86584e24991f1a3e21ceaa60c38d2b62584cafc832324065854b0d94c11916339c65d8cdf2c3b10b41e3849327ee4ece9d98450a98353041bc9586a98358744168379298229049e3961f885a4fdab0ec87910364a441df873b0e221c4ca658cdaac370de4ac45615ab6231f464f8c911932324c216859d092658549b95613ac260de45f640fb83ae076c07d80b0ac2b0644b0a5619896a46bab0bc01d00660f82b09c379071a584ab0ad60323ce187aa0ec70b0c065072b09d2032c262fbc1b9836d2b463dec5ed8be1085a3ceaa3bc4b528ed582e32c960aac2756c49ba56118b763e9ab07cbed18f158365f68c9cac1719c45b45609a6ea57fa8fad1f5193937de2a18df6ac0f0dcc60256058a7a3472b01c7030c1253b2b00c5431a9557fe5da836f18d157f666c865d165157ee72084b51be957e6afc8cc70a7a3272afcc5430a82324aafbc54119f157d67c88184abdf4a149118d0cabdb57bc29e85432bd90926012824905520382af7d5f50a8257baafacdd50a7637d2af9d1d70c8557c6043802b29d957be2998e22abdb14dc6ef4d298e221c5c3898d28abd715544bc546399c2167465b521f8b2204ec90f946303b557a60ff85c2abcf4a542cc9280abcb0dbc5d753c7a78e2ecaaf1c7170e2a315a9b9c5d526e6158aaf0cbb706de31aaaefd5dd197a166465755dd8b461674650507b81b6171483d55ab885a56aaaedcb1506de2bf2aeccbc306de31daaebd4ed03ae076c00e821f0161575607e8312aba719ac3388b26aba319ac66e55cf8cd63312ae6c4bd2aa1572e615929518395726194832b00694d6e043935a99d31cec38b871519d1571e21695b6ab8b494423a55c385ca0abaae0c1f90b8556fe0999253041556f638583290c121c1a373c42d0dcd56ee1b98c34ab730d843a34f7d8b223df2adbc5992502468a9f9c45127e61752adac5a31ab141be30e906f0c4556ce8eb8644ab6316443de55af87ae1872ad6c36d17d51b9692692850dca38b2ad5c4b90b4e503c2af55a9847a0972ad1c37306da2f8aac2c1910ac9553625c954c9efb1554ad146e58d3a19f437287508887569c2214c398142038252ac12b123308040eb44439232110c1dc93df0881246652a95a506e63dec48c8c3903463df48fb958498730dcc2c9842918724c1462451df8e4e164c0d18f7d0af2257485487010c81110e8ef8442a44f168c2ea4c478a62489a61cc3731816309c79d8c4a94ab30e4623959d06ea0dcc982859114a9569e1bf8f7a988f5124ad38c469a5b1c4438b8d2c988f0dcc61d865f188d569e9af88e308853dee1b68f7aab4704ec2794c399eae30e2612c3731849515e2ce9456ab33094c1288b06ab2f0b9c36e4c79ab1631e2abec7350c1e1c1aab9c25304a22c3aab8c37515dd) (q (ReplayFast.packedGroup 6 0x29c44b4c1bab465622222c08b0889306601280e097ab0284ad18bd4981750f46108e6897fb0db46a54bd5814256225e9c2512a5927be2c889ee88a30c6c391885a84ab06440eb40a181423e1c050837908a2024412a88c31a0a4f8ca2b8bc704361d4c445881910562f4c1b98c3b182a468c216952717f12f4e6528ccd252a468c0c8842d1906164c0eb812b02764ff464a4bc7a73a32ca461cc4106e6334a12ac0a106f2114404893e30b82492ca938bc70b3a09541b0821b1a12222c40c882b17aa0dcc5fe8c1917a61c6c25c831b10da17ec62187271f8a1d0c605852f11852f566548c871836164464c853111870f34948425586f22f1c2ce8395035a0d8410d83a106fa2f541b98c1f04a2095419790f9210204e499690a703c64a6c4618fd12092040c0584c1f86c216749ba4bd58b3a0de46ff8753111620ac4298bd5183e2edca538bb2983f093c15b8b17085a4e525eac59d06c22f54a24825f0e824474393842d190a194458b4bd9a7d21d4a5e3d5a10bfa2f1c1b98c1f18022f6425c842d18f70c6c39191ff23452f1e2fe8caf178e323421691a3105a20bc42588570d060adca1d89cb077e3df464f4c1b99524a540c8921d18f52f562ce85fd06f23a141b9866118362f54685871b09720c6ca374e8586c216741bc8dff0ea6222c4488849108650ec3a3852f1d0927be7e286fd13dd4dd612f9118a5074a0c1b993dca50755d45e34d09a50a488c6844d0ba50a488c685524ba7c6487c1b986691609487e3348b1ca07314c4ab54c7b9952326452ad3f914aa4ea25f7c15d24961d52504d40d0cfd0286a93845101424a0c9ba8bef2b2a0db41b78c7b148216742168a09015a151c9758bbe97df1144a93928301424dd45f7945d2072487aa2ed47b0b3a31d42168a09015a151c97583baa6eb5174ac68c7b06da4dd2ac6d59528b9554e1af8740a8bb2fbc2ce947b28ba2f7c5f4842d015a468c5f3882b25d620f4297953ea8bb0dcc9baca412bc210b48d1883111224a12941c0a12b1948361b695d8a3bf0dbc61450bfac0631da63dc36f25052fbe5f78c7a9a0b1c6c38e8d049bff1c6c38e8c5693df04ec2aa84ec8dcb1674ada45bda41a05762fe867e8143114438481a30b0e0284b1387291f4e13142de857d0886555421f8323003e0e4c07d80d50162153c0ec815d0a5102862c381a30e12028439494751f4e13142cb938f127e10d422196232b91110ea2e94ec814311446f081a308a2584c38294ed097e161c050836b0532009425880910af610a405491df13de12bca6681d70256110c85f86e50a7a37fa85fc587034615ec0958429272a215440d90bf0a7a136285fd3752c411b96aa98dff09b2207440b885723521b945f74dff9bfe49346fc4443a5d2110c85f56279bc24f127c4c1a31f11588e09c80a703b5588664f8c99249a325ab09cde127bd1146a938450ac0f0f2c948560386e62faa61cc5932be253b41b5802505de0e4461c55ffa9ca4942ad2d4dd0cf9561e03880e0a7e700cc267445186fe1142989d4b9287d114622892b581224852228d5a5256a11449f9959506da0f24249836f2b0e2ed40d185872c2212fc7ab93132bc14fce9f9937506e616445f08bdb0346584425f8f5709260f245ef93138afa165c98953f398d231b46338591097e3d5c0d1961109260f242be859718d64c4e214853727e51146989959509260f242168451101220a41b791a306da2edc5da95dd8a8e25e2989d313243f4dd41b992191efa487c5ed8bdf0322124c29b95e6a76f10b422853138e124d646345215a42a4c4c63852b5abba4ad41b693b72b0d577695a95dd06e64edc5f055dda76e31b295ad0392b2a589495a5039a0723dec63a5039a07258941b98bdaaaef10b41e69291240a20740c888572aee0daaac6d58d2b0d56967bd8a40a42b0dbc90a559586da4f1aa3dcbdb06e6319aa31c829108d4e961db83fea73f308c1b78d6aa6fb17142935303a74a20ba940c2f529e9488630e91ab80ba097281cd62518cd3b969de938503b1024696080909bc307fc2e34ca1989e4ea460e4c91a3561cea048d20301211fd638a939e86770efc3fa4091ab62024419d8c9106fe5622648c37f148257fcac39625278d31fe34c85971021314e41e888b1dc91a16940855e81231a140484bcf898e1c1a342d527179e1a1419d93c6979f1a1419d95b1179d30c629e903923dd30466ac836f18212f3eac4958714132824aff4685867656c490186851902324c65883c7179e14bca44937c979f330c2169205032230c2342c685191a31fc2ce8c8718fa30c46f08191190a518ca3b46858d0a282464c842d1bc24c0a504c53d14111a1665e8c91078e124c29e8f871942577491091ee867756c4629833b24061a140d1947b159b1bfca6a468598a60cec5fa8acd2b621a141b98bcf184e302c6258c2d8b3a303e1e384930a7a300e9109290979f2b34ad88c530676480c3428373179e303c601859d085a02b46f08c08979f58941b9835d179e30b438e831b2b2a3e1c60855958a7a0f1c25988270b4652acb0988912c4152e6416881b25213b9638d85a31dc92b36ad88c5306761a145668bf586c2548a566d20317ea2b32743c5a328212fd69018c31032237841ae837317e22f2c6008bf528ee12d438e831b1d0e2fea6f0c72729963784a9c433b98a6) (ReplayFast.packedGroup 6 0x1c1405082b715fe28241bf859114a22f1c46189010e22515c39d84b910ee21d4415885310da46a433a91a294130adc04884430e0a0cec57f80a106fe230ca2b8a43178e0c641e7890109661df6388873b1e7621dc43a885310da46a433ac67b0cea2822221c77d243202443be833b0886028415b8bd70a7224025ebcbc712021c541bf85992566230a480c90118291df619d877d04920c7c05082b70122230c5518bc714ab167448f477d856e02443be80a1063e290c4619457123d1df604882b70142290c18f81a30b0e230c3888a5506e61df460a4a55992a29546524aa38a7e0f3a521d4df0feb14e46eb433b856e4ad2050c091056e028419d42b78fea290c15b8aa28feb1fd4521c0a1056e30e23fad2f3056f1fd438282b70b22290c528c52f2785290e3fa8bd7056e290c5f48a510646301c6968c26980f2f5cad38a4297d3290c5eb80a12b39290e5eb80a117d2337a15bcbd7056e301c29f8a42980f1fd419182b717ae0c7c6968c071842309e1b98c27189616749594c218fea2f5c15b831f180e1c149ef8597064634b41b992b31895301e5eb82b717d30244aad4be1a3f60e825ebc66517ad294638281a30b0e15f409d8a5097af2f5c90c82b697b70fdc31f4bd7856e16442fe87f506460c6438280a117b62bfc5f48bd7183a30ac39184b910b620b45f095ca97d302843fa8319064617f415b8bdb0e0a2bfc1b9859118ca32b43918cbb0972216c416929517c3064409d928e95ff0dfcb094a518b2213c40ed84631f191fd657f8a510fea0284add4b118e661c1c4afc60d12bd2bfe52887f51547199c1b98b06888709242214a5194a21fd49794a518fea02846634505a51214124b9c73312e529061b6837315fd057614c885302b9247e38892b28feb199415b921917b60de43fa82b70142247c5288191148230846564a518b3a0dac14c95ef111622344298a5106e631245eb8c1d0bfa12e45f44a5199be17f4528491f97b6028448f4a419546156c25c8a4094a31a0c216935f1915247e1bf959119cd1fd605087f5123e2464124d5f10346479ca76836b12ba092248fc2b70142110c48cce6918551fd615b921901421fd40d18bd48887068c22147f5856e02845ea84438e1a12fc7ab96130eb6110a3d2c5390fe90f16595837316210ade1e280a1187202843d2831f17b60adc6278bc5189217f448c87050df20c8c5eb891f185612d45f4882d14a210b48da8bfe923f028462781a30b0e4f7c2be859703fe10a4491891f06f6488c070888b23ee087c4058bff03b20f340468456923302846278919185612d42ce8be097d30c6c38e885a97c30de45eb831b0e3a51bc91149198142248c0d1858706d6479ca76895d123209260d1836b048e00cc1be8587098a15f412491f7087d24666278ca1183a04ac48c93f8856f1e9418f8be906461be418c870501422f841b980a119be31942fe871d056e32ec25a859d10b620b42af842d236a322a15bc0a119be17f40d185870afa10a48da82b719152fa65ed87a501420c7c5f4837901422f841b980a118ca32ec2ce92231116206429e960697d32f841b981a306d62574a7691e70b0e57c45f495d70256086c9d481d9195a3ddc96f4be983460dac123837d23ee09225f0c37319cd2f6e0508e851bfd2ebe2ce94772516488a18fc37f063d24061b98ca4879f301c1b98c94863f0c7c048921701220c7c1b783ce8ef30db462e43cf86e631c21e2c0a101220cee61f837319a10c7e1bf8c1b067658440d68ce91a163d4c18f43218cbe2f0a18fc53f06fe0e3418f836d17d22f845e485fd096a2f6a18fc53f17722f044818901175e12d42fe8717234e21dc40c886d2522136418f8321078a0f3c3bc4f5386de0dcc685837f21053a161b780a12a9139a61b98cba9a1702841bf8d0b1bff2fb45e24d0b81420dbc1bf95489a131adca6c86dd266a1b6a5eacbed19750b067bd8cde856f0f341608683056e2f52674c37f2c1130e661a8373198d30461b98c9297b71c5c9f04aa386e63072520ca410bfa5672520c3732b9629045eb433b86fe0cea520c45110591e9605091f48677306c19d836d2c120cec5ed838d1546578c520853f06de2ee45d78bb7234e3d4c2cc8c1110ee21f4216812b1056210caca92950bae164c3d24a4186da14fc520838d2bc617f41b78baf176e469c259887710ea1db440c831909ae30e41e693c697b70cec0508bed2b150cee5ed96091a1614fc050838d06763dec2fe837317be2f2438a84b3063621b4633c87719d10cee29f8bb118ea578c6358c6d1ea610a42168c670b2646d437c833b0322479c1b18b15049e3bda19dc5992bce0cec9894bdb871a5824685853f1a12420c1b98bdf17d22f245ed8715096617f491a4d0b8142559a684d1b50df230e60d18c38982314fc39d887710324ff426c84b51821341621691729887518ca1d4c378e460c6c3784bd1956250ea427c84f1395028604880a117a230ce6178373197d2f460508bd118660dcc6614c13819a20d42d54bd5857643ca5e8cbd11f0e2f525e8d3e301422f541bf9527186e310c5e88c1306e6328a5e8c3790bfa12e42d38bd113de34125e8c4b906e62fdc5e8842d08a24d3a682cbbb1902324c21683cd0abe0b04416939510960adca1d4c43ab1e32c261bcc3706e63322610c71b0972169ca1b8752983f))) (q (ReplayFast.packedGroup 6 0x3984735540d8db612a408586dca7d3394468c93b501214f865b2826b1bdd4f760888144a78b181434a88e30879346618482d499ff34649488cfe956f41cc55b859d0ea21a8c7264e619d123744b128e56956f57ec6e08e611c8210b455b53c3a69e1b72989cb6d26262e921dcc3b908794ad63a992852ada38628fac5432bed394695a8e510642029404f80ab0e1621bca6580850c3a188c38186070c120b24165836b033e47d28fcd1f9030e01b401a4e518e1621bc04886050c42015412e8e5123d14ef60fe8186a73b034c2e453959ef64dd6179827ca69f0bdc365532d89fe513a4dbc9b71f1d47d601a84a901ba47d283dd07b006948960a781289bd70cec9128dea833b06742bc5313970658945b052b58e164d6495a52f38dfe544cae452df8d62281295ac70b10de4ad4048939b00ae48d295ac05701560f84385886f013e181c30f82cb256712a4371528f8e6a4a268fb87069f470db47d1526d83c61f9a7d1cc9f252232f2729ce531f3e3e8c885524b88165492286c5070a1a08f291bc737264948d630286952542187a8fbc32523ed485e61a853d1819483639b815523ff476429451f9829a061a837c0d50d95394e8378e52a3ef0c9c01a51f58d961b828b9c2f504f932463888c9084db1c44136511d80ce508287ec4930bb143ce2d18e189bab509c6ea50bf87c2429e303861e9c27135c94884b31c25420e1b68d74a0df0a441428fa89f8b1cdc26483270e0d3efe7df8bad0cba3a0a7dfcde306da19c45954e6996520db45a94df79cd215046fb4f8d9d0a0db4afc4f8982a2061a7bec17903a93dee39b92369eef02aca524f539f9e24dc8234f3ba7e21562772d60519f93a167428d550a7a35fa742c5412c0139a6708853d1cd5378e6ce86591b2137566ea85a71bc5394e8908fa31f7d35ce6b9859d1afd39460e6874a97af046c08e870684331c445eb420f8432083a615cc2b22420a3c7df4d759aea32f26ffc59308e936ee3959552867309ac19c4d9b8ab2061a5e8c49317a135d66648c8d193e577c6074d2d971a09ac7304d0b8e1621ba656c09f03b13286266857898f316dc0ac852c98770db45a84c2b851a0a5c7d44bed892632225e8c3c70a7a4612586d06f0ea1297e04f82d094131d64383484f97da366a250cd7506da32f2222c19b039a038417582d086434b0490182a70c0a1a54728843c8443027c18382d081f7132c21f40a78cca03ec11080a706423e1c52f43218122163407d852f0442088c2f880a70bee127c0ff8597094230ac7c383210df246d2190c091109e30ec8fa81912a8612d42b083cb105a212c3308bd12875029e048858d0a5e088c2f881ff0bee12841bf85c9034628240ec86f9014e53ca110c6652c1e03ec29794d101f614bc048858d0642127c8da85f70df20844586822127a60714221d38908e5088604891b50df22c341088221093e0e3c2228c3b038a4742190c44318f20c8432f95ac98f3110c32f83732bb131962a0853b1bb50cb619684da987753b461d836a98971ccc3204c498c9a197c66b4c43834615f2221c4432c1d30ee01294309873310c8d74c3381aa034c1c940fb81f630ae3868248984f1294a1c4c218bfa19f25eac42d1b5d28260d18a0917a903ee33280fa98330ba41c94c07a41a42fa5f6c36d19c92fa625a84b31ab11bc62da94d881f703ec37c824990de02420aec55725d503ee07d815d14be024407d824902ba213c37889192aee2ffc1b98c8a8de303ec0ae86f0909f16bc7d3424981f6057452f960f049202448fa884f093e550c1e586610efa2f46626825319c5213e04882230b1a4ac23becbd125211bc63348b6c8583109474a415d8a96024207dc77d02ba110c07d8be905821bc471a8dcd1d12394c25983cd0b4e135c40b88290ac206445ea46f18122088c2c685fd17da1bc4abb83cd185638644278cba8de336ec6d78c8b0676169c38d86f106f233da5f6ce572aee3742160c0910efa057422180fb044616340d182c097d31df40ae844301f6377c7048da70bfa2f540c881a31bd60cec8d7882d06f233f42288c9c97ab0244111858d058353b41b595d703b20074a2593bd12020e8207dd60d01f62f545f4957705812fa65ff836f1a8503ee0d18be927a602442c681a329da007407d836b05de257401980252be24f1410e8ee50bee10fc0b1817b0afa1bf41ac4be9812216342d98f88909f12cc129884e82bb1df4048858d0886583c1118a0902ba127c2f981ff0b91057652f960f17d22fb40ae8c1d06e632b2378c451063620b43788561103e064487e84d882bb1c6c0ae869d189a0dcc6714bed941224625f4c6611d152c3604881a3161a0094a764bd78e361c746864b0d8b1a068c936836b23f216cca184aff8cd22e02551c5570bed29461b98b0c82bb169c521874f0322222c0ae836a94871c6c2d384b9286e1d3a504c37b06fa57c404881a329da47e460c490182f617da461c4b329591df61bf877d08862fb23bec37f18f2110e04883cf8b1a4c1219dc4b50972377a18fc4a101c10ade2c685b124d90286a6e91ae81230adc05080911865028604882b7014230ec1b98ccc81430cec90c809108860c6405082b7063e230c4808aa3178e0f3c2ce84b50ef9240604880a1056e2a8c04882b701420c7c461833b1f4e19d62cb891e8677024419d84430632) (q (ReplayFast.packedGroup 6 0x189e5d9862706c22b9257cd5b304ee0972313c7470c4e15545f846278e8e189c2ab8bf68c4f1d043948bf309662ecc3958bcb06361c9c5fd87470a5e1c3ca918c010b464bb4413862715f154b630683f70c8951bea378752aa4b1cbc3af85bb0879544e2d581950f6a20caa79c1090dc153763058640a9a701749c854d18a622184b0d91eca44b14d491254b9865e136a3bac71d0eea488a024c1ed010e4e0a00ac3a700920052a58c1eb09f24f72a56c08905da0382a52c11303c20652818c5cf03ca40c2a27c11f08d502ce22f80b3015e007c02a8335087d50de08285e1095150363028690a7cb1acc36e53df8d661a424bfc58312fd4b7e30593ba8eb71bf43ad93dea5a31a2c21f52bf8966140a944c4ff226128163598a04a46f0c2436e5225a456250443b520da9624e228ffc63b22e537fe0558dfe9887161c621409981d202627ebc0e71fad114e2c084529943161c65047438e560d7c3a1476f80ca1dba3b1c07f0ec547e60f193dca2f31f443c28075000a09ca8b8c07f289d458624f86b1087d445e183830101c142fe2c090be8e87155c3a150f780b60f82879c5b90be527162a989c4a1ab0baca214387870e0e1407050bf8b6217ca853d2a70db5319663285af0a82150c6f850838b3a488a83dc09f257d412e06f86c6a08f021404584749f9f021c045857c9d9b3fc47664fbf82ae47fa7d1d1f7246d3e361a387069ea705341ac4e618dfa1bfc0944e51810e022406b80d92675390607c80b09bc7181c1ea861c9bab05fc0ee4dcba17e188a6d8c7b50f0118e631c87069aeb088c9bb4d29896a136a4b9c7350c89111639a84c32511017e30482590c3d009ead892030f7a017c30194c725be532c6ba953904b60f841d5898112e61c2c2c68027005a55942228c332565111618582c510ce191432186ff088a26aa599d56d21e6390202fc05f12e650da0e3c36d1939017e90187bd00be16342c38d75056239440d683211666110469485590b8257b4823917122c245e4022844d01360e9c2418dcb0f121cec4008877086210bc415855d21aa071c87b81e5209637546d84d299aea2ccc6f1825b04b218742c685870e06181c69493e920f5378e59986229a531c0c380819f026a4892599cd750642017c2c68d290c0e0eac59985592bda45a430f8fed238e104c7e74b33877e35d4190805f12e616342c38de31fda0c0ca328f991cc23efc59986990db63fcc1c94de3a14e34a61df805f12e616342c38d75056239440d683e104b6014416994671f1a37dc6f18f530ab23e646948fa30e753e364b9858d1f1a35d472883e104b60b4ca3380510b0e0efc02f858d056206b47a985591f322ccc34c940c9f330c8c7bd4f539f9e445c7a98287225d017e7cc90db00bd37566ea859d0b460f1c6d4405f9aea0c844b983631f321634728805f04b6096484185591fda0c8c9f489ab238e072c0e391f8a10735d412c825b12e60d8c19193e90e1626040aa8737064616342c38707241a41ec0bd819f0251017e00b805e979f1cdc5e7405f86464fa4169862105461c0402f8035033e04d4968405f8272017c0be947a9f4721dc40c8fa29f334f944b983630b1a161c6ba8e510e1652b41f08f9904b604e4169908313025292a56c36306460d1c1d84f999aea4f941df897306c616342c38e5107c2096c09c805105a62604a5283ff2bda17042ac922b10ee20647cc836d294f324c9488cb09f3348ac43e884306da577c7cc85d4a7cb25cc2c68e851bc648ac43a91a912e6163474285871bc60efc1b18d750e160c8c19093e5294e0ec439b8be91a9e3754ac98d50a94f12c46ba89730b0e0d8c72883e104b604e416994a517d2582aa52d20d030251ee1b481d4a7cb21dc40c84d71a9635242ce93e4a8bb52e49fb44538b5e114aa1dc079030d50dea1b836d2bf950de6c7865d16a550863588690a64b1ccc99253e9810e02241b553c58272017a9c8c08b28414d168fb9226a627033c06c830ea56b190c62592e8a46b19c432c8ba0994306846505227898a534a910cc4b2be547d6970857aa2b30b9417586909aeb35d43de513b86da57927f9c0d309513fb6959906f0db93b96302861f284e48d2730c5412c152cce915960b10ee21d440c91a92522525c3388b328ecf037c3b34e19a0de4d126bac5870b26163404893b5278a4a8467fc605284d25ce385886f0e164d644b94bd5808a3fca4b9c70b0e96086c4b9423b8e0608ec9104b0d86362c3255bc02f272125ce2c9858727d2092c728870b286e5274190825b061209648cb82d105324a641bc836506d207540bb812b026a05840bd89732bda37dcafc8bd51dca005c38e831b006a0cc430384c70fd21c1c8d48733156e488a5eac71123ea0c6c198943b0fd125ce728830905a20d941bc93e904b2096c190949d0b26161c125870b17aa39844c092b30dba03448378035299625cc1df83b10e1e1cec6ba88770fd62064198831b19fd2f56728830905a20d942c383210b264fa4220825904b65274385943d002e00d430389810dc6187436e8707091a0eac4f1870f0a4a2f547328dc1171a39042168fec97ab4c4c95a8fed11222f54421922697ab38645ea8e349fdb44ec7f6828b22b150f6388922b10ea50ee8d4956f0ea150de04886050b26161c9f493c52542509e02e861ca8430eb401a4e619c22) (ReplayFast.packedGroup 6 0x1b2c419cfa11f751a5e06c802b0506022c7d7808701123e947db8629140e3e8434b442f81b200ac141808b011210bc4198faf1f4a3edc31489fb140e4d1c3308a0a885f10bc419c62d13f618b433488f6885f03640158283010e3e044198f75085e044c7af81611f5110be06c802b0506021c7c0808b1f5e1d747da855d03d210ba419c0d900560a0c3a688330eba3ed2217c08b1f5e0ea424080871f0200b400c81990f76201c2174833810e3e040f3808b1f5e0ea4240802d003213fc2ae85ad1066200c217c42f080a111c1f18faa9fcf1bfc9f44fbb8116022434a4fa59f4a19e47db4fb98112021cab0959a9ef33de42bf4fa18e060daa7cdc1b104153d2635b9483143d23c67a48f9b057a3ee2356c08b0112021c7f08fbb1f0a23c43568a0124f64cbc50d86791f423fa43ae956b13be521c2c28fe7138149ee970964d0e5a1d7493d564da5c23de47e780d70b921cccacdc0d900564fa438183232b353de604480871ef14b860438f850116595293dc0891f76022c7f08fe90c7e19e43058a1a9fcf26a497096589f4302247dd808b1fc219e47f48a0101b23f9c998949313524b841e48fd48d5b021400c808900561ab41ae82631f420b4c0428f5101123eec15c931311ae0a4c7e146ad8c4a0364015827b1f5a0064b2680891f760a24356927b24dd1ab60448fbb010a1ab47a848f1aca2193c06c80190056593c47852e1805a00644d483e7085a521c4ef4fe79446280406b808b005a006404389f31fce4b842e28585290e26a41f389c12cb30f347ea4fe7810e3e140458fe72ad6168c4ef89d12caf13142bf56558af655ac4ef56539fd218ac7d6565191ee036400c802b2c9f09f47d682892c9b098c7d04451897210b422888550cf9592e09b814f0a92062ab24c031054e0cac98d836b035210f2b23c08901164c6a8c3c3dd230d591615383352c870b4c8cac0fd015d1f662dd87d8a303460420d9194ac831c2cb1b563f8e924ac294bd29710c558e6b1c8c9cac63107c21284131e5258c47984f6f83e21bd47b780e10dea1bcc17982f70c8131266248ccb0ca6333ab1ec3cb190558ee08881eb028958e61e68c8aab33118c9c5530d963e32fc1278bba9eb7017498683e4985f56647ad8c2eac6f0b2c12f56358e16013c131823904be3e448e382d0ac67088c2f8563180ba588ab17c23105b609cab16c78b142558ae0f28192ac4311a49c555f983de5882129c7090e1a57e4385921704a658a66fe853d1cb157162a09628a8eb1d2438586f50e1a022400c802d010a022c06794750d2a0f94ae284a8ac53150c6f6562780a249dab11c70b0e1a49da0f7c6f30dee07cc0f78526ac434354070477586361dd2b03c6f927d1435637986f700da01c42944ddfa1aa1b6a6ebcdd709aa581a6ebc70911f6375c6ef854116f1377e38587090a8219a47134dd78e121c346eb8dde91f7581c2a088fa9cef04b451a48fb9cee1c2c3848b9711f658463278b9e91f71c242979607165204b451e88fb11fa04ac385853d137a2e345d4821d2c2139de3348e76a59b1d24966561b8d724e0ab08c7490e1207747c8818f030e05540a983632c2247ec371561181fe47ec070960d8d721b7273bc52f2c0e04ac3a4870b0e121c342a0853d084e26f46688e591cee04b4573821d26ee17dc7c8849f07be3a7ab03c70b0e121c34b0386690ce237f2b03c70b0e121c345b3866516d9375e385870d1bae199c5b156058c161a42b01c6b32bc31b6caf086dcac032f2c7a786dca6b31c349ac55fd8a164ba2afdcbd7006957de151836aa60f007498354f585e60d0ca7a55f18b1e0f5c2754fa39f4600d2af7c4c50771579625e87372bc7055429455e1a66a2042aecc59d0975141638d85050ea513ce2a984f2ab7f04440f195beabaf16042c681aa9c83012c72041c9897a0722ae5d4990b121514addc05b09d556d68f691fd896647f2a10c4b92919443e34e867e8aeb15d41b550b78c16508280dd10f216e406aad6c119023a15e2ad3c59109e1568e24f9356ab431ac49bc510f8376406a80bc1bb035e405a85cc2b9089a189a816d02d05260a24890502da21e0a348854edf8b1e13ca758ceb11dbe06ec7574eb1836a06bc758501da03a06d40d7902ca03b40740dd90b8a0b34164803502ba0563ff2838d1d720cf007c03c5061a01a41840d89070a0bf41740d8906aa0b341b40d8905ea05741640d89066a03740ac0d7901aa16f06d485b558fab22563c5cb8ba90c962e7aacecb971652094c5875595849a093c6685591ab2256545ca865317215656326865f1739564632d86670cda39b2ac7d58f1cee195c737558f8ca2198c73f558d8cd239daa59d4b301c1559e01e9566ab170bdc3635589851645e21a5c28104fa0d2c91c5577805a0f8a08ac115028955d62c4935caad73f9c2ae8fe0aacf0a4403a5553821612aaaa4c0d3095507f6a4c85890aa6063c2f8818709da0d6c0fe812302b54bb600d92ecaa87020403f9018a5db00c41f14965809e259292dc0f524b52a065408a3504d62b5a600c23f05da09ea5fdc3b307fd004e0858078801f003c009826697ef122c23f85d497e710e49c74bf18b0216c42bc4bcb85ea0a024eac58313a92ece0aa818c8baf16642eb4b0197fe19c458046278c4e2c02572d52d23ee3dea132c05d04c9189e313867117fd)))) (q (q (ReplayFast.packedGroup 6 0x11cc1d683e493e71c9c4efc6b129b927464e8828f05123e7a4e8d10b052a3ea24e0c5570e7d25467a78c01216d20160fb836a8bd717ac44242b5856a3d2c1468f46856b0a3c14b9032832f0ad438481970e96470c40289510e7d26a68728f8a93071c0c344836a92a31f6c2a789438b0a24fe7f985c68cf7171433d80e0927b3d847da828d1ebd245e58a91451695244e25c8502914b456435a86dc900b1ca437e91d50b8e3fcc0fc8bf28a1b2854948428391f21b8a0cbc6e3127e23e40ff86db0d62245c0cb840b08261b8c49e893f114a4a7c00b82b50ce61c2448980e1258e0a0c07e8fb10c5a201427a854b0a1a171402e855b276a51641ef84391fd5201694f86db0dc61ac448b8197127a24fc452801701c20ad49ce88050b8d24fe36d86b1122e065c7ac86e30db61ac448b8197127a060c202840b22bd24f64b3810300f2014420784050816461248bd41307fa146c39f49138aa2151c2e3450d92264ed492083e104ba3b9428684392739244e1ef83e5075a474447385c4914b00640169647122e0f920cbc6e3032e229447cc10311bf014403c48a591be060c45248dfa2f645f446dc417231d22968ad841722cd1f6e2ab854f0b81065e00b86db253e1b8c010944312ce1f6c7f18f93082e3f540cb9304900b1b6c37180170aa216cc96391d301fa201421c94e1074520168e88ee507bd0e8ea6383de832f19cc27185db085e3f8423c89e30ab6161c2c2856b07be3e149da81e100ba49f41f08f51074606c42198805032d1f6e00b86db253e1b8c01094430d621c243ed8425220a1d2c27185db050644d414789e301da156c2c385850ad60f7c86e93b503c249f482780390362065c8cf87b6885f11842b494f884cb0f940198264850751949da842f050620ce00e803307c910be384872b0e8209f479f801d26450ad64bc877b0d66580c40886db0b2e178449f402191f20ad4010842f114a260c4198e50914b036406b86ad072620cc1b689429067236c419442f91f2527415a8019005610bc9f44021856a591c47c8021293a2292010c0210cb6237a46dc6030d6e1cb47d7863e90671adc41948d7897a4c5a15ac021056a199ca5088d706e6236a15ac93d11f20ad4a4e83731225229645294730121241606c80cf010a022418a82d08d8f1b1c4dc48f9804219c433588f8914b24141ba88a4920b241445548db8042236c49e490586ee241246dc66711b51d963b29060914b0dcc4524923a93a4fa404887031f750aee042808905a50ad649e836d12f900860108fb7056a00b48eb92191db1008601082bb1f6e0ad401691d929b23e7450f42bb85760ad401691d887d710b4ad2855e85773edc01082bb143627047d282b507d61d744198a1f13e6033c045802d0112475c257853d0932142c8a6919b0cf24662419c70b019e532ca9886da87d7165c7db80210576286c4e08fa513e60ad41f58a010bfa20cc4a889d10a6212cc491495194022704045802d0032022428583e50a7a0f2c8c591470cf2460a491c38d12a225ac18d872325dd20ce0108fb71e910aee7db96470ef6280450f864b14221af47c0402180420224043883280433edc15a8fa5004219ec2c282ba8cf7035c045808723e90aee06b82bb0b8e142c4d489c113e6033c016801907c212a45e842bb8116021c7bc4021943627cc51180d901ae022c042808913be17142ce80210d8e19ec4d4842d2296414c15d8923293a394233dc9c1096a16747f38fe911a2270404580290032022404386ad06d6254409f896b063204b438e946f0cf642327f4c8d1010a00a400c8089010e432481d81b5027e41e27f3c5930a7a3ee6045808508e6411c24683bf222100864e089f31446277c2ce84b51f72284406c80d70042033c04480870d5a0dac37f8703296619027dcc089010e1c642ff9593111656044364fb7856a00b48ec802d056a475c39392089f6b0a3c14b90749f4b0ad40168fa50a96475a7d7c02d0d6e46848eb4fa591e2523c76c4fa184f619027cec66f11f93e06045808929fd3dd637f87030c7d231e9988692913f104c3ed42b5856a231c6dd889e9e8b525482b4acda04e42cc0da906493134d94371489f9312227c46fc8df06da236a48bc0d7290e15442a385c2913f3d144bc828f159a008406b80cf01b252cc0428089010e05ec0c081d506d6282c48b889e9e8b035c06c898907252b3606b80d91312548c1c949898112021c566836a918f036406b8021019e022404388fd13123b64478948f01221ab41b5949d2966282c4634ed991a20dd44a849898112591c50086510cc6284485b8a1e856b1ab415a4917a90240ac0d788f7836a40a215aced9056910be12e87030c3d0ad615a88f70112021c48b837f06d60e6421786ff0e82284248bc8f711e23f9c04280870e7e1d040bd818103aa3d0c44f48f192a20db44c448c7a976287a15ac8f705691a5e85d9058856b3b64a4f80190056097415a89170cba235a15ac085011223c415a8f4505663d2a15ac2b505723e72217c0d9085e591c365802b0506594c3168696913f227c32e88c69db3036406b8021019e022404394b306d6282e37f8ed8940f3fec30b900493f7171c2c0857c885f10bc47bc0cf003201e2217c42f0d5b02240439338885f3ee435680d901ae3f9c21786970c5a2844a6a83928d2f036404480870d2e) (q (ReplayFast.packedGroup 6 0x40140c1841b2019413e08392d4899f01bc1a987070762048c26184ce874f11e41d384309bef0edc8ec4c65804218ac973901084eb002c00682748d4b4044244848b090a401c80790090a164034b02850b2aaa4784a9a85af0b764bac6fb86a518ca399429e8e088fc3020431d900700d2038c06980d5019e439479e8105020241d48058ff9200211ec36a82d905660a4c3f0904f08124032872c63b217521ce1d9936684e3038c0818f3d0216402c0838ff904e23ff406a90e5200e21cc13e50e582063cf408590dd881a402a439c03323b109c604082df050e09c4439833308fa11fc801900f202243261cc8fbc9e4b0b6479250bb8826401a859c1ff0eba1a2c4fdc9fb0b913ca627a82e3020a3ca431590b29e5301ac3e687d124f2476c0a2942b010e1e640fb94311ff603847ff82e91e524002859d505211b1e647fd4011802209ca83cc1050f320a247fd507580d6040c07050658d9a0c4282cd06520b2059c801506582de400a830c2db05be40049658ffea0b71d742f085c6a0b305548068ead1e8e3cf40c7834d068210448039057876e475a829c3b12845413e0f1816d1fe940ee0b4900c8ba708dc7fd85d32067007403c502f9ffe3fec80082cd056640ca2e9cead0066090c120902f047e092c08081050206400416685d2a0670a4c58445d3847e3ffc159900d20163fe42e980331d5a475c76c85f505262c1a817c51123ad40a69999578a04f10342048f3d02fe40321a4c3492005406ea7580789fd73d547fd4fe98686400a4a6c08112993f9e08287989fc305f48014fd5a01a3ede0c190029f6b116c53c4fa181e607947d04fb180d604147d7c02126653e962b991e09f431b44315828d1f023e76040807f1f173ffc7c2c3691fed3e0616d806704ce1e6c3f0822f046a20dc1588fff0d560da4339836529d93de603886d10c560a3416d94311ffe08d4937902f0faa0acc3fb8ffb0d5619ccaaa845b200a107c3cc8f3c9edf109479e4f6185223fea7afd00302d605bc79e841120193d463ae8983269d3d2e23d848920164044999875d29c2128c9b64f4981da059c7fc4f4782d6400a79fc0210d9e1b44805900105d221aa79dc62f074a12241fa4f2984663c96159829a9dbb406c82d45118a2214243834ed98a2a146c91c4d23a34e348a760cefd1df2113c759415982b21cdc293419d8b0e067250dc59308dd004e8eb801f0025280638592d2931f01e400f91d890c7013403c414783c6051a3c1cb4b03df0db4590417580b604fa0a5c01b00620f9204dc14b025102561858a011d82025404d8f291e62104c46f8ea481370c245008ec1012a026c37a86f30df21b6431f81751e4a103c2098f2b1d3e060c7c8816d03de0d620bac09506122804760809b0e161c34185898f07be48f4234849f0f06022496481510e121c3437b93351e7605d23c1c70b0e1a0b4c43190e283df519ca3282d282eb1bcc384870d0dee14a4af68f3308263a9a04dc70906c63c6c78c8f1f082648f474e40959d821bd4379870906060c2404d86d9012a0d8c78c9623237e00747d0409b8042026c7608a010e921c2c386830b06061b6c7528f292c620f7c50f82d31db211ca04ac02101363b0438586f50e120c0c36c886b012a0b1c1658a1f02ea1a447848ef91d3e3cbc97482951e4e19e45c9866517490256181802110d61b6404d8ec10dea1bcc04a8e9f2c46286c8df40958606008443583331d8202549c687831d6d025621381df0666026c7608a0106160c0c15884f502b207bc04a81468f07109c181802110d6026c7608a0106160ac49a581f703de02543c192631dc53b0620f8ec09db7122c4394ec18e120c242028ec106c63c6c04d8e9c9d83106c2028a010dea1bcc37c8ec11e623a8479986d9030658d47c8816d0c7e0d64a3382d29d830084500830301363a9475dc38b10d505d650081df09ea287c7c882cb058e0c2c18182b11e123be474f8f2901020a5436c84271e5e3cac17085130a1607bc796809527ba122c765887302ea3bb2431c033003e51fa3c1c03901ca077c385870d07be0eacb11844723ae017402d886309ea1e349ee87831d860a5403a41ef81ae1bd43798edd1db63b5c36c91bf2c46287c320801d00b609ec0f78ec0812b476c3c28a0106120ac404a8ebb0596287c77c803d052a01d407681f11dd902568ed87850f521e2c38480e50072025403a81ad0ce2552a75dc6f50de63adc75d91bf2c461b6450dc64100ba0b4c1c58c0091f74dfc0a341ef86661c2438688fb271a156475b8ed7042a07ba47dcf6f02560d0c0c2409b94021bd4379830b06060ac4b1a8f9100f201341698019003e014404d8f291d6e3b2c36c886b23b2475c0a9864111f63b5c6008f2b066605fc0f7d3811dd9026e158830314020c2c7c8963505a6106c04d8f3703063c7a04dc079003e00640268f910dea1bcc36c886b23b2475c0ef81530c823004199809b1d7a3b440f78edd27023bca04dc079003e475c27a8037009a3e440c1817f0a9a12a41b484471d923ac450d878d01363ad250dd26527ba3b52500c41714023e4450d8a1f084a3a7a50fc0572c45286e20584251d41280624686db0e921c2c386830b14360f7c500847305a61a2c4c78a1f25913b66345807101c2287e0ff9448943710942108e9f1e56060c78c4a018e921c2c38683df00ba) (ReplayFast.packedGroup 6 0x156c928900882af048c0908031005e3ab41a48ffd1ebe401c31c83ff02ae09fa1a4c28d05fe03340638349201e122c315913f129a0d5e1778ffe828744fc31781431ff6102c7f3900a869300c49b3918e85ff033406a811f1fee008c01480c903d207848078ff926663f847f282f320223cf48008ffd05160b8c803841120750b8e01287e0819b047c7fb80311ebe401c06681e90a3d03360148023004a03840668ff9067a0bfc808904f20021b4c23f916101c60b8c7fe811f1fee01fc1ab8f80819b0bfc80883490199147e9b3900e86af0bfc80882e30c563ff2066c11f1fee07841718ffd05fe404431582e31ffa019c08f8ff700fe031c0148023004a0384071879b106e03343d68f5f200e0d5c80482ff2022043c01881990ab649443398f3f0d550d5e8c7803123ae0d5c3a682ff202212140148023004a038407182e31ffa019c08f8ff700fe048406384f523ca403c0f4855d019a20d42d6435785fe404424280290046009407080e305c63ff4033811f1fee01fc09080c7021e3d7c803835723ca4234807435785fe404424284290052008c01280e101c60b8c7fe811f1fee048c063810f216627ec80742ff823e048c0908ead23360bfc4c1870685ff41e48cc86c90d9a009408f81212336467c80491610052008c07080e31fee031c087835706d60e4c1ca91fb20020bfc3f187b52046403c28f8432a3333ab409081232331467e345836aa33741e409181211d5a4d3c8ccd363231f3d7c80350b380ce01fc84650798052008c01280e101c60b8c7fe8067023e3fdc03f81230242031c08780311d5a1d643ae8707201e07a48599009090641e28b0c02905c644468338ffca1671a1c794508d83d241e606687ad2045099e1478266a0cf0094146828f2002418683a8f3c9e53494421f85850af126ae0118029004a201e07180e08f77048408f848b091212148079007201247945fd43498242047c018848b0912403c80391e523ad0b8e1a482e28c7318d431e870685c700bc13d40c7818e0b5c01782e304f516ae811900885c73fa406342df8c6618e2063c0bb05ae043c018801b004600a401780251ffa0b8c16d82df202240047ff902f2016038483a8f3d2b920da47fb80c7055e26ac9638ffb28361b1480785ab099a494480492af1b62408a2d5cead26c63ca2063cffd05be3ffc1b480310052008c00d95c905c6404401780251d5a1a24063900f0866132499e851f025110ce3ae90b3099a1722063cffd05be3ffc17190110d16402433983691fee0b6c800802900463f947fc902f2016032c063810f006217442ae90230f76201c41c84330b560ea427a91d7200d40be01290609f631d7c37d868e8c931cd413b8640864b0c94324957c9f1711fc24484852016401c804808b10d53ca62069006940f0094175802120e91f4616d80f303c608c413987d1249e20d4503900f08fa53bc2e8894d01063ffc804868b25d2478427a855b0b55281e7b88289882e401203bc077075640148888077020a419a03bd1d923ae142c80680771ffa1084805802100d60094082923d0f3252b496184b7140e40ba03bc0771e52402c7f08ff9004a00841448f8b05ae0b6c83a90009f17476431291d709ea14747fa81e301e225348b88f8a80ef3ca480591d70a2a47640358ead08fe11e4808900926c6022c99980772b910a26144828d1ff6471c8004f29a3ae14747948fb120213ca67f08ff91fea078c83c8f28804b423479e80252016034c8018183201a237c20a9004a11b00947eac425201509c627a91d681e303c407a908c84cf3d1c79e4025804a3cf47ea80251e7a48f420d9004804b0094076827081b71b642574025a176463c8048083004a3ff414781ff201e45840ef80db01ae3ab41339011084e40348cc841f00ea401401b938d075646fc39985090c625724383519983be1dfc3d981fb03ee3fd47fb942b29e1463e81492e9118a116c7f995552932182c1d1516181a6463c80881ff201e121c241900720120ecc20f88c5200a116c7f991610955463e24581ff201d451e28983fca27f03cc077908d9ff23f8479e4edb85ba3b6a632c0ef2acd00960fd8c651fea3cf413880252067109c8064c659f6e40ca138c1f11ff1009679e908d01da09c4808913f046e3fec01e80750efe1e9c0ef81f7004a50ac0a242719e7a03b484681df20b609c48a38001000600f43b78ffb05ba31948005147a11a03b413891cd03ee3fda819d0331fc20d0c0c4503381be09ec0699032a11b463c069914720020a4c846518f9e7a037c14a8ffb20060d0c7aa513fa3fe401c89f8fb72317104c79e513fa3fe401c207900ca0b712242458485200e403cafe900884e30ccc06980df04f6300411b8fff1ff60204170827120663cf2814c41f20093de616283129db71b4417f4c658716219a133c06305c618ac13387938f26001489f47e180e20084070943105ae0bcc1748fff1ffa400411a8c6504e603bc3ea87f7084a4c7c80586791ef24022138c1f103fe3fe476d900e804b08fc7ff82371ff600ac01282710c761f84814900684e308fc7ff82371ff613d4019802b004a0ffc80384ff09f6403c80693330eba07fc1388fdf20b604328c1c2e120220b6480087e104e1456e0fd815aa29b042c961514b98023ffa8a3c10321cb01e48729002a223105c80550e580a2))) (q (ReplayFast.packedGroup 6 0x3ab401480230062052480380611fee0494093800f0912121c240847b2022403c804900b0ae6494421e86870e0e1d5c47682f7063d003e0308ff7019a3fd4063810f004600a40128143201e03c40ab800f202204a4070819920160cf496d8ff912b240020ccc1a103323fe20d0c149204e401a0ccc157001e404409489ab01e203347fa80c7021e49b2007c143201e055c0308ff70292401c0118029004a003c80092db20161034830400f8292401c0cc8ffd0c5e050c8078157135603c40668ff5018e008c014828d001e078c7fc8fe1270a437479e415781e206647fe8149200e055c17b90110c5e0ba417790011ffe0a34205926f20161f543ff94511e7640248db900482af099c0308ff70286403c2b990090ab603c40cc8ffd0292401c31794590cf20d5a078c143201e055c078913f201611fc80041578292401c0668ff509f6403427a8143201e01847fb80230052055c0f18ff91fc23cf40d0938521b906862f180d51fbe473c1c281a12161055e0cc8ffd0292401c0ab82e905de0bdc8008fff2022020411a862f051a541a0abc4f502ae04a4219901082af03347fa81991ffa055c80183330292401c27d900d0286403c0308ff700ca031c012879d0f2a1fdc93c83f304ea09a428f900121920e64808836907263ffc3a6829b0d5e0ac4832451f851616b213ac1991ffa01847fb80c7129a09d20abc0cd1fea13d4063810f02ae4044094876e82af055c0668ff5018e043c3b784338292401c0cc8ffd0c5e1a640a1900f00c23fdc018802300520094040808303863ffc804857324a203849ce868d1555055e0cc8ffd0286403c0308ff70292401c018802502ae02040418fff20120bc42b9925120221724346862f1556070a0abc0cd02ae3fd20ccc2f3033205241fac40b200d06660a1900f135601847fb8149200e03347fa80c7021e008c014802f004a402c9c28ff901c2078c0828f3d033213d427d900d0bc2170c2b9900901061e5a0ccc143201e01847fb8149200e03347fa80c7021e1f9c0418407201240142b991b68287050c8008149200e0ba40308ff7019a3fd4063810f004600a401283691ffe020440381eb09fe1f9a094c0611fee00c40944143819a3fd40f58149200e13fc063810f227e1f9c0408fff00c23e12094c08101063ffc804868b03524942007c7fb001e0fd2030c149200e03347fa80c700fe16ac800913f00c2403c243932c80c300a42d580230866147c06681911cc205248038061090240247a5864480c30184808875d005216ac80081430046009489f80e1019a3fd40f3807f03220194063810f0062006c3ca87b52b920664094855b09924e722d6c1831e7916ae0309011019a3fd40f3807f0292401c063810f004600a401282eb13560384085900b08f6400c996876f201e0ccc8644433832200c400d802300521e4c0a49007019a3fd475680250322398403090112002050c219900f09fe00a401180e1227e079c063807f00ca1e6c3ce88390f2a1ed408780310b561d342d6855b0aba402434592508b5741bc34585aa886700a401180e10062006c01794fd1ea2572499e843306d51e6e0a18061202206440a490070062006c0118029004a121c24080e1201e4024a7e868b0f2757241b5414384ce018628f8ffd019a3fd40f3807f0292401c063862f091201843c9900102861eec79e479385d201860118029004a201c0a490070912147c7fe80cd1fea079c03f8065018e1e6c92787d320020a340a180610f263cf23e9c0cd1fea147c7fe90030292401c24481e7018e01fc032879b106e1f4c317802507320e4c3a686af0d9a26c479e90e921b91f4e0a49007091203347fa81e700fe031c087833313561dba3e6c5e10b85147e017834985e60a7e7f4827a82af043c063876e82930d2479e80cd1fea00c40a481eb201e475c2859032829305247fe83491e7a0a3c01880290046006c06680c7053e18940ab83491e7a1eec012851f20025724435900b01e225347ff8369025213248eb451f819a3fd41a48f3d053e1894063810f006244fc145917923b6147a3ddc2e905de40047ff913f051625320a4c149066600bca164349819a00c403b91d707f213247db852682af0d2479e829f0062008c01480250f5a0384a1882f702ad1eb60828077201611f480743498f5a05241998029005e00941a480d5052e0a3c80092c31ff90d2613d83488f5b02f4064829f0c4a03347fa80c7021e00c48eb84f5028a476c8bc8ffd0c76404482d90328a3f09c40a2447f804600a499a4349851e3ff213ac3691ffd052600d8275201605248de8f3c82930d24800803123ae132427a91d9019a3fd408790330a16403c0f5814923b644fc31280cd1fea031c75695891ffa18e431d812520223fdc245917084eb00c48eb8275201e142c806807708463cf213ac0f10062476431291d7099213d40668ff5018e043c75681eb08fa49a403f82751fee3ff4092863886930ba4014802510d641d47b7900a85ff419c3e9429f806247620abc6a523ad0336066815704cf0bdc8084157819a055c80082e505ce3ffc7fe829f0f9a0bfc312826724dd0bfe14f80cd02ae40041738ffd00ce047c7fb82ff00fe031c3dd87951e8e400c7a48f3c853f047c7fb80cd02ae40041728fff05ce3ff411a82ff018e043c01892790f6a0a7c0cc86730cf2) (q (ReplayFast.packedGroup 6 0x24047c58f06ea3232004c08f0012024e2c183751979023e2c4837519910026271852f0ce2002433285f90c3a2e62004c4930cb219ac04784551012203c42888410cfa1a0c2ec837717ee0b840408203040a0022047c093011e01f40df81b90bb24dcc41e859f0b36214c33e868305c20026357885d0fee49e43ce800905350bb657a85890b1e2aa42c18ad3085a2b7c29784932b6e152456242e38d2a53ec16942b3966639aa14fc6550cc22e4214ec64f0cba2e520cec5b303390a2e21c93468513184c0124045808a039c0d894350329099e15382d2846b33fc9da41a18d624b7a0ccc6b501c103461ec87b0819b18345ed40c98b1217da05ecc4d186a125c5ff40b19c2e168c71e4077885a4ecca10406f80de08d2036c54911e900fe0cf836b0592075201bc2a70d29009621c869480470bdca22401181fa015405891b524f9003e07a934c800b08dca32825f2356532a001c0110666008c7fe800f1fea000c036800510ce3fec8c1914a800b01dc0028f3c802301dc79e8011000b400400290ba8023008c7fe8003001e3fd403680111ffe460c7fd8237017900460118ffd0022003c7fa80771e7a01b4071823f06d23fdc8e68037007a3fec162825c8047000c03680d1205e0682008c06d01aa033c1449110800b000c16c8fff05ba404416d8ffd1fd246b2001c06d000a000c0cc833c800b033480080771e7a0a2c0128ffc8007001403b80cd00da043401190091ff200fc803800f1fea3cf40648ffd00061dfc3d3925f25d2231427a8625002221a2011c00f1fea01dc24284830045000e7fc80c91ffa003c7fa80771e7a03340369001000a00fc80380e300ea099c0019005237e4e3431284f52b12476c43440c9819201b406a8feb00ee3cf4066900100da038cab3877f0fae0a7414f8ffe853b1e1c3b8877f108a033480080c9000a00fc803806d01c646948d6862520221b4476d82fd072a0ac4619895d0e9a19cc3544025819a400400280771e7a00947b040c9800a03240078ff500da038c06a80cf00ee3cf41998fe905fe3ff201fc00f1fea01b403b847b0912121c805833d00474044011900e804b08dc03680d500ee3cf413e8025052e4002012c06d01aa00940858f8b2016404423d863b200d00160028ffd007e0a267f480771e7a490c14e403f807e0a2214fc2331e490a260028ffd1f3a003c7fa806d01c601dc79e8063248e000c01e876f1ff60ccc14440059f3a001401fc06d001e3fd40f18ff9067a07ac80780771e7a106480290270846401c7b8900c800b00fc800829f001e3fd403680e300ee3cf40319271248e44743e7800509ea09cc1f9862507fa401a01fc29f1f3a003c7fa806d020e3fe40f1810b2016038c03b8f3d00c6491c001803f0fce401420684f5271a401a14fc06d01aa033c833429d852a3fea144c23700da09d606a827a84cf01dc79e803f00da038c03b80751e7908d611b9052819b01b403b80cd1e79031e29c853f1a8d01c692083fe80db01b411a900700e2009401092e680db404411a900704ce01dc79e806d018e3ff414582e284cf08d4803807100da031c7fe80771e7a0a2c89f802528623ffc1338275202246fc802803f00ea1dfc92f862b24dd09d60128235200e01c41339011090a4024a1886a525d1099e133900f046a401c0388fae84cf08d48038071004a122c241901120120bdc933400f846a401c03b8f3d001e009482c815b0a2640ca11ac077231508c62b581aa818f031c0d0d00b033301dc7b740c7818e0bb47ff82f5202201b489f80771e7a0a5c36881991ff60a74339867920123ed48144199846e01dc79e80c701b201bc007841f200a017401a83ab2175031e0378025018d050e16c814280db01b4800415788b612aa0a4c2e51ef103c6172951481bb300443382d280db01dc79e802101e201b401080250c5618b4808900705d6561a036c0771e7a05240378ffd051e23cc0a4807100de01b450580dd0e6a0d641cc807100de190c80380771e7a10349b0900a81bb400c0a4807100de190c06e802521920e641c994d906290526010802505d20382078c0f11ff901de8728077200e0414205900a80ef01dc87281052016055c8ec407780ee4044503900121ca0414805802100d6003c312863b1ffa0b6c14681490fca1f3c139822f04623fec027803502af0eac144414982923ffc03b9011140e400431d8ffd051a0b6c31290e5020a402c36a913f1fc23fe47a382fd1fea0ac40ab8ffb0fa210848064157809e4a820a4c0772022281c800863b1ffa0a3416d862521ca44fc7f08ff91e8e3fd40f187ad1299050e15982fc825304144c7407780ee401c094900b247a1014802412987ea01de03b8ffd0ba60d2203bc077201e122c0108fe11ff200947d0900105d241d2078c025258603360858fd48197181431040c78042038205ec2e7053d008e00b8021004a008c030c2eb0f55008e8008ff91e7a008c7fe802505ee3ab43ae80bd0b8e018447690090902401c31d8ed904f90186012942b00c23fda05ec1411199008e17b80bd0192032c012886506663ef41ca802328563fdc03085cb272e083498a87c50c4a5622030c75d0192171c4f184f50ab60c5c43440238eba00940078ead06ce008c8048481200e01844f1856b0e9501869cb8d75262a15c49b1402391da35d4235400f804a) (ReplayFast.packedGroup 6 0x1bd42e940db8216036a066c733019920de081901a906b523c49148078a9257923ffc7332a591fee0d794a48fef160c9e847e380fa550a3f0c4bd2b951f5e07f96208fab198457f47d3aa3234223e8c73718f11eee332954e8f630eac1da84f08c8f191c9ee47ada9ee279c506479d918a4ba4284863924411e6e2b995c08f2f0164914479381ce3e6a3bfc463273648644cb411583ce0452008c2cb00211dbe2c585f68463015c1d6846307c5072e0fc8119039608c2368c57324a11abe8f183b323ae1a3622984a88cfb274c8b345d38df61c0c9d2459b87560f8a054c0a90d1a337a2a3c33d05a9110e2ea855f091a10a450d40a988863354054865519b902a62e98c75124e02a42cd8547198625144a3952727c6321c9ac8cb70926326460784b5078e16742cc961d25223384654855d103a2064407883d0722116487e92c7011a0e5c16883690a9e4332221c5d3124e02a46618945128e110c66e952727c6321c6849359196e33846168c988c5f168ca9045478c5e32a439480a9198614f42a38c988bc7164490e45d38ba61abc66f45d38cfa32a41bf8ce10152330c2d185d30bc63372357d5d10ba719f4654862f0152166c661837906fe318467087230b46174a354c59d2a411a96184833d1a3119f633e868d8ce22c9233ecf8719bd19e639395032a1e54e417a8f548c5f02a429b8cc28bc702a4661849906c2178c4488e87296a33522f1c0a9198614dc44445d98afa07e42e345d3a46e4ee434c848d2a3d151e2a3899d2432249a054cb25015219bc66e45b9843a163455145618b1a500212ac4b52422158409582548b5b1634b1945ab8a82220a221c66f164902a605484430b5625e466f45ab8b5a110e22180a929b233542ab865919bd02a62e98cdf0b5602a22d6c5ad088616e42f845d38aae56e42218a0f124d16e610e80a98152249a2d6c4430b12162c2c08c99190e32dc2a083c72522207c43e865919aa53649158ce0815316e42d685890b1a32642a080a88b5b16b4221852f1ed116b62d685b9015329bc1bb80a9178116b62d685b988865364acf45ad8e7216ae013955a84234f042bb40a981520c2404a886f124d02a60548945128e1b8c36e84a50cb2038435c8cd4815302a464c8589088608442cfc5530be108461088217124d02a622184d10b3e0efc1e38c870152568a2cfc2150b3e32a4670871108861cec43b8819252232dc2c092868b3f489467045518b164772221c44319be154424f8c870b5632641e3859f0b7216dc2d6459f8aa2127c64385ab19320f1c2218cdf0b3e32dc2d885af0b5b33849128ca88b3f251c2a889450b5a4b1c24f8c870b5632641e3859f0886337c2cb9291102e46a42e98ce12ade12ea2e9c551128e25142d692c7094a4f2436e45ad928e15444a2849f190e16ac64c83c70b3e110c66f8597178216b42da8ca90e2a56d41f98d0919a916b666f866506ee33340138a6e8b571c348e185508b3f15442ee844319be15049ae8c988aa31b6c2218cdf0b2e1a642cf85510a5e16ac22185d319bd167e34c844319be16242c68c990b3e32a429a85ad0ba71adcacf45ad99be165c2d5c26d19c1167e4a289470b6e1b8c8fd89268aa317dc114821d124d110e2a58597128a251c654859f0bc2154464c84431a121b6c67086990b56205c95191ef199a0efca6545ab8e36501a221cca90b3e154464c84b30bc214bc2cb8cd5245e208c40c8d57190e1b6c2ed85e1128a251c85386e30b6216e49e480fd0885167e2cf897919c1167e975874d214e1774982459b97820ddc0488a6e84cb017413245719bbe1b8a2b5c58f09d5147e2f6888488ff2adc4e743f58c064c5a179c2f30501028621680a10cf90cb640c832d10d90e16012870117e50d2629c9040867b097c9528262862f4b8c34a42eda4160d8a086c2f703fe0c5c0ec8087021a077419e82ed17c20d249cb890086931d7418b81ff06920762176c385067a0bb417b81ff0eba0c5c0ec808707ea11fc28f88ed06d24cc228fc31f2c7d11fe04381ff1bc24e7418f857311cd0fd61c2833d05da0c5c08681dd03fe1d740ec847f07ea0d2223fc75d03464e72219c0332b650fd637986f70eba0bdc1b4933129d21534b1f8529021649221c2c3170e950cf618b81d90eba07fc19e83498346171219ec3170eba07fc0d1833d0b91043618b875d03fe07640d189e30b92043419ec74b0a9a4352086c2f703fe1d7418b81d90346278c2e48087021a4c549cb92b0821b0bb417b81ff0eba0c5c0ec81a313c63ef42e481dd06d2067c1918087067a182c35890130d2a0d2421b831f08ee016c9c882771f3205dc086831106420f921abc1e304150d2639b83b929d21534af1433d85ee07fc3ae831703b2068c4f185c9010e562c43793972c7d0c5e2c3858d13c50bb63ae81ff05ee4ccca18808726760764a4785870b890a6e14d82ed16b50bfe01780332c2e49141f242ed878e518214dc3cb28c1081623b858524a211c2101d25b24a64bea0dfc05900aa076a0dcc2a72c920c84a86409380a643ba047c053015d0026004808f0126152471c4093811e0bb42a38375195d023e004858f011e15546e8408f811e00242c185890a5e024c2aa84932b8e395a049c5551cd5023e00485551d11002600484e30cca196473a94cb1cf900261768009011e10b4049400985da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1acc37986f5012a1d7c9ef86df03fe0bbc95c41db815637fc0ed84292b093b6e05582d29db3142c3214ecfa9ea190a762d3471b864f7a756d3e51d5a1b6a758c0170d661b6c9f2877b266a3ec2756c0170e624cd43af4c7f885a0f3425a89790a5e4a4440e881710ae20a46108c7f0abd39f601793f297e7005c5f981a927ce10e41b483170d264ccc251809d11cd02d605a94bf00aa032a73ace7506d22fca73ac439004a1a4c30593149cdf4f9c3808e618b0a10e401283690af51a1e2c085b10e021bec2bb86871bb9396e00b92e29c37152444e4ddf8d7a4b7a6eec5b10ebd370e308843c9b6316c42f84da58d7a535a1e8c3d10ad535d608390fa9a933e3c7e885d11f99343e3de825e84ab167412a45bd8d4616f248ac583122934264d481bb056932b62ad843c985f156c0ca4be18e1647125e8c0ab05a92f0e2c485ee843f087c6564adf855a0daa566c05b2981137e26f90ec87d3092c1f4456d9efe15b45de4ac786f2505252bca5706ea2f0a112c22507412aee55d865d0cd239ba55dd611172d191638186ff0e0a19149408f74940310a48d149bd8e1656f499e49b98e1a2f5c27087969337182411b861e826f0e3c36d86dd07221eaa070c279288901ae09b863b00d620dc36e406b826e266c0828079003201ac13c80e0933718ec370883700d6040c1738079003203861c580e092cb30bc986463d8c7a3d12479cac71576169c56f48dba6ae265a3fcc08722351ee664a83c7190518f656681bb035e405230bd5df17c232c2102c205208a03dc81e420581d203ac8a8413784ea04dc25b820523ae16bc2a78744840b081400e87b88b5f16bc332899b0ce22e522d7c9bd2b1a2ea2166ce470b3a3962120d5ef25d10816102802f0f71081609b818302ee01e48eb93ed09ea18ec082810301a6033c7c8816b02fa18d431e8275096e01ac01a8241047e0b3446d85270ff21a442d786390e9208140ee955512ca375c4798f2b0c2e3bfa3fcc2cd0c6a18ec25b942f08e218e43a487f903aa25947588dd711263bfa4b2cec51d9e000c76590b91d85236e11f82cd0482475c31a863b098a145434885f5012238841b5413787564764028827500d60eac222863d2c46475c25e854911b604dc91c80210069236e22295352a720f8a222d53907c909d6035804f046e280403c8275019e0354a2d84450c6a25941d591f7179e475a319c40511b51116027823704ea36ec035804f046e280413a8079019e0354a2d89b90c66098c4b284450e6a2f4467fc32326a92f46035804f046e280413a8079019e0354a2d89b90c66471c082826312ca111439a8ce104ba282c7c883d323ee2f4465e8bcf253206242ac91d12bfe1a2c168444587aa1112670c35302aa32f426749b9846e013c13a807901aa26e4a2d4cdf80fa020c8104cdda1f241240d890d699ab1cdc29490a10e0a2f3a466c71511992f3e5e78fa289f713ec27c9156974f1a6c5d34ccd90ba13ba661c4b91a9132f63838ca9899a132c01a4c998a7e2daa4b2c04f04c6180c4b24c8d9aa60db464d4c878a6a14fc5b849b9846e26e4131411d823a507413146d7892e1b5c34c8979102214bc2cb8f6a915b04744e748ab8be221442f747f3939e05d4310433986be1caca5b40b391562a6c45682a701660ce438186fb0c0a182c8768805195249549a386b30ebe11ac9638f4106690ce60598a9b054e4eec9ef86bd197902ce54d82a7284a321c52e871d01664eec34c8751111a1fcc6618805063232340d08a6d0672289a646ca9b054e330c4028329065602cc01b88ad24aa32645358c8d29a61872661ca9b01664eec6618c87072533262b7874a99871afc35a8cbd99524952059cc8715360a9c381860b100a32a41c9925505ee0c0c3498c7501661b7a643ca9b115622b41c58389190e0cd413380fd01c1321e54d8cbd190e552c66192550cda289a661ca9b034229b432d8a26997b2a6c1c588ab115a184c302860b195249549638c75196f01541314ca994da195c5134c998cc6289a646c33504ce032c07e9598990f1c2401b82a729521cac191838b0aea38848764c799bba399c71b85311c191fee1f9869680eb1fec6d88074854b184c152869098eb0a9c1684c61a126312a616c0891ee52ffe6d283cb1b852fde06984ae97c333242d38ca297b7386c72d47f7a8921fda13ac27500f12f46035804d2bf523ce7bf88f319052f0609a81d4964b01441f34aff898a149a57ac37514952b067418e8b0c9639ea555d1f71f1901d601d80ed00e92aa62c5849f0dc611cc07e80b895470a9ca064a6f8dfe1c0c32040b988e602e42374a1b8e3216743a94099813249ac93a4a0f897a01b42a4880710ba0eac2754a0b82021e62503c6590ce22c8a4fdc0192aed279e3eb82d493a716dc0ac413f8062007c09f49ab8ce219945a5499da3b242824c7d1e3077214a24a6c0d923ee25324c1d1eb02e9253639b9260928f03949874945897a276a493c4bd2382276a491c315059923ce22383df197e2f4464a47d98d661f6246bc12122b5233638b87111a1d222610c87231a65220e1b680a890d31664249807690cb2ccc72b485d826e04f401a479383c21e4a428c1090045209e2998826853b195414e40098b220022422c71b1581210638688d683fb08a40fe40b381fe02ca41cc4812a510e9e22483a68ba7) (ReplayFast.packedGroup 6 0x17141a79226844b532ca9c805d07a60d6c0aa894d070608927c6d3d5093e4a9a7c0c36d07753ab601086b31d59141625985a30a0a4ea45ec812b028254427acc0211eb1005e00b87ba9ed32d341b68b229eb33dbc3714f5186e22d3242ccf5110b12f6e5ed8e3a90b32e6432d8e708ccf199c32d885919953d4632686671741005e1bc80169d7706240c6804d237903262a98229019139de73b8b64844b00847a58225212132465e98b1c98c3034c2e24bb381a6171a595ca3f06ea2caa5b1d043006929be38684c31fd5283e35886da9283250444547f58fea37b23fbcb630a722d92378c3890de118fe1b68b1a8c1f2cac1b68b5489db410c7c643559ea21b6a192c5dd0db50b7e0a881692796424200bc32320360c9435b84b10d320b7c1aa870d002e1cd4010860f0b2e170413684bf0b0614bc27687068c1f406c19286b70d621a6416f8355002e12c480d87f70cea408c13644ed8c1e13b2192c32305be005c192838d1bc1183646f818689db1c04306885d09d90c9680d94d909620b7c1aa870d002e1cd401090570c8618fc19287010c1618343fb867510ba283c276852f123d283e010858f0dba1b6c7f9914c85bf0d542a98355002e406c2b88a6f17660b7c35b84b085bf005c1aa901b0ae229bc5428bb3141e00843a683230e1a0b7c25f939d1ebd2a1639a95b3150a25ca5d9c7350c7e475c542c4c10756276a537c5890e02183482183e313b5283e2c480210be217bc50786b9042a3eda507c5891e7e17c439a8021019a09e410a90908ceb12c4338866528ae2e1a1aac76f06aa1a6480d86b7192212c231cd0912bae4f2a1aac76f203600841aa8597123e18e21aac739002e19d42ac876f0e6a406ca6c84b1123e03341a7835506864294790905722d213fc338866516e525161678cb705a119d600b87352036008433a80cd04f207fc81d467d9eb219f233ad01b0e6a005c06686750c1a18fc1da8c612ac919d680d8735002e033413c86751356475c31f86f506862514813936527f525160108f3f212208540c48863031919d601086db02a23da2066c64314de190437a9056802f005c7c0901b019a1a6435b84b104da165c0e440cd802e406c06686750392152450746758fc215144a293d507c5005e80d8021002e18e63e984b0802f3e0433a80168c6b1c0428a863e896319c45d94017a036005c34c94d91f0226ac6488a84802f406c4d587350042033400b8155096209e431a863f0a1201ac6308feb0c720cfc75d902698c3318436d4ebb841e04e40c24c6180421b748a689df812a1d9a258c4b1203626ac39a802113be31843708ebb204f0dc41b68671144d3aee1c58f6f01213186321838900423aec36e901a976719945cc401798c2033480d802102aa149403583431766005c7b994f298c3055463044b18a9a12c2542c36d204d12c680d84b10d722a1480d80210b6e3da484882270bee16343718f6f15352a1680d86b900423cfc378c38b212112c62a684b08c6b1c0431a852c8963406c3788f8113560db454290270cea055406680211e7e4f6c2928c61096209e40359091042a3e2409592aa9f0340f47c085432afd3e06297901b0ae21dbc38684bd2aca1f848144a0f804203340aa8807141e09e413b806b10ba061c7c086dc941f055425e87350042312c0ff860f141e160c3e9937ca08756ec276503d86da26aa81dcf690db51dbe33886650a822d9a2b8c021093e54bc2b8876ea0671c44817c59d23e140a61f1894489e31e5c27850278cca334a811c5430cca5322810c1ff212122ae2da88aa9ea70c9c7a9501b8e7216ba80ac37106ea31c2808c38321212c462638b10a01f0dd4054495192a2277a3b7c49f0edd4036055859303b1402e2cb85508b5b300495a45618446523c2b085ac83b7164c0ed50098d7e4242803c4b926a14016168823d196d400e1869206a0031acc36d48ab91561d7a227d001089e112c224903e889f45742279042a00341148b7844d22bd3ffe45588109ffb07ec2964ffb859e0b4c07e831481c3024454d4017802e0382670c01719c126e600b89b8985b005c61647f9802e1fe266ac01719a932f600b8cbc9953005c6544137802e04da455c01711552f3e00b8bce999b005c66649bd802e26f2507c017141d1e5e00b879690bb005c42e4aab802e2aaa4a6c0171299214600b88508ac3005c2b04571802e15c218bc017062d0bfe00b82fe92bf005c4af4b11802e2c42572c01715c9066600b81989ff3005c9334ff7802e414a7fac01729a5018600b80608047005c0114feb802e4a3a7f4c01727b119ee00b867a9fcf005c99e4fe5802e4b327f0c0172bc13f7e00b961a9fab005c88b4387802e0e1a7dbc0172705012600b80489f63005c9e4420f802e083a7d7c01727213e8e00b93449f43005c978431f802e0c7a613c017184d3e7600b91f69f37005cae44f8d802e4b5a7c5c01729993e1600b92c89f03005ca214f79802e50c27bac01728713dce00b8fe49edf005c9634f69802e4e5a7b0c01727093d7e00b93329ea3005c99a47ab802e1eaa7a5c01723f500d600b80348987005c2614f49854e3b127a3c6b327760a9c38186fb268e0dac3cd875e9e8b11248f84f3f894a089c2fa4f3d8aae25e279dce5b277503ee2d88bf101f615ea792c6b30ebe1bf437d857906d24f7a6ffc0170ef6)) (q (ReplayFast.packedGroup 6 0x849a48de3150a09dc17542799bc609e21ccc0170e16008425e85450fc2073c4ed860307aa3faa08ec6710239056639d887710321fac7198330829b1cec43b88190c3a0efc26e411d800a047423f837907310476002811d06b615c208ec4cf002e180c30e805d000a574c39a815900be04741f083ab2a1e09d400295d300de005c385814d095a08a4834414d90de260a08ec02100ba005c1e98f9d0e6a00d40a68f5304ea01bc002811d030a08a4256411d80ba04720acc6030c3a017439a9241047605622b8c4ad2ba513c6335854116d5133ea9c8016895b0db43358b5087330db41cc447f9646194c593406f800a01bc0e7439d99322e2a1cccb510ca62d321c1cb2706b30dd451d435381aa12b20e7c6710cd619645ce41c9990e1fda037c0170c0600840e4805f0c3a01bc0a8cde305d501be39c806f0ab2072400b86030c3e096c30e805f0e6a1c2c010815107a60eac267950f04ea4d54670833f06a606340e787bc82a31ce40378559002e180c0e4861f04b6054439a870b004256cc7ce827520ae259a037c1550392005c301861f04b6017c39a80050e1600840378cd507ee00d47ce8fc506b20d0cac58c4a80df005c301861f0c3a0c8c0374353867e0d4c0c542eb8c060f7453742df8ab2062a13cc6030e6a56cc8eb82790d8d072600b95390c06187402e87350e160b7c0e4825d24820baa0e4c021248201741f08fa32162072216fc0172a722adc01080170e16180c30e953900ba0f4c00280350c92562c45d8ee482b309744cd8f7b2b65054600b80050c0618743859517094d00160028017004205442c48de305be056402f84c310ba27120acc005002e056436d8699253e1b8c01081511bc6162416f8f9d01920c3c90085f30bee165c2978545273a12fc136941d24690b7e00d83dd05be414a175c99b2b6505660028739002e009c0a8815907050b7e6f1870b0042187438086fb09e105662528de300421cd4a6595390c060174849909115f212f42a289d282a3005c002815100be0f0c16f834f02b21b8c185839904b603c417591eb1f5e4c6c85342eb802e00140ac86db07860b7c1754399800a005c0ac83c305be4ed48534159800a054439c8017004e0f0c16f870b004212940ac86dd042a19dc3cc82eb13060e740cc8be107310e7696782d085d74d249a7421593ce188a0acc005094a054439c8017004e0f0c16f89810e1600847b782150f324d048e1936502b20ff41758ecd13063e2210ac005004205447b7801707861c2c3118dcb247a016c10a8399a6ca3e221a7c35b1ea10b7e1a7801682a3005c0a8904f05bd0e0e338865916160ddc51c42df802e001439c80270fa232f40a8894d05be1824302870315362b1ca7642eb8ce2196429d8b7485bf181437d870307064f0c1cc82e9061e12948534151802e001439c80270fa232f491a802127aa15c495e858b1f1a2aa434c852f05d64ed421c91c72016054423f839c82a305442e482dea017514c805826c873b0e740c24cbdaa724904a65953900ba180c39a870b004256cc4a68f9d04ee4f5495e8aa9197a1ac493e920c8fa305543e8504f8066007c12e8dca8fa31ce400b8027000a1f4491a908d0dc61b6c82790b3276a0174846929f0dc61cdc385825d248208ec77283e1047a0e0c23085710a0e514c2f950b3a11a429a827c61d2692413c4ce8e190a5e4162846c737093e260484685e127de47648df90da8fa354e492095390fa21b8c93e8a0f29960174301870b004225347d1938915511f4630190930042127c2528981129a42441fb87d09f8b1c2c3028fc4a16307fc2e24dab8a7e14d46d54b55947e0dc45aa50a596920db458f50a184fa45ccacb50938e6a1ae413c8640818f031c6ad85351a950d660a6835904ea2f5c0c5508d93022674294861d075625327dfc7371f7d253630e932b0c3d001600283790e72253400b50799fe648c2833c6710cb22c8c832c3751471418633b82d0a0b71f5c3705059873250f2827c703209d414e01086230c3e0f747f450498e064122827c6fb0705412611d861ea07b1664731503ba47a471c371502998622dd2811c18b141606227a8d197004248dc42893b887070e0c1ac4ae590f61b8a4cec60713392536013894c86970b9c1a5494d8ce219647a88a3890f7128c84845118ce219645c4438393364dd2002c739002e009ca659539000a0e0c267c05d0c061cd4010894d00ba180c39a870b0042585c1f089810ab20eaca878275283a21ec670833f03150e0e00b94cb2a7201741e980210e6a180c00295b304ee00d47ce873907ae156413a870b17ae32f426783430315001639a80170c06532ca9c805d0e1600840aa80051bc612f42a481c91f4607fc9be40058e72005c1a78021299654e402e83d31f3a1c2c3018fa307ae00140138155283a3f145e7806f115a06dc32486b90706061c03c80d32ac50e0e0f8956280df180c39a870b00423f14288806f2a1d0016a65953900ba180c39a8021000a0e0c4a6cde32b6609dc537438387060d3ea65953900ba1cd41f089810756543c1a7941c8707532ca9c805d0c061cd41e995b304ee0974112d3b908ce1ef2002c225299654e402e873500420d6c572827704ea00146f1964b00690016a9c835b0e6a0084a65805d15ca180c38583e113020fdc9f883830dc64ee400243839fe6) (q (ReplayFast.packedGroup 6 0x2247bd4e018346161c265843b0af9219643294291c010ef637e86fb07792cce06a86c88d131b0c72d868901b22cca6eace411ba93816ae2962890cb383c7028e0a816302c44324f298cb219946fc4633a2f618cc8c2840b22f939c6b2182ce95832b046fe83c707963712560c3c90796369a47bc8f71581398e794857e91ef23dc329865f1ce139269498e489c631bfc38281ff1ff92cce3648f7a886f10dc34a40b18162393c2cc8e3090cb02c473142b396660acc43285991c710ede1db85289fbb46fc4b34fdb886e4c6a3b6c4b50ed919161fb86449e87042c2544287850e3d0a7ecc96726121b1e3638427083610847ec4ecd9d9a3fc48474fc58c162c42684cd0912793efe34b8f43080e40740018fbf03624172588d325162200d27dfd06b080e41b27dbcfb7092612645af4fb797162d6624a8b589eeb0f2c61846c79eea105c20f8fee8c7b2c3c3348c3e8b5b1ac4ad085ad216d0a1e31e82870d8d3e267c48fa89f473e8c315862d22d93e8e894862922653e3636d845d0d1d3e26894840d22593e0636486909ef71a44349808b1cb53dd68c284251fb53d4e02d83e49d4708ac7d8445d88ba12a2719cb8916d240a45d04ddb807600e40014db196c210b45c140fb8b0203ea6d1c4931b9d367e8b6862d226535d63988ddc98b312fc62c83ad0af935bea0f895f1fd5351e1488aa49a0f15648974ce18b0236c266fcf9105a9335637584da83b74844948812b03b5330e7c88fa8997b152425e856a9947368c29c8d9e99330dc453645358a6a323c29c8c9297d31d9c989920120ea3a8a503cbe9140d321e2c187bc888716642214c59897e3162625cc6b06e62f7a5edc37122052f261b68c92977f0dcc0544a53a276294c6284bb186da2c4a5b8c60310812bf65e88d751db5229e1b888a695f30db45934ac786e2289a55dcfc91f5e3dda4ced145122e093c5d84927a74631c2455c09f21212226301899c8c6b1ccc31a47bb8e5e22aa38ac7bb157515162a2892685ff1c54444402b80560bfa554c49f2395137630384dc91af01fc66f435186a2235a3cec3b30f392a960319246950b07a4a89403f865600fa17fc01d05fd003e0f2800e94df0424afc401581060052524ca49242d295eaab87e294a70dcc5e44a498a82150c6024a418e0a0d9c5f84a2f8762016c1f34a2b8e0e0ec427090f6944b0e441c78f74940f330c6a349e79482576a1ddcf812a760eea4e9cca506da35724e2d5371929076e1df81da935735dc1b68cbe929b1a74422492f85d257520fed23d03f923de73c864d1d0123361ba8a2e91770dd452445358a7e14d4651486790ce358a44fcfdd06ea2a92442d015114e2a4a433c36d19551ffea2b8bda8fef01640ea47f58a7e14e46ed47d1834e07fc2bd47139ede0b1440246e5a89215ea322c6f90c891b1e815901711ee42d233bd4df0fe9069638981a4816302c42ce90508c9312d4a4645bb847614465128373144d08ee1ba837715f907be7f98fb6834b1c5438b8d068137026c50381ef034a56c411d44bb829e26721ccd061059d07be04d81ef20ce16343de823a83df026c0f7960b013608ec38587bd236a161c32c86710a222e6c5ae962516fd08ee04d87ba83df026c50381a5813619c432c906480df0f1c5ff4017802e01ba0a6c3992565026e04d866b0ce20534ae9837526b228ea04dc14d2aea06943b78671029a1ce401081ef0c06009ca65953900be378c8c3823b25e61f44002876f119a1ce41b18021006a130c42e809b27a650540d490230a5e1cec43a91a90b761a645aa84bb0c2e0db43728b488b771dbc16585bb180257ca2ddc2d106060e4a165c2cb20b508ee0f7814d0c0656bc0d28de300be532c39c876f004e19c4386802106124ee43eb888505a221743a5836506d2138c3e8823b0a76150c5b8423b8ede19dc3fb41ef847607ba278c89f20fd12c69258fcd0826459a0f7c66503dd08ee0d293b9091a0534269876f0cca19c43638b8709622df438b82258a8640ba0d2c021044a1f4c39c84f10475026e0d2809a89e30534112873900421f4c013953929960f746f1802125e6134c8f3837d156e06aa112c2252aea0532112c0910cca16ea0a6c6490c060894ae986710cd613c45b58c3b000a2cec1ba8a3b043618741df837514761c5c0a6873b025621dca8d881925222e020e7ca57039e0ddc5384225844a192439c80210fa6009c3389027162a1f861ba8a2a8fa354e4a65805d0c061c2c39987d08477009c54d422584761924a9c94cb00ba1ce401087d3004e1c2c002805f061248dc9dc87e120761ae43eb82d10e9608942f583e123d6260c3ff915b06fa0d940c38c270ab1190e9c6864284771924a9c873900421f4c01386030e161d2c55b823b2482479c4a6837d125d1fde3b28a3e8fc3219cb06827a8fa30ec47f346498e7216bc324876f80421f4a324c4b10ede192439c85af0cca19dc0f7c1ef13551b1e0028671166d19de82c8f508c9319c433285f796120dcc59041ef8ce207ba2ddc6710ae32c841ba8a3689bb0f4c30e44cf80aa01640ee44ad841e077223fc6032a1e0eacad9439981fe0b42002c38d00090bae2648fbe84f316ec9b7427786e635ba0e7c37314ad0476654857680df2efc1bb809114d9005e1b983750122294a002c005039e005c002811d00de0e642a982790c06) (ReplayFast.packedGroup 6 0x2b9e1ba8ae69f2f17bc2c68f971f8608a6114954a9f8754bc5e183df0bea1d1c0be86c69f2f54e4371862311f23f727c9c09b2a953dde2d1951d10893d563c783731fad0fae25c83ea9ceb39d4209840b1f2d39d688284251f2504367af8085021937262ad85c098c337246e794111ba12f167bb8bc494c3567453095952ae62f12530cb972b2a30fa4e4ca6113910c7e473831f18c119160168645162138861b481d895733004a0646bf8c0a46343858bf3054e4eec7ed8f9b25fa43b455c88050d7e388473a42e38972169c9a840258c0a0c8415380cb05c6009482e42f58c061c9cad98f5505ea475ca814fada9963dc433c4f8386c23d42726c70b224a4ed4a939349046a4232693c38d086d33fe39a870b02a233fa4d4c25b04b200d249ecd271b4d0ad64d48d09127a0ad402093191fad39267248297051a3eb2724cfc3051e448a27dc4fb22a92bbe89b84f921352966383823d024a3fd23fdca59173e28f43fd8b7894b30a1c5438a5914e62b0c577824d07e609ac886499da692555248bc99d122e31c41268be49c533f2c7e8855d1f051ffe7268d1704d62e0a267ce490ffe38a2130c43d1d6108d611a858d0f7a098410e84ce847347647664235846a164c6874235846a08e4048935922fa4d2412f517da3d60f7c7fa8eb1004d08d6384825f236a09249ac9349046a48fa84fc375150d42768768703006d02862fe91af014220bc40786cf276d28260d19125137b1be41b5451b897a0f541ee89bc886f1c2c5f9860515460a9c8c684371f360bdc87688051fd6388450445158a36145411e4e498ffe392227dc4fb213e13dc84e431581be034c18a517b8c9e28e2736d4e508790a768bd866f053a19a47364bd397a62d2a8bdc29d053e2e72794cf29035653b28bcc0d50951386636d8e190dc53ff6894848722611d967fe876508061a5a115c59d0455130e380918709850fae2cc83eaa2e710e477251718c0a3e025ecc71917b145b625f870d036656a28b4c05d006945862ce85d4a2af168c2ea514d8ba64bd430e45d58baa4ec4a084827904e22428a5c61d0c3e01745e74f9d90f611da1e9c3d307b63e72741cbad0ca23a0a7e4c12d16d93dde606812d14b132467e48f77077e10a4a2e4bd387962d0a5dccc9117a6093c5dc5145879631f289dc533227544fe24c862e92832504422513b89661c7ca55511d8a7a1c6488dc3f30b4656d223ad2e9271a11d288bd583198d363e6c7836d19b1071e0e38d54a22336641b68ce2a10f124c6184c9d998e421c64e4dab9ba20f347084bff8c2a0f245ff4da3a33a368c7334ca39b56328a881c1af2529267630a899ca1f7402434850f980323fba877c0df0d954396359946b0ebe43760ff887aa1b71c542d6c60b0b59307e1f28f53183d2c26a0483731611435e02180e7264d43560cf836aa19b08f401a50b9830205eca054df18b264f0485c47f58fea37c2864c19f026a075a07bc0f701de3f3285dc139183d42e621c8c42a16b17444b250b380664cfa110c2211f41418615382208bef097c2fb4feb854e383a5f9c439006e1c045f94a4da0c20dd4526906095730a9ca0c8fa08d7f0a9c96f86bf1c1d08ae2d18ab8842f085c11540b386e202ca493c4292989229e3329057114e17dc82b8665124d136e1e684da9ceb182c7f54e6f963619446534b0b95aa0dd465f4a75961629d262ccbb706ee2992308c58318b10bae01882ea89831c34ae642ff89ea0bfa21bc611086d0f4626083d08a0b1c6c2824639810e18e2256d35b095912ee30184ba97e72fcc73a8e6e8c5f1c6c317404583c20112008d641002117de2fb809b00420cd483dc3071f414146133907b010a3e82029d64520ba014c00d801f122a30f4381941721d930f621e8036936757644d9903296170dcc1ba8a5a8bef001482b85f70e72026c305905096131994584866d1879199e2a1953e8bef415c33385f70c9a2c2a581c3731605424e08292b2a0b341641d04faf810e022c2bd4b0b96160dcc591411d9f5e0472847c0a52789333625e85491999423630294f90d2941fe1ba8ad6a0db2f5c3f9506b893240ca834cf9b2bed419e6498c81078e529a6eac1791ba94196a24965694f731541ba8a7a845308a42fa506197720ddc5334a8186ea2a02751c37514692eee359940c94d3085c751422b84560662531cbbb14d122ee45d8a6297770ddc1ba8bba85c70a9c171505fa52e251a82ed64500ae099a82dc7331fcd22660b78898a0af4ed404d50518b5a16ba323c1eb0c8d248e0448085019e036449146bd8d7a503281dc35321d140ae2a493ec9c5f388456c85268d831b048484d27a056370267ecd2719f9387eab48dfc9a4f40ec68647218e42343438f8d268e431c843918e2e9be3387c6f8504f9c6a39942988e08a08f266c13f503b8a623472817c53119f9090e13f8c0104864f7a0e4c1c9171a2de42988b6ca05714c46d7502982b6061a813d349013540766fa83cd1b810c7e18f91d0a02b1314aa8500b8e361c647124ffda03a417c0014c39879a30e26e1c6911b861a4a029d64500a6099a7f8c3c707962a827f7c02d07ca411a7bdcf7b1f753f3e01a843b062d1eee2a687ba9ef71c047e74e618b621a1c7304f2981be0abc40241cb83fe072c9e94e0f900a0e4a705c533156901be5608f290cb201ba344ce5b0d12)))) (q (q (ReplayFast.packedGroup 6 0x121c97d8fa90b36449a34fc08f20ee111c22f8a13206917b604790770f6e4b922cdc3ad00a2262a243c48720621074898912726d23f2a270c55b236d121e100808f0a5e0622074c5cb0072166c87385ed03da1fe489782d701d207ac84c8165172d03a6897807d0116023c01c848701ca03a47d4912100c23e142019127075a46dc7da845b113a5034592448789ee121c03484e11825166e03e848700d2023c83b803903ca039c0dd92ff04160b5c3e18ff924ca07d484c84ff27b9151604790770b9606d42a2912f0bda439c3c987c10f6a4b922a2c08f20ee044c24384f7150a13862ad91b7133511e684c8111078111262ae94f6874f13dc27f81b1225d077e37191c70c3d057e9c6815e82e3111c22583e100ae40d20afd12d224e057c0b88cd903be449c2e5912d011e41dc974912b010611e4224817f21ce05b407a8193213240d403288db035a16341ab92ff21e61f043e38803102a0e9c24e86730d3e1b34825913282e3057c893912d02e210640bf8fa882e3057c893912d21ce336497481b1224e44b4895844908f2020c07a85cb011e41dc01c806503c6064c81a808511b606b473f92fe82bf449c8968415225d046e20d912e811f046c893808f10c50516201912e82372f0c0a284e91fb2046c0ba414582be44b40a29129011e44bc91e8b9682bf0514894808f081244ba0a2c08f225e0514729912c828b05147d483ab02be046c7ec817519aa3c0c8eb91c30a89051608d808f1fb233540a2912d271a52bc0ba84e102e2127caf885ae82e3016c2cd411b8072046c81a8fcf1fb21f5c8968145811e108c897411b8756045c84c81192186079c087808f225e33542e58271028a49943e1879321ce05c42138fa8811f3f6466a8f031b1e023c4a3912700b6139c1d5817524ee43dc08d858b08ea47643019324a00710947d44fdd8832449a7edd5fd2261023e66a80391fb2023c2c587729b1f363c8944fd999aa3c0c4374fcf91be3ea27e5c4112251166e3de859a9f8744b47d484231f12144c8974f97a3c6148a64ec403225114d629a8c9c9d0f4dfc08a4e7f85ae424266ace7f02f23ea466a848890c744bc43184849cff33544319127090a44ba66accd5178744a402d8bc3225e363e0bc8d0788263ea25e1c03908222f0a66ac05b19aa3c0c93b8d8f02ea046c8df8603264a2f5c39395ed1a0d363e66a805b07560f8478191b499ab33548968d8f1ca644ba431c03910c5394e01c84150846449c7d4805b00f1363e273912719aa44b40bc8cd988323ea266ac03926be12a22ecc5d90b81311601c84a8978701e47d44b9f857a417a5cbc4111f512a96207912e9337100c893494782f21e5e20f8fa88ee73c0c3a546d58802449a31bc6d5225914262ad94f881f313d49c64039807244b407c8421225d03e601c912d1e0618dc21284171f52449c08180f902020eac9c68f71224240d487391d909ea144c28491310daa17440f2909900ca1dcc16e82d92266447c1b293628ee700e4896847d00fa038c3b98c13088e112c2ad91e322551dae0dd876b23f118de01c912d081644a215fc1e3036305b484c4039821603fc0829121206a3ea401c8297128d00e601c9133020a3ea408490e701fe40d40859121019e3c0c213912f057e41dc3c0848909ce46fc1d5938d00b618dc31884450a1206c23c0cfa90a2b104c89442bf8f021e2c15f8fd6807304147d480390913107c8934485883a3ea20d8cbd70f2d00e60828fa9036244a401c8411225d00e60d891290912042c89082dd020a3ea407f9035007201f407184850a2a0a5c55245158212439c0f281e103c644c486190990bc250541c68bb2890b0424873848503ca078c898850f213112160d891290912042c89082dd020a3ea407f9035007201f40718aa5020a3ea40858297224106c6085912105ba04147d480ff206a00e403e810921ce038c0678f0307564e341fc84f503623dc428985092262426424581e5154a2564729810f047a45a20d8d38d07560fe48df810b22420b7434c81051f5203fc81a803900fa04248738f0303624da484c8515090a44aca6e8fb48a2b078c27a83ab01c6033c55289591ca6043c28a9168836304147d4810921ce44bc27a810b22420b7403180ff206a01f407180d32262173c24581e525fe304c0d681b10ab638bc86146a793361a9a473c87b11cd137e0d184de972737c40484b5ba1521902508c3751479282e2999470911b454c67146bf86421afa43cd159073113ce2c484f2814f0a8c15680a68693363c66c83492ae11b3e1bf8309277248dc7d0934f01fe31d21a4c37f06921b3c50892371f4241849a7483b85420b42367ce7f0cde2e7a342c1a91f9d0e1e1c386b32005143630c881f19a90e7e2869082869333641b98c44845315c45c38b730a6e2e545c38b73045220f441f883b105621e48d4894d108a3a1c5c9869917224de421491a316fa161c9829041172d08a65ca8b8716e6168c1148f6b16b60d244a688451d0e2e4c34c8b9126f210a421c8b7d09721b3c3424349972e2dcc5c3888d10f20d22114cb95170e2dcc2d1952716b614dc7b540f18bea17bc2c6952f01e2229c5058bc3045201747ec42298bea17bc2c680f1114e282c36340f19f2e08a42fa80f10dc60e7c3a340f1a53e3cfc371873f12f21bfc39580f11c1d08a62f7858d0451) (q (ReplayFast.packedGroup 6 0x118c1d4400782ca06b409283b3022a001c8618049226207a40479077022600ec81a912f25f61e7c3d387b32962065484c855b087a117c89682030261059601d8165206906ae346912c824b00ec81a8115009600e48948125015e117c23186d5225904960249131225e44a427b8ffd022a023c83b80072186044c01d9035035a100c89384630b3644b42e685091509045621483a28093012401d8145206901260249127007640d489781150096121208ac049224e00ec81a8039015e06b408a90e703a21dca08ac08f20ee44bc00390c302264bec3d185ec80933c0c217874a801f044c0d789ed25c9001e08a912d225e00ec81a8007226215cca7d868c800f0454896803b206a44bc214808f20ee17341d181ab0362071487381e5009203d410587c324ca52c484c81f5023e001c8938463011600e48488125087d001e07a85cd03ca082c3e187a30f7e022c047907700724bec003800b1cfe003a0d8c1ab007640d42148115225a0e8c89785cd0b2e023c83b899708c611948938edf09aa17bc55641ab807640d40d6816588520e8c4cb814588ca1dca08acf0319920452092c04b1c8200d417b82a480930eb41d98048822b00ec81a845f225e53ec8f18049993a449a01dd12f011e41dc01c808d008200ec87380e70376112c07591310092430c2b981f9236e3fe489384d5022a426408895bf1342172c22388ed0f361cbc4c741158ae6513c0d8844105564ddc4768ec506a5012601d90e7011e41dc0dd80eb225e044c0f085ed0f464bec24391270f8246dc3da8c2e807744bc0248fa91f9601247d4912f083a00ec8934049a25e023c83b8039028a0ecc24d912709aa04948eb91b903ce059427a90990092430c5069301022901268f0860b011607b402482ab21f504960a2808f20ee3c0c07581ad036a430c0f6816507664ba41fc812508d62bfc0d5412587660fe446292e9011600bc00d8127024a149c7e28fa4828b023c0a291270b3607020a2c145225107060479077038203aa225c4290746023c83b8041225e00e478180e703ca06ec2e7932701d6111c2cd9127080610c489441e7811e41dc8978f03007210c422d912709aa111c1d983f9118a4ba404681e722622bfc22584af0b964714b1590e6889744c40479077225e449c26a953515524baca658e050cca37d420e85cf02623ea20f3c55b011e41dc28e85732132430c0f387ac8863478c44784a8874744bc8958fa90746108c89643a3a25e3ea41d1845b08610e8e8978fa90862023c8db8fb5113a0e8c30283de8863107489340eb8efe126c047907701d6044484c877f1f123f0c9c643a9875a23a48f1413182ca439a075c647225a400c297877f077e44b4075808f20ee01440bf90e702da4264099912908f604c489583ad086209041d4443183c601040c995bf088e22521d4c08b225a172c2e891310f36430c249831d80ca023c83b80410072220416b9020826311ec03280eb008201f422583a9012e26843c687890f4649943b48801026247e418e843109fa140430094aa82671dfc0bf90e702da42640f1912d011e41dc7b8813322624ba42e8912b0896064a3bfd12d082e449a346c415224d191e8978421225904ce075808f20ee010428585132262426423e81110f521e2c3d08bd5012e04cc893844709a20144984451582fe439a24dc03911bd11f6047907709ea144cb1d9098848300ec120912d06af116c074851f21cd09061d6848d09ea44a4047907708123e2489780510efe05fc2a483e1206a439c0b68447142642643c6926523f100ee01c803b06ae3f3a01dc0392262090446f803a84830eb41fc88c525d2023c01c8f030a2a478caaa82410ab615bc3058a5908fa44b4254953929320f7a23ec4f5011e41dc01c848d08fa1a3484c864709361744249850f21ce40d40e2938a8d1b023c2898fc311ea01441f04515a5d213d401c844708b6118c896903501d611f4287909911be3f0a287c07d011e41dc01c811103d61f9c9ee82d70f521fe43c58a1321cd00ee7d4835725d213d404790770076430c287844708b6118c8968fc3206a03ac84c81b51d0e025a287c8c5075a4ba4a26860b23c625fc1d14357a5d200e4afe912f084644b48db845b0ae61a320d8c89715b103b604790770376010424690990222078c03484f501da1e8c09984d10362111c50981930f12172c2988801225e1564af38839225252d41fe41b1a13201a40f1808f20ee08040d89127089a064c2e58c44836313d484c808f271a06248949437251103b604790770376039c01c878d0f86284c1ab84470f6d01a60479077022206ec02091f90f52476c3d08f5502610116223808f20ee10a422d845f0d3e449c81a878d0f1e1e2c03e80e724ca1f1402290c300d205b4974909909ea47e2022c08f20ee14bc24681130f260114adb8115036101a6047907700d207e42b987cd09ea143c8fc909880d344a4034808f20ee00e48988ffd03ca0e9c3ca93dd05ae42640fa8ff881d344a401c8f0301da14547d49437095244c407490350a8b21bc4cb44e1880a449a076d1290402023c83b90c3022606bc0f0854501da1f043da819509c252f2076c201225215147d480ed011e41dc86181e1035e00e410587b78b9612a22a2d0c3011e00e4a1b84a92262179c2a290350096075c0574487811e41dc0d78113225e) (ReplayFast.packedGroup 6 0x6c605181ab087206c4154824712ba02242c29449037a06d49ea849f08a616cc95e92cf185a3d2c07e8477271a25cc1c941bd8b7e21ec3ae86da836b028c0d58439086a51240d881b50dc6429c1238245003a16140ff8f850b8e03f4420844508ed06d605181ab087251240d882a9011243720d8c2af2b8643620d5c5850e961bdc1b4938e814716140d587d10f7a1d2ca50809503620b5416780a3054230b443d86de836306ac2c2874b0dee310c3de94a117e61f4498281b105420b2447341b1812a528416880a31f423e4a0d5c1b10b0a15cc0da874b0df202540ff836b1ef2028c25181aa808b011400341b5836215cc045832b03fe0dac7bc8f6f01460b542c287bd1e8106c62c28faf17e651242c2821083570b4416a847705463fd20cad2df0151064e71082d08313402496f4171904e4a120b2cc6304d62c9a0afc605006e096412d9649087600d20a2c699154504ce13580068263180c30e938d0cf1049602e83e2822b12d40ed4113abde3e5a01dc03b258903e605282d081d71fd482740e999262ff4072c113182230140758cf901d204549f080e5061203e41678c0101e9039608a812501ca37b2092ccf9022a4f846088c0501d203ac1b0800700be09fa08dd4cb2a7219e402e9308822b03a483180ea81f303e4089c35d01d503e667c93e11dde03ac07ac361000d03ae6fa8c11180a2d9404d866d0cb637cc0d08dee81d32f246a540e78b0e137a072cdef0c9637ca062cb1b049e2eda05dcb092c1d01160228348815f0bdc6ee408f86e62ca2034d13d0c5a4642022c62b1b3d00ee350869d173500e65a3801586da2c72003c0691f52122402283ab04e201a47d48045002a439c003912b011e41dc01c8f03017644b49c680c5213202bc81a80e5084e44bc01d851f2262111c24181eb08fa143c3d490c30f6a1122057c46900ae02ba062c06901f102ee8018069893602ec8978069035502ee00a851480d30054873817f247a01a2022c7812252005402290e680971d749a740498bca12a2022c17f154900560479077007201140f28015225a012407a85d1206a02ec893804b088e4e2c0d6820b0f864994062912901ce11e2062c015225a012481a80bb224e00e402584472716001c89583ab26b205c2025c015009240d402580631985012e0228015225a174407a80072256120c0f28083011e41dc02581bd25fd012e00a8049206a02ec8938057010a3c0c025909901ce031489982dd01d24482073c015225a44a47c4840902bd03161d591bf23ae1ccc31885191f361c1a025c2d7002a011489685d101ea079401c80c52242039c366804b24ca1f0c92c820c8097023c83b81110176449c025804481d3005402490350176449c02b8f0305c2447c97b944a81cf023c83b81110176449c00a8045225a174407a80072256120c07340c5811e41dc08880bb224e011400a912d0ba203d4003912b09060314073c49d1026499402540c5802a18da05dc015009240d48968419198502be254886f015d005609891270f2e03a405d80150262449c003912b008a120c0f28083011e41dc073844d022a03aa05dc13100d3046c89340158072005427a81331f5201a4838912880d30e9c02240158262449c3cb80692132023c83b80150226430c0fa8124802b01a484c81452242471c88580c5017604c4893804503ca001c895808f20ee00e40b2911f05c208cc89980152652036c3e28087010a172c80b820a82cb01a484c814522420b5c0989127011207ec43591290806057e0b6912e828b00e416c82dd223e44cc044932880d304cc7d4806901d104ce24481318402023c098923d030904c691e80f981f23ea2092c087007239fa07cc427082644bc89485132719012e1e091f901f244a2022c04522620804092804b22590496022912f084e3ea4092923d224d0496022811a81db11344d040ebac5a1e52025d12f011e1054204912722524da40c44045a2620114025804901d23e22025d131008a44a402584e081d33e4481a404ba262178401c84a9088e001c895804522521204297808f20ee119c234903514261e343d192651a0e0afc0b68193213203b48fc84fd063a3ee45064049811e41dc0dd80ea808b080401c808f0076142c0af9413296a011428591d7076a007c01c808f00763dc42ac89152b4e0fec2e180af030a07e481a8edd026501162858039011e00ec7b8800708e2057c237858507f657d201dc50b0bc212a48eb94132bd216143d894b50ab1001e003803b024a3f6a01dc049206a012c873808f20ee06ec075803b000e03a402294bc824b012c87381e5009240d40479077037603ac073800700724ba427a851308fa42643d4876b0f16172c34f84a8822b0194031909902da3ea2024c145024a44b401d9127000e012408a850b080244a208ac049000e3c0c08a85db0e95045608a8fa9132e0124025808f0f36075c2c395e8822b0494896803b1fb9012602590e7024a44b407a808f20ee44c40f285d125b21efc08a804900761b52092c04b21ce001c01c8f03086203a208ac03b224e001c3d384012252142c23e91308097001c0bf803b0f2e449a024d2e9225100ee003808f20ee00ec81a824125d2012407581bb21ce05fc7c44049800e090497483568077015c01c8463015e53ec2c38772800f023c01d9035022a012c0928007224e))) (q (ReplayFast.packedGroup 6 0x1af21a0c2f509ba378c08d432583421b3a18fc42d21064a2c9fb431d839a31d2170c2c5239103c69a793e901e10afe3029647006e0c847fa84372c910ade6968d1c850f09149dc94cb247a48dc35386b9293a1f4c7a882b706120d841438b8d06fa424443d80ff0f7a009c56e8d0909d2260a15bc309056e0912143c2131fbd0916a4e86ce81eb0aa466380f5049e0a1c6628309048a0adea51809a848b2c7c1548245198d0aa61278287198a3e0c07a428b89c60f7a144cddf004a00dc35f815f29f2532a143c66f163d093e1278b1e822b20644158114849f093c3378cc4849f03d41278cc103420a1c3848289236a43fa144cc6f17b64f8c144935901d10a260548c81196210b41278cc112721f4c975852f09a2419c40b88290f96482c30b42878136331a127c65d163d091e9018d26828b051405440f5963e03d466282870cae330207acc1b049e0a249da8247198e1814452828706ba124462d8cc1163e09ac07a4289963e0a1c6608651197d0a1e60d8287048e52d46634287848e0d84663427186c604ca123d57f048e0dfc60d424f8122298a123ca630e72009cae742458cb63302120c303107508ce0af8024844f257c5ad41fba58a00ec5d3419d825a03a20abc2f52a710536184814d277103ee13580cb85e6001a030c5b100c2369404d82b7046602be1bf954a80c308cc1c880cb044e42fca4881fb2922089c85f85810f7601841bf85b102ae02bc37e87310aee2fc4a0a80fa815f524411390bf0b021eec030837f0b6202bc8488105071a1a040ad934282af1bec343824081f70d8c0c2810502ae1874ac740cb8b62204403082271aea0dfc6ee86fd17e207dc8d094150b0215dc85f838f1ff204149a1406181f609140ce8227217e398404985810b620dfc792868714823384a48839100c231d412386f70dfa12fc5158557115a032a123c0fb0d0e290412387090e4a1c1a123c581048a03ec2d8819d044e42fc730809329220e440308c7506fe3c943438ce12b5a154c3f980ba848b03ec3438ddd0dfa2fc41b4869081f7089c85f8ce10b6203ec2a882410de64d92120c0af0d8a377207dc19d0b0216c4ad682270482091407d424199c216c42c086fd0aee090421f4245844e16c40578ddd03ee18e436242418aa604fa0cec75b044e16042d895ad015e09045f8819d0c7221bc982870b2b1d090637b886e8197032c05d42338b0216c4a4885571ffd089e11381f1071e524484842178d3a3dda108c6c11e75082e500868e8407300492182ce83a312fc4c040b98e16223c05c40f18e261b7205cc1d101361c2c05c86fb0416154c1e1861d2c2e083443782110aae552a05cc3c30416154c05c861d041a585c108820b0aa60f0c05c80f10aae2604385870706460d8a078c0b90c3a0f0c10585530c3e26042a683c323d6080c078870b1a16273c0c283510e0d02e6301820b0172080c2a983c30e161c0c9aa854d0ba64d9427842118aa60f0c6e5870b0fba26220f6c31b227502e6304870303a2006c05c862304b6342c79440b98e1621bc10585570c060f0c02e90570692015c303855321ee15342e98609040603c40f6818515b2428405c821683db0f0c02e905700ae181c105855321ee006c301854d1302155c10181ed01e21c2c10885f30dc60d2c1a485d3042e02e40fb95d6842f197451e4211916a082e105820d0df61cfc105820d03da007c30191d9215a03c42f8801d0b1216342fa82030786084482b86230fae43dc0c3818f15b2085c1a28362842f34641ad90a10ff50846105820d03da1c0c07885f1003600742c681d104b63ca2106d4270c3d082e1e181ed01e217c42c4858d1e7e080c3858dcb041a1874105820d0c3a0f0c0f680f10be216248f58f3f0b1a152c3a1898322b650ea105c3e12c2e09744c18187031e082c1b1834d06820ec2106c0f1040607b42f885890786372c303860323b2186c766420ba93a4ca491b420383da0f0c078870b0406187c31187030df601449aa85890b3d080e8e3804f0dc6129403c41f595e62b0c5398ad1154e114454341ed83ea07b401081ff0b923dbc36e86e303f712947d841f98bc21b8a0fac7bd0b1a2a6c3de85dd0dc60c94010830d1ebd07b62da81d1004207d40fc81ed214d07e639994cb0c0654e41e194792932378c4dc41f58b6e3dbc0fa84a50dc507d62db8f6f1a160f0c385909107321d2c17885dd0dbd07b62ee87bc83d34e4c36d40f183ce1c2c07885df0e9503c65f080f083cf17a43de41e18c0e18820edc0d90d95074638591b103a102e614380b90d2d07460e886052c8e1c2c9da861d0dba1b8c25281db10de085c3de858913061e6499485e7030d076e302861d0f7a16342c094f9006e2a6a0e8c6050e16074430e888f29f107469da86050d2a0b1477241ab8bd2177c078409d81aa034c04e8f9c81730d241f98b788147028c2c28d0f0171069e38583f4817316143de85850356069c05c843528921b44aae41bda5062e64620824d19a502e605c8585037906d65308ef6817302e42518fa10369071644981c192ca081c48b41b58356069c05181b5153502e62c284730356028c0d381b5257602e20d3c58508723dec1c2828905161a543498685034e1c0435a819910f615dc04e831e837b0064a438fee836b068c4de824883630f445b141ab835610e40d885732891) (q (ReplayFast.packedGroup 6 0x4064150820e816f1ff44da4001839a05c404f80a501560ac438480b7001a0004060807b00fe020c040838d0422449422090c705920b1c1549257218254e48658615217a4694862828504ae1f243f2839705f50aa63848171039a4494154807b014a027c10880ab0e124d6492b8356842343b4195839104210d5e03f80830102110486390bd058e432c1cb896f12ee25c463f8984839b05c4055807f01064d649f181cd06f60d5c4cc899513264f342ce882f1062215c44893a72446267c4ab832321d90d5e1ab82a886f74d6405280ab00fe020c0408321076a431c1648dca86af01fc041807d06ae275c07487fd079a4c0a1abc35712ee0db4499435780fe020c03e93cd0b3a20bc418880f10ae224422b93a7079a26ec91190ed0646256a154c97b06da24ea111c357006d07364c6836d12a905c60e69304821b05c4a02810c84430dd4451410d821a1134467410d80f611440868a1903270a9c110410d88a205c42c68223010602041bf837d06f20dec51089690e3a48cc50e874b06121be40c98c27013e533c08686de82e30dfc041807f055211140b889dd08a626fc3fe8831112228841bc908312d1114e154844502e2253c9ac8375119d05c6229837f2b7215544d78f87138605c44f04453ab7215541b08f870a5e1c2403f808308be114c4d6920506ea118c8da88b688a7166425c83611f0e56e42aa8453105a209429794b5245e070a22fc453105a2094498892d0b32282ca5a81c288a701fc04187fd234626b2222c2a913e2275c1bf89f506ba25842228f87138d111638e95b90a5e01fc04184b90b4e159c416881b104a155428180e507e647bc95181c3077e532c4f242a986fe114c384845f05524494222445f8e12117c98291250b0a119446988b11f0e0e8c45b44658b0e160c459445fa60a134c2c2837508bd118e7c383c71321117e4aa892d12563e1c1d1893088a7114c50c844d119e161c1bf8a210122068c1bc837b043e25a438e845f143a1b940ff867a88bf288404180812465114e4a7844d119e01ec70081a306e62484153905121da1f8c02a8f9a81fb068c2c3807b00fe020c03e80810e963b847738eaf1f424b4407e80ff0dbd11464a78373124111361ba894e888b0dd445e43f78f4a468c0c8842921390f663ec8f4887030e04808427986e222a2089c0890116036446340afa4320baa029c37f26be4d642a4870d0e5e12f40578053047a044c2c189d509da09e2089c0af00520a9c3978dc307223ef4717811321390f4e80282ce815f577405743859cbe09ac68d40af813648640574327a54a0b52175cae32a9504f647e813312d5015e8348034805300a4175832300ae201c1fb8737097a1c3411e947d1e823fdc6664057900e1c34a8491d88053015c0148549243205541918737097a1c349f6813d057639c41c2945f10b9015e01488070a920554175930725da27ec1d5885d006a015c02882d51ee6061a014c54902aa12f465e931107b20aec1918737097a139c29483ab23b212f438680291add0bae191901302aa152444441a7887a1a52018cb53147a081c5c64029806200a4017885d23d6052c1e981a702f60baa0d3c4c9064e00bc0d343d3803600a401783d285d700c400d844505d5069e0d3939487a71c2c1e9861b179d0bfe764874a8433086417f8e38846f08dc65b440189ea23cc2d18400889730047a782ce88931c7c3918b3888130f9402b82d4849b09441268bf882cb059466b433184a20f3419887ed0fde213428640c588120314652440984a2102221dc96725ea1b1a19ec2d5009e0cf221bc375146110d61ba8a7c845308a45cc44318a6e44fa217c4a708ce4c120cec19d15ad031e1b680c6882b31641b98af48813093460a44018b322b4a1fdc291173d0fe64fb8fcc87eb09ac67943e3945a124c51a43d186061aec36e43c18a6e09521dbc6050d2245c45998878876b4c142c38440875b302c72e43a789ba42ca1ced1030bad0e0e2988940848f1afc1bf8246868354e41a6834086b310e42ec93e686a31c9c39e914d0961095624c915683af0db458c413b964e0d6409d8b2706da0dfc5a8413b84aa2e541c181d706a204ec5b5435197562c9c1b68b5103ae04ac1a88b8b1f0e4ea45bb4255964e29445d581d702562c9c1b68b5104aa2cec18d871d074e092caa087e910520c845d1839d16be0d445c592c126b22e04b0f8b6a874f0c845d18351073a2d7c5c5953925824d645ce8b8116d617fc2ce84b5085a4d4212ac35d04a90e768da92030e122e541c1c6651751075e0eb9359070509560028ba883af2c9c61d83a71752075c0028b3a83af2c9c1ba8a3b04362dac1a883a717520e741d68b770e2e1cec43b882b10322c9c5c5837514760dfc5d583b50b2609540eb81a317010ed61a887170e7621f44218b8b16be3edc33390330b2e3e9c5c043ad8cca2e5438b873b10ee20648f683a9877e409a1d3cb2706b22dac1d38b770e120d445c583a917560e8c8da8b5e87532be45fa8b50874f2c9c7c38c3a8467591c11943878ef60e1a1d1c3c7210d01260848048834b06943904399aba6338a01ec03d1a8d0e1626383b6823b3ebc08e43578c161a221a8cb2706b20d441e78ba886a70d842ab856086a30d642c686650f7a2e521a6c6030e16017c106905b16220c8c322434ba1b616ba1a2cddf2542) (ReplayFast.packedGroup 6 0x3ed485342218436178a066c7d5049e0884392870929b24baca5a82e9019a53d41a195eb0a0e39f413d40cda5d61adca6c8ed90199093e327824e84e71c943848df6849f09cc65a824f184909cea9187250e7e09cc3ea870929b21adc37087cd0c6a142c76742738faa08840ff94d8849f1f5412787d30441093e30a94a0819b1c9435b80cc844319a43278b7e84233e4419e4209aa8e32ca0f3ccb92a8a2fd40a441cd817203820e1cd131c8604cc5be41b98642026a0afc66b197505265c281490ce2395a0a4c14920c612820a4cb850cba393a086c1e5037624dc020836f253503f60dd87890f7e0822061c7332a1d03067a88741296a1bec06083a1060e030c3cc861f0539030e06083a106020c1ca5a835d1e9e1d0437d86ff0e52548c7a893ff280603f44e880c3029204ac0c2941506d503f637d87292b7204ec086829e8187001c4e8828f02923e043648fd30c56219433783ad1c5a4ea474040c186ba52d47a880fd05e6057c615813b018652d41ae82f3185656e429787410e52548ca0180c116d22e845ba85051711057e01082131fa9043630e842f06a103f60bf95b8818756e40f3829e818330ac7a88655027502fe39687250cae0d2205bc7251c0d02d67e48b2881030d243ff82b70b3234340998b7880fb18b48b5407b95ee2bcc34e8afa801b0f34981961880170454648883d27ad000600080050552000400586530386182c03d9057041a0d1400680b511fd0036006807d00f60a2405a888b0552525c34c8aa311a901ee144800b0002003403e86530386197c44582a91222377c96f8a471405003605a88dc801702d446e80b500fa222c154808100f6525c9118699001602dc55181cc801701f443b8001234e1fc41548673001a002c06180bf01821aac42f92650f9e09cc9a98336816f000432688ee80f7000403d8659038501ee05a813b016a01ec3e988fe8107378c61e407d821a084403e882b055202041ca80012aea093c13c921901ce24c41fb893280ff08cc0dc407d850a01f407e882b010201fc05b82a900f62fca03fc08300fe20ac3fe82a9132624ac1ba80e7116103f604080fd01020dbc4848903010601fc41587fd121a0aa41ba8df1114501f603e810d010601fc41582850ffa057c154800120ae229c07389d882bf111c040836d10560aa403d893b02be0882144c36f010103f61b7890a80fb202c03e882b01fa0aa4040836f06e2242c07388b2850b02041b6892c84230db4040410d81020dbc1b6890281fb020405bc36d04410206000866b010204ec05ac671000102060008005010202d405c80b70002196c04d85ad038502de00088dd11d61c5c9fa40b58002199433888ee810304341088081016a02dc14280fc80fb020c03e91f2850b199400040fd800224ec0518375118203f4700809a816f21dc415800100fe020c1428665016e2762142d3590002199417d40b5800219944ff408190ee214c4058379050a020414482c301690dde2b4944885870004051823301350a260008739051102d643b882b017202041438377016a4d7c161437780fe020c49985630b3a0dfc4aa42c39016020c03e83751162124c22a40b590ee20ac03f808304420dd445c88b2810320ac000873905120aa404080a326be3d9411040818c0a000439c82890e161d2c03f807d010202d477288e30586069c2b7901885873b940008739051202d482b82ad0d162adc7fa94cb133a0da403f807d203e295c81242a981360002144c37f004d0a164a4891d010601f404083751196480c19089a3142e115c34183bf0bfe532c0e1422180fe020c1424211821a08441bf887704420aa4000866510ea46a4144896313fa280c38b82a70ea2450416142fb91820dd449d42c38d3258140e14289844221dc15486cd101601ec14480a9048e4efc495428985860bec385822110ee0aa4405808300fa0a24901886f064227ac9d0899e85131b3403d83771ece1b3403d828886ef1b0c1abc2a7048e0eda161c2fb044221dc15482c306ad0bee000860501350b0e38582c310de0bea1abcaa301510b0e43b880b010601f416193a106ae0bee1ba82fa86af480c9dd899e85f72a8c46442c3954627aa154c0010cca214c0418081209a1a0c375837f14062554385882b00fe020c2b289e106ea449446942218002199443b885301060204154904d04420dfc501422185860bec481920304410bee1bb8373240622a2161c00120ae092c429808101064134161837f12490b0e42993cf10161f7c041807d01020b0c369837308aa24aa154c2a9177e246a154c0010cca0aa4488870b10ee20ac03f808305f624343fe890b06ae4d7c4844357810601fc43b882b0ffa242c40593ab13d2243a17dc70b10ee202c8b989092756223c48742a986e623643368000850b24b43fe893284230014000410d8002026c000810d0cca25ea086c929050a22bc1908906800300040868211115e0a161ba8928842300041b6827880030004108894e84af3d246ff91b484230434000836d130d000608683cf000107361b788d4800300040e6836f120e240a0e6c001120e24a2000d527000105c62e087db291100060b8808300fa0004040903706d2235a0b8c171039a0a9c22041cd82e200043f1819b06ce1c242208e6d18ea1cac3928c1882e3000403d807f00fa02042c381a303b2))))) (q (q (q (ReplayFast.packedGroup 6 0x12c040920b01e2043c7c881cd01b60b5404d83630f320d248378fa281e3482c28581830186026c1a48fa3034a43bc83790911f220902018d20b010200c4078850b01860982078c0312416012c08780db06c630ac0c683030f21036e02f870b01e100c6087804b241602042cb805f0e1600c406d836301e31ab4191914b02aa222206dcf99031a026c59e814116521dd45d640318a5e020428580c30096482c01380810b2e043c05c8031123e2d52018c349171a2eb40188bd88103017c38580db06460204356914b0c06181c38091d927e1036e02f942d021e020402580db2a72187c38086fb0c0e046418191d901e1046616791d9054203c63c8852c81b7026c040804b0172036ca4f834d0232527c12d804b01e104661d38fec81b7096c02f810f01721c2c18182c51c1e1c1437f87030c3a046406883ab039a14b4291816f28d205a40138349000e3e8c0ed80db136d034670787030dfe03447f34119821e0d34068c0d70725020608780810c3e1874068811908fe1bfc3938735271a0d8c003809b27d21c4c7348c2b051a48f48a8840b229d046608781190102083430e861f009602e4619934f023e048c1c98c1904824ab4370412381ae03c67cd80f0823f30cc05c83a709521b6a08cc0810c3a187c02580b90e160c8c08c8de3075e0ec4a549321068e009c2ac813f204504661c583230d5a083430e861f021e02e438589a902460dac0cf8127023e04645558225061641bc16582d082470b8430f40d180be4dd402f942d0c3e09d430e805f01721c2c35683230e6a50740a88ff717ae048c94c94b505bd0206301804b0e064d3c9f480b90e161d2c85386dd1ede1c4c31184671fe5012e02f810f01721c2c1e8838d0e96026c02580d10e0217e438186fb0c0e180c9f4827f056a1a6409b8391144a3dbc8ec86e315ca07bc07f82d505a226a41b4813d03a24d64af581f506c63374040800683a302e45e08594827b014c2968595022e075209bc0b913c50346025809b0172034409e89e3004204da09ec38d021e0bb4a91872f07220f4402f827b041a187438594d9069204f411a8f6f1fce1b8c1d880ff06ca0b42068c04b01720e442e1810f0136012c1c8820d0c3a187c385874b07a2017c05c94d901a21d7c0d4937108ce527c84880ff05a20d9438384c326a906a61c88f5881a346fc068404b8e161d2c1bb804b050e0742025c6fb0e064fa415a86030c0e1c04960839100963dbc73186e3035226a410a42b58dba0d543af41d1871a0f4402f827b0c3a074435b864283a31874106870b0e96161496084d306ee043c7c9872503a20f84383802d1fc20d9c025857e850f40541b3887e848b21c40148e84844b1e64116818483b700c41a482b704d633c41038a86834b591c0ed410f869e3d441b08343246e0bc49dc837f293a1c2c3a5810f08ce21eca65934921dd043e3858343246e0c249dc837f004e0854164874b0d4e123405c8287034a527415882450b2a17ac25486032996528c2688de309d204141a695b313521c3c08782b51656089404d8a10844b2ca41128b1c86870c2416880b90e164ee496e814c834b1c2c90780b9029a3d441ad839b246e4b0426980b906c20eb4a9c8d19034a3e4438084c5099a18848ad8342875b0dfc1b492370e16483c269949d0172096c12c8ca9034a180ca63834d1bc215fa0d2c37f06d21c2c90781a50afe1a2c9a741a58466012a0acc605054e531c98d4017802e357c1b68ca6802f005c716866f16e9005e0ac83612b72155c0d28e25194e3d441ba8abf1c9a005a0d2c66916e905661a481590cca38920accca702b23874385837510de2afa0acc159194e0dd49ac8abe82b3329c1a48dd90a7e0eb47128373182e00140d28375157e480c6d690570496056409583211c56086ca8d96251c2d0eb63328348870f18141d6435f86be026a0d0c1a11aa619bc5a143458c062ae432041a183420d146a7435f86422a2a0d0cc6906be35440d08bdc867f182cad090b70d621c2497594b513e642ac600833f0f390d7e3398b4306be026c6aa435fa5d652d41af854f026219a46a643458cba2d0a177c52f12f20d8c0e4800706920adc13582aba05e3432130c09b0cba0d2211ad0911f620ba436e41e983d21b720efd433256507368e388f90c4506ce1bf804503990346396872506921cc439783631dde3e8c0038757010201f204ec61f0172471c84981de808b0dfc0228a0511c602741eb8c8704c102760228a0511c62eec30296470c424a8402c81b3087a163c06882ab013a1bf418790e4808b591c3598fe1177618141a28621046a0bbc0224345940a238c3598bbb0c0a591c38580450e5e54941ed82ad1fcd01161a2837f00890d16b2386b31fc202e42ac40459d5a591c3598fe106c62eec3e991a5140a2fec0228ead0c0a1ce41b193e522b22fa2177ca0511c6591c3598bbb0c0a1c2c397838d2a4a1d7c177838721ca0d8c1b29201098255441a28516875b1c2c1538037048e15d4736437b8a8603a21a2c70b20d90d0e0ba8d9a80030004985403d800200f219ec00124b90cde000895886030004a2a42fb80021d82161d0b7276a1c52154c49917d90a7e1e6825106621bb437786191562136a14ed60506910a266e88daf1b4e4ea46e042858792451213cc7411ea21bec30f861d041a490405183e0849f) (q (ReplayFast.packedGroup 6 0x30c07587390176026c02286050e164d249da820d20923b949508575236a53e2075c09b0642377cac840c381360114359877b056902fe073825680c33dbc03040b79a760db464140838a820dea030ca5f2121011603080c306fe0114379886f15350186041872501361cb4030958e810702dc0228083093e524c36d875714d21542041c7310136018405f87250e5a0d24091872f01062b043278d2103da389a05fc72501361cb41a480610c9e334205bc0450de621bc392809b05d6018603080450e4a02e41cc8d0b016d018603083c300890186022872500c202a46858af080c31c9402280610e5e37ac39683490e621c3c07885ff00c204f4685909e810733a404180bf06fe0d7a05fc0450106342c3928ada81071c943968083069237f43288b6c810719941bf89c4808b0dfc04181a106da02fc39280830cca026c3968c95192e01143298398810702fc39681190d9a04dc62480bf06fe199409b89ab010602fc33280eb026e0dfc387873b10ee20ac40c872f027e4a441b68126827f02fc332813706ea1cbc09f8e150eb62af209fc0bf0cca04dc38780830e7621dc075813f1032355a09fc37f06da34ea09bc0bf0e1e1cb404181190e7621dc40c872f026e12cc3298016823303ac05f866506fe026c041872f0232054409f84b302e20114433417186fe1cbc25989d282a30dfc04d95d3008a32cc638875b21d504fe04180bf0cca03ac08c836d0e620dfc3978c6706fe206426c812d027e35ac3ad8a92827f0dfc04d80451ae21d6c54c41198e1e12d408c873b10ee206409bc3a909ad046625a837f01361cbc387873b10ee206441584d70232049c39786fb06da574c65286b30415049e69d8d5d0b323d148d1411986fe26aa075c0bf0cca0dfc041872f0e1e049c07584b502321cec43b887d103220ac42184d7077e26ac25a81708233020c05f8665024e03ac25a870f0e7621dc40c84d7077e04da075c37f013603ac392813f008a55141cc40458232011209fc09b01d61bcc6598375236a2b22093c0bf06fe026c075866501061cbc38781270e7621dc43e88191056210c09f955f09ae0efc0a8817193a6110c4424151817e19941bf8208827f1c3c3968083017e1cec43b8819013603ac3978137077e4a448f686531c2d049e05f837f013603ac041872f0e1e1cec43b88191c260efc0938137a04e02fa093c6651355030e37d80c2824717ec2ff8e7281d71bec37e848f0eae4f9a05fc725017e048c1cc812701d6046466840eb8e4a03ac59441278e4a1cb41a48b290ca206cc66841238e4a1cb41a480bf01e3195c59440c38eb24eea05fc72501e2030c05f8b8c8187030c392837f2c1d030e07887250246049c07880c30e4a1cb41a487310e5e1c3c37f807f0eb637ac09b8657174904de34d85ff026e04f618d885b10aa530c32b8db0826f343468b83eb19ed049e07880c30e4a480c091c0bf1421047e3598aa3008903c6061811f0e4a1cc4697813b0e5a0d2482380f0823f030c0d981198e5e3d1c01640c381861c94063c37f1b0d030e06381190e4a2db43978b790636020c06187250e5a0d242fd870f1185046639280eb8e5a19441a440c78e4a1cb41a487310ca22cf2061cb610e4a1bcc1ba91b51479020e396872f0e4a020c63c80c30692031c3258e1e818f0dfc392872f0e62030c67e872d0692031c075825904fe09c40e440eb818e1c943978731018633f4396834903920d8c2258132818f1c94b0780c38e5e1c9429a837f018d020e39787310df6020c1bf809b0cca4f7c33b861f0c3a01140db82be81071cbc39281c90e62020c155872d0692030c075824301e304cc1bf8362818719cc061802d0365030e397872503921cb41a486511c3d020e397872501063964398872d2c0206cc08782ee81071c9439683490ca22e32040cca3127901f6871840880631c2c9078232802336ec04081b3002202e40cb807d02e2020c37e86fb0e4e1ca430e8e19128600c2041c07d0022065c04081b301721d0439f8fad05da171c06f90ef03d101f61b08011032e02040d980b90e8252d437e86fb0e52475430e82790b0600c2008c0f12b7204640b4835d24165054a01808106c21d0437d861f156e1874106808307c2549c0ba80c3002206cc13c813107fe580405c80071dba036c03e827714d90466078940301020d843a086fb0c3e2adc30e820d01060f84a938175290a482c06181cd2b720c140c2821310f60d42078cdbb018602043b381b31831036e20088f304562b12061c08103661b746dd920b02624d3c04086dd0dc606cc6dd920b0262030c05c931b0c0a4d248db843901b656e461981de81b71554a6340c3a59e1a2c7724083803e49046f184dd1b950206061870b0e960204016858f0b06020a06bd35901031c2c3a580810187181401640818c3a00b40ac8461006d01a6034862b0c5244d2018c24f0bb100b6025808101b600c4061870b0172043c02f802d01ae180c9ba40d780be187c1a6827d07123bba016c089003200b406c86ad01a2035a06dc10f1ca2043c06d91bb25823e5206dc1f30172171406d81f3021e02e49608f6f045a1b841a6906e81b707cc05c85c681af035c2e340318172012c04080311bc1030e05c8de080630204025810f241600c40788f91039a036c061949f05a20d8c28e834d259e3aec37040c38186) (ReplayFast.packedGroup 6 0x18e031803d020601ac0aa81710d9a004c3a4870b0e1a0f7c23483ab271a111c87c8f5321c601f414b807500e63af47688099021a0b5c5378ef280eb3bfc0b98ec280c700f40358013084e3c5201ec06302aa05c400987490e161bcc37c87090e1a1bdc0c0803d07be052c22d8469093e15dc44c817b237e0eac93b81dd2b4201f400e8f28807b01ac0b8815500c6040c20f818100261c2c384870d1e223bb401e8447093e15640b784f502f63b5c76591f90f52476c3c587851426319493f8eb71df208dc782403d83023bb40f280131e2203bc384870d007a15640b784a909ea05ec76b80ff1d963adc6ed91f90f4e03f201ec1b5007a122c2418f2f1e4e23143589554807b060477681b5094a004c788803d1e5e008414b82f7212207dc77186af1e4e157403a817b1d9500f60f280131e2203bc38582dd007a3be4859854d23ad040e03580131e2e1c2c3868413083e0a5c79a8f2d143e0eac1ef8ebf21c6111c0b34063832e3bac791816100d605540b8870b0e1a063c08181e500263c3c07780630e921c2c384870d0ab2058c289815328ea0bfc78d84071e320f7c22d8447038221ec78e8a1305ae44043c4418f832e01ac385870d1e4210742088f191e3604fc0c7419780d605840b484271e4105ce384870d02e50586035841f02c21ba403580130e161c347878f19143e0eac1ef90e31d6a111c1fd8ef682cf2e7c780416180d605540b887090e1a0584af6817102aa01ac0b087090e1a156479041618e161c34081c49f07be107c78c406b8e921bcc384870d0dee3aa40b08e9100d63a9c29384f91bae3a3caf681030be101ae0aa806b0e121c342ac81670e1a05c43848559093e1c2c1ef8e9f15820ff4974818dab42026a035c1611d521ba427a8e911d3a07ac0098e9b030205ec7498e8f01e64f743d78771249e004c74d81710d9a1b7409e86250d621ae431d8e9700d60b6cb17926f05fa3a5474c82b12759059e0b8870b0e1a127c1ef81a482c33a743a487090e1a05bc0b381611d4e17c474781739bae13d4af6415582e2051e00986e2820705cc74e40e38836107c753409582c23a72039c70d0106094a035c013051e0a3474d402b80ba004c385870d04be42cc9bd83e708d20c9a009c02b00261c2c38487150b5e0254358809b0c7900ae38587090e2a01cc015870b0dea1bcc38486412af64ba4347806b0b5e026c04a825f14c23a52035c10300f2007c0354073836e581c015870b0dea1bcc039810b23ae0ff401980e30956025436c864105ce4a349c985f7028d038e38581b700561c24974870d271a109c0d985592b4616ba039c02b036e4ba43a48073032e11d2039c07300261c2c38485af012a189a039c70b0e120634386802b0e1201cc385844707be1b1c2ac825f02aa02347608a61114e038c3a4821d12024dda0dbc1b70826109479841b78e161c240db85ae83833c642348eb4836b01cc0d240138e160ac412f80128367107c79541a5834a226c75041a5880a104c74f4197943e11ba009c1970562004c0aac70b0e1216bc0d982c3013629847598efd1f220b02009c2b100561c2c38481a5027a16bc16186d9013655ec530938d002605520d2c70b0e121c5408582e506261b6401586f50de655ec32092e9047e51020cbc2b10e161c24046819705ca06d408581a5062606de36c957b0e2906d61588197036700ac38586f50de61c242d78715141e570c4ae8432834b0b94b03802b0e9211d48eb92e910d60ff401995492b420aba0cbc08d00561d24385870d032e0f7c23a81a5082623e474c82b91d29065e046802b0e92065c0d98475080a06920d9c02b0dea06cc0d292e90d2a1c2c384870d01362b020d9c403080e0ac43a4870b0e121c3456088a703660ae477f8dd51d2906ce3a48f0d1baa3a620d2cefb05723c2a0cbcef905723c220a3c35b028e0c1c1c040978e161c2433a82b2805700ac04b835b00561c2c3848005028e063604a85ae828f1c2c384825f036900ae0b8870b012a097c09e86f30e1200ac77b8a6112a2026a015c13d0b5a026c385809504be1bd437987090e1a29840a38efd0db2190494688370056055674a841f1df1051e21284211d2a060c77f40e39e3e109474e4097812e038c04a817081c7038c38483630e161c3412f8ef714c2011460c4097812e038e4ef8314812f0ba419984f50e1605c404a9393253a097c900830f262641d407181552c7e051c7468e951d263a44752804312ca07040f1849311f6025a0a3c171012a4e4c900931320ea58fc0aa818d253a0ccc3a481471de2108c779817b095a2a6a0a3c70b04be4a749c984f50e1a065c77e8eb31da6108c20c81471dfe3be43d4817b07be1e2c76184471425065e37b9201272658fc989870b0de61c243868a610382020c4498fe5027205ec79b8529083249dc795418d8e16097c3868eeb1e3e3a7477b8419081a070478c8f1b11260f7c1d58c1e82e31c240a8c70b0b5d041e083822c827f016c93b413d8e161c2438a413782f205fc7c88edc8017167400541278c061c9c1ea851b05e903ee31280fa8247044c1908356823f027c3784119855203d2078c10f00be00b401282bf269103ae3088f6c808b026c05d837f0e720bac1c680eb01760dfc08f9647008a0ca41c38a9a81d70dfc05d8605276a187415f8a9a81870ca456f40bb86fe))) (q (ReplayFast.packedGroup 6 0x539a04bc0390056199458540838cca2c2c041837f0cca4dac915887523520dd4541806b2106004a035c003241d00ae332837f005601aa03ec1a3002501ae3388b98805700e49ac8083000600e49158875235221dc40c803d0cca406c01591251b7a03942d58012807b000c8da4039800621bc00180150cca0dfcaba874b111e162c009936b0e2200e45579615154100e61ba80148057000c18489b3224a004a00ac6650ce22c82009c0390056005400980111ae219bc5a34013800600e40158015002600f424685b91ad2124c8da8d36807b00ac00a8d6b002a00ac5a3803900d60684905803c80d7005401580390aaa4bac04b403d800600ac00a8d59007203340a480131eea21bc6b4402b8176026401c95b90a5e00aca018f8701d2374c01e84930c5e03340a4402b80d6038c01c8f8716de00e41b08f8701320f1c26880bb088e56e4297807d1aae206441e802b0d9a125432a84a701de47aca5a915b1c7a4bd48518f6b01e313fc8b3402b8176026401583a316f500ae01c814903ce0334015406b8176026401c801300fa34447c3821b06c234041d08d5707460be440e881902921ddc41e80cd0dae01aa071c099078e13442238039002601f410d83610742038c1ef80ef061252d412f82f303862ee488940ef8176026422384a722be124c24a8e3e81c700e403e8011296a0bcc003826b0cde392a05dc03906a6004a04cc03900260d4c00180990072004c8da8db31b4202ec0088db5019a0f2c0a480e31b520d8488e94b51b6d038e7c380388177000c0098039236a36e47c38003002646d46d98da906fe10c40a44099807227bc00940978ca235b200ac36d007200546598011197219bc58e407d9b7600e203ad285142a40e200ac669002901ce08f82668073004c01c814900e64d6405d403980fa03bc00980390e9a01d41588027273d01d6077807d012e551c04c8074812f01d407780730136004c1908cb280eb03bc3a680390026009c611403980ea01f401c80970cda01ca04bc0e300fa35c404b91de81c7038c077c66500e5038e104807d80e6199403e80730cda038c58e407d81c6004c1bf807d004e32e2071c37300fa01cc04c801306fe2c14013866d1851036e001886e813301cc04d80978642004a04ac8e108b101f6001801310de2f1c5be807300fa19b4722407d9c7601cc1bf814900260c249ac8de50a7e086c82c4075813601ce0398e470cd22e0a039cb831232004c190802d0cde3952037c6990d420a72035cd1300223452031c003236100f6a0180e51f0e0d84a018de51ba60044a5a8de91bce2fd41e08148805700445be401380260dd41b88c6d149a00ac659810f1972057c0878cb9126a0d741a094db163900ae0098375243d004e533944700562b441b08a67288e004c0158ad1007a52d4565403d94fe28cc1b080fa8057004c5268665159203c4567866d1465004e533944706ba001456840038006004c36e8170800700ac009803d19be000a01ed6350055000e0158f91005600f40bb816b030601ac03187490e121c340ee806f000601cc7748eb31dfe06ec7058dd680e7018c385870914c1000e0098ec31d8e0af4001406f80561c2c37987090e1a1bdc61f8c0d178a0f2c7688ecb0a66014493b8529183901ae01e817d0055018e01e802b02fa01ac03185970e1a011434c870b00de09b4335809b0cca21643588e7880df14ec6eb406b807a00ac0c181771da21504385870d0cd6026c33286591bf61ac46fc4063807a018c035802b0e1a01cc04181771da101ae035802b0e9204ac7c881dc80d7018c3868045007a00ac3a4870b0de61bdc041806b00e63ce479b806f1dea3cac07480f500a2052c1f2927702ea00cc2918ed1023a04b406d4073830600aa037c70d01061c2c79b8ef501d20f2c585406b8e1a020c022803d00561d2437986f7020a12a40c1816b1e72149c04d8359012d018e01e802b0e92060c2f8403d807a1c2401587490e161c340318f1b081e10142058f211e323c7c0bc855902fe05b41ef82ff09ea3bac76a8447038247e49bf8a1280c700f4384802b0e921c340318f190836105c7908f1f02f215640bf816d020a0bfc27a8eeb1daa12a48fc84470f521e2c5098f911d69018e015870b0e1a589a01ec70902a21c2c384870d028e127c1ef8f1900de2b04358809a805700ac213802b02e205540318e91007a127c0b980951d1d00f60318e91005600f40b8870b0e121c341ef8e9f08062b04750931d10e60632031c02b0a5e050403180e31d3d018e0aa802b0a5e05c438586f30e121c3437b83df093e57b40b98529027e3a3a015c02b1d4e018c0d2813d0e161c34015807300d63d6c0098e9b05263a52039c70b0e1a0f7c009817108d21b8a035c70d0e160f7c223802b1eb63a340098e9b02e21b3474a82d501320b6c16c82dd1d2e3a6475586b112b900ae009870b0e1a00ac20f80631e2a3cac1ef8a1f0756111c75e90e3052e2e7c77f4063807a05c400981f90e121c342858558805700ac385870d07be06d2015c1b5088e004c385870d08263c4c0aa84691d7200ac82f82b1057a099477d402b80263c4c148802b1df500f60b8870b0de61c2438686f702aa01ac01e80630a463ecc1ef849f2bda104c7994063807a01ac0aa81710e161c34031849f07be01ca031c03d00d6018c039c4270365) (q (ReplayFast.packedGroup 6 0x1ccc1b181cb048e3414144421584f616f413b4203872208d20f8c369012a40340f441ab821e08dc153802d0546022404a813f05aa027c378810f04060d8c816828e827f0b241318059027d041e06d81e8812b07c410a8039020e02540d5410786060c2c087810701ae528484842158dc6527c42886dc83d3043c11b41a38346082a0d2c1a5029b0db40e0410f821e036ca4e8309277248dc95e92b7094a0bc41be9090821f0c243718009021e07a412480c70612085406185fd246e05349598699053203fc33f83e91a3107a618486e3094652747d04009869e55d418486e309a6004ca4e8309021e123410a837f00720df40f48211052e03fc0848d19064e1a948598f41270e0174666821902b600240c3429786124d7c95940098a5e002210ad49d06490026354800883d34d6407a837503d9068e1b6821481d7030c1e48869002612fc0d180ea82973d5c00940c38186220c0f44005800a052a063c005018d023e002808e80df0014037428f800a39a2144c005051101ee002807a816b001405a4219800a0862143c005111909ee002834884f300146304277800a3a0a13ac0051b5509c60029110838f00140e3426d800a445a132c00511e1098600289c884af0014b1c4253800a4072127c0051b4509260028ac0848f001415940bd800a02f2121c005067509060028d72847f0014b07423d800a55b211dc005156508de002954a84670014468422d800a288a115c0051c6d08960028e22844700146bf4221800a366210ec0051b4d08560028c8a842700146d7420b800a350a104c0051b9d07e60028dc083eb001451e41ef800a2a9a0f6c00515b907ae0028af683d300146ca41e7800a33c20efc005171907760028bac83b7001460641d1800a31320e6c005186907260028c4e8387001473341c1800a36720ddc0051d1506e60028dd0836f001471c41b5800a39aa0d9c0051a65069e0028e10834b00146734197800a34ba0c7c00515f506360028b6082eb00145874173800a2ca20b8c00516a505be0028ac282cf001454340e5800a2ad2066c0051c19030e00280e50026030c74480cd01b6399483981671b9a124c6078e09243238d429b95e7032208820b3c03d01990396054800501ca2bc20b0d273159a423a066c005201e2bca061c0052a7a02a204dcca10025020e25f8012808b4cbc30590b3187a0a9c01b907b128a030c2b780388063020c01b83b9006e0a9c0664015ac8e091a002c671000a00c400a83c4806300541bf89e6802b026c0b38321000a2cac022838d002900160b38161000a00c404d400582ce0584002809b0026167455186990a8609b20b0c0050b9605840b78013172616ea0b7c0050a8605c20b0c00502de14fc0b08a55002505860b3905704760584288416f82ce415c11d8173144e05840b7801282c3161c0d1816082e708ec0b780131606059c82b874d000a172c00a84bf22da1cdcb0985ba82df00142a1922b10fa210c0b385cb0b3a40cca9f83e32b622d5a0b3c1670cca05bc5cc837f0f0505be0b780050cca05cc009891f0b2e168c7d38b7282e705bc0b8ca55000905be00286650a7e14e45b3921916e5059e332857082c306fc97c4005800a19940b38b2101ea0f0c0b08d0b0b75058633281611641059e3328167170e036c2b8416786ea0dcc0b385bb1a162c1a0b3c1b9146a0f0c0b0c01502b2026a0afc0e500250556665836d1b01054620284131f560a347e0414b9a5e34ac3738cf6827f51ec16840c799a22b9c06380db007a04fa0a4c4b9108a290c44581911056249c84e40c7818e334209fce7b1cb204fc6e280e500264d646078dfc828f546c0094141833e0a9c11180370d2603e4305852a827f172c2cb85a3059a3e9c713406b80d6004a09ec36d015904be334864f1741047e8b1915d0aba433a068d5b9153502fe31f80ad98d602fc6b080d1025e00446ae811f1a6a0dd454680e501b64d640098d5b034210b41e68c7f1ace1674a2e80ad0a5e4bac00b40bf81a204bc0088d5d1896047c69a833f002e17ec6358375151a039406d80bf054e4d640098a071ab6359c0d0859d0e320f346e186990e9e222c424832d0c3104be0978d5d1ac6198c5a2412f823e358c62580d112ea049c32a8016824f180ca9c94cb00be083467f8127261219e208fcc6b06ea00f454640d198d6359433283731aba2f7c6358d6506ea06e454640038006034208ec00307a504560018544821b000c97b41038006191207ec0032ab103be0018a2e81cb000c89240e380063fda066c0030ae902ee0019256816f000c124409980064d9204bc0030479025600191c48107000c3834015a6be005404d407f8006053c29090cc8073000c3a54015802a00e404180952c8e0f5430d8f9b00fe4a8426981a6812b409c00a4083802a0f748134039a0ae0052015c58500250056332801500564d64571402b802a1ce4022809b138a0bac90a854101ce00ac0098877022a20642d580b6805748ac69140158bee005433280390056020c04a8543161502561bf866526d61994158839506ea48ac43e884310ee202c3f588a704962a0c56a8aa12a82124c33390fd025640cc2d285a300262af470d8aaf1fe204bc04a408380560dfc332801526d6025c00a80390056020c04c84d3002502662a1922b10ea46a4332903320d657642468699275e) (ReplayFast.packedGroup 6 0x6dc10c9006813f053407381a480cb00f40a68081033601f405082a70c16019434a809f195a42cc13340a180fa064401e81b9037606d404080c70186028490c80eb036d02860dc81a704ea02820a6c08111ee04be08781038382035e1b680a281030c8490180d7014604bc0408e510482040c9ac814d0146030c0b8827b012a091a0b8c0a3048e030c0e3842d069a0544138940f0c91040e120812f01ae020472883210186480c051824703620db40e081712b56023c056408184824d6406d920301ae04bc19081030df6187412780c3077e020439981fe8207040c19080d7025e030c901818d012a06ec32b81dc820709ec1bc810304ad06be0dd8497036902060d7820903f206e40408217042506be121842d276e202441481af0abe08f40da81a729a206da081c25b04b2180c901942d0c3a180c995810308fd095ea9c827a825f0dfc09741e983d245ba097c0d70482036c05183210186480c097838d06c60db41058223085a088424b84a722dd0926a65827a848f0db41054241820e1ef2094c07d020e04a211ac36d044503ce0798038831b082432b818c83ff05ac13d41fda10a031a0fdc2fb0f11032606d80c9280a02d40fd866f050d07ee06d940503ed02d605a81f483ef043c13040c9825613cc0fe80c883e3082434e81b883d345dc2ae90d28397500c83c41b187320dd406d81ea835f070c8d1822a815f002405741ab901e4eda0d4c0c70cd2043c03b419d8a6e3dda0bec17d0313193c32e8b3682fb2ce43348d1e82e7227c0b5c6550cba04ea0a8c23d036a16640db40a1896a028209fc55b0b8904be2ad8440802715e400941298af6004a08fc57d0025045621c80128213132c00941078b0e004a07ec583002503ce2c0801281df1c6c17140e7a65e064a059c36d0165019699781888003019400040e38096429a05cc62503f502c62c781b080771d3401d40a58cde05ca051c00d02e619bc1cc4095885a4932047c657069a09ea046c04b004d01de047817480e7195c13d4023841206e42d18845129a09e434c92df0185003e039808d00ee0eec0468dbb012a2f2c36c8699020a482c008848d0096003c29781830aae1e64816864f00462e647bb8b86801f482c008800f004719743278b72801f0fcc0828011247a36ec0468129012a2f2c3a3816b02ee028c36c8073009600847af84fb269e008c0cc81f7001e127c08a83cf0d2e193c51b400f801e464c89b9089220e42bc86f82db01e606bc3b185a90b422e3a007c25f001e13e484b90950b9e2592007d08b221245fc87084d5008e003a051c6d900423d7c27d828d15de44e204ccfbb03310256082807700e650cc36e408da5d6060ca5a4077820a01e400c8fa080e701847a881832b710186905923d1b7601840c194b50252580408287991f220b5436c804b013201cc01c845d0e821bf46218fa3113d01ce3ed8fa3016245ac202916280c300e46dd923d0022012c975873f0e8e04a4b0086fd0df605dc27780610b1600f405180fd1bc200dc0b5934f00ee01cc0589055011a14dc8c98405231102360ce80f480ef005c4a9864f099d0186082874702ee48f439f86fd09de36ec9759601025200e4008804b02fa1e647c8821104ce0b4c36c8061095101ce4a983f3230218ac5774061891a177454f83cf002601841b4876480c301cc03b8061002d01de03b85a7025e2ba203bc95315d62b845ff807680c31974518404b809606a4030804b20020dfc070404b871a012c3b782f280970e441c7809510f60dfc05c80a50f5600e403092b301fe0b5416883270dba0414084804b0ede1d64006836906ca1cfc3a0827301ce038c09f808c81c74bb4071408d811a2212073c0e707be05ec7df40e789ca138c7df40b9a7ca3ac40858ff8814b0184070409580c21dec1bf80e10ef6012ca50408da2f605447244073945a19a455040619e7a02e4063864f0ede09ea016c9cb28c61922006c00d021e4d6411b400d820e06ac00681f1021e003411b80e701de003485b827b00c2009406385fb059e0c0c16982bb0356041c087821500e6029418b8e0f1832478c71881ca801b043c0778061059e0b4c046830306160aec0d58107018600b40638095046a07fc009844103d2029408f838b267606440e381a3085a003208fc0131c1e30641b18367216238c47cd83ab023d07fe3788e0f18320d9c0ff9064846b025408780ef00c20b3c181830b0576041c11a86f11c1e37843828367289215fa11ac10f046e041c04a80ef021e00b406180c70bfa072c1b5806104073d7401c41cb86320c8c0e581a4812b03bc03082cf06160aec1014061835603bc083809507220e3c0f8802d2942043c030823683e30f647a34095835603bc083809502b2043c0d290b704f6031c2fd824b021e1c640f8836d041606841e68619046e211c07391a904821d4a0f8c5fb04ae03d430c8237108e039c8d48a1b00250256087823701de282408781ab0496030c01680c7002602540c881c7034612d461c4095821e08dc077809506d607c405287f6842b0cac86a41f1805a0ca413141cb8026091c121821928dd06ae01e81e881df07c40d5808906161bc404a81ab058e0da40f481d5054e00b40ec859106ca043c08382990186031c2c3844101120c2c101821501de004c1b181cb023f092408f4215802604ac38782150e6a)))) (q (q (ReplayFast.packedGroup 6 0x12010c005003300442534015800a13bc00187470e7e1c9c0bb843a80130054277804d0011005600290430b22162400e8019003602c400184e900a200540e58ff30e7e1cac814401580a2000c00640138b321674657400d800a1cfc393843a8013001400f805b25d608e2002c00d00260054aba80810146008c00a80030012008400292df0d32009c1ba8049031d00160028080801300540048065002a002401440218042043c0ff4005821e028c0138375000900860108025002900de1f98912804b56c413040218352563a00ac015014a022a00ac02100c6022c366837500260014012801502b1009601280210116018c1ba8013000a015c0c782a700de00341bc81670e3a02340f680e5016a01cc3058037085201148d98114804b0084045806306ea004c0028057011a0094063866301690236009800d0042015c1ba80630466022c002808d060e07d403992df06fa4022046c0210116018c0028057031e0a9c037800d06f2059c38e833504962c32031c013011a0034010808b0d9a07fc064805706ea0394119818f02ce07d4031831b03de0cc406380f302b2030cad5834d02dd02361bc800c8117008c00681f7004f0e641ba8373004e07aa044c98100a62a3c08f400d801a08da042c53d073d020e0d5881c8027004c040c02304c1004e00980a306fe08ea03fc3c70a7a4a4203dc1e91c5210348b590d10aba459203bc0170b4e40f2036c41308163f32018c66f0cc208a2002c0050062043c03d818f00920014018810f03fa0014119808f03e9014e21f811e809307b40b78499033900c600282368043015c1304003a916000c063866900ee522c00180af0b5d000e01880210006522c0b5827b20922dc2010c021010240ac1ea806d01fa15240019499291612f402989a902d6053c13d87330a4e04fc06981f30c1900c62a4861f0976414a014c08d04c1000e040902b0a920f746f1804b0102269ca4c88f501fa020c30d809d00621ccc001813f03e64ef2001c0812932378c47a80fd010612f404b804b134e00a4293852300fe022406780d925661f740014031810223d44d394991bc603f4a4580830c36027404691d90062061c0c58525009207cc78386e280630204a4c8de307ba23d407e89a70106186c0a780852c8e00c2042c04b01c645e47a186cb0db9020e02595390c3e476444490ad02a604fa040c03909d2020431081e10e0618249f48ccc8103020408b84e900b2187438193e91fd1020627284e911121872014c33906f200a411f406580ca0982011c065240601940418605000a004c011815f276a0834040825c8107001405b4081805e00cc309803080cb003400280db01220de41a5405786e6009a018c035055a32b434a402781b600140488031091a015c0138a0f04f5009e002801300ae009c063865102e9015e0188005007a02f2018c005006200f45804031800a004c0e4815f26b2076c0e68031018e009c0e880570b3a300c2ea83bf0491015e0029359149100c600281cd02be004c0e4859d26b2076c1e68a491805008e72880db106a044c0484013800a0dfc11f400d847e0016002838d007a008c00985e300464864002837f01b60204063800d0bfa028c018807c8027008c90c80db002600141c888bf00fa0014a4d838f1ec2164490c8391001a19cc45f90910106040408f8a792aaa13c2011c00506fe036c1c8838f01020034051804b00ca01f4083802303b209941074023810a22aa009c0db000a0dfc00680a300960204011806500fa041c0098129013604240458057037e0582032c0c7034610b41b682210446068425a83cd10c22034425881b13960cbc26d4023800a0dfc04080c7001a028c90c8023029500c609e8247085a0db425c81e718f6088a011c02306da09b42cc80ac804717f41b681e7041602b418d842d0e46401a006c005009602040618ddf2b1d001606d815f00620014011909d011600340c9827080470034061803d000a01940e18023032e0de41384023841210b42ce8081018e17f438e80a10dde531441888912105001601e806500620204063809f01861a7400281f9085a56ac610822510aa4864425881b04a603a44e58d29065e028a002c0c30d3a020406385fd0b3a1b9c01182132432087425a800505322fba002c59d0d9a0dac18c832328de1c7400240238dce1b3425c871b0046222c429886d0856443a04fc0650d9a00c4153909d21da044c037870306464eec0c980a3195a0bdc7de823507661e440a4896d027900c601881df0102003401881c30cc6031a018c00d0322019404080c70062028c04f80c30bfa00f4061859d000a1c7418d80a10dce1a749cc8a431116084c4159219287e0872050c209085a4d4407784b504564864066409f801a00c40cd809f0072306418e409f8102039cac740318062027c1bc882b107a0194006859d014609c41b682451ed5027e018800d032201949e6809f08520504061403180ca167400681910062486401e821300464a2c90d4031801a0644032803d0646167410e943f1062224413c87350142030c3058030814307c43aa409f885a4f34aa69619044a48640744065825e040c04f810700ca08b410f8fa0813f00f40dc81af0102031c04f80c30bfa10b406b81c106f206cc051831b014248640d38275096a4edc406884b103652e44e540a182a2) (q (ReplayFast.packedGroup 6 0x4544017904500623f340b6817902fe428c83e90f503c60e5c47240318522022a017c2b11f223f34148802f0276001403b85570a9e548c018402f800a3f3463287870ee20a4407b86cd296a050c17e914305b6519c0034027800a01dc2a78043208a3e4404683f9000e0b9c01c94b5005e09f41458033004d02360028f9100ee155400d802f800a01dc2a794b5021a00ba021c0050562445403b854f00860234a5a830b0606023c0b6817902fe23e403c90a320fa43d48af801d003e04447eb827d07fe1e240039167074a0c02047c00500ee153c2aa8fcd01160fe4003827d006620cc013408d856244540408fcd052a022e00280770aaa006c223905e8103002417489b080ef00143a2800500ee51a41fe4077a2ce103c8ba40718b4645da037c0370cde0024427405b8a9e0012022c009284900de004860e80272a6c004c00506c2001400980091f0e00dc21b8037008a004c00488cd000a01dc01b802100ae004c00495b90a5e01bc02d93fd255200440388a3f1472455c09d406f800a01dc0378723006e008402b8013001256e4297881710420dd451f8a390b460fcc95f4077800a00dc03b406f800a00dca02806f06ba2cd2037c005010200dc010805700260024adc852f008a01bc5978b3f167228a422485a307e647f4954405b800a0024adc852f00b5020600280371f0e0d745984037800a50147c3806f011a00dc0408d02806f0014045800700de50140108013001200dc540408d800a022ca028f870042004c0048133002e00dc83f408b80de00841794081800a3e1c0108037002e01bc07d800500123e1c0098434806f19bc002806f01160204008802105e602340028f870042015c00980092b7214bc9fe84b3102e20840478d311a4a00dc2d1922c811f0dd4047408b800a0304045408f82662bb2046c021008a380c07d8cfa81170024037808b025a0dcc0108045181203ec5e6408b800a0204a028f8700ae004c00495b90a5e022c04683731496296c12a8a4e811b00140088013039d022e0108013266e0022040c0050026002433480c11efd01de0098009280a3a8a038c0c90012011409d84991ced0186a998f6280b747b495483cb146d015ea9180048027086c00940378e321c6c00b401b87be0a6c8af4013806e00f400984a7000a0e8401e8057238e011402d83df0182006a02dc0051f0e0e8402b91c70cfa0014a5a80c100e1015e00280c107420ba401b923b06fe0014022803d00c20f7c1d080372aa624bc0d680091f0e50146f0867d00ae4ba414d844f049a016c20c911480c3018400dc005074200dc01e82e9062652d402291eb28da501400d8fe913f20dfc0488b330d1d01be1ae800480c30014a5a806080cb476433e4061800a0e8401b803d2aa63e1c017405b9fa23e7c7c78d491e9a079486b401b800a006c7c38139030a0d748ad405784be444c878915f216a458a024cf911ef900de0028f510e821beca02821b07420c34048837d007202647c64009800a0d840048011296a0132004c005280a03d41b08009008a0f7c01b804900ae0aa4253915e80af001401b804500120f7ca0280f506c2015c025805b18fa323c64f84930b46457c49f916280b700141b094b5009600dca0280f500ae56e4297866900b501260028361164252d43278b22806f0024022802b850a1ee2004c03d0012418c0024013a80a0012004c00500ae56e4297804900de01dc01b801307864c1407a802b00c232bc004801680c3001424c95b90a5e01cc66d8217028a3dda009c005006e01dc00980572b7214bc6528ccb19a609540324037800a01dc024801300ae00dc6528ccf19a6501400280f506c2018201bc00500ee01bc02b95b90a5e00441e18cab14e2335c672930501ea1c7c2d1802b006e208c4128819105620fc1ce93fc80ef2fd4002407389321664a85406f800a004c02b95b90a5e01146478c95192e00441e18c9b01ea09541bf8c9e80930dfc024406380960bcc0b28006809300140098049002215b2024c00500ae1054a0280f5114229d400295b90a5e168c02481ce80b732946658cd32016446a009c039000a501407a836100c60f2c02d804b00ae00ac6e4806f0026458a037c00500c656e429783cb00564a4440b882900b6012c02b94051b9203d41b094b50c2a01147ad846708c211b497a8d191cde166494a819100f6446409b889280c7001402d806300cb501407a4063800a01140258c9f00ae323c1b088bb00c30014adc852f232e08049f5405b800a0d84002864f0cc252d466b40579f0e0012028c6610cde2c82026c16b19ae19bc591404989321752022d403000900ee20f84051fc500be1fe867c805312645ac402787fe19f2012c28104fe037c017815a804352d4002401984d601da00ac03b01722e82006c00500320f7a004c49922c1000e002873f0dfa009c00480150042004439385910b12163c00195b907fa4c1c0148263001a41e40124029800a003c1418632804316440104027800a164406840258042163c00a8009004a1f5c8ca86e2804b001416a83390042004400a84e90b12163c00192ed11f2061c0068ff302b5008600292eb000a56e40b94015800a13ac4ed856b09de540400495b9002a024c010802520760c9c9c382d4804b00140108093000656e403092eb0a8e042c39f823907fa11741de40238e8e) (ReplayFast.packedGroup 6 0x19a45d84061854a0a9c030405b80620194008805b03110196018805b0d42538c02d865d006203f2031c0310139016e031805b0d42030c00880bf0ca20302031c36f00b61a8c350869906661d3405480b300c60194059894b054e4eec10a87031cb6054c17480f880cb0044a50805680c704f4008803d0072036c9ac8141022a041c07a8bb5079a0212030c1651289016e32783730d461a8434c836d0c4a1d3402d80110172048c045405b86661d3406480e501e2024c02bd3bb054e015c38087030df61c4c08e4057866a4eec15381710e062012000d0b90001014e0978000808b060c000404383020002012c17b0001008e00081810219008608d84dd02ad00661b9808c800f0db4074400182b2010c01080010046016c012816d02c601248a3801100a6001c030815f02f9001e029804300420004011805b004a001ca0a816902c605b408580490022012c6e4805703aa05f484080190089015e4e896371855014e02180210002008c02d8025282a05a40b1816d021601248a380110096019c0ea80631b92015c02986d9091a3e8c7198b9107962da2031c001004605a40b1814680af008c02d80430096042c6e48001282a05a40b1816d0042451c00881d500a603fc01e92b280a719f4118807a8087008c02d80010046042c0298bf702b6048402b94150085014e01083fd096200040b680228053126424980d0803b01f4029400586e200e40838a6480030084002806302e600740008029005e00440d682b126b200e41ef829b1f8e01940e98937207d01967e381ad126e061405d903e805305cc002801d00020044014807904be42cc6158011024a0c2c254806480f305cc002801d000200444e88029850209fc8bc8033260e0192000c4a7000200a4065401d807a018a002c02302e6018c0bc817f003a012c08b804b1f220754043819b02e2001400882110dbe066405b401d9f22007406a8105050200040038897005301e404d802909320fd46df409b8276371c1358cf480f3124c24a8385027500767c881d5033601e400e827f0f323e440ea809b007a40b4014813a8137026c7c2820280c7018c00880a1822219bc03340638042019c089865102c1011653d80fb01ea317c62b8a5d01423174325820700c6311c02240fb86ea0db407d417d800e05f41358197193203120cbc36d032d06a65358371017d069e3bc809e82cb05940b841a586da025a0d1c0a906da03b20d0c0f5033b0db404040298052129c000419781ce04b4077406780ce2b1c06041938caa2d720c7c0e7031b0f2c1e380ce82ab333c007c36d019100260048154800b003c002418b9e7a0012093c1270009061e00489c4816700240594177867e00120aec15d000900460088004826304c4002415782ae00120bac9c1000905ce9ff800482e3002460c411b823600120b7c2f50009059e0048bd282cb002418a4161801222120acc9cd0009054e0048fea82a30024491414f801224120a6c00915f9052e0048a5282930024b0440e1801203820a2c00910cd050e0048c8c8283002490a413f80120eea09ec009180d04e600490a4826f1b5c00241338cf20012097c00905d904a600490e8823f00247284117801230ca08ac009278d044e004889e82230024443410f92f20012086d2eb0009042e2ab800482131cfc00241038e4e0012080c0091a8903f60048b2c81f7002453b40f780122a42079c0091af103c60048d8281df002454a40ed8012362a075c009153903a60048b4a815b002405640e780120682072c00912f9038e0048d3881bf002469f40d980122a2206bc0091681034e0048d3c81a300246a040cf801234ea066c009148903260048d84818f00246bb40c5801231ca061c00918ed03060048b14817f002463840bd801235ea05cc0091b2502d60048b4e8163002454b40af80123602052c0091b19028e0048cec81430024628409f801233aa04ec00919dd026e0048310813300245a4409780122d32049c00917c9023e0048be6811b00245f1408b80122faa040c0091af901de0048d8880e300246cb406d80123642033c00906da1f82024c5550009011e9058004808700249e94041975e01f2013c5991805006e0048f688003001403b854f00420ff48b3806d000a01dc2a78043008e00841fe91670022001c033816d02f23e440bf8081214641f4822820521ea4544088804103c60b6c00d800107da0fbc19b401b800a01dc0b690a302fe43d40bc907d1f22411400d804f0086153c0108007045e0974158938104de09a4013801680030cf41f88000808f0014021800700ce006c03b854f0aaa3d6c859825f22be475c15891670cfa0e940b681791f2205fc02790a320fa411487a82630222011c7eb822f03f5010e00d9243006336ec002401b800a006c00880310086454404083f9000e0014004801b296a0044021915106220b9ca338ffa808700c414991148063001400480770a9e02fc00294b5004f00247b4800500ee153c1f983fd22cd006e013801b005f00244f3401b800a002488a802700363f3403b855712ca153c1fc80c50522001c8a882e706220c3c0258bb300e206f200dc005001201dc2ab854f0aaa05b40bc8f9102fe428c83e90f502220714024889707be006c062802f0f364ba40789176805f457c822916f089e03b4126963c804f445403b82b1004e))) (q (ReplayFast.packedGroup 6 0xd406340078022002c32780070006039c004804b02be01dc06d803d018e033c0c7853d0926004a008c015000f004400c8006802b193c0b0400b86da0002003c64f0002002400880068003000400580db00cd002e000802f00020024033800300022c6407a853d009600dc0088b210796057c005859d1806124c58b400d80220022000c0090cba19a40088ccb021a040c0258cd3006205d400280f5000619a4004804b19a632540068053194a0dbc0d48383177a000401040138b3a300a007c04b00350036060800d00f602fa006c011003100260138067001a009c0118013004a0024007801b002a0db401780292166007434c869d25be02d200ac013004e00c41b680fc801b000c0138023002600940078031003600ac00a803300ce0034859801d166a2ce45978719003d0076001871d06da039c00f8098801b000c018800f0026008c013802b00ce00cc00d86c31dde017c12d9203003a181c30e8fb7001a4c2403481a48067009c017402b804e006c0158123005d00ae00780310036097c97e8060804f000c0158031001e009c00c90b304be008c00980250012006c32b836d0226039c05180f30e3a007a015c027001e006412f8009004a00c400d869900b61a7403081a2804f003c00c825f00260024012836d004e1a6434e92df0cc603c2013c023002600241b68019004e198c06340278006004c0078025001200ac1b680e70e3a0064859825f0036009c00fc01f00fa06442ce914928ed00ae009836d006200640048663013d0066001802b0052040c0118013004a00c41b9836d01ce00640199349068a011c1df8699006b0e0c05640338046004c0488375019900ae001802300260094004801b00560dcc1b6865701ce023c079812301da0dd407780332406034c3738107011100ae015801300620db4051402b8cae0022011c0390b1a05d408180090226195c0334013802603d40ba81030099004e00480230026019c32b8113004e00a60078031299604cc0a783ab069a05ba013c66302c1008e00185cb001e0094018802304be05240a580e12692017401992f88047000c00d80250012003c01880271626315432b8c5f004600a401a801f201a00ac8594035832201f4a3b859d106222443aa40278006006c08f8009001e0094013801f033e00cc4d481870cc62c6200fd1e9003d009e00790b309ba00ac026401f803a016402a804f00ba075401180430471007608f8031006a04d401f8215022e3e2a004c031004e007c07a801d001100ce0c88040803b000c01380250186326c09e801d06e24fe403a93a914e20804a958c88804f000c0a18027027a007409d836d010205d408186510149009e0238025001e04f400e861502760db405681110ca20294011802700ea034200ec01d02aa003c015803302d6335a019c00f00560db40b580a48057000c12d803129964c24099401d803a0442007c02b022200ec007801da4060552007c03b0056044409e8033004a003c66780a9191254e430f801d19ad003e01d802b022204f40198025001e0db4a9c861f01720344052801d8e02181c04a8107003900ee001802b022204f4019813b02860094018803b04a20db404e80b90e3a0c6c2fe804501a2194414f89cb014a04ac42380230eda051a022c59317a2053476d90bb21920b9409480a7157500ee0158111027a00cc0a8813b0062006c3288cd70206008c01d859301562f4476d90bb21920374113403b800600ac012813b0062194466b810302ea06840a18c8900ea0022019c3350062006c0b2402b8cde00aa016cc31008e02b2015c003004a019c330802d06da03a49da92031a1602d406b802b013100b60018b21276a480c68580a9162e03d4015c6e7020e01f404440298d321a740ca40278062006ca0580ab270e05941934025803601ba010c0030055007e06d81108037006c3378003021e011c012801f00360144297818b02720db424c80ad01ce059c013401b8276007c00d8669199d006e00181430042007c012810f0a5e062c0ce8599005204441b68c03007a006a014c3cb001d00860238144803f008400f92030221007e001802d00420094023810f0a5e00c401480ad01ce018c2cc8723003e56d41f98131014900a6001802d00420094023810f0a5e062c1b68119193632ac013801f8316129c010810f008a011c1df83c709e226941fe91d70066007c014402d8042062c0d040218cde000c0168025008e043c297818b006200ec056809900e6008404b403b8076480c033403b8006062c012802d021e010c02280470a5e00c42538fb700420ff473a803b2522207440c8777107a064c09c8397026d00b600180e70cde075a012c10f008600940a380a0805312dc093825c800700e40248002803700a40718495010100260298caa800b019434c8009021a05742d680530a5e0124016807906da03d400d8c8f07960e7c0024079815a039c1e584b323da207c40c807900f719a40604079986e17f462980bc805b00240ae810d0092014c34c802d018e02b407392131862063402bc03d02c100b6086852f06da03d4652801ba42618ba004c05b0012016c00d807900ca016c34c874d0226528401e803900ae036c9ac8107005a0db40548c8501ea0c7c64b402d818a03b406980f301ce09442ce802c80f3016c09f4065834e019433480fc80cb) (q (ReplayFast.packedGroup 3 0xdd4058877d00d5001e003800f02250046033800f807a002e00580db02ba001c000837501dd002e001800501ce0f2c00380010012002c007853d0926034c0bb80df06ea036400180e702be035c128877c801f19a404c400b8006001407383cb000e000400580f301c604340bb852f017a003c07b815f01064a42007c00301ce04b414f80988017000c00280e70796003c005800301ce00b4080400b80020dd400180e70796002c0bb801102be00b407540118006039c29e807f103a203c9db801300e1002e00180e7000e01b46188047002d0016002800f00ed001600380af00ae000c01880e7001200140ae8047031e) (ReplayFast.packedGroup 1 0xd00020db4001800101ce0014005801104a2001c0818009021205dc297800f0796)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39363 : (runProg 6 (evenMask 217) (s39363,get4 s39363 0) p39363).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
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
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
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
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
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
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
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
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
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
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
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
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h52 h64 h76 h84 h90 h93 h95 h100 h103 h116 h118 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u31 := (R u95 Z1553 95)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s39363 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3661,Z6890,(R u1 Z4 1)⟩,⟨Z758,Z4688,Z758,Z758⟩,⟨(R u36 Z1819 36),Z5267,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u57 Z2525 57),Z5779,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3866,(R Z7134 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z968 u84 84),Z4959,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1990 7),(R Z5366 u90 90),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2743 u54 54) u61 61),Z5867,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4189 u90 90),Z7465,(R u71 Z365 71)⟩,⟨Z1210,(R Z5062 u84 84),Z1210,Z1210⟩,⟨Z2209,Z5473,Z2209,Z2209⟩,⟨(R u121 Z2961 121),Z6390,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z591 76),Z4451,Z7802,(R u76 Z591 76)⟩,⟨(R u95 Z1584 95),(R Z5169 u84 84),(R u95 Z1584 95),(R u95 Z1584 95)⟩,⟨(R u126 Z2377 126),Z5638,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3352,Z6766,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3716,Z6926,(R u65 Z24 65)⟩,⟨Z799,Z4731,Z799,Z799⟩,⟨(R u52 (R u36 Z1835 36) 52),Z5285,(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,⟨(R Z2611 u118 118),Z5799,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨Z288,Z4054,(R Z7250 u28 28),Z288⟩,⟨(R u93 Z1051 93),Z5006,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2071,(R Z5382 u90 90),Z2071,Z2071⟩,⟨Z2830,Z6002,Z2830,Z2830⟩⟩,⟨⟨(R u65 Z427 65),Z4247,(R Z7578 u28 28),(R u65 Z427 65)⟩,⟨(R u57 Z1251 57),(R (R Z5082 u84 84) u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2235,Z5497,Z2235,Z2235⟩,⟨(R u57 Z3033 57),(R Z6554 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z632,Z4542,Z632,Z632⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5186 u84 84),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2406,Z5709,Z2406,Z2406⟩,⟨Z3413,Z6799,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3761,(R Z6994 u28 28),(R u1 Z40 1)⟩,⟨(R u65 Z851 65),(R Z4921 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1921 u103 103),Z5302,(R Z1921 u103 103),(R Z1921 u103 103)⟩,⟨(R Z2661 u116 116),Z5821,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z309 7),Z4099,Z7314,(R u7 Z309 7)⟩,⟨(R u30 Z1093 30),Z5025,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u121 Z2117 121),(R Z5398 u90 90),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2866,Z6102,Z2866,Z2866⟩⟩,⟨⟨Z493,(R Z4295 u90 90),Z7636,Z493⟩,⟨Z1370,(R Z5116 u84 84),Z1370,Z1370⟩,⟨(R u36 Z2256 36),Z5605,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6715,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u30 Z669 30),Z4584,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u36 Z1713 36),(R Z5204 u90 90),(R u36 Z1713 36),(R u36 Z1713 36)⟩,⟨(R Z2448 u103 103),Z5736,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3470,Z6831,Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z88,Z3823,Z7064,Z88⟩,⟨(R Z913 u84 84),(R Z4941 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1955,(R Z5323 u90 90),Z1955,Z1955⟩,⟨(R u52 (R u36 Z2678 36) 52),Z5845,(R u52 (R u36 Z2678 36) 52),(R u52 (R u36 Z2678 36) 52)⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R Z4146 u84 84),Z7380,(R (R u71 Z333 71) u103 103)⟩,⟨(R u7 Z1145 7),Z5042,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2171,(R Z5414 u90 90),Z2171,Z2171⟩,⟨(R (R Z2929 u116 116) u128 128),Z6246,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z575 76),Z4343,(R Z7744 u28 28),(R u76 Z575 76)⟩,⟨(R u76 Z1439 76),(R Z5146 u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5621,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3317,Z6737,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z707 7),Z4647,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1760 u100 100),Z5239,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2485,Z5760,Z2485,Z2485⟩,⟨Z3545,Z6863,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3671,Z6895,(R u1 Z10 1)⟩,⟨(R Z779 u12 12),Z4699,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u36 Z1823 36),Z5272,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u121 Z2542 121),Z5784,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3881,Z7154,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u52 Z974 52),Z4980,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R u7 Z1996 7),(R Z5370 u90 90),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2758,Z5871,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z369 71),Z4211,Z7471,(R u71 Z369 71)⟩,⟨Z1223,(R Z5067 u84 84),Z1223,Z1223⟩,⟨Z2217,Z5477,Z2217,Z2217⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6462,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z595 76),Z4464,Z7812,(R u76 Z595 76)⟩,⟨(R u95 (R u93 Z1590 93) 95),(R Z5173 u84 84),(R u95 (R u93 Z1590 93) 95),(R u95 (R u93 Z1590 93) 95)⟩,⟨(R u126 Z2386 126),Z5642,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3372,Z6775,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3733,Z6933,(R u65 Z28 65)⟩,⟨(R u76 Z803 76),(R Z4906 u84 84),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1871,Z5289,Z1871,Z1871⟩,⟨(R u52 Z2619 52),Z5806,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨Z292,(R Z4059 u90 90),Z7265,Z292⟩,⟨(R u93 Z1060 93),Z5011,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R (R Z2078 u100 100) u103 103),(R Z5386 u90 90),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨Z2847,Z6018,Z2847,Z2847⟩⟩,⟨⟨Z436,(R Z4263 u90 90),(R Z7590 u28 28),Z436⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5086 u84 84) u90 90),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2239,Z5502,Z2239,Z2239⟩,⟨(R u121 Z3047 121),Z6610,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u93 Z644 93),Z4548,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u1 Z1672 1),(R Z5190 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2418,Z5717,Z2418,Z2418⟩,⟨Z3424,(R Z6808 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3776,(R Z6998 u28 28),(R u1 Z45 1)⟩,⟨Z859,Z4927,Z859,Z859⟩,⟨Z1925,Z5308,Z1925,Z1925⟩,⟨Z2665,Z5827,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z315 7),Z4107,Z7340,(R u7 Z315 7)⟩,⟨Z1108,Z5030,Z1108,Z1108⟩,⟨(R u121 Z2125 121),(R Z5402 u90 90),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2876 u103 103),(R Z6130 u28 28),(R Z2876 u103 103),(R Z2876 u103 103)⟩⟩,⟨⟨Z519,(R Z4303 u90 90),Z7668,Z519⟩,⟨Z1375,(R Z5120 u84 84),Z1375,Z1375⟩,⟨(R u76 Z2272 76),Z5609,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u126 Z3205 126),Z6719,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z683,Z4598,Z683,Z683⟩,⟨(R u36 Z1724 36),Z5209,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R Z2453 u103 103),Z5745,(R Z2453 u103 103),(R Z2453 u103 103)⟩,⟨Z3491,(R Z6841 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3830,(R Z7072 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z919,(R Z4945 u90 90),Z919,Z919⟩,⟨Z1963,(R Z5342 u90 90),Z1963,Z1963⟩,⟨(R u52 (R u36 Z2682 36) 52),Z5851,(R u52 (R u36 Z2682 36) 52),(R u52 (R u36 Z2682 36) 52)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4162 u84 84),Z7416,(R u7 Z337 7)⟩,⟨(R u95 (R u71 Z1163 71) 95),Z5046,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z2180,Z5434,Z2180,Z2180⟩,⟨(R u57 Z2941 57),Z6294,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z579 76),Z4363,(R Z7750 u28 28),(R u76 Z579 76)⟩,⟨(R u95 (R u93 Z1487 93) 95),(R Z5152 u84 84),(R u95 (R u93 Z1487 93) 95),(R u95 (R u93 Z1487 93) 95)⟩,⟨Z2323,Z5625,Z2323,Z2323⟩,⟨Z3321,Z6742,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z720 7),Z4655,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1764 u100 100),Z5243,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2493,Z5765,Z2493,Z2493⟩,⟨Z3563,Z6868,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3677,Z6900,(R u1 Z15 1)⟩,⟨Z788,Z4704,Z788,Z788⟩,⟨(R u36 Z1827 36),Z5277,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u121 Z2550 121),Z5788,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z263,Z3885,Z7164,Z263⟩,⟨Z982,Z4984,Z982,Z982⟩,⟨(R u36 Z2036 36),(R Z5374 u90 90),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R (R Z2767 u118 118) u125 125),Z5962,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z389 1),Z4231,Z7517,(R u1 Z389 1)⟩,⟨(R Z1230 u84 84),(R Z5072 u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2223,Z5481,Z2223,Z2223⟩,⟨(R u57 Z3019 57),Z6502,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z599,Z4519,Z7826,Z599⟩,⟨(R u95 (R u93 Z1595 93) 95),(R Z5178 u84 84),(R u95 (R u93 Z1595 93) 95),(R u95 (R u93 Z1595 93) 95)⟩,⟨(R u126 Z2393 126),Z5646,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3378,Z6785,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3739,Z6942,(R u65 Z32 65)⟩,⟨(R u1 Z814 1),(R Z4912 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1894,Z5293,Z1894,Z1894⟩,⟨Z2651,Z5810,Z2651,Z2651⟩⟩,⟨⟨Z296,Z4079,Z7275,Z296⟩,⟨Z1076,Z5017,Z1076,Z1076⟩,⟨Z2083,(R Z5390 u90 90),Z2083,Z2083⟩,⟨Z2852,Z6042,Z2852,Z2852⟩⟩,⟨⟨(R Z461 u12 12),(R Z4279 u90 90),(R Z7594 u28 28),(R Z461 u12 12)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5093 u84 84),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2243,Z5507,Z2243,Z2243⟩,⟨(R u121 Z3057 121),Z6634,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z654,Z4562,Z654,Z654⟩,⟨(R u65 Z1695 65),(R Z5195 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2430,Z5724,Z2430,Z2430⟩,⟨Z3430,Z6813,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3801,Z7018,(R u65 Z65 65)⟩,⟨Z879,Z4931,Z879,Z879⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5314 u90 90),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u52 Z2670 52),Z5832,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨(R u71 Z319 71),Z4116,(R Z7355 u28 28),(R u71 Z319 71)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5034,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2136,(R Z5406 u90 90),Z2136,Z2136⟩,⟨(R u52 Z2885 52),Z6154,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4308 u90 90),(R Z7692 u28 28),(R u76 Z525 76)⟩,⟨(R u95 Z1379 95),(R Z5124 u84 84),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z2280,Z5613,Z2280,Z2280⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),Z6724,(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z693,Z4616,Z693,Z693⟩,⟨Z1743,Z5215,Z1743,Z1743⟩,⟨Z2463,Z5752,Z2463,Z2463⟩,⟨Z3503,(R Z6845 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3840,Z7078,(R u71 (R u65 Z127 65) 71)⟩,⟨Z938,(R Z4949 u90 90),Z938,Z938⟩,⟨(R Z1973 u118 118),(R Z5346 u90 90),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u52 (R u36 Z2686 36) 52),Z5856,(R u52 (R u36 Z2686 36) 52),(R u52 (R u36 Z2686 36) 52)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4168 u84 84),(R Z7445 u28 28),(R u7 Z341 7)⟩,⟨(R u71 Z1171 71),Z5051,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2187,Z5441,Z2187,Z2187⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6330,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u76 Z583 76),Z4431,(R Z7755 u28 28),(R u76 Z583 76)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5158 u84 84),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2334,Z5629,Z2334,Z2334⟩,⟨Z3326,Z6747,Z3326,Z3326⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),Z4667,(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R u36 Z1770 36),Z5258,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R Z2503 u128 128),Z5770,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3574,Z6875,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3708,Z6920,(R u65 Z20 65)⟩,⟨(R u76 Z795 76),Z4715,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u36 Z1831 36),Z5281,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R Z2585 u54 54) u58 58),Z5794,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z270,Z3935,(R Z7217 u28 28),Z270⟩,⟨Z1023,Z4988,Z1023,Z1023⟩,⟨(R u36 Z2047 36),(R Z5378 u90 90),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2825,Z5982,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z418 65),Z4238,(R Z7528 u28 28),(R u65 Z418 65)⟩,⟨Z1235,(R (R Z5078 u84 84) u90 90),Z1235,Z1235⟩,⟨Z2230,Z5487,Z2230,Z2230⟩,⟨(R u57 Z3029 57),(R Z6538 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z625 u29 29),Z4531,Z7833,(R Z625 u29 29)⟩,⟨(R u95 Z1637 95),(R Z5182 u84 84),(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨Z2402,Z5650,Z2402,Z2402⟩,⟨Z3386,Z6793,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3757,Z6978,(R u1 Z36 1)⟩,⟨(R u65 Z843 65),(R Z4916 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1905,Z5298,Z1905,Z1905⟩,⟨Z2657,Z5816,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z304 7),Z4091,Z7299,(R u7 Z304 7)⟩,⟨Z1082,Z5021,Z1082,Z1082⟩,⟨(R u57 Z2095 57),(R Z5394 u90 90),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2858,Z6074,Z2858,Z2858⟩⟩,⟨⟨(R u76 Z477 76),(R Z4288 u90 90),Z7615,(R u76 Z477 76)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5097 u84 84),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2248,Z5601,Z2248,Z2248⟩,⟨Z3071,Z6690,Z3071,Z3071⟩⟩,⟨⟨(R u30 Z660 30),Z4571,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u65 Z1703 65),(R Z5200 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2437,Z5729,Z2437,Z2437⟩,⟨Z3446,Z6818,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3808,Z7055,(R u65 Z69 65)⟩,⟨Z897,Z4935,Z897,Z897⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5319 u90 90),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u52 (R u36 Z2674 36) 52),Z5841,(R u52 (R u36 Z2674 36) 52),(R u52 (R u36 Z2674 36) 52)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4127 u84 84) u90 90),Z7370,(R u71 Z325 71)⟩,⟨(R u7 Z1132 7),Z5038,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5410 u90 90),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z2914,Z6206,Z2914,Z2914⟩⟩,⟨⟨Z538,Z4330,Z7719,Z538⟩,⟨Z1391,(R Z5141 u84 84),Z1391,Z1391⟩,⟨(R Z2289 u100 100),Z5617,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u95 Z3255 95),Z6731,(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩,⟨⟨(R Z702 u94 94),Z4627,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1756,Z5221,Z1756,Z1756⟩,⟨(R (R Z2480 u46 46) u64 64),Z5756,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3519,Z6858,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3860,Z7115,(R (R Z190 u84 84) u100 100)⟩,⟨Z961,Z4955,Z961,Z961⟩,⟨(R u7 Z1981 7),(R Z5350 u90 90),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2735,Z5861,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z361 71),(R Z4180 u84 84),(R Z7450 u28 28),(R u71 Z361 71)⟩,⟨Z1182,Z5055,Z1182,Z1182⟩,⟨Z2196,Z5466,Z2196,Z2196⟩,⟨(R u121 Z2953 121),Z6370,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z587 76),Z4442,(R Z7763 u28 28),(R u76 Z587 76)⟩,⟨(R u95 (R u93 Z1580 93) 95),(R Z5163 u84 84),(R u95 (R u93 Z1580 93) 95),(R u95 (R u93 Z1580 93) 95)⟩,⟨(R Z2344 u125 125),Z5633,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3337,Z6757,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z746 71),Z4675,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5262,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2507,Z5774,Z2507,Z2507⟩,⟨Z3644,Z6886,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3663,(R Z6891 u28 28),(R u1 Z5 1)⟩,⟨Z762,Z4691,Z762,Z762⟩,⟨(R u36 Z1820 36),Z5269,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u121 Z2535 121),Z5780,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3868,Z7145,(R u7 (R u1 Z207 1) 7)⟩,⟨Z969,Z4960,Z969,Z969⟩,⟨(R u7 Z1992 7),(R Z5367 u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2744 u54 54) u61 61),Z5868,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4191 u90 90),Z7468,(R u71 Z366 71)⟩,⟨Z1212,(R Z5063 u84 84),Z1212,Z1212⟩,⟨Z2210,Z5474,Z2210,Z2210⟩,⟨(R u121 Z2962 121),(R Z6410 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z592 76),Z4452,Z7804,(R u76 Z592 76)⟩,⟨(R u95 Z1585 95),(R Z5170 u84 84),(R u95 Z1585 95),(R u95 Z1585 95)⟩,⟨(R u126 Z2380 126),Z5639,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3353,(R Z6769 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3718,Z6928,(R u65 Z25 65)⟩,⟨Z800,Z4732,Z800,Z800⟩,⟨(R u36 Z1836 36),Z5286,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R (R Z2612 u116 116) u118 118),Z5800,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨Z289,Z4055,(R Z7252 u28 28),Z289⟩,⟨(R u93 Z1054 93),Z5007,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2072,(R Z5383 u90 90),Z2072,Z2072⟩,⟨Z2836,Z6006,Z2836,Z2836⟩⟩,⟨⟨(R u65 Z428 65),Z4248,Z7581,(R u65 Z428 65)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5083 u84 84) u90 90),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2236,Z5498,Z2236,Z2236⟩,⟨(R u57 Z3034 57),(R Z6558 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u93 Z635 93),Z4543,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1659,(R Z5187 u84 84),Z1659,Z1659⟩,⟨Z2407,Z5710,Z2407,Z2407⟩,⟨Z3415,Z6801,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3762,(R Z6995 u28 28),(R u1 Z41 1)⟩,⟨(R u65 Z853 65),Z4922,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1922,Z5303,Z1922,Z1922⟩,⟨(R Z2662 u116 116),Z5823,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z310 7),Z4102,(R Z7322 u28 28),(R u7 Z310 7)⟩,⟨(R Z1099 u54 54),Z5027,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u121 Z2119 121),(R Z5399 u90 90),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2872 u103 103),Z6114,(R Z2872 u103 103),(R Z2872 u103 103)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4296 u90 90),(R Z7647 u28 28),(R Z514 u12 12)⟩,⟨(R u95 Z1372 95),(R Z5117 u84 84),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨(R u36 Z2259 36),Z5606,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R Z3120 u128 128),Z6716,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z674 u46 46),Z4591,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u36 Z1714 36),(R Z5205 u90 90),(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨(R Z2449 u103 103),Z5738,(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨Z3471,Z6832,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3824,Z7065,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4942 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1957,(R Z5324 u90 90),Z1957,Z1957⟩,⟨(R u52 Z2679 52),Z5846,(R u52 Z2679 52),(R u52 Z2679 52)⟩⟩,⟨⟨Z334,(R Z4150 u84 84),Z7404,Z334⟩,⟨(R u7 Z1148 7),Z5043,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2173,(R Z5415 u90 90),Z2173,Z2173⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z6262,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u76 Z576 76),Z4347,(R Z7745 u28 28),(R u76 Z576 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5148 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5622,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3318,(R Z6738 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z710 7),Z4650,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1761 u100 100),Z5240,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2487,Z5761,Z2487,Z2487⟩,⟨Z3546,Z6864,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3672,Z6896,(R u1 Z12 1)⟩,⟨(R Z780 u12 12),Z4700,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u52 (R u36 Z1824 36) 52),Z5273,(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,⟨(R u121 Z2544 121),Z5785,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3882,Z7155,(R u71 (R u65 Z233 65) 71)⟩,⟨Z976,Z4981,Z976,Z976⟩,⟨(R u7 Z1997 7),(R Z5371 u90 90),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2761,Z5872,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z370 71),Z4215,(R Z7491 u28 28),(R u71 Z370 71)⟩,⟨Z1224,(R Z5068 u84 84),Z1224,Z1224⟩,⟨Z2220,Z5478,Z2220,Z2220⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6466,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z596 76),Z4466,Z7814,(R u76 Z596 76)⟩,⟨(R u95 (R u93 Z1591 93) 95),(R Z5175 u84 84),(R u95 (R u93 Z1591 93) 95),(R u95 (R u93 Z1591 93) 95)⟩,⟨(R u126 Z2388 126),Z5643,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3373,Z6780,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3735,(R Z6936 u28 28),(R u65 Z29 65)⟩,⟨Z804,(R Z4908 u84 84),Z804,Z804⟩,⟨Z1874,Z5290,Z1874,Z1874⟩,⟨(R u52 Z2620 52),Z5807,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨Z293,(R Z4060 u90 90),Z7267,Z293⟩,⟨(R u93 Z1064 93),Z5013,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R (R Z2079 u100 100) u103 103),(R Z5387 u90 90),(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨Z2848,Z6026,Z2848,Z2848⟩⟩,⟨⟨Z440,(R Z4271 u90 90),(R Z7591 u28 28),Z440⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5087 u84 84) u90 90),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2240,Z5504,Z2240,Z2240⟩,⟨(R u121 Z3048 121),Z6614,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z647,Z4554,Z647,Z647⟩,⟨(R u65 Z1689 65),(R Z5191 u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2423,Z5718,Z2423,Z2423⟩,⟨Z3425,Z6810,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3778,Z7009,(R u65 Z62 65)⟩,⟨Z864,Z4928,Z864,Z864⟩,⟨Z1928,Z5309,Z1928,Z1928⟩,⟨(R u52 Z2667 52),Z5829,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u7 Z316 7),Z4111,Z7347,(R u7 Z316 7)⟩,⟨Z1114,Z5031,Z1114,Z1114⟩,⟨(R u121 Z2126 121),(R Z5403 u90 90),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2877 u103 103),Z6138,(R Z2877 u103 103),(R Z2877 u103 103)⟩⟩,⟨⟨(R u76 Z520 76),(R Z4304 u90 90),Z7675,(R u76 Z520 76)⟩,⟨Z1376,(R Z5121 u84 84),Z1376,Z1376⟩,⟨Z2274,Z5610,Z2274,Z2274⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128),Z6720,(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨Z685,Z4602,Z685,Z685⟩,⟨(R u36 Z1726 36),Z5211,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2454,Z5746,Z2454,Z2454⟩,⟨Z3498,(R Z6842 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3833,Z7074,(R u71 (R u65 Z115 65) 71)⟩,⟨Z926,(R Z4946 u90 90),Z926,Z926⟩,⟨Z1965,(R Z5343 u90 90),Z1965,Z1965⟩,⟨(R u52 (R u36 Z2683 36) 52),Z5852,(R u52 (R u36 Z2683 36) 52),(R u52 (R u36 Z2683 36) 52)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4163 u84 84),Z7427,(R u7 Z338 7)⟩,⟨(R u71 Z1165 71),Z5047,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2183,Z5437,Z2183,Z2183⟩,⟨(R u57 Z2945 57),(R Z6310 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z580 76),Z4364,(R Z7751 u28 28),(R u76 Z580 76)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5154 u84 84),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2325,Z5626,Z2325,Z2325⟩,⟨Z3322,Z6743,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z723 7),Z4659,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1765,Z5244,Z1765,Z1765⟩,⟨Z2495,Z5766,Z2495,Z2495⟩,⟨Z3564,Z6869,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3691,Z6910,(R u1 Z17 1)⟩,⟨(R u76 Z790 76),Z4706,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u52 (R u36 Z1828 36) 52),Z5278,(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,⟨(R u121 Z2551 121),Z5789,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z267,Z3899,Z7167,Z267⟩,⟨(R u52 Z983 52),Z4985,(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R u36 Z2041 36),(R Z5375 u90 90),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R (R Z2769 u118 118) u125 125),Z5970,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z392 1),Z4232,(R Z7523 u28 28),(R u1 Z392 1)⟩,⟨(R Z1231 u84 84),(R (R Z5073 u84 84) u90 90),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2224,Z5482,Z2224,Z2224⟩,⟨(R u57 Z3020 57),Z6506,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z620 u29 29),Z4523,Z7827,(R Z620 u29 29)⟩,⟨(R u95 Z1604 95),(R Z5179 u84 84),(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨(R u126 Z2394 126),Z5647,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3382,Z6786,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3752,Z6960,(R u65 Z33 65)⟩,⟨(R u1 Z817 1),(R Z4913 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1897,Z5294,Z1897,Z1897⟩,⟨Z2652,Z5811,Z2652,Z2652⟩⟩,⟨⟨Z297,Z4083,Z7293,Z297⟩,⟨Z1077,Z5018,Z1077,Z1077⟩,⟨(R u57 Z2086 57),(R Z5391 u90 90),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2853,Z6046,Z2853,Z2853⟩⟩,⟨⟨(R Z462 u12 12),(R Z4283 u90 90),(R Z7596 u28 28),(R Z462 u12 12)⟩,⟨Z1341,(R Z5094 u84 84),Z1341,Z1341⟩,⟨(R u36 Z2244 36),Z5508,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u121 Z3058 121),Z6638,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u30 Z655 30),Z4566,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u65 Z1698 65),(R Z5197 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2431,Z5725,Z2431,Z2431⟩,⟨Z3441,Z6814,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3803,Z7024,(R u65 Z66 65)⟩,⟨Z882,Z4932,Z882,Z882⟩,⟨(R Z1946 u46 46),(R Z5316 u90 90),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u52 Z2671 52),Z5833,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u71 Z320 71),Z4119,(R Z7357 u28 28),(R u71 Z320 71)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5035,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2145,(R Z5407 u90 90),Z2145,Z2145⟩,⟨Z2888,Z6178,Z2888,Z2888⟩⟩,⟨⟨(R u76 Z526 76),(R Z4310 u90 90),Z7713,(R u76 Z526 76)⟩,⟨Z1381,(R Z5125 u84 84),Z1381,Z1381⟩,⟨(R u76 Z2281 76),Z5614,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),Z6726,(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z696,Z4618,Z696,Z696⟩,⟨Z1744,Z5218,Z1744,Z1744⟩,⟨Z2472,Z5753,Z2472,Z2472⟩,⟨Z3505,(R Z6847 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z141,Z3854,Z7079,Z141⟩,⟨Z940,(R Z4950 u90 90),Z940,Z940⟩,⟨(R Z1974 u118 118),(R Z5347 u90 90),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2719,Z5858,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z342 7),(R Z4170 u84 84),(R Z7446 u28 28),(R u7 Z342 7)⟩,⟨(R u95 (R u71 Z1172 71) 95),Z5052,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨Z2188,Z5457,Z2188,Z2188⟩,⟨(R u121 Z2949 121),Z6334,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z584 76),Z4434,(R Z7756 u28 28),(R u76 Z584 76)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5159 u84 84),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2336,Z5630,Z2336,Z2336⟩,⟨Z3328,Z6749,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z740 71),Z4668,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u36 Z1773 36),Z5259,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2504 u128 128),Z5771,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3575,Z6878,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3710,(R Z6922 u28 28),(R u65 Z21 65)⟩,⟨(R u76 Z796 76),Z4716,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u52 (R u36 Z1832 36) 52),Z5282,(R u52 (R u36 Z1832 36) 52),(R u52 (R u36 Z1832 36) 52)⟩,⟨Z2596,Z5796,Z2596,Z2596⟩⟩,⟨⟨Z272,Z3947,Z7220,Z272⟩,⟨(R Z1044 u29 29),Z4989,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u36 Z2048 36),(R Z5379 u90 90),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2826,Z5986,Z2826,Z2826⟩⟩,⟨⟨(R u65 Z421 65),Z4239,Z7547,(R u65 Z421 65)⟩,⟨(R u57 Z1239 57),(R (R Z5079 u84 84) u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2232,Z5491,Z2232,Z2232⟩,⟨(R u57 Z3030 57),(R Z6542 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u93 Z628 93),Z4534,Z7845,(R u93 Z628 93)⟩,⟨(R u95 Z1638 95),(R Z5183 u84 84),(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨Z2403,Z5651,Z2403,Z2403⟩,⟨Z3388,Z6794,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3758,Z6979,(R u1 Z37 1)⟩,⟨(R u65 Z845 65),(R Z4918 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1914,Z5299,Z1914,Z1914⟩,⟨Z2658,Z5817,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z305 7),Z4094,Z7300,(R u7 Z305 7)⟩,⟨(R u30 Z1084 30),Z5022,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u57 Z2097 57),(R Z5395 u90 90),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2860,Z6082,Z2860,Z2860⟩⟩,⟨⟨(R u76 Z479 76),(R Z4291 u90 90),Z7619,(R u76 Z479 76)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5099 u84 84),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u36 Z2250 36),Z5602,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6706,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z663,Z4575,Z663,Z663⟩,⟨(R u65 Z1704 65),(R Z5201 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2439,Z5730,Z2439,Z2439⟩,⟨Z3449,Z6822,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3818,(R Z7058 u28 28),(R u65 Z70 65)⟩,⟨Z909,Z4936,Z909,Z909⟩,⟨Z1951,(R Z5320 u90 90),Z1951,Z1951⟩,⟨(R u52 Z2675 52),Z5842,(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4128 u84 84) u90 90),Z7373,(R u71 Z327 71)⟩,⟨(R u7 Z1135 7),Z5039,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5411 u90 90),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z6214,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z545,Z4331,(R Z7741 u28 28),Z545⟩,⟨(R u76 Z1426 76),(R Z5142 u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2295,Z5618,Z2295,Z2295⟩,⟨(R u95 Z3256 95),Z6732,(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩,⟨⟨(R Z703 u94 94),Z4631,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1757,Z5236,Z1757,Z1757⟩,⟨Z2481,Z5757,Z2481,Z2481⟩,⟨Z3521,Z6859,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z194,Z3861,(R Z7130 u28 28),Z194⟩,⟨(R Z964 u84 84),Z4956,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1984 7),(R Z5351 u90 90),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2738,Z5862,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z362 71),(R Z4182 u84 84),Z7461,(R u71 Z362 71)⟩,⟨Z1203,Z5056,Z1203,Z1203⟩,⟨Z2198,Z5470,Z2198,Z2198⟩,⟨(R u121 Z2955 121),Z6374,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z588 76),Z4447,Z7798,(R u76 Z588 76)⟩,⟨(R u95 (R u93 Z1581 93) 95),(R Z5165 u84 84),(R u95 (R u93 Z1581 93) 95),(R u95 (R u93 Z1581 93) 95)⟩,⟨(R Z2345 u125 125),Z5634,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3339,Z6759,Z3339,Z3339⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),Z4676,(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5263,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u57 Z2509 57),Z5776,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3645,Z6887,Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3666,Z6893,(R u1 Z6 1)⟩,⟨Z773,Z4695,Z773,Z773⟩,⟨(R u52 (R u36 Z1821 36) 52),Z5270,(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,⟨(R u121 Z2538 121),Z5782,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3875,Z7148,(R u71 (R u65 Z221 65) 71)⟩,⟨Z971,Z4963,Z971,Z971⟩,⟨(R u7 Z1993 7),(R Z5368 u90 90),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2745 u61 61),Z5869,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4192 u90 90),Z7469,(R u71 Z367 71)⟩,⟨Z1217,(R Z5065 u84 84),Z1217,Z1217⟩,⟨Z2212,Z5475,Z2212,Z2212⟩,⟨(R u121 Z2963 121),Z6418,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z593 76),Z4455,Z7808,(R u76 Z593 76)⟩,⟨(R u95 Z1588 95),(R Z5171 u84 84),(R u95 Z1588 95),(R u95 Z1588 95)⟩,⟨(R u126 Z2382 126),Z5640,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3355,Z6772,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3719,Z6931,(R u65 Z26 65)⟩,⟨(R u76 Z801 76),(R Z4904 u84 84),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u52 (R u36 Z1837 36) 52),Z5287,(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,⟨Z2613,Z5802,Z2613,Z2613⟩⟩,⟨⟨Z290,Z4056,(R Z7253 u28 28),Z290⟩,⟨Z1056,Z5008,Z1056,Z1056⟩,⟨Z2076,(R Z5384 u90 90),Z2076,Z2076⟩,⟨Z2839,Z6010,Z2839,Z2839⟩⟩,⟨⟨(R u65 Z430 65),Z4251,Z7583,(R u65 Z430 65)⟩,⟨(R u121 Z1276 121),(R (R Z5084 u84 84) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2237,Z5500,Z2237,Z2237⟩,⟨(R u121 Z3045 121),Z6602,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u93 Z637 93),Z4544,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u1 Z1663 1),(R Z5188 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2411,Z5712,Z2411,Z2411⟩,⟨Z3417,Z6806,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,(R Z6996 u28 28),(R u1 Z42 1)⟩,⟨(R u65 Z854 65),Z4924,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1923 u103 103),Z5305,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R Z2663 u116 116),Z5825,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z312 7),Z4103,Z7326,(R u7 Z312 7)⟩,⟨Z1103,Z5028,Z1103,Z1103⟩,⟨(R u121 Z2121 121),(R Z5400 u90 90),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2874 u103 103),Z6122,(R Z2874 u103 103),(R Z2874 u103 103)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4298 u90 90),(R Z7649 u28 28),(R Z515 u12 12)⟩,⟨(R u95 Z1373 95),(R Z5118 u84 84),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2269,Z5607,Z2269,Z2269⟩,⟨(R Z3121 u116 116),Z6717,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z680,Z4594,Z680,Z680⟩,⟨Z1720,(R Z5206 u90 90),Z1720,Z1720⟩,⟨(R Z2451 u103 103),Z5741,(R Z2451 u103 103),(R Z2451 u103 103)⟩,⟨Z3472,Z6833,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3825,Z7068,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z915 u90 90),(R Z4943 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1959,(R Z5325 u90 90),Z1959,Z1959⟩,⟨(R u52 (R u36 Z2680 36) 52),Z5848,(R u52 (R u36 Z2680 36) 52),(R u52 (R u36 Z2680 36) 52)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4154 u84 84),Z7412,(R u7 Z335 7)⟩,⟨(R u71 Z1158 71),Z5044,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2175,(R Z5416 u90 90),Z2175,Z2175⟩,⟨(R u57 Z2939 57),Z6266,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z577 76),Z4350,(R Z7748 u28 28),(R u76 Z577 76)⟩,⟨(R u95 (R u93 Z1484 93) 95),(R Z5150 u84 84),(R u95 (R u93 Z1484 93) 95),(R u95 (R u93 Z1484 93) 95)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5623,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3319,Z6740,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z714 7),Z4651,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1762 u100 100),Z5241,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2489,Z5762,Z2489,Z2489⟩,⟨Z3547,Z6865,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3674,Z6897,(R u1 Z13 1)⟩,⟨(R Z783 u12 12),Z4702,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u36 Z1825 36),Z5275,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u121 Z2547 121),Z5786,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z247,Z3883,Z7160,Z247⟩,⟨(R u52 Z977 52),Z4982,(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z2030,(R Z5372 u90 90),Z2030,Z2030⟩,⟨Z2764,Z5954,Z2764,Z2764⟩⟩,⟨⟨Z386,Z4223,Z7494,Z386⟩,⟨Z1228,(R Z5070 u84 84),Z1228,Z1228⟩,⟨Z2221,Z5479,Z2221,Z2221⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6478,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z597 76),Z4467,Z7819,(R u76 Z597 76)⟩,⟨(R u95 (R u93 Z1592 93) 95),(R Z5176 u84 84),(R u95 (R u93 Z1592 93) 95),(R u95 (R u93 Z1592 93) 95)⟩,⟨(R u126 Z2390 126),Z5644,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3375,Z6782,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3737,Z6938,(R u65 Z30 65)⟩,⟨Z808,(R Z4910 u84 84),Z808,Z808⟩,⟨Z1879,Z5291,Z1879,Z1879⟩,⟨(R u52 Z2623 52),Z5808,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨Z294,Z4070,Z7273,Z294⟩,⟨(R u93 Z1067 93),Z5014,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R Z2080 u103 103),(R Z5388 u90 90),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2849,Z6030,Z2849,Z2849⟩⟩,⟨⟨Z459,(R Z4275 u90 90),(R Z7592 u28 28),Z459⟩,⟨Z1296,(R Z5089 u84 84),Z1296,Z1296⟩,⟨Z2241,Z5505,Z2241,Z2241⟩,⟨(R u121 Z3055 121),Z6618,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z652,Z4555,Z652,Z652⟩,⟨(R u65 Z1692 65),(R Z5192 u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2427,Z5720,Z2427,Z2427⟩,⟨Z3427,Z6811,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3780,Z7012,(R u65 Z63 65)⟩,⟨Z875,Z4929,Z875,Z875⟩,⟨Z1931,Z5310,Z1931,Z1931⟩,⟨(R u52 Z2668 52),Z5830,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u7 Z317 7),Z4114,Z7349,(R u7 Z317 7)⟩,⟨(R Z1123 u94 94),Z5032,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2128 121),(R Z5404 u90 90),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2878,Z6142,Z2878,Z2878⟩⟩,⟨⟨(R u76 Z522 76),(R Z4306 u90 90),Z7678,(R u76 Z522 76)⟩,⟨Z1377,(R Z5122 u84 84),Z1377,Z1377⟩,⟨(R u76 Z2275 76),Z5611,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3211,(R Z6721 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z687,Z4603,Z687,Z687⟩,⟨Z1729,Z5212,Z1729,Z1729⟩,⟨Z2459,Z5748,Z2459,Z2459⟩,⟨Z3500,(R Z6843 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3835,Z7075,(R u71 (R u65 Z125 65) 71)⟩,⟨Z928,(R Z4947 u90 90),Z928,Z928⟩,⟨Z1968,(R Z5344 u90 90),Z1968,Z1968⟩,⟨(R u52 Z2684 52),Z5854,(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4166 u84 84),Z7430,(R u7 Z339 7)⟩,⟨(R u71 Z1167 71),Z5048,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2185,Z5438,Z2185,Z2185⟩,⟨(R u57 Z2946 57),Z6318,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z581 76),Z4366,(R Z7753 u28 28),(R u76 Z581 76)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5155 u84 84),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2326,Z5627,Z2326,Z2326⟩,⟨Z3323,Z6744,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z733 71),Z4662,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u36 Z1766 36),Z5245,(R u36 Z1766 36),(R u36 Z1766 36)⟩,⟨Z2498,Z5768,Z2498,Z2498⟩,⟨Z3568,Z6870,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3696,Z6918,(R u1 Z18 1)⟩,⟨(R u76 Z791 76),Z4707,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u36 Z1829 36),Z5279,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2560,Z5790,Z2560,Z2560⟩⟩,⟨⟨Z268,(R Z3903 u84 84),Z7195,Z268⟩,⟨(R u52 Z986 52),Z4986,(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R u36 Z2042 36),(R Z5376 u90 90),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R (R Z2770 u118 118) u125 125),Z5974,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z398 1),Z4235,(R Z7526 u28 28),(R u1 Z398 1)⟩,⟨(R Z1233 u84 84),(R (R Z5075 u84 84) u90 90),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2226,Z5485,Z2226,Z2226⟩,⟨(R u57 Z3021 57),Z6518,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z621,Z4527,Z7829,Z621⟩,⟨Z1606,(R Z5180 u84 84),Z1606,Z1606⟩,⟨Z2396,Z5648,Z2396,Z2396⟩,⟨Z3384,Z6787,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3754,(R Z6961 u28 28),(R u65 Z34 65)⟩,⟨(R u1 Z823 1),(R Z4914 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1902,Z5296,Z1902,Z1902⟩,⟨Z2655,Z5812,Z2655,Z2655⟩⟩,⟨⟨Z298,Z4086,Z7294,Z298⟩,⟨Z1079,Z5019,Z1079,Z1079⟩,⟨(R u57 Z2089 57),(R Z5392 u90 90),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2855,(R Z6062 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u76 Z467 76),(R Z4284 u90 90),Z7613,(R u76 Z467 76)⟩,⟨Z1355,(R Z5095 u84 84),Z1355,Z1355⟩,⟨Z2245,Z5599,Z2245,Z2245⟩,⟨(R u121 Z3059 121),Z6642,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z657,Z4567,Z657,Z657⟩,⟨(R u65 Z1700 65),(R Z5198 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2433,Z5726,Z2433,Z2433⟩,⟨Z3443,Z6815,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3805,Z7050,(R u65 Z67 65)⟩,⟨Z884,Z4933,Z884,Z884⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5317 u90 90),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u52 (R u36 Z2672 36) 52),Z5835,(R u52 (R u36 Z2672 36) 52),(R u52 (R u36 Z2672 36) 52)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4123 u84 84),(R Z7358 u28 28),(R u71 Z321 71)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5036,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2151,(R Z5408 u90 90),Z2151,Z2151⟩,⟨(R u52 Z2897 52),(R Z6194 u28 28),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4311 u90 90),Z7714,(R u76 Z529 76)⟩,⟨(R u95 Z1384 95),(R Z5126 u84 84),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R u76 Z2284 76),Z5615,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R (R (R Z3235 u31 31) u61 61) u64 64),Z6727,(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R (R Z3235 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R Z699 u94 94),Z4622,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1746,Z5219,Z1746,Z1746⟩,⟨(R (R Z2475 u46 46) u64 64),Z5754,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3506,Z6856,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3858,Z7096,(R Z162 u12 12)⟩,⟨Z943,(R Z4951 u90 90),Z943,Z943⟩,⟨(R Z1975 u118 118),(R Z5348 u90 90),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2731,Z5859,Z2731,Z2731⟩⟩,⟨⟨(R u7 Z343 7),(R Z4171 u84 84),(R Z7448 u28 28),(R u7 Z343 7)⟩,⟨(R u71 Z1174 71),Z5053,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2189,Z5461,Z2189,Z2189⟩,⟨(R u121 Z2951 121),Z6338,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z585 76),Z4436,(R Z7759 u28 28),(R u76 Z585 76)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5160 u84 84),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2339,Z5631,Z2339,Z2339⟩,⟨Z3333,Z6751,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z742 71),Z4671,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1791,Z5260,Z1791,Z1791⟩,⟨(R Z2505 u128 128),Z5772,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3579,Z6884,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3712,Z6924,(R u65 Z22 65)⟩,⟨(R u76 Z797 76),Z4723,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u36 Z1833 36),Z5283,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R Z2607 u116 116) u118 118),Z5797,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨Z286,Z3955,Z7241,Z286⟩,⟨Z1046,Z4990,Z1046,Z1046⟩,⟨Z2054,(R Z5380 u90 90),Z2054,Z2054⟩,⟨Z2827,(R Z5990 u28 28),Z2827,Z2827⟩⟩,⟨⟨(R u65 Z422 65),Z4243,Z7554,(R u65 Z422 65)⟩,⟨(R u57 Z1244 57),(R (R Z5080 u84 84) u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2233,Z5492,Z2233,Z2233⟩,⟨(R u57 Z3031 57),(R Z6546 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z629,Z4535,Z629,Z629⟩,⟨(R u95 Z1640 95),(R Z5184 u84 84),(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨Z2404,Z5652,Z2404,Z2404⟩,⟨Z3390,Z6795,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3759,(R Z6982 u28 28),(R u1 Z38 1)⟩,⟨(R u65 Z847 65),(R Z4919 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1919 u103 103),Z5300,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2659,Z5818,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z306 7),Z4095,Z7301,(R u7 Z306 7)⟩,⟨Z1088,Z5023,Z1088,Z1088⟩,⟨(R u121 Z2112 121),(R Z5396 u90 90),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2862,Z6086,Z2862,Z2862⟩⟩,⟨⟨(R u76 Z481 76),(R Z4292 u90 90),Z7626,(R u76 Z481 76)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5100 u84 84),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u36 Z2253 36),Z5603,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3107,Z6713,Z3107,Z3107⟩⟩,⟨⟨(R u30 Z664 30),Z4582,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1706,(R Z5202 u90 90),Z1706,Z1706⟩,⟨Z2440,Z5732,Z2440,Z2440⟩,⟨Z3452,Z6823,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3820,Z7060,(R u65 Z71 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4937 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1952,(R Z5321 u90 90),Z1952,Z1952⟩,⟨(R u52 (R u36 Z2676 36) 52),Z5843,(R u52 (R u36 Z2676 36) 52),(R u52 (R u36 Z2676 36) 52)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4131 u84 84),Z7378,(R u71 Z328 71)⟩,⟨(R u7 Z1139 7),Z5040,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5412 u90 90),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z6218,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u76 Z573 76),Z4334,(R Z7742 u28 28),(R u76 Z573 76)⟩,⟨Z1427,(R Z5143 u84 84),Z1427,Z1427⟩,⟨Z2310,Z5619,Z2310,Z2310⟩,⟨(R u95 Z3257 95),Z6733,(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩,⟨⟨(R Z704 u94 94),Z4643,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1758,Z5237,Z1758,Z1758⟩,⟨Z2482,Z5758,Z2482,Z2482⟩,⟨Z3524,Z6860,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3863,(R Z7132 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z966 u84 84),Z4957,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1986 7),(R Z5363 u90 90),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2740 u54 54) u61 61),Z5865,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4184 u84 84),Z7463,(R u71 Z363 71)⟩,⟨Z1205,(R (R Z5057 u84 84) u90 90),Z1205,Z1205⟩,⟨Z2204,Z5471,Z2204,Z2204⟩,⟨(R u121 Z2956 121),Z6382,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z589 76),Z4448,Z7799,(R u76 Z589 76)⟩,⟨(R u95 (R u93 Z1582 93) 95),(R Z5166 u84 84),(R u95 (R u93 Z1582 93) 95),(R u95 (R u93 Z1582 93) 95)⟩,⟨(R Z2346 u125 125),Z5635,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3341,Z6760,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z749 71),Z4679,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1816 u100 100) u103 103),Z5264,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R u57 Z2512 57),Z5777,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3649,Z6888,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3670,Z6894,(R u1 Z9 1)⟩,⟨Z774,Z4696,Z774,Z774⟩,⟨(R u36 Z1822 36),Z5271,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u121 Z2541 121),Z5783,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3880,Z7153,(R u71 (R u65 Z231 65) 71)⟩,⟨Z973,Z4964,Z973,Z973⟩,⟨(R u7 Z1995 7),(R Z5369 u90 90),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2757,Z5870,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z368 71),Z4203,Z7470,(R u71 Z368 71)⟩,⟨Z1222,(R Z5066 u84 84),Z1222,Z1222⟩,⟨Z2216,Z5476,Z2216,Z2216⟩,⟨(R (R u121 Z2964 121) u125 125),Z6422,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u76 Z594 76),Z4463,Z7809,(R u76 Z594 76)⟩,⟨(R u95 Z1589 95),(R Z5172 u84 84),(R u95 Z1589 95),(R u95 Z1589 95)⟩,⟨(R u126 Z2384 126),Z5641,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3357,Z6773,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3722,Z6932,(R u65 Z27 65)⟩,⟨(R u76 Z802 76),(R (R Z4905 u84 84) u90 90),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u52 (R u36 Z1838 36) 52),Z5288,(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,⟨(R u52 Z2614 52),Z5805,(R u52 Z2614 52),(R u52 Z2614 52)⟩⟩,⟨⟨Z291,(R Z4058 u90 90),(R Z7254 u28 28),Z291⟩,⟨(R u93 Z1058 93),Z5010,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R (R Z2077 u100 100) u103 103),(R Z5385 u90 90),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨Z2840,Z6014,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z431 65),(R Z4262 u90 90),(R Z7589 u28 28),(R u65 Z431 65)⟩,⟨(R u121 Z1277 121),(R (R Z5085 u84 84) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2238,Z5501,Z2238,Z2238⟩,⟨(R u121 Z3046 121),Z6606,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u93 Z641 93),Z4546,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u1 Z1666 1),(R Z5189 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2413,Z5715,Z2413,Z2413⟩,⟨Z3422,Z6807,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3775,(R Z6997 u28 28),(R u1 Z44 1)⟩,⟨(R u65 Z856 65),Z4926,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1924,Z5307,Z1924,Z1924⟩,⟨(R Z2664 u116 116),Z5826,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z314 7),Z4104,Z7337,(R u7 Z314 7)⟩,⟨Z1105,Z5029,Z1105,Z1105⟩,⟨(R u121 Z2123 121),(R Z5401 u90 90),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2875 u103 103),Z6126,(R Z2875 u103 103),(R Z2875 u103 103)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4300 u90 90),Z7663,(R Z518 u12 12)⟩,⟨(R u95 Z1374 95),(R Z5119 u84 84),(R u95 Z1374 95),(R u95 Z1374 95)⟩,⟨Z2271,Z5608,Z2271,Z2271⟩,⟨(R (R Z3123 u116 116) u128 128),Z6718,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z682,Z4595,Z682,Z682⟩,⟨(R u36 Z1723 36),(R Z5207 u90 90),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R Z2452 u103 103),Z5744,(R Z2452 u103 103),(R Z2452 u103 103)⟩,⟨Z3475,(R Z6840 u28 28),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3829,Z7069,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4944 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1961,(R Z5341 u90 90),Z1961,Z1961⟩,⟨(R u52 Z2681 52),Z5850,(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4158 u84 84),(R Z7413 u28 28),(R u7 Z336 7)⟩,⟨(R u71 Z1161 71),Z5045,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2177,(R Z5417 u90 90),Z2177,Z2177⟩,⟨(R u57 Z2940 57),Z6270,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z578 76),Z4362,(R Z7749 u28 28),(R u76 Z578 76)⟩,⟨(R u95 (R u93 Z1485 93) 95),(R Z5151 u84 84),(R u95 (R u93 Z1485 93) 95),(R u95 (R u93 Z1485 93) 95)⟩,⟨(R Z2321 u61 61),Z5624,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3320,Z6741,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z716 7),Z4654,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1763,Z5242,Z1763,Z1763⟩,⟨Z2491,Z5763,Z2491,Z2491⟩,⟨Z3550,Z6866,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3675,Z6898,(R u1 Z14 1)⟩,⟨(R u76 Z785 76),Z4703,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u52 (R u36 Z1826 36) 52),Z5276,(R u52 (R u36 Z1826 36) 52),(R u52 (R u36 Z1826 36) 52)⟩,⟨(R u121 Z2548 121),Z5787,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z262,Z3884,Z7163,Z262⟩,⟨(R u52 Z980 52),Z4983,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u36 Z2035 36),(R Z5373 u90 90),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R (R Z2766 u118 118) u125 125),Z5958,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z387,Z4227,(R Z7512 u28 28),Z387⟩,⟨(R Z1229 u84 84),(R Z5071 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2222,Z5480,Z2222,Z2222⟩,⟨Z3018,(R Z6494 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z598 76),Z4514,Z7823,(R u76 Z598 76)⟩,⟨(R u95 (R u93 Z1594 93) 95),(R Z5177 u84 84),(R u95 (R u93 Z1594 93) 95),(R u95 (R u93 Z1594 93) 95)⟩,⟨(R u126 Z2391 126),Z5645,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3376,(R Z6783 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3738,Z6939,(R u65 Z31 65)⟩,⟨Z811,(R Z4911 u84 84),Z811,Z811⟩,⟨Z1893,Z5292,Z1893,Z1893⟩,⟨Z2632,Z5809,Z2632,Z2632⟩⟩,⟨⟨Z295,Z4071,Z7274,Z295⟩,⟨Z1072,Z5015,Z1072,Z1072⟩,⟨(R (R Z2081 u100 100) u103 103),(R Z5389 u90 90),(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨Z2850,Z6038,Z2850,Z2850⟩⟩,⟨⟨Z460,(R Z4278 u90 90),(R Z7593 u28 28),Z460⟩,⟨(R u30 Z1305 30),(R Z5092 u84 84),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2242,Z5506,Z2242,Z2242⟩,⟨(R u121 Z3056 121),Z6626,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z653,Z4559,Z653,Z653⟩,⟨(R u65 Z1694 65),(R Z5193 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2428,Z5723,Z2428,Z2428⟩,⟨Z3428,Z6812,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3782,Z7017,(R u65 Z64 65)⟩,⟨Z877,Z4930,Z877,Z877⟩,⟨Z1937,Z5312,Z1937,Z1937⟩,⟨(R u52 (R u36 Z2669 36) 52),Z5831,(R u52 (R u36 Z2669 36) 52),(R u52 (R u36 Z2669 36) 52)⟩⟩,⟨⟨(R u71 Z318 71),Z4115,(R Z7354 u28 28),(R u71 Z318 71)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5033,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2131,(R Z5405 u90 90),Z2131,Z2131⟩,⟨(R u52 Z2884 52),Z6146,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4307 u90 90),(R Z7690 u28 28),(R u76 Z523 76)⟩,⟨(R u95 Z1378 95),(R Z5123 u84 84),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R u76 Z2278 76),Z5612,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6723,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z691,Z4614,Z691,Z691⟩,⟨Z1732,Z5214,Z1732,Z1732⟩,⟨Z2461,Z5750,Z2461,Z2461⟩,⟨Z3501,(R Z6844 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3837,Z7077,(R u71 (R u65 Z126 65) 71)⟩,⟨Z932,(R Z4948 u90 90),Z932,Z932⟩,⟨(R Z1971 u118 118),(R Z5345 u90 90),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u52 (R u36 Z2685 36) 52),Z5855,(R u52 (R u36 Z2685 36) 52),(R u52 (R u36 Z2685 36) 52)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4167 u84 84),Z7437,(R u7 Z340 7)⟩,⟨(R u95 (R u71 Z1169 71) 95),Z5049,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z2186,Z5440,Z2186,Z2186⟩,⟨(R u57 Z2947 57),Z6322,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z582 76),Z4427,(R Z7754 u28 28),(R u76 Z582 76)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5157 u84 84),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2330,Z5628,Z2330,Z2330⟩,⟨Z3324,Z6745,Z3324,Z3324⟩⟩,⟨⟨(R u71 Z736 71),Z4666,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u36 Z1767 36),Z5246,(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨(R Z2501 u128 128),Z5769,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3569,Z6874,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3707,Z6919,(R u65 Z19 65)⟩,⟨Z794,Z4711,Z794,Z794⟩,⟨(R u52 (R u36 Z1830 36) 52),Z5280,(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,⟨(R u52 Z2576 52),Z5791,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨Z269,Z3931,Z7208,Z269⟩,⟨(R u52 Z989 52),Z4987,(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z2044,(R Z5377 u90 90),Z2044,Z2044⟩,⟨(R Z2771 u125 125),Z5978,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u65 Z415 65),Z4236,(R Z7527 u28 28),(R u65 Z415 65)⟩,⟨(R Z1234 u84 84),(R (R Z5077 u84 84) u90 90),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2228,Z5486,Z2228,Z2228⟩,⟨(R u57 Z3022 57),Z6522,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z623 u29 29),Z4530,Z7831,(R Z623 u29 29)⟩,⟨(R u30 Z1620 30),(R Z5181 u84 84),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2401,Z5649,Z2401,Z2401⟩,⟨Z3385,Z6788,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z35,Z3756,Z6976,Z35⟩,⟨(R u65 Z840 65),(R Z4915 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1903,Z5297,Z1903,Z1903⟩,⟨Z2656,Z5814,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z302 7),Z4087,(R Z7297 u28 28),(R u7 Z302 7)⟩,⟨(R u30 Z1081 30),Z5020,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u57 Z2093 57),(R Z5393 u90 90),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2856,Z6070,Z2856,Z2856⟩⟩,⟨⟨(R u76 Z470 76),(R Z4286 u90 90),Z7614,(R u76 Z470 76)⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z5096 u84 84),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R u36 Z2247 36),Z5600,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u121 Z3060 121),Z6674,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u30 Z658 30),Z4570,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u65 Z1701 65),(R Z5199 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2434,Z5727,Z2434,Z2434⟩,⟨Z3445,Z6817,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3806,Z7054,(R u65 Z68 65)⟩,⟨Z887,Z4934,Z887,Z887⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5318 u90 90),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u52 Z2673 52),Z5837,(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4124 u84 84),(R Z7359 u28 28),(R u71 Z324 71)⟩,⟨Z1129,Z5037,Z1129,Z1129⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5409 u90 90),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6202,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z535,Z4327,Z7715,Z535⟩,⟨(R u95 Z1386 95),(R Z5138 u84 84),(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨(R u76 Z2287 76),Z5616,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3254,Z6728,Z3254,Z3254⟩⟩,⟨⟨(R Z701 u94 94),Z4623,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1755,Z5220,Z1755,Z1755⟩,⟨(R (R Z2477 u46 46) u64 64),Z5755,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3517,Z6857,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3859,(R Z7097 u28 28),(R u76 Z178 76)⟩,⟨Z958,Z4953,Z958,Z958⟩,⟨(R Z1976 u118 118),(R Z5349 u90 90),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2732,Z5860,Z2732,Z2732⟩⟩,⟨⟨(R u7 Z344 7),(R Z4172 u84 84),(R Z7449 u28 28),(R u7 Z344 7)⟩,⟨(R u95 (R u71 Z1175 71) 95),Z5054,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨Z2194,Z5462,Z2194,Z2194⟩,⟨(R u121 Z2952 121),(R Z6362 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z586 76),Z4439,(R Z7760 u28 28),(R u76 Z586 76)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5162 u84 84),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R Z2342 u125 125),Z5632,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3335,Z6756,Z3335,Z3335⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z4674,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1805,Z5261,Z1805,Z1805⟩,⟨(R Z2506 u128 128),Z5773,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3613,Z6885,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3713,Z6925,(R u65 Z23 65)⟩,⟨Z798,Z4724,Z798,Z798⟩,⟨(R u52 (R u36 Z1834 36) 52),Z5284,(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,⟨(R (R Z2608 u116 116) u118 118),Z5798,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨Z287,(R Z4052 u84 84),Z7245,Z287⟩,⟨(R Z1049 u29 29),Z5003,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2070,(R Z5381 u90 90),Z2070,Z2070⟩,⟨Z2829,Z5998,Z2829,Z2829⟩⟩,⟨⟨(R u65 Z424 65),Z4246,(R Z7568 u28 28),(R u65 Z424 65)⟩,⟨(R u57 Z1250 57),(R (R Z5081 u84 84) u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2234,Z5494,Z2234,Z2234⟩,⟨(R u57 Z3032 57),(R Z6550 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u93 Z631 93),Z4539,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1649,(R Z5185 u84 84),Z1649,Z1649⟩,⟨Z2405,Z5708,Z2405,Z2405⟩,⟨Z3412,(R Z6796 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3760,(R Z6993 u28 28),(R u1 Z39 1)⟩,⟨(R u65 Z849 65),(R Z4920 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1920 u103 103),Z5301,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2660 u116 116),Z5820,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z308 7),Z4098,Z7303,(R u7 Z308 7)⟩,⟨(R u30 Z1090 30),Z5024,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u121 Z2115 121),(R Z5397 u90 90),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2864,Z6090,Z2864,Z2864⟩⟩,⟨⟨(R Z491 u90 90),(R Z4294 u90 90),Z7631,(R Z491 u90 90)⟩,⟨Z1369,(R Z5101 u84 84),Z1369,Z1369⟩,⟨Z2254,Z5604,Z2254,Z2254⟩,⟨(R (R Z3118 u116 116) u128 128),Z6714,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u30 Z666 30),Z4583,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1712,(R Z5203 u90 90),Z1712,Z1712⟩,⟨Z2443,Z5733,Z2443,Z2443⟩,⟨Z3469,(R Z6829 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z87,Z3821,Z7061,Z87⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4939 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1954,(R Z5322 u90 90),Z1954,Z1954⟩,⟨(R u52 Z2677 52),Z5844,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4140 u84 84),Z7379,(R u71 Z330 71)⟩,⟨(R u7 Z1141 7),Z5041,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2166,(R Z5413 u90 90),Z2166,Z2166⟩,⟨(R (R Z2928 u118 118) u128 128),Z6234,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u76 Z574 76),Z4342,(R Z7743 u28 28),(R u76 Z574 76)⟩,⟨(R u76 Z1430 76),(R Z5145 u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5620,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R (R Z3258 u125 125) u128 128),Z6735,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z705,Z4644,Z705,Z705⟩,⟨(R Z1759 u100 100),Z5238,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2484,Z5759,Z2484,Z2484⟩,⟨Z3528,Z6862,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3864,(R Z7133 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z967 u84 84),Z4958,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1987 7),(R Z5365 u90 90),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2741 u54 54) u61 61),Z5866,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4187 u84 84),Z7464,(R u71 Z364 71)⟩,⟨Z1207,(R Z5060 u84 84),Z1207,Z1207⟩,⟨Z2207,Z5472,Z2207,Z2207⟩,⟨(R u121 Z2957 121),Z6386,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z590 76),Z4450,Z7800,(R u76 Z590 76)⟩,⟨(R u95 (R u93 Z1583 93) 95),(R Z5167 u84 84),(R u95 (R u93 Z1583 93) 95),(R u95 (R u93 Z1583 93) 95)⟩,⟨(R Z2347 u125 125),Z5636,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3351,Z6764,Z3351,Z3351⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),Z4683,(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R Z1817 u103 103),Z5266,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u57 Z2518 57),Z5778,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3651,Z6889,Z3651,Z3651⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39363 ok39363)
