import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s33009 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1080947480969445400) (lf 90117) (lf 90117)) (node (lf 125906229502117) (lf 123159932829786) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490512009) (lf 1130493677161185312) (lf 13490512009) (lf 13490512009)) (node (lf 8523800679) (lf 1071971072872398928) (lf 8523800679) (lf 8523800679))) (node (node (lf 81000834017446539126980612) (lf 8412580074508629049372) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449485359) (lf 1008916274136842312) (lf 7449485359) (lf 7449485359)) (node (lf 14430134467) (lf 1130514570432561222) (lf 14430134467) (lf 14430134467)) (lf 3260685)) (node (node (lf 10256777044238889312262) (lf 8486511174787770613804) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 105015642742935) (lf 8486484176279750525014) (lf 105015642742935) (lf 105015642742935)) (node (lf 123710025195735) (lf 828743704692031500) (lf 123710025195735) (lf 123710025195735)) (lf 3440961)) (node (node (lf 846764701413228684) (lf 900819989488533558) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 4765294659) (lf 1130496974085505032) (lf 4765294659) (lf 4765294659)) (node (lf 61030076604459) (lf 999900282413105174) (lf 61030076604459) (lf 61030076604459)) (lf 3506559))) (node (node (node (lf 1597587) (lf 9150593950447406153752) (lf 1597587) (lf 1597587)) (node (lf 12416508069) (lf 136354743648356) (lf 12416508069) (lf 12416508069)) (node (lf 14631395522) (lf 1130507971080994852) (lf 14631395522) (lf 14631395522)) (lf 16712130745)) (node (node (lf 2214731789) (lf 1035913683047907356) (lf 2214731789) (lf 2214731789)) (node (lf 12953460909) (lf 9150593976835685220424) (lf 12953460909) (lf 12953460909)) (node (lf 14967038103) (lf 5682263782215928414216) (lf 14967038103) (lf 14967038103)) (lf 3293463)) (node (node (lf 1261021641035644936) (lf 8412580087702768582708) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 106115288703129) (lf 8412724223781565628506) (lf 106115288703129) (lf 106115288703129)) (node (lf 17248821409) (lf 828750301761896460) (lf 17248821409) (lf 17248821409)) (lf 3244363)) (node (node (lf 53328528777241) (lf 8855419040162426601526) (lf 53328528777241) (lf 53328528777241)) (node (lf 55530505183301) (lf 1130496974353940492) (lf 55530505183301) (lf 55530505183301)) (node (lf 69826438324327) (lf 891813892027105312) (lf 69826438324327) (lf 69826438324327)) (lf 105561572507659))) (node (node (node (lf 11074084997) (lf 8043591149838238384156) (lf 11074084997) (lf 11074084997)) (node (lf 58827026571307) (lf 9150485886046581620800) (lf 58827026571307) (lf 58827026571307)) (node (lf 6376005711) (lf 1130500274902138922) (lf 6376005711) (lf 6376005711)) (lf 17249018081)) (node (node (lf 14161191059) (lf 8855446047466539712540) (lf 14161191059) (lf 14161191059)) (node (lf 1387137825643986964) (lf 1117002667207360584) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1646745) (lf 7674566185375712411656) (lf 1646745) (lf 1646745)) (lf 3162407)) (node (node (lf 12416393365) (lf 8412679166894570913844) (lf 12416393365) (lf 12416393365)) (node (lf 69823350956087) (lf 1026943868799320160) (lf 69823350956087) (lf 69823350956087)) (node (lf 1062975421309026468) (lf 999900281742016524) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3375457)) (node (node (lf 1335331) (lf 119859653066816) (lf 1335331) (lf 1335331)) (node (lf 56630151028807) (lf 1130507970007253012) (lf 56630151028807) (lf 56630151028807)) (node (lf 132507192107217) (lf 828759099599880230) (lf 132507192107217) (lf 132507192107217)) (lf 702645113209454616))) (node (node (node (lf 79791760533807327459983364) (lf 109961632350236) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 97318390292621) (lf 8855419045659984740416) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553901283135817486237712) (lf 1130534360165761072) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3326211)) (node (node (lf 86321931657349) (lf 11543347244) (lf 86321931657349) (lf 86321931657349)) (node (lf 65425170161687) (lf 1080987063388209228) (lf 65425170161687) (lf 65425170161687)) (node (lf 745501) (lf 7305793433487435923464) (lf 745501) (lf 745501)) (lf 3391797)) (node (node (lf 1286173) (lf 119858981978166) (lf 1286173) (lf 1286173)) (node (lf 106115691421857) (lf 1080989263351119972) (lf 106115691421857) (lf 106115691421857)) (node (lf 1108016365720846502) (lf 882806691967041556) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3482023)) (node (node (lf 55528894341157) (lf 136352864600136) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646665) (lf 1130517865746268182) (lf 1646665) (lf 1646665)) (node (lf 2056439) (lf 882809992917844030) (lf 2056439) (lf 2056439)) (lf 8486367048604578218008)))) (node (node (node (node (lf 286727) (lf 8265105198911463276568) (lf 286727) (lf 286727)) (node (lf 1368103) (lf 131956025983066) (lf 1368103) (lf 1368103)) (node (lf 14027399305) (lf 138001058627616) (lf 14027399305) (lf 14027399305)) (node (lf 7986798647) (lf 8191237178713918963774) (lf 7986798647) (lf 7986798647))) (node (node (lf 11543879812) (lf 9150449837458353291292) (lf 11543879812) (lf 11543879812)) (node (lf 4228243495) (lf 1080973869248512072) (lf 4228243495) (lf 4228243495)) (node (lf 1728709) (lf 1130517869235929162) (lf 1728709) (lf 1728709)) (lf 3211535)) (node (node (lf 14429659287) (lf 105565196386356) (lf 14429659287) (lf 14429659287)) (node (lf 9076626847213796245654) (lf 981902374967394390) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123160269373654) (lf 7453151215494289850380) (lf 123160269373654) (lf 123160269373654)) (lf 3195205)) (node (node (lf 1319063) (lf 1035927976699068470) (lf 1319063) (lf 1319063)) (node (lf 6644392003) (lf 1130511267736879112) (lf 6644392003) (lf 6644392003)) (node (lf 16175177901) (lf 7453376400973216923670) (lf 16175177901) (lf 16175177901)) (lf 11543085067))) (node (node (node (lf 872488965) (lf 9150611964845915668504) (lf 872488965) (lf 872488965)) (node (lf 12416508041) (lf 136354877866086) (lf 12416508041) (lf 12416508041)) (node (lf 14631395522) (lf 1130525563267301412) (lf 14631395522) (lf 14631395522)) (lf 2105595)) (node (node (lf 3288473609) (lf 85770363306012) (lf 3288473609) (lf 3288473609)) (node (lf 131954281685164) (lf 8855464086054305038408) (lf 131954281685164) (lf 131954281685164)) (node (lf 122609976533143) (lf 7674512142180183867400) (lf 122609976533143) (lf 122609976533143)) (lf 3162395)) (node (node (lf 84122774184073) (lf 7896107282434980642868) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953526425) (lf 1008926171754922074) (lf 12953526425) (lf 12953526425)) (node (lf 15504023779) (lf 828752500785184780) (lf 15504023779) (lf 15504023779)) (lf 3211601)) (node (node (lf 10625612834976674545680) (lf 1008906379203444790) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 11953940561512800755716) (lf 1130512367516958732) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 110621361578709332299202606) (lf 7231979448788838760480) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 1008926169741606919))) (node (node (node (lf 13221601413) (lf 8855247889082935050268) (lf 13221601413) (lf 13221601413)) (node (lf 10994736874783047434250) (lf 1026926274868248640) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7449731147) (lf 1130512369530224682) (lf 7449731147) (lf 7449731147)) (lf 17248821441)) (node (node (lf 14161240211) (lf 9150611967044938924060) (lf 14161240211) (lf 14161240211)) (node (lf 99517816152213) (lf 1080981565829988428) (lf 99517816152213) (lf 99517816152213)) (node (lf 6376087627) (lf 6494019600652427411464) (lf 6376087627) (lf 6376087627)) (lf 3309863)) (node (node (lf 12416393353) (lf 8412724202890844700724) (lf 12416393353) (lf 12416393353)) (node (lf 1432213955031851054) (lf 1080987063388291168) (lf 1432213955031851054) (lf 1432213955031851054)) (node (lf 7449927719) (lf 7010438369321756573716) (lf 7449927719) (lf 7449927719)) (lf 3375461)) (node (node (lf 11208532131) (lf 12885770304) (lf 11208532131) (lf 11208532131)) (node (lf 98531217785703672605851654) (lf 1130534358286712852) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132507057660081) (lf 909828290939273254) (lf 132507057660081) (lf 132507057660081)) (lf 8486313005409049673752))) (node (node (node (lf 10268778629) (lf 123155772080156) (lf 10268778629) (lf 10268778629)) (node (lf 130304007577741) (lf 8855446067257749012544) (lf 130304007577741) (lf 130304007577741)) (node (lf 131956429430984) (lf 138002669437008) (lf 131956429430984) (lf 131956429430984)) (lf 3514795)) (node (node (lf 12147957909) (lf 136350985551916) (lf 12147957909) (lf 12147957909)) (node (lf 11437512784544503578646) (lf 1080989262411497548) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1567305452923486236) (lf 7453376393276635529224) (lf 1567305452923486236) (lf 1567305452923486236)) (lf 3522869)) (node (node (lf 15944730714125) (lf 12214681654) (lf 15944730714125) (lf 15944730714125)) (node (lf 141300197744801) (lf 1080990362862747750) (lf 141300197744801) (lf 141300197744801)) (node (lf 9076870067985174806694) (lf 7674755343157132083220) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408249)) (node (node (lf 12148056227) (lf 15301640268) (lf 12148056227) (lf 12148056227)) (node (lf 5436416071) (lf 1130493676758532122) (lf 5436416071) (lf 5436416071)) (node (lf 2056419) (lf 999903583229689918) (lf 2056419) (lf 2056419)) (lf 864774699795087384)))) (node (node (node (node (lf 286739) (lf 8265123213309972791320) (lf 286739) (lf 286739)) (node (lf 10847144912193109417990) (lf 126458870415456) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 50032947060803) (lf 1130514567882424352) (lf 50032947060803) (lf 50032947060803)) (node (lf 16712130743) (lf 8191291221909447508030) (lf 16712130743) (lf 16712130743))) (node (node (lf 385041) (lf 8265042150715703230492) (lf 385041) (lf 385041)) (node (lf 35737416622125) (lf 8265105225299742343240) (lf 35737416622125) (lf 35737416622125)) (node (lf 1761367) (lf 1130534362313244752) (lf 1761367) (lf 1761367)) (lf 3326223)) (node (node (lf 14429905047) (lf 125356405981236) (lf 14429905047) (lf 14429905047)) (node (lf 12416639157) (lf 9150593984532266614870) (lf 12416639157) (lf 12416639157)) (node (lf 6510223393) (lf 828744804203675660) (lf 6510223393) (lf 6510223393)) (lf 3211591)) (node (node (lf 1564827) (lf 8043744286519220420662) (lf 1564827) (lf 1564827)) (node (lf 15235326147) (lf 1130525561388253192) (lf 15235326147) (lf 15235326147)) (node (lf 62129856929895) (lf 7305631313796454940698) (lf 62129856929895) (lf 62129856929895)) (lf 622599))) (node (node (node (lf 1409392645) (lf 9150666008041444212760) (lf 1409392645) (lf 1409392645)) (node (lf 12416589961) (lf 1032298) (lf 12416589961) (lf 12416589961)) (node (lf 42336231399437) (lf 138001058676774) (lf 42336231399437) (lf 42336231399437)) (lf 2105533)) (node (node (lf 5436219409) (lf 8265123215508996046876) (lf 5436219409) (lf 5436219409)) (node (lf 12148170915) (lf 8855473093253559795784) (lf 12148170915) (lf 12148170915)) (node (lf 2040023) (lf 7674521149379438624776) (lf 2040023) (lf 2040023)) (lf 3293467)) (node (node (lf 10805780631) (lf 9150485879449511854132) (lf 10805780631) (lf 10805780631)) (node (lf 12953559213) (lf 8855473103149164445786) (lf 12953559213) (lf 12953559213)) (node (lf 15504007331) (lf 7305676342096147333132) (lf 15504007331) (lf 15504007331)) (lf 3359063)) (node (node (lf 12953329821) (lf 1035927978309894198) (lf 12953329821) (lf 12953329821)) (node (lf 15369576645) (lf 1130485979774369812) (lf 15369576645) (lf 15369576645)) (node (lf 16108085478) (lf 7305676355290286866468) (lf 16108085478) (lf 16108085478)) (lf 7379400274593406222360))) (node (node (node (lf 73735) (lf 819740899189112860) (lf 73735) (lf 73735)) (node (lf 11544125602) (lf 8043744292016778559552) (lf 11544125602) (lf 11544125602)) (node (lf 1712209) (lf 1130534359763107882) (lf 1712209) (lf 1712209)) (lf 3195139)) (node (node (lf 29139004497941) (lf 9150666010240467468316) (lf 29139004497941) (lf 29139004497941)) (node (lf 846777897163571348) (lf 1026940568519524428) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 122610245001371) (lf 936849886690279432) (lf 122610245001371) (lf 122610245001371)) (lf 3244331)) (node (node (lf 1270030489893355530) (lf 8486529193584326639668) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 12886466742) (lf 1080987064327864416) (lf 12886466742) (lf 12886466742)) (node (lf 131407143526599) (lf 7305604288900155785236) (lf 131407143526599) (lf 131407143526599)) (lf 3309929)) (node (node (lf 11476983971) (lf 13422395464) (lf 11476983971) (lf 11476983971)) (node (lf 127007083520195) (lf 1130494776001740822) (lf 127007083520195) (lf 127007083520195)) (node (lf 1085498367919390896) (lf 828759099868315690) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 105563317338136))) (node (node (node (lf 106507) (lf 131951865233436) (lf 106507) (lf 106507)) (node (lf 8707709976289488486564) (lf 1026926276613275712) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 131956429430984) (lf 1130512370872401982) (lf 131956429430984) (lf 131956429430984)) (lf 3211529)) (node (node (lf 12147925125) (lf 8486403088396713525292) (lf 12147925125) (lf 12147925125)) (node (lf 101717107957911) (lf 1080990361923141708) (lf 101717107957911) (lf 101717107957911)) (node (lf 69825498701911) (lf 8191291192222633558024) (lf 69825498701911) (lf 69825498701911)) (lf 3473719)) (node (node (lf 88521223397517) (lf 7379562420672666271798) (lf 88521223397517) (lf 88521223397517)) (node (lf 141300197630113) (lf 1117024657439916144) (lf 141300197630113) (lf 141300197630113)) (node (lf 8121098343) (lf 828753600967917590) (lf 8121098343) (lf 8121098343)) (lf 3539321)) (node (node (lf 125906229436579) (lf 16643981388) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535120437257) (lf 138001058578458) (lf 44535120437257) (lf 44535120437257)) (node (lf 1859763) (lf 936856486981271620) (lf 1859763) (lf 1859763)) (lf 8855337958876459368472)))) (node (node (node (node (lf 1204357) (lf 8412724187497681911832) (lf 1204357) (lf 1204357)) (node (lf 15503646887) (lf 15033417824) (lf 15503646887) (lf 15503646887)) (node (lf 99739700883462732043010058) (lf 1130494776941264932) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1117028512710705334) (lf 7674755370644922777670) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 647175) (lf 8855337961075482624028) (lf 647175) (lf 647175)) (node (lf 11216124826914795126800) (lf 981894677043822664) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12618104422856248573974) (lf 5903588682303826657288) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3162391)) (node (node (lf 13745439023113) (lf 136351522422836) (lf 13745439023113) (lf 13745439023113)) (node (lf 136902151184567) (lf 1035945570495938646) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101321377) (lf 828747003226963980) (lf 15101321377) (lf 15101321377)) (lf 3342663)) (node (node (lf 1827007) (lf 8265123229802647207990) (lf 1827007) (lf 1827007)) (node (lf 14161633475) (lf 1130488178260787212) (lf 14161633475) (lf 14161633475)) (node (lf 69826572574823) (lf 7674728324857902694426) (lf 69826572574823) (lf 69826572574823)) (lf 868363))) (node (node (node (lf 4630683653) (lf 8264916049926136627228) (lf 4630683653) (lf 4630683653)) (node (lf 101166211170440) (lf 900825483691229248) (lf 101166211170440) (lf 101166211170440)) (node (lf 5436448781) (lf 1130514568285077542) (lf 5436448781) (lf 5436448781)) (lf 1720444884563640414)) (node (node (lf 1812127763) (lf 981870489130188828) (lf 1812127763) (lf 1812127763)) (node (lf 819754100241744018) (lf 1117002666804592712) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1843401) (lf 7674539163777948139528) (lf 1843401) (lf 1843401)) (lf 3244321)) (node (node (lf 88520954912905) (lf 1026919677798481972) (lf 88520954912905) (lf 88520954912905)) (node (lf 12684992669) (lf 1080983765792981082) (lf 12684992669) (lf 12684992669)) (node (lf 1603336999258325028) (lf 882806691430170636) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3244383)) (node (node (lf 15101075617) (lf 1080963974583681078) (lf 15101075617) (lf 15101075617)) (node (lf 1026930679425286276) (lf 1130494775867523092) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7584210993) (lf 936849888569327652) (lf 7584210993) (lf 7584210993)) (lf 8486204919017992585240))) (node (node (node (lf 1122313) (lf 8486322014807327686684) (lf 1122313) (lf 1122313)) (node (lf 26941055131661) (lf 8265123235300205346880) (lf 26941055131661) (lf 26941055131661)) (node (lf 62127843418185) (lf 1130512369932877872) (lf 62127843418185) (lf 62127843418185)) (lf 3260675)) (node (node (lf 10268876947) (lf 8043600165833586163756) (lf 10268876947) (lf 10268876947)) (node (lf 1499191) (lf 119855223881804) (lf 1499191) (lf 1499191)) (node (lf 1126020317460381850) (lf 7305766411889671651336) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3244337)) (node (node (lf 10537361555) (lf 105565330604086) (lf 10537361555) (lf 10537361555)) (node (lf 175926223028272) (lf 1035953267077333092) (lf 175926223028272) (lf 175926223028272)) (node (lf 135805726941351) (lf 7305631310497920057364) (lf 135805726941351) (lf 135805726941351)) (lf 3285391)) (node (node (lf 15235113123) (lf 125357748158536) (lf 15235113123) (lf 15235113123)) (node (lf 126457260597442) (lf 1130507970141470742) (lf 126457260597442) (lf 126457260597442)) (node (lf 974899) (lf 7231979454286396899370) (lf 974899) (lf 974899)) (lf 10201415704))) (node (node (node (lf 1155085) (lf 864776895462899740) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488437388) (lf 1116998268758081600) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1794259) (lf 1130534361105285182) (lf 1794259) (lf 1794259)) (lf 3326217)) (node (node (lf 47832446984211) (lf 963864886713696300) (lf 47832446984211) (lf 47832446984211)) (node (lf 135802102669463) (lf 1117024657037197388) (lf 135802102669463) (lf 135802102669463)) (node (lf 69825364418639) (lf 6051198665889813790732) (lf 69825364418639) (lf 69825364418639)) (lf 3277119)) (node (node (lf 88521223348365) (lf 8043681236124437119030) (lf 88521223348365) (lf 88521223348365)) (node (lf 9445602264933595480224) (lf 1130488177992351752) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7584129097) (lf 855785094336987158) (lf 7584129097) (lf 7584129097)) (lf 3359103)) (node (node (lf 12148056197) (lf 126458199326806) (lf 12148056197) (lf 12148056197)) (node (lf 114912455614661) (lf 1130514567479771162) (lf 114912455614661) (lf 114912455614661)) (node (lf 8523817079) (lf 1071965575314260038) (lf 8523817079) (lf 8523817079)) (lf 981868287690899480))))) (node (node (node (node (node (lf 155653) (lf 1116976278525280280) (lf 155653) (lf 155653)) (node (lf 125905692565637) (lf 125358956118106) (lf 125905692565637) (lf 125905692565637)) (node (lf 14027399365) (lf 1130494776672829472) (lf 14027399365) (lf 14027399365)) (node (lf 8523800663) (lf 1071978769453793374) (lf 8523800663) (lf 8523800663))) (node (node (lf 95118293049477) (lf 8486367050803601473564) (lf 95118293049477) (lf 95118293049477)) (node (lf 3154468903) (lf 1026930672914759752) (lf 3154468903) (lf 3154468903)) (node (lf 14430134419) (lf 1130517868967493702) (lf 14430134419) (lf 14430134419)) (lf 3293453)) (node (node (lf 10256777044238822162438) (lf 8855446056262632734764) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 7010591510958326464662) (lf 981902373625217110) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101321435) (lf 7010429357724455305228) (lf 15101321435) (lf 15101321435)) (lf 3522881)) (node (node (lf 846763051944411276) (lf 981884780365316150) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 5033730115) (lf 1130500272620437512) (lf 5033730115) (lf 5033730115)) (node (lf 1630363545429098570) (lf 1071957876451164182) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3539327))) (node (node (node (lf 1597603) (lf 1008889887871205400) (lf 1597603) (lf 1597603)) (node (lf 11208532105) (lf 15301853284) (lf 11208532105) (lf 11208532105)) (node (lf 1663170) (lf 1130511269615927332) (lf 1663170) (lf 1663170)) (lf 17249018041)) (node (node (lf 3288473613) (lf 85769021128732) (lf 3288473613) (lf 3288473613)) (node (lf 16174686381) (lf 1008916276150272072) (lf 16174686381) (lf 16174686381)) (node (lf 16577650887) (lf 5903624711100845686792) (lf 16577650887) (lf 16577650887)) (lf 3326231)) (node (node (lf 1261025489527685128) (lf 8486367063997741006900) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 136902151184565) (lf 8486511200076538052698) (lf 136902151184565) (lf 136902151184565)) (node (lf 1153045214564843680) (lf 7010483400919983849484) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3342667)) (node (node (lf 53330676293661) (lf 981884782781349942) (lf 53330676293661) (lf 53330676293661)) (node (lf 11953832472922519257092) (lf 1130500272888872972) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 61030076833871) (lf 936849888300892192) (lf 61030076833871) (lf 61030076833871)) (lf 1008916274136809479))) (node (node (node (lf 13221568645) (lf 8264952078723155656732) (lf 13221568645) (lf 13221568645)) (node (lf 10994466657705893576714) (lf 900825487046672448) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449747535) (lf 138001058709546) (lf 7449747535) (lf 7449747535)) (lf 17249018049)) (node (node (lf 12013723795) (lf 9150593952646429409308) (lf 12013723795) (lf 12013723795)) (node (lf 169328347742228) (lf 981902372551442508) (lf 169328347742228) (lf 169328347742228)) (node (lf 2039961) (lf 6272631650169745866760) (lf 2039961) (lf 2039961)) (lf 3211559)) (node (node (lf 101715631349897) (lf 8855401024664405458996) (lf 101715631349897) (lf 101715631349897)) (node (lf 69823350956079) (lf 8855473106447699329120) (lf 69823350956079) (lf 69823350956079)) (node (lf 129757741613220) (lf 7231979437793722482700) (lf 129757741613220) (lf 129757741613220)) (lf 3408225)) (node (node (lf 2617548835) (lf 123158187999296) (lf 2617548835) (lf 2617548835)) (node (lf 56630687899719) (lf 1130512368053829652) (lf 56630687899719) (lf 56630687899719)) (node (lf 141303419363537) (lf 855785095410728998) (lf 141303419363537) (lf 141303419363537)) (lf 8486276976612030644248))) (node (node (node (lf 9740205138888510980100) (lf 10469605404) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 95119232770189) (lf 981890280339488832) (lf 95119232770189) (lf 95119232770189)) (node (lf 101553901350691461298487312) (lf 138001461477438) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3350935)) (node (node (lf 99516339658901) (lf 119858310889516) (lf 99516339658901) (lf 99516339658901)) (node (lf 65424633159703) (lf 1117015860944044108) (lf 65424633159703) (lf 65424633159703)) (node (lf 794701) (lf 7453367386077380771848) (lf 794701) (lf 794701)) (lf 3424565)) (node (node (lf 18143888236565) (lf 123157516910646) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691389105) (lf 1080990361923174502) (lf 106115691389105) (lf 106115691389105)) (node (lf 1071983720075411622) (lf 891813891221798932) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3391859)) (node (node (lf 55528894275589) (lf 13422805064) (lf 55528894275589) (lf 55528894275589)) (node (lf 44535120453701) (lf 1130525562327777302) (lf 44535120453701) (lf 44535120453701)) (node (lf 2023651) (lf 891817192172601406) (lf 2023651) (lf 2023651)) (lf 864774698452910104)))) (node (node (node (node (lf 155659) (lf 8412679151501408124952) (lf 155659) (lf 155659)) (node (lf 10846928735012479320070) (lf 136354072559706) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 936859236700815496) (lf 1130507970812559392) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7986667575) (lf 7674737351848366751806) (lf 7986667575) (lf 7986667575))) (node (node (lf 11544002701) (lf 864776898818342940) (lf 11544002701) (lf 11544002701)) (node (lf 7449468967) (lf 1117002666804346952) (lf 7449468967) (lf 7449468967)) (node (lf 1728661) (lf 1130525565817438282) (lf 1728661) (lf 1728661)) (lf 3244303)) (node (node (lf 118209782161559) (lf 109963242962996) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653869361651826838) (lf 8412724221582542372950) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843297) (lf 7674512144379207122956) (lf 1843297) (lf 1843297)) (lf 3227973)) (node (node (lf 1564833) (lf 1080963973643862070) (lf 1564833) (lf 1564833)) (node (lf 13356277955) (lf 1130512367248523272) (lf 13356277955) (lf 13356277955)) (node (lf 15906676909) (lf 7674755344256643710998) (lf 15906676909) (lf 15906676909)) (lf 864791188308672523))) (node (node (node (lf 1409359877) (lf 1026904286380720152) (lf 1409359877) (lf 1409359877)) (node (lf 12416589989) (lf 15436071014) (lf 12416589989) (lf 12416589989)) (node (lf 44535388921925) (lf 1130534359360454692) (lf 44535388921925) (lf 44535388921925)) (lf 2056429)) (node (node (lf 5435957257) (lf 8265105201110486532124) (lf 5435957257) (lf 5435957257)) (node (lf 1466419) (lf 9150611991234194735176) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 828744803935240200) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3195163)) (node (node (lf 101715094462613) (lf 8265042163909842763828) (lf 101715094462613) (lf 101715094462613)) (node (lf 16711688377) (lf 9150612001129799385178) (lf 16711688377) (lf 16711688377)) (node (lf 15369789635) (lf 7305649320498383061004) (lf 15369789635) (lf 15369789635)) (lf 3244369)) (node (node (lf 10625756950164750401552) (lf 8855446061760190873654) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 13490495683) (lf 1130514566540247052) (lf 13490495683) (lf 13490495683)) (node (lf 16108085478) (lf 7674737335355692335136) (lf 16108085478) (lf 16108085478)) (lf 1026943867054456839))) (node (node (node (lf 11074183301) (lf 810733703289798684) (lf 11074183301) (lf 11074183301)) (node (lf 11544125602) (lf 1035933474257207360) (lf 11544125602) (lf 11544125602)) (node (lf 6375989319) (lf 1130514568553513002) (lf 6375989319) (lf 6375989319)) (lf 1157561459784024256)) (node (node (lf 7748434236364146507923) (lf 1026906485403975708) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973625493) (lf 1117010363385823308) (lf 101716973625493) (lf 101716973625493)) (node (lf 6376087579) (lf 855785093397463048) (lf 6376087579) (lf 6376087579)) (lf 3326247)) (node (node (lf 6789122479188201341064) (lf 8486511179185817124916) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11732696719620923899950) (lf 1117015860944126048) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 6912794663) (lf 7674521155976508391444) (lf 6912794663) (lf 6912794663)) (lf 3391845)) (node (node (lf 11476967587) (lf 131954281152576) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821732469624815622) (lf 1130488178931875862) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 141303419117745) (lf 936849888703545382) (lf 141303419117745) (lf 141303419117745)) (lf 100065759117336))) (node (node (node (lf 13490004101) (lf 125354795368476) (lf 13490004101) (lf 13490004101)) (node (lf 103915460010125) (lf 9150593972437638709312) (lf 103915460010125) (lf 103915460010125)) (node (lf 15034097864) (lf 138003608961118) (lf 15034097864) (lf 15034097864)) (lf 3547567)) (node (node (lf 99516339626117) (lf 11543756844) (lf 99516339626117) (lf 99516339626117)) (node (lf 11437512780695877238806) (lf 1117018059967332428) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1826911) (lf 7674737322161552801800) (lf 1826911) (lf 1826911)) (lf 3359031)) (node (node (lf 18143888187405) (lf 131953610063926) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115557105825) (lf 1117019159881777254) (lf 106115557105825) (lf 106115557105825)) (node (lf 7584145509) (lf 828747003898052630) (lf 7584145509) (lf 7584145509)) (lf 3424633)) (node (node (lf 15369281699) (lf 15435874380) (lf 15369281699) (lf 15369281699)) (node (lf 44535120453641) (lf 1130494776270176282) (lf 44535120453641) (lf 44535120453641)) (node (lf 2056403) (lf 1071961177267748926) (lf 2056403) (lf 2056403)) (lf 900803493458673688)))) (node (node (node (node (lf 548883) (lf 8855419023669752184856) (lf 548883) (lf 548883)) (node (lf 88859811120685952352403462) (lf 15033253984) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979623499) (lf 1130517866417356832) (lf 58829979623499) (lf 58829979623499)) (node (lf 16577781975) (lf 7674737355146901635140) (lf 16577781975) (lf 16577781975))) (node (node (lf 647185) (lf 8412616103305648078876) (lf 647185) (lf 647185)) (node (lf 35737416605713) (lf 8855401035659521736776) (lf 35737416605713) (lf 35737416605713)) (node (lf 52232641372183) (lf 1130534363252768862) (lf 52232641372183) (lf 52232641372183)) (lf 3195157)) (node (node (lf 963870386017198226) (lf 126455917625396) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 136901614297269) (lf 1008923972731666518) (lf 136901614297269) (lf 136901614297269)) (node (lf 1585320401457250336) (lf 7231799293808627335180) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3227975)) (node (node (lf 1826971) (lf 8265105215404137693238) (lf 1826971) (lf 1826971)) (node (lf 13624729795) (lf 1130534357481406472) (lf 13624729795) (lf 13624729795)) (node (lf 69826572574827) (lf 7674566195271317061658) (lf 69826572574827) (lf 69826572574827)) (lf 622603))) (node (node (node (lf 2483134469) (lf 94568469331996) (lf 2483134469) (lf 2483134469)) (node (lf 828759099600830600) (lf 136355548954736) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5167996941) (lf 1130507971215212582) (lf 5167996941) (lf 5167996941)) (lf 1941693)) (node (node (lf 1204243) (lf 8412697168098940895260) (lf 1204243) (lf 1204243)) (node (lf 12148170899) (lf 9150620998433449492552) (lf 12148170899) (lf 12148170899)) (node (lf 1761433) (lf 5903651732698609958920) (lf 1761433) (lf 1761433)) (lf 3326235)) (node (node (lf 101715094462601) (lf 900818889976905780) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953559197) (lf 1035947769519194202) (lf 12953559197) (lf 12953559197)) (node (lf 1035953273856082082) (lf 828759097855049740) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3424599)) (node (node (lf 15100813469) (lf 1080963973644107830) (lf 15100813469) (lf 15100813469)) (node (lf 13490495621) (lf 1130488178797658132) (lf 13490495621) (lf 13490495621)) (node (lf 1958118) (lf 828759099465662500) (lf 1958118) (lf 1958118)) (lf 702645109854011416))) (node (node (node (lf 188423) (lf 8043600157037493141532) (lf 188423) (lf 188423)) (node (lf 1400994) (lf 8265105220901695832128) (lf 1400994) (lf 1400994)) (node (lf 53331750412361) (lf 138001058758704) (lf 53331750412361) (lf 53331750412361)) (lf 3219847)) (node (node (lf 83417800140907063963435012) (lf 1116978477951549468) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 828761849185206420) (lf 1035947767908483148) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1126021967331868874) (lf 999900281473581064) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3309867)) (node (node (lf 10404368996933625331722) (lf 1026919679543509044) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1581121) (lf 1117015861346893920) (lf 1581121) (lf 1581121)) (node (lf 131407143526567) (lf 7674539170375017906196) (lf 131407143526567) (lf 131407143526567)) (lf 3342697)) (node (node (lf 12013854883) (lf 117661166649416) (lf 12013854883) (lf 12013854883)) (node (lf 127008023060679) (lf 1130496975025029142) (lf 127008023060679) (lf 127008023060679)) (node (lf 9445818464107209818288) (lf 7305703380186586021930) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 109961363914776))) (node (node (node (lf 221195) (lf 136349911810076) (lf 221195) (lf 221195)) (node (lf 8707655931444491223180) (lf 1035933474525855808) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1728595) (lf 1130514569895690302) (lf 1728595) (lf 1728595)) (lf 3227913)) (node (node (lf 6641530511650192507012) (lf 8043744281021662281772) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 105015777091751) (lf 1117019159478976588) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909938767) (lf 5534689831825006821388) (lf 52232909938767) (lf 52232909938767)) (lf 3522871)) (node (node (lf 103914654638235) (lf 864791191127326774) (lf 103914654638235) (lf 103914654638235)) (node (lf 7121298999747529801888) (lf 1130480481410842632) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7584145481) (lf 828755799991205910) (lf 7584145481) (lf 7584145481)) (lf 3187075)) (node (node (lf 12148121765) (lf 1032268) (lf 12148121765) (lf 12148121765)) (node (lf 4899512329) (lf 1130507970409906202) (lf 4899512329) (lf 4899512329)) (node (lf 1728691) (lf 999906881764573252) (lf 1728691) (lf 1728691)) (lf 9150485864056349065240)))) (node (node (node (node (lf 1335429) (lf 8486511163792654336024) (lf 1335429) (lf 1335429)) (node (lf 127005875298467) (lf 126459138850916) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291179273090748661770) (lf 1130496975964553252) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2039929) (lf 8191291226307494019142) (lf 2039929) (lf 2039929))) (node (node (lf 647215) (lf 9150485866255372320796) (lf 647215) (lf 647215)) (node (lf 91882494649641645491191824) (lf 9150566955237920948296) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14430134471) (lf 6051162634893771505672) (lf 14430134471) (lf 14430134471)) (lf 3211543)) (node (node (lf 18143619768329) (lf 12080627764) (lf 18143619768329) (lf 18143619768329)) (node (lf 12416639129) (lf 9150666042126304673878) (lf 12416639129) (lf 12416639129)) (node (lf 123710025113761) (lf 7010456379322219577356) (lf 123710025113761) (lf 123710025113761)) (lf 3457353)) (node (node (lf 999903581619568790) (lf 8412697182392592056374) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 15235375299) (lf 1130491476795719692) (lf 15235375299) (lf 15235375299)) (node (lf 62129856897103) (lf 828753601639006240) (lf 62129856897103) (lf 62129856897103)) (lf 16643981323))) (node (node (node (lf 4630814725) (lf 7379508363183486566428) (lf 4630814725) (lf 4630814725)) (node (lf 101166882275464) (lf 7896107289032050409536) (lf 101166882275464) (lf 101166882275464)) (node (lf 12248998395249496195084) (lf 1130517866820010022) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 1720444884563640382)) (node (node (lf 10134659219) (lf 8412724189696705167388) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 109959619362888) (lf 1482805) (lf 1482805)) (node (lf 2040033) (lf 828750301493461000) (lf 2040033) (lf 2040033)) (lf 3277089)) (node (node (lf 10805780629) (lf 1035926877187440692) (lf 10805780629) (lf 10805780629)) (node (lf 864795044384964764) (lf 1117012562812010586) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 129757741859012) (lf 891813890684928012) (lf 129757741859012) (lf 129757741859012)) (lf 3277151)) (node (node (lf 106113677893785) (lf 109964048269376) (lf 106113677893785) (lf 106113677893785)) (node (lf 1630279) (lf 1130496974890811412) (lf 1630279) (lf 1630279)) (node (lf 62129856716849) (lf 999900283352629284) (lf 62129856716849) (lf 62129856716849)) (lf 702645111867277336))) (node (node (node (lf 13745036271621) (lf 819740901202378780) (lf 13745036271621) (lf 13745036271621)) (node (lf 24741897609229) (lf 8412697187890150195264) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192781) (lf 1130514568956166192) (lf 62128917192781) (lf 62128917192781)) (lf 3285391)) (node (node (lf 99516339626131) (lf 8412535047308448284716) (lf 99516339626131) (lf 99516339626131)) (node (lf 34638307680279) (lf 1026943867054456908) (lf 34638307680279) (lf 34638307680279)) (node (lf 9224371956382669815962) (lf 7674701293364533772296) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3260721)) (node (node (lf 14698127515) (lf 109963377180726) (lf 14698127515) (lf 14698127515)) (node (lf 175926223028256) (lf 1080989262411546724) (lf 175926223028256) (lf 175926223028256)) (node (lf 131407143297191) (lf 7674566191972782178324) (lf 131407143297191) (lf 131407143297191)) (lf 3309935)) (node (node (lf 8338730055520019054755) (lf 126457259802696) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1035945575462789314) (lf 1130511268676403222) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 811059) (lf 855785096081817648) (lf 811059) (lf 811059)) (lf 136349643374616))) (node (node (node (lf 42334217805837) (lf 7896071240443822080028) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719403) (lf 105561572851776) (lf 3288719403) (lf 3288719403)) (node (lf 1728707) (lf 1130514570298343492) (lf 1728707) (lf 1728707)) (lf 3178765)) (node (node (lf 10256632912558071889926) (lf 8265123224305089069100) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 105015642841255) (lf 131949851967564) (lf 105015642841255) (lf 105015642841255)) (node (lf 12913153249393756520526) (lf 6124985642184786214924) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3350935)) (node (node (lf 103914654638221) (lf 8265042165009354391606) (lf 103914654638221) (lf 103914654638221)) (node (lf 9445602264933327044768) (lf 1130491476527284232) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 8121000009) (lf 882806692101259286) (lf 8121000009) (lf 8121000009)) (lf 3383707)) (node (node (lf 15369412773) (lf 131955757547606) (lf 15369412773) (lf 15369412773)) (node (lf 13490512069) (lf 1130517866014703642) (lf 13490512069) (lf 13490512069)) (node (lf 8121147495) (lf 936859785516154954) (lf 8121147495) (lf 8121147495)) (lf 1008889885857775640))))) (node (node (node (node (node (lf 286725) (lf 83571340050456) (lf 286725) (lf 286725)) (node (lf 125906229436549) (lf 126458467762266) (lf 125906229436549) (lf 125906229436549)) (node (lf 114912455598217) (lf 1130496975696117792) (lf 114912455598217) (lf 114912455598217)) (node (lf 8523800631) (lf 7305793463174249873470) (lf 8523800631) (lf 8523800631))) (node (node (lf 94568470126724) (lf 864776897476165660) (lf 94568470126724) (lf 94568470126724)) (node (lf 4228243499) (lf 1035937872303718472) (lf 4228243499) (lf 4228243499)) (node (lf 14698569923) (lf 1130525565549002822) (lf 14698569923) (lf 14698569923)) (lf 3326221)) (node (node (lf 100615582834835) (lf 9150666019036560490540) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651925158) (lf 8855419057754612645974) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101321431) (lf 7231790286609372577804) (lf 15101321431) (lf 15101321431)) (lf 3547567)) (node (node (lf 846764701413179532) (lf 1008906378532192310) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 5033746499) (lf 138001058430984) (lf 5033746499) (lf 5033746499)) (node (lf 1630361895557480490) (lf 7453367393773962166294) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 900803493189845003))) (node (node (node (lf 106663500726404) (lf 8486529178191163850776) (lf 106663500726404) (lf 106663500726404)) (node (lf 12416589991) (lf 15435907174) (lf 12416589991) (lf 12416589991)) (node (lf 1786059) (lf 1130512369127571492) (lf 1786059) (lf 1786059)) (lf 140754200477880)) (node (node (lf 5435957261) (lf 1080949679992700956) (lf 5435957261) (lf 5435957261)) (node (lf 132504104607917) (lf 8486529204579442917448) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430036119) (lf 828743704423596040) (lf 14430036119) (lf 14430036119)) (lf 3408153)) (node (node (lf 1261025489527668744) (lf 8855301945472603127860) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 12416622745) (lf 8855446081551400173658) (lf 12416622745) (lf 12416622745)) (node (lf 7181475939) (lf 7305631306099873546252) (lf 7181475939) (lf 7181475939)) (lf 3440973)) (node (node (lf 35736342700049) (lf 8412724203990356328502) (lf 35736342700049) (lf 35736342700049)) (node (lf 97926681079912863791333380) (lf 138001058463756) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 69826438324303) (lf 999900283084193824) (lf 69826438324303) (lf 69826438324303)) (lf 1008916274136809483))) (node (node (node (lf 10000375941) (lf 8412526031313100505116) (lf 10000375941) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 981890277923455040) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302214727) (lf 1130507971483648042) (lf 5302214727) (lf 5302214727)) (lf 17248952545)) (node (node (lf 14161207443) (lf 1008892086894460956) (lf 14161207443) (lf 14161207443)) (node (lf 103915996995749) (lf 1008923970718318668) (lf 103915996995749) (lf 103915996995749)) (node (lf 1117015867253129368) (lf 6493992579054663139336) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 3227943)) (node (node (lf 10805780617) (lf 8265123228703135580212) (lf 10805780617) (lf 10805780617)) (node (lf 69823216672815) (lf 9150621011627589025888) (lf 69823216672815) (lf 69823216672815)) (node (lf 1892455) (lf 7674737324360576057356) (lf 1892455) (lf 1892455)) (lf 3490145)) (node (node (lf 2885984291) (lf 125357211287616) (lf 2885984291) (lf 2885984291)) (node (lf 56630687948871) (lf 1130514567077117972) (lf 56630687948871) (lf 56630687948871)) (node (lf 141303419363505) (lf 882806693175001126) (lf 141303419363505) (lf 141303419363505)) (lf 9150359763266782461976))) (node (node (node (lf 9740205143286557491204) (lf 117658213859356) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 97318390243469) (lf 8412724209487914467392) (lf 97318390243469) (lf 97318390243469)) (node (lf 101553901350691461298454544) (lf 138001998348358) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3449251)) (node (node (lf 10537345173) (lf 123156845821996) (lf 10537345173) (lf 10537345173)) (node (lf 11437260579116744491030) (lf 123153758814284) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 794653) (lf 7674728314962298044424) (lf 794653) (lf 794653)) (lf 3473717)) (node (node (lf 18143888236557) (lf 125356540198966) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691389089) (lf 1117019159479009382) (lf 106115691389089) (lf 106115691389089)) (node (lf 1108012517094375590) (lf 936849887495585812) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3252619)) (node (node (lf 10773348923200854310916) (lf 14630469708) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4899528773) (lf 1130534358420930582) (lf 4899528773) (lf 4899528773)) (node (lf 2023635) (lf 909831590682116158) (lf 2023635) (lf 2023635)) (lf 8855301930079440338968)))) (node (node (node (node (lf 286731) (lf 8855401009271242670104) (lf 286731) (lf 286731)) (node (lf 10847144907794593103878) (lf 14630764634) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1663051) (lf 1130511269347491872) (lf 1663051) (lf 1663051)) (node (lf 16712130791) (lf 8191246185913173721150) (lf 16712130791) (lf 16712130791))) (node (node (lf 94568470126724) (lf 900805692481929244) (lf 94568470126724) (lf 94568470126724)) (node (lf 7449600047) (lf 109959619117128) (lf 7449600047) (lf 7449600047)) (node (lf 1613973) (lf 1130534361910591562) (lf 1613973) (lf 1613973)) (lf 3260687)) (node (node (lf 12282159251) (lf 12080218164) (lf 12282159251) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 8486511197877514797142) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510338081) (lf 8191020978444014092300) (lf 6510338081) (lf 6510338081)) (lf 3342661)) (node (node (lf 1826977) (lf 1116992771199696950) (lf 1826977) (lf 1826977)) (node (lf 13624713411) (lf 1130514566271811592) (lf 13624713411) (lf 13624713411)) (node (lf 131957302001836) (lf 828750302701420570) (lf 131957302001836) (lf 131957302001836)) (lf 100064014286859))) (node (node (node (lf 2483101701) (lf 9150620972045170425880) (lf 2483101701) (lf 2483101701)) (node (lf 11879620745) (lf 16107044970) (lf 11879620745) (lf 11879620745)) (node (lf 5436448843) (lf 1130496976098770982) (lf 5436448843) (lf 5436448843)) (lf 2056381)) (node (node (lf 3288604689) (lf 8855401011470265925660) (lf 3288604689) (lf 3288604689)) (node (lf 3691421747) (lf 1026930674659786824) (lf 3691421747) (lf 3691421747)) (node (lf 1843415) (lf 7010438362724686807048) (lf 1843415) (lf 1843415)) (lf 3244315)) (node (node (lf 10268893333) (lf 8486403092794760036404) (lf 10268893333) (lf 10268893333)) (node (lf 9150449853405433594008) (lf 1026940570264436826) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 15369789603) (lf 828753600296828940) (lf 15369789603) (lf 15369789603)) (lf 3260753)) (node (node (lf 10625756967207516176400) (lf 1026920779055136822) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 125907571876035) (lf 1130525561656688652) (lf 125907571876035) (lf 125907571876035)) (node (lf 16108085478) (lf 828753601907441700) (lf 16108085478) (lf 16108085478)) (lf 1026943867054456843))) (node (node (node (lf 13221666949) (lf 100066027552796) (lf 13221666949) (lf 13221666949)) (node (lf 11544125602) (lf 1080969471202000960) (lf 11544125602) (lf 11544125602)) (node (lf 7449731143) (lf 1130517867088445482) (lf 7449731143) (lf 7449731143)) (lf 3162371)) (node (node (lf 1220629) (lf 9150620974244193681436) (lf 1220629) (lf 1220629)) (node (lf 103915996881045) (lf 117656200593484) (lf 103915996881045) (lf 103915996881045)) (node (lf 6107521051) (lf 882806691161735176) (lf 6107521051) (lf 6107521051)) (lf 3162411)) (node (node (lf 1269787) (lf 8855446060660679245876) (lf 1269787) (lf 1269787)) (node (lf 1432213954964668462) (lf 123153758896224) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 56631493189671) (lf 828747003763834900) (lf 56631493189671) (lf 56631493189671)) (lf 3424613)) (node (node (lf 12013838499) (lf 136352327729216) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768226848774) (lf 1130491477466808342) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1153054011731837136) (lf 999900283486847014) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 8412535036313332006936))) (node (node (node (lf 13490135177) (lf 126454307012636) (lf 13490135177) (lf 13490135177)) (node (lf 130303739076749) (lf 1008911878103760960) (lf 130303739076749) (lf 130303739076749)) (node (lf 16107839688) (lf 138004682702958) (lf 16107839688) (lf 16107839688)) (lf 3383707)) (node (node (lf 10537312389) (lf 8043645201829859950636) (lf 10537312389) (lf 10537312389)) (node (lf 11437512784544503480342) (lf 125352782102604) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 53332690034775) (lf 8191246156226359771144) (lf 53332690034775) (lf 53332690034775)) (lf 3408183)) (node (node (lf 2214830101) (lf 136351656640566) (lf 2214830101) (lf 2214830101)) (node (lf 106115288670369) (lf 1117024657037197418) (lf 106115288670369) (lf 106115288670369)) (node (lf 8121016421) (lf 828750302432985110) (lf 8121016421) (lf 8121016421)) (lf 3449251)) (node (node (lf 99517413499043) (lf 868428) (lf 99517413499043) (lf 99517413499043)) (node (lf 4899528713) (lf 1130496975293464602) (lf 4899528713) (lf 4899528713)) (node (lf 2056371) (lf 891820490707484740) (lf 2056371) (lf 2056371)) (lf 8265042148516679974936)))) (node (node (node (node (lf 548899) (lf 9150566928849641881624) (lf 548899) (lf 548899)) (node (lf 12282290339) (lf 131956428636256) (lf 12282290339) (lf 12282290339)) (node (lf 58829979639883) (lf 1130525562998865952) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577781943) (lf 7674755369545411149892) (lf 16577781943) (lf 16577781943))) (node (node (lf 385035) (lf 8486403079600620503068) (lf 385035) (lf 385035)) (node (lf 62126769446957) (lf 963880279876485192) (lf 62126769446957) (lf 62126769446957)) (node (lf 12618104422856248672278) (lf 5460866824533992112136) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3227925)) (node (node (lf 1253401) (lf 12080463924) (lf 1253401) (lf 1253401)) (node (lf 12953526455) (lf 9150611998930776129622) (lf 12953526455) (lf 12953526455)) (node (lf 15101321425) (lf 7453160222693544607756) (lf 15101321425) (lf 15101321425)) (lf 3260743)) (node (node (lf 1564823) (lf 8855401025763917086774) (lf 1564823) (lf 1564823)) (node (lf 14161600707) (lf 1130484879725854732) (lf 14161600707) (lf 14161600707)) (node (lf 62129856929871) (lf 828753601236353050) (lf 62129856929871) (lf 62129856929871)) (lf 14630469639))) (node (node (node (lf 4630618117) (lf 7379472334386467536924) (lf 4630618117) (lf 4630618117)) (node (lf 101166882275492) (lf 16107159664) (lf 101166882275492) (lf 101166882275492)) (node (lf 5436448837) (lf 1130511269750145062) (lf 5436448837) (lf 5436448837)) (lf 140754267504828)) (node (node (lf 1543675923) (lf 8486484144393913319452) (lf 1543675923) (lf 1543675923)) (node (lf 12282388643) (lf 1035937873914544200) (lf 12282388643) (lf 12282388643)) (node (lf 15101255881) (lf 7231817306008113594376) (lf 15101255881) (lf 15101255881)) (lf 3178785)) (node (node (lf 10268893321) (lf 981883680853688372) (lf 10268893321) (lf 10268893321)) (node (lf 12685058221) (lf 1080983764853407834) (lf 12685058221) (lf 12685058221)) (node (lf 1876069) (lf 7305703363693911605260) (lf 1876069) (lf 1876069)) (lf 3178845)) (node (node (lf 12953329817) (lf 100064014712886) (lf 12953329817) (lf 12953329817)) (node (lf 125907571875973) (lf 1130491477332590612) (lf 125907571875973) (lf 125907571875973)) (node (lf 1974385) (lf 7305703376888051138596) (lf 1974385) (lf 1974385)) (lf 8264843990133075312664))) (node (node (node (lf 319495) (lf 8264961085922410414108) (lf 319495) (lf 319495)) (node (lf 1417261) (lf 8412679173491640680512) (lf 1417261) (lf 1417261)) (node (lf 62127843434569) (lf 1130507971886301232) (lf 62127843434569) (lf 62127843434569)) (lf 3227907)) (node (node (lf 10182728842672787832836) (lf 100067101294636) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 846776247694688404) (lf 119853881704524) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1126021967331868826) (lf 1071957875511640072) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3178801)) (node (node (lf 1270064574820999178) (lf 8855473082258443518004) (lf 1270064574820999178) (lf 1270064574820999178)) (node (lf 35738356162593) (lf 8855473108646722584676) (lf 35738356162593) (lf 35738356162593)) (node (lf 127008828350631) (lf 828750302298767380) (lf 127008828350631) (lf 127008828350631)) (lf 3391851)) (node (node (lf 15235080355) (lf 119860189937736) (lf 15235080355) (lf 15235080355)) (node (lf 127008023044291) (lf 1130500273559961622) (lf 127008023044291) (lf 127008023044291)) (node (lf 1153054011731607728) (lf 891813892698193962) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 123155503644696))) (node (node (node (lf 352267) (lf 10470015004) (lf 352267) (lf 352267)) (node (lf 8707709976289488486540) (lf 8855473088855513284672) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6107619411) (lf 1130517868430622782) (lf 6107619411) (lf 6107619411)) (lf 3260681)) (node (node (lf 1237015) (lf 8412679162496524402732) (lf 1237015) (lf 1237015)) (node (lf 105015777091735) (lf 126452293746764) (lf 105015777091735) (lf 105015777091735)) (node (lf 69825364451415) (lf 5682263784414951669772) (lf 69825364451415) (lf 69825364451415)) (lf 3211583)) (node (node (lf 86322065875085) (lf 900819986133090358) (lf 86322065875085) (lf 86322065875085)) (node (lf 9445602264933595545776) (lf 1130484879457419272) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8121016393) (lf 828759098526138390) (lf 8121016393) (lf 8121016393)) (lf 3219847)) (node (node (lf 11611185285) (lf 119861129461846) (lf 11611185285) (lf 11611185285)) (node (lf 5436416009) (lf 1130511268944838682) (lf 5436416009) (lf 5436416009)) (node (lf 1126035161941164210) (lf 1071964475802632260) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 900803496814116888)))) (node (node (node (node (lf 1597573) (lf 1008889886529028120) (lf 1597573) (lf 1597573)) (node (lf 126456052375714) (lf 15301689444) (lf 126456052375714) (lf 126456052375714)) (node (lf 99740291233317385855918090) (lf 1130500274499485732) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 25233924214)) (node (node (lf 9961593105863934033926) (lf 900805695837372444) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 11216124835161333678096) (lf 981894678385999944) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14430134423) (lf 6272523563778688778248) (lf 14430134423) (lf 14430134423)) (lf 3227927)) (node (node (lf 18143619751945) (lf 864790089602433076) (lf 18143619751945) (lf 18143619751945)) (node (lf 16711622839) (lf 1080981566769725526) (lf 16711622839) (lf 16711622839)) (node (lf 17248821457) (lf 7305604284502109274124) (lf 17248821457) (lf 17248821457)) (lf 3162443)) (node (node (lf 1318945) (lf 8486484158687564480566) (lf 1318945) (lf 1318945)) (node (lf 8338874188302428700867) (lf 1130493675819008012) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129856897071) (lf 855785095008075808) (lf 62129856897071) (lf 62129856897071)) (lf 105560230330375))) (node (node (node (lf 9463472261) (lf 810733699934355484) (lf 9463472261) (lf 9463472261)) (node (lf 101166882259080) (lf 8043681241621995257920) (lf 101166882259080) (lf 101166882259080)) (node (lf 5436465227) (lf 1130525563401519142) (lf 5436465227) (lf 5436465227)) (lf 1720444884563509310)) (node (node (lf 10403094675) (lf 8486511165991677591580) (lf 10403094675) (lf 10403094675)) (node (lf 169328347856932) (lf 9150666034429723279432) (lf 169328347856932) (lf 169328347856932)) (node (lf 1843353) (lf 7010483398720960593928) (lf 1843353) (lf 1843353)) (lf 3178789)) (node (node (lf 101715094446217) (lf 1080962874132234292) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564735) (lf 8486529217773582450784) (lf 1564735) (lf 1564735)) (node (lf 129757741858980) (lf 909828289194442764) (lf 129757741858980) (lf 129757741858980)) (lf 3318163)) (node (node (lf 123708011454621) (lf 12885524544) (lf 123708011454621) (lf 123708011454621)) (node (lf 47833655337027) (lf 1130500273425743892) (lf 47833655337027) (lf 47833655337027)) (node (lf 7583965233) (lf 7231979450987862016036) (lf 7583965233) (lf 7583965233)) (lf 8855139800492854706200))) (node (node (node (lf 40133852274697) (lf 8855256896282189807644) (lf 40133852274697) (lf 40133852274697)) (node (lf 26941055082509) (lf 8486484164185122619456) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192777) (lf 1130517867491098672) (lf 62128917192777) (lf 62128917192777)) (lf 3293443)) (node (node (lf 10537312403) (lf 105564659515436) (lf 10537312403) (lf 10537312403)) (node (lf 30239992635415) (lf 1035951066443415628) (lf 30239992635415) (lf 30239992635415)) (node (lf 794715) (lf 8191210127429340741640) (lf 794715) (lf 794715)) (lf 3309873)) (node (node (lf 120407060603027) (lf 12214435894) (lf 120407060603027) (lf 120407060603027)) (node (lf 175926222913568) (lf 1117018059967381604) (lf 175926222913568) (lf 175926222913568)) (node (lf 135805189808295) (lf 828753600833699860) (lf 135805189808295) (lf 135805189808295)) (lf 3342703)) (node (node (lf 1351717) (lf 13422641224) (lf 1351717) (lf 1351717)) (node (lf 126458200129735) (lf 1130512368188047382) (lf 126458200129735) (lf 126458200129735)) (node (lf 679987) (lf 891813893100847152) (lf 679987) (lf 679987)) (lf 10201579544))) (node (node (node (lf 80999653353768227677749252) (lf 8043645193033766928412) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719399) (lf 1080969472141819968) (lf 3288719399) (lf 3288719399)) (node (lf 1728659) (lf 1130525565414785092) (lf 1728659) (lf 1728659)) (lf 3195149)) (node (node (lf 10256777027746147745798) (lf 8412697176895033917484) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 105015642841239) (lf 8265123247394833252438) (lf 105015642841239) (lf 105015642841239)) (node (lf 12913288357932669026382) (lf 6272559594774731063308) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3375425)) (node (node (lf 720662262378037388) (lf 8855337975369133785142) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 9445602263833815416992) (lf 1130493675550572552) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 8121098313) (lf 891813891356016662) (lf 8121098313) (lf 8121098313)) (lf 3408255)) (node (node (lf 15369281669) (lf 136353804124246) (lf 15369281669) (lf 15369281669)) (node (lf 14027399367) (lf 1130525562596212762) (lf 14027399367) (lf 14027399367)) (node (lf 8121147479) (lf 999910180299456586) (lf 8121147479) (lf 8121147479)) (lf 1026904284635693080))))) (node (node (node (node (node (lf 548869) (lf 8043744270026546003992) (lf 548869) (lf 548869)) (node (lf 8412526040113556504708) (lf 14630600794) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490495625) (lf 1130500274231050272) (lf 13490495625) (lf 13490495625)) (node (lf 7986798679) (lf 7674728344649111994430) (lf 7986798679) (lf 7986798679))) (node (node (lf 10470137988) (lf 8855301932278463594524) (lf 10470137988) (lf 10470137988)) (node (lf 7449468971) (lf 109958276939848) (lf 7449468971) (lf 7449468971)) (node (lf 14698569875) (lf 1130534361642156102) (lf 14698569875) (lf 14698569875)) (lf 3162383)) (node (node (lf 12282175639) (lf 819754093328646196) (lf 12282175639) (lf 12282175639)) (node (lf 9076653869361651925142) (lf 9150566962934502342742) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14967070935) (lf 7305577262904345001996) (lf 14967070935) (lf 14967070935)) (lf 3178821)) (node (node (lf 1319067) (lf 1026920777310109750) (lf 1319067) (lf 1319067)) (node (lf 5570650179) (lf 1130507969201946632) (lf 5570650179) (lf 5570650179)) (node (lf 16175177957) (lf 7674728322658879438870) (lf 16175177957) (lf 16175177957)) (lf 11543085063))) (node (node (node (lf 1089541) (lf 8855464059666025971736) (lf 1089541) (lf 1089541)) (node (lf 11879637129) (lf 131956831289446) (lf 11879637129) (lf 11879637129)) (node (lf 14631395522) (lf 1130514568150859812) (lf 14631395522) (lf 14631395522)) (lf 2056411)) (node (node (lf 2214731785) (lf 1116978477548535836) (lf 2214731785) (lf 2214731785)) (node (lf 16174817457) (lf 1026930673317609544) (lf 16174817457) (lf 16174817457)) (node (lf 16577650839) (lf 7305577260705321746440) (lf 16577650839) (lf 16577650839)) (lf 3490073)) (node (node (lf 88520954929301) (lf 900818886621462580) (lf 88520954929301) (lf 88520954929301)) (node (lf 16711622837) (lf 9150593986731289870426) (lf 16711622837) (lf 16711622837)) (node (lf 7181492323) (lf 7674566187574735667212) (lf 7181492323) (lf 7181492323)) (lf 3178833)) (node (node (lf 53330676293657) (lf 8486511180285328752694) (lf 53330676293657) (lf 53330676293657)) (node (lf 11953940559313576148996) (lf 1130507969470382092) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 69826438324271) (lf 1071957877122252832) (lf 69826438324271) (lf 69826438324271)) (lf 1026930672914726923))) (node (node (node (lf 11074117765) (lf 8486313007608072929308) (lf 11074117765) (lf 11074117765)) (node (lf 10994736874783114616842) (lf 1008911876090331200) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 6375989323) (lf 1130511270018580522) (lf 6375989323) (lf 6375989323)) (lf 17248952513)) (node (node (lf 12013756563) (lf 8486529180390187106332) (lf 12013756563) (lf 12013756563)) (node (lf 103915996995733) (lf 1035945568885194828) (lf 103915996995733) (lf 103915996995733)) (node (lf 1794139) (lf 828753600028393480) (lf 1794139) (lf 1794139)) (lf 3260711)) (node (node (lf 12416458905) (lf 981883683269722164) (lf 12416458905) (lf 12416458905)) (node (lf 1432179870104207406) (lf 1035951068054077536) (lf 1432179870104207406) (lf 1432179870104207406)) (node (lf 7449927751) (lf 828744804740546580) (lf 7449927751) (lf 7449927751)) (lf 3514795)) (node (node (lf 2886000675) (lf 126456722931776) (lf 2886000675) (lf 2886000675)) (node (lf 98530627489893313900199942) (lf 1130525562193559572) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132507191877809) (lf 891813892429758502) (lf 132507191877809) (lf 132507191877809)) (lf 98966247473176))) (node (node (node (lf 9740205143287027277830) (lf 119857237147676) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 103915728511117) (lf 1008911876761583680) (lf 103915728511117) (lf 103915728511117)) (node (lf 132506252353737) (lf 138002266783818) (lf 132506252353737) (lf 132506252353737)) (lf 3482023)) (node (node (lf 10268876933) (lf 11543593004) (lf 10268876933) (lf 10268876933)) (node (lf 11437512784544503578662) (lf 1035953265466703948) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 630813) (lf 8191237149027105013768) (lf 630813) (lf 630813)) (lf 3506485)) (node (node (lf 2214830107) (lf 126456051843126) (lf 2214830107) (lf 2214830107)) (node (lf 141300197744817) (lf 9150666050922397696102) (lf 141300197744817) (lf 141300197744817)) (node (lf 1108016365720617126) (lf 999900282278887444) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3375481)) (node (node (lf 11611185315) (lf 15033172044) (lf 11611185315) (lf 11611185315)) (node (lf 40136939708425) (lf 1130491477735243802) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023603) (lf 936853188446388286) (lf 2023603) (lf 2023603)) (lf 9150449835259330035736)))) (node (node (node (node (lf 548875) (lf 963853891597418520) (lf 548875) (lf 548875)) (node (lf 10847144912192639614982) (lf 125359358771296) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 58829174317131) (lf 1130512368859136032) (lf 58829174317131) (lf 58829174317131)) (node (lf 16712130775) (lf 8781541996272953114686) (lf 16712130775) (lf 16712130775))) (node (node (lf 139271) (lf 7896107269240841109532) (lf 139271) (lf 139271)) (node (lf 1450033) (lf 8043744296414825070664) (lf 1450033) (lf 1450033)) (node (lf 14094467220) (lf 1130525566220091472) (lf 14094467220) (lf 14094467220)) (lf 3293455)) (node (node (lf 118209782145171) (lf 123157382692916) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115288719541) (lf 8855446079352376918102) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332689952801) (lf 8781316788803793485836) (lf 53332689952801) (lf 53332689952801)) (lf 3162439)) (node (node (lf 1269911) (lf 100064014467126) (lf 1269911) (lf 1269911)) (node (lf 14161584323) (lf 1130517864806744072) (lf 14161584323) (lf 14161584323)) (node (lf 1957999) (lf 7010483408616565243930) (lf 1957999) (lf 1957999)) (lf 12885426187))) (node (node (node (lf 4630585349) (lf 1035911485635477528) (lf 4630585349) (lf 4630585349)) (node (lf 12416491657) (lf 16643981418) (lf 12416491657) (lf 12416491657)) (node (lf 44535388921869) (lf 1130500274633703462) (lf 44535388921869) (lf 44535388921869)) (lf 2105581)) (node (node (lf 5436088337) (lf 963856090620674076) (lf 5436088337) (lf 5436088337)) (node (lf 12282405043) (lf 1035937872572366920) (lf 12282405043) (lf 12282405043)) (node (lf 1761481) (lf 7305586267904576503816) (lf 1761481) (lf 1761481)) (lf 3277083)) (node (node (lf 88520954929289) (lf 8855337974269622157364) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953559221) (lf 1035947768177016922) (lf 12953559221) (lf 12953559221)) (node (lf 15504007363) (lf 828755799320117260) (lf 15504007363) (lf 15504007363)) (lf 3342673)) (node (node (lf 10805813401) (lf 1035927976967716918) (lf 10805813401) (lf 10805813401)) (node (lf 15369543875) (lf 1130534357749841932) (lf 15369543875) (lf 15369543875)) (node (lf 1966319) (lf 828755800930730020) (lf 1966319) (lf 1966319)) (lf 85772107743256))) (node (node (node (lf 13221798021) (lf 7379517370382741323804) (lf 13221798021) (lf 13221798021)) (node (lf 1409195) (lf 105561572606016) (lf 1409195) (lf 1409195)) (node (lf 7449862223) (lf 1130525563669954602) (lf 7449862223) (lf 7449862223)) (lf 3187075)) (node (node (lf 29138736029715) (lf 1116978477548781596) (lf 29138736029715) (lf 29138736029715)) (node (lf 846777897163571364) (lf 1008926169741606988) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 52232909840411) (lf 891813890416492552) (lf 52232909840411) (lf 52232909840411)) (lf 3195179)) (node (node (lf 50029725442067) (lf 1008905281033994292) (lf 50029725442067) (lf 50029725442067)) (node (lf 12953575607) (lf 9150666047623862812768) (lf 12953575607) (lf 12953575607)) (node (lf 61029808136231) (lf 7010456383720266088468) (lf 61029808136231) (lf 61029808136231)) (lf 3539301)) (node (node (lf 15235063971) (lf 12885934144) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821735768159698950) (lf 1130493676490096662) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1153054011731837104) (lf 1071957877524906022) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 8486322012608304431128))) (node (node (node (lf 109961364447364) (lf 10469851164) (lf 109961364447364) (lf 109961364447364)) (node (lf 6936768500368374268044) (lf 8486529200181396406336) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16107962577) (lf 1130511271360757822) (lf 16107962577) (lf 16107962577)) (lf 3178761)) (node (node (lf 12147990677) (lf 900814488574951468) (lf 12147990677) (lf 12147990677)) (node (lf 101717107957927) (lf 126450951569484) (lf 101717107957927) (lf 101717107957927)) (node (lf 69825498701915) (lf 7674755336560062316552) (lf 69825498701915) (lf 69825498701915)) (lf 3424567)) (node (node (lf 88521223397525) (lf 12214845494) (lf 88521223397525) (lf 88521223397525)) (node (lf 141300197695649) (lf 136347898544234) (lf 141300197695649) (lf 141300197695649)) (node (lf 6913040457) (lf 7674566193072293806102) (lf 6913040457) (lf 6913040457)) (lf 3506553)) (node (node (lf 125905692565667) (lf 16107044940) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436416069) (lf 1130500273828397082) (lf 5436416069) (lf 5436416069)) (node (lf 1859795) (lf 909834889216999492) (lf 1859795) (lf 1859795)) (lf 8412616101106624823320)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981868290106933272) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503515811) (lf 136354475212896) (lf 15503515811) (lf 15503515811)) (node (lf 58829979607107) (lf 1130534359092019232) (lf 58829979607107) (lf 58829979607107)) (node (lf 16577650871) (lf 8191291225207982391364) (lf 16577650871) (lf 16577650871))) (node (node (lf 385031) (lf 900805694495195164) (lf 385031) (lf 385031)) (node (lf 11215908654132681342992) (lf 8265123239698251857992) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12618104419007622332438) (lf 5682227753418909384712) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3277077)) (node (node (lf 18143619768341) (lf 131953475846196) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115288719513) (lf 1026938371241181270) (lf 106115288719513) (lf 106115288719513)) (node (lf 17248821471) (lf 7674521151578461880332) (lf 17248821471) (lf 17248821471)) (lf 3293511)) (node (node (lf 1826967) (lf 963870384271835190) (lf 1826967) (lf 1826967)) (node (lf 15235342531) (lf 1130485979237498892) (lf 15235342531) (lf 15235342531)) (node (lf 62129856929839) (lf 936849887898239002) (lf 62129856929839) (lf 62129856929839)) (lf 868359))) (node (node (node (lf 2483200005) (lf 8043555121041219354652) (lf 2483200005) (lf 2483200005)) (node (lf 96768164659336) (lf 16644030584) (lf 96768164659336) (lf 96768164659336)) (node (lf 44535388872717) (lf 1130512369261789222) (lf 44535388872717) (lf 44535388872717)) (lf 69826438225983)) (node (node (lf 1812111379) (lf 9150566931048665137180) (lf 1812111379) (lf 1812111379)) (node (lf 12282388627) (lf 1080973869248757832) (lf 12282388627) (lf 12282388627)) (node (lf 16711868617) (lf 7305604282303086018568) (lf 16711868617) (lf 16711868617)) (lf 3211553)) (node (node (lf 12416393367) (lf 1008905279020564532) (lf 12416393367) (lf 12416393367)) (node (lf 12685058205) (lf 119855224012890) (lf 12685058205) (lf 12685058205)) (node (lf 6778560549) (lf 855785093665898508) (lf 6778560549) (lf 6778560549)) (lf 3211615)) (node (node (lf 15100813465) (lf 9150666024534118629430) (lf 15100813465) (lf 15100813465)) (node (lf 15369543813) (lf 1130493676355878932) (lf 15369543813) (lf 15369543813)) (node (lf 7584211025) (lf 855785095276511268) (lf 7584211025) (lf 7584211025)) (lf 8412417942723020161048))) (node (node (node (lf 581639) (lf 8412535038512355262492) (lf 581639) (lf 581639)) (node (lf 26941055131685) (lf 963875880487796800) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750395977) (lf 1130511270421233712) (lf 53331750395977) (lf 53331750395977)) (lf 3252619)) (node (node (lf 99516071190675) (lf 7379517379178834346028) (lf 99516071190675) (lf 99516071190675)) (node (lf 846777897163456660) (lf 1117012562409111628) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1126021967331803290) (lf 7231979435594699227144) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3211569)) (node (node (lf 1270064574753816586) (lf 9150666023434607001652) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 1441187619047604256) (lf 9150621013826612281444) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 135805726941383) (lf 7010483405318030360596) (lf 135805726941383) (lf 135805726941383)) (lf 3441003)) (node (node (lf 12013887651) (lf 123158724870216) (lf 12013887651) (lf 12013887651)) (node (lf 117661167575234) (lf 138001058545686) (lf 117661167575234) (lf 117661167575234)) (node (lf 1153054011597390000) (lf 1071957877793341482) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 125354526933016))) (node (node (node (lf 614411) (lf 7379562406379015110684) (lf 614411) (lf 614411)) (node (lf 8707709974640019669132) (lf 1080969471202246720) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1761491) (lf 1130525565012131902) (lf 1761491) (lf 1761491)) (lf 3293449)) (node (node (lf 47832447000599) (lf 963864885371519020) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107859607) (lf 131948912394316) (lf 101717107859607) (lf 101717107859607)) (node (lf 69825364451407) (lf 5903624713299868942348) (lf 69825364451407) (lf 69825364451407)) (lf 3244351)) (node (node (lf 103914386186381) (lf 7896107283534492270646) (lf 103914386186381) (lf 103914386186381)) (node (lf 9445602264933595545760) (lf 1130485978969063432) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8121098341) (lf 7674638250666331865110) (lf 8121098341) (lf 8121098341)) (lf 3416479)) (node (node (lf 15369347237) (lf 123159664394326) (lf 15369347237) (lf 15369347237)) (node (lf 12101424440460528091144) (lf 1130512368456482842) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 2023543) (lf 936857586492899398) (lf 2023543) (lf 2023543)) (lf 963853888912982040)))) (node (node (node (node (lf 1335443) (lf 8855446045267516456984) (lf 1335443) (lf 1335443)) (node (lf 11879637157) (lf 131956697071716) (lf 11879637157) (lf 11879637157)) (node (lf 99740291233317385788735498) (lf 138001058660388) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 17249018103)) (node (node (lf 1140957193) (lf 1026906483658948636) (lf 1140957193) (lf 1140957193)) (node (lf 11216124835161333661712) (lf 8855446071655795523656) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 14967038151) (lf 6493884492663606050824) (lf 14967038151) (lf 14967038151)) (lf 3277079)) (node (node (lf 1261025489527685140) (lf 8265006135112823734324) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12953526453) (lf 1117010363788755030) (lf 12953526453) (lf 12953526453)) (node (lf 15101206689) (lf 7674539165976971395084) (lf 15101206689) (lf 15101206689)) (lf 3195211)) (node (node (lf 35736342732825) (lf 981884781439172662) (lf 35736342732825) (lf 35736342732825)) (node (lf 1613893) (lf 1130494775330652172) (lf 1613893) (lf 1613893)) (node (lf 69826572574799) (lf 882806692772347936) (lf 69826572574799) (lf 69826572574799)) (lf 1080969471201902599))) (node (node (node (lf 10000343173) (lf 7896017197248293535772) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 8265042170506912530496) (lf 1400875) (lf 1400875)) (node (lf 5436465223) (lf 1130534359494672422) (lf 5436465223) (lf 5436465223)) (lf 17249018097)) (node (node (lf 12013707411) (lf 1008892085552283676) (lf 12013707411) (lf 12013707411)) (node (lf 169328347856916) (lf 1080973870188331080) (lf 169328347856916) (lf 169328347856916)) (node (lf 2040009) (lf 7305631303900850290696) (lf 2040009) (lf 2040009)) (lf 3195173)) (node (node (lf 10268876937) (lf 8265105214304626065460) (lf 10268876937) (lf 10268876937)) (node (lf 35738356211759) (lf 8855464099248444571744) (lf 35738356211759) (lf 35738356211759)) (node (lf 125909249589412) (lf 936849886958714892) (lf 125909249589412) (lf 125909249589412)) (lf 3342687)) (node (node (lf 1008911880453062808) (lf 117660629778496) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 47834058006599) (lf 138001058529300) (lf 47834058006599) (lf 47834058006599)) (node (lf 1657386792661942320) (lf 828755801064947750) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 9150287705672744402968))) (node (node (node (lf 9739988966106397196292) (lf 105563585773596) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 97318390292645) (lf 981890278997311552) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553310987325458780586000) (lf 1130525564072607792) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3318163)) (node (node (lf 12147925139) (lf 109962706092076) (lf 12147925139) (lf 12147925139)) (node (lf 34638307581975) (lf 123152416637004) (lf 34638307581975) (lf 34638307581975)) (node (lf 745549) (lf 8781505937789120135176) (lf 745549) (lf 745549)) (lf 3375413)) (node (node (lf 119857237680274) (lf 117659958689846) (lf 119857237680274) (lf 119857237680274)) (node (lf 106115691421873) (lf 9150666049822886068324) (lf 106115691421873) (lf 106115691421873)) (node (lf 1108016365720846534) (lf 855785094202769428) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3457393)) (node (node (lf 55528894275619) (lf 131954818023496) (lf 55528894275619) (lf 55528894275619)) (node (lf 126458200121538) (lf 1130514567211335702) (lf 126458200121538) (lf 126458200121538)) (node (lf 1666396739890462770) (lf 936849889374634032) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 8412580072309605793816))) (node (node (node (lf 81000833945388945089052676) (lf 8265006121918684200988) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228259887) (lf 981894675969966152) (lf 4228259887) (lf 4228259887)) (node (lf 14698602707) (lf 1130534361507938372) (lf 14698602707) (lf 14698602707)) (lf 3244301)) (node (node (lf 10256777044238889312274) (lf 981879283881033772) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 100617327796375) (lf 8412697199984778100822) (lf 100617327796375) (lf 100617327796375)) (node (lf 12913288357382577635406) (lf 6493920523659648335884) (lf 12913288357382577635406) (lf 12913288357382577635406)) (lf 3408193)) (node (node (lf 846764701413228692) (lf 9150485880549023481910) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1597507) (lf 1130494775062216712) (lf 1597507) (lf 1597507)) (node (lf 1621357445350457416) (lf 936849887629803542) (lf 1621357445350457416) (lf 1621357445350457416)) (lf 3441023)) (node (node (lf 99517413499013) (lf 14362329174) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912455614601) (lf 1130534358689366042) (lf 114912455614601) (lf 114912455614601)) (node (lf 8121147447) (lf 999913478834339920) (lf 8121147447) (lf 8121147447)) (lf 1035911484024651800))))))
set_option maxRecDepth 524288 in
private def p33009 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17c00180fa9de33bc404e4ee38cfa1dd436b408f811e08840478edb0de618b43148199032a06440c5837d06a20b641118bd71dc6314a779cef701393b8e7758ee294fb3bcc04e4a778eca1a7253aca7d14ee168453a4ef98c5618a42e74ef78d3a3bd63b2868a9dc72e140298281015230245f88ee3023602e4779c68d1c9603ea778c68f05363bbe32f86dc8d9b001c1e440098502189c14b8e9b0daa002402980570c9e2f4c5ee86cd1cbe0914776c58117bd3bae039807517d93b9e7738c1e9dd305e47464ee784ae310a770c7730d31023e316862b1db609c43798199032a06440c58edf00ea0a1c0478c1d179e2fa46008c29015a113c76c865b0236307c1148b7c9db305840b18085008a2eda047c6f31db63b7c1438075031606540cc808f180e2f5462f844f1d2a3b645c1465b80a6196a76cc22918a53a56029802d014e046c329c05f013a3a54337408f8de63b6c76c8edf038a0a1c03a818b032206540cc862d0c5609c431385e90bc2095c0478ee105e60d4410e8353052e157c36a8e5f0c9e1b34122858117be014c741408f8c4e023c05686531dcb10946084ee397ae31ac029844f01393b863138bd700a6194c2128c669dbf062c0c88195033231045f68bd3189e3014140807300a6113c056809d0d0e193c36a8c4305020bcc1a8835311ff16e414e46af8eb21aba329c28700ea189c224858111fe091436786530d1202740568be7099e305276cc01b0c5a18ac76d8ead84e20222611cc2316fa0f9c6124e83850e01d462d8c271822322c12b80ad089e3a6a379c62d0c561bcc7418ead1db23b761388edb83a2094a76ccead1da631b276bc3f907713b562a283ce9da70d8c766c2f306a13ab661f8ed318c23b543798ecd04c23144141807500aa06646498e8b013a1a2c32b86c51d3a0b647564ed59da631840c58c17014e2e4c0ca8ed51d5b3ab41a84ed58bda178411883089da73a0c6158c3f03861bcc12a819117fe01cc76a8ed3015a062c60b4ed59d1606646494ed384fa015404e8e9b0d160d4c32b83510d8a0b641054e839d9a1bcc12a826304ca3144630807504f606640ca818b19262f9460b8e8b00a602b404e868b0cae1b147418c3f1d363a74768c35305b20d42741cecd0de6098c628807504ca318413d819919263a2c0ca8be500a6062c60b80ad013a1a1c32786d504aa0a5c1a98e8306a13ace75986c09d9b2ebc3798ecb0316305c05080710c5a18ac7668c5104ee06640ca819119262f945ff81651da6046c7684ed380a63a2c22a809d0506087c61f4ed1845a2e4a767c7750d553b365d786f31d96062c60b80a100e20954313825f04a630ac011803303222ffc0b2807d0cf6193c3548199032a10a46498be5191a02e426781529d9718b43158ec984ea3b1e13c8ec58396094a761c7730e1d3b0635587750d111bce3798c6c88ab02e402984548de7093c628818b182e1bcc630836306a20b6417a82f317ca30fc02981c7050608ac118820b18562e4c360802d014e046c75fc64f0cde017a379c24f18a21bcc12b8c2b04b22ebc0238c17045e2e4c75f816101093afe02880ad04f601d40cc81950322324c5f28bff1d16046c32dc0b9013a115634386890d16193c32986570d6a1aac34e81ab02a613b407e43c1815a01540d486b50d721aec32786570cb61a1c36086730db60274106806700be0a742a283c108aa00bc6438c911c7631fa75ec20b1d771a7c75cc7590d8d3ade07d805f1d6b1a64759c7730cdd3abe35b88378eea1a4a379c6f30c4e17ac2f08199032a06440c58c9317ca20dc6468e5f1d5d3ac601e8e489d5f321c255849311e53ab61b18c6c9d5700f40444ea98cbe1b22753c4cf084a3232752ce5f09553a8e3be87558eee1d52750c6c91d3f027432f868e9d3b071c1054e9b852e3a6604e8e978daa3a563b986869d270e3429d483797fe305c5e4862d0c4e133c41b8e9183023a3e0bf804501112f260b0816302ca2f245d78e8d808a0212745c6270896111c744cc871cbe32323afc31d0c49199e333875e9d0f17a42f082190ac13a160fd8e5c9d070bcc63646f38332064464984cb17fd19ae2d985ce83ab19ac37941d383a607542fa466d8cda1de2740c10b061139fe2fc863c9cfb187415f8e7b8ed21b863bb86e08cdb19b43b3861c9cf30abc1684e77819a0afa73ac63f0c4939ce2fc861c9ce3073c0124e6f8c0a18f2736c1a706b51bae37e86e38ef61baa332c6e306b619943804e6b8ef21dec36f4e69855a0afa353c0f705d119a633486a69ccf199437782e88e631dec3984e658eda1b8a731c01f004214ca730c0f70929397e1c984289cbb0c7c72dc32f059d396605d80f29caf395c72c856b0aee2bca72ccaf90ada2bc272bcaeb15d215c45734e5593d227c42bb89ee9ca70a64728c6c10ee61b52727c3310c6904e609c806e9c9b1c54725c7590d3d073e0e681cf0be939260a28e47881201ba722c145080e01ba721c18d1c7d39063b987269c7f2e342678b909c7b07ec2a14421871a108271dc3f907160f6271cc3ff07b138de202806e9c6b0ffc1eb4e33867218d2718c3330c6938be0e8824a8e971ddc3a54e2d8ab6387a715c63b0ece38a63bd87789c4f17f430e4e258bfe1872711c47b08fa0092710c61d0bb20af22cbc5950b2e027270fc1d10439387622c845d15c5) (ReplayFast.packedGroup 6 0x2fcc5f8822b17d214f450e81e1122a397418889c90f330d044b440d3946217b42f0818f01a60c1c4b48f751f0a2722069c18f051e28c42f685e90bc218ac112822b061a14f44b48a1d01a6272419582a7145e15dc51640d384aa093c0c7834106b22f646228c330dfe0a0c16e86e101a50a4651885ed0bd217843158f831ee2063c7c4829118aa1e644e4834112d20c341888221122a307429e81e114391e6631686290f310a463168629052239ee4e48799830e0de2149ce7b05790a467c4818f146217b42f086290c560a545168291068225a418682190cd50a46149829104aa093c0c787990f2e2f646228f7b04ae09646198c21174e071c1178e7f04922e1c5e086d11ede04643b2867300bd3e260c78a310c5a17b42f0862906ea0c1c4e48f8792d23e161a08c629ee32fc45f78f8317e609fc3cc8797146209541278bed04ae3dc45f48b79044202a45f581c704921b4436787650eea1b1436b8e9d1e120d042a28549053a2ffc2da85ac9f070954127819117da2fc45b1818b032a3dc43ec8be71f032f2c08d8b789eff180c278863c9efb318c7bdc221044a308412b8c5481a7064412a824f188a01d40c78bd918c6034c12b8c5504622e1c0c9818718ee302c74a8f79888e3db67828c7281a7318c12a8c21057a08bc1158b8718aa034c5d38259188a3ce60e5825081a702a47b7818f17b239fc5e080b502323ce47b680d29eef093c5f64f758c5a18a47b9c18706ed3dc6118822f17de095c5f440d38c4e39fc5e080d302c2057c00c80849cff189c73f4f6f8c4e00a40158ba7178239fe05e817502bd1dee2238f0517f11de63bd87791cfd3db634987750ce13dae5f6858117f138fe71f8b789ed3175c2d7429f853e0a3c31686291ed23d641a84f69853e3c9c2f685e11ecf06541844f658bd217847b1c5650b653d7613d827d18593c9e1478af10c5a18a47938f5983160df2793c351043216ca14fc24f051e3c9c578818b032a06440cc85b30b5e3bac2da8f59045208642ad8a7506a20d4c14f86d90eca19cc7b18bd316ee2f8c13d80511eba3a627b1ca7500a63d7c6028c15181e09ec2258e989ebf014c7b0827b1d323d746428f5f17213d860298b8118923d7e08d83ed00cd3d7622584471eb73c146404f598c4e17a42f08bd1185a300c61e856500a609ec0568e5f1d32111c61c4f438896111c7a14f579eae3d645ca816317313d660b5816517653d5e5da8be702d22e6a793cb631e4d3d560568b9a9e4f3d5c7a6818b0412093c2f485e11eaa028c05880ad0b662e6c6098f270ac92ede5db8117179d3d5e7a6818b049e29d47aac27d041201542f485e1033216cc2d785b50322159477583bb1eaa3a647a88447189d3d5613e80550b6616bc2a285b51ca63c227a6c28f15e13cee7a68f3b17413d4e08d805e9ea3189c6258e5f18913d3e3b286c49e9b097412c8c1a9e971ae47a4c7650ce53d1e3138b8d1cbe2e2a79cc0551e713cfe0398f3e9e8b189c224844d1e8730e472f8c369e83014c04e8ef70205317605c8f3e95e331740478af11e0a30e262ecc5d011e1bcc31586290bd217842e785610b7215245134f378c4e3cda79fc19117d53cde1298023085129d605680a916f529ce5398a750b3229ea5b1c32906360d42578cf370de63174047862b0c52189c2f485e10b9e15842dc854916622d8c2098af09e7b05840a94f3b84ae2e7209cc03f027126ce4da89b30b3226ba79cc02b00bd3cde379808f18ba065479b8c2d0b0218ac31485cf0b7228b279bcbd100a6112403b8281049e09540c58c031d0702b47414f359872153c6404f338eea19f274cce9905313cc62a38c369e5f189c5f58bf90a9e397c5fb4f2d815a06346014f2b808e0212794c07500aa071c78482450d861dd43674f27807a0ffc0374ef59dea1b12792c165013a01fc791c6870ee619ea790c03d01093c7e5158593144904be3168f1d00de04bc094817e9e3b18b401e803f0305198e224844d1901197e38c809d0cc61a42327c6c10d92193c32f866f0e2e1b3278dc68b0139195e04e86870d16193c32b866f0e261b3636680629e3302741e4868b1e2f1d943894f158d921cf438b4f1380aa015c61b4f11841a3c360e082529e13071c1064c5d832a3172782c627084931765ea8f091e0a1bcc76f808f185e0a2c2f485e10332062c62f8c07015e029c62e8b831e1e08bc2b085491e193c3e31686290bda1784184837d06a13c3601e80550c5a18ac60e81c3041a1b2432f87171e1a008c1298eac9e1b189c2148e3918b63164785c38509260f3a784c6f31dbe023c617828b00aa06445f78073013a1a2c32b86c50a9208340e081c704a63102782c6f31dbe023c617828b00aa3b2c5d1824f18823c140e3828b00aa1a2c32b86c51e0f15241064f0580e2062c04e80a1180d3b7e3138449089a316c72f8c58813316041c284cf083d023e3798edf011e062c316862901320df41a883010332314c1438075174a09640518c6b17ae113c0298e83813a1a1c32786d50b720a6204cc28700ea3b2c127822105e608a41a883530332065404c8e8300122e6c5cb8b9d1d2a2dca741cc07183a2e0c74a8bd4801301d412c80a30011026631380990892113c2268e831e07397c6424edf811e3b2c1278edf0de53c0634e80fa9dff113c0c68c4e9dfb02e40c88bec9df7)) (q (ReplayFast.packedGroup 6 0x303c7df8c489fa331e460b8c511f7f0a1474a497b8f1605340698187032606440c7805117a22f345ec8be31db6029c7dd8bd300ea0a1404e86870d161dcc3b2866f0e2625ec16c8f8f17be16043668be49f1f01443138e5f08522f74011837f071a08745ed85451e1b0f9c1e4497b831e064c5f18fbb03222f643c58bd11db62f4c1428187179a029c0288075013a1a343ac86f90d161d9438986870ee619bc3668be50c6e0d2c1aa8bd7044a2f52366c0510b66156c2a28bdd07da1b323c7c50f08c91e2e0c381930322063c028878f12f62f345ec8be3014e0a247dd878b1f7e027434587650d8a397674e820b1e1a2f4a3c5c18f032225ec5ec8289030e2f34053878f0bda1784104830d00a218b4314837917aa0d543c58e5c92f7061c02c897b1f1e3f0e0538a75180d3e3e3c781870326063c0288fc305123adc7c4811b176a305473f8b9b00e23f3c364873d1f1d3f3e74e820b1f973c346024eb780a23bec39e86c9041600440028eb692f71e3c0c3819300a23f0c1448fcb12f6305408d8efb0e7a1b2474e820b1f9b3c346274efb80a219dc3508efa9f973f0c144878f030e0144053809f173639fc7d28bb5180a046405a8e9d1d7603ea4bdcfc305121e3c028897b0eb21a34363820b042200342a2809d0b663bd62278e8a92f73f0c3c7818f032217b42f08209061a3f2c7e2897b12dd264e77a821092f71e3c0c781910bda1784104830d030e064c2f486290c6e13d42778c170b6616bc2e385651826148c1fa899307a625ea7e5c78f031e06442f685e104120c347e44fc38f1e063c0c885ed0bc208241868187032601443138f6f181631dc053811b00be19bc33986750ee61d943ac86990d723f1407d8101134602cc2788fc29f93189c4b04fc79822397c6074fc58d761a7c0288627023603ec08080b309da3f0e0af8fc182c206aa7dcc68d0eb21be27dbcc0504be30025d8c0510c4e046c07d81a901663eda3c7cfb9030e06440c780510c5a18a45e68bd9014e0a245d883791f660d543c78e5d831e061c5e6819117b20d540c98be31f76027434387730daa0a742da8e5d139d2ec60c7819317c63eec0c88bd90512061c5e680a7029a034c02886271f7e027434387730cf63f045cb80291f863e245d880bd02be058403f807d04aa10941278bdf17a610bc2c08be1143a2f927e1c18f1f822e5c014819317c63eec0c88bd90512061c5e680a700a23efc3294ebf9d7e1a1a7e0c18f03262f8c7dd819117b20a240c38bcd014e01447df809d0d0e1dcc3378e7f176200ac08e805e9f7f01d40388bd31f7b3e945cb4fbb8c4e111c2258bdf1cbe2f727dcc1870322014431382df1ede302c053811b00be19bc33887730eea1a1c34c867d1f6a025413e828318aa31141278fa504a609545d3801f00fa3ede0b0815e9f6b06440c38c0b0236029c0c98c7700a2189c7da8bc1016a03f42498c711cbe31cc03b844701393ed60c881871816029c0c98c7700a239fc5d380711ef202727d9cc5505be2f527d8c0b900ea0b7c7d7c1511f2a29dc3564fad8f3227227d5c68f04861b4e39e86d29d8b30747628c4085eb0bd44cf425f8396097a7d4c42918b51c2e3b2870a9f4f1a441e687198df61c627d2c261049d3c8e791809c9f471a2404e4ec1813a3b040a84e41813a119472086869f43029c0c38c029f3f02dc05a8beb031e2f427cecf8106b93e6e0b081651f062e9212fc25f04a13e2608c8f889f33029c04f8c0718023e0c5cd4f979e9219fa7cac0b901f53e4e03a82429f23061c0c24f8f8d1e02742238f0518213e3602880a7035203ec7c5ca770d713e2608e8bcc9f0f1cbc37d86849f0b1b4c39e86829f0709947954f818ed61c027bdc3e717e93dd636980171e531cf432e4e5d831e064c2d78be30c6e2f92095c7590d19049e31686290256049c1bb4a1d8b8e16ba4cfc36306a11dae3b6876a8fb31a3c04e429197e6063c5ec40d38c4e034c1488a1d133e063c3ec8c5517b2014c0c38c0b015a064c63b8e5d188a094c76d8023186610a413e8c7300ee111c74c85b50b5e3a0e2dc8c789cbb02b403a827b1cba31e42d785b30b6a151474c8f29089630cc2ad8c709cbb113c72e4e7b885231ca72ec27b00ea3a0a4dac22118c526a61298c448fb3063c31686291cf618b42f685e10c56239c3cc830d060e3b6c3ec47998f3228c24cfca1d17e60a44069862d0c5226a45f58e5d06ea0de418a899e93533b6c316862b11ce09c41108bf0933f189c0c4818d03722f2c5fe82df136a267c27789a89ee3015474e820b1e1a2fb272eca1d1ee239740c48be69ee32fac5f985ed0bc22f2c18682df12d139761488bef143a2fcc729c3551391287614880d315e206445f78a1d17d6015413e8e5d06a216cc16c818b0a8a16bc5f382110b6a02b47294e5d8522034c0c88bef143a2bc41a98e5c9e4f1b141054e5d97d609f402a8627031606645f38f6517fa02b472f8bf900ee111c74d4a1d853e18b43158edb1e4e1f6611082708523034c2f685e11462239c15182a1145a272414887d9031e28741838f86943b28b42f485e10c560894115853d143a15ac51285af0ac11f6651885e90c562fcc1a0896917e208ac18e853d145e15dc50e429183220a42069cf8301a50a465f8818b17ce2d8c11881951f021f62069c291146217b42f4862b01a6) (ReplayFast.packedGroup 6 0x66c1f08faf1f3e31d27d7c3eb1f5e127c6384f9f81f22fcc05c819d01ea066c08d80a700a23e7c07e86990ee61ad47e28fd78356142c2354fc582c605945e0878b174d3e7e31384910a2a14227c4c0f905b20d4416f8bf30172067407a819b0236029c028862702c23e7c0d586b90eca19cc34e8f8901fa12442848faf1f87145463a4faf87c20fac1f88c7118de3e861c583d69f3f067407c82d906a20b7c5f980b901ea066c08d80510c4e142c284849101fa1a643b9866f1f120f8424f8c7107d611ac63a4f898236029c7b7c05100cd3d7e31386ad0d561d943ba869d0d6e03f40d58f018922142c2844e9586a6090416c83510236067407c862d18660d0461887dd1d2a05040bf4e9581f22fac43a816302ca2ee45cf878b808a021a120c11b014e03d407c805104820f2c5f580731f2a1a6434f87730eb219bc346878b013a3a5460c8efb805a017a74ac0a700a2017c0138029173e3e0c0428c2f04c63d724bdc0291d291e2e31385ed0bd217847a28f43187e30f42d98199061a30cc7e48799082a30e472f85648797046c05380f918360f2c5f7897b17d2097c3c58bec92f7046c05380f900a2070c75b8efb05161cf45ff86c91e010f2e60d83cb0236029c0288f950d321dcc337897b174600a402f4c1b8236029c13e8eb692f7014408d8f950d3e1d6436386990ee619bc053897b1d6e017c1458005005a306c780c20f1d7f15142d94e9582ca01f260dcc5104be30aa4bdc11b014e1e2e1418eb68d0316cc6304241848218b40ce80f903020f2e028811b07963e5434c87730cde1a7c3ac86c70236029c0288eb700be09f4141828b000a00b4762820f1f4a15142d98c508797046c05380f91d6e09f41418bef1f4a2fb2120c0f902c2046c0288beb00e602e47d740f98c4e17b42f0818f0322064c0c3878b12f603e4120830d1f4230cc61e8c031fae3f64616824f04a6095400f802302be10a40b08c3900ee0f2c1aa8fc9185e3f147d28759173e1a0403e43cb82363f5c7d081a91f1a1aec7cf875917721a0473f807d173d09063138edb0482306c7a983ca983701d403b8bb59e0a312a1e5c2411db603e44bd8187032606440c780510796311460280a70236306c04e868b176a1d940018f0098373b6c60285e10c5217ac146827f18a231042d985af0b8e156c2918c4d09563a546244bb592f6061c76d8c050236029c60d43cb92f6061c0c8818f00a2189c1e58ebf1f12046c6048c0b17622ed41428029017a02740af868702c21dcc33d807d04b23d7a75fc3cb01f225ec0c880511d7e000c7b780fb050a3bca1e5c18700b2029c53a83cb180d3afe0c380591d7e3f0c0c88ebf1fc23f8e02886529fc30a1413d8c549d7f09044bd8187032606440c780510bc218a42f583cb183602741428287181631e42d985af0b8e156c2918c75095631c474ac50f092627da60dc0511d7d2ec65cd8e7f17690f2e0a680d3030e029c0558c131e0a306c60842419db603e44bd8187032606440288c77182a313c0538075050a090404e86870d161dcc3b286b50d3a2ec41aa8c6b044a317a120c1931fbe3c1464540f992f61e2c0c381930322014431382d9048230f463b8c151db6029c08d8c4f18d601d41428221185200b40e28e9500be19bc3b9870f0c9a3f7c6458e5f08523214011837f071a087400b8c7d0a8a03e41f383ca9fbf11142248c8519263f762ad85b29fb7324c33ec581191509064bd878b030e0644028862704823e846198c0302363d0c7eb8fd9185a093c1298255003e008c0af842902c230e403b8fdb0eea19f403e8b9f1f4a30bc1aa827f1d353f6e34486b7013a0cfc0d44fd98f163f5c7a1897b030e300c08d819118663e840288075050a194a7ebc02900562e7c73f8bb89f6b014401783f300c13d0e3138f428483189c1208f53888e113c2258e8b0b66156c613c425190109064bd818703220144613870f0ee619bc120802d1f6a3d4c6054fb5848200b4613870f0ee619bc76d897b030e01447da8c051ea7029c7a94fd5851a31427dacc270e261d94345818700a2016403a82851fae02740538a751ebf08946034c1b8b02287460b4241984e1c4c3b2868b030e064402882410442306c6108c0100ea0a147ea4241984e1c4c3b2868b1db6061c0c88c43048201d47eb8c20848306444bd8edb1886309c38a87590d3e1c4c3b2868b0e1e1dcc33782d9029a034c0c3819300b2072410e821f1e0a319c03b85811fa616bc2ad85b51fae302c7da8c55014e09047af4fd780a20a146048fd5814e02727e8cedb0c5218ac2da85cf0ab6312462c8c0f18e20a140548f0b86aa0a72613c2d912f601443138f0b1fa2308c0e48221043a319c2a28e5f085231941bf83ed0791308e02880590c4e309c72f8429184a0dfc1c6849318460f1a60dcedb1886088460d4fd192f601440c882d91e163b5476d86271faa312c7a88fd108513b563138c731cbe10a4638802306fe124c76a821c9fab01d4785897b030e014431382851d2a304472f8429181e3f461bf849307da0f1a785cedb12f605340698187032201dc7858581188a30141468c4304423efe74a8c1a9e170b644bd80511f7e3f442a28f0b1fa6156c612822118c93f4e615822118d93f4610e85b3039230aa7dfc0771db625ec0c381911fa216cc03b8edb00a21514785855b18e2))) (q (q (ReplayFast.packedGroup 6 0x2747ca810302a629d4055805b0922124c0b08c13181e3e641fe81c307ae0dfc00b4b638c4e397c2148c0f0046124c1298103180a1a7c1418eb91d391b6e63b818b18290f4e1a982db028203d407c80510bda178419e828905be0c347e4879907a612d403984f70db6317c054896f0f1b189c3c682110d921cf4347809d082a16946458c931cbe3d9236dc33d01ea03e40cd82df051201444b786db0e7a1b24108878d8a8a16842d98c928db702e403980510cee1a843588f9502a204540b08c6b037e08ac28f8c29191e00b41fa80ab00c513de16f828909ed1a6612a824289ef063405c807300a2189c34c8c0f09ee304c28a85090922040c34f87590d8e3f3a27bc18d00a202ac21f84f68d33063403980510c4e397c24f8c110a12105428a8c13015613de04e868b0eca1b147e744b597fa06345f343d38f320b7c7e48289067a03d407c85e10bd613ac0cd84b509ee18dc27784f517fe258c4af85b309560f4c28f895b07ea2fea27bc0f900a21e3434c849309e62fdc27b809d0d161d943628f708d331e3427580f501f2014431385e10bd6265c2558e5f17f2111c27b809d1e821a2c00887651e4d13de3138e5f01f202a404f80ab17de2e645fd8fa50a3e0ff47b584710b8e2ffa25ac33d01ea03e4275819b036f3f2405c807312de13dc27784f51e82258c4af81b7096a1f2c02e895a85b7050407a80f90c4e17b42f085eb17d6300c0c5818d061a30cc61e82db0796133c61c8e5f186e12ac249895f068227fa1e5c6271f920d0450642db8282300c0c68c3d1e86062c61980f917d601cc028862705b630fc2d785b5079630b4129824f004609542148c39099e166c1528c2f015209fc778459b8c4e27021e5c1411806063461e80f501f22fac31385e10bd60f2c4e789c1099e13d461c8ea5137d0f2e0a08c03031630cc14282db187e16bc2da818d187a3d0c0d883cb185e11561b68c30879703e45f5807300a202a4778825504b2095c5cf8f2b18310b6e0a08c03031a30f407a818b186617b42f0830d01f22fac31385eb0c6e25bc4e78a0d036a133c3ee8c3901ee397c120c4ab13fd050612082db02820f2c22a82d9133e30c222ac3cb04820b6c0a08199187a3d0c62e8f3f01f22fac08d80a700a23e547c686990d3e05943b98759173e1ad43468fa5035a0274616850f050e30ec50e8c3e87970b6c0cc8241028230f462e811b014e067407a80511e1e0f0402f8fb5005630d42468bb8878319bc33987730eca1a6435c80fd16c606b20a0c1990236029c02884551836050435c86bb0eca1d64339869d0d8a1a3436d805f0236014400180fd0922046c053805100ce0f841e08ec518be0a0c78484930a8a0f7462c43c1805200140008027014e014413e8bb3053a027410681610b6a166c2d783c08283115408d80a700a206a40b081410d321a7c3b987590cde1b5434686c700be009c000800500520f2c5d9c27d052e0a7404e820d04aa16d42cd80850b5e2eba1e5c08717450506053811b035205840d68c1b0c520f2c16c83510c5a067422a837d033203e402881410172059407e8b63175a30a4165c047010d05065f48bfd16c603f405980b51766012c165814101e5306e31483cb05b20d44316819d08aa0df408d80a701f20144170866f0ce61dcc3b286990d721b640d681a918362fbc13e829704aa095c7bb4c1b82c2066405c816302ca03f45b18c5f175a2f1c13e829704aa3a325b1c62709da13c45b1881688ab0f2c16c81990236029c07c8051133e2fc463580730172115460f802d03860b8433786730ee61d9432686990d72005c07e81ad06fe1244249850f18ca31a41fe83d688ab03e45f880730236029c028825f1f36310c22a8283013a111c7828c6685c3014477d42db8482046c05380f900a20b6c1708c1b1d2a2fcc62a80b91f2a3e3434c816102ca1dcc7cf8ba70cde01847c1802d18413a5616d82e10236029c1448eb685c30b6c0ce80f501f2066c120811b014e01445f58c3301723e547f48f8d0d3a2e7c0b081630eca2ee437b8e8d1fde30b4142834685b7067407a80f9033613ac120811b014e014474a8beb18660b8416d8c311fd22e7c7f5816102c62ee47468fef1e8a3ebc0a087d09e8b03e45f58c33185a0a1412a8bb9186201cc028862d0c5218ac617837904e20b2c48482bf0dd21c143c189cf1d363d1431c4fef84aa01447d28263185e306413f802d052e017c7f6cf490db13fae07c8beb0236029c0288f889fd303e45f5811b014e01440b28f889f5f01cc7d28f83185a306414281c51f12058c5dc8e8d04aa0a9412185af0d9e30fc3ba8f451f453e2605c80731ebe054274ac19d01f2046c05380510c5a18a416f8bf318c626a403980b91d2a05840c08f8903520de435c86bb1f4a1d943ac8c450caa19cc34e868d050603f404e84911f5e018400b83e1077e0dfc1eb8c709f5f00b41158c209d2b0b7c7d7424186a6090416c83511d2a0b7c7c48fae9fcf03e45f980b900e6046c05380510c4e018433787730c9a1a6400b80fd06fe12442148c7307060e146378c711fcb0fec1eb4faf9f3e03e45f980b9033a03d40cd811b014e01443138fd900c219bc3b9869901fa1244284850b1f5d3f660138029010e2e9a7d7c0f917e6029c02880610ce61d9435c8fc5035526a60e081c713513e7e0ce80f501f2) (ReplayFast.packedGroup 6 0x1c4c786497b81f201441298fa5004607045cc8071005202741c486870a8a153c3b98bf705c719bc1714683889e13dc0db8189032a0144039809d0d0e1a2c34687730eca1d6433787130d8a1cec0a084cb0d06300c6058c11180a3edc31b84cf04a60b8427f801f1f9e045424882d902251a0e22784f700a201cc04e868b0eca1c4c0a084cb0d1a1d6439d86870ee619bc33d81b7032a1a0c5dc863716c6133c625824f1f4a09544bd8baa977301cc622824f1f4a09544bd8ba696c713dc0db81890bd2178427f84fd0922143c5b18c49189a0ff45d9c56107b92d8e07c862d0c4e3e9412f8181117206840b282e117391a0e22784f700a201cc04e868b0eca1c4c0a084cb0d1a1d6439d81b7032a17a42f083bb0ad21a0c6198c3912e718dc267850d09f91a0e227805100e6027434587650d8a153c78885a38c4e31146258637099e2cca265c0510c4e1034214802306fe0e341298c47185a132c7a84141889e13dc0288073013a1a243ba871f0d5606dc0c481950c4e10940a044cb8a9e3c320a0c073089e0b6c2658c73099e16040a044cb8c4e18dc2658a0c85b7189c16d45978b02281a27bc1b70312016c07c8627014e02a404f8be7182a305c6038b9b1f4a3c1460282db982216042678a06836f016c00480f900a22f2c5e88be300e606dc7dd82db17a613dc5f2828b0a920e24054809f1f7a2f5227bc00901f22f2c02d8be305b62f4c5e8824f1f7606dc03980510b6616bc2a282dd071209f41518bd487133a8410642db8012016c5f18fbb17a206dc07c8bcb00e6014414182db17ca16cc2d78545041a1b2439e868f013a0b7605480ab17aa171c5f042db80122f44141805b17c63eec07c8bcb00e601443138f0517be133c2c08b370c6e2f640c58bcd014e027434487750d561c7c0a0c41f0026059c0a9405b8012065c5e881b701f22f2c039819917b20a240c68bcd014e17b42f0830d00a2189c2f4805b06aa1e641e58bd502822f942d985af0a8a171c106856517c21b2472f873d17be1a3c21e809c828306dc07c8bcb00e60a24053805102821b2439e868f013a10547828bde82830a24783405b8012065c5e881b701f22f2c039819917b20a240c68bcd014e0144313805b041a151416d85b317aa2f942a78bdd1cbe2f7c224809d0d0e1a243b987750cf61b3c0a08bd30b02092216dc1b701f22f2c0398bcd014e01443168629051e0de44e4877717ca168c53941b78382071c1298bd280b70144004819703322f6407c8bcb17a206345e680a700b601cc144862d0c521b24360873d0ee61a3c36a81b71f660de414e89c90b6a165c2d78be4836f065c004818d179a029c07c8bcb00e62f440cc8bd905120144364873d0d1e027436287650dee1b4434186270bd217840a08bd3038e0d2412485a517ca16cc2d785c70aca2f8472f843d17bd050607c8197179601cc0c68bcd014e093c7d2825512f62e5a02dc28912e63972004c5ed0bc203d40a082db05ba002419e830d00b606da1a5c6270d921b1439e87650d421bdc081834b09e213d42cd81b9133106de16f838905120cf407a80f916c6066c0db84f696c70b7c1448051031a3f3c4b9c6c50eca1bdc1a3478d8c4e11242268fc689ef0cf407c819b18d6317c1b6895880b7050416d82dd00120b7c07a85ed0bc20cf4186838900a20a3c054805b0f1a0b7c1c4833d0c5a18a40c683790b3613dc4b9478d80e60a24313896112de1e344b4405b85120b7c1c481b700b51d8e7dc809c879f16cc2d785450b6a1d8c1084389851203e425a8f710d921b04362873d0ee61d9434786770daa1bdc1a5863717fe16bc2da838917de02a414e43898b5e03e402885c717f602ac22083f5013a0004031400981f20e245f9814118160b6c07a85ed0bc20c341ab86db05ba2ee46318009079e31e42d986270bd217842b28e5f18e6133c4e043cf81f22fcc03989a901ea0144313828b089e29cc7d98549041a1b2439e868f0e2e02741e7809f18e62e9c2678fa514be16046224a7385160144054809d0d0e1a2c3b987650daa1b1414e820d0b6a16442a28a72801303e45f98073135201440d8836d1f6602a413e877718f2113c74d8255049e31140048257174e3cac610477784fa16cc2d785450b6a08343b1ce5105390e260a083570db60b7416d80f903162f9c5d9838904fa0a0c1458c07180a305c12782a50b5d0e260288c0906c6301c0548389182e16cc2d785450b6a0a7436c87650d8a08347848fca87a7094c60243898b1e2bc216ec14101f20f4c1ab82dd17e6062c5f34357831a066460542dd81ea05041e986db06a60b6c2f685e117660c346058bb905ba09f4141828b16c63eca171c3d907c2018a16ecc0b17720b8c16e89a9017201441c4820d0d921cf438b83cf18e6111c2678356879f189c72f842918e20dfc249844b079d0e262a285b30a9231e21c3c0ef091d0d5e03980510d1e1974358809d02a602a40b08fd906ae005c37f83870712177e3bb87630bbd2ee64d480b900e601443138bb904161b2439e868f0d42040c2498c711cbe31cc22384cf013a268c05584f118ea147c4cc4bb984fa0a0c1458c5516c731145b18c7897670b6c0a0818b06a20b6402d827d05060a2c6038c05182e2d8e12782a30b5d016e02880b916c63044267844700e601647e786c90e7a1a3c32e86a10d62)) (q (ReplayFast.packedGroup 6 0x18dc2498b37099e3d42331c627146218dc33186bd0d9e1dd4344809d0f1a26d6226818d0d051b3672f8c8a8d7b18a43158247052a173c51646638c4e167e2668a068b2b3b6c775841d86ae302c5f98c79188a31dc0c48f7917b2027405c86890eea1aac38f85950b02133c0a984e7083916567bc809d0d161d94389862718e63b5472f82d918e2124c7a0424580123b6c62280f91dd60144313802d038a005c122837f0b0239ea02dc00900b616bc04786630b2a0d54741459580b600242d7808f0c5218b40ce83790cc61af476d81b701f23bac02886270b2a27044e48e9b082a3c14646459581f2002476d8eeb00a23a6c2ca859f14f51af614a89c9052a16bc0048edb139e164c62882571fa5198e314862d033a002402d85af011e0de433189cb1db60d547be8c448cc7002476d805b0b5e023c0db86290c5a06741bc89cb06aa31e433184491ed9198e07c80091db63bac0288e9880b718a4315805b0b9d0f063318c87088a323214dcc77032e2f6202dc05b01f2002476d8eeb00a216cc2ad829b04aa0f0413d825704b21b344da81990d7a3c143378c8b0ee63f7c5dcc68701391b3600486cd032e30a41108c6a936b0a6c1e0825904aa00242d9855b0d7a0f0413d80090b6616d40ce80f91db63bac028866f0ce61dcc3b286870db202747e88f0b088a3db2366c11b179e08845eb46bd80a2019c02f83ed004e02245d443c1801216cc2ad805b0b6a3b6c02c8c4f0332065c0db8c4517a63c2c7f68f60853700242d9855b00b616d407c8edb1dd60144782829b189e31246258199088a06dc74c429b9e0a016c2da827b0782066414d43c1801216cc2ad80f91db63bac0288c851916111474c429b84f618a4004862d1db63c142d9855b00b616d40ce80f91dd60144313837907820d54778829b1382272436c86d7082a1d943ba8c810ce61b3c1f68243000a018a1e0c0090b66156c0288c7718e2065c1f68bd90532046c36e80670e7a19da148c35511b9016e00486271ea616d4314862b0b9e03e40048edb1dd6014402d81b7013a050434387730daa3c2c4da41b79fc209fc6224141813a3a6434387730daa3c2c62282571841016e00485b30ab603e476d8eeb00a2016c7668353028209ec148809c828300247668353032a3b6c028805917a63bf408d83c11ec1016e0048195033a3b6c316862906fa0d4416c805b04f6310a02dc0f900123b6c7758051013a1a1c34587730eca19bc389869d0d9a046c7ca8bf0801303e4028805b036e06540c481410b5e16d435e800917d6300c6198c3d1e8601cc053809d0d0e1dcc36a8bb91e1630ba5dcc1b70312002460180a701f22fac03986bd00a2016c61e8f43013a1a1c3b98727028216bc2da85c7187626a628783f508c9002635e81410b6615140db818900b603e4028800913522ff460a8073014e306c61a8c5f06aa1ddc0e081c7177130d62d785b30c4e17a42f085c70aca323c72f843d1915306e04e868b0eca1b141c48f091f992ee61298c4e93531af40a085b30a8a06dc0c480f900a2189c4d48be7014e1dec5b1825300460704214838900ee2fe25b1ceeb17da071c1c449a98d7a05042d985450b5e06dc0c480510c4e01cc4d483d314e60e24223844b1f8d29ce05480ab180e171c60943d38382071c1e949a980e6002435e81410b6615142d780510c4e17a42f080a70aca0eec72f89a9038200440e382531ea2111c267809d0d121dd43558156935316d41c4820d0882111c3608c890ee6171c36a8f0b18b51e8604e835505233a5c14e40098d7a05042d98545036e06240ca805b001201441488c0b135231dc03980a71ef20e2235ec1410b5e06dc0ca86bd051209f41418c4509ee315235ec1410b5e06dc0ca8c33050a09fc6168c2f09ef0a8c1274141836e06540a082e385c60a2c1468c3285c730fc1448c78828313dc0db818900b603e40288141187e2ffc60b8c931d1601cc04e86870ee619bc35e82e318a2094c12781c103960954615802d0712018c2b781e485c703e45ff807300a23a2c04e86890eea1b3c3558627038e090c12a8bc91d4e05520a0c4f700b6189c0a08c3d05c6112422686839e06322a171c2e3189e071c07c8bfd00e60144313809d0d121a2c3ba87650d9e1c4c12485811916397c2148c8506fe0e342a784cb9e1a31f2171c0f917fa01cc028862704a6008c0e081cb085230a4645802d08920e2404e85450a9e1a1c642877305c5050627b81b703120654028862d0c4e18a4227868306f205043d08073013a1a2c3b28713099629cc6018c33187230bc31b8b6294e729cc314862d032a06241bc86270382070c4d482531d8a18dc6028c4b16c70d542678a6294e7113c0288073013a1a343ac873b0d161d9436286870ee61b54314862d032a06241bc83890416153c16c8bb90c6e2d8c5398c11099e0f2a5dcc545089e31cc6388c4518aa133c129824f004609541ef82990922166427f4b638c6e29cc1aa897b079529ce039844f0c4e298c539897b899e316a3d0c6290c5a06dc0ca818906f2113c07c8beb17e62f9c5f78bed0c6e0d5412987a1038229ca0a0c6290c5a06dc0ca81890d060de422780f900ea05045f58bf317ce2fbc0e3835514e51a0e22784f701f20144313868301a62fac4bd8eeb17da3dac04e85811cbe10a43458f2f17ee0dfc1c6876517ea) (q (ReplayFast.packedGroup 6 0x2476d8eeb00a2027434487750e3e1b3c35580b902a2058404386db17363044728c581048e01ec20d46db80b60024028811b0db5317602d800900a2324c0c68197182e2f9408d86db1f1205840434bcb8776189c2f085eb09d62f2c0c484ab184e18dc5f28c8d0926133c4fa4c278bd613ac2f083bb0956189c50689ff099e124c5ef4c1b80123b6c07c8c1381a63dac5ff4bcb979605840438c1302ca0b6c60b4c1397562ebc267841f8b02107a5e5c62d02aa05442678011191a090c31b825510ea02240c04ba59e0a007407c80091db63bac3408051011e1e3404e868d0eb21cec6288bed18961e6460289cb010e05844b9c9b512e6313a4dac0f900123b6c5f680511369272e0048edb180a03e45f680510c5a2e840c081651172313c4dac19709962f4a45cc6270c6e133c45c4799831206345e98c4f092618dc26784fe8f1b0a147ea470f8d0e1dcc3378051005e0f9c03146db9f1205941128ba48d03023c1dd8f050781132e08d8f88811f016c31385af0b8e023c222843f068b1094644408f811e16cc2a280f900123b6c028862707da1b6c2658345079a0f24249837f070a10a45ef818918210d1677586270e261c543b287590d161a7c04e8285180a2fb40c48bd30172124c212810318960d142678a0c899701440048edb01f23bac2d98545011e0fb4340805b0b5e171c2da870f031a313c2658c8e8e1f1b6c02880091db603e477585b30a8a023c1f6868100b616bc2e385b5180a304c265c28508ca027428586910e32132a36dc05100123b6c07c8eeb0b66151404783ed0d0216bc2da86270e1e1b6c232850b09961c4c38a87650eb21a2c34f809d050a2fb462781970a122f4c248811b017203f2265c0510c4e0f341e48491070a142426546db87da023c02d85af0b8e16cc2a280f900123b6c77586da8e1f01440048edb01f23bac2d98545011e0fb4340805b0b5e171c2da878f0db7313414284b48d03189c395872f0eca1bec3898691079202741bf8385050a10a4625408f80b6002407c808f17e63b4c5f8408f80b616bc2e385b50b66151407c80091db63bac028862707da023c2cf8681181631d40c48bd90172124c1e6870f0e221c543b987750eb21c9c355869f08ca03f42858115084a318c639836d099e3cf40df468180b60024769818b1811167e1ab86da811f0fb402d85af0b8e16d42d9854500a2189c04784eb03320a6c63a811b0172167c1e4870f0e2a1dcc3ac87270d3e119478080fc8b3f001c00a8fe6811f016c004808f18ee3b4c635408f87da016c2d785c70b6a16cc2a280510d0206542cf80b9011d1a063138c750a1e119439587650e260f241bf83851cf5167e0ce805b001203e40cd8ed317ad09067a4872a811f014408d859e80b7002407c805100b62fbc1208c55031606540cc808f180e2f5462f85b31fba046c05c854518b20fb4225859f892603f472683cc8483002402d862704823b7c6308fdd18b211142128c5a8483002476d805b188203e45f786270482316472f8c5b1fba31842cac5810b3d10761428013002a055c20b8248848303e40048edb1dd6016c620828500a2027434587650e26189c1f6824107920dfc1c28fa8848315142a3868080b703e40048edb1dd609042d985450ab6107413f805b031206342ca878d07da12d23c6c0f900123b6c775827f00a2027434487750d562fdc6428bdd0172055c32bc4cf1eb516563138595190a111c61345958c4e112c22284251915016e20e827f048200242d9855b0a8a016c07c8edb1dd6189c60783ed096a111477244b580a2195a20ec241001216cc2ad854500b603e476d8eeb00a20d5c20e8c051816303c60a827b032a0fb42258bcd013a124c7d3441d80b60d5c12080090b66156c2a280f91db63bac028818903162f640db8c7118ee0fb4249844b0cbe0f32120c05b01f2002476d8eeb00a2023c0db841d0482002476d808f036e016c07c8eeb00a218b431485950cc6027425a868b180a0de43b289cf13921c4c2c089b48cc711243c644b5831a016c004808f1db606dc120859501f23bac028809d0d0e1dcc36a86630c6e313c6358221096a30a2331c0f900123b6c775808f036e014404e868d0eb21be412083488b2b03e40048edb1dd6014460b8c51031a324c745809d0d0e1dcc36a8fd3096b095c14b424180123b6c04781b700b603e477580510c4e09045ff8c17031206345f28c9301723a2c04e86890d161dd43b286ab0e26055c2678c8d1cbe10a4643837f071a124c1e383e718fd090602880f90012016c0478edb036e165477586270cc609042c0878d013a1a2c3b28713136a1e645f384b517f2062472f842917962fdc1bf838d09263dec1e349b58f1a014431386370b42132c0c68c111cbe10a4607837f071a0f241f38c0c899701443138c8b1cbe10a4642837f071a132a3c6c6270f1a113c4da47998c4e283402d80f900123b6c7758051013a1a24345868d0eea1d943ac86ab0e261be41a682d9139606243cc8a7b817213840a849cb9db618b43158c0904423004138825711d51e660048f8f17bd090677586270bc217ac6028bed1dfe06240c6809d17a6313c344868d0c6e1dd43ac86ab0e761af46258f511cbe124c12046bd8c6e02e4267815309ca13f2331ceeb0c4e034c3cc82d90cc6301477f8189031a2f4c62780b91e82) (ReplayFast.packedGroup 6 0x19ce0cb807b01f2002476d8eeb00a2303c5ee86730172046c7af46998d320a141438c711fba31e234ccedb188a31247ee878c8d03138404c819700f603e40048edb1dd60144313809d0d121dd435586cf0ce6397c7ee868102a2004405c82491dda2f92340c0091db626d4602467397ba02e40a846638cc6305a32dc7650ca9195e7a8844918a1019e03d805b01f2002476d8eeb00a216bc7ee85c7181e2f746248c8307ea046c1ab86d10eca019a1abc161181e058c0b28bc317523e0c74686991849091e07c80091db63bac03d805b188a3d446028bd318a2272c7c18fbe813301ec02d80f900123b6c7758051011e167c04c819b06921bcc143809d0d0e1a2c3b987650d6a1a74123835717c61c3c60a4357848e002476d807b011e03e404c819b06921bcc143805b0b3e3bac31384cf0cae397c608835717bd195e03d80f900123b6c7758c0f17ba0d5e08d865a848f03e40048edb1dd6016c03d859f00a2023c04c819b06921bcc143809d0d121dd4367862702c20d5c1238c8486af058407c80091db63bac02d807b0b3e0144047809903360d243798287013a1a2c3b287130d121dd43678627099e195c72f8c1117be058c0b28bc517563e0c746825517390d2602d800901f2066c769807b1fba3192033c67300cd0266004805b00f6167c76d808f01f23bac0288627032a0264142809d06ae1a1c34487730eea1c9c35586cf029e054400180110486092412a8349190a324c72f867c869303e40048edb1dd6014404e868f0e7a1d6c34687590df21a1c3b9866f00f6016c2f4862b099e0a6c31b834906a60aa410f85b500c614f42d4856f1445167e313859f1dea32147ef86cc8b3f16bc7ee85c7190a1104641435782c2002476d807b011e065404c828501f23bac0288627013a1a1c344868d0ee61dd43ac87270d9e1be40a78357190a324c123cc151cbe058c0b28c8b178e2eb42c08e8d04aa091a1abc099050a189c267829b0c6e0d241ab8c0f1cbe0b6a1abc163033e1f7409b812d177d0a6e3138e88829f01ec02d80090b5e3f742da85c7190a303c4d48c828133189c6388c771cbe133c639408f9ea2133c627407b81f2002476d8eeb00a2023c340807b17fe2fb43cc8287013901ee03d808f00123b6c313814f140e02640cc8c4518f22e9c122c58118e50266313859f029e281c5068099011e0eec07c85e90bc2066c37985a10abe28120a7c09900f601440a7824503320d5c2658bd8848b167c04c8681011e03e40048edb1dd601440cd86f3048a0274143869f01722f4a122c14f0b3e0a6a0a7c59f01321a04047814f048a066434f8ba48b3f026403d808f0776002476d86270bc217ac0ce818b031a167c6228c79174e2f64255849318e616042678b028d3f002476d80f900a2189c0cd86f3050e30145e98c4f0926133c20d8c4b0d3e10a43ac837f071a1c541e383e7188d0a6e34587650d3a1a1c3b986b50132016c00480f900a2066c7698c0905361c3e08d81a91da23e5214dc0990c4e2f8c2678bdf08521c3c1c68bda813301ec340808f01f2002476d8eeb00a203d40ca829b188a31e4143809d0d121dd438f8ba7013231ca5d3c0f900123b6c775868100a201ec0478c79188a0a1c04e862708521c3c1c68c6e974b09140ca805b00123b4c34080f91db63bac028809d0d161d9434e8c0917ae106c2498c6a848b058403d8681011e016c07c80091db63bac0288c4518f2302c143816302ca02745e08ba70d123e0c74687751842095432886cf04892e7607c80091db63bac1218247038a30ac6148581184525ce04e86870ee619bc0314799811e03e43138c1b08521c3c1c68bf48db730140b18bba8d33071434c441b80a2046c07e407b81f2002476d8eeb0d020144047878d013a1a343ac873b1e0a306c03d8c5118961e6460289cb12e6002476d816102c61e2c5dd407b811e03e40048edb1dd61a04028878d013a1a243ba86cf0836090c12a807a8837023c07c80091db63bac34080510f1a027434387730cde00141f6806280f701ec0478f0518360fb407c80091db63bac3408051011e1e3404e86890eea1aac34387730cde016c10f8063000600a4016815118023b645ce407b811e3c1460d80f900123b6c775868100a21e3404e868b0eca1c4c34487750e3e1b3c3558189031a1b6c5d28c7d17c6324c6458383017216040a882470836058412a807b01162eb25d2c051184e18dc63f8c8d17ca0f9c1c18493078d1b6e0c68189011e3c1460d80f900123b6c775868100a21e3404e86890eea1aac32886db004e01340278049174a309c31b8c8d17ca30ac1c280b9038a005a5d2cbe3178e2eb405c816902a11b6e0c68189011e3c1460d80f900123b6c775868100a21e3404e86890eea1c7c36786ab0db607041248fdb1796309c1c28c5c8db706340c4808f1e0a306c36d80f900123b6c775868100a21e3404e86890eea1aac01280b302ae2e9461384cf18bb18dc6464ba5811e3c1460d80f900123b6c775868100a21e3404e86890eea1aac36d8025016605440b080870e3e1b3c62e8c8b175a0e1472846db811e3c1460d80f900123b6c775868100a21e3404e86890eea1c7c36786ab003a0dfc5d28bcb18ba1b6c0c4818d17c602e40a884e102ad1b6e31386db032e165464546db81f20cf4313819b0db616545ef46db81f2))))) (q (q (q (ReplayFast.packedGroup 6 0x1a66313878d0d3228125e4c23106092f1e0578388978b32240578c10978700245bd80af171d168e62885e90bc231242b48b9d0b452cc65988285050630ca598cb3118892f0616c80090b3638fc1188c67177f133c6354bb5848600440e381571872133c61e46978eb21a5a5d5c35503512e965d28be49753316c620858118c12e9e23385d6836f3f840db8c40974b16045e94b9d98a2153c6164b31851230b2581cec30cdd29ee1aa89c094e70964471459b8796166a516c3550b35289676f8c6093db16e459c49cb85be25824dac24f188926a631385bb0c6e2ce24c9c6370a9e2cca4bdc6290c563da245cc62716722cd42d08b308f33175c2d6478d8c4e18dc50645978c4e32146278c931cbe165c64547399f1606b238fc627141a280427889f48e1f264c04e46f982ca22e236dc7750e3d1a0e3138441087a1a0a35ec051013a1a1c3b9866f00c600141c4469f985a3e945cf46998a9630fa348c09d1dee03f233ec5b51462166433146738cc628c42cc8a2c8cc73c7c513465785be16962c089688b3f31447d28bae89ff0fc422f44cb867a18b43148c59031a303c1bc8e52869301cc1a4441f83820e2220ec4911e81104616f8eb6881f103c02d8c48881f0eec222805b18950d5e13f8289185d0d2605c82df1e810b762a38a2485b730f464985e90bc232142b4829b8a9e2892122c6f318f103e664685e90bc215a479a8a2a80f72eac13a806784b20a4202ec6270851016e2f485e11db63d8a004c0f900b602a4055800917de2fec7828a1d1835002602d80ab015200243138067031a01ec78282db05ba0d2402e8c8b0b2e324a02ec34905b63c14033818b0c4e281c506805d0c6e091202ec2db0c4e2834004805b015202ac03d82dd00ce324402e89f509e2147c500405d81f2002476d8eeb05b6019c0c4805b015202ac03d82dd05361ab43b2869d17ca02e46488c8700a2189c24880fd07fa01744ea43498012016c05480ab00f60b7416d8067031a062c76d8627188a31246278c51189a18dc1a483fd153a0f5c1c583f3188d0d26004805b015202ac03d82dd1db63144033818b188a0634627863703122f4c05c8c4d18920b6c04980510c4e124427f83fd0e722a743b2805d0d3a03f216ec5af1fba31642e38c8285b701ec033805b01563c1416d8c89048e320216dc07b00ce06342678c8500b602ac0c68c8f048f0ff404cc51f08d501ee033818d031606240048edb0c4e17842f583bb0956026403d82db05ba281c4fa83450b023c1412343459926124c5f242dd8bd617841dd84ab0c4e31dc5ec8c7909263c141228b0285b717ac2f083bb0956189c6228bd3189e31442498637161101ee04c8067031a06240c5805b01520b6c7828247099e01ec62f4247991a322c31b8c2680f7002476d805b00ce06340a78189048e02e404c809101f23bac1c284cf1926160403d821f18510b6e63b84cf1ed9091e78286cc829f313c2678bb4813317ac033818d0bc206241dd84ab00b602ac05486270b5e0b7404c82470b8e053c62f42478c4e323c0a7c49313e9026602d80a90b5e019c0c68099024f171c62f8f0512f50266033805b031a02ac3138c8f099e0d12033c05b014e3c1460880091db630140338c170b02189c04c8a07082227b204cc05b014e3c1460880091db630140338c170b0202a4603809101f23bac16d8c15032e2f3405c807b043e300203dc051005a07147ba824880cf016c0538a730b5d016e00480f90c4e01ec02d8bf71cbe3f7460d405b80f6016c07c80091db63bac028809900ce06240c5818d0d32167c04e86890d1a1dd43ac86ab0d9e1c7c39d81271fba189c0938e5f029e091c14dc41d17c9053e6228f5117a6313c35e8c50824f10745ee4067813201ec07c80091db63bac0288627024e06640cb869900ce053c3398e5f02aa1aac3ba8689013a1a7c5068a070996169460b414f80ce026403d8627029e283450385a50536103c4f2414f82c2053c033800900f6049c0cc8699032e026402d80f91db63bac0288627013a1a243ba86ab0d9e1c7c1a483571cbe091e123841d8172055a123cbd917be107420f414f80ce002403d812703321a640cb8edb0cae091a033c00900f6049c0cc8699032e3f740338672824f002476d8127029e01ec34c86f3050e016c7698c42824f053c004805b00f6167c04c80f91db63bac028809d024e3b4c0ca86f301f2002476d8eeb00a2027434487750e3e026431386630cfa397c34880130172107c5ef46918cfa198c60486271cbe03e40048edb1dd6014404e868b0eca1a7434487750e3e1a1c3b9866f01322f5c20d811b09221a4420f8c668d2301441bf800707ae0f84030467d80f63192331c0091db6310a093c68d0eb21cec34487750d9e1aac775819b02aa058409383490cc63f1460546638c4e0d5c5068a071cbe18dc33e4349982e2f2412a81570022090a093c627188a301436d8c4f18a218dc27e81a30342298c0938816829f002402d807b0b3e03e476d8eeb00a2053c1a4872f032a1bec34c86910139026603d805b01f2002476d8eeb00a2189c04c81890316063434c859f013a1a243ba86ab0cc6397c53d86cd97c6133c5ef46819926133c14d4663844a319204cc07b0012189c04c8199032e138434c86810ce6397c7ee869f0996198a34fcbe508922f7a265c0510995) (ReplayFast.packedGroup 6 0x178431580f90b3627041868355026638dc1178541181a0a6c60042e3807a189c2f685e90bc218ac62f84cf01f2166c18681331c6e08bc62b8541183a0a6e29b8a02829f18a43168379188230140a78a2c847f18b43158275030208fc14d82e3099e30540338bac85c7189c4e088e306aa09645cd429b8c4e301c5d18c5f02ca133c433423f8c4e31045d08c05189e05941aa84cf10f906be004862717062dec71f8a7a825f18b431582750c4e2e8c5d684cf11c63cec11780f98c5a17b42f08629060a0dd42cd408f84aa3aaa045c009011e2fcc5fc8b7917d601dc02a82890116304c5ff825f1f4a093c129844917d22e6412a801b006603e460d80a501422fec7248be681f300245bc8431085e2fd45fd8405054611b2045cbeb051201545fc8077143a16cc5fd8545087a022c7d282531732070407c408b97f228745fd843d0b6615147b28beb00122de42f685e90bd606bc05280af17322f9c01e808b031204ba0d7c28900aa2d8a047c08f053504be0d7817900de08b406583d103b60092045c08b0b5d03e60528388811f023c0048b8d0462319a047c08f05c603e431685ed0bd21784097830d047e06341a2825f1f4a094c0c080230b4a167c03980090c4e2dfc5bb8b9316f62df45b9805505be112401981650142216c792841310a516961a282530046093c12a8fa504be178404780f900e617a44d7856108020f622cbc6290c5617346488baf085e395a1a2c23f0bda1784097830d011e0b8c07c85e90cae0d141ff85610ad3127c1ee436d82ca21321a2c5e90bc218a431585cd0ac20d143398c3f17ca0b7c16e434598a230b42a48568847f17b42f0812f061a023c07c83bb0bd2066c1a2823f1f4a094c011836d0b2e167e2b08e388b2f00243138b7f16ee2e4c71f8b9105be2f2a1b6c3bb0bd217842b0859e868b0d141b6865a868b31446168bd305be2f6a097c08f01f20eec0c48197068a0d1c1ff812f0b4a006c01e82530b2d16962f485e100de04245d945978c4e169434085970f1a219c34c8c168d03133c3408c15175a16040b2886e8cb7189c4b489610b021a022d2cc511742301437c8c4e868f00245c98e3f0f1a2e421a2c1970312023c3168629068a0d1c118837717820b721a3c5ed0bc22f221a2c6290a4600243138b931c7e2e445c78b7b0c6e143c594408f81f201cc2f685e1143a16cc2d785450b6a023c61c805505120d141868bdf01720b7c2d281c70b46084c64586c90d8a063439e876518221a8435886f701f605440cf83468b4b13dc62545a385be02e414480550c4e071c4b0896f042613d460786c8868b32241dd8189032e30445e28c8b0d06027434387730e4e1e3c1f083ef18f60b6e1c584a507ad023e2d784f70bda1784047830d0b5e28740398b3105b606341a285a317a230ec6018053017210f4057809d0d121dd4355815102c2022e151808a8b47002416e82df17ee2dda2b4c18d00e631346028c2d17a610f4057845580aa0b7c38743458c5a060416e834505be30ec6018569173d0d165e68be10ad22e5a16dc5ed0bc2023c1868a1d03360b6c1a2859b17c60b721a2c5af03620a9404542db8d9a0b745f182df08a9023e2d784f7032e28740c480f9077601cc59882db011e153c2d18c3d038e0d122d1c1890c5a18a4267859b04620dda1a2c055032e06242d98545143a30d460a8bc7191d023e31485230c4e3134602808f068a313a2b4c165085e218a2a7c6290a4600243138e3f17222e3c5bd83458a1e280216ec62712d228144b042db832e287431481890a4617b42f08111060a08c40048e3f0e3e2e4207cc0f90537002451840f98bc23d942f485690bda0a6c61c8c8d1e6a26447b28c8d032e322c31b80f885373d9417185e10bd215a41e08f1300e617b44c9830d05b606341a2829b047e097c7d2824f04a609540e082dd0a9e30dc5e88c030d3e30641c280b902ca00cc05080170cb601f22a7c2df17ba2f345cb854f01420e2216ec9671e6215244b3429b8bc217a42b485a5053630dc616858105b90d162f085e90ad230fc5f28c8705be152c4b342db8bda17844c9830d1eca0b6c2d18345049d264e2f08f650c5a17b43148189032e264c118830506ee2efc2cd4991861a2f7c16f89668b4b16945ce46578012195c5c0445588aa166a2d1c5a3189d167e314862b0b9a1b342cf899117c60b7c45c85b7187526464c889b30b4216444dc459f987e0b7c3138c910b3e1a042178982935f00245c9844916fe015461149918c4e26744d7841313110d161a28be318490d162f085e90ad2189c1a28c3f186e30f4267854713390d162f585e10956189c266899d132215241a28c86932717842f485690012189c5bf8b93171638fc4c98b90984b0a842cd465b8cb619fa366c6270d9a2f845cb842f13c9308e0048b7f171e2df45b98289006610bc0528c1b9e460202607c73d0d42040a5fbc23117ad0db65f185970b361e341b68c6c97c7133c36682df187928c65188b8690bf21341a0885e85370b7c5ee8be5174a0a6a32bc00916fe2ddc32b8b9297b7189c627808f179718dc4d14b9d8c4e17a42f08c490ad22e74266899c946308c46314a05882625724e5c5ed0bc20c34004862716fe2ddc5c38e3f13951a660b28bae85b71a642c08a310c6e0b6a34cc5e10bd215a46438c93099e1a62339c5810ce5)) (q (ReplayFast.packedGroup 6 0x19c5fc807701162fcc5fe824317fe18dc1248bf117fe2fbc0048b790bd218a43158143045e08345f485cf0a7a2fd42dc853716c109265ff863717f22fbc06986290c56174c5fd89a90b76104c57d424397e609245f88beb17de2ff43bd800916f20d5c0a1822f17d2090c0518b99007a01bc1ff8f648487070c121424997fa1dec5f98beb00aa0d5c5f7800916f218a43158bfb01622fc41178be90bae070c1c485450b5903e60338beb00aa2fe403b808b17e60d5c5f780d30c5a18a41bc8be706aa02b407c8c1317fe112404e86870ee61b5474d8f0b04aa164420f825081f32fcc5f580d301f206be20a8a2c81f301dc07c81338b6a16ba07cc0ad00aa1e82033c08b00ce31cc07c818d035e0634099424380aa3afc1c44133986601cc63b8447099e318c0048b870bd218ac0a1822f0266083463785410486016c12983ff003601ba121cc2118aa18b4313862b188a09c412b853711f908360218e36826731540048b87045e30840e1827d00aa18a43158c7501620e242a2879881f3019c0458c7301f2133409941af98ee133c099c24518aa17a42f086290c56173c2b085b9117103e66318c55181602b4619827d00aa00245c380f912f610241178c21038604cc2da85b30a8a083436087730daa0a6412a8257136904ce2288fc308e103e66058009170e01cc63b844701f206bc02d825307fe006c0cd813300dd06be0048b8718aa02b402a827d013a1a2c3b286c5188a06bc1178140835f09f402a85b50b56151478440f9981601cc62a80ad00aa09f463b8447013a1a1c3b98735099e31d42878167085a13a2033c0f9031a019c04581af191a322c31b8c8d18b630e42f485e10c5218ac14d41af835e03e4033808b05c6090c1248c3c848717a42f086290c56090a171c5ed0bc2324c267859b03120c320d7c067011617a42f086290c5606bc61c8c5b191a322c31b829b8b9e15842dc854916d106be314808b0c5a0dd407c80670bd2178431581af053630f4121c5cf0ac2090a14dc1af049317a42f086290c56173c2b085490cc5090e31384cf0c6e22e459b823f8b222cca0d7c0090c4e17a42f086290c562e4c61f8c93045e133c18a85cf0ac214f40d782df03122f920d7c99d134215ac4cd414f84ae238a07cc067011618b42f685e10c520de407c8c3918b630441aa81af1916065c186823f17bd03e604580f9032e17b42f0830d0c5218b41bc814e825f2ea47d640f98c5218b4045837900ce00240978b83185e301c5128c6118be015407c41af991a18dc4e7414f899a166a097c08b00ce04bc31486270c56305c60a84cf0c6e173c4f6412f8c5218b41bc862706aa04bc2668a5f14c6164c77c8a60825f324c2678a2c8257015410640ff8c5a18ac763824e81f30d5c03986270bda1784267863701f2166c531830d0266205c0d381a509fa0274095873a80cf18ac045806704a603fc0e0801b06ae17b42f08629031216cc2d7830d0a8a053c0c6818900122dfc71f8b9116ee01541e5820d01720b7c1a540ff80ce094c0e0808b01fe04bc61c40ff8c52022c3158067049e094c0e0802304aa17a42f085b30b5e06bc0cb80ff0486175c2b283ff1c6a1414235424380122dfc5bd8a7500aa0d543bb40ff8a8a0704011801b06ae00242f485e10c5218ac5c18c2f17aa3ecc02a80b90426175c2b286c907fe38d439e806f09221a8408a80fe835f18a431683790046006c1ab80730bd21784315819b048606bc2eb856507fe38d4084806e835f00245c88447035d090e01180090bd21784314862b1706317c26785d70aca166c0888e34835f00245bf8b7b14ea01541aa8e9a80cf022c2f685e10b6615140338c39189606bc0c4818d061a2f7c2d18c8a835f312c0e3812f80aa316c6088355015a1dda033c5af011618a431580670312063409789cb007a053e72485d6825f022c0a7812f0cad053e316862b04ea17b42f0830d0012189c5c08c41185a313c5e984cf05be03e446c822f1e75019e2d785b50b661514045835700e618b42f685e90bc218a43158379029e065c186859b00ce06bc14d803d0bae15941ff806f022a0b8c1218c031e5a2f441aa8f0b00a6272436e84151d3d090e0398055038e3c2436486c50e7a1d9434786d10492090c20a8255013a3c8405681611f622f32171c357185e2f547d980551e123aec7ca429b80122dfc5c18b7b16ee0d5411fc2df12b106be0cb81ae80cf18a4316808b06f217b42f085b30b5e053c0cb830d0b3615141ab80730c5609d40c081af047e0a6c6018067173d0a6e02a8f09038e015436486c50e7a1d9434786d10492090c20a82591eaa027211fc5ed0bc20c346178c071f660db45d141af86ae31046168c0517a601541aa80ad05be0f3a0a7c6290c5a022c1bc862b035e08fc2eb814f05c630f4267829a80f7312c62d862d0c5601ea097c08b06ae01cc31686270c5609d432d812f04b2028c471878711ce133c20a8c3d013a071c7d5465b8012189c71f8a7316e5195e313818d001218b43158b8318be133c07c822f04e23074471825b1d562e8a2cfc3551392167c4e045a586aa27242cfc41313790d16346809c829f0154314862d01160de41ab8073035e08fc0a782e30536133c60a8355015a272420a809d0d121dd435586cf176a095c614822f18d50a6e01e86290c5a0de431385ed0bd2) (q (ReplayFast.packedGroup 6 0x5a232c64d002d10b605c80fb80a603ea20fc62709a9105e31384d6882b189c26c440f8c4e134a1e7c62709b5019e2068066879700247a343c187260f5a1bdc0431c890dce0048b9086db00245c7435780122e321a5c00917110d1e0048b8285eb00245c042e380122dfa16ec00916f90a6e0048b7a852300245bb425180122dca122c00916f108fe0048b86836f05e404341af8eea1a4c06a41a980e602dc0b18150829f0cc4138414384fe02b41aa82968283015416f8f94824f00f404340ff89ea13cc3b1834c81a70ff4238407b86f618c41b94067806e064401b806706a2189c2f485e100f6034c59b82a70b5e2cd42b080ff0de5034e03d80d3006e019c093407b806e019c4cf8bf1006e019c1a886270bd217840a082a70b5e01ea0a0c037024f06644cf8bbe80cf00dc2f685e100ce3d9a07fc599165d027637d872280f7158437988b90b2608fa033c23105b2019c01b81990012189c71f8a0680cf019c01b8199031601dc03d825f1f4a093c12a823100122de45bd8e3f16fa2dcc05c803302ca028403e81530cf6022e3b986a880f700dc0c5823100122dfc5c082830b0201ec5c94067806e0bd4004823116ed00de01b8c670116061c033408b806e318c033808b006e04bc03b814d0bda17840c7830701a618a431683750b36105404e8edb044606dc07f81b718a6302402980ad06aa3b9c74d40ff80ee063c5e68bd5035e0d540a7409d80ce17b42f0818f006e0c1c093403780ce061c033808b006e00245c68229187231cc0c78bdf05be17b42f0830d18b618b4314837918220d544ac4037828608a41178187031e03e403b80371866302c62a8c2104fa02b40e1819318ee3de41c485450a9216cc12240378c5218b41bc818f01f217b42f0830d028601dc0a680d306ae166c20a8417082606bc07f8c071806300416f83d31f9e1b2439e868f0cba02740518bb1016a00da07fc357031e03e407f8e7f028202b41aa809d1d361a1c12a8773049e3c8435a8161035103fe1a380ff04a20d5479d8e9a84a32e8c60e8c4104b600cc60d4249802e3ca436441a98352045c5db82571775050607c8c2f177a30747d981c31d7a05020d7c18f179a2f545e780ad06aa3a6c12a8257049e2f4a0a1c077029a034c0c780090c5a18a45c38b8316ee061c13f805306f229d45bd814306aa093c12a81af1d35053e76d80570f3a2f747ee8ba4828701dc0c78009170629d45bb8b7b00a60d540a18b75016a045c0c98b91088e0274343868b0ee61d9435a869d035a03ec07e82d909da166a0a1c00917022e0c31686270c5639fc5b9827504b223b40c984c91721050605a811701f5022e004808b044a089c5c24037806e005a045c067030e022a097c0091709022e0048a3100ce063c2f685e1061a022c1188067031e17b42f0830d18ce063c093cbd705ba0b7c61840f980a601545e8408b829a034c0c780090c4e2dfc5c68b7b16ee0154144807705be01ec5c984490b022e04127825f1f4a09545be8b73014200cc60d84130326268c31b8b9080f701dc02a8009143a2e3c5e1843d013a1a2c3b286c51d7e084c0e081c704a62e02033c00900ce01ec5bc822917e101ee03d80671db618b4315808b01f2049c114822304e2319c0c6862718a631ac26788e304ae307a093c0f9011601ec0338edb0012049c0978221170904be0048b830c5a189c3158b7d04e2053a093c0091c8503e60338edb00122e041148c428117019c1138009044a2e1203dc07b00ce00245c3822918c501ee314862d01160de40338edb001203e45c68c1100f600f476d862d0c56094207cc6290c5a022c1bc862b01f2049c097814107fe173c236414180ce022c314862d06f203e4093814104923b6c0db862b0782050c128c2231d59090e08280ca82873b6c77585e90bc208a4111855f0536090c316862b04ea318460b8f3b05210506314862d06f23b6c0db8eeb0c5631046288c05089202b41aa82230b9e16e43cf8140825f049c033808b0c5218b41bc80f91db618ac124822304e2050c044812e828710f42248c90825f189c09787950f2e104c3c8412f8c5a019c76d808b0c520de407c8223045217843128127028606dc77582e304a2086409785bd18d10b8e2f4862b0a7a165c121c2510b0219f20a1c6290c56174c3138c4118a2301462683550b761334530412780ce022c314862d06f203e476d81b71dd618ac7ee81430b5e16cc2da81270486092410c82290446166c138829b05c60224128c251068e301c0518b9a868f02b40508ba285c7111420a84ca8537015c6324251813a1a1c3b9867b04a2301c60e8ba302ca00cc12d807c84a33cec74c42498c4e00fc01e8f1d1eae219c437841310c5090e6208c05081e312405680570f41049e2d785b30c5218b41bc82190b36133c09385a51829050e045897a81f300243138b830b3e2dea045c067001203e40458067044e3b6c0048627172616545c0408b80ce00240a18067011616cc2a285af0b6a3f7450e8edb1dd6189c1218c4b19122f14640828500ae10fc1f4809d0d0e1a2c3b987650e4e1c4c2328f010799090e03385b30a8a3f7450e8edb1dd6089c0048b8117862e3c5c58285087a015c1c283e91e31022e03380090116050e1138b8681f3089c5c6408b80ce022c11383468117019c50e82270a9d019e07c818d01f2) (ReplayFast.packedGroup 6 0x3f20d7c0b5035e1a6a5f5c3f317d53006115853c82f705ec31a4bff8a3a18d25fec16b014201fa5fdc61706191aae01886aa97ef194435646c582d61b1235fc03101421afa5fac5ef091d2fce2628bf188ee123a5f7c27d17dd2f561f48bd497df0a0c6644beb87ea384a5f4c5871709160627d85810d452f96256846a97c7070c1054bdf82e2021a36bc4d50dad2f762c4863497b7019c1ab4bd78ed21b847344bd587ca33925e9c5290a79104614484108acf1b8416145638ace178c2b14bd19af6046c6cf4bcf9baa09646ee46bf82d61afa5e5cbcb1b2205a46924bcb82d6058c68e4bc98bf218e25e3c2df051204025e2c38508312f0e5e18ca3192a05946504bc3978632640b48cb2978705ac0b18c968d7f01fc35f80d48e47005400287229783161c29d4bbf805e01841d284d70ce10c66308831916d12ef62c586348e270e043894bbb867a0c325dcc4d707452ede08b8caa976b2ed408d811d1a8d2ed66aa81191ad92ece1098ebb02052ec6658811719512ebe08d8da4975b334c6c081191acd2ea61a08e6f06b22e962d687829747077414782369743046c08e8d4a8f2b162c1008795059d2e7e2948564800f19d438a83eb078e001c0304b9d84fa0e22327c64f02552e6e0e1828b02551a3e22f868f0e552e6601e806e972f02e40814b9380a61f622eac39b0be917462e8862f0ba92e461db804b0a812e3e1cd8422971b11dc5c5c6170be92e263248e4e970f0cac5b44b858a5214ea5c1c2b301be0b521d6c3ad076a00925c0c34106b52dfe024808c96fb37d466a83e71bf12dee6638dc507ce371a3a7c60d16d116962d2874e96f307cc16b437186e2018a5bbc25d1a5d2dd65ba8d170856344a5bac42f0862361a5b9c60d0c492da6321862496c7161c31a4b619aaa35340b28d0094f70ab406882be8d4f182c3534a7394e629ea59ac5ff166929ce5398d5702d2348a59bce670efd29ee53d8d8e965f2cbc1744b3585d22cc630e8b2f83aa1dc2554c16b02c6347a437c33110dd29ee6a7816b1a3529ce0b181651a05197e32f83c694c7075c0ec85f494bf022419c8086946302e43484a2d8f4210a2512c2891e3528760228a0784c20222502c6010c7527b637f87010dc21dac71049cf808201ba4e5c57b0aee2ac24e4c5710aea15b455447798ef21d9a4e0c5250a711d1e217842b1a091c3e3a38e248bb31c3c1e342ed887e0fac38f83cc85cb0b942ec82ec936b00a4217807e9367133c20c49af8ab608724d4c0b902a11a26344867e934702d405c8cf48d23014c348499f809e00924c9c14500dd2646297896f8c2a17d24b4c44d0a8e0f2247ecee305310406779810091db0abc19b82d091733994380486f85420df242dc0e305a121360f982ce8f4311fc20f479f8b2618ea3cec39307b11e6631f86348f2f161c2eb45a58b4a0af23cac5f10a811e4623c848e8f1f0c8416b478d8c2e12aa3c3c647054e173a3bdc32f03f60b5a3bbc6450c691dd6156834105d11dce19786348edb0cbc1684765837a0dda3b1c6330c6217323b0c647054e0df23aec7690c391d4e3a982be8eb703b424747598a5a14ac01247538bb218723a8c479081d1d360d985228e8f3e041ad474581de0b5239fc31f05ad1cf615083748e771dac30e45858a4a161239ac0550e2e3c5c7548f1b001a04aa399c38b1fc91cbe02480868e470f2438fcb0300c51c76770867a8e3700bc05483f300c51c4e01783e707921c3e58180608e1b11fc207470985be03ea382c04901110be625283fd02260be41eb4557805a018a2a8c5510aae17d2381c5330be90be617882f90df70e5c1ca85f48df301d41428ec086e33acc095414185be050475d820a86d70dc41b586348def0ff41ee46f384d20222377c4ed03551ba625281128d831b0410746dd855e0b3a368c40100dd1b3e01483f1086e01842e5cf9700fd17262e585c90c691b3604f802900bd1b261c083c68d8b06ac03f8f330d6d1b0678a83cc8d7f194433f46bb9e9606aa358c43700fd1aae0b480d489a703f472584d284d709b413586348d53127c1eb469f80460ee234ec49302051a6600f82068d2b0e2c1ef4693839e081a347cf4900c509ce2a58381079109be139863304dd1a3600f80c305a2081a345cf491edd1a267a4805e8d0f16b41ad438f87220e3c2fa468380be3ad421646818dc61b7a185c11b085906de02281b686070c0c2f3830a8cfb084478a83c8871301541c4467380aa1dda331c0550e1d198601f8e468c9f015c32744ff815613fa32ec27f1e150d2614483488cb7002471f406380a2018a02fc05100bd0196028806480c30144030415180e60542105c05504150206038808082a701cc0a9415780e6055a1e4c057079101f6038807c878f015c1e343cd80ae0f320aac07302a9083e02a820e84270154109421180aa0842081c053020503f602980fc8203014c080441980ee106203fc07100fd19663b687328caf1db437746558eda1d32266c765099919463b286948c9b1dcc5dc44658ee611922e9c7730e3916b638287028b4b1c1437445a38e8e1d122cfc7610e35165e37d875c8b2b1bec3a945818df61cfa2a7c6fb0e5d13f637d870c89d31cf43ad44db8e7a1d4226cc7590d75132e3ba84ca89af1dd438444d58eea1afa00bc661002d134e32c8016899b195400b44cb8ca2)))) (q (q (ReplayFast.packedGroup 6 0x18e25fdc1990a12065c5fd4eb79876258c27789609d03185c7404eb382160c0a071c0e305ad3abe2f983049d5b0d044af4807900e204427a8808902f205c753c4ed101d3a961a0896c9d4704443c64ea1957e115c57d4e9f8cae1dfa060c0bf018217d274ec14703093a6e0c6817e9d2f0ab44b14e95890e107a2fdc5fb16313a4e49e8457125d3a2e309856095332a1c26f8a989d1317e42fe8b1c937317e42ff89b89d071c140c24815902a137c4014e7b87160f6a2c1c5250b0539de11d89cf046939ae2b78b668ef3180c3bc4e5d89ea3972733c31f0ec1399672782ce9cc30d041ac4e5d88ea3982482c90503c2255a729c32306ed1a1e1a086871875394636d87289bab138c4c14c6f8c2617d4608c52f18212eee2988dd48ef31cc4714847509ea125431e80f517751cee2fc87788cab191c63745db9efe1cec3bf45a58b4a270229cc6551cca0b0c15e80cd0bb614e42474e4f83d207e40124e498c2a08642978e4787a21592722c3290ec11206240899095d7137c5754e439f0e117a71fc5d30cf516ee05885bb05023a623aec5ff0eb90c4e1898e3e958b13d45624b2993320d045944e4186561d3a71fc0ef05a114e61cf85389c6f13bc2788b0494a32fe473585d4900f13bc2788806917313bc52842bf9cda22e415f46a58dc21a9271ac6fb07bd38ae2c6863485db124c1764e219c5618726fec0c50225216e192885a81d703ac10282d49bbb01240c143b5876a14fa6eac2170ac93646294853e9b1f161c5e94d878b0e150a6abc08903053556021823692df14a44b74d4f83fa150a6a6c2ad0bfe0b9a6a5c3d70ac534be2fc85ff0bf626c2692c45b08ba249a691c7050305347e06e848e991f323c247493789c624f249ac935126d24b62be892c926b138c26e89349a3b0ec42624d1b89c613744c14d1783fa14fa689c0d51d5e06aa659c38d084532c62c98bc8986f30dc2114cab84421892561c4e3158532a66fe8df308623502651c615043214a42b04b5b88e617745ad4a5189e22942650c4f5179132661eb856496b739dc2474adf9332137c4c24ab781ee0cac6c04aa7956e15dc2be8aa6956f2d6c2bd8ab695ab138c26e8ad491472b7c27284e311452b7e56f84e7117d325e27288ce989713bc6254c9389c61374568484b89ca212a648c3411efd30d6068819f18692b8e64884df09ba2b8a648cb2709c62b5a647c0e50989323630a85310be92c4627a84ef162125164a28b2709c2230a4a2c4dd09ca22da49bc93709be251256cc94709ba253a523ca4709ba138c56c4adb855a39f2523cae509be2ca2522ca45148e137c52c4a4589ba138c522487f95b6137c590487d90fa137443f4c8b89ea2c2a644c04d0771321e29681eb0a79232646484e715d5321630985f499033204641c8a709c6230a640c4e709ca2b8a58ac82909662c5263fc3411c4a31143b3850d1c5239ba49cc93909c6139444f487990f231f652384e710fd21e627184e510f124e656d84e7117522a64548ae509ce2312454c4e309ca22a2421c939126e139c421493989c6139441e48459272139c4224c7b809e31e6025848e986f161c61b4c758b0e31d263bc5271d461802613cc27084d31d661b84268c03168430086388ebb0ab42ef875c98e7124c6864c7189e218e2637c2a706e9317e30a8c5e98db0784149c2931c49319e31f875f8c221d7a632c28f0ba131860f085d5855a0af21ccc3990ba9149e29385a10b05316e1568c5a98bf08642b24c5d803a021a629c2a318a530d61a08c3498b7077415e4c59824e09e262bc2a30bad31561c98422984f0e6c61346878d0e1e0a629c1f704e1309e1c68c2685270ab41494c51857e0ab44b24c4f8346067c40c4c4d854208d411b832900dd159e2b3861c8d1f1a3c44047bb83461eea625c4f115fd31260cf8c44957315dc2bc8ab88e7717e439d4c47862a0c0a622c3410e1d310e13182610465310615682c086bb0a3c1ae4c3f9f3a187261ec2a304f130ee30283410c7530e610c8562986f0e6c74941d983b2072c29e4c358cca39a2617c529185d30ce1508c22985f18342af4ab18b26168455845678ace1da2616c4f5161930ae32285228ef31de430e4aab95562ada5ebcbd71c4930a61018540940b1664502410180a60402613c1f70a8130960fb8542984707dc13c468f83421f7a17cc0ab0d1d04de09b82f88d1b02ec34646c581421b12003c0ab000d289602a8a2485db02ac176434d850a0d320a0c28902811aae05b86aa97ab0fb45ea49cb8ada272a358c0a50d612e9e3228ba68d9f02943674c21850a3e4a32ec0ad0cb9303e21e8c0e90b70cdc42d4bfd80622ff25fcc3411cdd1dee18f877a97db01cc03b8bf900ea3cdc5f64c1f8c4e057c0108429032200da023c047040d30762128423183711e41c6848e9833127c3994b578be21592208c11b08212ad675a80608e47095c0a1464f8e46193a303c6070bfa180c5b54ab38af215cc2be8b56955f2aac55a859115752aae2cc8593155d2a962b585790aee2aca4e4caab13922a9260bc409173130560e182890415304e23c841e982314c40124c0f870610ac20c43a580760fbc29b83a48f2b0cd43ca4c0d86722f763228bdc8393072410e4c0b84fe02c42de8e409813107c214466d8cda18e2362c0310d8905b60b681aa980f02b43484c058926) (ReplayFast.packedGroup 6 0x298c1254f9f9fda0a5a7cec3f91f413e6e01480609f3317fc2fe89769f2f006401083b890a7008c01082b9071d1ce642984df10a103ee39c80fa9f2b13f43424f938b1614ea3dcc8bd0f72069c4414f8f831205fa72cc03f1cb12316089801900dd1cd61c983de801f1cd41e4800f002a0e223f4c8c514da1fa40d0888a918b3e3c462819f10453e3e0d381a30f813e36029805505d5053e2c4814e9f1702ec0894f8981d20b5a722c1bb06663912740cb8f1da23a027c0c1dd05253df621e84609ef7013c1034f798c5e2e127bbc5e70be21894317853c81af0c9406b4f75868238827b4c32f1cce0c7c7b44f7186220abc30a8f6d84323afa5c7c52f07aa159206bc58703f6321c71e853d05a60e4402680d700491cde2f78b8f082913ee27d81531d9e1cda189c2af06253dae3b08f69831619527b3c4f906893d8e0da8f61869e01ea7afc32f1ebd3d6610c82348cd70a9c3238d8f0cd539e67ac8374861f0c3c73c4f5f861e1b727adc331054a191c1bc4f57809e3bea2eac6050ba93d562678d94966f181459b8e6e92e701444b94f1d805602dc0b180a702a63c740304f5388560e927a8c445070a0f1a1b4c0b702a50d861b483610c693d2e2048f478a2a11aa7a2c087003a10a27a1c2a1046d3cfe3018b371efd3cf679e830c99a7077411b4baf9b022ebc6694f3d867a1cea79dc2ad18e93cd62498dcc9e630ab459882ea9e5f162432382a50b9d3cb604382789e530ec45e04f279e1217c41864bf58b162fd42a04f258b0e3c4e1d88b849e23298c12942498386092460a4c33866230ca003c43f000d3c3608b8ef681c70cdc0714e67865e399a075c33701d53b362c58c249d8b162c7664bc780aa2f1a53ec05314f917661f8802f00c1000e08d800707d6392c20d801300061762518c07314613ade15181f304793a7601f806e909b0cd44264e7d8a76321c1d64d4b866a18d268bc5870a7931d60688e7c964f0adc15a85291c920eb468b8ed092df0124026817c8263161c098833703f614f42f88744921318c42eb470d860e088418641d984563c92098c58702620ce40ec8c528c73185410c8c9882b314ac1d7853a8263161c64381310b8a1c345f483af0c7219142eb8089091a147c0be8159004918e63868be9075e17142c38c871e0e1c345938c370b1e2fa424684890b0e04c478683af0b8a321c48485291aae064401b8025018e17d44b785f70c722b8a593c1310c0d1c36098870d0b0e3b12484c6311dcd1c360988b108b8b161c0b9c3b71a9d04c62c38b2717a608ac10f822d03ba2fa438283af0a520a9c147848d026212f42568c990c2a3c9a098cb2717d2123424485c50b0e2f4c115821f045a07ac38283b7075e14a43868c99098a179c48481730262032c012490982fa063c0a5470d854e2c9c5f4848d0b0e2f4c115821f045a07ac0ee8705076e0ebc294828f0966184c7458f070aca163c63a84a51a96062c7928ae3148e1c344844d4b82fa3c4c0c883028b8b161c5938bd3045a08ac097821f17d20ebc29486350b8a352a593c24f1d3a2c9c29681eb042a0ad40ed4b278b0e3a74593848d0b0e3a745938f110e0a0edc1d7802503663ada593c5430a76087c1158b269e233ca42468f109e5708941864f298b6611ac3b14f258606087c29e8f238be2178c1834f11876e3c8a74ec5871d3a07f40f58f251d3a08b41158f1103fa0774153828f091a022425e8f2783663c4a788ce9d03d607f42c38f111e4b14ec2f7852b091e03740124f119d3a07f424680890b663c42791c0891f22355a74ec2a70b0e150c29e83b70a5a087479184bd1d393c8e1968f1f80de08e274ec5870a7a14b410e85430e0a3a743188cba9d3b039474e818506f608e278ececf0ce13c4e0be818f1e253c662ac85f49e2b0ccc0de81849e270a7c3ed87dd1ce61dc448485ad1cc21f2a788c46b0ec63c3e7c881829e1b191c7734f0b881e064c20a4f098c2a1592760c3b71d813b3629681ef0a792c9e2f885e31d7d2c462358ecc960f2c445838b269e0f3bb40124cbb88d616cc2e64bb7831605f2303c46b0ba117ee30385fa976b094c13b45018a021e8214fcbb519762edc6524251868e0a7c1284f03884a00da780c3af08f6123a77fceff1402137c4f34eff89ba138c4f24dd189c627c26d7c63103092dde6e88b771b5d3bf66f08df30c6e37d25c5c6310b9d2566313895891ab0d0446a49599da22e2a484c9090526256274ac15d1d292e2e23f8b8a9a973a2c6a5429f849e0a7c12c82f48d6300d43584ef58302061477a80bd0322013401b8efb871a009277cc4270a560e342a04ef7816a03f277ac0230322017602e80368ccb199415e47758c0a1dd2779c49314613bb6243815d0d03108c20a45d58baa1a043ba4eeb82b6107a773c46b0bad2cbe2fc8b2f1ce518e630e87671c52291c31c8a449dcb185476885f49d4b3a944e6470d8bf21874336876709d638a438686389dc700ac0304edf87163b4a76cc309018a17d276ac3e907ea333a06dc53d0be214ac29682d501b60092769c2b105660092760c337075e3b02768c2b5056e0092766c5b30ba13b16322866a9c4317e4710466d8bf219b2760c0ef17052c1e2788b069d7f3d9c1824ebd83163ae60c8817e949f293c2718a6c97072e0c16a82b1004907660ec82529d6f05640be46399d6e)) (q (ReplayFast.packedGroup 6 0x142c2878d0b05321c8c32e8cfd0b6a387c71684710a8a341c1f0844b09690a6636c8f4900c60a5e1f0846a82871c5c0a180ad01520a1e67b87151929050e68082290442325467c85970cee3bbc2798d03050e33cc0c48cf70e46050c67e82551c5d0a1e680822909e6340c13f8c950b2e19dc777841b1a1a3d240288299044233e42d4808b1dc20a1c47f8d0f19ee061c19f89a3052e301412b8d071c5a33f2279c5a91dc20a640ca81910b6e33cc4d18d07050e03f46878bb3135d0cfe0c4818703160c2c6798cf51346340c19f80fd00e6055c2798f1a8b6f06540c8819919e6268c6028d0c8b5319bc27485978e2e0a64054871b1ede0b8468283ed19f2341c0e4855b0e66343c252828719e50a668028298885b017c03280ab07e60fb46858d051c76341a14cccf905321c5a185c189030e33cc2168cf485330a6464a802d05b202a402f866f1dc20c2c68082f719e61a0c47f900d19e90c2e0c58195032233dc1858cf289b70fd40558449888225ca20dc199031a23fc67b40d38892034a16dc73303a33ffc1eb40d383a233ec145854905b633cc08d8cf7030e06340c58cf51346343468180730c6e0b7c10886630d8e1b2c0558e4b0b2e342c34e85a90a3e341c2da80d285b70a2c0c48cf7014e0b6c7fe41d180a2016414381d1083633cc681818f031233d467b8073014e193468086d50b6d1126226844f088611246838d0d1a1634241fe8fcc85b70f841f683f31a0e0b6c682428789b6062c67b8287023613a614c8c9489b70a6464a84db00e633d40c38cf7023623fa26dcc951a060a3426d811b1a0233dc1128221031a33fc67c8d0d015216e4016844f0c6e2e4c4b984e907da0fcc1fa85a91a0e341468585451c75136e64a8d03051a23fc67b8187031a33d4686844f0ca600b467c821f09b602a467f4653831a3434227828d00a6194c05487178e2e33fa143c29903323434227819119ea01cc64a80a703a20a1a47fc71711fd0c2e1858cf491ff33fc64a8d0306aa09fc053900519f23e7c12a90068e2f089468045b7844a33fc1aa88fe89b701cc38b8fe28837062c0ca8191033233dc6798cf51a1a029c08d8073050f3bcc5f18d0683a332540488287051a0a0467e8d0319fe07440c581950322066467b8cf319ea268c686811b043e33e4016805f0d0619bc33b82d91dc2136c10e841b180a08942a284911a0e052c2aa87331a0a14fc7f783f30fde15fc1fe85b71a152f8e0398a311fc6124401787331a092ece5f1855b17652f8e248802307be2ece6398d068e2f00b480c471584260a661148d00842733ec14c82131a0d0a6614c818919e51b5e2de8f7c853333ec2a5837b1a0a0f941c0818d1a1a112c1e487171d521c54725829905be062c6814299841e004434e41c7838e0a0c6828cf91fde00ec12b82990dae07924c9c3831ea5084e0c58d0303120a240c38cf319ea0b7c10986a11d522f8c80b4213972e12442008993003a0f5a006c05305be003478d8f411e9e0044109400d801600345d9501b84263aec5cb50199a02088467c5017a01633e280ac075050a3c6a4cfc38f133d31ce0cc8c72a02702ac031501199fe08c61188d008533095c14c500f826a0832806c18719ed40260a48d009ffb15248048ffca01708bc6805009800200341b8500784ae38bc67e500584423402568c4e115a13f4623b8fd09fbb16241518fdc9a3302240be4b619a322d824e3c9c506822592475c9c70682259a24dc4a3093617d246ac8dd11aa23aa3d0c7a11cbd400e0e4823c9d4b3a9451b500197a233327ffc395091d35a67ff8d690862342a7ffc437085634224b4c38112d13df62158f7c9ffb0a2c35e46ef9c961abc26c80fd0dde054a7c3cf8708c13fee00983c69ff30d044b14ff78682256a7fac29f12eb1fac27187ec909f25d4273884e82a302e433d808b02a1321623b8c849fe7086411d4ff183f62f4a7acc1fb1b1d30ce2c58c329aa314a425686389a7735445fc4b0380522c0c7ac4d218bce17c42af4cc59b3a046c6bc4c9f8232357a5f5c3ed17d519ae2c3866a979f2f3c69d4c9d829201ba5e5cbcb1a41326e64e8cc51936095c64f4cc584b2096c6624b578bce2d5a7f7ccf90a6e34127f6c1650355332625f83b899871854661473d86621cf2661c2190aca17c41824c9d993a330c12e8cc898af18c43198c569fd7008c01082b89fd316243cc4fe79fca280427288669fcb138426e886890fb21f427284e114b13f8648689f1052625727efc4e309ce21a2614c58b076e30a27eec33503e609c27edc2611e413f665818f509fab2c0c03245d98156176240bc341166d201e403881710453f4e30a830c9fa312ac25783d89f9f10041eb4fcd893e0f027e5c193081d1a7e00d869e9f931fec27387b49f8f161c2e64fc5846a08dc036832c9f8712e41dc4f9f9f3e0b827ddc6270c692f262778bc89a2702d46894d8d80ba0e3401b4d199f76363468c46dd86221b727dfc17d1f7b297c0bf4fbb82d634627dcc28904213abe2f28eae8cfb152c144867c9f6f184c5dd8b8f00493ece4e8841313a93d6604f80628cb30c547ac42e98cae19641748d598bba125a6a8cba5170134866838d5902ca354268ccd2102c634626c6c1691b193ec600f80f29f5f02e407e4fad8172054a7d5c33303013ea635b8ecf03513e9e26384209f4b) (q (ReplayFast.packedGroup 6 0x2eda07dc5c70551034e197830e812b127425381d280cb27244e58aa51579005601783f12025003e1408f1a801b1344214400b9c9619d403240058aaa15742fa40038aa63c62000c14319f6001468580150002003c64a871519ee003468681970332064c6798d0319ea268c14482df00e6000c53e84530015000e0068d0d001e325400083e10006341c08a806f003a1aa2006c00f192a00041f080051a16003408a806f00860fbc682400d800a342c0078c950e2a33dc2878441002a050c67d8055001a33cc0ca818f1a0633d41448073068a136404a81ac801b00146858441001e325400083e1002a000c683814319f6034c0c88d0305120b7c006854507ba1e742488d0900ee0402069c00f192a050c67d80d304fa4042069ccf5000a342c220800f192a00041f080150006341c518849107ae340400e8c9c801f000400283f51a1500060028d0b002a00042208d0d001e084464a400f800a342c000843d1a12110468680031a0e10047e6400b812a03ea000c001192a40240008c950006341c20080051a1604ac67b81411a060664686850f002a003c005814319f6273c0378cf9003a010c0e183d71a0a0e2408480d2828300146858015001e000464a800b025633dc0018d07028633ec02a8289068a13640068cf3032e34342878095035a045420084a507ae0074037409586aa4042006c14319f60014685801500160a2422a400b800a342c00a80031a0e050c67d807700e602546848cf50726063c0c88cf31a0600342488fce800304ac67b80051a1600540a18cfb028201cc000800b19ea063c0c88cf31a06046c55a8708828304ac67b80051a160054007814319f6084435e8d0d0512340c0ca8191067e33cc67a89a31ede19d40b386ee825700146858015001e050c67d8213030e062c64a8cf51a0601cc14486bc802b02ac0578286801f15140018d07001e325420080148213000c6838393028633ec1448d030322066451640d3800a342c0a18cfb00aa34246b4838308be1cac393870b0c9a3d4c141827d082233e200ac0031a0e0014685814319f60f641ee879d003a0e2c1ca84911a1201bc03b8747022a04246798bc71a0606440cc8cf5079e34342678a7e801f15140a18cfb05ee16cc6874003828633ec0018cf3032a340c14480051a16062467b80af001e32541f5843f0a96193a007c14319f601540028d0b000633cc0c48cf7015e10fc0c78cf500e6065468182891e363d3c78b8015026a003c03782d900862314682849101370f8c3644015800a342c21f800319e6063c67a8073028633ec02a818919ee02bc0ca8d0305123c6c78b809a80070014685843f028633ec02a801519ee02bc00184931a1a06640c98d0319ea268c14482df00e63c6c53e8f171e9e045408d8c95001e026e1f0840704e63412007c14319f6273c0074003800a342c00a8cf7015e10fc0a18cfb00aa034c681819119ea01cc09580031e363c5c1f483cc8007050c67d827d19fe0014685801519ee10fc0578003013504ae0a1854b19f5034e0028d0b002a33dc21f80af028633ec144854b001900560028d0b087e050c67d8213030e06340c58c9519ea343468180ab09260d22002c01519fe001404dc231192900560028c9508120052049c2df182900562368005192a1c5467b80ad028633ec13e80550b6a402c67c80150386024c106806f1fde361c00e87a70fde034c36c86d51e9e1934095809b0a8a38e468340d399ee02b40a18cfb04fa197414e8d03033e06440be88928127050c0028c9520160a3c0a48234802b16d41478005192a050c11a80931fde0052049c149041900560a18cfb19f2070c1478235000a325438a8cf7015a09f468281c700760f9467e8d07029201bc00d801d1c72151409586c309aa079412a824a801f305467c4005828633ec00780a719ee06240c3818b19e633d468182df002a0c2c0a086a11c9600147548675085a15147dc4015828633ec049800f014e33dc0c48cf3031a34340c58d03002a341c0548cff01a6343c1fe851f026f171c238401585be152c1f684930cfa0054360400f8126050c67d81371a0e152c1f6800f0512340c19f85b71d6a3dba09bc14319f6024c5ca82991a1201dc1fe82e1067e340c5128f4f041633cc25283d7004204dc680420b85120b7c331820b0a8a004420e83dc867f062c0ca8cf7023633ca170c2991a1201dc0a18cfb04223434049833f1f6a0b8402f8d0519f2001471d854507122e74141841199fe097c67e433f80ee050c67d866f1e92022c5128d03032a06446798cf51346133c0ab42f785163ff2049c093042234342258d07088e342414cc3fd17ca0f02108c14319f6065c0cc818d19e60a64681409b8136050c67d854b089608446868197033233cc16f8d028533104467b414382860a6467b8715030e06340c58c9519ea343468180d300e6343c6808225044233fc67c80a904fe00b417b8d0b067e25cc22584471a0e34242ad83fd0f390cfe1f983ed1a0a341c2ad8e3a85ef0fd4224429989d2050c08d80d3014e33cc6878d01032a063c0cb8221044a340c67a8d0d19f233fc13f8073005a0a6417b8d0b067e341c1f6844b12e50cfe2ad83fd094a0f7217bc05107ea110460542998286046c6798d0105ee088467c802d031e33d4039822519fe0654681827f032e34340698d0f014e) (ReplayFast.packedGroup 6 0x138c4934c77847231ce021806e98e3063c7c74c65987a2782476c0ef11d931567f5855a882317bc2084c5386f62e640c24c47973209a411b474d88da1d3260ac31f065e0a840f98c14987b27642bb89de982b229411e813906f92e461db8b91091d2f8e30984c480fb00cc12d81c500fa3e146104bc78bce18925e2c38107452f06323879685ab2e9c16a41c781de071a5dbc43f078d2ece2638428838f071c5d3c5f3091d2e762c58e32972b07cc0e34b9381de0cdc5b7c48f0be60b421c4c5891a950c860268ddc836b12f41c48329114a07e419081b516de2e3e43a857712712dbe19484c3097a0e240fc88a516dd06d6194832f036a1d825bcc9d10af627a25b8cb7113a22dd622d89de96e3115c22e89ee96df0c84640466389c62742190c32f01d20c846ab81bb030a06960c786628153069461f80a902492db62068c76819303246ab4b6b96d605a40b28d5a96d700040b18d2696bb0dc47554ab9946615e44f04aa7954e2d7455c8b6c96cf2d9c69f80b11a652d9e05180a51bbd2d9609a88c496bf095c6944b539a8a38642188e12932f17f44cb4b3b8b122e9a570ce23091d1bd638884d7074d0d361a686f51d9e0552243c6270bea12162438485004929f62f78a7c8abb2dd42ae8d15086e362a45fcc9f1995229619a8b7890eb22fc45284e515c11b5e05883ef0dad217e42f88749673322c5a04b2f89de13b454a4a839d16184c0e948939506139c449405f8056029c08e805e8da306246d145998b321b42476c31111d92c062f9847b08fa393c0e34acf8bce17c42b04ab5867e3072559c33910e522de26f88b68cbb19741ad4a7f85460ce431981f714fe3092552cff713c52a76531826e952f138c450492590c203443e947e5910e249406887e4951f07dc1518d8714ff3b1439786a894db043c0654a3d947a15ec52d48cb83ce07d40124753913a15ec46546ff86b61bfc38086e10ed61d4a512c4ad1449222e44584e514d929f60658c10946328542b88a10944b0ce45124a2d89623202512cfdf13ce1394431430f861e20c245fc4e309ce230240ec289050a36fa38bc71714ce22fc0cf881c8f7b207c3f281a30f79271e4e38a229397179c2f685f31e21265e2ff85f9132d27265838b3a868b11741a240e796420e8456740d981b2039c01249b38c0631c24d1c445178913a632384e8813710fc04d43498c260d22084c13f021109467658250825304a472c4969813e3e6a0a7c2a5029d255e3098b8e86d3058c1b44317862e3d8a2fdc61b0bf523fe204842c91fb17a42f0855f0c5618a41fe85cc81b70cdc06d48d188fe3c2a3f7c2b71db116ee2c48bb48887110c2dd47e38c5a3bd2346c0190d1917ee2fc85fa8fbb162c62947d1856a32323e5c38b1ffd1eee5478a9d09e22a5a2c0c5811ded1e9e801823a87f30fe4235479d809639c23c7c0a11fd91dce0da807a8ecb111c215850f181e394427f4747867209321b3c049071a0ee21afc35f06ce18d2280c3fd1cbe0e4c1eb850108d51d1605188fd00f91c9e1f289688e4703b406e8c108e370e2c76b47178e2e06840d388848e2f1eec3f1471598aa1d42384c5891c651bbe3068bd304422e7a375c3391fd11b6610c8c468dab18342948bd3195632622ccc59916ce16845b645998b2616645b246d196d62dc42c88b6e8d97331466546c39b4e360c08d8cd48d83141c77546bd8a62094a354c25304dd1a966c785b28d430cc47b5469d8c921dca341cfeb0df519f6104828f046919de6cd8d710236331a189c3370625198e755814a8cbb1bac1734653806a0e8c7ca807e8c9f10343a8416782ce15822aac3ef0aa919362bc8577158118e608e8f1c875b17c415b82b5075a2f022dbc33f0a66398c00d80f28b53190c1978e528b2f3f2c0af455d96ea361203cc07904b22dda2adc6fb07ad155621b8537150513de4eb81a7137513ce22389b289d30cc42c48fba84030cd41008b82896b034408f86a51cd1115637d83da88932c1c5a9406580ca2acc224857b0aea2d52224cab308922d7a229c5031dd5112629a8ab31cd510b609f8e9c81c70c94071441d8eb214fa20dc58903ea30f2208c47708f618e21e7ce7d190e1d641d68d4e879b191c2c482a50bad0ed629f85430be218cc16a4389865e1e3a1bac52907690dc619c817e86ab19a43b743498a5e0f542af434588b22b3a19fc021003a03ca187c8d101a2255a185c62f0c660dd217bcd7f1aca046466842e189da2c72160cb0109e22c8a14ecb251c6e2ce214cc82109c6200a143c33303090a0e2f285f3060d09ce32483330ec901c6038827b04b23a62125c58b0a8100b6309802d13ed071e19b8744805b071c50c86130c1a17dc2f2854504961f5407b8e270ed21dbc3708669005a09cc509402d891e323c06680ef07c2047c090890f014e0ab479882c1165e0a240e1802d06e109ce12587d51432071c2fb8e270ece1cc472e8a010ed21d2c309860d073e347450789c10af607744eb857707560ecc50a84071e0e178c2f3821703b613dc11b424b8c1a13044eb857b141e04c42be8a14846302b474c42139ce60d043b88e210b5a163c632835884230cf4710420b8806123a0e3c61512c5059e2f885e3060905262c581f717a5003e056800e828735ac0b28d1082831f2c3ee83410fa104ae1998378821300fc36841018322)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd5607a8753093203440cf86ff067a17f47138355023d0c5e06982110b1e0c5c33684eb16f2104477584df140615ec4ea431781a6288c2bd89e28423086430a8e87159e156c2b1406d8c9a02a425e806c82cf0a8c59d40d38c9a02a425c806c81530c5415386a10cb23fcc05489cf054e0c5a054c041062a086430a8e4901a627b4103406d8c3602a426280a900da086418d894d024a08440b3892b0af62522108c9290af62502092c9330af6254a054c06d042202a47b8893e815301b40548211024a3dc442141259ee225240928560842301b4054849504223dc4272883e84231584402858f042112562ab80a980da02a47b8894e815301b40548f71109502a672486151ee21d6c26e89470c4e11e43e887230be901b610c806d015203842bf84950b0729542bd8a3a8aff29942bd8a3e815301b4054857f14aa294c52b8e7309ca1da443d87550ac2163c336858309d6193c45c457f815201b42ab8a6514ce39cc3b487670eaa31f472482190c2a15843ad858f0ef219b42c18a5909d6193a2abc219092902a6527806d80da186c05484c4892b39cc3b387311c5217e42ed89b309e20cf424a4499962e15ec54a4123968215ec55140f5905615ec3fa40a980da19340918e730ee216b4054833d1c420d642c7828f18720ff42e840a99ce61dbc33485f904321f0405480f51156202408fc0d118ea067c08f82ab19e503d62728864815339cc3b786690ece1cc471485f907c219342a285b50ed602a47e480f5024b163c09240f58bf238a4398876b0432185461c8acf07763f4c3bc80f5031e126424b84eb0bba304c63a88b0824b39cc3b38e290ed21d543368ca109d6284c500864f0b0502a62bf8819117616540cf80d10cf2159c09280a90aad1f063e089f7100b086473987671c5239242b0875b0b1e3f4c3368bc9031e13ac60989f48f83086430a8e730ece1cc471485f91c921dac2b0875b0b1e3f4c3bc866d031e13ac6098a008ed708644d984f1092b163c61c8acf07763f4c07a8498824701b4091833d092a1fa437f835b0e021dac713880f01a222ba24ac33d092a1f045898b4d1c4e15843b4858f0eaa160c0cc840d0ea2291a3e0c7c1101e069c37f80cd09ba1f4458447c19c4e1dc42d68e6d09c6201224acb4111de20aa091ce4900da086424a805900d63b447e980f511161fa44f08e270ede19a4091882309ca1f0224ac06d11161fa424a89e1962613944574495843217f47138c3f0ed21d9c14786e10e6208dc0ee82bd0bba0aac7e980f5031e12542758c131fcd222e72482190eb601744458b1309c62b32445c6150bfa389c3b3873108e617d439187d1148d041e2038ae080db278403681070af63272083ca8714c90386521857b14e101b6083833d06360864724806d01c2222c63e85db09ca21ea447c4e5111d2786083833d0636185410c89e1027e04d4034830916ae1f2c76849ed856a0c161a78304820f0c6c10c81070605253618d82190c2a25324f0c2191fe608e414781dd13d9038630a818b020e0c240a580e11da1193632689e10af630f2326c4af0c99253615781070611193632689e10af63192326c9e10ada15dc3268cfb1685193630d894d098a27842bb857b129a2a7c30d82191526193418d8166929b27842bb8a1509ca25323adc5f31da20ecc3ad494d929a27842bb887113c215dc2b0858f1469158610c8615187215842f7872307f6123a51ac66d142a13c44fd494d93c215dc51a4937926e2532682c4e31591340e06f8024916716bc2b1489f9166137c44f4c658c3612e463244738c2a11cc2f785f31e120c341dd80f5092d278650f857d13b212e44f08a0e9a03086c78447d18c4e11e43e8848f07660eac7834cff98ee123a67ec407091d059e30a84f10cda1cec2c7833d02cd33ee30d84e31cad33ce07a8fd293db27b41ac4a8789c629224f0c61b09c63952477c1a706b61c043b58e27095e2c5a069c2af01a623bc05d830891df393c7af4897950e139c44b4835906a139c47749dd822e344a4ddc9e1130313dc679497788463c2a46fc9bb10c231243e9473f9d1e3eaa27bc4f718ca25dc4f189d913ae1cfc46f84e909ba275239fc33313ba39cc3b4874b01de13744ea8479091e0e7c39f89c092ef13dc632897713c633f473987670dc612f439d84eb095a1f4c4e889d30d4e137c15689d5121625e63a880ef183925de27b8c65130233ec19e873b095a25dc27a845312f133f619e8cfb854e2ab267cc7bb09de13d454844f7954a256c4f189bb19f2275c2ed89d309661f4c27b870e99f3274426f845313a933de07b8f3e951b03dc27a8b3688a711e42294925897a249244ec89d09ce2a32556c649037a04aa39fc1dd0e7d1936556864d157d2a9655289ba956b2ad42114cf59f2e2b82637c3290d412a2627287ec95032a2444c41b581d206d2446c97f1c4e25da16ac47718dd07fe0ff84e709ca2a020ffc89109c622320f6c335091e0b5423e847b03fe07b40124cf390c2139c4e84a8989ce2a22176cd79199637a46f38d5f1bc600ac1764a399516139c44d487790ee139c51c4cc5998a33cc217842b1a7133ce6f784371a79331669f8dfb086237c2655c27b1b7d327e0c8812a95372a2c26f8a9a8cc7198c4eb4c9d9472138c51f48df92b6237c636890a992b3b441844c8d9516138c5504c8b9256) (ReplayFast.packedGroup 6 0x12f403489650bfe18743b885ad0ece1b8c4e28a2300d2186c196857b068239841478e770412353448840a98b9a03d42bd8069138e02a44b289c50dfe283a054c0a90af6186c259864f144627147ba858f1602038c42d83ad03f23b7c69040a980d20d442bd89c712ca17fc511861d0ece38a45078f7f0152271437fc70f034e1f5a2e6c0f50dba12f42bd85cd10d61bfc27387fd18922bb237fc4e714911b762bd89388d8311e455a841481eb3da42bd89110d8203d436e82a70bfe18743b386e3155a0cf46a6820905262b6c0ee80cd046e3aac78a46dd8af616562ca8a0e8d8315ec327c06912c903d62bd85cd01ea193c42246598bfe3cec27387fc8c9f17fc4358f3b09ce12f43fe45cd8af601a442b84e7130d169e1a08e61174a1e7a227c5cf043e17347ce856284630d047ba873b0b4e38943b885ad1eea113c62282311cc11806034861b130215f450f40a98af604542a280691ce61da43b386e10dc6193c30089c71c42259405482931a9a0ab46288b9b166a1b1c7258ef68c030ca4300464f8afa15ec50f4601854e1dca2fec223045e0c222fdc91f09c62472293ca270aea277a1e7cc59046d0ed653f87dc848714a45cf838b193103664a584e31275032e06585711259032e497857512a901b60fd80ca80d301a403683b5079e090c06c84b90bf618743b38e290ae2149c2fe84e3146117f65778af515ba13c46584527958e138c25c8b0c8a1b143427184e7097222f2286c8a109ca12e456e4243876a15f42b8824313b5132627387fe879f0ed42be857100d201b406c84af13b50ed603483cf0a1a0ed474484c915f6138c25c8b50899318742648af709c612e45a444c98ed21d9c71487550a4e180420684c909d61d44504450d895e0f3e1da857500d2277a1dac0690486289a1d6c4bd191d090e03480d900d907660fd86dc821b07f40f5802481b316bc65140cb8a7e0ed4295852d01c101a603484b900da161c0b980cb0c3604c404382a314fe308a065c06d00d2186c09885870bfa0eb40ac82430b8a321c7118d51004a3b4432280d9021a16cc06585cf0322076206cc6450846036474e85b30b9e0cec10f8bdb0eed0eb62c382430a7a17a419d8776862f249c273883a84870d3c2864105862e00da034c06d0b0e01a464383cf00320ec47118d1f00d201b42c383b11c7a0f3c00c8c871c460eb40828243091d0eb6034806d075a161c1e78f25076200646438e231e52178c6c3870d095e17ec0ee8e3d0322032c06685671085193676d82368bfb321c18882af03f614f4169852b01c115863dc819f0346206a034c06d0c3604c40ff806900da186c09885578aea155c2b04243817603cc02582428bbb0b2c13a42438a8614f410dc3b70eb1083e1538bc080d3186c03681310b0e2fa46c78069098a013c294861502b23264768821b041e009471180d9183e090a034c06d17d2363c02785290b0e01a40ac847712b210a477286291dce01bc10c8bda8b07211c273893a8aa3139c525406d8b0612e40368551143615d44ec45db918e139c57345518b0601b425c85508b9322542738a848b07160c50785830b2b138c4f445618ac222f22c1c56d00da2844036856d09c627aa2bfc4e3158d15862738adc8aaf139454b45518af615b44ed450d862a0a9c0dc807a8a0f11dc255450596722c82254c189060512660d8833302b61cfa23fc47f0d8112562148023049911ce0d883768823191c19981b10256171c47e85c887a711e478543559e5e163c710833d03723d6a18dc62708f217d218bcbdb04a109de3198908842317bc391820a841f388c77241238c662e2a08fca2504ed042e4bd800281eb24e42bd81fe81c303c468140d39afe046c668406d8c2a193410c806d12ae034c18a82a7046a3fcc0208ed10609034e0858f710152034c07a810b01c201b430a82190afe047c5678563041e1294186833d0e7613bc38a8a3c823f042c2bf806d1ce61d9c714858f0cda2f2427583171479034e06980f5895a01b2069c64d00da01a408582bb0c2a08642da80d31d162b3c2b185ef0a6203d473987710b5a1294186833d0e7638841ad8359089e0a3c0568281024639b40cf82110af622443d287a3023d084614785310bde16d43d687ab1176047e74c872304aa123c7bd811e8247084409187ec842339cc3b885ad06b6143439d420f89d612a479e41238af6206207ac10b024601b403480f5034e086406985631d1617bc5678615094a0c3419e86ff019a03442478753031606444b78a7c823f1744106823681a701b410c858f01a6388419e811f02223f4a08fc58f0cda13ac08f8efe81a701b410c820f01a6086424f8b56841f151410c806d12ae042c091806901ea069c10782110635083e24882d900ba04440c58191179a300c5f383d3172e3aec107431b88ee154475143178432255c21187508423047c523414b809e355208fc2190e2a2d5a085c4af00d9034e282850717f501a610c861502160c6c7408eb300d208e40c5804b029501b603680d31ee202a6485857b122101b632680a901a601b40708219023e084473987670e6238a42c185f90c2a3884650833d147a11cc207841f0782063c793411f89d60844336406d81a60864036831706aa047c108c58f0421047e710833d1ce61dbc33485f90822047c435857b10c110463eb857b0fa5)) (q (ReplayFast.packedGroup 6 0x5240fb8c250fba132470f83cd080a08da264cfc51c3e09c220dc3390106106a1d6c2a30b120cd41d68fdc879f3b747e243ad9c3e07cc1e742e5875a3882160cedd046d08c615185891d91084e13a81e704a5076e00d81e71e59053e19885890bba053a0b9c8eb1455032e05482310196161c79483b102e617bc68f875881eb0b042778c2c8197032c27b80a9097208c406580a901ea0eb42648e731c421d9c2c78e290dc6076c17289c50426286a0edc33701de076c580820b091e17441d983ab04562e0a07ac231019602a407a85270b2a0b962b682e511c2138c48042e598da244a07ac06901ea0b92293c31f03b513de511856d1455132603489650ada259a172c06905c90eb603489c70ada23aa118c23106ab12e4054431780d226b42b689b085cb269c2b689a4846302a40348231076201b46c381dd075a035a118c0cb12723f7c2b68add09ca2282109c341187616842a48d4d1229072615387a681c7072411d40cb815212e406580a901c603bc19b8b01091e0ecc1d58b831c9e3bb477f41db81de0cdc5c982d101d70ecc1d58ed281c702a479285b501c603ac034859503b6084c2fd8c7f121d084e73987670dc617e41568c6d1f1a239c3c4823111b9076e4b180f589c62572075ca1909c627ca071c0cb09323bfa06dc1990955032e05484b91152032c054887900d2035c2608c7f01b61ed41a085f9095e18741098f7511561d9c1fe858f01ee1b8c0ed856281b731fc2738c490ff5035e07180d681973da40548f250152032c25c884281af214427188548197032c054806901ae036c25c893881b702a425c8c6d11c2138c41c40d790a2138c25c8854819702a427388e1019612e463689388197139c27280a900d212e44c240a98152035c065861b00ca036c0fd860681b7035c18b80a901ae032c30d806503f6181c17240d781ae03ac06580690c36036c27b40d7819603ac07a81fb1a2e17c474280d706aa237c44e435580d203ac42740f581d602a42e4856d112503ae06582e501ea036e2c381fb01b6345c2f880ea85cb15d405489eb09ce21b2065c0a901960d54172431781520c5c54084e70ae22a121aac4c90c3604c406583548993032c26484e710c113264e880cb8152186c2bd85750992032c4a881310aea160a264c4c90afa02a429344c98992186c09880f48aaf137c2718b228993132454785a6899302a42d385570b9a15d405484c9114219142c3829309be077445a866b06763eea264c4bd015217fc79d84c88b9b15d4034885909ce26222abc0a90aad169e054857b0aea176a213c5dd04e10c5e44a857111310b96293857113b503d62ba857b143602a605481490c0102a605480690c3626ec17280f503f60c5a07ac06901ea186c2d380a9097a0cb455283510b9a11ec23c8a99084e3ecc6f245cd8b9a02a4034861b01ea169c25e890b154a0cb42ff8bd705261d5406681dd041233fa2e6c5a7015203d430d80690b9a235c4be8971052a12b444687710b5a2a941ac45a78152198a0f8c1f11c450b9607a80a900d2173432c84ad1f320b9441a8877112e2a0414a85a7113903d605480690c3626ec2e780f4862f3b046c840f581ea02a403483170e46186c4dd873b121503d605480690c36173418b872306661ce407a84c48e73186c4dd8c8b08ee17fc2948adb052603340ee848f17a6348c3158c85018e0ae42d78a828e4702a4034895a81eb0ca407a4317815201a430d89bb0b9e02a418b80a905ca19642ff892515b50b9605482e48b9b18046c781fb0c02173430d86010262196605481fe86ab01a41aa460180d202a41aac61b13010b96034884e815302a40a4865883b7082417240a980d218042be80a90af6287c0ed861b06aa12f419689b912d612b44fd89170c3a1d9c37182ad052607746c88c7704120bac17380f70281076e29481fb00da2f4c1db83af0c662e0c76980e1042e093c0ed4601815215ec30085cf01520d54391857b0afa18043a987388eab2cc46a64753922e1cee0de833317ae0a4c06681dd030a1c146c847398afa02a4034896a8e4719642e780a90afa0d5403484bd0e721c8c43885ff09ce3cec40047399316139c42e4723927a139c4244659815215ec30046079d8201b22e7c06d0ef63a141c4c3af056203821aac0a90afa285427189ee834b138c4c5412583f63e2207ac33301ca06ec0c281a502fd02a60548149015203d432285890af601a430d835506a2271c15185cf0b1e0e2430384bd139e0cb4710812f135a0494606865910d5181e322806906a20a8c1c4861b097a181a1c4c3891fba3cdc01b46078c0e0cb4354821704690d562c484e9054a2e24212803703323b2c0c884bd1732196c1aa8b2c81eb02a40a480f48e1f2fac5ea8ce107de33aa37fced519a20fb46fb4607865a2e6411e40f5815203d42bd8069138e181c2c78e211445181e15186068d832cb42768b1681eb03d4054464f83ce07d4129808704e903d623583cc815303d40548f590b9b363c5f4861b026207740348cb3097a173432782930d8220f426f88408d83186c2738fe08c9f01a439c806909ce13844c145cd88f23f2c36040f5815203d477f40e389ca038a1d6c293108503d65f48cb307a5038e2738984815301a42bd80f50b9a259405480ef1602123c4e28a23066e03bc622819d1d0502a607a857b0152) (ReplayFast.packedGroup 6 0x39042d5812506460c641088e41065e0f745b485e7059e0b444e7848d09ed079e170829c82cf079c0b38b0e83cf0494720832309fa16a40c683dd030e062460981e71ebe0abc308870c89fb3904191831903220494108819918260f740f3c4fd03cd14962f8852f0a62143607082d089fb25ac07b8d7d0786289a27bcb7d09ee16442c98b19105e03dc4d844f79af60f946be44c995622afa240c45715f10a765878b5109ea0a72170ce3705c20a720e3c1c7097e233c25c84c8838f071c24085cf154d13262728b4a892f325c5a5448799a20fcc6f844818976228a100c2010f2911f65558aba838f29e425d81c688eb1834193862488371d647688b8c879f155c56984dd15b907c60f884e7079d104623c83ad071a1052202c99118223b921e7c4df10cd0eb623c8680873b0d446314387833e0b2a1bac0ed01ba1d621aecd1b15bd0d562c38e3c862f063c7c581891a310c26580838685db1ed427187b285d7082463b42e98b120cd43bb835105cb3c1401b42cb910e069c46042bd8f7215842a84201875e0edc2468200836b06d4627868f14c9049619781248493008477640a38c5a18ac5da405580aa0922038c0a300e10a3e30582e880f30a3c03c42939f1631c2118c2a9047906d644087b7034e22ea092c31f024a06d2108cf8b02260acc3b6420b88460f4a0f6c1ed0c5e3052102c2c103fb2e6413c41f193ca138443141eb8be611f423d8e4f05a5079e40984dd103d076e157861506220864184810f0902393a0e3c88509ca299a06cc1f9009a0b5a064c0e11c9e0b5a05fc0f71ab21a9a054c31f065e17cc23e847b1cc9016e31585f501820322016c0a9097202fc02d857100d200b406bc9a709c62622016c0d901520ec46c881dd00da079c789862b0a5202fc03480d703d6388c57080cd01ba0ae42fa85f7005a159c271890680db01b406cc0a9097203620d2cc9310fd02fe1aa80bf01b3016c2bb8594817f02a41aa80d900da02fc78983b11b220774315852900d20a4c49a84790f2203740f582b90bea00b4271890c81b302a402d857106aa01b41d881f101b1016e05484c100b5066e317863104e1016e02d806906aa069405484af0336016c1aa85ff03fa24dc0ed820500d217fc0fe861b065a0a4c0ee82ad0c3a1dc42d687670dc6016c07b82eb0412071c2718a4d046a069c1ae41c786aa016c50a419b80b60d542ff81fd126e076c0e3819b040b207c2718800838f2d242718af6833717fc30e87670dc60ab407b82eb04120a4c0ee8bd7019a1cc43b486e1038e016c0cd8b5b091e1d7424b85e50bde153429283bb0aca2d520edcd05161d066e15685ff038e016c05480f705d608240cd84e315d231b447084071e85066e2ff81c706aa066c02d80a9167e076c636802d12060a841568b490a4a0e7c1d983ab0b4a07741fd8407177608dc01282091dda0bac59286ed08ea177a0fec0a90336016c1aa80ef038e18743b4874b066e2c04247839f07660eac5c18e4f03ba3bb450a8a1f13822b520e3c35500b601a40e381a5834a26aa0e3c19b01520ec40e3805b06aa24dc0f8cbd7052603340ee848f0bde14fa0e3c0ef038e123c10281f080db02a41d8806c83db0c7c19781f3054221344e5827083cf0d5405f414f913e139c56840d783fa0dd205fc843029e15c405480d7017d076e59f856d1685035e28683b100d236447c080d6802f005c27e83a6833702a425c814e82cf1394456414f80b621d2085c3b11d99038e2f28bbb1c45032e41587cd06821f7a05fcb8f00b702a406580bf066a016c07781ed07660eac0f98b8280b701a4065805b075a02fe02d80cb0b1202a4034861b054602fc1e68c57099207d40f38e2309820cb4085814f01ba123c20380e2829f02a406580bf18ae1624151861b00d2016c1e684c903ce174412982750bae10140fa810b1c4634bc0ee858f0c52059c46582b9075612bc5708619019a05d430e82e50bea1da418b87370dc2310456c40bf8196016c05f85b31e5d02fe06582a300b6162405480690c3602fc19c84c909820cb420480e2817f02a406582a300b61624034861b151e02fc0fa81e71c46066c3168a25029e082c73186190181066e065861b00d202a42c4805b0546193c05f410b84a6109a05fc4c91f8a387c137821d0036297a02dc0cb0546162402d8c57046202fc0f98fdd0582272c5ca8126817f032c054805b18ae0a8c2e882310b1e16241e68f130a8a01a430d83cf03ba07d40f38e2309820cb42578997059602fc085823b080e265c7118351091e03347c5817902ea066c275866d0ace246a05fc61b09820cb41a882ab057202fc06180c71d362b841fd839f080e18741768769138e1d2c37089c1057a24520a7c4c101e600941d58ae080b7032c15185890152016c1ce83310d4231bc323814f042238c420885e11d7a037433082c10442391c465414f86620a8c2c4814f03b6094a02dc33500b50e7605480cb02ce186c151858900d213dc19c841b04220f3c0ee81e71c46082c06e88cb05720f441d5839d084a121c01684e31fc113de03480cb06a202a40b3861b09ee07d416581e71c4608c4512820b098206fc079833f1f1602f4211819b07a6142227bc2a31f8a085c354812709820cb411e43ff9896141202dc589054607cc7ee82c11db60ffc2b1805b0b86352a202c2a30b12))) (q (q (ReplayFast.packedGroup 6 0x382a033c0671726036407788a51aae061c74142d193fe3ab44df40fb8ac603ec11d406780ce12f416842ed843a08e2174ce1d08b50b4603382d10986320216bcc1b1e150b460338f8903f6186c26086dd13750b3e28484e0833f06840cf8a6a85930ffc59684dd1681068e41081a30fcd019e03384b9056312fc27b429d87d20f94703420188fa37aa06dc0db0a99019e14e806683e73a942cc8dea81b715f42bd882680cf036c452884d0be6019c25d8201091a26ec0f9851f030e146420f81b7005a109418f41f381520ba425d88a5095a3e2c1008351005a3a94365854c838f00b440a40db80ce02a425684bb01b60b5c1688b6f03d207ec0fc85f305663bec4dd81131e1603861a880e11d4a053e0ed881481c315ec0a740db80ce12ec25680a906a2122c2468f8b01c2147c0c385191dd21484172841f005a3a9406d8b6303f6364415482cf0a4a08ca06dc02d137615441e081c701b62052070c067097612b4054802d06a23e2c75286cb0609019e03388a5109a0ac407080f1053a3adc05483510566080424681f30962044c29782c90dfe0e4c1e9850905da201c0a08e111c120fc466e42ed914a03c410081f30962213405481bf0566044c29786ff07260f4c284852685930a7475b846883e7213415881f3098a26ec1e883d50735019e176802d00ce0b442f38e751901019e2ae81f9011a11ac2ae81e903f21434711802d053a0b2401080a90ada14bc37f8393072e019c2fa849b0b2a0f722b6ca2d0225157617682cf0bce39d427b42ed853a0bb2270c0f51bd10bb62ae81e903f214340108e2303f602a40df856d09c20a7c04682ed0f223bec78544e18aba07ec27085e10b2a019430f8e2a8b2b18345f144e18aba0b2405481fb03d207e42b6852f0a1a0d44270823f0df60e6a270c85f09c213942cd839907a62ca443e456d8a1a00841a881130962192c1728e2a8abb0a742ae452f86a206fc55286cb0a5d157611e80a90551149e1a88baf0d96079c2bc89c68a0b05cc2b789c685db05041a881bf02be29cc17644a98ac21f821e8c21d1e3d0e6e23486fe865f166470140f581ea079a18fccc50637229c2708ad6860b1efc2738802815302a425c812481b7157466280f7159502a618f80a9024a0cbc16885f301d6123a054c32f063e02a406d834f0ca9036e07780da82cf12a403d40db824a12fc246831f0152059c182856d03f207ec0f9808d069e036c181821f00f6132443a89390ad60f3a06dc18f032e304c21280691cae112465440a9865e0c7c7b580a88193065406d40a987a2059c0548125097e186406f832f0ada07a418f80c905923f9c18d839b07a513260c3818d182502a618f874f015200b4282807b032206642644505830e0634264cc13128902a6092852701510f462938124815315b40f481f9063e0cbc054850c81eb0f4407a856b18961b0207ac0f5166613b458c43d187a215ac28243d181ea2d1a054c56d024a12bc25f80a9059208b47c184c907a21cd41cb861900ce17d2264c3ab045a1322224cb07089227242768b1e8adb0494293831f1cb6179c5b484f7805a3202264c46f0815059e2578125863e132409289cf02cd13260b3832f085a0b5a128c1930a0d076e45f8d7882cf076c256816683b70c7c09781da80cf00dc1ab8251043e019a0edc1670962132419781d91ed201947af81db02cd132626484b102cd1326264832f063e13dc0f481f90a1a0e2c7b481fb08d215b227bc4f7063e1652264c31f09ee3da42ca81fb08d213222cace5b04721496158821c89ef0c7c0b3832f09ee0f542928c8505660ac406444f789ee0c7c0b3832f0a4a321415982b1019200742ca821f1f6d1656197831f1ed211a416b848d1b22132227bcf69063e059c197859505ae07a427b832f05ae07e41688ed30b5e0d222cac595063e0b2411e459581be03c418f8167065e0b3c16a81e909ed164655683470b5e3d322bbc49f0e2915d65ff84688aa315d42a883e707e2382a2bace0719ae0fac70243238332141a108c1990e9907b623e86c282cf059c108832303da2e4a108c167065e0c7c10881bd04e603bc75c445b957a2a2c22d8aa082cf0c7c0b345718fe21fac22d87ec8aa333641f18cda82cf0494197829d02cd0e262b8881f08b21fea0f6c32f16d2179c24682d082cf0cbc0f681670aee396c16b85ed0d3a15d41c485510b1915d60b385771cb617b434e832f0be219240f68575054e14fc2c645578aae331a2c1c1191af915762ae89f08aef15dc0b381b91ccd0c1610c83048aef059c25d81fb00ca059c0fd81ed0aee08ec45983c10b1a2f6c34e45778c920cbc10f857583720df22a6c8310af220a20e3ccc51319059e09284c502ce1d3c2a64167824a131430d835302ce071a264c6ff137511f6264847c8a1b3b4c286457188ae1174400456d85c226ea2b3c1e7068a117456245478a8e15242a58df88a8f371c2a38dce8aaf371c1f58dca8aa30a9c11e454d86320722297ca890f610c161578615060913f667c87bb165e2a8a000c02b00520002264caaf099113de10e823a835b029c0d6448784423262170c48707ea0fbc666429d939e01bc07882d68423049426241678976059c25d8e410b56049418c89df155e08444478a9084230c8c1088d8305c216a40c6829c85c3066414ece0307ba124c6fc416782ce) (ReplayFast.packedGroup 6 0x16ac2848449065d149e18a807b03e613247f34335869e0cd2292c01f0032081a19ac5190c920c5418c852500f60a9c29383350a7b11b4291452f9b8e112c6e64527862a01ec15380648a4b06e428cc319098914366b28d6107c6358a282c5090b5611f427e8e0289c3087c13a44a983ce11642b3431187620c4429d449b96d6364c5b58aa91aa5125e465826e890b16ac578439b856e0e6a241c6110c8218921e9c6410ebd03ae324875f01d50c1624184e315c60c14565849909ca234c24b83d309e22db2241c615164e3db2240c25b1ba5086e10d8310853b1844312862f170a2f4c314852904322e7c3f7838b0219011e308838f040e011c14e44758c2a3afa141c111031a0a0c3c6444f8caa048e2d98122882718bc319837c864303b4190848e87ff18441edc5f31d7d0f462088ae28757086430a806b07663afc11c85f318f10ba61748b4f09022af2025c04b040d0e6e2418a6c8733020c14e438f856a085475f423384e23b6c11943898c8e1c2218dc2a106350ca62f0863486370ccc194831a86eb066401b435580961a640794337843214ca19ac1970db102fe30580be84db09b4623432780ce1a4a192c3530ac108463178210863f3fac1cc431b83760df2188c5ef06ea123a184c3b7075e106a14ec0ed1e1d09ce1a78272849706f4199873e8417090c6c841a383461e420fdc53d0bd218d20f9c1b11ec107c61508af083b3092c1ba8bf4839f162c13c41a3867e082a074c45d1546116457240df85a22a941e1817281530e3c0e7870280cf02a47b8806680db01245da406783e601b44768066811b088c181406d80da12fc0d1806d83e6019c036861103e2189c157830880db01b404680df01d103c623c829c81d3232407488cd0ade226a06fc0f101be07c40f9806703f6076410583af0621023604681f0862318cc3ac8540811b11e4046430984160e641e942d38636139c45b42cf97422ec2166c4131b110b1e00d821c858b12b464041a380da068a159c3890ae10a7610080c5060508060c88199083d07ce18880a9815207cc0338327029d07ce0168067064e28dc0338327005a25b403380a906a207cc1598327005a0cdc14e8201064a27c416284df141612e425680ef061203144fe8c5301ee32b408e8d48858b0c9c4f88d3b09d6137c4bc8a0a8567019c19382b1805a03aa14ec02d00ce0c9419387da840302a4033832703f300b44e641f380ce0c9c0168a1700ce0c9c0f5c02d1ba107a650c8ff91385071e5948a58833f067c0e381a71185071e3f3819f1111068e25c8c8081d721cc074c4e713e1036e2d78ace81b32bac595409583461efa046cc1d1e15019e0468067066e12f426184f6811b023404a80d903f6345c2f882d281b3036406d84bf00ce0254257861901d20eac31680eb03d60b4c2fa81e90a6503863a8880681b7019c319808d01b203a46398335066e2dfc04a80a906a218b4070869f1f2e07ac17682c51eae267c2cb80db0c1e12ec08981bf0a5e0a7c2828a730f5d036e07480670c66023406c80e118e61a7c176862d1f2e0b144cf80db093503860fd85c501c1053e0168ea481f739d42f2848e81d3143404ac48d0129038664383d0812b019c16680d90c5a03c404a84b9097612b430c8f1f00de0bb424581d2812b019c19b82b1015200b4033808d059a0cdc0df80f101be361c06c83510c5a3c7c037823d05da008c04a84b102260f6c297870f0a0a171c365829d01c21c5c3f485a1095103866d483f3197902561a889bb1d4a131404a84910d9620b42b78b1481b3038425c80d881c302a4033863108ea02340168ea506a20364070848d18e612b419a863108ea18b431980e903f60b1422789bb095a02a42448733000603ec37f40e9895a307416985f30566044c78581db038d038606c80a900ce18c423a808d005a3a941a8850d0c6211d41aa89bb095a0cd401683370c5a0b1c16680f11f163c7c03780851c5e0384242848b059e1d8a070c7c51052200c1d083fe81b30804033408d811a12fc24d84b9011b036425d808d03e5036e2568618811b03640338633073602347f889ba811b023406c84bd139e019c04682cd03d63074785806701b20e6c04682cd03d207ec0fc84bd15c212b47cb8067059a07ec19b80a902260382062c18f032e304a046c0d9073602a40468cb3018a010c25e806e818b00b47528351091a12b416984bd0be60acc7858113029d0236033863317a603641cd80a9018a036c07880e900de023206dcba705a50236256802d1d4a0cd41a8833701e203a47c583d3011a121406d408d805a023418f40c581b212b4033863317a602a41cd802d1d4a0d441e084bd018a1384286c1eb091d1386078806e818b12b42a880db090a063c0898197018a008460444858a3e1b2a16bc95d068226f2167c0031e3d03660548067066e03640fd82cd03d207e4100848515c20ee471182d706a2019425882ce840300b419b863108ea320206cc0670c62126c06c8bc705a503660338631093611d42d580a906a214341008067091a143427080a90c62126c23a846906a20f7406c450d80ce02a419b848489c312c424dc067066e13da242c85f10f222a42728ff888b7121420f41f38b5602a4016835103e50ffe6ec8dbd04b6350a1cdc64108e90c165a284e315e50a7670783ed19bd036614e8e0507de)) (q (ReplayFast.packedGroup 6 0x23e0318d71022a045c6ae8051198e00fc03e8dc511fe372c0848dc707020f8c03380af02aa365405c8073087e014c00bc089002e370411a85bd011e098c6554017845a281c6d68dbf007614dc0e2801682ab02f4079816102ea34b407fc4370ca5018e0c78051198e0454031819700d701ac00c806f0802371c2048dcb087e02bc1f0807d1b8a36546ae8163033a3734287847d017734b45ae812680d701f46e28d951aba02dc0b18073033a30c40cb8dcd01760f8420484011b96371c29780af0a1e015c23e8d2d007a019c257811300d606541ed8dc318161be46e08dbf045a09847ed8dad083a0aa4775853718560b2205dc1971b9a357403e8dc5007236540b189cf173201bc696801d01420b2c6e48dad032e371429b80bb02260f6c60440bb807212442528dc70a5e0e041f286f50d9101f620380431e3e08b473b4063832e373460980bb022a0144663803f00de12bc08984bf097201a42244051833a045402c811d0cee357405d83351b9a01f402884a50dd2063c23a8d950d2a1cd41ee8dc51b920ff426787651b95014602c819d066a373408e8d5d0cee02ec053811502aa3654028848d18263714017806701e60cfc0228d2d02ca0b2c2148dc880a306540b080bb014e01642468dc516f60bf408982d91d5e3bac6e3802f02c206546e18d950a5e37340538051033a018c696818103ae0b2c19c80ff092a3722031c161032a370c6e380a700a2016415f80ff090e00bc05381cb0ce2018a0e5c1cb1b5a0e0426b8537074d0afe6e3802f014e0afa17ec05916f637146e18d950a5e371c0288c310922127425381d71a5a3c441a642bf8e3e1b220aac059033a063c33b407d80b2067419a8dcd023a357433b80a7022a17cc2f381551a5a00a41a782d905fa0ad41578dc3091a371422d807d1b8e14bc15f8499831e365215fc0a702ca370c6e68051057e094c07fcdbf103a03fa03ec0bb1862063c6ca8165059637241c9879d1b5a094c03e8dbe88b712346e2802900b20f845bd84a507820f5c0c78dc9067e36540b082ca869f05546968059033a0cd408e8d5d0cee02ec08a8f8b0dd212446e3852f069e0afe1c781d787022c0c1e3415580b2067419a811d1aba19dc05d80a700a204540228195031e36540aa8f8b0dd2021c2978dc7092201cc6e1804502c20d340eb802506fe0afc1e38f171e3609fc50e8dc0857f30c41f0855716f60afc382434d9b8e01cc6df881d0df240543ec801300223c5c3698c21078e09543828b7a82ab063c6ca8073032a370c0228dcd01760b6415a82af1da20444079837f02c2116c24684871b7e207407f89f5099e37241c98dc70a5e2dec32f40ff80e603fc0398155069a1abc7b344879886093223ec4371c861ac220fc4011b8d0ffe31c8d94864b331c08c83248757139422f438f891a37121c3c1351ae10d3e2468b7a866b065c33b432f81821e72192c48d1ab9079e0f387bc86233c0c31a4305862204c2173c31510dd0b2e1c1843109e638fc03f42bf88d63034236428592461f240d3894a84ef006c7d84273898e142211fc4cf09f508e679484c48463077433e42158c0a0b9c74f8e6e840f0ab41a082be840714a4306848684030cac35041ff8986179425d847b08ee17cc2f785eb097e32642ad855f03fe11ac2d787990c621894112827683ff12ec0df86331e1d07be10181ef00490006000806083fb178c2f88f2b1e45046e08d85d883e7015c03b84451e35079e16581a1070e29a2036c04f00d9060e01684488253072c033820681eb0d4401b40f198aa0f5a058c43d085613fa047c0b1011e3a62075cee11d86124c2258ffb180903a61a88037081a08fc06f83ca81b70fd41f48cd880eb356c66081191add011e02384c518ce01d406d847480eb01d40748e9d1732131430881670c4903a603a84c50c22011c0748129007e0cfc64a40e9898a0ffc639848e80eb011c26283dd18ce03c423480ea808f011c63384c4808f011c26286110c4a18bc31880f5043211a410a818301d2123424582e10a0a0f742d5825308fa080466a8dd71bf238046f58df5005e02ac03a8285087e25ca074c219098a1844312846907ba1bfc3188c7101d211e47fa818d1dd5060e23483dd030503ae37f850481d311a428480eb05ee2eb427e81e7095203a207ac227044607f2023c219098a18440358625008e2e6407a816701da01ba07ace9d037e2e6411184c50c2211a46398791091e142407a85f3036a11540f984fd1b7635046f985551bfd07ce286856f0af20c943f24047898a07cc30886250c62011c11841f388d207cc19f8c8905c207fa0f9c21908d207cc3c882e10a0907ce2348e7b03071bfc0ff41678c6236bc0c3818281eb03d46d2410797a2046c1f38d7c81d7142423482b3100e37fa035c06b01d612e41d88ecd00d20c6418a8305142d03ae01683150a3209cc075851880d701ac25c833480d70cd411c8315020e01ac15082a7044e059c24c830282cf063c0c481291d563eaa035c31500d60d3c0b3406b866a08e41a7831503e60c5403d806b042a388c0c68187083e149a083c06b020e08541ed8cfc84730cd418a832f0c2a08647f9838f054208e41d582068a4f0c640168944865f149c197854c893316341af432f854e0a8418c8315093201a4197454d863213da1edc5e507b5149e1a78526865f) (q (ReplayFast.packedGroup 6 0xdec03e8d9b026a35c405a81651b9210bc35f41658082101c021838d186e0ee2020cdcb005235740188015198e010408cc4390231018e1fd83c08083372c1fa8cc6802700a46ae80150922129477b8d70801b1cbc00a84ad095e0d9c25984b1026211b40314007871a124400a800707c20fec20384031b8e331c6e58969087e19bc76183c7002600346b884a11b9a072c0204007892200a46ae8015000e05942528d711dee392c33a89690359001e0038dcb048300bc04c8d9a800f001c0d6c1ad198d001e6e380291aba124400a80070d2e09043558d94839700a46ae816b0a1e072a120c491071a371c12080a5002a00a46ae803100c210fc3378ec3078e004c08d800d802a001c7258faf180a36540068dcc848311442ab81ad896601f20b2c3e11f9a0f846e6816507c20f0472f84c7035a2f946e541ad892200a46ae8015088212946b885810a1e115c0d68d9b1a5a05c439741ad8052357400a8ef70d36061c7998bfd1b3505963d083c082bf00a46ae8d9502d2331c05b80151b8a1b3c6e5850116f625a4337808b02a6131c21241558c7e2dca09fcd7100b200a46ae80150176371421886c50a16102423540bb892235c47ce8dc71e963cd202cc0291aba3c3434d8f3308662ff2017cdc7186202ec0178cc708123d2c236846b1b9a04fc696803d01123034093402f8176371c0148d5d002a0164053805f0cde19d476184d9005e05840b58d2d1e8a1cbc2688b7b1b9a03ac08d402f802a057c6e2813b08de1c9c6e785c71b820554017413b802a04ea0afc01508063f5a09dc50b0355017e014805f1ab902ee0ce80291aba00546ca80b702c602ec663802b014e04ec35c86b71e923b3c03081531f4e2dea09dc19d0176331c05380291aba36540b180150356142c23583e109ba18e205dcd9500521024235813b017505560568baa827f142c09f851f1b3504fe0148d5d002a02840b581ab0d7229dc0c780e4827700a46ae850b002a147c6cd8fa90f1d04b6249811b831e35c2072cd71016a3012058c493070d027e0148d5d002a06340c98d9b1b2a058c0d540518bb20904058402f8322370a014c38f00a2046c663812d1a5a00a404f801501ca372c28f85151b3637340178dc9088e0e0c218813f1b2a04ec0aa8720827702f46e4813b0832131c0af41559e921b3209fc165059500be028802f027e0552072c13f005e014408d8cc701ca110421e8dcd1f9a3722096c13b0f1500be028811b198e371c0178dcb087e03941c7402f871e014428f8d9b0a2a373408d8cc7014e14bc09f8dc700ae142c00a83e7005e018433786751e9203ac26c8d71035a04b40ca87851b863c6c1a187f4827f12e402840e582760144285801501ca176412084fe82770144285801502c204fc69681791b3612346e2813b1b9602bc0d586b91e92176408d8cc6827712346e2813f1a5a05e46cd805102c2142c00a88ff198e029c09d41d78de62ffa0e5c09f002a1aec4b4413f827e0e3a0aac4ad078104fe09f80a5013e372c47f8cc6827f01440b0850b002a046c66386cf1b96147c6cd813b83561ae47a48fb4823712e4216411992d2027c2e540fd802a029c7da866f0116064c4d48d9481f7331c00a868a81cb10dc3c58d2c80c70acc6e5405180c601446e580e500a2372c2468dc501f6005407e84b3027e331c01785d90ce2135c5e283a31b8e0e0c1e08dc881fb01446e5848d1b8a03ec00a8e9d198e00bc2ec866f0ce23b8426b8bc50746371c00983831b920f0424884a501fa35c207dc3e307e2371c0848cc680c7018c2468dc500a2372c00a84c1095e10d43fb406380a2372c248806301ca005425f84c1005a200a072c48d086a3712031c48d1b8a01446e5801500c6371c08483c1198e37241f8802f0bb210ac1c180fa80c712346e280511b960f8c1c0806301ca04b409d813f0f1635c46cd8cc71a5a00bc08d843701f72ee43384063802a30c43f584c5056610dc69680450f161bac0444051802a11ac25f84c1005a0a6200ac0631a5a03ec66380151b9601446cd818d031237346b8811907c20ff42018dc70a5e371424981d6823301446cd80150132372a07dc0151b9601446cd8115041a102447f851f17e6023e28f80fb08d1018e0288d9b011e05e46ae8063002a372c08a8c16811f049c047401582aa0054093811882ab00540288d9b02f23574031811502aa371c02b801500a2366c0bc8d5d00fa37141c0803d02e236540398b9907c210fc00bc0b7002d055600a8115023210045cc4119802a023e0288d9b011e06dc6ae40ff903a136a047c0511b36018e66381190251005608a80151b8a018c6b8807d0649018e02880418312366a01fc0a51f0e01fa00ac3ef1a5a00fc6638437006a01446cd808f002a0be43388f3309ca1ac201fcd2d00c6010401f8dad1aba14dc21b803501fe1c2c1d440ff80a2366c33f86b102d203fa094c1891ae1018e0288d9b022a01bc031808f1a5a08b46d6843702521c2c1d28381083d04a621b80a50cfe1cac1d586b080c734b46e08063046903fe0c38d9480c716f421b80a500a2366c0318461011f1104040c18d1b99018e21b8035014a1cac394870b1e66020412a82591b7e04a429a83a880a304540288cc700c635c408b8d5d021201f401f88ff1b8e37146e5838107c6019c05781551b2a023c696816501fd) (ReplayFast.packedGroup 6 0x2440148d5d005e371401c80011b9200540208d7100b2331c035807d1b8e2dec03f407d894a0fcc4e9406b805235740178dc5007200046e48011088e00541f080610cde3b0c36483fd1b8d016620480411ae200a46ae8059016e126202cc0411ae2017c6e0806b1b9e0a3402c406b8002372400884470052357409b818f0a1636540b1823e80bf09fc02cc1951b85010604b80011b9200bc6e283830052357401c8077002a02d478684d300be331c02c8d2d0082370413d8dbf046a098c79c4041807a08b46d681c50081017e725867500bd00be0478d7100523574008807d1e1a29dc35c802f002a027c04881ab0a160a5c035409f8022023c6b8807d0052357405a806b07c200046e4844700ee00546188691180e02840538dc11a5a331c01e870514be1bcc151857480fb1244249807c811f01ac8078cc707da371c2528f9c80fb3e746e3406b80fa36540c780110052357400a8d71011e331c01580a700c219bc77080eb00d5023e201820d017612cc4e9407d802200046e480291aba005405b84cf0c720da466386ad041a29dc09a8d71180a01ae7868dc709223e72017c0291aba05840b5872f1a59005e21886be802337340088dc7005e005c1f48dca802f005c6e6402f802a00a46ae8dcd005e331c01580a700d60182020ca071b7d00be00b80311a5a00bc0ce807d008600a40a68fbd0e5d00c60148d5d02d600c200bc0171e8d00be0178017013e11aa017c0011b9200446e38445070a005c0178dc5013e0104394808f0792015c03b8dcb015e3df47d185b50a8a16742d88dce813f37140008dc90022371c22280291aba005428585151b9602bc215805108be331c394872d1e6613645fe8d2d01373f04093408f805e005c0008dc90022371c22287111e2e1cac020850b0a2a372c057842b08bd01060008dc9008211ac6e540418db6023a017c0111b8e00046e48029005e357200bc041002d00be24884a11ea200bc6b8404187c200a46ae8403080e372c05780fb0d5a010200bc0291aba371400b8409198e064c0cb8d951ae2058c07e40178022005a047c273181d005e6e28dc70816005c03ec1931b29005e0008dc91b9602bc0148d5d00720e14222805700ee005405b8163006234b403e86d7002e37046d681991326370c38386f908ca36fc0e08261049901f60b180af0e5a136428881aa802f00046e486d7045a3702008c0291aba005460c8dc50022372c00b8401198e1764035c66f011601060c981a91b29005e24f83d7072a00a460c848e8023127c1fe82da800300a46ae80111b360004696816b002e00c2017ce4d1e19000601780110052000466381271d560dc426884248003005c6e580111b36144400a80171b9600046e285d90cea136401780111b3602bc04f402f8022366c00b8dcb015e00a46ae80151b9a143c0b680011b8a005435c86b51e9201042ec8cc7005e371c20083c0805f1ad4020802f002a00046e286b91e9217646638f171b9a00446cd8029013604b405880eb00c701ac6b8402f800237141f083e30782371a00bc0111b360004014802f0f22397a008c0291aba00046e280391862004469680170a3e091c04c846f1b8e0f84204807d1b9e018c393407d8b8617040bd8c5d0845018e66380151fa9005e0008dc5002a372c00b8cc70bb219bc045806300fa371c1c981871b2a2ecc0ab407d8252018c00a80011b8a005c66385d90cde3b84039cc050101018e0148d5d016a04a200bc145002d010624880011b8a3b0c770809b0026371a00bc0111a5a00046e280291aba00f45cc83e10802371c02b8381087e2f7c6ca8073002d0046000802917e200a40008d5d030e36540b4803102be003628f81450812023c2624007980a124c35187190d9100060148d5d002a0034696800700c6371c0088dcb006202940b58d9b06f6331c2ab80010cde06246b880eb010100460068d2d000e018c2018240801b00a46ae80150092021c0b0807d198e00ac00683e10806372c05580610ce220dc020400d8092021c3828c3106ce2e740068dcb0a3a11aa006c7050092021c1c683670a6a00a46ae807d198e00ac0b0800d00c6371c12a801507d602ac0308671106e135406a80b3002207bc0f28dac80fb01240438705001a018c203837b00fa0d9c6cd84bd0986162c182802f005a0ba46e5415182c21cba08cc0291aba06240c783ff1b3501fe7ec8060807f097414085b90e8900c66e580a5005235740188015007e331c03f8dc90d1226d203fc03f198e05946e580291aba00c400a800700c6155c08c403f82ca372c05280291aba101c1bd807d1b3604d46b8803f0062277201fc03f1b9602942878dcd0326365403f845716e901fe0148d5d0062054403f41659b9600a46ae8031002a3714358867f0ca2010606a80291aba02d405b84991ae100fe2da8dcb014a00a46ae80310082059424881ad1b8e00fc6e2837b00fa001c6cd81351b9235c42178f0d0e3a01fa01fc43f007d06b60148d5d006200542528d71035e004a0b2c0410b6a372c05280291aba00c40b28dc708020f046e4842f087a01fc33d86850ba6153c23181ad06f630646cd850f1b9906b62858401078237246e580151b8a303c26385091b9a143c2768d9b028a1fda0b2c5b51b9600a46ae8031087e05946e2803f886e0f8c01f41659b9601040148d5d002a))))) (q (q (q (ReplayFast.packedGroup 6 0xe62c38304805f00bc25f8038805f00bc01cc02d142d00be01e804100720c7414e802e80730104033890f007a28544eb89631d2e01643068e41098605244e187d511ca279c234829508b212c44fb803901ee01846bb822b044a082a02cc04100b22852020c03d0c7e161c25881590daa010201ec067121e283c02f8a17007a017c50b8a0f13ae319c2bc8a1480a312c4023403d89860144720803c80bf283c2bd89d680a300bc020c041141e284425f856f13ad0106258804100a100be5088a15146215cc0178a16807b12c474b87d512c627dc07b805f00c500e63ea803d0071018e4e18963143207a461a877510d2075432b87830e02018c61d83590b722852031c9c312c628640f483510baa2f640f086eb11c901864fb87d512c6017e0628a1903d22a345004059897e275c2b98a1080a3130c3ea404193ee12fc4eb81150b0e18fc633815912c603dc36a8a1107ba0f0c03385c5190e243c01280410dbe29ec4348c5b13ce319c31f858703f6284c124833914023be418b82cc8083019c48789f712c61b8c39880bf067a00e419581e8807327dc4b180f7022a01040cb8d7900a207a402c8869031a03446b6837700720cc40c98e8d02850166020896313ee03dc0cb8d7903d20144199847280a3190c0f4404193ee258c07b8115143201043188643138607a461a8d79052621a2020c9f712c603dc08a82bb097e275c020886914f6034425a86e7007206743348f8b091a0cfc09083d7020d010650c89f70082280427a8de91b0207a41998292808303146098d7903d20ccc7b9403d9d2e1f544b189f701ee0cf40ca86a70dda1b8453d88690332360450c84f5140211e477540398faa258c4fb80f71a8e065c0c78d671826286427a8a00805f12fc4eb4029973204e47d54013802611e461b8503081d004e25d8012802f32fc08b8cae8027004c098802d05a5004e00b86450026119c2914017897212ec32285150b0e175c151820f00ce04c40cc833b0621004e0d986450b0e147c2eb8013045608b40978b6304be0ed41538067067500361a889d305a2003200ac52b0a81004e28f86450d4a3f1a008cd870f2e083411e400d81b6382c1f68cda80170fec3774007944a073a000c00b07c200a46ae800d198e00ac00380111b3600046e48077002a0ff41fd8dcb1b8a02ac2ec842b07062efc33c85370a9e36b436b8dc104be06340c58dcd01fe370a005c00d198e005c6e283f3005e00a46ae800d198e00ac00380150016004a017c00707ae0e5400b8029091d005e003838b002e12441eb4017800e00446cd8017048e372a00bc00d198e001c1fa89d3002e12946b84017802a003466383f50052357401580ab00c219bc7708ef6801b00346e580070022366c0008015080205141bd8b991b8a33141f787ea801b00446cd802906f62fc400640078022366c0c48dc70022366c6b88017000e00046e48dc7005e1a6c36d89a3007237342678d950022061c6cd4039802206346cd402f9ae200a46ae80151ded005e2498080800f00a46ae8d71016a00046e48dc7088a00446cd8015002e372c0178dc5086234b401c8b7b000e020201cc0111d62366a017cd71002e00bc6e540318a3611aa017c0111b36100c04c4017800237240088d9b085e10ac6968dc500921cbc5ef81611b2a00a46ae80b50022366c0008dc9002e1a6c7678153099e020200bc0291aba02d46e380111b36005403940118052357400a8011002e372c01880af0a1e34b401c8dc50e5e05840d586b914ee00bc6e3803d01c900be00880171b96143c00a80af006234b401c8dc50e5e05840d586b914ee0124044802f033a00a46ae838b07720dc40c78d711e1a12440a48e7a807b00bc00b80311a5a371c01e8557026a2e6201ec0011b920e147a48f17002e372c05780291aba00545db805f1dc6331a01cc017006234b40088dcb0a1e00046e48447002a10ac0288cc707de02bc22f872d09b2026a017c011002e372c28780011b92005401c8dc7005e37140288401198d00e61f08039005e371201cc0011b920e1400880171b96143c0578447002a10ac028845f198e1cac02f8f17176d00be1f08017006234b40088dcb0a1e02bc00a840701f61ae40a881aa802f00046e480291aba00540178dc50072010400b83e108120ff46638dc7014e01847a481f2802f00a46ae802f1b8a00e400880011b92005400b8d95016e058c267805901a9005e0178dc5000237240148d5d002a30c4235850b00d634b400b80a7015a331c6e0803d0de62ffc1338062802f005c08d406b88621b1200bc46b0a1601040148d5d005e371401c80011b9200442238077002a02d44ee80170d22058469684910926371c62e83d680c705dc790405997ee0da2020c059198e0104204849100be371c1eb801d00de008c0008dc9186204d40318d95027e06446968dc304fe20741468dc11fb61d1c6e781d7026d018e02c8cc70022102404880011b9200a46ae8163099e0da404586b5027611aa02fc01109d600a409684930162018a02cc091005235740178dc50072004400a805f07c2018433783fd1b8e03ac02c8d7080bf00bc6e283f3005e010424880291b8a004402f81d11b8d017e00a80291aba00e404880610cde00046e4844707761c4c07585451ae2017c6e085470b8e16c202cc0011b92063c7aa81188083) (ReplayFast.packedGroup 6 0x12bc03780230076006c003816f0966063c25780430099008e256801b0045010e021803b05c101362d581ed00c5010e2468006807712cc004807f000e05d42578c330542006c06e803b092e09bc110895700c900ee259800900fe001c0ba82a102de28940c883790c5e3b1a00dc2a3000e16240ba8a251d91001e01d80070c8e0a9400d400788ee123c003838b075e12bc25884ad00ca12cc0c7859504a1001e257803b08ee123c25884ad09660a8402183b9026207dc234818f000e00b4037817105d20a64022c2cf00e9010e01d82a108ee123c0418c7b0086022201dc009095e2894258802d096601fc256818f1f2205c45cc829f0531008e25784688037061c64f4009895e006c0278009096201a4514847f01b215bc54d401b801212cc00d804f0962013430b8477004600ec5c680a900ce16dc247403b895a06fc01d822f053601a404a403b939e04ba011c009024a008c31482e70316017a011c4b30036013c026861708ee2e3405485b717e1002600d81f508ee013400489910c2e006c02783b9091e1e7423b804d0012264425680bd01ba00ea004c01b08ee31ec00480230042011409782210012255c011404584463eda011c5e90c2e01740cc850706021592004c0090c4e006c026861705b212441dd83d51cbe01740cc8191094a2fb42fe8291079604bc1b9824505e6111c05c810505c62f6c131818b17de0d1c53a8f40803712cc2578023009e12c4512804d003612b423b80450c56264424783b900923c3c27b404588ee006c2478a25040a2894027804517320d9c0298635025e2f6c179803680a7008c0278049009a11dc31489910771011623b804f0c2e047c788869f014500ee1d68fe68047006c23b848f0046162402784b1144a1a7c03680768047013c25880648037013c258801b0b12019410c801b0b1200ec01188b28077013c00d84b10b120192002c6fb03a6001429940238c2e013400d862b171a12b437d85770046025c01280dd1fcd008e0768fe680372894011801b0089008e027804d0c2e11dc0118b8d0076014c0e9833680a700ec029802501ba12b425884f680a7014c0268023171a00ec04bc53107b1014e0888617009a0c8c186403b809a008c5c681110c2e0e5c283803b03320c3201dc023009a04445c684ad0962289431a8edb012e066a011c111144a01bc24682d909220b741a582910076014c04c802306fe2ed473f8bed048a2e5c05c869b0996070c0e282e31db60bd204cc62708ee026c04c86171fa1026e148812f0c4e185c16c84910a8a026c2558e5f006e0bcc0c882e317b609140e1834704fa406a04dc627013310a41ba4077815a0192027c58b009e07dc03b810f0612150a03bc04f00ee0264184839b03222894026858b009e2e3408584b303ee02641db806f03fa0b0204cc1f7005a12c40ec82c480ef013c2568a2503ee01dc258848d177a0c546c3864a80ef042c026804f171a14b42c58a2508ee07dc03b83b7091e01160228bb480ef01340278b8d0a5628942c5841b095a043c259806f09622ef403b80978132025a03bc58b03ee08ca027c5e9185212bc259804f00de04ba027c1490bd2162c027803703ee345c6008484809f189c2c58c26809b17c40268f93096212bc2598077013e013c07680a5015612b42f6847700de026c13580af1fe608ec17d807b014102be04f80a50bda11dc03b84ad009e03b415a809b04d60adc01280ab05de0c544ab80a19622192a04dc2b5056e289401280ab1396060413a809b0b120282055ca250456087c13281810322063c18140a5809e027c0768a25015a02ac15080a4815701bc0558236815b1624151806f0581029604f85ed08ee12b402780ed056a0adc03b8025014a2e643258e3304d209b4055c2ef047902965128181013602861ea8064813f0abc02684ad03463f9a027cbf1009b12b402682b5056e3bec027804d056a0adc012838b144a11dc7518193091a3a6a027c8d11fcd013603b82b7056a289423b84ad009a013c1d980490b7612c42348185183a00b42cb82e90936320a03bc077095a12c40c3802d07a101de03b84ad003a11dc24780ed12ee3f9a03bc4ad096201dc2c484af0b1616bc03282b5056e0d24012407780ee17b404f8e33096606fa03bc315056a0adc01282af096606c40798076813f12b4768862f0bda289404f836b0142272c21340a18bda18bc04f836106d6191c25884b3014212bc0528f0101561b6403240ab85fe39da052c62f0bda027c1b58617144a11dc0bc8f1104e9027e25980a10c5e28940df809f014a05e4088818b1396138418140a5814201de3e58076813f0ad425981bf0c5e289423b809e814318bc15b82b5144a11dc1b78025096602840df809f976a06dc0c387cb013d0286178861708ee02843e5818d095502861b784b3037e05e43178a250456084a046c22f0119027e74d8ea28137064c751409986be07f204bc2a30c9502560cf8094812306c4095408f91f2168447b408b8272123a044c64d04dd020601687da80ff019c196407d863a019c25884bf008d018e03184bb12e90106294804080c700b43f9400b8b0e18fc5f48b730016018a03bc18b050501ce19c839880d714c4680405b8c66016a031c5870c7e2fa41d786d480c3138c017405f862a1cf202ccec504a60ed2020c60d048614fa01ec31d0539)) (q (ReplayFast.packedGroup 6 0x39e202fc12f05ca189c12a835306ca01d41b18221032a098c1a380f91eba3d3453a819906e616bc2da842500be111c1ab406989720a8455681bd00d20ccc03c8071181a13a42128191000a066432d4071837a0ccc1508aad00d201e42c88211171101a6324831a809f007c67a404b829608dc2448326801f32d42678ce2801318443124005801202740028a448013026c258804f0666003c03481150142026c04e829313ca049403b807113322bf407b804b08b20024592404b80d2027404d80a1024a0cac004804a80e3283404e850900d22794050812500ee026c22b807300e213c4195800908d237fa038c0a1013601dc0418e410ae601c2039c0a100d2026c09280731c820024038856b160901ce05080770136283404e8509001e13c42b780731c822672039c04f0666003c034811501360a4c55b40698136130c04f40418dfe01da007c09b0632001404d831d0c2239d4530800f14ba028402c400f800a026c007803d14b5003e002809b001e0f4c52c400f813614d4033850b09860142002c067000a026c25d8934800b0014261809a800b01cc0028069013e003c0d38a0d01360ab4302834100ca197467b81dd041212c457f84bf008101ce00280891baa003a002c09f001e069c0028a0d03c2019468d85350576026c007850b00a31d7c18e84bf0c520142034c005013e01a400781a7141a078403980651412026c633896080e701a4047809a80d3027c00781a7141a026c03482ad06822e0467b86fd096238a44fc8a05010501a6044809b012a267425f80598ae601da007c09d005d0016471804f000a027402788e300b2026c039800e80cb0ab41a08664801f003c561800f013e069c50684f11a763752007c09d00b2283404f835301362c8457e87a9014626640e382ad01ee1a9c25f85d5166e1bb437881d50cae01dc0ef81e309f21b842cf87830e0239a461d835b06b2033c00780e7023a01a403283bd07ed028e02c809d009e238c04d8073863a12fc03e812f00e601ba02cc09d013e14d40448a0d0136016446c88fb055a0d0467b80a280b3027c29a80890136002c506804f0672162c05282ad0682001425f829300ee11a402c8cf71585016602780050136016457e834501ee2f846bf86231c650296044835c814712c4479409f8ff2026c27184bb1021016659288fb00b22c82044c09d0112069404f8077014312fc04d409f813615cc01e83ce813b12ec04d408981123bfa04dc02d1415025e1d080968133116403b4097897201da04ac99b00162682047c579097e01da044ca090026280a041caff00162c12036c0a700d901ee51b8a330b2628ba03bc663097600b403b407997323a740c24077953632342298a3880c7124c031402996ee00a45af8d3280eb06447d5400b896212fc005863f0026161c65d4071897615fc58640098656002200ac3af0029004610c818f1fa5003e008800e80db00447f1405580220152034c0110885019600884cc80c700447a0405f80223bc202bcd251d25014e5b9862f17a5013e43384e713c9012e2348d7e808712746fe403b84b209746d8402996ee01e412d8db28047190c437864303161cf2008c02d0f3612ec008401b89260b42008c02f09c61e4a004c2a70c8e00242eb801b022a083400882a7081223fc5cc802d004601ec143819116c221ca011c1b917e5006e00d86a100220a9c11e823b1fe6085c00487870ab2154c4d7802300f606340c481b9022a141c26482390096060c5d64023825e04540ca818b0ec20a7c199833f09160cba00dc2a7089e062c15381230ec1004615386470b6a0454633874f1cea080430781c9049e006c1ee8b99118a008c00880f71aea35f46b98d1100ae00a41e280708053096402b88f1077e01c2008c9f913a604541ee824f0052023c00885b31bf1004608a856f0a9623d40008223002100a65cc8bcf0a960004163806e80470f744b3895f1732093c01188d70ade236c4e7801080472f3c1e1895a80371d3c63381c9054e191c20485d70013104c0c5830a800f1084247400588ee00142478007082212b4258804c800b123451284af0966001c23b832100de006c07780dd09620024011835107120014236862f0b160a8401d861300520b5413582b903a608da01dc9bb0e1e128c34183d8804712342568a25095e12cc0038477064201bc00d80ef01ba12c4004802307120014317858b08d226ec150837902f21c3c04484a30d061e72014c00908ee184c02182d4800b12bc256801b071212340038469144a12cc23b832100de03bc06e84b1001200a42f885e30eb226ec3878683000a1e7462640298012123425884af0a7626ec25784ad00360e24246800708d228942598477064201bc07780dd00121c3c2518683004a1e740e98c4c804712342568a25095e12cc0038477064201bc07780cd0962002403f802d1d4a3784665802307e211ac6f3402380c629045608aa112fe081c498401b8962001c25984af001211dc256848d003601fc0168ea50739006e31385e10052006c0648f0280370d2c122862702c20eec252849f1cbe0f2c148865b1f5a11ac359836d013a303a003c4b1000e03bc0ba80dd01da12cc257800908ee00ec00d8613182201bc0978c8505720734531811f0b1626ec25680230dfe15dc026c02d15c5010e15c81cd1539006e00380ed0966) (q (ReplayFast.packedGroup 6 0xb405b80ad013a137c03a804f0076026c0a7833d013a137c04b8063055600444c8808e805b02b415880670c8a03140168049013e029404e80a10c0602fc05784df013601d40f085390e021c943ab877f06b60d6431e819d09d6148c07c8451081a10ec12c8585011102b6056802c818b00ec0fc40c18972018205bc067014102c61398dfe807707ac01d802e80d701d403540af89be018c606406b80d6023a054c48b02de007403840a781de160c6b1409181ce01dc668408f8846033a035c0bd0846165a028ccef099e33c2026cdf119a203cc6fb4049895a00bc25881ea803b00746fd403b8076013425d806b00920a9c028406b83260314158405b80b6358473d8d6301ce31cc652405b81ba0f746b140518972192429e404b809636ac0738cc0809701dc0758cbe802f03ac03b8016809306f401dc4bb056100c669f8ddf04ba36e2012cd7f022e368a00ecdff099e365a001c03d00061224294860d075e0edc1d88007098639040a481bf16fe12c41218217004a00742fa80c1018600c43178bd306a2080c111829f056605046f34031829218341218e2f042e00940638529003a03047208b73040608a411283d7037e00c401d8832803b18ac00e40038292000c1d783b109620f5a001c60d075e0edc1d88c2f173e2eec0718025091a12c400180c71a4618cc31886d4800714a4306800300b6007631486d4800f007425d8007001603ea003c01d0976012c261800706260142003c01d00960124035860d00ce001c664403b9936039c01d407f99ba039c7064069836a03440f3404b891232cc02580cf032601c2025c01d09763f92024c01d076612ec23540319786039c5e5401d806200741d9846c803b00c400e83b108d90076016801d0092034200ec01d009312e4024401d80d63e5c38d8c1118be012c1588049097a01a400e404b80d600c438d8f971822317c0338917005a02bc04782ad073e02da00ec07f003901260548031856201ac65980310432012c7ce84ad07f100c620180a700922f9400c84890061012602480ed0c8e0a9c04840a7880601ac0538219042e388c0658613016200841c68031054e39142ca804d818a06445564031829e0d44018804d097a11aa026c081041a044c03f86ca806300c403881b30099032e03580a70432100c03380b1000f32cc42980f51b1a062c00387050fc502c601c83b8814f00e438d804b807201ac2b1858f0b8e170c2e08f651c621c24382848d009608340a284bd02fa032426e802e809700b4044839f0096334c2fb86151382053c3a48e290c76027a035c403014e013c03580fb02620ac2053c403016218fc258800b01ae0b64035845100ce130c10680fd014e03a407f880b1056032c3e387df10320ab4278821514a22ea41048ba281ff03fc4908953005e25041a08c9101aa03dc147877e81ff182415680ff137e2c2c58b8341034e19742a4868681ff288c01780f7055a0b644e38f3e81d327e45ac8b3d12a2209453784f1055a03dc40b40a7810627e416c80e9145600bc27880ff057a144c3a187410dc238a45fc87e1014e29ec44140ff89e20b6438481731efe1df43c086e10b46144c14282ad19ee31843e140fb876211a206bc0fb18ce035a07ec32b0391035e005896501ae100c04140d780d6035c03584bf18ce11a207dc06b097e11a2058c06b0153100c234406b880601aa053c067124501ae25d806a81471f3404187ce80d702c402780590026028c65984df00ea1454038404f8162020c016401d897612b4246851f097a0204106829f014e02c40278019003a044c30a806a809f12ec25684bd0a3e12341068081053e04bc05380b11f3a02a424483b9009e0e44089840505fe3c22054c01308d9029e25684bd0a3e123410684bb01020a7c0c78f9d00b2020c0168013076e029c0338fbf01aa02a46b1406b895a12f428f848d041a12ec040829f025e3e74244806b01f600640898195198503ee01280c30bea14a47e1406b803e01ac08940f980ea01c203bc3e900ed03ce1f3807681df0fac03b40eb87ea01da073c3ed00ed03961f7807681bb0f9403b40db87e601da06cc45d00ed03561e1807681a315e403b4005882e0012067c415000903260ad800480c7189c002403f8896018a019c033007d0316034824a8073002c01c405b8032016a04bc013005a078404b80b78b4a022201dc0b7007634c412b8d34807700ec24040ab8156139c04e40bf874201da05dc42d091d02de6d88d2b04b236d2055c0ab17b902d622b8076809b131c026409182020242059c15d00090186030809c805b00b4510407b805a01ea058c02d145102be0168904815b00b455c40ab805a2aca054c02d061d029e0168b1a814b00b44fe40a3805a2be2050c02d1231027e0168a36813b00b44f8409b805a23a204ac02d1465023e01689b6811300b451740838ade01da03cce95000901d623c800480e71e440024071881e001202fcc13000900de16c82d713e5001e19986290c4e0014150800703760de41be8191033210940bf813d0cb5001e02f862b06660a841388edb04f201c411a81b70c4e17ac1b28007006d01c619982a100e218a41bc81f10b5e0f343308ebc80e3017c3158333054209c476d862906a60d1c09782dd05c6070c038837914ea19cc7a640718c4e0d94781405f8c520ccc02f822d045e) (ReplayFast.packedGroup 6 0x740298007092218bc00d85e30a7e39ec045800b08d2000c04b82b3091a00c4019809900e5009601387a6800f00f400e800b0116001c04f862f00c1001e03c802d009227e403c802500b21374033801d011e01e4024800b132a250c4068007040d00b600e800b0116025a012c01d0016022c02c8b0e803b019c047802d0f8e0124037808b003a202c3e68025103213c402b401d80ce023c01687c700f2012403780350116028c041801d0076015a02dc08b08d500b603c804900de00d4016818b07ba016c0198139008100ce001804900f20f740c680a7006616c4044837b01ca3bf2044cbad03b618dc66a4033809201e41ee808f01361794247839f18e60244019405b811601e4235402d811e01e40248035005a0f7404488ff041a01cc02d80dd1b3d016e0248035011e01e401683dd011223fc039820d00b603746bd405b8092023c016808911fe00d403c811700b501ce6be80731b410226024803500f20f74001809901ca022204cc07900ed02266be8ded1b421234039c1171ac500b603c829f091a400401680e5000500b603c829f091a400402480350dee00b2037c079011200d404c807300de020c4d64073811601e4056804900e5025e0178469012e000a039c02f00e62c72056c0790112026c0268083162d026603c8089011e020c415406f8922035407b806e811300d4515403d809200f2039c0d908d2000a037c3dd1af900d603c803480af0ab41a08a51175208c410a403580ca022c052846900ae000c05a80d90112262c1568035068201240378cf71591015e033846900ae000a032c08b005d001e30282ad019a01240398095000e03dc08b803d00ca0d040ee82eb0cb9001e6be800700ee000a037c08f00f211a41598002806737b46398cce805300cc014806f1bb500ce014806f1b6e37ac0198d368023004404c898e8113025c017403789da00ba011c08919ca039c7094011804600da004c009002102ae01180de8017002c008405380a60042054c02301e902960aa8010801b008c00640a18022008c0ff409f96e6004204ec02305a1026e73a80108133008c16b40938046217a046c02302e501f6011814080df008c46a40698c42004202ac61f002101363078010807f1834008403d804626fa01ac023149900c60118350804f008c154402580461f7a00ec0230fc1006e3128010802b2c5c2778b0a8007004425f80110986004400e80490976005400180251bee31cc04840038022008c25d801d0c1a055400d8625000602546fb809117320dec0b380691b45006e00884bb0092007400ac07300360054058401d803a12346f880db02123342012c01100920f0425d801b0ad203846ff401d9bee03742468df08037006c03c802505ee012400e83c1091a013200ec0110976008c00e8da3004a006c17b8115037e063405440258da2007603c801b01a601040cb84a50782063c00e805e8037004425f81150036009c0128e9d1ac9009e00884b10022008c08a818f004e006c6d18c69097612fc5cc88c500fa05f4633803d03ce016415e4027802212fc74e401b8022006c308811518d2009c0c4818b060e02347bb807c804f0044241801b802212ec0088023022a06240c6818b1afe37fc6f38027173212dc200801b1bed009e08a8d3f0062009c01a806f080e37c2018c0231a7e04540c58de7037e058401f80010446089c6dc8ddf006200cc13f87450266380201fc1891afe04540c58de705be0a240c38d97017206346ff837b1be201546dc822d139e2d9c200803f1bed015616f805501260dfc1c086c71bee392c20083d70922040a04bc0d91d4102560248fa0811f130c008408b8976004203cc4bf0021014618e8010807300e403b8050807333b467484cf196d008e008832b0045000e008800b0005008e01c802280d7007c29282ec804700445c385e5097e130c0118e9d091d008e0088b870bca123c008808b0632008c1958e4100f212fc09284c309760cfc13b82ed06aa043405e801300d62ecc0cc800e811700440458023170e178c2f28e4106560c6403c84bf024a130c32183770c66123c29d827706aa0bb2045c011170e17941958e41097e12ec02483dd011e0a9c238808b0081023e0088b870bca39041958319097e022c3d3402380220cac011407980220cac03c408981b60374675408181d6039403b8ce0801f01ec007808101b601460288cb8810338542678d98801f03ac072800e80f701ec07580e519cd01ee67880db1c2d01e600880790c8618942f2848f01da0ccc19481b106ee0df40c886f3030101e6008832b0073004425d84bf06321d3c2618c73039211a40248e7b00f2024401c4079999e001c04840618022000c5c2404f802218345b982431ef100ee40d882f09e227e200ac0151d4e208a00ac4f5002900e60758df6805b037406d8cce802b13bc4044013802212fc005846880230ac400880610972004c04a809d0132137c03a84bd0102004400a8063173a12e419c858b17fe145c290807900be086c0c78b911f2612340378044802b019c06282b1005a03240168039002201d402f808f002a18cc0c68e908073004401d8f01019a077401c80a105861b9433380c10136027404a807b052a02642df403b805a01d401d80b3011d00ee0868010805b137c04e401181820184056802d067a004417280aa8023)))) (q (q (ReplayFast.packedGroup 4 0x1e4235805103160634002837b19661ccc2448071001a00dc0c38039001e039c70d400580020144033803f000a0b9407880030272028405d40058002051c0c38b99000a000a003c0510001000e04080228003022c024808f00f2001c00185350002019c0234007800218a40044003805e01e4003800b00262dc4001400780f200040338019000e011c63580370029001e0008067000d0066000806704e6001e0318046800301e40478001014a002c0038067013601345b2811300d60a8c3d340018092023c000400f81d600e2002c3c10e66003c0024001800e044c00c801b0c620a4c04380070226008400f801b0c62030c0ca805d008601542fa80010d7a063c7c58189052614a42d7801d0c5e2ed413a821f0ac601e41eb401d80420064003805d0086009c0428fa50d1a2d840144001800e044c010801f003601540ca805d018606247c5801d043a16c471a80008037001c0898021003e06240ca8f8b003a006c01f821d0b620f7c000c0010a8e02346f58ccb1abe378c6ce844d051600ac08e806c803b0124003807916c9001e03c801d0016022c234801d004a027c31785290a76001c2488733003a009401680070922013c1118040804b023c00e802d03ee002c01289cf005b00740298079005a321c2a1808f043a31da016c08f00f2) (ReplayFast.packedGroup 3 0x1ec024803100ca004c04780090bd617bc2f9848900ea11ec0058b99000232645d9801108aa02ac05a8b528017002c0008c9908aa0032004c08f00ca006c004807d003e012c00181a1091a024c007818f02fa0dc4382400f802e003c022401f811e007663980ba8013023c0328031001231cc00640098012012a00dc0130092019c1e080a901e1002600c850f0012383200cce0b01ce336a00bc04b002e0b3a00ac4e3002100061148000802701a4000400f80ee03ac653400581160012006c00d01ca0374705400d9c0e01dc702400b8016039406d8cda8017381c0758cd6800b0124002400980ee039c67840058002)) (q (ReplayFast.packedGroup 2 0x27fa000c0790001002600a80648007018c07c831f0845000602d808f00ca142c024800104e601d400e804900260004032850b04e6018c005808f032e00c4001804b091a002403e85110031002e03380f0801301d4247809518e6003a000c0490026019401880090bd617bc2f9848900ea11ec005809d09da) (q (ReplayFast.packedGroup 1 0x240c6807907ba000c00684ef030e017a001c00100ca01240c6800900ce001401883dd0016004c00684ed0005003603f8e0d06f60374704400b8092) (ReplayFast.packedGroup 0 0x7009200c40328001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33009 : (runProg 6 (evenMask 217) (s33009,get4 s33009 0) p33009).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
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
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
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
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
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
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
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
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h28 h29 h30 h46 h52 h64 h79 h84 h93 h102 h106 h108 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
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
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s33009 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4856 u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z908,(R (R Z5559 u29 29) u93 93),Z908,Z908⟩,⟨(R u108 Z1853 108),Z6296,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u57 Z3029 57),(R Z7762 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z270,Z4985,Z270,Z270⟩,⟨(R u7 Z1139 7),(R Z5656 u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2123 121),Z6632,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3376⟩,⟨⟨(R Z518 u15 15),Z5293,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1384,Z5791,Z1384,Z1384⟩,⟨Z2428,(R Z6891 u28 28),Z2428,Z2428⟩,Z3616⟩,⟨⟨(R Z702 u110 110),(R Z5453 u127 127),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u1 Z1663 1),Z5984,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2735,(R Z7254 u28 28),Z2735,Z2735⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4887,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z998 84),(R (R Z5575 u29 29) u93 93),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R (R Z1919 u69 69) u102 102) u103 103),Z6368,(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R (R Z1919 u69 69) u102 102) u103 103)⟩,(R u108 Z3107 108)⟩,⟨⟨(R u7 Z336 7),(R Z5007 u102 102),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1219 84),Z5691,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 Z2222 108),Z6732,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3428⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z5346,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1432,Z5817,Z1432,Z1432⟩,⟨(R u108 Z2499 108),(R Z6936 u28 28),(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3665⟩,⟨⟨Z771,Z5485,Z771,Z771⟩,⟨Z1724,Z6056,Z1724,Z1724⟩,⟨Z2836,(R Z7446 u28 28),Z2836,Z2836⟩,(R Z4467 u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4944,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1027,Z5596,Z1027,Z1027⟩,⟨(R u7 Z1986 7),Z6452,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u65 Z422 65),Z5039,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5707 u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 (R u106 Z2283 106) 108),Z6788,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,Z3498⟩,⟨⟨(R u108 Z588 108),Z5384,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1560,(R Z5842 u127 127),Z1560,Z1560⟩,⟨(R Z2611 u122 122),(R Z6998 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3758⟩,⟨⟨Z811,(R (R Z5513 u29 29) u93 93),Z811,Z811⟩,⟨Z1771,Z6136,Z1771,Z1771⟩,⟨Z2907,(R Z7578 u28 28),Z2907,Z2907⟩,(R Z4750 u127 127)⟩⟩,⟨⟨⟨Z163,(R (R Z4967 u29 29) u93 93),Z163,Z163⟩,⟨Z1105,Z5629,Z1105,Z1105⟩,⟨Z2053,Z6532,Z2053,Z2053⟩,Z3327⟩,⟨⟨Z477,(R (R (R Z5224 u29 29) u93 93) u102 102),Z477,Z477⟩,⟨Z1360,(R Z5735 u102 102),Z1360,Z1360⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6856,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3564⟩,⟨⟨Z652,(R (R Z5423 u29 29) u93 93),Z652,Z652⟩,⟨Z1635,(R Z5861 u127 127),Z1635,Z1635⟩,⟨(R Z2661 u116 116),(R Z7129 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3830⟩,⟨⟨Z882,(R (R Z5530 u29 29) u93 93),Z882,Z882⟩,⟨Z1818,Z6216,Z1818,Z1818⟩,⟨(R u121 Z2954 121),(R Z7733 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4869,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z917,(R (R Z5563 u29 29) u93 93),Z917,Z917⟩,⟨(R u108 Z1862 108),(R Z6312 u28 28),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u57 Z3033 57),Z7773,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z4989,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u7 Z1146 7),(R Z5660 u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6656,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,Z3384⟩,⟨⟨(R u79 Z526 79),(R (R Z5327 u29 29) u93 93),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1391,(R Z5795 u127 127),Z1391,Z1391⟩,⟨(R (R Z2448 u103 103) u127 127),Z6895,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,Z3633⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R Z5459 u102 102),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R u1 Z1678 1),Z6000,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u126 Z2813 126),Z7272,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R Z4199 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4892,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1004 84),(R (R Z5579 u29 29) u93 93),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z6392,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,(R u126 Z3195 126)⟩,⟨⟨(R u7 Z340 7),(R (R Z5011 u102 102) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1232 u72 72) u87 87),Z5695,(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨Z2233,Z6743,Z2233,Z2233⟩,Z3441⟩,⟨⟨Z574,Z5354,Z574,Z574⟩,⟨(R u84 Z1437 84),(R Z5822 u127 127),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u121 Z2535 121),(R Z6949 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3690⟩,⟨⟨(R Z779 u15 15),(R Z5490 u117 117),(R Z779 u15 15),(R Z779 u15 15)⟩,⟨(R Z1738 u42 42),Z6076,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2850,Z7453,Z2850,Z2850⟩,Z4621⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4949,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1049 u29 29),(R Z5602 u102 102),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u7 Z1993 7),Z6468,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u65 Z431 65),Z5045,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1322,(R Z5722 u102 102),Z1322,Z1322⟩,⟨(R u46 Z2297 46),Z6818,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3505⟩,⟨⟨(R u108 Z592 108),Z5397,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R (R Z1577 u15 15) u29 29),(R Z5847 u117 117),(R (R Z1577 u15 15) u29 29),(R (R Z1577 u15 15) u29 29)⟩,⟨(R u52 Z2620 52),Z7044,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3775⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5517 u29 29) u93 93) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1788,Z6168,Z1788,Z1788⟩,⟨Z2920,(R Z7591 u28 28),Z2920,Z2920⟩,Z4794⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4972 u29 29) u93 93),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1118,Z5635,Z1118,Z1118⟩,⟨(R (R Z2077 u102 102) u103 103),(R Z6552 u28 28),(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,Z3337⟩,⟨⟨(R u106 Z482 106),(R (R Z5233 u29 29) u93 93),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R Z1364 u28 28),(R Z5740 u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u46 (R Z2370 u42 42) 46),Z6863,(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,Z3570⟩,⟨⟨Z657,(R (R (R Z5427 u29 29) u93 93) u117 117),Z657,Z657⟩,⟨Z1642,(R Z5867 u127 127),Z1642,Z1642⟩,⟨Z2665,Z7158,Z2665,Z2665⟩,Z3859⟩,⟨⟨(R u84 Z892 84),(R (R (R Z5536 u29 29) u93 93) u102 102),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u52 Z1824 52),Z6240,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u121 Z2958 121),(R Z7738 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4837 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4876,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z942 u20 20),(R (R Z5567 u29 29) u93 93),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1876,Z6328,Z1876,Z1876⟩,⟨(R u121 Z3048 121),Z7788,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4995,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1184,Z5673,Z1184,Z1184⟩,⟨Z2189,Z6688,Z2189,Z2189⟩,Z3390⟩,⟨⟨(R u79 Z538 79),(R (R Z5334 u29 29) u93 93),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u84 Z1422 84),Z5800,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u46 Z2469 46),(R Z6907 u28 28),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3644⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z5473,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R u65 Z1695 65),Z6020,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2826,Z7300,Z2826,Z2826⟩,(R (R (R Z4377 u29 29) u93 93) u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4901,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1013 84),(R (R (R (R Z5583 u29 29) u93 93) u117 117) u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1931,(R Z6412 u28 28),Z1931,Z1931⟩,(R u126 Z3203 126)⟩,⟨⟨(R u7 Z344 7),Z5029,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1270 121),Z5699,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6759,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,Z3447⟩,⟨⟨(R u108 Z579 108),Z5361,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u126 Z1541 126),Z5829,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2548 121),Z6975,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3716⟩,⟨⟨(R u79 Z787 79),(R Z5502 u127 127),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u106 Z1752 106),Z6104,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),Z7505,(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩,Z4739⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4955 u102 102),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z5617,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z2030,Z6492,Z2030,Z2030⟩,Z3319⟩,⟨⟨Z452,Z5054,Z452,Z452⟩,⟨(R Z1337 u122 122),(R Z5726 u102 102),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2336,(R Z6843 u28 28),Z2336,Z2336⟩,Z3521⟩,⟨⟨(R (R Z620 u15 15) u29 29),Z5403,(R (R Z620 u15 15) u29 29),(R (R Z620 u15 15) u29 29)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R Z5851 u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨Z2651,Z7061,Z2651,Z2651⟩,Z3799⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5521 u29 29) u93 93) u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1794,Z6184,Z1794,Z1794⟩,⟨(R Z2927 u116 116),(R Z7633 u28 28),(R Z2927 u116 116),(R Z2927 u116 116)⟩,(R (R Z4813 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4976 u29 29) u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1124,(R Z5642 u127 127),Z1124,Z1124⟩,⟨(R (R Z2081 u72 72) u103 103),Z6576,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,Z3352⟩,⟨⟨(R u106 Z486 106),Z5253,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨Z1370,(R Z5744 u102 102),Z1370,Z1370⟩,⟨Z2407,Z6875,Z2407,Z2407⟩,Z3577⟩,⟨⟨Z680,Z5431,Z680,Z680⟩,⟨Z1652,(R Z5872 u127 127),Z1652,Z1652⟩,⟨(R u52 Z2671 52),(R Z7217 u28 28),(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3864⟩,⟨⟨Z899,(R (R (R Z5540 u29 29) u93 93) u102 102),Z899,Z899⟩,⟨Z1831,(R Z6256 u28 28),Z1831,Z1831⟩,⟨(R u121 Z2962 121),(R Z7743 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4846⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4883,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z952 84),(R (R (R Z5571 u29 29) u93 93) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1893,Z6352,Z1893,Z1893⟩,⟨(R Z3069 u127 127),Z7818,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 Z313 7),Z4999,(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R Z1205 u20 20),(R Z5683 u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2214 u44 44),Z6716,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3422⟩,⟨⟨Z548,(R (R Z5338 u29 29) u93 93),Z548,Z548⟩,⟨Z1427,(R Z5810 u127 127),Z1427,Z1427⟩,⟨(R u108 Z2487 108),(R Z6922 u28 28),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3651⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z5481,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R u65 Z1703 65),Z6040,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2830,Z7372,Z2830,Z2830⟩,(R (R (R Z4407 u29 29) u93 93) u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4930,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5587 u102 102),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u46 Z1939 46),Z6428,(R u46 Z1939 46),(R u46 Z1939 46)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u1 Z398 1),(R Z5035 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1282 u93 93),(R Z5703 u117 117),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 (R u106 Z2279 106) 108),Z6774,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,Z3471⟩,⟨⟨Z583,(R Z5367 u102 102),Z583,Z583⟩,⟨(R u126 Z1546 126),(R Z5836 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6993 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3753⟩,⟨⟨(R u79 Z794 79),(R Z5507 u127 127),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1761 u102 102),Z6120,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u52 Z2885 52),(R Z7526 u28 28),(R u52 Z2885 52),(R u52 Z2885 52)⟩,Z4746⟩⟩,⟨⟨⟨Z141,Z4961,Z141,Z141⟩,⟨Z1079,Z5625,Z1079,Z1079⟩,⟨Z2042,Z6508,Z2042,Z2042⟩,Z3323⟩,⟨⟨(R u106 Z470 106),Z5214,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1341,(R (R Z5731 u102 102) u127 127),Z1341,Z1341⟩,⟨(R Z2346 u110 110),Z6849,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3547⟩,⟨⟨(R u79 Z626 79),(R (R Z5418 u29 29) u93 93),(R u79 Z626 79),(R u79 Z626 79)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5856 u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2657,Z7075,Z2657,Z2657⟩,Z3823⟩,⟨⟨(R u65 Z856 65),(R (R Z5526 u29 29) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1814 u67 67) u103 103),Z6200,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u57 Z2941 57),Z7652,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R (R Z4822 u29 29) u93 93) u117 117)⟩⟩,⟨⟨⟨Z247,(R Z4980 u102 102),Z247,Z247⟩,⟨Z1128,(R Z5648 u117 117),Z1128,Z1128⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6600,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3359⟩,⟨⟨Z509,(R Z5284 u127 127),Z509,Z509⟩,⟨Z1377,(R Z5750 u102 102),Z1377,Z1377⟩,⟨Z2418,Z6887,Z2418,Z2418⟩,Z3610⟩,⟨⟨Z689,Z5446,Z689,Z689⟩,⟨Z1656,Z5968,Z1656,Z1656⟩,⟨(R u52 Z2678 52),(R Z7248 u28 28),(R u52 Z2678 52),(R u52 Z2678 52)⟩,Z3880⟩,⟨⟨(R u84 Z904 84),(R (R Z5554 u29 29) u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1845,Z6272,Z1845,Z1845⟩,⟨(R u57 Z3019 57),(R Z7753 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4851 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4857 u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z909,(R (R Z5560 u29 29) u93 93),Z909,Z909⟩,⟨(R u108 Z1855 108),Z6300,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u57 Z3030 57),(R Z7767 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z290,Z4986,Z290,Z290⟩,⟨(R u7 Z1141 7),(R Z5657 u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2125 121),Z6636,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3378⟩,⟨⟨(R Z519 u15 15),Z5295,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1388,(R Z5792 u117 117),Z1388,Z1388⟩,⟨(R u79 Z2431 79),Z6892,(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3619⟩,⟨⟨(R Z703 u110 110),(R Z5456 u102 102),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u1 Z1666 1),Z5988,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7256 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4888 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z999 84),(R (R (R Z5576 u29 29) u93 93) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),Z6372,(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117)⟩,(R u108 Z3116 108)⟩,⟨⟨(R u7 Z337 7),(R (R Z5008 u102 102) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1221 84),(R Z5692 u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u108 Z2223 108),Z6733,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3430⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z5347,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1433,Z5818,Z1433,Z1433⟩,⟨(R Z2504 u110 110),Z6937,(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3670⟩,⟨⟨Z774,(R Z5487 u127 127),Z774,Z774⟩,⟨(R Z1734 u42 42),Z6060,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2837,(R Z7448 u28 28),Z2837,Z2837⟩,Z4485⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4945,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1044 u29 29),(R Z5597 u127 127),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1987 7),(R Z6456 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u65 Z427 65),Z5040,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5717 u102 102),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u106 Z2284 106) 108),Z6794,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,Z3500⟩,⟨⟨Z589,Z5387,Z589,Z589⟩,⟨Z1562,Z5844,Z1562,Z1562⟩,⟨(R (R Z2612 u116 116) u122 122),Z7001,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3759⟩,⟨⟨(R u1 Z814 1),(R (R Z5514 u29 29) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1773,Z6144,Z1773,Z1773⟩,⟨Z2912,(R Z7588 u28 28),Z2912,Z2912⟩,Z4779⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z4968 u29 29) u93 93) u102 102),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1108,(R Z5631 u127 127),Z1108,Z1108⟩,⟨Z2054,(R Z6536 u28 28),Z2054,Z2054⟩,Z3328⟩,⟨⟨Z478,(R (R Z5227 u29 29) u93 93),Z478,Z478⟩,⟨Z1361,(R Z5736 u102 102),Z1361,Z1361⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6857,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3566⟩,⟨⟨Z653,(R (R Z5424 u29 29) u93 93),Z653,Z653⟩,⟨Z1637,(R Z5863 u117 117),Z1637,Z1637⟩,⟨(R Z2662 u116 116),(R Z7130 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3835⟩,⟨⟨Z884,(R (R (R Z5531 u29 29) u93 93) u127 127),Z884,Z884⟩,⟨Z1819,Z6224,Z1819,Z1819⟩,⟨(R u121 Z2955 121),(R Z7734 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4834 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4870,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z938 u20 20),(R (R Z5564 u29 29) u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1867 u116 116),Z6316,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u57 Z3034 57),Z7777,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R Z4990 u127 127),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u7 Z1148 7),(R Z5661 u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6664,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,Z3385⟩,⟨⟨Z529,(R (R Z5328 u29 29) u93 93),Z529,Z529⟩,⟨Z1392,Z5796,Z1392,Z1392⟩,⟨Z2454,Z6896,Z2454,Z2454⟩,Z3635⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R Z5461 u102 102),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R u65 Z1689 65),Z6004,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2816 126),Z7278,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4319⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4893 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1007 84),(R (R (R Z5580 u29 29) u93 93) u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1925,Z6400,Z1925,Z1925⟩,(R u126 Z3197 126)⟩,⟨⟨(R u7 Z341 7),Z5022,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1235,Z5696,Z1235,Z1235⟩,⟨Z2241,(R Z6754 u28 28),Z2241,Z2241⟩,Z3443⟩,⟨⟨Z575,Z5356,Z575,Z575⟩,⟨(R u84 Z1438 84),Z5826,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u121 Z2541 121),Z6952,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3691⟩,⟨⟨(R Z780 u15 15),Z5491,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u106 Z1740 106),Z6080,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z7469,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,Z4649⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4951 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1070 u69 69) u87 87) u93 93),(R Z5603 u102 102),(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨(R u7 Z1995 7),Z6472,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z3315 u127 127)⟩,⟨⟨Z436,(R Z5046 u127 127),Z436,Z436⟩,⟨Z1328,(R Z5723 u102 102),Z1328,Z1328⟩,⟨(R u46 Z2299 46),(R Z6839 u28 28),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3506⟩,⟨⟨Z593,Z5398,Z593,Z593⟩,⟨(R Z1578 u15 15),(R Z5848 u117 117),(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨(R u52 Z2623 52),Z7048,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3776⟩,⟨⟨(R u65 Z843 65),(R (R Z5518 u29 29) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1789,Z6172,Z1789,Z1789⟩,⟨Z2924,(R Z7592 u28 28),Z2924,Z2924⟩,(R (R Z4799 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4973 u29 29) u93 93),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1119,Z5636,Z1119,Z1119⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),(R Z6560 u28 28),(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,Z3339⟩,⟨⟨Z483,(R (R (R Z5234 u29 29) u93 93) u127 127),Z483,Z483⟩,⟨(R Z1365 u28 28),(R Z5741 u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2401,Z6864,Z2401,Z2401⟩,Z3572⟩,⟨⟨Z663,(R (R Z5428 u29 29) u93 93),Z663,Z663⟩,⟨Z1646,(R Z5868 u127 127),Z1646,Z1646⟩,⟨(R u52 Z2667 52),(R Z7178 u28 28),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3860⟩,⟨⟨(R u84 Z894 84),(R (R (R Z5537 u29 29) u93 93) u102 102),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1825,Z6244,Z1825,Z1825⟩,⟨(R u121 Z2959 121),(R Z7740 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4838 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4880,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z943,(R (R (R Z5568 u29 29) u93 93) u117 117),Z943,Z943⟩,⟨Z1879,Z6332,Z1879,Z1879⟩,⟨(R u121 Z3058 121),Z7798,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4996,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1196,Z5677,Z1196,Z1196⟩,⟨Z2207,Z6708,Z2207,Z2207⟩,Z3413⟩,⟨⟨(R Z543 u67 67),(R (R Z5335 u29 29) u93 93),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1424,(R Z5801 u127 127),Z1424,Z1424⟩,⟨(R (R Z2479 u44 44) u64 64),Z6909,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3645⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z5474,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u65 Z1698 65),Z6028,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2827,Z7302,Z2827,Z2827⟩,(R (R (R Z4379 u29 29) u93 93) u102 102)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4923 u29 29) u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1017 84),(R (R Z5584 u29 29) u93 93),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u46 Z1933 46),Z6416,(R u46 Z1933 46),(R u46 Z1933 46)⟩,(R u126 Z3208 126)⟩,⟨⟨Z387,Z5030,Z387,Z387⟩,⟨(R u121 Z1271 121),Z5700,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6764,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,Z3449⟩,⟨⟨Z580,(R Z5362 u127 127),Z580,Z580⟩,⟨(R u126 Z1542 126),(R Z5831 u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2556 u117 117),(R Z6982 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3719⟩,⟨⟨(R u79 Z788 79),(R Z5503 u117 117),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u106 Z1753 106),Z6108,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R Z7512 u28 28),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127)⟩,(R Z4740 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4958,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),Z5618,(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨Z2035,(R Z6496 u28 28),Z2035,Z2035⟩,Z3320⟩,⟨⟨Z461,(R Z5056 u127 127),Z461,Z461⟩,⟨(R Z1338 u122 122),(R Z5727 u102 102),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R Z2342 u110 110),(R Z6845 u28 28),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3524⟩,⟨⟨(R Z621 u15 15),(R Z5407 u127 127),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1606,(R Z5852 u127 127),Z1606,Z1606⟩,⟨Z2652,Z7063,Z2652,Z2652⟩,Z3800⟩,⟨⟨(R u65 Z851 65),(R (R Z5523 u29 29) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1799,Z6188,Z1799,Z1799⟩,⟨Z2928,Z7636,Z2928,Z2928⟩,(R (R Z4814 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4977 u29 29) u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1125,(R Z5643 u117 117),Z1125,Z1125⟩,⟨Z2083,Z6580,Z2083,Z2083⟩,Z3353⟩,⟨⟨Z487,Z5277,Z487,Z487⟩,⟨Z1372,(R Z5745 u102 102),Z1372,Z1372⟩,⟨Z2412,Z6884,Z2412,Z2412⟩,Z3579⟩,⟨⟨Z681,(R Z5439 u117 117),Z681,Z681⟩,⟨Z1653,Z5956,Z1653,Z1653⟩,⟨(R u52 Z2672 52),(R Z7228 u28 28),(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3866⟩,⟨⟨(R u84 Z901 84),(R (R (R (R Z5541 u29 29) u93 93) u102 102) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u52 Z1834 52),Z6260,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u121 Z2963 121),(R Z7745 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4884,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z958,(R (R Z5572 u29 29) u93 93),Z958,Z958⟩,⟨Z1894,Z6356,Z1894,Z1894⟩,⟨Z3071,Z7824,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z316 7),Z5000,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1206,Z5685,Z1206,Z1206⟩,⟨(R u108 Z2217 108),Z6717,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3424⟩,⟨⟨Z551,(R (R (R Z5339 u29 29) u93 93) u127 127),Z551,Z551⟩,⟨(R u84 Z1428 84),Z5814,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2489,Z6923,Z2489,Z2489⟩,Z3656⟩,⟨⟨(R u79 Z754 79),Z5482,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u65 Z1704 65),Z6044,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2831,(R Z7413 u28 28),Z2831,Z2831⟩,(R (R Z4415 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4940,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5589,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R Z1947 u54 54),Z6432,(R Z1947 u54 54),(R Z1947 u54 54)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u65 Z415 65),Z5036,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1288,(R (R Z5704 u117 117) u127 127),Z1288,Z1288⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z6783 u28 28),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,Z3472⟩,⟨⟨(R u108 Z585 108),(R Z5368 u102 102),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R Z1547 u93 93),(R Z5837 u127 127),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z6994 u28 28),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3754⟩,⟨⟨Z796,(R (R Z5509 u29 29) u93 93),Z796,Z796⟩,⟨Z1765,Z6124,Z1765,Z1765⟩,⟨Z2888,(R Z7528 u28 28),Z2888,Z2888⟩,(R Z4747 u117 117)⟩⟩,⟨⟨⟨Z152,(R Z4962 u117 117),Z152,Z152⟩,⟨Z1082,Z5626,Z1082,Z1082⟩,⟨Z2044,Z6512,Z2044,Z2044⟩,Z3324⟩,⟨⟨Z472,Z5216,Z472,Z472⟩,⟨Z1353,(R Z5732 u102 102),Z1353,Z1353⟩,⟨Z2347,Z6851,Z2347,Z2347⟩,Z3548⟩,⟨⟨(R u79 Z629 79),(R (R Z5419 u29 29) u93 93),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5857 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2658,Z7077,Z2658,Z2658⟩,Z3824⟩,⟨⟨Z859,(R (R Z5527 u29 29) u93 93),Z859,Z859⟩,⟨(R Z1815 u67 67),Z6204,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u57 Z2946 57),(R Z7688 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4824 u29 29) u93 93)⟩⟩,⟨⟨⟨Z267,Z4982,Z267,Z267⟩,⟨(R u7 Z1132 7),(R (R Z5649 u117 117) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6608,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3372⟩,⟨⟨(R Z514 u15 15),Z5285,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1378,(R (R Z5751 u102 102) u127 127),Z1378,Z1378⟩,⟨(R Z2423 u15 15),Z6888,(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3613⟩,⟨⟨Z692,Z5447,Z692,Z692⟩,⟨Z1657,Z5972,Z1657,Z1657⟩,⟨(R u52 Z2680 52),(R Z7249 u28 28),(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3881⟩,⟨⟨(R u84 Z905 84),(R (R Z5556 u29 29) u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u108 Z1846 108),Z6276,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u57 Z3020 57),(R Z7754 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4852 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4858 u102 102) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z910,(R (R Z5561 u29 29) u93 93),Z910,Z910⟩,⟨Z1857,Z6304,Z1857,Z1857⟩,⟨(R u57 Z3031 57),Z7769,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R Z4987 u117 117),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u7 Z1143 7),(R Z5658 u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2126 121),Z6644,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3380⟩,⟨⟨Z522,Z5310,Z522,Z522⟩,⟨Z1389,Z5793,Z1389,Z1389⟩,⟨(R u79 Z2434 79),Z6893,(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3620⟩,⟨⟨(R Z704 u110 110),(R Z5457 u102 102),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u1 Z1672 1),(R Z5992 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7266,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4003⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4889,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u84 Z1001 84),(R (R (R Z5577 u29 29) u93 93) u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),Z6376,(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117)⟩,(R (R Z3119 u116 116) u122 122)⟩,⟨⟨(R u7 Z338 7),(R Z5009 u102 102),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1223,Z5693,Z1223,Z1223⟩,⟨(R u108 Z2224 108),(R Z6738 u28 28),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3433⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z5349,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u84 Z1434 84),Z5820,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u57 Z2512 57),Z6939,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3674⟩,⟨⟨Z775,Z5488,Z775,Z775⟩,⟨Z1735,(R Z6064 u28 28),Z1735,Z1735⟩,⟨Z2839,(R Z7450 u28 28),Z2839,Z2839⟩,Z4487⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4946,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1046,(R Z5600 u102 102),Z1046,Z1046⟩,⟨(R u7 Z1990 7),Z6460,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u65 Z428 65),(R Z5041 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1319,(R Z5718 u102 102),Z1319,Z1319⟩,⟨(R u108 Z2293 108),Z6795,(R u108 Z2293 108),(R u108 Z2293 108)⟩,Z3501⟩,⟨⟨(R u108 Z590 108),Z5390,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1571,Z5845,Z1571,Z1571⟩,⟨Z2613,Z7017,Z2613,Z2613⟩,Z3762⟩,⟨⟨(R u1 Z817 1),(R (R Z5515 u29 29) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1782,Z6148,Z1782,Z1782⟩,⟨Z2913,(R Z7589 u28 28),Z2913,Z2913⟩,Z4782⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4970 u29 29) u93 93),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1114,Z5632,Z1114,Z1114⟩,⟨Z2055,(R Z6544 u28 28),Z2055,Z2055⟩,Z3333⟩,⟨⟨(R u106 Z479 106),(R (R Z5228 u29 29) u93 93),(R u106 Z479 106),(R u106 Z479 106)⟩,⟨(R Z1362 u28 28),(R (R Z5737 u102 102) u127 127),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6858,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3568⟩,⟨⟨Z654,(R (R Z5425 u29 29) u93 93),Z654,Z654⟩,⟨Z1638,(R Z5864 u117 117),Z1638,Z1638⟩,⟨(R Z2663 u116 116),(R Z7132 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3854⟩,⟨⟨(R Z887 u20 20),(R (R (R Z5534 u29 29) u93 93) u102 102),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u52 Z1821 52),Z6232,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u121 Z2956 121),(R Z7735 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4873,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z940 u20 20),(R (R (R Z5565 u29 29) u93 93) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1871,Z6320,Z1871,Z1871⟩,⟨(R u121 Z3046 121),Z7779,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R Z4991 u102 102),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u7 Z1149 7),(R (R Z5662 u102 102) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6672,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,Z3386⟩,⟨⟨(R u79 Z531 79),(R (R (R Z5329 u29 29) u93 93) u102 102),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1393,Z5797,Z1393,Z1393⟩,⟨(R u46 Z2458 46),Z6898,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3641⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R Z5462 u102 102),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R u65 Z1692 65),Z6008,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2821 u102 102) u117 117),(R Z7297 u28 28),(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩,(R Z4367 u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4896,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1008 84),(R (R (R Z5581 u29 29) u93 93) u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u46 Z1926 46),Z6404,(R u46 Z1926 46),(R u46 Z1926 46)⟩,(R u126 Z3199 126)⟩,⟨⟨(R u7 Z342 7),Z5026,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1239 57),(R Z5697 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6755,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,Z3445⟩,⟨⟨(R u108 Z576 108),Z5358,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1443,(R Z5827 u127 127),Z1443,Z1443⟩,⟨(R u121 Z2542 121),(R Z6961 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3692⟩,⟨⟨(R Z783 u15 15),(R Z5498 u127 127),(R Z783 u15 15),(R Z783 u15 15)⟩,⟨Z1741,Z6092,Z1741,Z1741⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),(R Z7491 u28 28),(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,Z4651⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4952 u29 29) u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z5605 u102 102),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R u7 Z1996 7),Z6476,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3317⟩,⟨⟨Z440,Z5049,Z440,Z440⟩,⟨Z1331,(R (R Z5724 u102 102) u127 127),Z1331,Z1331⟩,⟨(R u46 Z2304 46),(R Z6840 u28 28),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3517⟩,⟨⟨Z599,Z5400,Z599,Z599⟩,⟨(R (R Z1579 u15 15) u29 29),(R (R Z5849 u117 117) u127 127),(R (R Z1579 u15 15) u29 29),(R (R Z1579 u15 15) u29 29)⟩,⟨Z2629,(R Z7058 u28 28),Z2629,Z2629⟩,Z3778⟩,⟨⟨(R u65 Z845 65),(R (R Z5519 u29 29) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1790,Z6176,Z1790,Z1790⟩,⟨(R Z2925 u116 116),(R Z7594 u28 28),(R Z2925 u116 116),(R Z2925 u116 116)⟩,Z4807⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z4974 u29 29) u93 93),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1121,(R Z5637 u127 127),Z1121,Z1121⟩,⟨(R (R (R Z2079 u72 72) u102 102) u103 103),(R Z6568 u28 28),(R (R (R Z2079 u72 72) u102 102) u103 103),(R (R (R Z2079 u72 72) u102 102) u103 103)⟩,Z3341⟩,⟨⟨(R u106 Z484 106),Z5239,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R Z1366 u28 28),(R (R Z5742 u102 102) u127 127),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2402,Z6866,Z2402,Z2402⟩,Z3574⟩,⟨⟨(R u46 Z665 46),(R (R Z5429 u29 29) u93 93),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1649,(R Z5869 u117 117),Z1649,Z1649⟩,⟨(R u52 Z2668 52),(R Z7192 u28 28),(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3861⟩,⟨⟨Z895,(R (R (R (R Z5538 u29 29) u93 93) u102 102) u117 117),Z895,Z895⟩,⟨(R u52 Z1828 52),Z6248,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u121 Z2960 121),(R Z7741 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4842⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4881,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z945 84),(R (R Z5569 u29 29) u93 93),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1885,Z6340,Z1885,Z1885⟩,⟨(R u121 Z3059 121),Z7803,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4997,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1197,(R Z5679 u127 127),Z1197,Z1197⟩,⟨(R Z2212 u44 44),Z6713,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3415⟩,⟨⟨Z546,(R (R (R Z5336 u29 29) u93 93) u117 117),Z546,Z546⟩,⟨(R u84 Z1425 84),Z5805,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u108 Z2485 108),Z6911,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3647⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z5478,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R u65 Z1700 65),Z6032,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2828,(R Z7322 u28 28),Z2828,Z2828⟩,(R (R Z4389 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4925,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R (R Z5585 u29 29) u93 93) u127 127),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u46 Z1935 46),Z6420,(R u46 Z1935 46),(R u46 Z1935 46)⟩,(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩,⟨⟨(R u1 Z389 1),Z5031,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1276 121),(R Z5701 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2273 108),Z6771,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3469⟩,⟨⟨(R u108 Z581 108),(R Z5365 u102 102),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u126 Z1544 126),(R Z5832 u117 117),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2560,Z6985,Z2560,Z2560⟩,Z3742⟩,⟨⟨(R u79 Z790 79),(R (R Z5505 u117 117) u127 127),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1754,Z6112,Z1754,Z1754⟩,⟨Z2878,Z7515,Z2878,Z2878⟩,Z4744⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4959,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1076,Z5619,Z1076,Z1076⟩,⟨Z2036,Z6500,Z2036,Z2036⟩,Z3321⟩,⟨⟨(R Z462 u42 42),(R (R Z5208 u29 29) u93 93),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1339 u122 122),(R (R Z5728 u102 102) u117 117),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R Z2344 u110 110),(R Z6847 u28 28),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3545⟩,⟨⟨(R (R Z623 u15 15) u29 29),Z5409,(R (R Z623 u15 15) u29 29),(R (R Z623 u15 15) u29 29)⟩,⟨Z1614,Z5854,Z1614,Z1614⟩,⟨Z2655,(R Z7072 u28 28),Z2655,Z2655⟩,Z3803⟩,⟨⟨(R u65 Z853 65),(R (R Z5524 u29 29) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1805,Z6192,Z1805,Z1805⟩,⟨(R Z2929 u116 116),(R Z7645 u28 28),(R Z2929 u116 116),(R Z2929 u116 116)⟩,(R (R Z4819 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4978 u29 29) u93 93) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1126,Z5644,Z1126,Z1126⟩,⟨(R u57 Z2095 57),Z6584,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3355⟩,⟨⟨Z493,Z5279,Z493,Z493⟩,⟨Z1373,(R (R Z5746 u102 102) u127 127),Z1373,Z1373⟩,⟨Z2413,Z6885,Z2413,Z2413⟩,Z3608⟩,⟨⟨Z683,(R Z5443 u102 102),Z683,Z683⟩,⟨Z1654,Z5960,Z1654,Z1654⟩,⟨(R u52 Z2674 52),(R Z7238 u28 28),(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3868⟩,⟨⟨(R u84 Z902 84),(R (R Z5551 u29 29) u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u52 Z1837 52),Z6264,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7747 u28 28),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R Z4848 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4885 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z969 u67 67) u87 87),(R (R (R Z5573 u29 29) u93 93) u117 117),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1895,Z6360,Z1895,Z1895⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R Z5001 u127 127),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R Z1207 u20 20),(R Z5686 u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u108 Z2219 108),Z6719,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3425⟩,⟨⟨Z557,(R Z5341 u102 102),Z557,Z557⟩,⟨(R u84 Z1429 84),(R Z5815 u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u108 Z2497 108),Z6925,(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3661⟩,⟨⟨Z758,Z5483,Z758,Z758⟩,⟨Z1706,Z6048,Z1706,Z1706⟩,⟨Z2832,(R Z7444 u28 28),Z2832,Z2832⟩,(R Z4453 u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4941 u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5590,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1981 7),Z6440,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u65 Z418 65),Z5037,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5705,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u106 Z2281 106) 108),Z6784,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,Z3488⟩,⟨⟨Z586,(R Z5370 u102 102),Z586,Z586⟩,⟨Z1553,Z5838,Z1553,Z1553⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z6995 u28 28),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3756⟩,⟨⟨Z800,(R (R (R Z5510 u29 29) u93 93) u102 102),Z800,Z800⟩,⟨Z1767,Z6128,Z1767,Z1767⟩,⟨(R u52 Z2897 52),Z7531,(R u52 Z2897 52),(R u52 Z2897 52)⟩,Z4748⟩⟩,⟨⟨⟨Z159,Z4963,Z159,Z159⟩,⟨Z1088,Z5627,Z1088,Z1088⟩,⟨Z2047,Z6516,Z2047,Z2047⟩,Z3325⟩,⟨⟨(R u106 Z473 106),(R (R Z5222 u29 29) u93 93),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1355,(R Z5733 u102 102),Z1355,Z1355⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6853,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3550⟩,⟨⟨Z632,(R (R (R Z5420 u29 29) u93 93) u102 102),Z632,Z632⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5858 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2659,(R Z7097 u28 28),Z2659,Z2659⟩,Z3825⟩,⟨⟨Z864,(R (R (R Z5528 u29 29) u93 93) u117 117),Z864,Z864⟩,⟨(R (R Z1816 u67 67) u103 103),Z6208,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨(R u57 Z2947 57),(R Z7690 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R (R Z4825 u29 29) u93 93) u127 127)⟩⟩,⟨⟨⟨Z268,Z4983,Z268,Z268⟩,⟨(R u7 Z1135 7),(R Z5651 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6620,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3373⟩,⟨⟨(R Z515 u15 15),Z5286,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1379,Z5789,Z1379,Z1379⟩,⟨(R Z2425 u15 15),Z6889,(R Z2425 u15 15),(R Z2425 u15 15)⟩,Z3614⟩,⟨⟨(R Z700 u110 110),Z5451,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1658,Z5976,Z1658,Z1658⟩,⟨(R u52 Z2683 52),(R Z7250 u28 28),(R u52 Z2683 52),(R u52 Z2683 52)⟩,Z3882⟩,⟨⟨(R u84 Z906 84),(R (R Z5557 u29 29) u93 93),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u108 Z1849 108),Z6284,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u57 Z3021 57),(R Z7756 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4853 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4868,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z915,(R (R (R Z5562 u29 29) u93 93) u117 117),Z915,Z915⟩,⟨(R u108 Z1859 108),Z6308,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u57 Z3032 57),Z7771,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z4988,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u7 Z1145 7),(R (R Z5659 u102 102) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2128 121),Z6652,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3382⟩,⟨⟨(R u79 Z525 79),(R Z5316 u102 102),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1390,Z5794,Z1390,Z1390⟩,⟨(R u79 Z2440 79),Z6894,(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3632⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R Z5458 u102 102),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R u1 Z1677 1),Z5996,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u126 Z2809 126),Z7267,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R (R Z4197 u29 29) u93 93)⟩⟩,⟨⟨⟨Z35,Z4891,Z35,Z35⟩,⟨(R u84 Z1002 84),(R (R Z5578 u29 29) u93 93),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R (R Z1922 u69 69) u102 102) u117 117),Z6380,(R (R (R Z1922 u69 69) u102 102) u117 117),(R (R (R Z1922 u69 69) u102 102) u117 117)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u7 Z339 7),(R Z5010 u102 102),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1226 84),(R Z5694 u117 117),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u108 Z2225 108),Z6741,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3437⟩,⟨⟨Z573,(R Z5352 u102 102),Z573,Z573⟩,⟨(R u84 Z1435 84),Z5821,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u57 Z2518 57),Z6941,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3689⟩,⟨⟨Z777,Z5489,Z777,Z777⟩,⟨(R Z1736 u42 42),Z6068,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2840,(R Z7452 u28 28),Z2840,Z2840⟩,Z4491⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4947,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1047 u29 29),(R Z5601 u102 102),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u7 Z1992 7),Z6464,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3305 126)⟩,⟨⟨(R u65 Z430 65),Z5042,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1320,(R Z5720 u102 102),Z1320,Z1320⟩,⟨Z2295,(R Z6808 u28 28),Z2295,Z2295⟩,Z3503⟩,⟨⟨(R u108 Z591 108),(R Z5396 u127 127),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R (R Z1574 u15 15) u29 29),(R Z5846 u127 127),(R (R Z1574 u15 15) u29 29),(R (R Z1574 u15 15) u29 29)⟩,⟨(R u52 Z2619 52),(R Z7043 u28 28),(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3763⟩,⟨⟨(R u1 Z823 1),(R (R Z5516 u29 29) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1787,Z6160,Z1787,Z1787⟩,⟨Z2914,(R Z7590 u28 28),Z2914,Z2914⟩,(R (R Z4785 u29 29) u93 93)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4971 u29 29) u93 93),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1116,(R Z5634 u117 117),Z1116,Z1116⟩,⟨Z2073,(R Z6548 u28 28),Z2073,Z2073⟩,Z3335⟩,⟨⟨(R u106 Z481 106),(R (R (R Z5231 u29 29) u93 93) u117 117),(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R Z1363 u28 28),(R Z5738 u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6860,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3569⟩,⟨⟨(R u46 Z656 46),(R (R Z5426 u29 29) u93 93),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1641,Z5866,Z1641,Z1641⟩,⟨(R Z2664 u116 116),(R Z7134 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3858⟩,⟨⟨(R u84 Z891 84),(R (R (R Z5535 u29 29) u93 93) u102 102),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1822,Z6236,Z1822,Z1822⟩,⟨(R u121 Z2957 121),(R Z7736 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4836⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4875 u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z941 u20 20),(R (R Z5566 u29 29) u93 93),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1874,Z6324,Z1874,Z1874⟩,⟨(R u121 Z3047 121),Z7781,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z303 7),Z4993,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1182,Z5672,Z1182,Z1182⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6680,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3388⟩,⟨⟨Z535,(R (R Z5333 u29 29) u93 93),Z535,Z535⟩,⟨Z1421,Z5799,Z1421,Z1421⟩,⟨Z2463,Z6900,Z2463,Z2463⟩,Z3642⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R (R Z5463 u102 102) u127 127),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R u65 Z1694 65),Z6012,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2825,Z7298,Z2825,Z2825⟩,(R (R Z4371 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4897 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1010 84),(R (R (R Z5582 u29 29) u93 93) u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1928,Z6408,Z1928,Z1928⟩,(R u126 Z3201 126)⟩,⟨⟨(R u7 Z343 7),(R Z5028 u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1265 121),(R Z5698 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 (R u106 Z2270 106) 108),Z6757,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,Z3446⟩,⟨⟨Z577,Z5360,Z577,Z577⟩,⟨(R u126 Z1539 126),(R Z5828 u117 117),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u121 Z2547 121),(R Z6972 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3696⟩,⟨⟨(R u79 Z785 79),(R Z5499 u117 117),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u106 Z1746 106),Z6100,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R Z7502 u28 28),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127)⟩,(R (R Z4737 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4954,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R Z5607 u102 102) u127 127),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R u7 Z1997 7),Z6484,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3318⟩,⟨⟨Z443,(R Z5052 u117 117),Z443,Z443⟩,⟨(R Z1336 u122 122),(R Z5725 u102 102),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2310,(R Z6841 u28 28),Z2310,Z2310⟩,Z3519⟩,⟨⟨Z606,(R Z5402 u127 127),Z606,Z606⟩,⟨(R u79 Z1585 79),Z5850,(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨Z2632,Z7059,Z2632,Z2632⟩,Z3783⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5520 u29 29) u93 93) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1791,Z6180,Z1791,Z1791⟩,⟨(R Z2926 u116 116),(R Z7596 u28 28),(R Z2926 u116 116),(R Z2926 u116 116)⟩,Z4808⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),(R (R (R Z4975 u29 29) u93 93) u117 117),(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨Z1123,Z5638,Z1123,Z1123⟩,⟨(R (R (R Z2080 u72 72) u102 102) u103 103),Z6572,(R (R (R Z2080 u72 72) u102 102) u103 103),(R (R (R Z2080 u72 72) u102 102) u103 103)⟩,Z3351⟩,⟨⟨(R u106 Z485 106),(R Z5247 u102 102),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨Z1369,(R (R Z5743 u102 102) u117 117),Z1369,Z1369⟩,⟨Z2404,Z6869,Z2404,Z2404⟩,Z3575⟩,⟨⟨Z679,(R (R (R Z5430 u29 29) u93 93) u127 127),Z679,Z679⟩,⟨Z1651,(R (R Z5871 u117 117) u127 127),Z1651,Z1651⟩,⟨(R u52 Z2669 52),Z7197,(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3863⟩,⟨⟨Z897,(R (R (R Z5539 u29 29) u93 93) u102 102),Z897,Z897⟩,⟨(R u52 Z1830 52),Z6252,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u121 Z2961 121),(R Z7742 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4843⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4882 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z947 84),(R (R Z5570 u29 29) u93 93),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1888,Z6348,Z1888,Z1888⟩,⟨(R u121 Z3060 121),Z7809,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4998 u117 117),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1203 u20 20),Z5680,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2213 u44 44),Z6715,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3417⟩,⟨⟨Z547,(R (R Z5337 u29 29) u93 93),Z547,Z547⟩,⟨Z1426,(R Z5806 u127 127),Z1426,Z1426⟩,⟨(R u108 Z2486 108),Z6912,(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3649⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R Z5480 u127 127),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R u65 Z1701 65),Z6036,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2829,(R Z7357 u28 28),Z2829,Z2829⟩,(R (R (R Z4405 u29 29) u93 93) u117 117)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4929,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R (R Z5586 u29 29) u93 93) u127 127),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1937,Z6424,Z1937,Z1937⟩,Z3231⟩,⟨⟨(R u1 Z392 1),Z5034,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1277 121),(R Z5702 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2276 108),Z6772,(R u108 Z2276 108),(R u108 Z2276 108)⟩,Z3470⟩,⟨⟨(R u108 Z582 108),(R Z5366 u102 102),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u126 Z1545 126),(R (R Z5834 u117 117) u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u52 Z2576 52),(R Z6992 u28 28),(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3752⟩,⟨⟨(R u79 Z791 79),Z5506,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u106 Z1758 106),Z6116,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u52 Z2884 52),(R Z7522 u28 28),(R u52 Z2884 52),(R u52 Z2884 52)⟩,Z4745⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4960,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1077,(R Z5621 u117 117),Z1077,Z1077⟩,⟨Z2041,Z6504,Z2041,Z2041⟩,Z3322⟩,⟨⟨Z469,Z5210,Z469,Z469⟩,⟨(R Z1340 u122 122),(R Z5730 u102 102),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R Z2345 u110 110),Z6848,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3546⟩,⟨⟨(R (R Z625 u15 15) u29 29),Z5415,(R (R Z625 u15 15) u29 29),(R (R Z625 u15 15) u29 29)⟩,⟨(R (R Z1627 u28 28) u30 30),Z5855,(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨Z2656,Z7073,Z2656,Z2656⟩,Z3805⟩,⟨⟨(R u65 Z854 65),(R (R Z5525 u29 29) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1813 u67 67) u103 103),(R Z6196 u28 28),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R Z2930 u116 116),(R Z7651 u28 28),(R Z2930 u116 116),(R Z2930 u116 116)⟩,(R (R Z4820 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4979,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1127,(R Z5647 u117 117),Z1127,Z1127⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6592,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,Z3357⟩,⟨⟨Z503,(R Z5281 u117 117),Z503,Z503⟩,⟨Z1375,(R (R Z5747 u102 102) u117 117),Z1375,Z1375⟩,⟨Z2415,Z6886,Z2415,Z2415⟩,Z3609⟩,⟨⟨Z686,Z5445,Z686,Z686⟩,⟨Z1655,Z5964,Z1655,Z1655⟩,⟨(R u52 Z2677 52),Z7243,(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3875⟩,⟨⟨(R u84 Z903 84),(R (R Z5552 u29 29) u93 93),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1840 u44 44),Z6268,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z3018,(R Z7749 u28 28),Z3018,Z3018⟩,(R Z4850 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4886,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z997 84),(R (R Z5574 u29 29) u93 93),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1897,(R Z6364 u28 28),Z1897,Z1897⟩,(R u108 Z3103 108)⟩,⟨⟨(R u7 Z335 7),(R Z5006 u102 102),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1208 u20 20),Z5690,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u108 Z2220 108),Z6720,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3427⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z5345,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u84 Z1431 84),(R Z5816 u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u108 Z2498 108),Z6927,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3663⟩,⟨⟨Z770,(R Z5484 u117 117),Z770,Z770⟩,⟨Z1712,Z6052,Z1712,Z1712⟩,⟨Z2833,(R Z7445 u28 28),Z2833,Z2833⟩,Z4457⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4943,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1023,Z5591,Z1023,Z1023⟩,⟨(R u7 Z1984 7),Z6448,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u65 Z421 65),(R Z5038 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5706 u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u106 Z2282 106) 108),Z6786,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,Z3489⟩,⟨⟨(R u108 Z587 108),Z5383,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1558,Z5840,Z1558,Z1558⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z6996 u28 28),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3757⟩,⟨⟨(R Z810 u72 72),(R (R Z5512 u29 29) u93 93),(R Z810 u72 72),(R Z810 u72 72)⟩,⟨Z1770,(R Z6132 u28 28),Z1770,Z1770⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7568 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,Z4749⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4966 u29 29) u93 93),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1103,(R Z5628 u117 117),Z1103,Z1103⟩,⟨Z2052,Z6524,Z2052,Z2052⟩,Z3326⟩,⟨⟨(R u106 Z476 106),(R (R Z5223 u29 29) u93 93),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1358,(R (R Z5734 u102 102) u117 117),Z1358,Z1358⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6855,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3563⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R (R Z5422 u29 29) u93 93),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨Z1634,Z5860,Z1634,Z1634⟩,⟨(R Z2660 u116 116),(R Z7128 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3829⟩,⟨⟨Z873,(R (R Z5529 u29 29) u93 93),Z873,Z873⟩,⟨(R (R Z1817 u67 67) u103 103),Z6212,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7692 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4832⟩⟩,⟨⟨⟨Z269,Z4984,Z269,Z269⟩,⟨(R u7 Z1137 7),(R Z5655 u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2121 121),Z6628,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3375⟩,⟨⟨(R Z516 u15 15),(R Z5288 u117 117),(R Z516 u15 15),(R Z516 u15 15)⟩,⟨Z1381,Z5790,Z1381,Z1381⟩,⟨(R Z2427 u15 15),Z6890,(R Z2427 u15 15),(R Z2427 u15 15)⟩,Z3615⟩,⟨⟨(R Z701 u110 110),Z5452,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1659,Z5980,Z1659,Z1659⟩,⟨(R u52 (R Z2689 u20 20) 52),(R Z7252 u28 28),(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩,Z3883⟩,⟨⟨Z907,(R (R (R Z5558 u29 29) u93 93) u127 127),Z907,Z907⟩,⟨Z1851,Z6292,Z1851,Z1851⟩,⟨(R u57 Z3022 57),(R Z7760 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4854 u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33009 ok33009)
