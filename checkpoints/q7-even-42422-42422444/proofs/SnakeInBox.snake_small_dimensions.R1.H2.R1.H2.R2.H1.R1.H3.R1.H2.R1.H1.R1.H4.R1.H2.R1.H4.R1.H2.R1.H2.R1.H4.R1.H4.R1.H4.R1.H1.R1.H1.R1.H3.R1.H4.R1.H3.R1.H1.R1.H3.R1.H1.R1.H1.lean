import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s32291 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 810733704162213916) (lf 8781541985277836836906) (lf 286725)) (node (lf 123705863938193) (lf 900803495471939608) (lf 123705863938193) (lf 123705863938193)) (node (lf 127007486189767) (lf 9150620988537844842550) (lf 127007486189767) (lf 127007486189767)) (node (lf 69826438324271) (lf 138001461280800) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1155211) (lf 1080962875944468532) (lf 1155211) (lf 1155211)) (node (lf 11812520072) (lf 7896071240443822080028) (lf 11812520072) (lf 11812520072)) (node (lf 7449731147) (lf 1035933474257322048) (lf 7449731147) (lf 7449731147)) (node (lf 206716307161176) (lf 138002668650576) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14161191059) (lf 117657073041494) (lf 14161191059) (lf 14161191059)) (node (lf 132504104607919) (lf 8486403088396713525292) (lf 132504104607919) (lf 132504104607919)) (node (lf 1108007568553853078) (lf 1008923972731666518) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3244321) (lf 84671790792716) (lf 3244321) (lf 3244321))) (node (node (lf 87971199090824) (lf 126453166358630) (lf 87971199090824) (lf 87971199090824)) (node (lf 105565935550638) (lf 1035926877187555380) (lf 105565935550638) (lf 105565935550638)) (node (lf 15369789635) (lf 1117024657439916144) (lf 15369789635) (lf 15369789635)) (node (lf 3514795) (lf 855775199000576026) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335435) (lf 85769020735499) (lf 14899724382) (lf 1335435)) (node (lf 15235063971) (lf 83571340165144) (lf 15235063971) (lf 15235063971)) (node (lf 5436416071) (lf 109959619084346) (lf 5436416071) (lf 5436416071)) (node (lf 7583965233) (lf 138001461329958) (lf 7583965233) (lf 7583965233))) (node (node (lf 139271) (lf 109955995090955) (lf 139271) (lf 139271)) (node (lf 95668988559498) (lf 963856088204754972) (lf 95668988559498) (lf 95668988559498)) (node (lf 12396716465226540187664) (lf 9150666030031676768320) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 210015244632158) (lf 855768600722751496) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 12147925139) (lf 123151745499147) (lf 12147925139) (lf 12147925139)) (node (lf 3959840787) (lf 8855464070661142249516) (lf 3959840787) (lf 3959840787)) (node (lf 6107521051) (lf 1117015860944044122) (lf 6107521051) (lf 6107521051)) (node (lf 3309873) (lf 855780695619272716) (lf 3309873) (lf 3309873))) (node (node (lf 18143888236557) (lf 8264843990133075312664) (lf 18143888236557) (lf 18143888236557)) (node (lf 1153027620231151792) (lf 1035926877456089140) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7449927779) (lf 1130491476795719692) (lf 7449927779) (lf 7449927779)) (node (lf 3359091) (lf 999903581216423962) (lf 3359091) (lf 3359091)))) (node (node (node (lf 13221568645) (lf 1026915282369413164) (lf 936857586895552582) (lf 13221568645)) (node (lf 125906229436579) (lf 9150666008041444212760) (lf 125906229436579) (lf 125906229436579)) (node (lf 110514274869385) (lf 1117015860944044090) (lf 110514274869385) (lf 110514274869385)) (node (lf 679987) (lf 138001461411888) (lf 679987) (lf 679987))) (node (node (lf 1695879) (lf 9329164346) (lf 1695879) (lf 1695879)) (node (lf 8707655931444491223180) (lf 9150593952646429409308) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123709085524113) (lf 109959619231816) (lf 123709085524113) (lf 123709085524113)) (node (lf 3326211) (lf 12751798280) (lf 3326211) (lf 3326211))) (node (node (lf 84023517438318590189256710) (lf 9329164378) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103366241173652) (lf 8855256909476329340980) (lf 103366241173652) (lf 103366241173652)) (node (lf 69825364418639) (lf 136347898544218) (lf 69825364418639) (lf 69825364418639)) (node (lf 3522875) (lf 6272613642368306118676) (lf 3522875) (lf 3522875))) (node (node (lf 103914654638229) (lf 810731501850624024) (lf 103914654638229) (lf 103914654638229)) (node (lf 14161633475) (lf 7379562420672666271798) (lf 14161633475) (lf 14161633475)) (node (lf 1071983720075411622) (lf 138001461182484) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3383707) (lf 855777398694952996) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9739988966106397196292) (lf 963869285632622644) (lf 1071971067906162768) (lf 9739988966106397196292)) (node (lf 11745419427) (lf 9150395794262824747036) (lf 11745419427) (lf 11745419427)) (node (lf 14027415693) (lf 900825484630753344) (lf 14027415693) (lf 14027415693)) (node (lf 8121147479) (lf 138002669486160) (lf 8121147479) (lf 8121147479))) (node (node (lf 11879456909) (lf 963880280480464968) (lf 11879456909) (lf 11879456909)) (node (lf 12819226795) (lf 1116978477951549468) (lf 12819226795) (lf 12819226795)) (node (lf 14094467220) (lf 1117002666804592712) (lf 14094467220) (lf 14094467220)) (node (lf 3244303) (lf 7674737322161552801800) (lf 3244303) (lf 3244303))) (node (node (lf 48930482233367) (lf 1080989262411497479) (lf 48930482233367) (lf 48930482233367)) (node (lf 1107986125593821334) (lf 7896107282434980642868) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 141302345490641) (lf 8855473108646722584676) (lf 141302345490641) (lf 141302345490641)) (node (lf 3293515) (lf 107762206408726) (lf 3293515) (lf 3293515))) (node (node (lf 53328528793629) (lf 83569997725720) (lf 53328528793629) (lf 53328528793629)) (node (lf 125907571875973) (lf 963870384271835190) (lf 125907571875973) (lf 125907571875973)) (node (lf 1630363545429098570) (lf 1130491477735243802) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 900803497686532120) (lf 7453376409769309945894) (lf 900803497686532120) (lf 900803497686532120))))) (node (node (node (node (lf 548899) (lf 864776894657298443) (lf 122057602613296) (lf 548899)) (node (lf 123708011454609) (lf 963853889181499416) (lf 123708011454609) (lf 123708011454609)) (node (lf 127008023109831) (lf 1080963974583681078) (lf 127008023109831) (lf 127008023109831)) (node (lf 132507192058063) (lf 137999447425056) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1155085) (lf 98965375664180) (lf 1155085) (lf 1155085)) (node (lf 58827026571307) (lf 8486367050803601473564) (lf 58827026571307) (lf 58827026571307)) (node (lf 14027448523) (lf 8486511185782886891584) (lf 14027448523) (lf 14027448523)) (node (lf 2040054) (lf 1130534363252768862) (lf 2040054) (lf 2040054))) (node (node (lf 14161240211) (lf 1035945568885194759) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607917) (lf 963864884297777196) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332287348761) (lf 1026938371241181270) (lf 53332287348761) (lf 53332287348761)) (node (lf 3260711) (lf 6272613637970259607564) (lf 3260711) (lf 3260711))) (node (node (lf 50029725442067) (lf 136348770959466) (lf 50029725442067) (lf 50029725442067)) (node (lf 12819284142) (lf 98964502954036) (lf 12819284142) (lf 12819284142)) (node (lf 1035953273856082082) (lf 1130491476527284232) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3539301) (lf 765696604954247194) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1597603) (lf 1116978477548142603) (lf 122058944790596) (lf 1597603)) (node (lf 12013887651) (lf 8855446045267516456984) (lf 12013887651) (lf 12013887651)) (node (lf 4899528713) (lf 1035945568885194810) (lf 4899528713) (lf 4899528713)) (node (lf 132507057660081) (lf 137999850078246) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 253959) (lf 6040272907) (lf 253959) (lf 253959)) (node (lf 24741897609229) (lf 8855401011470265925660) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101206735) (lf 8412679177889687191624) (lf 15101206735) (lf 15101206735)) (node (lf 17248952545) (lf 855775197792616456) (lf 17248952545) (lf 17248952545))) (node (node (lf 99516071190661) (lf 125353654517850) (lf 99516071190661) (lf 99516071190661)) (node (lf 12282388643) (lf 8855473077860397006892) (lf 12282388643) (lf 12282388643)) (node (lf 12765570287405265141786) (lf 1080989262411497562) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3473717) (lf 9395961868) (lf 3473717) (lf 3473717))) (node (node (lf 1946378253) (lf 702645113209454616) (lf 1946378253) (lf 1946378253)) (node (lf 1597507) (lf 1080962874132480052) (lf 1597507) (lf 1597507)) (node (lf 7986798663) (lf 1130500272888872972) (lf 7986798663) (lf 7986798663)) (node (lf 3539315) (lf 93469226123296) (lf 3539315) (lf 3539315)))) (node (node (node (lf 11074183301) (lf 1116987273641295883) (lf 1071967774740168778) (lf 11074183301)) (node (lf 12148056197) (lf 8412490002516081475612) (lf 12148056197) (lf 12148056197)) (node (lf 936859236700815496) (lf 125352782102586) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2023635) (lf 138000521166896) (lf 2023635) (lf 2023635))) (node (node (lf 1140957193) (lf 105559156588555) (lf 1140957193) (lf 1140957193)) (node (lf 1433647) (lf 8855464061865049227292) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 8855446071655795523656) (lf 1728595) (lf 1728595)) (node (lf 3547567) (lf 9127526408) (lf 3547567) (lf 3547567))) (node (node (lf 118209782161559) (lf 123152416636939) (lf 118209782161559) (lf 118209782161559)) (node (lf 1499191) (lf 1008905279020417076) (lf 1499191) (lf 1499191)) (node (lf 123160269340878) (lf 9150612004428334268512) (lf 123160269340878) (lf 123160269340878)) (node (lf 3440961) (lf 12751896596) (lf 3440961) (lf 3440961))) (node (node (lf 846764701413228692) (lf 9150395792063801491480) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1459205866317692932) (lf 900819987072614454) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 7584145509) (lf 1130491477466808342) (lf 7584145509) (lf 7584145509)) (node (lf 3506559) (lf 792723700276658212) (lf 3506559) (lf 3506559)))) (node (node (node (lf 9731907717) (lf 1008905279020367883) (lf 9731907717) (lf 9731907717)) (node (lf 15503581351) (lf 819740900128636956) (lf 15503581351) (lf 15503581351)) (node (lf 129756332376260) (lf 8855337980866691924032) (lf 129756332376260) (lf 129756332376260)) (node (lf 8523800631) (lf 1130512371275055172) (lf 8523800631) (lf 8523800631))) (node (node (lf 14026940553) (lf 1008916276754251848) (lf 14026940553) (lf 14026940553)) (node (lf 16040583343) (lf 7379517379178834346028) (lf 16040583343) (lf 16040583343)) (node (lf 52232775720983) (lf 1008923970718351446) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178773) (lf 8191264170624869285896) (lf 3178773) (lf 3178773))) (node (node (lf 48929945329673) (lf 1117018060974129252) (lf 48929945329673) (lf 48929945329673)) (node (lf 172627285393450) (lf 8486403092794760036404) (lf 172627285393450) (lf 172627285393450)) (node (lf 140752589668560) (lf 1117018059967381604) (lf 140752589668560) (lf 140752589668560)) (node (lf 3244369) (lf 122055857782806) (lf 3244369) (lf 3244369))) (node (node (lf 53328528777241) (lf 7896071238244798824472) (lf 53328528777241) (lf 53328528777241)) (node (lf 15369543813) (lf 1080963973643976758) (lf 15369543813) (lf 15369543813)) (node (lf 16175177957) (lf 16845586458) (lf 16175177957) (lf 16175177957)) (node (lf 1026904286984699928) (lf 792726998811541546) (lf 1026904286984699928) (lf 1026904286984699928))))) (node (node (node (node (lf 1204357) (lf 85767946993675) (lf 936845485422542896) (lf 1204357)) (node (lf 1008911880453062800) (lf 8855401009271242670104) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 8486466157489772093574) (lf 1035933474257109050) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1080995317645164718) (lf 1130500274499485732) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 9887652997286160605194) (lf 100064886997046) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 58827831861283) (lf 7896107269240841109532) (lf 58827831861283) (lf 58827831861283)) (node (lf 13893198023) (lf 8486529200181396406336) (lf 13893198023) (lf 13893198023)) (node (lf 2056381) (lf 6272568599774962565128) (lf 2056381) (lf 2056381))) (node (node (lf 29139004497941) (lf 1080981567373705302) (lf 29139004497941) (lf 29139004497941)) (node (lf 16174686353) (lf 1008900880974168108) (lf 16174686353) (lf 16174686353)) (node (lf 66526963769417) (lf 1035945570495938646) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260715) (lf 738667310608580620) (lf 3260715) (lf 3260715))) (node (node (lf 85231410240267290920763402) (lf 1117024658312331376) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 175926222913568) (lf 8855446060660679245876) (lf 175926222913568) (lf 175926222913568)) (node (lf 1603336999258325028) (lf 138001461084168) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3441003) (lf 12751945754) (lf 3441003) (lf 3441003)))) (node (node (node (lf 2483101701) (lf 810742494416699403) (lf 13556711498) (lf 2483101701)) (node (lf 29140078338083) (lf 8855464059666025971736) (lf 29140078338083) (lf 29140078338083)) (node (lf 5973286981) (lf 125351037190202) (lf 5973286981) (lf 5973286981)) (node (lf 1085498367919390896) (lf 138001461362730) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 81605370723245044590002182) (lf 126450682773515) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1351104630041640972) (lf 1026906483659063324) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 132506252353743) (lf 9150548940839411433544) (lf 132506252353743) (lf 132506252353743)) (node (lf 3162371) (lf 93467615510536) (lf 3162371) (lf 3162371))) (node (node (lf 10537312389) (lf 9060565082) (lf 10537312389) (lf 10537312389)) (node (lf 169328347856932) (lf 1116987273641803820) (lf 169328347856932) (lf 169328347856932)) (node (lf 191321466421276) (lf 1080990361923141722) (lf 191321466421276) (lf 191321466421276)) (node (lf 3408183) (lf 104463000600588) (lf 3408183) (lf 3408183))) (node (node (lf 1946329101) (lf 7895981166252251250712) (lf 1946329101) (lf 1946329101)) (node (lf 5570650179) (lf 1080962875072053300) (lf 5570650179) (lf 5570650179)) (node (lf 131407143526567) (lf 1130514566540247052) (lf 131407143526567) (lf 131407143526567)) (node (lf 3424633) (lf 12751994912) (lf 3424633) (lf 3424633)))) (node (node (node (lf 188423) (lf 819754091852234763) (lf 1071978769856446558) (lf 188423)) (node (lf 125905692565637) (lf 7084360458003596869660) (lf 125905692565637) (lf 125905692565637)) (node (lf 114362699776136) (lf 126452293746746) (lf 114362699776136) (lf 114362699776136)) (node (lf 2056371) (lf 16845979722) (lf 2056371) (lf 2056371))) (node (node (lf 2214731785) (lf 105562445267008) (lf 2214731785) (lf 2214731785)) (node (lf 3154468903) (lf 8855473069064303984668) (lf 3154468903) (lf 3154468903)) (node (lf 1728707) (lf 1026930673317609544) (lf 1728707) (lf 1728707)) (node (lf 3227913) (lf 909831587460890632) (lf 3227913) (lf 3227913))) (node (node (lf 7896026202252887867526) (lf 1117015860944044043) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015642841239) (lf 1116991671687921716) (lf 105015642841239) (lf 105015642841239)) (node (lf 14967029966) (lf 1035951068054077536) (lf 14967029966) (lf 14967029966)) (node (lf 3195205) (lf 891794095985967124) (lf 3195205) (lf 3195205))) (node (node (lf 2214846491) (lf 8855256894083166552088) (lf 2214846491) (lf 2214846491)) (node (lf 1614019) (lf 8855337975369133785142) (lf 1614019) (lf 1614019)) (node (lf 7584145481) (lf 16845553686) (lf 7584145481) (lf 7584145481)) (node (lf 774702701744422923) (lf 7305676356389798494246) (lf 774702701744422923) (lf 774702701744422923)))) (node (node (node (lf 13490069641) (lf 1026919680415924276) (lf 13490069641) (lf 13490069641)) (node (lf 11879637157) (lf 819740902544556060) (lf 11879637157) (lf 11879637157)) (node (lf 129756332327052) (lf 8265105220901695832128) (lf 129756332327052) (lf 129756332327052)) (node (lf 16712130791) (lf 1130517868967493702) (lf 16712130791) (lf 16712130791))) (node (node (lf 1204243) (lf 1035937874518523976) (lf 1204243) (lf 1204243)) (node (lf 11216124826914795126800) (lf 1035922479140782124) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 103367511432038939215151126) (lf 1080981565830021206) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162391) (lf 81373255860236) (lf 3162391) (lf 3162391))) (node (node (lf 88520954929301) (lf 126453166194790) (lf 88520954929301) (lf 88520954929301)) (node (lf 12953559221) (lf 900818889976905780) (lf 12953559221) (lf 12953559221)) (node (lf 140752589553824) (lf 1117018060370149476) (lf 140752589553824) (lf 140752589553824)) (node (lf 3490135) (lf 999903580947988502) (lf 3490135) (lf 3490135))) (node (node (lf 53330676293657) (lf 8486367048604578218008) (lf 53330676293657) (lf 53330676293657)) (node (lf 56630687899719) (lf 8855446061760190873654) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906676909) (lf 1130514567479771162) (lf 15906676909) (lf 15906676909)) (node (lf 1080947482513244184) (lf 111062083518506) (lf 1080947482513244184) (lf 1080947482513244184))))) (node (node (node (node (lf 1204359) (lf 1026906483658555403) (lf 13289111622) (lf 1204359)) (node (lf 2886000675) (lf 1026904284635807768) (lf 2886000675) (lf 2886000675)) (node (lf 48933166964805) (lf 1008916274136809530) (lf 48933166964805) (lf 48933166964805)) (node (lf 1974385) (lf 1130525563267301412) (lf 1974385) (lf 1974385))) (node (node (lf 10537246853) (lf 1116992772206690358) (lf 10537246853) (lf 10537246853)) (node (lf 783720904639398026) (lf 8486403079600620503068) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040714439) (lf 8855473088855513284672) (lf 16040714439) (lf 16040714439)) (node (lf 140754267504828) (lf 675614716802023432) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 99516071190675) (lf 117656804900950) (lf 99516071190675) (lf 99516071190675)) (node (lf 3691421747) (lf 8486511174787770613804) (lf 3691421747) (lf 3691421747)) (node (lf 6376087635) (lf 1026943867054456922) (lf 6376087635) (lf 6376087635)) (node (lf 3522861) (lf 7305676342096147333132) (lf 3522861) (lf 3522861))) (node (node (lf 85772310036618) (lf 6641530511643681980440) (lf 85772310036618) (lf 85772310036618)) (node (lf 141300197744817) (lf 1026919678201331764) (lf 141300197744817) (lf 141300197744817)) (node (lf 125909249589412) (lf 137997836812296) (lf 125909249589412) (lf 125909249589412)) (node (lf 3162479) (lf 122056126218266) (lf 3162479) (lf 3162479)))) (node (node (node (lf 2483200005) (lf 94564040146955) (lf 130856782774366) (lf 2483200005)) (node (lf 11611185315) (lf 9150620972045170425880) (lf 11611185315) (lf 11611185315)) (node (lf 48933703852041) (lf 8456454202) (lf 48933703852041) (lf 48933703852041)) (node (lf 974947) (lf 1130517867088445482) (lf 974947) (lf 974947))) (node (node (lf 1695889) (lf 131950724382778) (lf 1695889) (lf 1695889)) (node (lf 95119232770189) (lf 85770363420700) (lf 95119232770189) (lf 95119232770189)) (node (lf 16175079633) (lf 1035937872303833160) (lf 16175079633) (lf 16175079633)) (node (lf 3227907) (lf 8191120055436793167880) (lf 3227907) (lf 3227907))) (node (node (lf 1237015) (lf 136347495645195) (lf 1237015) (lf 1237015)) (node (lf 103915996995733) (lf 1116987274044571692) (lf 103915996995733) (lf 103915996995733)) (node (lf 53332690001999) (lf 136347495776346) (lf 53332690001999) (lf 53332690001999)) (node (lf 3391803) (lf 82473304375316) (lf 3391803) (lf 3391803))) (node (node (lf 86322065875085) (lf 9150359763266782461976) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235326147) (lf 1008906378532044854) (lf 15235326147) (lf 15235326147)) (node (lf 131407143297191) (lf 1130488178797658132) (lf 131407143297191) (lf 131407143297191)) (node (lf 3187075) (lf 104464342777888) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1237127) (lf 900818886352863243) (lf 8781560015069509140550) (lf 1237127)) (node (lf 10846928735012479320070) (lf 8264952078723155656732) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12175328519692063694858) (lf 1117024657037197370) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1126035161941164210) (lf 16846274670) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 5436088337) (lf 1116998270033264704) (lf 5436088337) (lf 5436088337)) (node (lf 11879702695) (lf 1116978477548781596) (lf 11879702695) (lf 11879702695)) (node (lf 14161584277) (lf 8855473093253559795784) (lf 14161584277) (lf 14161584277)) (node (lf 3244301) (lf 1071961174046523400) (lf 3244301) (lf 3244301))) (node (node (lf 18143619768341) (lf 123154631475296) (lf 18143619768341) (lf 18143619768341)) (node (lf 135801968320663) (lf 8265006135112823734324) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332690018385) (lf 9150666047623862812768) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293511) (lf 6493992586751244533782) (lf 3293511) (lf 3293511))) (node (node (lf 6375596059) (lf 83568923983896) (lf 6375596059) (lf 6375596059)) (node (lf 15369576645) (lf 8265105215404137693238) (lf 15369576645) (lf 15369576645)) (node (lf 8121000009) (lf 1130514567211335702) (lf 8121000009) (lf 8121000009)) (node (lf 864774695634010123) (lf 122056931524646) (lf 864774695634010123) (lf 864774695634010123)))) (node (node (node (lf 106507) (lf 98965107064884) (lf 106507) (lf 106507)) (node (lf 96768164659336) (lf 1080949679992553500) (lf 96768164659336) (lf 96768164659336)) (node (lf 6376005711) (lf 9150548936441364922432) (lf 6376005711) (lf 6376005711)) (node (lf 16577781943) (lf 1130517869235929162) (lf 16577781943) (lf 16577781943))) (node (node (lf 1812127763) (lf 1117002667811340360) (lf 1812127763) (lf 1812127763)) (node (lf 11879702701) (lf 7896107278036934131756) (lf 11879702701) (lf 11879702701)) (node (lf 1108007568553951430) (lf 8486511197877514797142) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3326231) (lf 6272568601973985820684) (lf 3326231) (lf 3326231))) (node (node (lf 720660063086346376) (lf 1117019159478976523) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12685058205) (lf 8855401024664405458996) (lf 12685058205) (lf 12685058205)) (node (lf 7181492323) (lf 1080990362862747750) (lf 7181492323) (lf 7181492323)) (node (lf 3211615) (lf 999881586957287446) (lf 3211615) (lf 3211615))) (node (node (lf 87046201075363972919787536) (lf 900803494398197784) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 98531217821735768159698950) (lf 8855464076158700388406) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 69826572574827) (lf 1130494776672829472) (lf 69826572574827) (lf 69826572574827)) (node (lf 1116976279800709144) (lf 909831589742592042) (lf 1116976279800709144) (lf 1116976279800709144)))))) (node (node (node (node (node (lf 548869) (lf 819740903416971292) (lf 8781559999676346351658) (lf 548869)) (node (lf 123708011454621) (lf 8855337958876459368472) (lf 123708011454621) (lf 123708011454621)) (node (lf 127008023060679) (lf 1080963973644107830) (lf 127008023060679) (lf 127008023060679)) (node (lf 69826438291535) (lf 1130512368859136032) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1269899) (lf 1116991672695062580) (lf 1269899) (lf 1269899)) (node (lf 11812503688) (lf 864776896402423836) (lf 11812503688) (lf 11812503688)) (node (lf 6375989319) (lf 1080969471202115648) (lf 6375989319) (lf 6375989319)) (node (lf 17181909238) (lf 1130525566220091472) (lf 17181909238) (lf 17181909238))) (node (node (lf 10403111059) (lf 1008923973604081750) (lf 10403111059) (lf 10403111059)) (node (lf 12953460909) (lf 8855337969871575646252) (lf 12953460909) (lf 12953460909)) (node (lf 9076798001593970114710) (lf 8486529212276024311894) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162407) (lf 855768600991186956) (lf 3162407) (lf 3162407))) (node (node (lf 1269787) (lf 131948912394247) (lf 1269787) (lf 1269787)) (node (lf 12886466742) (lf 98963160776756) (lf 12886466742) (lf 12886466742)) (node (lf 15369789603) (lf 1130480481410842632) (lf 15369789603) (lf 15369789603)) (node (lf 3391845) (lf 93468823470106) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1597579) (lf 85771235967004) (lf 15973466222) (lf 1597579)) (node (lf 11476983971) (lf 8412724187497681911832) (lf 11476983971) (lf 11476983971)) (node (lf 44535120453641) (lf 117653784674362) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507192107217) (lf 1130512369261789222) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 253969) (lf 109960491499578) (lf 253969) (lf 253969)) (node (lf 1417261) (lf 8265105201110486532124) (lf 1417261) (lf 1417261)) (node (lf 12396716473473078771728) (lf 1116998269160849472) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 17249018097) (lf 8191047997842755108872) (lf 17249018097) (lf 17249018097))) (node (node (lf 86321931657349) (lf 123154631229530) (lf 86321931657349) (lf 86321931657349)) (node (lf 12282405043) (lf 9150611975841031946284) (lf 12282405043) (lf 12282405043)) (node (lf 52232909905947) (lf 123153758814298) (lf 52232909905947) (lf 52232909905947)) (node (lf 3375413) (lf 792710506137124876) (lf 3375413) (lf 3375413))) (node (node (lf 2214830107) (lf 8412417942723020161048) (lf 2214830107) (lf 2214830107)) (node (lf 1153027620231151776) (lf 8855473082258443518004) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 6913024071) (lf 1130493675819008012) (lf 6913024071) (lf 6913024071)) (node (lf 3391859) (lf 1071961175254482970) (lf 3391859) (lf 3391859)))) (node (node (node (lf 10000375941) (lf 1035922481624170540) (lf 108864402554950) (lf 10000375941)) (node (lf 12148121765) (lf 1080947481909264408) (lf 12148121765) (lf 12148121765)) (node (lf 114912455614601) (lf 1035953265466703930) (lf 114912455614601) (lf 114912455614601)) (node (lf 1666396739890462770) (lf 1130512369932877872) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1695919) (lf 900825487650652224) (lf 1695919) (lf 1695919)) (node (lf 8707709976289488486540) (lf 1008892086894460956) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 132505178546321) (lf 8412724213885960978504) (lf 132505178546321) (lf 132505178546321)) (node (lf 3350935) (lf 107761266884616) (lf 3350935) (lf 3350935))) (node (node (lf 84023517546408279781031942) (lf 1026943867054456843) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 99517749035156) (lf 9150404814656219037748) (lf 99517749035156) (lf 99517749035156)) (node (lf 69825364418591) (lf 8486529217773582450784) (lf 69825364418591) (lf 69825364418591)) (node (lf 3350935) (lf 87970862596116) (lf 3350935) (lf 3350935))) (node (node (lf 103914654638221) (lf 8264952076524132401176) (lf 103914654638221) (lf 103914654638221)) (node (lf 15235375299) (lf 864791190053584950) (lf 15235375299) (lf 15235375299)) (node (lf 1108012517094375590) (lf 1130514567077117972) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3408255) (lf 765702102512386084) (lf 3408255) (lf 3408255)))) (node (node (node (lf 79791760533807327459983364) (lf 98962086723595) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12282290339) (lf 810733703289798684) (lf 12282290339) (lf 12282290339)) (node (lf 13624713357) (lf 8265042170506912530496) (lf 13624713357) (lf 13624713357)) (node (lf 8121147447) (lf 16845881432) (lf 8121147447) (lf 8121147447))) (node (node (lf 14026940557) (lf 963880280748900424) (lf 14026940557) (lf 14026940557)) (node (lf 16040452267) (lf 810742496966901804) (lf 16040452267) (lf 16040452267)) (node (lf 1605780) (lf 9150666034429723279432) (lf 1605780) (lf 1605780)) (node (lf 3260687) (lf 891787498916200456) (lf 3260687) (lf 3260687))) (node (node (lf 48929945346057) (lf 1080989263955099748) (lf 48929945346057) (lf 48929945346057)) (node (lf 1107989974220062870) (lf 900818887560986676) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123710025113761) (lf 9150621013826612281444) (lf 123710025113761) (lf 123710025113761)) (node (lf 3342667) (lf 108861718052886) (lf 3342667) (lf 3342667))) (node (node (lf 35736342749209) (lf 1080947480969297944) (lf 35736342749209) (lf 35736342749209)) (node (lf 1876165) (lf 1008906378532306998) (lf 1876165) (lf 1876165)) (node (lf 1630363545429098538) (lf 1130494776270176282) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 963853892201398296) (lf 8781559997477323096102) (lf 963853892201398296) (lf 963853892201398296))))) (node (node (node (node (lf 77978150488493595035746308) (lf 900805696709787676) (lf 130853695766576) (lf 77978150488493595035746308)) (node (lf 864779649611399312) (lf 8265105198911463276568) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 7896134315035445444742) (lf 1116992771602710582) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132507192058031) (lf 1130525562998865952) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 80999653353768227677749252) (lf 100064618299446) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 58827831877675) (lf 8855301932278463594524) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027448519) (lf 8855446067257749012544) (lf 14027448519) (lf 14027448519)) (node (lf 2097401) (lf 855760904141242376) (lf 2097401) (lf 2097401))) (node (node (lf 7748434236364146507923) (lf 1035945571099918422) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030833297) (lf 8265105209906579554348) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526426882121) (lf 1035945569153761366) (lf 66526426882121) (lf 66526426882121)) (node (lf 3309863) (lf 855771899526119436) (lf 3309863) (lf 3309863))) (node (node (lf 50031738724379) (lf 9329164394) (lf 50031738724379) (lf 50031738724379)) (node (lf 1581121) (lf 8412724202890844700724) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 1130496974085505032) (lf 1876069) (lf 1876069)) (node (lf 3342697) (lf 8191120065332397817882) (lf 3342697) (lf 3342697)))) (node (node (node (lf 7158066364012550996100) (lf 1116978478823964700) (lf 114362497499206) (lf 7158066364012550996100)) (node (lf 15235113123) (lf 9150593950447406153752) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852101) (lf 1080981565829988410) (lf 48933703852101) (lf 48933703852101)) (node (lf 141303419117745) (lf 1130525563401519142) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 385055) (lf 9328869434) (lf 385055) (lf 385055)) (node (lf 26941055082509) (lf 9150548916650155622428) (lf 26941055082509) (lf 26941055082509)) (node (lf 16174948559) (lf 8486466154184659615816) (lf 16174948559) (lf 16174948559)) (node (lf 17248952513) (lf 7305658325498614562824) (lf 17248952513) (lf 17248952513))) (node (node (lf 10268876933) (lf 126452897726554) (lf 10268876933) (lf 10268876933)) (node (lf 12282388627) (lf 9150620983040286703660) (lf 12282388627) (lf 12282388627)) (node (lf 794715) (lf 1117018059967332442) (lf 794715) (lf 794715)) (node (lf 3506485) (lf 122055186694156) (lf 3506485) (lf 3506485))) (node (node (lf 18143888187405) (lf 774702702684110872) (lf 18143888187405) (lf 18143888187405)) (node (lf 4765294659) (lf 1116991671688314932) (lf 4765294659) (lf 4765294659)) (node (lf 6912794663) (lf 16845471756) (lf 6912794663) (lf 6912794663)) (node (lf 3252619) (lf 855777398426517536) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221666949) (lf 1116987274916986924) (lf 114361960693840) (lf 13221666949)) (node (lf 15369412773) (lf 8486276978811053899804) (lf 15369412773) (lf 15369412773)) (node (lf 936859236700815496) (lf 126450951569466) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2023603) (lf 1130525564072607792) (lf 2023603) (lf 2023603))) (node (node (lf 2214731789) (lf 105562445135936) (lf 2214731789) (lf 2214731789)) (node (lf 3288719403) (lf 9150611967044938924060) (lf 3288719403) (lf 3288719403)) (node (lf 6107619411) (lf 9150593976835685220424) (lf 6107619411) (lf 6107619411)) (node (lf 3383707) (lf 122054918258696) (lf 3383707) (lf 3383707))) (node (node (lf 118209782145171) (lf 123154631311456) (lf 118209782145171) (lf 118209782145171)) (node (lf 1396180759362289702) (lf 1026919677798334516) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 15034212566) (lf 1026943868799320160) (lf 15034212566) (lf 15034212566)) (node (lf 3473729) (lf 108861583835156) (lf 3473729) (lf 3473729))) (node (node (lf 846764701413228684) (lf 819738698957897752) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 11953940559313576148996) (lf 8265042165009354391606) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8121016421) (lf 1130494776001740822) (lf 8121016421) (lf 8121016421)) (node (lf 3539327) (lf 11006574628) (lf 3539327) (lf 3539327)))) (node (node (node (lf 10268778629) (lf 1008905281906409524) (lf 10268778629) (lf 10268778629)) (node (lf 15503646887) (lf 8412535038512355262492) (lf 15503646887) (lf 15503646887)) (node (lf 114362766885004) (lf 9150485886046581620800) (lf 114362766885004) (lf 114362766885004)) (node (lf 7986798679) (lf 1130517868833275972) (lf 7986798679) (lf 7986798679))) (node (node (lf 11879587985) (lf 1008916274136809483) (lf 11879587985) (lf 11879587985)) (node (lf 1450033) (lf 819749696221659180) (lf 1450033) (lf 1450033)) (node (lf 48934106488855) (lf 1026938369496268886) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195157) (lf 936823495189987336) (lf 3195157) (lf 3195157))) (node (node (lf 48930482233353) (lf 1117018059967332363) (lf 48930482233353) (lf 48930482233353)) (node (lf 172627285393434) (lf 900818888634728500) (lf 172627285393434) (lf 172627285393434)) (node (lf 123709957996704) (lf 125352782151780) (lf 123709957996704) (lf 123709957996704)) (node (lf 3342673) (lf 130851950936086) (lf 3342673) (lf 3342673))) (node (node (lf 35736342732817) (lf 864774697379168280) (lf 35736342732817) (lf 35736342732817)) (node (lf 1630279) (lf 1116992771199811638) (lf 1630279) (lf 1630279)) (node (lf 1974509) (lf 138001461231642) (lf 1974509) (lf 1974509)) (node (lf 1026904284635267083) (lf 8781442906086034505770) (lf 1026904284635267083) (lf 1026904284635267083))))) (node (node (node (node (lf 1335429) (lf 85771235835932) (lf 1071953475720118320) (lf 1335429)) (node (lf 1008911880453030032) (lf 9150548914451132366872) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 8486466157489704943750) (lf 1116998268757737530) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131957436039342) (lf 16845668388) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 95118293082253) (lf 1008906381418037302) (lf 95118293082253) (lf 95118293082253)) (node (lf 90067113590792198824411146) (lf 900805693421453340) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972619) (lf 8855464081656258527296) (lf 14966972619) (lf 14966972619)) (node (lf 2105581) (lf 82472499068936) (lf 2105581) (lf 2105581))) (node (node (lf 29138736029701) (lf 1080981567642140758) (lf 29138736029701) (lf 29138736029701)) (node (lf 132504104607889) (lf 1035922479141044268) (lf 132504104607889) (lf 132504104607889)) (node (lf 53332287234073) (lf 1117010363385987158) (lf 53332287234073) (lf 53332287234073)) (node (lf 3375405) (lf 6272640659568023879692) (lf 3375405) (lf 3375405))) (node (node (lf 85232590831888008332066826) (lf 131950724497520) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691421873) (lf 9150593965840568942644) (lf 106115691421873) (lf 106115691421873)) (node (lf 125909316706469) (lf 1130512367248523272) (lf 125909316706469) (lf 125909316706469)) (node (lf 3457387) (lf 108861986488346) (lf 3457387) (lf 3457387)))) (node (node (node (lf 4630585349) (lf 94567328596012) (lf 13959364688) (lf 4630585349)) (node (lf 55528894275619) (lf 9150611964845915668504) (lf 55528894275619) (lf 55528894275619)) (node (lf 48933166948361) (lf 126450683035706) (lf 48933166948361) (lf 48933166948361)) (node (lf 9445818464107209818288) (lf 1130511270018580522) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1187979) (lf 126453166161978) (lf 1187979) (lf 1187979)) (node (lf 1351106279510409228) (lf 1035913683048022044) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 15101206729) (lf 963880279876485192) (lf 15101206729) (lf 15101206729)) (node (lf 3187075) (lf 855777396815904776) (lf 3187075) (lf 3187075))) (node (node (lf 12147990677) (lf 9329000538) (lf 12147990677) (lf 12147990677)) (node (lf 169328347856916) (lf 94566456573996) (lf 169328347856916) (lf 169328347856916)) (node (lf 1826911) (lf 1117019159478976602) (lf 1826911) (lf 1826911)) (node (lf 3424567) (lf 999903580276899852) (lf 3424567) (lf 3424567))) (node (node (lf 88521223397525) (lf 774702704831594520) (lf 88521223397525) (lf 88521223397525)) (node (lf 13356277955) (lf 1116991672091082804) (lf 13356277955) (lf 13356277955)) (node (lf 127008828350631) (lf 1130517865075179532) (lf 127008828350631) (lf 127008828350631)) (node (lf 3449251) (lf 10738139168) (lf 3449251) (lf 3449251)))) (node (node (node (lf 319495) (lf 98959939239947) (lf 7674737355146901635140) (lf 319495)) (node (lf 125906229436549) (lf 7379508363183486566428) (lf 125906229436549) (lf 125906229436549)) (node (lf 1663051) (lf 131948912394298) (lf 1663051) (lf 1663051)) (node (lf 1859795) (lf 16846028880) (lf 1859795) (lf 1859795))) (node (node (lf 3288473609) (lf 1080969473014235200) (lf 3288473609) (lf 3288473609)) (node (lf 7449468971) (lf 9150620974244193681436) (lf 7449468971) (lf 7449468971)) (node (lf 1728659) (lf 8855464086054305038408) (lf 1728659) (lf 1728659)) (node (lf 3326217) (lf 936853185225162760) (lf 3326217) (lf 3326217))) (node (node (lf 963870386017198214) (lf 1117015862219309152) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 105015642742935) (lf 7379562419573154644020) (lf 105015642742935) (lf 105015642742935)) (node (lf 1843297) (lf 1080987063388291168) (lf 1843297) (lf 1843297)) (node (lf 3162439) (lf 84672461881366) (lf 3162439) (lf 3162439))) (node (node (lf 2214846487) (lf 9150404799263056248856) (lf 2214846487) (lf 2214846487)) (node (lf 15369543875) (lf 9150485880549023481910) (lf 15369543875) (lf 15369543875)) (node (lf 8121016393) (lf 138001461198870) (lf 8121016393) (lf 8121016393)) (node (lf 819738704125280280) (lf 8781415882289246978086) (lf 819738704125280280) (lf 819738704125280280)))) (node (node (node (lf 13490135177) (lf 1035926879402246196) (lf 13490135177) (lf 13490135177)) (node (lf 11208532105) (lf 900805692213379100) (lf 11208532105) (lf 11208532105)) (node (lf 1695823) (lf 8412679173491640680512) (lf 1695823) (lf 1695823)) (node (lf 16712130775) (lf 138001997561926) (lf 16712130775) (lf 16712130775))) (node (node (lf 1543675923) (lf 1035937872303685643) (lf 1543675923) (lf 1543675923)) (node (lf 91882494649641645491191824) (lf 1116987273641410604) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 103367511405016791359471638) (lf 1117010363385856086) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3227927) (lf 855765302456254476) (lf 3227927) (lf 3227927))) (node (node (lf 84122774184073) (lf 1080990363466727526) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559213) (lf 8265105214304626065460) (lf 12953559213) (lf 12953559213)) (node (lf 1859683) (lf 1080990361923174502) (lf 1859683) (lf 1859683)) (node (lf 3391835) (lf 882787996242837526) (lf 3391835) (lf 3391835))) (node (node (lf 53330676293649) (lf 9150449835259330035736) (lf 53330676293649) (lf 53330676293649)) (node (lf 98530627489893313900199942) (lf 9150593966940080570422) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941677) (lf 1130517866014703642) (lf 1941677) (lf 1941677)) (node (lf 1080947480969019403) (lf 11409227818) (lf 1080947480969019403) (lf 1080947480969019403))))) (node (node (node (node (lf 1335431) (lf 1026906486276390940) (lf 13557547082) (lf 1335431)) (node (lf 11208532131) (lf 83569997987864) (lf 11208532131) (lf 11208532131)) (node (lf 4899528773) (lf 1026930672914726970) (lf 4899528773) (lf 4899528773)) (node (lf 7584211025) (lf 1130496976098770982) (lf 7584211025) (lf 7584211025))) (node (node (lf 11610988677) (lf 1116992772475125814) (lf 11610988677) (lf 11610988677)) (node (lf 783720904639398026) (lf 8855337961075482624028) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040845519) (lf 9150620994035402981440) (lf 16040845519) (lf 16040845519)) (node (lf 1720444884563640414) (lf 8191029983444245594120) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10268876947) (lf 117656200593419) (lf 10268876947) (lf 10268876947)) (node (lf 3959857203) (lf 8855446056262632734764) (lf 3959857203) (lf 3959857203)) (node (lf 6376087627) (lf 1035951066443415642) (lf 6376087627) (lf 6376087627)) (node (lf 3178801) (lf 7453250294686092181516) (lf 3178801) (lf 3178801))) (node (node (lf 10403070090) (lf 7379400274593406222360) (lf 10403070090) (lf 10403070090)) (node (lf 106115557105825) (lf 8855464075059188760628) (lf 106115557105825) (lf 106115557105825)) (node (lf 1062975421309026468) (lf 1130525561388253192) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3244399) (lf 891817190159335450) (lf 3244399) (lf 3244399)))) (node (node (node (lf 9463472261) (lf 94567328858156) (lf 891820491110137924) (lf 9463472261)) (node (lf 12148056227) (lf 1035911485635477528) (lf 12148056227) (lf 12148056227)) (node (lf 5436416009) (lf 1026943867054456890) (lf 5436416009) (lf 5436416009)) (node (lf 974899) (lf 138000118513706) (lf 974899) (lf 974899))) (node (node (lf 1433739) (lf 136347495383051) (lf 1433739) (lf 1433739)) (node (lf 97318390243469) (lf 8412724189696705167388) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101206673) (lf 109958277054536) (lf 15101206673) (lf 15101206673)) (node (lf 3252619) (lf 8781415865796572561416) (lf 3252619) (lf 3252619))) (node (node (lf 30238247673875) (lf 136348770959450) (lf 30238247673875) (lf 30238247673875)) (node (lf 99517816152213) (lf 7379517383576880857140) (lf 99517816152213) (lf 99517816152213)) (node (lf 69825498701911) (lf 8456585306) (lf 69825498701911) (lf 69825498701911)) (node (lf 3440955) (lf 6272586620770541846548) (lf 3440955) (lf 3440955))) (node (node (lf 103914386186389) (lf 774702707247513624) (lf 103914386186389) (lf 103914386186389)) (node (lf 13624729795) (lf 1026920777309962294) (lf 13624729795) (lf 13624729795)) (node (lf 135805189808295) (lf 1130491477332590612) (lf 135805189808295) (lf 135805189808295)) (node (lf 3219847) (lf 999903581619077152) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1368199) (lf 900818890849321012) (lf 936857580050448454) (lf 1368199)) (node (lf 10847144907794593103878) (lf 8412526031313100505116) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291233317385788735498) (lf 131949851967546) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023543) (lf 138001864179780) (lf 2023543) (lf 2023543))) (node (node (lf 5436219409) (lf 105562176995392) (lf 5436219409) (lf 5436219409)) (node (lf 12819243183) (lf 85770363551772) (lf 12819243183) (lf 12819243183)) (node (lf 1720516) (lf 9150620998433449492552) (lf 1720516) (lf 1720516)) (node (lf 3326221) (lf 7674728314962298044424) (lf 3326221) (lf 3326221))) (node (node (lf 13745439023113) (lf 1035953267681312868) (lf 13745439023113) (lf 13745439023113)) (node (lf 855784546461073558) (lf 8412580087702768582708) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332690018337) (lf 1080987064327864416) (lf 53332690018337) (lf 53332690018337)) (node (lf 3342663) (lf 6494019608349008805910) (lf 3342663) (lf 3342663))) (node (node (lf 6375596055) (lf 1008889885857628184) (lf 6375596055) (lf 6375596055)) (node (lf 13490495621) (lf 8486466144289054965814) (lf 13490495621) (lf 13490495621)) (node (lf 8121098313) (lf 1130517865746268182) (lf 8121098313) (lf 8121098313)) (node (lf 900803493189844999) (lf 891817190964641830) (lf 900803493189844999) (lf 900803493189844999)))) (node (node (node (lf 221195) (lf 98963160465419) (lf 221195) (lf 221195)) (node (lf 11812520100) (lf 1116978477548388380) (lf 11812520100) (lf 11812520100)) (node (lf 7449747535) (lf 963875881829974080) (lf 7449747535) (lf 7449747535)) (node (lf 16577650871) (lf 138002265997386) (lf 16577650871) (lf 16577650871))) (node (node (lf 10134659219) (lf 1117002668079775816) (lf 10134659219) (lf 10134659219)) (node (lf 132503030849709) (lf 900814489514475564) (lf 132503030849709) (lf 132503030849709)) (node (lf 999917328870719638) (lf 1008923971389489238) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3490073) (lf 6493929530858903093260) (lf 3490073) (lf 3490073))) (node (node (lf 87971199107220) (lf 1117019160754192486) (lf 87971199107220) (lf 87971199107220)) (node (lf 12684992669) (lf 9150548929844295155764) (lf 12684992669) (lf 12684992669)) (node (lf 7181459523) (lf 1117019159881777254) (lf 7181459523) (lf 7181459523)) (node (lf 3244383) (lf 6272613645666841002010) (lf 3244383) (lf 3244383))) (node (node (lf 106113677893785) (lf 8265042148516679974936) (lf 106113677893785) (lf 106113677893785)) (node (lf 118210990497987) (lf 9150611981338590085174) (lf 118210990497987) (lf 118210990497987)) (node (lf 69826572574823) (lf 1130496975696117792) (lf 69826572574823) (lf 69826572574823)) (node (lf 774704900767711243) (lf 104465013866538) (lf 774704900767711243) (lf 774704900767711243)))))) (node (node (node (node (node (lf 286727) (lf 85765799510027) (lf 108863462883376) (lf 286727)) (node (lf 123705863905425) (lf 9150485864056349065240) (lf 123705863905425) (lf 123705863905425)) (node (lf 127007486173379) (lf 1116992771199942710) (lf 127007486173379) (lf 127007486173379)) (node (lf 69826438291503) (lf 1130514567882424352) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1400971) (lf 1116991671687872523) (lf 1400971) (lf 1400971)) (node (lf 1400875) (lf 8265006121918684200988) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 1116998268757950528) (lf 7449731143) (lf 7449731143)) (node (lf 17181909238) (lf 1130534362313244752) (lf 17181909238) (lf 17181909238))) (node (node (lf 14161207443) (lf 1026938371845161046) (lf 14161207443) (lf 14161207443)) (node (lf 11879686289) (lf 9150485875051465343020) (lf 11879686289) (lf 11879686289)) (node (lf 53332287348809) (lf 8855464093750886432854) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211559) (lf 7453178237092054122508) (lf 3211559) (lf 3211559))) (node (node (lf 32437673631771) (lf 131950724382826) (lf 32437673631771) (lf 32437673631771)) (node (lf 12886466734) (lf 1080962874132348980) (lf 12886466734) (lf 12886466734)) (node (lf 15504007363) (lf 1130485978969063432) (lf 15504007363) (lf 15504007363)) (node (lf 3424613) (lf 855777398023864346) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1335443) (lf 1080949679992307723) (lf 108864805060676) (lf 1335443)) (node (lf 12013854883) (lf 8486511163792654336024) (lf 12013854883) (lf 12013854883)) (node (lf 5973286983) (lf 1008923970718318650) (lf 5973286983) (lf 5973286983)) (node (lf 141303419363537) (lf 1130514568285077542) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 647185) (lf 117653516009483) (lf 647185) (lf 647185)) (node (lf 26941055131685) (lf 8412679153700431380508) (lf 26941055131685) (lf 26941055131685)) (node (lf 101553901350691461298454544) (lf 963880277460566088) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17249018081) (lf 87970057289736) (lf 17249018081) (lf 17249018081))) (node (node (lf 99516339658901) (lf 125351037190151) (lf 99516339658901) (lf 99516339658901)) (node (lf 12148170915) (lf 1026915281496997932) (lf 12148170915) (lf 12148170915)) (node (lf 52232909840411) (lf 1035953265466703962) (lf 52232909840411) (lf 52232909840411)) (node (lf 3391797) (lf 12751831052) (lf 3391797) (lf 3391797))) (node (node (lf 15944730714125) (lf 8855139800492854706200) (lf 15944730714125) (lf 15944730714125)) (node (lf 1153027620231053472) (lf 9150620987438333214772) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 7449927751) (lf 1130494775330652172) (lf 7449927751) (lf 7449927751)) (node (lf 3424627) (lf 891797394520850458) (lf 3424627) (lf 3424627)))) (node (node (node (lf 11074117765) (lf 94567328989228) (lf 999907981678854214) (lf 11074117765)) (node (lf 11611185285) (lf 1116976278928293912) (lf 11611185285) (lf 11611185285)) (node (lf 114912455598217) (lf 1080989262411497530) (lf 114912455598217) (lf 114912455598217)) (node (lf 2056439) (lf 1130514568956166192) (lf 2056439) (lf 2056439))) (node (node (lf 927837190414745734) (lf 963875882433953856) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 8707709974640019669132) (lf 8486529180390187106332) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 132506252353681) (lf 8486511190180933402696) (lf 132506252353681) (lf 132506252353681)) (node (lf 3449251) (lf 108860778528776) (lf 3449251) (lf 3449251))) (node (node (lf 100615582834835) (lf 1026943869671735392) (lf 100615582834835) (lf 100615582834835)) (node (lf 846776247694688404) (lf 900818886352912436) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 105784551419033653416149022) (lf 1026943867457142880) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3375425) (lf 855771900062990356) (lf 3375425) (lf 3375425))) (node (node (lf 103914386137229) (lf 8412526029114077249560) (lf 103914386137229) (lf 103914386137229)) (node (lf 8338874188302428700867) (lf 9150449851752004452406) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1108016365720617126) (lf 1130517865612050452) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3441023) (lf 8781415881189735350308) (lf 3441023) (lf 3441023)))) (node (node (node (lf 9740205138888510980100) (lf 98965375369268) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15503515811) (lf 819740897981153308) (lf 15503515811) (lf 15503515811)) (node (lf 15906513093) (lf 8412616123096857378880) (lf 15906513093) (lf 15906513093)) (node (lf 8523800679) (lf 138003609010270) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805715081) (lf 109960491647048) (lf 10805715081) (lf 10805715081)) (node (lf 12819226791) (lf 8264952087519248678956) (lf 12819226791) (lf 12819226791)) (node (lf 1761367) (lf 1080973870188331080) (lf 1761367) (lf 1761367)) (node (lf 3293455) (lf 8781541966586139164680) (lf 3293455) (lf 3293455))) (node (node (lf 18143619751945) (lf 1080989262411497483) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653868811560468630) (lf 8265042163909842763828) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 141302345490593) (lf 1035953267077333092) (lf 141302345490593) (lf 141302345490593)) (node (lf 3178833) (lf 111060741341206) (lf 3178833) (lf 3178833))) (node (node (lf 53330676293663) (lf 1116976278525132824) (lf 53330676293663) (lf 53330676293663)) (node (lf 1613957) (lf 1026920777310224438) (lf 1613957) (lf 1613957)) (node (lf 1630363545428901930) (lf 1130496975293464602) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 83571944144920) (lf 96768432144426) (lf 83571944144920) (lf 83571944144920))))) (node (node (node (node (lf 1106053) (lf 963856087935844363) (lf 999903582692818992) (lf 1106053)) (node (lf 1008894837687255184) (lf 8412679151501408124952) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 8486430125394151096454) (lf 900825483422728250) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131957436235982) (lf 1130534359092019232) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 9887580933094851559428) (lf 900819990092513334) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 32438747488291) (lf 9150449837458353291292) (lf 32438747488291) (lf 32438747488291)) (node (lf 14966989007) (lf 9150593972437638709312) (lf 14966989007) (lf 14966989007)) (node (lf 2105595) (lf 81372987424776) (lf 2105595) (lf 2105595))) (node (node (lf 1220629) (lf 1035945568885194763) (lf 1220629) (lf 1220629)) (node (lf 12953460881) (lf 8486466138791496826924) (lf 12953460881) (lf 12953460881)) (node (lf 48934106505241) (lf 8855473100950141190230) (lf 48934106505241) (lf 48934106505241)) (node (lf 3162411) (lf 720652912099065868) (lf 3162411) (lf 3162411))) (node (node (lf 50031738740763) (lf 1117024658043895920) (lf 50031738740763) (lf 50031738740763)) (node (lf 21475369008) (lf 8486511179185817124916) (lf 21475369008) (lf 21475369008)) (node (lf 6778806309) (lf 1130500272620437512) (lf 6778806309) (lf 6778806309)) (node (lf 3359083) (lf 8781415875692177211418) (lf 3359083) (lf 3359083)))) (node (node (node (lf 872488965) (lf 85770362912779) (lf 13288276038) (lf 872488965)) (node (lf 8338730055520019054755) (lf 1008889887871205400) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436416069) (lf 1117010363385823290) (lf 5436416069) (lf 5436416069)) (node (lf 1153054011731837136) (lf 1130500274902138922) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 647199) (lf 123154631229498) (lf 647199) (lf 647199)) (node (lf 1351106279510458404) (lf 963856090620674076) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 123709085573321) (lf 963880278534307912) (lf 123709085573321) (lf 123709085573321)) (node (lf 17248821441) (lf 747672310840082440) (lf 17248821441) (lf 17248821441))) (node (node (lf 12147957909) (lf 126450683035659) (lf 12147957909) (lf 12147957909)) (node (lf 819754100241744018) (lf 1035922480751755308) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 745501) (lf 125352782102618) (lf 745501) (lf 745501)) (node (lf 3522869) (lf 130851279847436) (lf 3522869) (lf 3522869))) (node (node (lf 2214830101) (lf 7084324427007554584600) (lf 2214830101) (lf 2214830101)) (node (lf 5033730115) (lf 98964503085108) (lf 5033730115) (lf 5033730115)) (node (lf 61029808136231) (lf 138001461116940) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375481) (lf 7305676353091263610912) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13221798021) (lf 94567329153068) (lf 999913479236993104) (lf 13221798021)) (node (lf 15369281669) (lf 9150359765465805717532) (lf 15369281669) (lf 15369281669)) (node (lf 110514207752328) (lf 1080990361923141690) (lf 110514207752328) (lf 110514207752328)) (node (lf 2056419) (lf 2056382) (lf 2056419) (lf 2056419))) (node (node (lf 3288473613) (lf 1008911876090232843) (lf 3288473613) (lf 3288473613)) (node (lf 3288719399) (lf 1026906485403975708) (lf 3288719399) (lf 3288719399)) (node (lf 5839151171) (lf 1008916276150272072) (lf 5839151171) (lf 5839151171)) (node (lf 3178761) (lf 882809989696618504) (lf 3178761) (lf 3178761))) (node (node (lf 819738705199775878) (lf 1080987063388209163) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1396180759362289686) (lf 1035926877187293236) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 15034212558) (lf 8855473106447699329120) (lf 15034212558) (lf 15034212558)) (node (lf 3522881) (lf 111060607123476) (lf 3522881) (lf 3522881))) (node (node (lf 846763051944411276) (lf 7379517368183718068248) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 13490495683) (lf 8412616117599299239990) (lf 13490495683) (lf 13490495683)) (node (lf 6913040457) (lf 1130496975025029142) (lf 6913040457) (lf 6913040457)) (node (lf 702645113813434392) (lf 122056797306916) (lf 702645113813434392) (lf 702645113813434392)))) (node (node (node (lf 13490004101) (lf 1026919680147488820) (lf 13490004101) (lf 13490004101)) (node (lf 127005875298467) (lf 8855256896282189807644) (lf 127005875298467) (lf 127005875298467)) (node (lf 129756332376204) (lf 900825487046672448) (lf 129756332376204) (lf 129756332376204)) (node (lf 7986798647) (lf 138001863344196) (lf 7986798647) (lf 7986798647))) (node (node (lf 14027071633) (lf 1008916277022687304) (lf 14027071633) (lf 14027071633)) (node (lf 62126769446957) (lf 9150404810258172526636) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232641372183) (lf 1035945568885227606) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227925) (lf 999873890375893000) (lf 3227925) (lf 3227925))) (node (node (lf 10330573015638421454868) (lf 1117018061242564708) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 172627285327898) (lf 8855337974269622157364) (lf 172627285327898) (lf 172627285327898)) (node (lf 140752589668512) (lf 9150666049822886068324) (lf 140752589668512) (lf 140752589668512)) (node (lf 3359063) (lf 891817189890899990) (lf 3359063) (lf 3359063))) (node (node (lf 53330676293661) (lf 8265006119719660945432) (lf 53330676293661) (lf 53330676293661)) (node (lf 47833655337027) (lf 100064014581814) (lf 47833655337027) (lf 47833655337027)) (node (lf 16175177901) (lf 1130511268944838682) (lf 16175177901) (lf 16175177901)) (node (lf 1026904287253135384) (lf 12752076842) (lf 1026904287253135384) (lf 1026904287253135384))))) (node (node (node (node (lf 1597573) (lf 1008892084880637963) (lf 8781650074967428808752) (lf 1597573)) (node (lf 1335331) (lf 963853891597418520) (lf 1335331) (lf 1335331)) (node (lf 1646665) (lf 963880277192015930) (lf 1646665) (lf 1646665)) (node (lf 1080995317645164718) (lf 138001461313572) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10537279629) (lf 1035927979182309430) (lf 10537279629) (lf 10537279629)) (node (lf 90068884478223274941366282) (lf 8265042150715703230492) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714443) (lf 9150611986836148224064) (lf 16040714443) (lf 16040714443)) (node (lf 2105533) (lf 855766401699463176) (lf 2105533) (lf 2105533))) (node (node (lf 83417800140907063963435012) (lf 1117010364392734806) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8855301943827497320592) (lf 1116987273641672748) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 66526963769369) (lf 1080981566769725526) (lf 66526963769369) (lf 66526963769369)) (node (lf 3440941) (lf 93467883945996) (lf 3440941) (lf 3440941))) (node (node (lf 85232590957989897477251082) (lf 136347898544139) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115691421857) (lf 1008905281033994292) (lf 106115691421857) (lf 106115691421857)) (node (lf 129757741859012) (lf 1130514566271811592) (lf 129757741859012) (lf 129757741859012)) (node (lf 3506539) (lf 111061009776666) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1409392645) (lf 864785695783780396) (lf 14898937944) (lf 1409392645)) (node (lf 55528894341157) (lf 1026904286380720152) (lf 55528894341157) (lf 55528894341157)) (node (lf 4899512329) (lf 131948912263226) (lf 4899512329) (lf 4899512329)) (node (lf 1153054011731607728) (lf 1130512369530224682) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 1187975) (lf 9329000506) (lf 1187975) (lf 1187975)) (node (lf 97318390292645) (lf 1080949679992815644) (lf 97318390292645) (lf 97318390292645)) (node (lf 16174948553) (lf 1008916274136957000) (lf 16174948553) (lf 16174948553)) (node (lf 3195139) (lf 7305676339897124077576) (lf 3195139) (lf 3195139))) (node (node (lf 12147925125) (lf 131950724382810) (lf 12147925125) (lf 12147925125)) (node (lf 1387137825643986964) (lf 9150666019036560490540) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332690034775) (lf 126452293746778) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522871) (lf 891789697939456012) (lf 3522871) (lf 3522871))) (node (node (lf 88521223397517) (lf 8264916047727113371672) (lf 88521223397517) (lf 88521223397517)) (node (lf 13624713411) (lf 900819985864540214) (lf 13624713411) (lf 13624713411)) (node (lf 135805726941383) (lf 1130525561656688652) (lf 135805726941383) (lf 135805726941383)) (node (lf 3506553) (lf 122056528871456) (lf 3506553) (lf 3506553)))) (node (node (node (lf 581639) (lf 864790088797028363) (lf 891820484265033796) (lf 581639)) (node (lf 8412526040113556504708) (lf 7896017197248293535772) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 58829979639883) (lf 136347495776314) (lf 58829979639883) (lf 58829979639883)) (node (lf 1859763) (lf 2056280) (lf 1859763) (lf 1859763))) (node (node (lf 5435957257) (lf 1116998269764829248) (lf 5435957257) (lf 5435957257)) (node (lf 7449468967) (lf 1035913684658733084) (lf 7449468967) (lf 7449468967)) (node (lf 14430134467) (lf 9150611991234194735176) (lf 14430134467) (lf 14430134467)) (node (lf 3178765) (lf 104462732165128) (lf 3178765) (lf 3178765))) (node (node (lf 963870385950048390) (lf 123154363039840) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 135802505322663) (lf 7896071253637961613364) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510338129) (lf 1117015860944126048) (lf 6510338129) (lf 6510338129)) (node (lf 3211591) (lf 87970996813846) (lf 3211591) (lf 3211591))) (node (node (lf 6375612447) (lf 900803493190123544) (lf 6375612447) (lf 6375612447)) (node (lf 15369543875) (lf 900819989488533558) (lf 15369543875) (lf 15369543875)) (node (lf 8121098341) (lf 1130511268676403222) (lf 8121098341) (lf 8121098341)) (node (lf 83566776221707) (lf 12752044070) (lf 83566776221707) (lf 83566776221707)))) (node (node (node (lf 7379382255801213173892) (lf 1035926877187244043) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879637129) (lf 85767947239452) (lf 11879637129) (lf 11879637129)) (node (lf 5436465227) (lf 8486466149786613104704) (lf 5436465227) (lf 5436465227)) (node (lf 16712130743) (lf 1130525565549002822) (lf 16712130743) (lf 16712130743))) (node (node (lf 1812111379) (lf 1035937874786959432) (lf 1812111379) (lf 1812111379)) (node (lf 11216124835161333678096) (lf 864785692495446060) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 118211661586583) (lf 117656200626262) (lf 118211661586583) (lf 118211661586583)) (node (lf 3277079) (lf 666609716570521612) (lf 3277079) (lf 3277079))) (node (node (lf 88520954929289) (lf 1080990363735162982) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953559197) (lf 8412679166894570913844) (lf 12953559197) (lf 12953559197)) (node (lf 6913040483) (lf 1117019159479009382) (lf 6913040483) (lf 6913040483)) (node (lf 3490139) (lf 891795195497594902) (lf 3490139) (lf 3490139))) (node (node (lf 87045020344130017658339344) (lf 864774699795087384) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 98531217785703672605851654) (lf 1008906380545622070) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1957999) (lf 1130525562596212762) (lf 1957999) (lf 1957999)) (node (lf 1080947482781679640) (lf 122057199960106) (lf 1080947482781679640) (lf 1080947482781679640))))) (node (node (node (node (lf 1597575) (lf 1035913683047514123) (lf 13960200272) (lf 1597575)) (node (lf 11476967587) (lf 1080947480969560088) (lf 11476967587) (lf 11476967587)) (node (lf 40136939708425) (lf 1080973869248479290) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584210993) (lf 1130500274633703462) (lf 7584210993) (lf 7584210993))) (node (node (lf 11611119757) (lf 100064887291958) (lf 11611119757) (lf 11611119757)) (node (lf 95669055742090) (lf 9150485866255372320796) (lf 95669055742090) (lf 95669055742090)) (node (lf 1712209) (lf 1116998268758081600) (lf 1712209) (lf 1712209)) (node (lf 210015244697710) (lf 6125012661583527231496) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 99516339626131) (lf 117657073336406) (lf 99516339626131) (lf 99516339626131)) (node (lf 3557187619) (lf 9150593961442522431532) (lf 3557187619) (lf 3557187619)) (node (lf 6376087579) (lf 123152416637018) (lf 6376087579) (lf 6376087579)) (node (lf 3211569) (lf 765688908372852748) (lf 3211569) (lf 3211569))) (node (node (lf 1286173) (lf 7895909108658213191704) (lf 1286173) (lf 1286173)) (node (lf 141300197630113) (lf 9150611980239078457396) (lf 141300197630113) (lf 141300197630113)) (node (lf 129757741613220) (lf 1130484879725854732) (lf 129757741613220) (lf 129757741613220)) (node (lf 3285391) (lf 909831588668850202) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000343173) (lf 1008900880973791243) (lf 936856487383924804) (lf 10000343173)) (node (lf 15369281699) (lf 1116976278525526040) (lf 15369281699) (lf 15369281699)) (node (lf 5973286921) (lf 1035951066443415610) (lf 5973286921) (lf 5973286921)) (node (lf 811091) (lf 1130525563669954602) (lf 811091) (lf 811091))) (node (node (lf 1695883) (lf 136348770959418) (lf 1695883) (lf 1695883)) (node (lf 6936768500368374268044) (lf 8486511165991677591580) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16174948497) (lf 1080973869248626760) (lf 16174948497) (lf 16174948497)) (node (lf 3260675) (lf 855780695350837256) (lf 3260675) (lf 3260675))) (node (node (lf 47832447000599) (lf 9060728922) (lf 47832447000599) (lf 47832447000599)) (node (lf 103915996881045) (lf 819754094268170292) (lf 103915996881045) (lf 103915996881045)) (node (lf 69825364451415) (lf 1117024657037197402) (lf 69825364451415) (lf 69825364451415)) (node (lf 3473723) (lf 855768601528057876) (lf 3473723) (lf 3473723))) (node (node (lf 103914386186381) (lf 7379508360984463310872) (lf 103914386186381) (lf 103914386186381)) (node (lf 14161600707) (lf 1080963973643714614) (lf 14161600707) (lf 14161600707)) (node (lf 1108016365720846534) (lf 1130500273425743892) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3416479) (lf 1071961175657136160) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1630343) (lf 963869285364187188) (lf 936859779073704010) (lf 1630343)) (node (lf 10847144912193109417990) (lf 8486313007608072929308) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 113263322349706) (lf 136347898544186) (lf 113263322349706) (lf 113263322349706)) (node (lf 8523817079) (lf 138001998397510) (lf 8523817079) (lf 8523817079))) (node (node (lf 9731940489) (lf 105561572507659) (lf 9731940489) (lf 9731940489)) (node (lf 16040468655) (lf 9150666010240467468316) (lf 16040468655) (lf 16040468655)) (node (lf 1720468) (lf 1035937873914544200) (lf 1720468) (lf 1720468)) (node (lf 3162383) (lf 882780299661443080) (lf 3162383) (lf 3162383))) (node (node (lf 48929945346069) (lf 1035953267949748324) (lf 48929945346069) (lf 48929945346069)) (node (lf 1107989974220161190) (lf 8486367063997741006900) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 53332689952801) (lf 1117015861346893920) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195211) (lf 855777397755428886) (lf 3195211) (lf 3195211))) (node (node (lf 1318945) (lf 1026904284635545624) (lf 1318945) (lf 1318945)) (node (lf 15369576645) (lf 8855401025763917086774) (lf 15369576645) (lf 15369576645)) (node (lf 1621361844068057160) (lf 137998776336406) (lf 1621361844068057160) (lf 1621361844068057160)) (node (lf 900803497418096664) (lf 999903582021730342) (lf 900803497418096664) (lf 900803497418096664)))) (node (node (node (lf 352267) (lf 98965375500340) (lf 352267) (lf 352267)) (node (lf 96768164659336) (lf 85770363158556) (lf 96768164659336) (lf 96768164659336)) (node (lf 5302214727) (lf 1008911876090445888) (lf 5302214727) (lf 5302214727)) (node (lf 2039929) (lf 1130525565817438282) (lf 2039929) (lf 2039929))) (node (node (lf 10403094675) (lf 109960223506504) (lf 10403094675) (lf 10403094675)) (node (lf 12953460911) (lf 8265042159511796252716) (lf 12953460911) (lf 12953460911)) (node (lf 1108007568553951382) (lf 8855446079352376918102) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3195163) (lf 82472767504396) (lf 3195163) (lf 3195163))) (node (node (lf 84122707067016) (lf 126452897923174) (lf 84122707067016) (lf 84122707067016)) (node (lf 864795044384964764) (lf 1008905279020679220) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 7181459491) (lf 1117024657037197418) (lf 7181459491) (lf 7181459491)) (node (lf 3277151) (lf 855771900465643546) (lf 3277151) (lf 3277151))) (node (node (lf 123705863938201) (lf 8412616101106624823320) (lf 123705863938201) (lf 123705863938201)) (node (lf 127007083520195) (lf 1026920779055136822) (lf 127007083520195) (lf 127007083520195)) (node (lf 69826438324327) (lf 1130500274231050272) (lf 69826438324327) (lf 69826438324327)) (node (lf 774704907143184412) (lf 1071961176328224810) (lf 774704907143184412) (lf 774704907143184412)))))) (node (node (node (node (node (lf 548883) (lf 85771235573788) (lf 11811881008) (lf 548883)) (node (lf 123708011454617) (lf 900803496814116888) (lf 123708011454617) (lf 123708011454617)) (node (lf 127008023044291) (lf 9150666024534118629430) (lf 127008023044291) (lf 127008023044291)) (node (lf 110620845065368920025317422) (lf 1130517866417356832) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1663115) (lf 1116991672963498036) (lf 1663115) (lf 1663115)) (node (lf 32438747504683) (lf 8412580074508629049372) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449862223) (lf 8412724209487914467392) (lf 7449862223) (lf 7449862223)) (node (lf 17181909238) (lf 138003608223832) (lf 17181909238) (lf 17181909238))) (node (node (lf 12013756563) (lf 1026938372113596502) (lf 12013756563) (lf 12013756563)) (node (lf 16174686381) (lf 900814491930394668) (lf 16174686381) (lf 16174686381)) (node (lf 66526963769431) (lf 9150611998930776129622) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227943) (lf 693631314334793740) (lf 3227943) (lf 3227943))) (node (node (lf 50029859676187) (lf 136347495776267) (lf 50029859676187) (lf 50029859676187)) (node (lf 105565935550638) (lf 1116991671688183860) (lf 105565935550638) (lf 105565935550638)) (node (lf 15504007331) (lf 1130488177992351752) (lf 15504007331) (lf 15504007331)) (node (lf 3457381) (lf 7674611231267590848538) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1597587) (lf 1080949681804935196) (lf 13154058308) (lf 1597587)) (node (lf 15235080355) (lf 1008889886529028120) (lf 15235080355) (lf 15235080355)) (node (lf 48933166964745) (lf 1026938369496236090) (lf 48933166964745) (lf 48933166964745)) (node (lf 132507191877809) (lf 1130517866820010022) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 385035) (lf 117657073008698) (lf 385035) (lf 385035)) (node (lf 26941055131661) (lf 8486466129995403804700) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448521) (lf 8265105225299742343240) (lf 14027448521) (lf 14027448521)) (node (lf 17249018049) (lf 6272640657369000624136) (lf 17249018049) (lf 17249018049))) (node (node (lf 10537345173) (lf 125351037190155) (lf 10537345173) (lf 10537345173)) (node (lf 12148170899) (lf 1035922479409578028) (lf 12148170899) (lf 12148170899)) (node (lf 50033349713947) (lf 125351439925338) (lf 50033349713947) (lf 50033349713947)) (node (lf 3424565) (lf 108861046964236) (lf 3424565) (lf 3424565))) (node (node (lf 1946378261) (lf 9150287705672744402968) (lf 1946378261) (lf 1946378261)) (node (lf 1153027620096835744) (lf 1035926878798266420) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 7449927719) (lf 1130496974353940492) (lf 7449927719) (lf 7449927719)) (node (lf 3506547) (lf 999883785980543002) (lf 3506547) (lf 3506547)))) (node (node (node (lf 13221601413) (lf 1080958477897957420) (lf 1071965575716913222) (lf 13221601413)) (node (lf 15369347237) (lf 7379472334386467536924) (lf 15369347237) (lf 15369347237)) (node (lf 114362699792580) (lf 1117018059967332410) (lf 114362699792580) (lf 114362699792580)) (node (lf 2023651) (lf 1130517867491098672) (lf 2023651) (lf 2023651))) (node (node (lf 1187857) (lf 963875882702389312) (lf 1187857) (lf 1187857)) (node (lf 8707709976289488437388) (lf 1026906484061798428) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8855446076609906933904) (lf 1008916274808094792) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3514795) (lf 111059801817096) (lf 3514795) (lf 3514795))) (node (node (lf 118207768879251) (lf 1035951066443415563) (lf 118207768879251) (lf 118207768879251)) (node (lf 103366241058964) (lf 98962086772788) (lf 103366241058964) (lf 103366241058964)) (node (lf 123710025162959) (lf 8855464099248444571744) (lf 123710025162959) (lf 123710025162959)) (node (lf 3408193) (lf 720657310145576980) (lf 3408193) (lf 3408193))) (node (node (lf 720662262378037388) (lf 8855247886883911794712) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1613893) (lf 7896107283534492270646) (lf 1613893) (lf 1613893)) (node (lf 9076870067985174806694) (lf 1130488178931875862) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473791) (lf 855780697229885476) (lf 3473791) (lf 3473791)))) (node (node (node (lf 9740205143287027277830) (lf 1008905279020367879) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12282355879) (lf 7379517370382741323804) (lf 12282355879) (lf 12282355879)) (node (lf 14027366541) (lf 8486403099391829803072) (lf 14027366541) (lf 14027366541)) (node (lf 8523800663) (lf 138004682752110) (lf 8523800663) (lf 8523800663))) (node (node (lf 11879456905) (lf 1008916274136809479) (lf 11879456905) (lf 11879456905)) (node (lf 16040452263) (lf 9150395803058917769260) (lf 16040452263) (lf 16040452263)) (node (lf 52232775721031) (lf 1117002667207360584) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326223) (lf 909801897425715208) (lf 3326223) (lf 3326223))) (node (node (lf 48930482233365) (lf 1080989264223535204) (lf 48930482233365) (lf 48930482233365)) (node (lf 32439015923739) (lf 8412616116499787612212) (lf 32439015923739) (lf 32439015923739)) (node (lf 141302345375905) (lf 1080989262411546724) (lf 141302345375905) (lf 141302345375905)) (node (lf 3211601) (lf 10067050518) (lf 3211601) (lf 3211601))) (node (node (lf 35736342732825) (lf 7379562404179991855128) (lf 35736342732825) (lf 35736342732825)) (node (lf 15369543813) (lf 1035927976699183158) (lf 15369543813) (lf 15369543813)) (node (lf 1630361895557480490) (lf 1130500273828397082) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 83572212580376) (lf 855780697632538666) (lf 83572212580376) (lf 83572212580376))))) (node (node (node (node (lf 1138821) (lf 963856091493089308) (lf 909823887658270768) (lf 1138821)) (node (lf 1008911880453062808) (lf 8486466127796380549144) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 8486466154191170060422) (lf 105559156588602) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131957436235950) (lf 1130494776941264932) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 9887652990688889487364) (lf 963870384875814966) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 58827831894059) (lf 864776898818342940) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040730831) (lf 1008911878103760960) (lf 16040730831) (lf 16040730831)) (node (lf 2056429) (lf 5682272789415183171592) (lf 2056429) (lf 2056429))) (node (node (lf 29138736029715) (lf 117657073172566) (lf 29138736029715) (lf 29138736029715)) (node (lf 16174817457) (lf 9150548925446248644652) (lf 16174817457) (lf 16174817457)) (node (lf 66526426882073) (lf 9150621006130030886998) (lf 66526426882073) (lf 66526426882073)) (node (lf 3195179) (lf 855774098549407756) (lf 3195179) (lf 3195179))) (node (node (lf 50031738707987) (lf 1117024657037197323) (lf 50031738707987) (lf 50031738707987)) (node (lf 21475368992) (lf 1008905279691817012) (lf 21475368992) (lf 21475368992)) (node (lf 6778560549) (lf 16845438984) (lf 6778560549) (lf 6778560549)) (node (lf 3391851) (lf 855780696558796826) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1409359877) (lf 85771236130844) (lf 122059079008326) (lf 1409359877)) (node (lf 1351717) (lf 8486529178191163850776) (lf 1351717) (lf 1351717)) (node (lf 44535120437257) (lf 123151745499194) (lf 44535120437257) (lf 44535120437257)) (node (lf 1153054011731837104) (lf 16845717546) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 647215) (lf 125353654517818) (lf 647215) (lf 647215)) (node (lf 1351106279510458380) (lf 1008892084881145884) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 132505178595529) (lf 8855401035659521736776) (lf 132505178595529) (lf 132505178595529)) (node (lf 1157561459784024256) (lf 8191102041038283653128) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 99516339626117) (lf 126453166162010) (lf 99516339626117) (lf 99516339626117)) (node (lf 1482805) (lf 1080958476085968940) (lf 1482805) (lf 1482805)) (node (lf 794653) (lf 126450951569498) (lf 794653) (lf 794653)) (node (lf 3359031) (lf 909831587729326092) (lf 3359031) (lf 3359031))) (node (node (lf 2214830093) (lf 7379472332187444281368) (lf 2214830093) (lf 2214830093)) (node (lf 5033746499) (lf 9150666023434607001652) (lf 5033746499) (lf 5033746499)) (node (lf 131407143526599) (lf 1130512367516958732) (lf 131407143526599) (lf 131407143526599)) (node (lf 3408249) (lf 8781415878990712094752) (lf 3408249) (lf 3408249)))) (node (node (node (lf 73735) (lf 819754097288069172) (lf 122058542137432) (lf 73735)) (node (lf 125906229502117) (lf 6715425576528734748700) (lf 125906229502117) (lf 125906229502117)) (node (lf 114362699792520) (lf 1117019159478976570) (lf 114362699792520) (lf 114362699792520)) (node (lf 2056403) (lf 16845946950) (lf 2056403) (lf 2056403))) (node (node (lf 5435957261) (lf 1035933476740448320) (lf 5435957261) (lf 5435957261)) (node (lf 7449485359) (lf 1035913683316555804) (lf 7449485359) (lf 7449485359)) (node (lf 1761491) (lf 8486529204579442917448) (lf 1761491) (lf 1761491)) (node (lf 3211529) (lf 891817188951375880) (lf 3211529) (lf 3211529))) (node (node (lf 963853893275631750) (lf 1080987065200279648) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105015642841255) (lf 1080962874132086836) (lf 105015642841255) (lf 105015642841255)) (node (lf 123160269340878) (lf 9150621011627589025888) (lf 123160269340878) (lf 123160269340878)) (node (lf 3547567) (lf 9932832788) (lf 3547567) (lf 3547567))) (node (node (lf 846764701413179532) (lf 819738701105381400) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 125907571876035) (lf 8486403093894271664182) (lf 125907571876035) (lf 125907571876035)) (node (lf 8121098343) (lf 1130500273559961622) (lf 8121098343) (lf 8121098343)) (node (lf 702645114081869848) (lf 130852890460196) (lf 702645114081869848) (lf 702645114081869848)))) (node (node (node (lf 10268844169) (lf 1026919677798285323) (lf 10268844169) (lf 10268844169)) (node (lf 8486322024707295297670) (lf 9150404801462079504412) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129755929673868) (lf 963875879414054976) (lf 129755929673868) (lf 129755929673868)) (node (lf 7986667575) (lf 1130514570432561222) (lf 7986667575) (lf 7986667575))) (node (node (lf 14027202705) (lf 1026930675532202056) (lf 14027202705) (lf 14027202705)) (node (lf 11215908654132681342992) (lf 94564040261676) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 103367511432038939215151174) (lf 117654858448982) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3277077) (lf 6272559594774731063308) (lf 3277077) (lf 3277077))) (node (node (lf 10330573015638421438472) (lf 125353654730852) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1414162721943142426) (lf 9150485879449511854132) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1153045214564843680) (lf 1080989263351119972) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3408215) (lf 104463671689238) (lf 3408215) (lf 3408215))) (node (node (lf 35736342700049) (lf 8412580072309605793816) (lf 35736342700049) (lf 35736342700049)) (node (lf 47834058006599) (lf 8412724203990356328502) (lf 47834058006599) (lf 47834058006599)) (node (lf 1941733) (lf 1130512368456482842) (lf 1941733) (lf 1941733)) (node (lf 1035911486239457304) (lf 108863060230186) (lf 1035911486239457304) (lf 1035911486239457304))))) (node (node (node (node (lf 1138823) (lf 1008892087766876188) (lf 13154893892) (lf 1138823)) (node (lf 2885984291) (lf 1008889885857890328) (lf 2885984291) (lf 2885984291)) (node (lf 44535120453701) (lf 109957203165242) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407076245678) (lf 1130514568150859812) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 11611021453) (lf 100064887128118) (lf 11611021453) (lf 11611021453)) (node (lf 90068884532267569981440010) (lf 8412616103305648078876) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966972615) (lf 1026926276613275712) (lf 14966972615) (lf 14966972615)) (node (lf 1941693) (lf 7453160220494521352200) (lf 1941693) (lf 1941693))) (node (node (lf 10182728842672787832836) (lf 1117010364661170262) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1466419) (lf 94566456442924) (lf 1466419) (lf 1466419)) (node (lf 66526426767385) (lf 1117010363788755030) (lf 66526426767385) (lf 66526426767385)) (node (lf 3457325) (lf 855777397084340236) (lf 3457325) (lf 3457325))) (node (node (lf 10470252682) (lf 136348771008632) (lf 10470252682) (lf 10470252682)) (node (lf 106115691323553) (lf 8486529193584326639668) (lf 106115691323553) (lf 106115691323553)) (node (lf 129757741858980) (lf 1130517864806744072) (lf 129757741858980) (lf 129757741858980)) (node (lf 3539307) (lf 10335485978) (lf 3539307) (lf 3539307)))) (node (node (node (lf 2483134469) (lf 963864887586111532) (lf 15972810840) (lf 2483134469)) (node (lf 55528894275589) (lf 8855473066865280729112) (lf 55528894275589) (lf 55528894275589)) (node (lf 5973352521) (lf 136347495645242) (lf 5973352521) (lf 5973352521)) (node (lf 1153054011597390000) (lf 1130514568553513002) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 1433745) (lf 131948912001035) (lf 1433745) (lf 1433745)) (node (lf 97318390292621) (lf 1116978477548650524) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027399313) (lf 1026930672914874440) (lf 14027399313) (lf 14027399313)) (node (lf 3219847) (lf 7453250292487068925960) (lf 3219847) (lf 3219847))) (node (node (lf 6641530511650192507012) (lf 136348502523994) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 169328347742228) (lf 1080958477025542188) (lf 169328347742228) (lf 169328347742228)) (node (lf 69825498701915) (lf 131948912394330) (lf 69825498701915) (lf 69825498701915)) (node (lf 3359035) (lf 999876089399148556) (lf 3359035) (lf 3359035))) (node (node (lf 103914654638235) (lf 8486276976612030644248) (lf 103914654638235) (lf 103914654638235)) (node (lf 14161584323) (lf 100061598400566) (lf 14161584323) (lf 14161584323)) (node (lf 135805726941351) (lf 1130485979774369812) (lf 135805726941351) (lf 135805726941351)) (node (lf 3539321) (lf 936853186835775520) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1122439) (lf 900818890580885556) (lf 936856480538820676) (lf 1122439)) (node (lf 1368103) (lf 810733700873879580) (lf 1368103) (lf 1368103)) (node (lf 12175256455500754599946) (lf 8456585274) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1728691) (lf 16846143582) (lf 1728691) (lf 1728691))) (node (node (lf 3288604689) (lf 1116998268757737483) (lf 3288604689) (lf 3288604689)) (node (lf 11879702699) (lf 1080949679992946716) (lf 11879702699) (lf 11879702699)) (node (lf 14430134419) (lf 1026930674659786824) (lf 14430134419) (lf 14430134419)) (node (lf 3195149) (lf 999903580008464392) (lf 3195149) (lf 3195149))) (node (node (lf 1253401) (lf 123153758814219) (lf 1253401) (lf 1253401)) (node (lf 135802505322647) (lf 864790090541957172) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510338081) (lf 123153758896224) (lf 6510338081) (lf 6510338081)) (node (lf 3227975) (lf 6272631657866327261206) (lf 3227975) (lf 3227975))) (node (node (lf 2080595991) (lf 963853888912834584) (lf 2080595991) (lf 2080595991)) (node (lf 1646789) (lf 963870381855916086) (lf 1646789) (lf 1646789)) (node (lf 7584129097) (lf 1130512368188047382) (lf 7584129097) (lf 7584129097)) (node (lf 83572212318232) (lf 11140792358) (lf 83572212318232) (lf 83572212318232)))) (node (node (node (lf 1138699) (lf 1035926879670681652) (lf 1138699) (lf 1138699)) (node (lf 11879620745) (lf 1008892084880883740) (lf 11879620745) (lf 11879620745)) (node (lf 5436465223) (lf 8855401031261475225664) (lf 5436465223) (lf 5436465223)) (node (lf 16577781975) (lf 1130534361642156102) (lf 16577781975) (lf 16577781975))) (node (node (lf 5570207763) (lf 1080973871060746312) (lf 5570207763) (lf 5570207763)) (node (lf 11216124835161333661712) (lf 9150449846254446313516) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 122609976533143) (lf 8412724221582542372950) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293463) (lf 6051207673089068548108) (lf 3293463) (lf 3293463))) (node (node (lf 88520954912905) (lf 1117019160485757030) (lf 88520954912905) (lf 88520954912905)) (node (lf 12685058221) (lf 8486466143189543338036) (lf 12685058221) (lf 12685058221)) (node (lf 7181475939) (lf 9150666050922397696102) (lf 7181475939) (lf 7181475939)) (node (lf 3178845) (lf 936831191771381782) (lf 3178845) (lf 3178845))) (node (node (lf 87046200935750735069642768) (lf 7896107267041817853976) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 98531217821735768226848774) (lf 8486529194683838267446) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129856929895) (lf 1130534358689366042) (lf 62129856929895) (lf 62129856929895)) (node (lf 1116976279532273688) (lf 891817191233077290) (lf 1116976279532273688) (lf 1116976279532273688))))) (node (node (node (node (lf 1204363) (lf 1035913685531148316) (lf 1556568) (lf 1204363)) (node (lf 12013838499) (lf 1116976278525394968) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852103) (lf 1117002666804314170) (lf 48933703852103) (lf 48933703852103)) (node (lf 62129856716849) (lf 16845684774) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 6346382602072256233604) (lf 105562444922938) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 94569476931722) (lf 900805695837372444) (lf 94569476931722) (lf 94569476931722)) (node (lf 12396644407632502259728) (lf 105561572851776) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 210015244697694) (lf 6272586614173472079880) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 10537312403) (lf 123151745499143) (lf 10537312403) (lf 10537312403)) (node (lf 3959873587) (lf 8486529189186280128556) (lf 3959873587) (lf 3959873587)) (node (lf 6107586635) (lf 1080987063388209242) (lf 6107586635) (lf 6107586635)) (node (lf 3244337) (lf 8781415867995595816972) (lf 3244337) (lf 3244337))) (node (node (lf 18143888236565) (lf 702645110793535512) (lf 18143888236565) (lf 18143888236565)) (node (lf 869299194305052832) (lf 1026919679543509044) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1892455) (lf 1130488178260787212) (lf 1892455) (lf 1892455)) (node (lf 3482023) (lf 104463940124698) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074084997) (lf 1008900883859898412) (lf 999906882167226436) (lf 11074084997)) (node (lf 125905692565667) (lf 83571340296216) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912455614661) (lf 1080987063388209210) (lf 114912455614661) (lf 114912455614661)) (node (lf 811059) (lf 16845766704) (lf 811059) (lf 811059))) (node (node (lf 1433735) (lf 8456192011) (lf 1433735) (lf 1433735)) (node (lf 8707709976289488486564) (lf 8855446047466539712540) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 132506252353737) (lf 1117002666804461640) (lf 132506252353737) (lf 132506252353737)) (node (lf 3318163) (lf 792708307113869320) (lf 3318163) (lf 3318163))) (node (node (lf 84022336846697872777953286) (lf 8456454155) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103366241173668) (lf 8264961099116549947444) (lf 103366241173668) (lf 103366241173668)) (node (lf 69825364451407) (lf 131949851967578) (lf 69825364451407) (lf 69825364451407)) (node (lf 3506491) (lf 693635712381304852) (lf 3506491) (lf 3506491))) (node (node (lf 88521223348365) (lf 7896017195049270280216) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235342531) (lf 1116992771199549494) (lf 15235342531) (lf 15235342531)) (node (lf 1108016365720846502) (lf 16845537300) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3359103) (lf 93469494558756) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1122313) (lf 963869282075574283) (lf 1071967769371279434) (lf 1122313)) (node (lf 88859811120685952352403462) (lf 8855247889082935050268) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027415749) (lf 7896107289032050409536) (lf 14027415749) (lf 14027415749)) (node (lf 8121147495) (lf 138002266832970) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805715085) (lf 105562445430848) (lf 10805715085) (lf 10805715085)) (node (lf 11745452199) (lf 1080949680932519964) (lf 11745452199) (lf 11745452199)) (node (lf 14094467220) (lf 1080973869248757832) (lf 14094467220) (lf 14094467220)) (node (lf 3211535) (lf 7453376393276635529224) (lf 3211535) (lf 3211535))) (node (node (lf 18143619768329) (lf 125353654567012) (lf 18143619768329) (lf 18143619768329)) (node (lf 1107989974220161174) (lf 9150449850652492824628) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332287299617) (lf 1035953265735155812) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244363) (lf 12751912982) (lf 3244363) (lf 3244363))) (node (node (lf 35736342749213) (lf 1035911484024504344) (lf 35736342749213) (lf 35736342749213)) (node (lf 13490495621) (lf 9150548930943806783542) (lf 13490495621) (lf 13490495621)) (node (lf 61030076604459) (lf 1130525562327777302) (lf 61030076604459) (lf 61030076604459)) (node (lf 900803493189845003) (lf 1071961176059789350) (lf 900803493189845003) (lf 900803493189845003)))) (node (node (node (lf 614411) (lf 1080962874132037643) (lf 614411) (lf 614411)) (node (lf 11141415048) (lf 7379562406379015110684) (lf 11141415048) (lf 11141415048)) (node (lf 6375989323) (lf 1026926274868363328) (lf 6375989323) (lf 6375989323)) (node (lf 8121147481) (lf 1130534361910591562) (lf 8121147481) (lf 8121147481))) (node (node (lf 12013707411) (lf 117656804606038) (lf 12013707411) (lf 12013707411)) (node (lf 16174686383) (lf 8412616112101741101100) (lf 16174686383) (lf 16174686383)) (node (lf 1108003719927611542) (lf 9150593984532266614870) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3178785) (lf 6272586616372495335436) (lf 3178785) (lf 3178785))) (node (node (lf 87971199107208) (lf 126452293746699) (lf 87971199107208) (lf 87971199107208)) (node (lf 106115691372719) (lf 1026919677798596660) (lf 106115691372719) (lf 106115691372719)) (node (lf 15504023779) (lf 136347898544234) (lf 15504023779) (lf 15504023779)) (node (lf 3318163) (lf 720660608680460314) (lf 3318163) (lf 3318163))) (node (node (lf 106113677893777) (lf 8486403077401597247512) (lf 106113677893777) (lf 106113677893777)) (node (lf 118211393167559) (lf 8855473083357955145782) (lf 118211393167559) (lf 118211393167559)) (node (lf 69826438324303) (lf 16845635616) (lf 69826438324303) (lf 69826438324303)) (node (lf 810733698323546123) (lf 8781532978078582079530) (lf 810733698323546123) (lf 810733698323546123)))))))
set_option maxRecDepth 524288 in
private def p32291 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe141c4835304d638fc3468691074e0e2c05182d300fa016c6d582a7235e0bbc38d871d0d661adc38686d7166e424407691a3018a459c0d98489033a022c0008035052a177c6e14b378d1e1a34319861d16522cdc59751799cb246ac085917522aa0b9402d9179070a0e241a9826b1c7e36ac1c582a7000a11cc23d8487235e031407682090a9a3a0a8d7c84d108a17f44214b378bfa2cda8bcc2e522f1001603e82a7019a00128d6d0d11ce946ae085917522aa38ba8d4c0f101f244c46f242f385e602c28d3c08b05de1b5c8d2c7bb0e3946763cc80b0a3371eac379519189da37426c9c68f0d1a18ba3ccc6f3078b1eac370410b85ca44ec1e280812322016c72c86910d1a0e141c480c507160e9c1a9917f02160a8c3cc42f38dca0bcc390c6bf0e411e66239868f0d1a364c05180ab23364674177871b0d661e648d19091092e124c31991a503ae376c6ec861f0bbe314c0c68d36a34b37cc6f88def0c3e177c2d28606a34746846fa81db1b8d46860eb81d91bbd364e6c98e3ea33f000c1fa4d93a32611cc0028d93091609cc6cb4d9381a61a3c346827304d6361c6c98d970c5e122484c861d0b4a34c2002c2cf05de453c38d800500a201543598dcd1bae1c3486882950bbe37628c9c07b00fa37926cbc0db01a6365a085c21b008a1a4434786510c9e19348a383410216095485d8e1387a616521e2c2e50102464402d8e590d221a3c34686510c9e0afc8c9838507120e2c1a9913b074e03148bf91470216384c7178dd11c7e37a416981d700f611cc327864d00a2453c06d80d31ca6363c01d8489091642ec23383c4a33b379c0eb8dcea33737940eb8dcc9c2738fc8cd8e12a28f02040df9146a3370a94717516380a2458a8ccc061232f02c48a4d1490d9946562768142a3270b941318388a2771a4434680df2275464611182a0a31f0d241c5917ca31b0b6c8c5c3030709462627c814ea30f0b3402980b1229e1b841c586bb07061c1c1a48258a30b454c1c583490705460e0eb813ea3030b941b0517f836a459a8bec2ef218609628bdc7b90e0545e6348868d227545de3dd86fca2eb1a4434782c3058e02141709173843a0a828b8c7b90ea545be3dd86dea2db0b6c1cb8384a27b1a44346913ca2d71a4404080830396208c1458806a2d30e14062838b08e607d405891490dfd459e0418196a2831944322805900b60d848a051658d661b34030516381f202c436e86df0dc21acc35b86bb0dfe1bf437981f7032614d40a0516181f605328afc6f50f3a1c228aec6f10f721b328aac08522a942d604390b4a2b71afc3855159840615ba3c7c7bd0f1d455e38580b10d7e1b928aac2e1053945460419150815302ac0549153843209628a8c1030335453e177914d8162452e38d91498f721b728a3c043013d4516241847f228739dc8688e7ea28302fc1c4513f816e0e2289ec0b701ce44ee1d38384a2730f8c2ca51378c9a191413585bea26b0f7426d51338496433a898c083033544be24b8568a25b0ba41c2512b8d1e1a341bf830f0c5e18dc39ac48f0c2d1b263648734a1db43b439b5129844a089c32c5127a202446e88d87bea24b05241b051238cba1a7a872d0e50e6d448618d911f8d020ccc88ec7af0e4b1ef4392511b8d961eb434051198cd60fc4277511786460d0288ad0f50709444e1eb84daa2230434199510f821a1372886c67522171a9c34351098d461a0a883c65d0d01441685c802aa2071b2c3a250fd899e43f2880c6690d3d43fe0f8838ea1fb04cc26e50fb8d961d141c750f9871e0d3487bc7450e5f1f0439750f58186153a879c1ed071d43c62678727824e1372362c727071e1b143a450ef8f7e43b63e08722a1d70c6419950e980e6113a3d2c13d06991bee3d286428d8f1b1c37d50e78eea1e0439f50e58f821eb2871c4c50ae143861018570a1bf1b14399834c8edb1f043b650dd8f661c9a180c3130602031286dc025004e162286cc64d21050a661708298a1af0b7c14d50d58bde0f8c23450d38cd20d2a868c08709220eec22e50cf86e20cfa866c171219703ec09b50c99dc23bac2108ee2a18f1a943454ee1886e109477050c585e2430e38187b90e35430605c820ca17f01742068677081542f602b80e502ee01d285dc0bd018200aa85cc21f0442196227dc67709f60174248840ca16f0174248840a9b37021c6cd90b589261172859c0e502ea082a858c49b018942be323865309f942b6353868aa15719c434450a981ca05d41065099a1224262853c48d098d42960758314a1470fcc24f90a18ea6427e3dc87648a03140432484faa13b1a342b8509b8ace1a622b0c5610d3142666ca85251b35425e105820d0d5a1a6284ac4fd09f619dc849c48b00ba10fc1d9840ca11b122c84650918ac612342a6508f80ae03a42228074a11b110c263508b89aa135c32b833f04a6090401550898cc61454340508786f61a62842c64f21070dd434c47838f7a1e0a840c64f20ff17cc34c507d8cae19241358360895b12b426080c4a0f71a7483cc7ad20ef1f043df50758cc2143c34050738d4a1a1a838c6630d0141be26884d3005541b6340906b8c760cc2834c31f06d13f7682890450b5a3f72833c22305be09ba832d0650a0e142c631506598be14446384bd9a0ca2f1c2888bd8a0cb141c2858bcaa0c731e4646850518d5) (ReplayFast.packedGroup 6 0x7848689151059e36c46f88e251c2e39f402991b9008a121c0ec87050e0e1adc35d86fd0dc21e6c058860701b60a2c0c88e7883c3125c0854191810243448a88df1059e038c245809f0216067473e848703b202c40c880d701ea38148a38dc28143396471f80350d1e1a3432686450b8e0ae4050861d0c5e46d46b940a183c20ae403e8035237a191432685c722a2396471f82cf0d1e1a340508de3043246e438187050d661adc38d870f052a177c6f884610c6637cc06d861f238102863478a4b03c200d4322864d0b8e396471f868d014218cc30e8af0960317e469a4af1813a46fa050c2b903c2028401a91bd0c8a19342e391511cb238fc16780e308c2364c580861d237e46ec5784b018bbe14846974af19c4a36548dc80d32189292e0f082b900fa028401a86450c9a171c8a88e3f1cb21a3c3468b1315e22c9c5968b290522177c2ff863301c611847128df1031a062c8c38a4b01ae034c8dd90991c09078615c807d006a46f4322864d0b8e454472c8e3f059e1a44347868d22ea2c040e58e331b3e0a9c0668b1315e22c9c5948a4b052218cc0c58d971bc6378458c81e1230d367e03e8da51b3e36848dc80d703a2455a719c47308f6121c2428daf1ce239d4153854d1b2f12e45944b01814238fc72c8d97160211ec24384851ce2424473a4d9780b2193c32280c701b6034c0668db31b0642440ba807500224622580d175057201f401a91bd0c8a19342e391511cb238fc1678b01016e02e41c28d9704120a9c2a68e32960345d415c80a1006a191432685c722a238fc72c868f0d1a2c043198e8116520a9c6d78d9f1b66187c21191bf2376360a580d1bd22a20b3c346864f0c8a424471982a716262cb4580868709f22cac586853d0a163a1a719c07d1b4a367c6da91d12371365e1678b1315e22c9c59685f9235d0ae601a91bd1cb238fc1678d970572386c71a8d8b090a034c7198da7236e109c71d51cd8dba1ee436a4e339b2e00d415c8d8b1c6a4734211841d1c72119c71942b9810a0b8414e82b922e9365e05080590d221a346cb808505c20a74150838522ea004c06e807502ea0e9a6cbc0a1006a191432685c722a2396471f868f0d1a37946cb80e92376187431791bea38f020401d809ea38731442fc8c4aa37f34c4626818b15a146ee02c8691237601d40ba8173039146ee348803b007a07326cbce591c6a028401a86450c9a171c71f868f0d1a18cc71c861f19b2107c71d40a1806a46f4322864d0b8e454472c8e3f059e1a3c3468415014245d48aa91931b2e369c70d8e35019a12148db8d8b238618cc71c861f1a6231348e391aea36f00b48cf806504b61b3400486b30ea60fd26cbd151014245d420a80350c8a19342e38e591c7e0b3c6cb91b7237e12d48dd82a716532c9c59685f9165146ee8de8da51b5e360c8dc8485233d46de06b80d3019a36846c190912375365e74080db019a36ca050c415006a191432685c722a238fc72c80a10572464c8e691b71b2e3a028dbc461059e47548db80d701a636246c38d952132177c69751d58902121473751b7a37a46dc7118def1cde46e42ef8707189634bc35d818d239d46de8ea91b90e16467c35f8d950eb246da8eacde31c4a177c1d78c4b1a5e0fd40c691d38eb61b0e05886c30dcd467e381870b0d661afc3668759233d473601a82b9237a191432685c722a2396471f82cf1c3638d46c5848501a647342308e37075e0fd43a987590d661afc366870b00ca000412d51d18e0e076435d91cf8dc202c28e6c68f0d1a18cc8e542b981020b8414e82b904f1472e6cb82cf2326379471a8e391b16121430f8d31189a06348e2c0b10dba1b8435986bb0d9a1d5c8cfd19f00c9028601a91511cb238fc05091bf238947263d58756a38f0b8471751afa2a20e141c4838b06920bd438d86b30dba1c0c058825d235d4716040827b1c5e0b8415c829ca387111432784daa37f10543278e81088a136a740c07d237a191432685c7059e1a3c34686331d0246fc8dc87030e0e1acc35d871b0dc2470430f8e711be63a0c24281d9016147066b98c4d05160bc28dfc07d059e389c6f18e2b08f6187c0ec8d73189a02c414586e50e431c8417851bd80a601547114e8180fa0b3c740847b0c3e35cc6988c4d05160bc438d86b30dba1c0c05891b9235f06346f14e819c4e39c48dc8485237d028606e8081082a00d4322864d0b8e396471f82cf0142029406b80db1d0246bc8de8e271ce246e48dfc70b0d7e1d641fa83f7075e139473c84930aa146f6347868d212218bc2308e050c3a177c6b951af80b246bc2469091018a0b846fd51af80b238e47138e7105c20e2406283490926097473c870b075e1afc3ac83f49d03036c0508081059e46ec8d78e81237a38e471382e104b6085415051bd80e600ec02c86910d1e1944327864d0c8a11142ca84f902a6053c1a4802501f6097413d83411c360ae412a51af810246bc71e51bb9cae02841678e811c3e46e610c825a9d03036c05280a10e161afc3ac8e4f082a0fd41fb83ab09ce3a042228e6c9c93139c72451b7875e0fd28dac28b189946ce348868d0ca219141b083a7070546c61d784ed07f146be170829d057209ea8d5c025054145e6029825922a6085471682e105412cde8bf8dfc8367080c2a6410b89ee154201ace5905ca042c8ba91ab22f2)) (q (ReplayFast.packedGroup 6 0x45448ee918706c20d041c2826b175a44ac0024bad8106065c8ee826b23b60e148d491870d221934347916d04e20c3c0e785970c1e022472c8bad23b2478c11a8d5f0bf6359a5d6cbad1ad608d415951e58cce14ec34f51e386360cc28efce5f0902399a6c8c0831b2147768ed83889b230a7c375c02522610c8610a829e850f10d40198064822b1a44328836b06da0c8418f831b050e04545d68341230e37a2374d147074d045637591dd054637ac6c891511ba6478c6d680dd238e477c0da8dc11c0205648a88dd301ba471c0da8e0103a6477c6e08051027e1bc437a87b90f3a1ba4384811522a600e471082731c29478e15482a71c2a09dc72046eba3ba37ac04191511ba6478c700819b22fe03f46d68dc10192056c37551e3a2a2374c068815f0dd7478402780610d9a1b3c3dc87bb0e061bac8a98e21022a36b415482a71c2a09c472041158106477c6e08115033a065a8efc08323bd4786041802d005e36b46e091df81fa06e40cc51dd9bd247668ed91a923b20e128edc2e905b600128ecd151230e1a4432886451c7e0c3c17e838906820d841358ba90c1e2e848e0c5fb1cb146a68a886510c8a0bac00282e907120e148d48360a37b0c7c1b5514781be451a6cec15f02b636ec8bf8d9c8f7f1f043df9122a36b37942ef8df0a27b039489e51938d1a1a3c848849b0ec318dc309460781f20282052c2eb000a0ba41c49155235e0bac00282e922821a4432886450d1a1a3c1a48361070a0e2c1d380a50932184c140827b0c6e03940ba803f0c0d02968a89193236e46f48da80c7014a033406d91c123ae1254247849b1c4e37cc7418e791ce2454c1d785250e161dfc3b08456a3af193432291d18b86185a8e0cda71c7202048dfc48f018946de16582cd1c3546d68de82ef0e3e1eac38391b522a6387a8dad1bd1c3638d42d5825ca367126c2a651af85d60014174912d071246a6135912ba256183a8cac0511c7a38d48d481db232906ce241847f0365469606e91c6a30f03f489842f38c1e185c30c847305e5461617580049d0f38140e98dd89cf70c6c73d4d9f9b3e371c0e88dc89d0337ec0e881d31bca45446e64e3b810a0b8414e82a1054608548c34dd5805a02326e5c0b11b870f148a94dab8f561c1a35fc7010d771eac36846b380a638ea0d9ce2521a2388a050c05101621e640a14005806a396471f80a103661aec71290d11c4612146e580511d0e0b3c328864506c246cc1c18a4b0716030c1708dc31c36001403e8da50162118436e8e270d66187c38d82f48d77028472c8e3f059e00d4328864500a60d841c18a4b0176030c1708e8121a2117401383a9076a44c435d8dd71baa373424285ad23721c2c35f875907ea10646ee46bba32643441c58053059e38bc7278de9043212142d681d704b600143838dab0d7611843708e5301b602c2740c1b31ca139ee19890ed06d539563e087368e1f109c73d470d876a11c2382d0d11d011ade10c8053052a1c3438786b30d6e1c6c382918505dd367e0e981d71bc10bc638791a505e106ce0508dd1006a02848d98a4b0186191432883610706367c0eb81db1bd206cc72b4d9f806a02848d98a4b05c21914328836107060e2c72c84811c7e193c71785df000a36ac8bf8de91b3e424472b85251caa13f42748cee9b3f396401a80a114960b8471785df235e120403f8e3f059e1a3c34686331ca6036c30f8d9ea17b00f485e51af806a387a71dc02f00c1370e0eb81db1bc638ac0d9c1b322cd292e328864506c20e22050c035149602823cdce250b5a39ba050c0a1006a1e6c6e18e3b1c4945363dd86d6a13345341784e3b806a39648688e3a9d0f036c0668e2708c23692740ce7108c236ba6cfc21900a634dc6298d9f031a1acc058871b0dc20bd435d838b0e0e0e0c719c34922a51e6e8a880a1006a39643cd85a71bc51e6e72c879b014200d46e185df1c6638ac0f08e3b8b4a388a719c68f0d1a149469d85fb0c5e34da6e1ce590b4e02826cfc6dd0e1a02c40c682968d971b2c3df869e9b2f39c40f08e829b270f1c26d479ba2a2464c0508e591c7e0b3c01a8e1b1bca014c2d68e3521a207843cd8e371c7a12040ec852501621b7436f86e10d661adc35d871b0eba1c1c6c9825906920e0c1c582f50bf617dc69d4d938b5a38d48688e3709022c620c8c045013d02868a88e591c7e0b3c01a80a121a207840c88a4b1c3638f46f28e37090e35ce03f879b00a6078471e81d91ae602c48a786e107161aec1c18707069209723cdc059018e035c06d80d3019a37ec71c8d8b0f36369a6b9c1e11c7a14940ec807f00a645441518d730162031c06d80d3019a38e46c58da7238e110c8dd4d7380fe014c36f86e10d6e1aec3ae870704b62c66004845694970214170829d054208e413d4191814207848a88e591c7e0b3c01a81911496177c5968de3163238aa596c07d00a608648dc82950e0a2ca63dd870e9633396401a8e3f0142064452585df0c9a19142928af18b7e34ba525c07d03c243448a880591be2389473e81d90432121c8c380c701ae036c06980cd1c0a39e46ca8db10f3705d401d8607888601d20c8c61d03210f161e287068573080c1d3419183c2454416781910902177c303879b0d761c1c15c8e2b1307014c8dc42b98d1e1a3431789831a6e46e42928de283230a9c15282a300fa) (ReplayFast.packedGroup 6 0x470c6264da39b4a01ec0278da31c8a187c84c4da5859e0b5470e4767809e017c7168e1b0b5a472a0c4d23924ee126c72c8493092e123423980c3017a01ec027864d0c8a171c3b38da5241206248fd8e311c3645b416a927b1d02474a0c4cdad031245b40e88da0a4131a3c044846c9b4b38dc3cd8e5f053a470c1c2830918991d9e93b847300f606340c587670db206248fd8e2e831349dc24d8e59092611cc6d381891b491d9e93b849b1cb2124c2398e371c4a062616a81888db300b41d7808d0db21b5c3d587bb0eae1d9c904527180b60b64062526f9b6642446d04e0d87d6193432292750b8e49c48488e051c1a37e42ef926ea4e339e474285df24e137f66fe90911c8d4a3e94790911bf647ec6d0528f9b6647ec71c52758c9a191493a527187d6193432292711c4d4a36346868f093a11ec8a1928b85ce1d82933c08708ba0ed400e868f05b2499493380c49cdb109c20e8e6ca5130b9c9005287897218da942c04f247d4a0e30f84a0a503013c93fc00300c949f62d591b8a4eb0b748e85209809e108c1f99209093d368e03d804f01621b843d58757075e368c93e80c30aa2139493a83f2a4fb021436e87b90d9a013c150821d1c1e00c40329275884e38a26d1c3af010a013c05886e10f561d5c2d683f909ca154406182a1042a455a0c4c08500f6013c058927705ae47bc8fd829d05420a8c00d82150312368c70bc68d092e153406280ef01d615c26d1c6dd0f721b5403d92631b5d062603d804f01621b7c3dd86b50dba1ee436a8da30062385c7128da5075e062270bc04f24e9368e36f87bb0d6a1b743dc86d500f6013c70b8da3075e00b40c4c189011549ee02783af0b5a0fe492c84e51c7212342a852798d1a1a3c1718613248618da93bc51d1cad49d62d69156a4e71a34347849d0c3e18cc62d85fd18a549c62e3926f8b5a312a8fdc2d723f506260c4800aa4db0a9c931526ba4ca45b4703526986920e22932c08724c9499e0708470a4cb1224077924ba4961172567c5f90bf6470c0c58acea4c700b4047525181a2034c9288e04a4c3013c8a9525f810e125422e801d248b4914309525d81a611f48e2525b85ea430c8a9525988ea013c1d7842307e9495e8a98703233e493e3dc859f0e36493c307525581a603246d45253a2820c02928d16d1c89490e04282a10036490a922c0872489490e348868f010a0a7415080c5043a490a927c61905e94936043845d097a492e00e80c49b973a0c03d8475249638f41688dcaa4973a0c23a807b010a0a7471d83031c954926247864d0c8a0ba41c48617248f0d4c2e15245897a0312921c0e3058d490604282e3054200a424a845ca47f167c8ab523d891e1934322808505be0b8c8e8522b816200c4915523b8c26480472186271ce11c1673b8e0323aa11ec0d08704a47347cc7175237a1a2397c91ac5df08b148ce37380b09ccf48c41698e5d2402399a918d1f31c6148be71882d31ccd488622e9221076a396a916c0b124571b743dc86cd00c948a60ad8140a44f013c0af8140a44b13b46ec51b5822a46d46fb52238bbe116a910c6dd0f721b340278033083a01928fbc55d23ed4716214804f2389487e27680a0a43b057c0fa521b82be47728ead1d51cee11f473f52198dba02c290bd2051c61452e058914b05e9485623f84831cbe484e8688e5ca423399c16a8e20a35b46b473e520f8b5a46e28abd15704b548362ef8e308f7b17d400247a38f7a1e8c3215197a32e019a905c5710a95482627285530a95481e2cf8616a333013c8cc520585963902901c55d09da30928b2c04f22c948062dc8616a3ff10a41fa51fd88520fca8a2c48722890f161e2825ca2cb459436e517385b60e228b7c00b016245bc35a4e119c2238b40429172a3df08748f7475b8e861d6a8fdc081056e0a728e6d1cd016147e636f80b0a13f427c24f51f78162129484fd09f0db947d616e862ca3e7021416f51f19c120e428f7c085056a0a7a6eecd851bb944ae3268645225547b602780c923d936fe0ad8dbea3db022c03186bb8d761b628eec0f9027d470616d8384852701f414951af85ae0a828a4d151230e05e26dbc1db22460dac6cec7c30e731ef439c41f5809e03440e981f5027e466c38041978d22020c0cb913101fa073c04491511b3a36dc0b28dc8a2770b941c241918102038415d8190a1f745b46f34e098f621d22361c6c30ed50b7e11182df05413626058914900c536166c48dc902d636126c4c16302c236226eecddd1c12057c6cc4bad8c4e184a3b9c7bd0ee51cde87d87368f631ecc3d84b339bd645446e94b2fa2da45d2593cdd10f9345446f446b78ee21e043e4425986360cca08ace4d23b60e145938115175a379c8d78de3059a014c0529175010200148ed838b228244ec1c480c5069212542478df11be601fc06d86b705de379438f82a10f5608543838258964f045432886451c9a476c5998de922a247741c2836106060c3c1358b2f0c1e470459351eb9c9a462e8ed8384966739348ed918b1665440e1c691030e6d44ae2df85c30932184a08ac6510c8a045462b912b1c9a476c6f4915123ba0e141b0830f04d6314c625860f238147a6138835ca25744ac726511da23a0cc28f3c4b90c65476630c860ea25737a45d6d1a91c7d045634886510c8a045439b87c10e261c8c72691db1bd2))) (q (q (ReplayFast.packedGroup 6 0x48442e385ad016234d469786dd0dc217e43dc87ab0eca1d5c252853b07ed1c4623b818700f6125472f83af0dce16ac92c46e78eaa0a5e3dd875d08ad06266d691fb1c61061e93b8187018e034406980c901aa181c6fe926f05b645b40408e07091a38a20c3d2770d221a3414b86e7030e0b9401a838523260e9a0c3c6e7052e47cc0c381891cba4344944921723be291a373c2970dce49dc0c4854d0306017c34882d91baa1c441c48353213a03bc6ee817f24e202043eb81cb03161f3a388c2eb0312061c14b86e705b248ec93391df213d0a5e14b871118a61ef26c2c0f9244d314e38886e7030e49dc0c4855103061a4432886451baa315c16d80ef071245041b080c509ee05240408e031ce636bc0e5816b03421f3a388c2970bea061c72e8da321a2477a14bc6e724ee06242a68e5918a60a5c3b484559cb20ba41c286910d1a42441d34297a4ee06242a8854d0dce314c0c3855309ca01ec02f8e211cba39847208e630c0e43440f09279212246dc6c281d11cbe374c7188a4708aa03e410c92270de21bd43dc879d0dfe1c440fb818b052d314e34682dd1baa184c31385708dcf061c0c486e71cd6396423d8c53006a39041678a4698a7062493b854d0dce127434682d918a606240c386e71cd6396423d909f9cce291a735d2891c9d1b9e24e927703121b9c72c847b1b46315c0024da3a422291a62bc54d0d1a314e8b68570948f061c93b81890aa2139403d804f0f3339740f08dd31cc603e40eb81630ec302c43cc81408dcf12740c492770d1a1a3c0c686e705921d82373d2770312063424e81870ed2397437390d108ea397a3b4c68d0d1e1c3e17487608dcf061c93b807b009e39740f08dd31cc6075c0b18439232d063624e868f24ea0b7402e90d11c2e02042364187a4ee06242a884e500f6013c0c3818d0dce1c3c72c8035090a39047318607059e109c0e8816b01621b7437087b90f561b343ab806300060fca387c3eb24ee154403d86450d1a1a3c32782e70c26185c8d7859f0c6e464c92f91fd09fe4924720920524ba397a373c18d030e062493b807b009e1b9c72c848518a636943ab87ab0dc202c40e880050c0d1b9e0c683eb03121da4373847d148e109c20e870f1cc6021c22e82e9076a184c9268e6a948f06241f58187031a1da4373847d24ee15340c186910d1e315c17482e31cc2390472f8e3108c242446d682c30396380425981a1054e291a62bc3eb23ad1da6326864505924742373c3eb0312193432286e7084e398c17491d08dcf06341f5927703121544272807b009e1b9c05886dd0dc21ee43d586cd0eae49fc1f946e7a4ee07448eb82e90c0f39848488e00831b061c93b81890a9a154c2a884e500f6013c23b84230c0e47cc6258e59006a38c472082d30c3e12943b4876b0f561d0c3ab86e707ee02c40c6927298970b9c6d14607884611dc0c39277031215342a9855109ca01ec027825b1cb23694303818d18ae02c2303c64507d619342e391d3213d096e2118477009e368c16482e905c638c4710821904b60fcc1d483af2146397a12dc7530eb21ee43bf87650e16129412d86190b3e18320c3c3eb24ee06242a8807b009e1914327818724ce0b643038dd5189639648ea91af05a647f405891c32142397a8fec18303a2367c70091cb86a60e228e1c3af09ca013c37087ab0eae47f28d7d1f30aa219143278e3121430e241a984fe98970b6430986271ca5181e0c382d924ee06242a6926723e6154c2a884e500f6013c23b84231b4639646258e5f1c6e45b41c482d31c0a0d241a981d10c0e3762625c04f031249dc2a884e50a9a154c21184771895368e23b86130c2e18643b3c59f1b45061e1f5818924ee01ec02792751cb212143b390a118a61d5c3d586e1016207440c38dd51c0a3804706c2db24d53756848916d1cc1061e1f5818924ea3964242807b0ece4284027927718a61d5c3d586e10162061c0c681d10ea61ee436a84531c1a37549474c53890a0fac2a884e5009e314c1d483af21461e6c38783f6a147021c22e50a185920b4c16a92111c36389c04280ef1c5345040624c53890a1544272804f07e60fe421385ad1c511d9e1f5818924ea396424292770a9a154c03d804f0846314c62b87670b5a428471082d322da02c40e88df88ecf013c0c492770aa213942a6855307d649d472c842318ae1214322864d0b8e01ec3b3909ea1430fac3cd85ad010e117470d8029235d427e24291c31b470fdc85084a498af121484f4c5388460fac0c492751cb2121493b854d0aa61544272804f18970ebc8514767831a02c416a8e1e831349dc24b8e4f24ee123472992770936124c0c48767006a148472f418fa396315c2fd8c52831349dc2498e51031e49dc24d8e590312125c246868d0d1e177c62b8da3189617ec3168c529b47193432285bc831f1d9c93b84930186062c0c785211cbe0e241c2916d06920d4c1c58e05243a37623b3d2770312124c3b38e5124ee126c32284970c9a171c72c85df189616b470f4767a4ee126c72c818905a6124c23980c300f6013c0c680b10dc21eac3ab87071c3e08642d6925904be49a472f4189a4ee126c0c4876723e600d47184767a4ee126c246868d0d1e062431984231cb2124c24b8473018602f40c1864d0c8a171c3b3829d0546368c0c691cb23a716b49398e1ca397) (ReplayFast.packedGroup 6 0x61c03d81f90616075c8fe916d01d61b9c6e980c50aa213dc0408087115639746d68e5f030a1b62185c1f9093a063416c91f30d1a11e48b6838906920d4c6c286ff1cd6396418585710a990c2e03d804f1c7a0c2c169919c8dff361423c818d05b20e241a98349070a45b40fc849d23e6061c34685330dfe15bc72c92890c26380c929855d1245361623c818d05b20e241a981f90c8a193c1f58d851cae13fc2a84d8588f2365c1f5818d05b20e241a98349070a45b40fc849d23e6061c322868d0c9e14cc37f856f0a0639646d7861324a60c24499828b10751ef63de8e5e88f301ec02781f9031a0b6423c8e6701621b7c3dd875d23e6061c6c281f9031a312e9448e5c88f307e40c691f3030e01ec0278479189648bc05886df0f761d747188e590286499c72f4c4b831a3994211804f0aa215342728553189511e60fc818d23e6061c03d804f08f248bc05886df0f761d747188e590286397c043922088f3108c0fc849d031a0b648f9805b030e01ec027868f0c26186423c8e0101d603146e8c081010e11b223cc53308f247da0fcc18d05b247cc726916d071247f41a4835303f20fdc37f8e58975b375c90d8e028617013c1858e0a8dff01ec0278e2f05a602c437087ab0de637448ee815f1bfd0fde24c8e4e83f339340c682d907120d4c1a48385071645b48fe91f3030e01ec0278423175a39641fb8e570926365c16980b10dba1b7c37087b90f761eac37f875d0eae1bcc00384e50a96154c0a18e051bb2057c0fc4143875e488a003c3f3000e0ebc0a18dd89b2f48e40c643f788460fac0c3807b009e191432785331b2e140c16980b10dc21eac3ab919107ed2eb624d8e570c9e39340c682d907120d4c32283eb0936140c24e916d0d1a15bc8fe91f3030e01ec0278d97175a02c46d7828f1a76347429d8cee9b5f30e4617853b18452eb624a8e4d031a0b641c4835322da47f402786e10f561bcc5d68e051bb2057c07c84ed02812eb636f87bb0eba061c03d8bac9b2f193c32283eb0a061274346856f1bf637342ae84ed19d136167188c579cba48dc72c4bad875e115a1fbccef07ee17f467a46e783b2399223cc49d0d1a07742ae856f185e34741478e308617486c6ef42d58dc21eac3ab92591cbd06363288645031a0b6c1c4836105aa11cc23c86e724ea078418546e785b639648a284850902365c93291d503c239f223cc473093a11dc62b847885ab063416d9141030e1b9c16a8bad1c4e03bc9328799018a389472c80851266177c70d4bad831a061c37382d51866396416d9141175a393c72990d101de394406280851266177c7174c338f32394a5d6c2d50dce063416d9141030e193432283eb24ea39642e385ad1ca624bc07780c485ab1b9c0c682db070a45b40c3868d093a315c2b782d51bf238ac2ae8d231a3a248c92986131a3e17e472c42d5a2da1e6c16d838505aa291e72c892b861e184a373c18d22da1b9c49581d10f361234703492b8dce24ac727848b1ca51b9e05e818d05b645048b68a470dce07443cd8e171c051b9e523818d0dce396405e8e1f05b6450416a8e171c9d0b56589849d05b60e241a4916d0d1a15bc16a8e56962745b46ff42d580f6013c16a81870aba348c68e85fd0789291e0c6916d125607446ff492b8dce396470f818d05b60e241a4807b009e0b542d683c48dcf123c3738e52878b0f1405846e789321b9c727479b83b2074470546e78dce387a382c2d122a51b9e24a85ab1ca20ebc92c818700f61b9a0c6c187031a3984077870508e61e648ef879b24251c160c68e6101de061c03d804f0e0a3994303848d03a21e642a892110f3613940588e5d0dc207843d58dd30de63612382c18d1cc203bc0c3807b009e076438287992422396405886df0f761d743cd8e5d00ba434472f87bd018a0b5c52347bd810a4834499479b9cb23884326864507d616b42e3892b125e34bc6198d35018a17e416b8d311c620bec1458b128f330b745d64705831a3984710807b009e1224245848f1cbe39749088e59075e16b405886e10f561d5c8ff43a988e615340c381830d224754738846108be424425981cb1cd21c14739843315250c2e239927505ba184c86886271d0611fc73c418d86160ea4239847708f611d40c6914287533884185818700f6013c3cd85510a9a06342728553242239643cc864d0c8a0fac21183a90b5a171c3a98d351a5e1ee42fc876509491e6e0c3807b092e126c2498e5d1cb2397c2d683af0dce49623aac7550e231eec3ae43a9809e108c3cd430b830e01ec02787110f7a11e47328e211cba076402e90d11cbe0c2c90880b10dba1b7c3dc87bb0d9a1d7422b83a900124a0420a8dae86170b7430986170616167c718843b05a2368a23cc47908ea46b26fec0eb018936be91f840c9b47013c05886dd0f721b34032800122ad0c2e042829d06160312629c0eb04191ef6388818700f6013c05e80c308e6399472e81d921a2126472f92111cb202c436e86df0f721eec36a875d08ae000c3de8a47a46a38c23ded1fb053a36b4151808e8e23061c03d804f0c9a19141f5847708461c4493a92110b8e39947108e5903b216b40588d351a5e1b7437085f90f721eac3b28757094a14ec3cdc3eb07e60fdc1d483af21461e6c73f4711884611dc1f5818700f6013c32686451cca38840ec87111cb2)) (q (ReplayFast.packedGroup 6 0x1e23a847708f6450c239860d0c9a19142e140038142001c002849d01421a3434780070c66000c0c3803105e6096c018849d01421a3434780070c66000c0c3819503ea075c08586e683eb001c9088031093a0284346868f0c66000c0c3807b009e396471082d50c3e07d4042859f2132455c151832084b700c424e80a10d1a1a3c00386330006061c12d82f3a3e60b5672c8e5d1c62187c86882f284b700c424e80a10d1a1a3c00386330006061c0ca84970dce061c0018007093a0284346868f0c6600c40ca90d12422030c05e807b009e396472f861f1a6e42642ef82a3053a38c20cac64d0c8a39dc2e381f4800f000c24e80a1000e06541fb8066832b02840c2876905d20e241a4807b009e126c24c8e231cea0b340ec8e3b0162370c71a41859c8612643b44007800612740508185000e019a0c2c003000e06140eb86e71cba042e0858dd2830b000c01880070142061c03d804f1cba38848689279059a397c71880b104321b7c94287bb0c2e183437e875d017602dc30c909905460a9c1528dad1c2a011404f819d08b20a2c0ca400789323972001c49d0142061c32686450d1a1a3c1f580030c66001c01a8e590b8e07d417b8e1d0b5a2c046974007893a0284346868f000618cc0038423030e013c72081850dce39642a8854d0c3e07d427285530ecd0616001825b23e648bc05081851c81096e24e80a10d1a1a3c001863307d6061c32686450b8e396472081f58c3e0bda001c007093a0284346868f0e1e028424e800700ce000c37385510a9a13942a9825a80cf1a34347928a8007001c21180a100f6013c0fa920501621b7437087b90f561b343ab87071c42368c8a9806500ce167c1a4800302ae185c1f980bf09ca04f40a98dd283eb00c40fa82cd1c4107d6003807b009e02c4718924105c6481c16a403181423902003c49d0142061c346868f006247cc00380350c6639040fa86e71cb238c4249861f05e7397c2ef8d3683eb028401891f3000e00d4720922f030b108c03d804f01621b743dc876525063962003c0310186126c00386e723964682003c495093600c48f980c308460fac0508187009e19143278185070a0e241c5834906a6140c0fc800705960bcc677828f1845001e21180a100f6013c05886e10f561d5c379800705e6395c0fa922485e7392c2768dce83f30fac71e8e371b9a0ebc8ca84ed0df21d6c1f94185892a030c21180a100f6013c0c29231006106361d781f88063108c1f5849d0142061c32686450d1a1a3c01886330b8e063472c82f70c3e0bcc72042f79a7e34dc2fe8d3085e7013c70e830b0b5a467a0c6cda51cb100c606184230142013c24d8031015607643738e2b1c960e141c4838b0692063492b8e3c831b030c05e82a1053a0854151917c8063126c06180a100f6013c0c68389069200c47158e4b059a02c46e184a080630284018828505e646dc1688e1c85e700c4061818d07120d241c2838b092a028403d804f01621b843d587071c7e07d49308e2483eb01ec02780b10dc21eac3ab86df0f761d7436e87b90eca108c0c383af24b2116c1f9859f09ca183c1798619051612942a98dae8063030c0c683850716125405e8423014201ec02781f505420a7410e82a309421b641668e251c1e00c403286cd0da21ee43d587530e3e496417b859f23b11b6606180a1009e391470883af0062019436687b90ea639241f944a1818602f42118385071607d414e82a3009e02c437087ab0e0e453c185c0c307120d2405e91791c3907d60278e2d1c360b340588da3249e1b720c6c0c3017a108c050807b009e063471882a1043a38847208e15059a48aa0c6c4950186108c050807b009e061690280b10dba0b543dc859f0eca183c30c84a08143061c175818d00b60b640508473030a0c2c91d8e59090207d407780c5128217fc499430b830a11cc16c83eb08fa07d4932879923a907d69338e78830b11cc23b847b08ea450c94492671cdd02860c682d9030a02848fe916d1baa1b9a050c185031a0b648f9805b05d6061c03d8183009e1a4405087bd22da0e141c4838b06920d4c185923b1cb207d416980b10dc21eac3798c3301de499406280811266072c2ef88131c0a06846d841f59c7237ec6e680ef02be03e406281f5010206846d3430b80f6013c18586d905a602c437087ab0de630cc2458bac9867013c703921b1bb51ef60508185031a0b6402d82eb030e1bfc91d87119cc2396407792650f7a031237fce610916397236cc2971d0a122c73b430b9c72122c71a4297891e126473840a1830a063416c818700f60fac14b838906920d4c1858c331cb21c4407c86d91cae15448d784e505a60282185c297031a0b641c48353069245b40c291f3030e01ec027830b1cb21c4436c8e57091a124c71c8e7905a61bfa36cc3eb0c8a193c29985030db11c4614b818d05b20e241a9818523e6061c03d804f1bb6373493282d31bb21bfe05881430e221b7a36cc07b01f213b46778cf50c020282185c3eb00f61914346864f0936123c23c856f0a0638e46ed8daf01f213b4677828f01410a5e0c2818d05b247cc0c3807b009e0a5c18587991cc111e624d848f1d050a5e0c2818d05b247cc0c3807b009e0a5c185d22f01621b7c3dd875d1c62398472c92650286397a14bc48f1cc107e605882970dbd06160c682d900b6) (q (ReplayFast.packedGroup 6 0xc2e041819b01e2459c0ce8007230e0b941c4835306920e141c591f300b6013c8b681b3032e07d405c847300fa45a40588dbb005e4592046c0070ca2191404682df22a2096c179c36122e50b7e06980d1000e000c87d8de0811b001c3288645011a0b241c482d522a20d8216ac0031bd10236003808d23b6061e8a88a4b000d023603180070006379c6f88de3011a11fc24084751bea11546f9408d800637c403f8007009e02c471d86e103f237943d582e90e0e38cc1c44063800e000c328864505b60e243e48360800f000c02780631bd63904599808322a2066c12d8025004e03c407e808d1cbe434422e8e5d018611cc24a84890926001c150922f1cb2399403e81db030e02c2046c003166637ac041819b01fa37040ad806304b6478408a807f011a38848f98e31242e177c72c82d52332076c0e98e651c02019e24d909100cd0b56239847d1895023603f8003166637ac041819b01fa37040ad9167033a018c12d91e10d661b3c3dd86d705aa074c700917f011a36b216ac0631c82000c5998deb0106066c07e8dc102b6096c35986cd0f721bc436e82cd00fe03c402780b1028211cc23f84e50aa239920c3c04f0dba1b843dc87ab0eca1bcc16a8ddb030e3a0a16ac42325050a5e02d849505ce49140334287a1a2000c02784952482428c01383b5226237b46f38def1bc63794019841d01a6019436687b90e0649f212dc0d101a62cdc92a40638006045402780631bd62ccc72c80830336478401380fd1b82056c12d807d05a6177c72f90d108ba39742398489092606247308e650846076c6c4425b800e0b5c71841b38d2206ca0fcc003236907d66e6921d1bf5050e69a853b19d9018e001869105ba02b40c48deb1cc2020c8b3819b003203f40a18003166637ac041819b01fa37040ad91e1009e11cc24a849b0932397c7328e5d075e018a0d9c08322ce066c00c80fd0287050c06241898006034406480d51c0e36cc8bf8df2830f13b49148dc48287038407581ce80c7108c276806307e6042e8b886cc815b123c3cc4007800637ac7188083000d00c60018df11c6e001e8d5819a8007000c06380d301aa001c01892551c8e020400280a185d2123c7144031800e000c0688b12800f000c0698e410062061c00180d5000e398432686450142016c16c92651cb21c4472f848b0dfe177c2de85a51a5d028601881870006032406a80071cc2031c32686451b5a396404084611cbe177c69d89310142122c06282ff1a6e17ec57840a19c42396432686450b8e39742d68d2e8063000c0698e41000603240c440078006034c003848f0f323902003c00301aa3982001c0a100620014018800708e6000c05085f505d20e141c486170c260e2c1a48619015a042c92f826b015e11540a18195036638aa0cac04f24b5050e722847f1c95042e0508007006211cc3b440ad85d217d4239814303ea042c92f8e3708fe115471e4031800e02b48a28003006102b60038473032a02b494482e724be397423e8e5e815b06540fc8007015a02bc2398003009e017c12d92151c42399472e85510c0e424427b84e51ba6377407c92270de21bd43dc879d0d9a1c2403091b90066167c143425b832a001c2398003030e060c348847d0906399472f854d0c0e4244230845f0966072c6d68e6d03422a4a0fcc007000607e48a280319cb2121424091ad00620ea20fcc007014238c40fac47324f1050e7238e2d05c6490a003c0a10286001c002410b9c720b840fa40078286001c00180a105d20e2408582cb03f2096c247861704d6050c17480a100060e24003810b059607e412d848f0c2618641c2838b0bea01ec02784551c5607648a5425b869201ec713835300ce376c14b847901f2075c90f41f9800e042c165814305d20e241a483850716000c03d804f22a61c2c381877f0f721b9438d80b105ea076430c84790c25042e0a182e907120d2400380030142013c0fa848f24be042c12d920106a646bc71a842903f1096e00380a10006050c17481f5091e042c30b859f24be38dc1c483490bea01ec0c1804f0c9a191470d84550b8646dc1e28d73234507d61c48349070a0e2c0278e39010a0b7c8aa82a11c4e0a8c10a82cd22f9050e00180a1030e01ec027825b03ea47cc90b80b10dbe1eec3ae82d505e6315c17982d50006096c03d804f000e02840fa91f3242e02c436f87bb0eba1b743dc86d5030e398472c81431cbe11849368dac85e748c40fa42d58006096c03d80a103ea47cc90b82e71cc2123c30b92890b3e471472e4287a126396a0fac2870006096c03d804f03ea484405886df0f761d740c38e611cba38848688e5f05aa424c72d83ad08ad0b5605886df0f761d742cf8b1922ad0a1e001825b00f6013c0fa921101621b843d58707050e38849078e58850f19140fa864d07d6171c908800304b6001c0c3807b009e38847188e59010a16b469791571a6a08542fc829f054642620fac00304b6028403d804f03ea0b5490280b10dba1ee436681951cba388410c928521260a1c72d42d58006096c0fa8297014249e4718425b83a2181c37341f583ea0284902807b009e02c471086e10f561c1c027927c83eb0fac0ca923d1c6106560018e6082170b849214007814238fa001c0a10d1a1a3c24e800308e611dc23d847522864a343b4863708ea001c018d0d11cbd) (ReplayFast.packedGroup 6 0xd8a370c1d922c51b7e03c91a680cf01e4033405380a6455a0cac2cd03291b760eb8db689f713ec27e447f88fe46c236cd06520c51b5e03c926280cb013c0324061809e018214ac07d0529064e03d819287eb01541fa408b80f2022a1f9c05507e50fe602a83f884bf014c12f425d80a609720a0c0510281115e03f8456812301e404846d58f661bea368c7b30e651b063d98784881f1eac20746bd8f561bb235cc7b92431102e3dc840a8d6b1d3c3a646b38e9e1d02358c74f0e59190e3a787188c0f1e043ba45318f021dc2252c79f0f2512863cf878688ab1f0422a44858f821e32240c7430f1511e63a1876a88ef1e743be440d8f76103222ec7bb0ea1116e3d4864288b31e9c32144558f42190a209c7770a61002e360800a88231af4005440f8d72002a206c6b50015102e358800a87ef014c38243c581f201448c143a98ce21a0a1d2c08521ad0a660428298873f03a4846426f80b609ba150c08505410a6e042829a853b021414e429f810a0a7a190c05d0819054e02c815282ab01640aa407580ae01d204fc081013d054602c8150829f01640a7419981060662185c05d081d0bde02e841085e70174205400788a6001a16fc67122110b561dd90b6852f016c833428980063662143c0031b29096e0018d8c842b000c6c541f98006360a0fac0031b0d078617491be83b717bc34c41b380b205c48b0419781f6053602c814c831f1e7c38b418d8d5218da09fc373057d04561bb85f3057d036608284dc819f1a94058c6730d0502b6356837320fd029e84b83730415028e02e841281430e9434a839e800f39343288645000e454417940079c9a0b6c0038388811b14ec58440079c9a0b6c1c2800706064552003c1871c9a0b6c322865106c20e148b686910c9a028c0e5808d022a001c0f080a10b8e396418780ad031e062c56d8acf15ad001e08a82db070a0b6c3268645061e09dc00385bf1cb2029c29280ad9a760bdc2fd8d2e814f38ac71e8db51c320b4415485a71659028e0738e4d0c8a19441b0914122da0b6c04080c5014e028c0f0808f01b1029e8c68e4c8147471c05384a72375023672686450ca20d848a0916d05b61a44326868f039602340f080a10b8e39648da85df1c3637ec6d38e35034216b440f80a2811b1a3c056808d236902b6726916d05b60e1405680bd016237ec2ef8a4681631a440e580b10a4a204c45581a11b4e0a2c181883a816302f471e80b1032e36d2056ce4d22da1e6c0c380e722820b6c03f80c508e604fc6fc8e0b1bf6014c16885250bbe39640568499019e0634701419b8e861d8a09fce4d05b619141c283490c9a066c18780070b7e396417b85f9027d066e16d916d0f360e142928e2b016236d402980ad0196372a0cbc61303420c248b587fc831312d423440b1816238f20c3c0031b1d036606e868f238e11a41eb86450d1a193c8dd84ff2415033e06c8e07019e368206cc0d9019636ca0c2c041211d04fe2fb8d3481ab2f9c5f485c917c902c62ef8e8881531b8c05840a781ba015c34886450d1e193c8e381c9237611a407d817308824622051c46d011f03bc24680c4811b02b42364067a39a023a031c2fd018900c617f80c4800f44ac3074003800e00c403182e5070a0e241c5834906a6000c033916d1b3e029c24981b280cf000c03180d5000d000e00380672352018c0038003006a019c04182e500b6459c1c2868d0d220e241d381ff018a126c1a980311b9e076c725400380ce001c03182e507120d4c1a48385071647cc8b681b30006029c24d8e5880cf001c03182e507120d4c8f980311b3e468c0fc916d00cd018e0038063010e02348a8819b004e11740618a4a811b0234031c0a300c6001c054800481571e7437740038062000c08a8e810bbe3a1a054c00722a20ba452540a78106066c0789167033a454401880a7243a076c70540a79b9207546ef40a380c600c405180ab000e000c0278de31bce029c042915505c20a841518385071208548c740a7800637c401880a30156001c0fc8de505d20e141c4838b0692065405486190e16184c307877f091e12642cf87591be649646f740a1893649d2018c0070062028405380d5852e00d2053c0070062029c05082e507120d4c1a48385071647cc043916d05aa459c0cd830b03660674078849503ea0b4c72c40a7800e034406a82df1c1a096a050c031010e02840cd802708ba030c0c340a18062023603180070006378c6f382cd050e0012018c0070006045404691f305ca0e141c4838b06920d4c018818924a20b7c04191670336096c0ce80f122da02b40fa85df1cb100c6003808d05ca0e241a9838523e61a443468031027e020c8b39187033a065c01a83a722fe07fc05083212352029c0038003022a36f47168da9030a391c017815b0512108c8f643219b9e0b2c6e64197827e020c0cd80f122ce0674003918707120d241c2838b0006045402f869122da065c8a481f5039e0a3c144809d135504fe0038385000604540fc8de505960a3c1448de722da02b409f861324a60c24419413f9be637846e386450d1a193c24d84991bea140c2b792031bdd00c6003808d05ca0e1402d804f0d221a3416a808322ce066c8c380f106160e9c0ff80c508e604fc058807d00fe00c209fc00705ca0e241a4804f0dc21eac37983211b7e04fa190c003164d))))) (q (q (q (ReplayFast.packedGroup 6 0x38763fe8dcf1126386c2968dcf1246387410387e71c3e407c28b850f11ca1c2c4804e1f81760e2270ec6970d2602ec1c483a29c37204c04380850106208c70cc28b1f0614847f84e0f840e0e9a449cdaf11260c7c6d783750102020c0e6810d026621ac12c87231caa252c700c28b06d1373e04080830a5e38047078dcf0a5e3862707ce0f1c3314ac4094e0f8102020c1ba81cd021a04cc29587e710ca383c8444e17861e18da70ac0810106373a708c24b0b2d1ff641d852d0a561ff46d7883e9c1f1ebc39282589bc317ac6f04e0d89421ca2705c2470579381e1b98081010a0c246f54e05863204441994e038102020c0e64daf86ea02040418dae9c0314ac4484dffa1ba478a6fdc2a9054a3c826fcc7af0e4a478a6facf0f054e3f1a6f0c087010212e42364dc7851606960428de11b8e06840d28f409b8f378404080851dde067c7844dc581760e247264daf8406072a6d6c66f0f4920be0c5893a845720bc05d8dc504560e2400f81551b7a20ac04080831b5e3e440d98dac905f08ac6e28dc7003e055405d8381105e37ce415852d127537b60c58f90905f02f405d80b301621a94351854d0422184c6f98ded1026205c4178827104614dc2fc90509bdb062c6f64df3810e02140418f851f3a3e7c7d08f7d1f46156c2ef894a9bdb25044658923126a24cc2fc81ed1f7936ee2f98373010202146dd4deb8bda0b0a6f4c28b06de178c6f3c4a50e793786040808501063bfc7bd81ab1e75377e016876388fa1d8a6ddc303058536be04080831b5d36de6db8dba8457007c0aa822b10e937663318dd89b6f36dc7a281a51e15376e86f87c49b7736ec7be4dd79bae0d326ecc34d0d02375e36487b69bab09dc1d3422b81760e241154803898e11b2115cdc5003e05340868dc7027208ac09688030a5a373440048038a5a200a115c1b31b8a08ac4094dd38bf23e8a6e2c01f1b8a05326e7c37503f6072a6e6c663063e0ccc373834c9b97198c18f90f89b93020404181ca9b8f007c0a68dbf100e371687881548dab1b543e2494786e6251a6e1c3dd0e85370679481a11f6536fe29688aa9b7b19cc8854dbb9e7a06ac7814db7833e06847794db5834a3c326d9c537115536be7c88f25034a3d22115c081045636b679281a11f6108ae0418f90845308a411586589b53199434e4da58e8e1d2439287b120d9368e01f807499b317642ea8cd89b43173c2e985cb19a51efe3df87ac9b2b01646ca4d9f8aee16426ccc78b20e1365e26784fe9b2b01742804d8f887210bc7b94d8d816e0e1a6c5c3b309b51aee35d808a9b1317bc2ca4d87810a0b840624d858cae1372206c40d0d9d1d8602887609b0701340154d738b0a34de33c86589a5f02e405b861299df040c0aa4b3789222cda676c32306f20d0262bc6750d0d312e31c869a966743743a445ff851617e47fe453f8a7e17fc34d4b2d813a073a4bcc979074d25fe1038b2c92f31c442b8494786060e9a496c243067d243609683408efb17e434e47739666251c3b989790d4a24b44bf807b00fe02c448684cb0a7a14a4873877c9867136c611c6530b29179e2b985e6975b126c30a4b3787760c82599c52b12592cb62b8856d074e1c441d14b27813a0b1a58cc5e90c6d23ce35883308f7707742b647738f761dcc26e8b19099e23cc285890c96331eec589c3d709c51dce4bf87730f5e441a3b9c7730f7613744bf807b00fe1324267892d121a2c0629e852895e319ec2814adb8cf60d7a56bc6ab061e18ba567c4cf09bd291e1b8824b068d26ae354869892631aa425f857091630c641a64875899e137240ec3e309c51f261ec84e28f830c8c1a147bb8f7624b23dec3e30b35066607e81988f770434296881d026621d445887b98f721cec86e82588bcb17e42f247b980f601f41b647b384060e8a3d5c67b029213f23d4c58300551e9e34b86950c591e8603984508f3f1aac18783a68f3b0b841c2479b8f5e1a023c6c78d06651e6609884e08f27160c2c0802a8f1b18ec340478b9c120e3a3c3c13306891e1617682ae8f03063c39e46438c860ac23bfc3e309b51df603d807d06da22c23bbc31b06dd1da603f807d0ed11dd618183a08ee31ec4340476b891a131406247698aee179a3b3c08101be03123b2c69708d11c3638690a28e2f03b438b4763875e10a41fa810b821601923aecebd059e3b623abc10303311d4e2f9846e820f041c0cc4295a15a431c1084217854a085c14a4751813a072a2dac5af0b6a19621dfc5890cb10ef61df83bd0cb11d3e1bc833e87370e741cd86988e9b122c1904743899e136a38cc1bf0e311d0632386848e670c8c19f472da1ee0e3238cc171041518ae02c80c48c5318ac31486988e2f158c108471185b6023a387c5eb0d311c2e267911286af03ec0aa435186ae0d4432c470985d242c235fc6bf03ed1c1e18d83688e0b122c179470386621bfe392874707191bf605b83848823047411d802a8157045c05584108df70ecc05146f9a172095237ac4550e450b0624580a2831b12cc0c642bd85821a5c15e46f38202444a178c4b50c6d0a5616582f105291bc623384e28a630ba406244598a621162377c0ed04190ee635a838e876f0ee41db8658878b01848ae83c48ddb0d2c373c72f0e451b96351868a806f033401b82ab0dbd1b8e0a783638cf60d721adc35b0c96) (ReplayFast.packedGroup 6 0x17f434e5191888e0104227518f892a185a8c6c3b90f95462612382bea30f39dc474511d863244728c2c2e90c65122622f848909b6460e26890a28f2b1e542804bbb84b20ccc18c8bbaa2fb07b40f38a22a2f30c0c13d517383162a5a8b8c11f005545ae2ea85d916d945a62ea85d915354596851848908e1458e661851714454586288851513f9457601390a2a2af14ec67551538baa175c670479987ca1e623b8c65d0ee123e673b88f8918739dc4615151804a009c15080c321451dde0c18776a29f1a9434c514b89aa00aa8a4d1f10d0145163548568a28719a434e5141821a060c0e650eda1da1c1a895d0ef0d39449e1ec8e1aa23703b426351198d8a43aa87dc4950c2543e62bf90f8a11f0c0c84742b585020ad413f50f98ce216f2873d0dd066d2bc626b814b15e1437e83b9100a1af14f481050c98d5215ba85bc4ab092a3f1a12fc25f02fd42c63bb90ed23c51efe3df86809d0b3a1483847c7894a1f1c34e50a183da366284fc5d31a85215e73b8856a13b091c2ce5097953a175454d508f848e0b1a785c1f1133139ae18282c69bef367434e4df58cd2449a208c24908211b7e06686de9be337ec6fa419581a60652361c4290d8537be2148f0a9bcb07f42b64cd98b963362580c4cb16010bc62f582f088ff015423f4de38d5639aa486c37112191b5e06486d69b37000c6cd486f80f601fc6f890d11bde01f46f291f31bc649046fb864d0c8a21ba525c0bf00b2016c5258e4c849f0ddc1274125824a33b2410c07900fa20843fd86431031373e022825490f701ec03e877690df16b42e3877290b308d415846438ed208d432187968a5314a442c85eb10fe17bc2eb886e90c7199c34d47959b9e06ca294d08f10d2218c349807b00fe17bc88984b310de21ec26485690ed214cc3ca86070a51423e2958862a11b1924341506d81f621d2833c6550b85419632b836084bf054c1ab81808433086412f4db58baa173c62141ab835636d47bf50638cd619843338d7aa0a3175c2e885db1ac50aee07082bb06293a0674090c899b717242eb85d519b540be66a8da1199d1aee01686baa01319641db8fd98b0e00aa382c3b30e093f1e3558632874b088c1d246bb81921aec0304109821244c238cc0df0e313ef6249854c9f6b0dec784c6a91e11183e10d826e8c1b1834061860e9f3b011c04f4f83821a21d27bed11b0d351d860e980d70ec106ae0d5819f1e0d1f9629687e49ef70bb41c84f7383861a6235fc1d301a21afa7a2c5eb0b2d3d0e2f9809e9e83192426e4f3d8ca6138273fc69308e11b0e2108e7e8d7f057c35f806089471b0c2514ec3851641a248cc5fb1b5110ce29a89188833106476284332049106621384191d853cee33086809e57461412d4e819d02109c21190329e1f10e48154f0b886a10f482a4e779cee3c2a786c019001a0ddc1bd813680a70864029498385a2260a1e2c02d07893c2e02e80571d8a10947644f098bda1a62771cee308363b72779c373058d3bbe23286989d0f001c1434e858f5e3a0e39290ea9d0310ec21e905a9cff106c76d4e7d8afe165a73cc6530c8e13fa2e2c6771cc917062e286470b8139de02e843d085240b273ac65d0d3539c62f9809d08e11d563aa84569cd339a47624e6f8d8a0962736c5e90b290f2e1e5845d0d9d39ae1b98309074d396e02c80571cb539a6211842f20491c0e18c87029ccf19cc732c05d00b2365a731c3d70899398630985c49217030402c805d0a02016c81a902f1ed23f6427586890ce216ac48540c18182153272fcec902c23a4a72dce531cb63a3402c80571cbb05647494e5b80b2394c02b8ea49ca7394c0af81651e71394e7a1815b1ea939460af8fb49c9f4404725c38d1c931ad43e5401b801a006c2f785f304a92cb61bd8b2c9c8f016c02c832306c139162bf85c288b319ac22c91189c870b340294e4183ae43e271fd0f7071d38f65528507157500ee01d80dd00e9007600a801d004600a471dd06f09bd38e685d83209c6b12641904e3385ca472a718c0b9016e185a716c4d50c6b0f0c32c417182e2053a12fc2d104bd18c631886930c6938ae1bd8e298396461c0e74e278d52389625c85709c47133c33d86588583113416084509c3b19ec27e4e1b8afe16526e7c67b09f136fe193812106892476015906f09ba047c08d820a87c30dec2f9809d05850f3e1e783e10055243e338910a91e723cc3c4490192021522127c081010a17c412782c49203020404283031127090c15e482384860d1a3fec3dd089915262a487fd115a36bc403cdbf100d1ff629588aa8a93152435687fd10461a1c42280bd017619c44218617071221342fe9022904736bc05d80851202208c145889292031ab405880bd010624040c585511f322474145890f0a7a262a48ec08501063e0a480c90112070a2c499490181760214449c3891fd91ff62a487fd127636bc296882a8a931ff42a4883792a614ac49d480f85563c522a4cdcf1206203c1ba86a7017a020404280830162072c41b85491e563fd41539021072e4022407c9031b9e1a9c058880f017a020c48085491125240e6e7910b0ce6240448185371239373e27280bd017615241c4902112b32564491853b1281256629a853d12b1224e0c58f988ffb1ff46e788931c3638742968923010e02042378de107c6388649a85d51251)) (q (ReplayFast.packedGroup 6 0x4c560a78360a6271b1419845238e721e8c291836aa593418c96440c181823652988c49706414c3e33488b09c6b049419186e38dc60d6a3a6c74d1c6a18c23b0c0f90ec11b9e31a86e71161375e32e8dd7220d4c3614592e0a61719e497e8658a613310429d8c2ca60f12142f1523187664bfa7dcd2311f714c161b081050cb14c0e5a8828b17554c0608e802aa5ff0c94193802aa5fb0ca497e52dd80b602fc96e52fd865600aa83dc6170c613df632e907a99e719747be455fa03a157c7d849558a7633ca219c955086624f297dc67b09ae0cac32c52f9a0de00ac08f84dca5ef027423652f582920d6a979cec90d763ca2978c65706b937de6fb836ca4f349e450b853d14154bbe510853514294bb680d85251f214bae1b48d9d0d414ba636887c4a5cf03fc0808658a563197495852e58172084a971c32b06b94b8687691e2a5bf0c6c18c8bb8a5bb01641c2835a8127024c0e552db8cbe344296cc24705894abe957846ca21f132488752d78cae136a96ac6770b7d4b4e0a684fea5a319743308d14981319743318c08a59f172c2ea8ba2a59b0f5c259911309c61344966869308e211a40df90b50ad54b362b88569037e42d423552cb8d4a315a964c6651a1d4b1e595823517494b1603a8278a5870ecc18552c1975e175c5b752bf8aee1782925c49524954af61408da304f54aee2e68d76a537199c94d52b98a66440295bc6790b7d4ad6948833e8a332cd411a8bae88b708d433491a724fe0c64358851908b54ace25987a0a563199c3348bdea55f124c38652ad9c921a72954c67120e512ee05c8550895312ec25480c4a2c74aa467b90f10e16458a954c50b0a1e4aa2955ca230a1e33da954ccc324de288a953c5070a2a28328cfc235233e367a952c5d916a54a8e6c98d9ea543194c94fc4d1244d4a7633b86591fb316147ec41898bd60f5c0c4525f8b0e497a94dd0770a7a1a7a8d5c38d096a46aa94cc50f14594a5e35b84f08f7f19743df4e178bd612d470b51d38d56474a3b8d1e50ee21f12479c4e1078e1b064798d9e8c7f1b0486e83370662043431f85918b22138294ac4d109b92826283851514114a4e1e884e0a52308ec124802a87fb19e4135858507fa170a947c2e905ca170230fc67b2249135626a8d7281b7036c30f82cf21311e6e331879aa3970e3c704907488ef17e48e540a9815211dc2a2524b810e492a946c18303914a2e88586490e4d312e62585e2a513180484c5285821a05b28fbc74323ee21d22c8c3c70b214a0e32b9112a50314ac69f408d8a6e023293fd10121de18d293ec23523c149ee1e884daa4f314dc29d8a08a45714dc91550158bf20bb480a47c78f8e49de2bb85e296670c645994b838a562e0a93ac52b1a5149ce32087a2966743fc5998332a4df0f5c90c4e0d9c1a1642936c3bd014549ae27e84ff092e153283dd07b0d0149a60f889b2a4cf011c0e652658bf2450a931c6651955498634983a6a4bf09942e1525d84e6113292dc57f0b31495633c9254a4b317a473e52578bd2167292ac4030b85468e2f491a2a4a7010413e4d378afe34da928c24d0b39493e2bc85fd0bc5493618c8663069549260d990949007020404380b3017a200a922ce770fb9490e2c1823d0b35490628a8511137948fe2838b60a47b15e42fb85e2a477170c2de82690c25308e26d8693184526fe4df89c30a1e2dca4dfc5150a0e26fa91cc5db16d12dae5d485db16d548de4dc8509161d48d650f850919e548c628a85070a2227da826c0b3042637227dccfb90a1e145c6534fb993f6142c5054fb79f6e41342af8fba9f6f156c2ac8fb68abb3ee4825855d209d45968b2846ea45f17e473a51118cf209ac2bf85be8c8313243209110a45714ec6374e4b9c961a72431c53d10c548a629e8e74a44f170c2df849905e548962f79126a22344442705223899e1dfa910c5ef07c6386a90fd1a50895337e66f85d50bb6334266fcd670bb2337a90ec043013d486e2958d54a433049c27151578a6e455a90bc52f14c5485608881e72231484e33c85870cb14846695852b1a91483e070809ea41b14f429b8cfea417482c690852d1581482e295852f156d482604c83e508e12df65bf852b1715295e52b8a590a5a2df252bc52b0a5e295a903c319223d48165f7852b17c92a168788ca895072a0c2958a84a407155c1c75201a0de136a829c4370862109482951ff8a1633da8f0d0dd0d820cd48f08590a3fb160c11e8596a3f717a470d51f7878e04348e851f58cee19628f6c5d9199947468e88d9ea3c30f1c08684e0a3bf125431851dd871e392488050dfa0e236643d6855721bd476e02691d98092138270bc6ab1c2d0e4617583908f370c643d1879aa0d7437483551d5a39a463a34dc53b0d351ea625c914487cf16742cb83e70f51474e18783a0a35717d48d551d19c1a0cda8e6d1f50c6d472e7259142a38f19e41b051c58ce644228e1c57f232f19e48cb51bb846a447688e9070a3731a8c62b51b7861e3f1a8dac4b90add0e460ee8390a36312e43164031862200c28d7c1ed03ce270a8d6c4b50c5946ae1758630a353081c2b651a7846a18d618c833087830f0431a51a3845e39f28d0c235066d465618c91948b8f09ac2e3519f9c1a0cd28cec307057d466617582bea32f09ac2e15189860e46221e1c3c30b1146561178330a327) (ReplayFast.packedGroup 6 0x21c0418e8f1d363a5c2928483075e115c3af91c907f2139c74c4755817a1534067855088ff0ebc23e85250eaa11fa9d9c0bb016602040428283058a0c529d8c081010a15241b983030eea1a4c161477586e61dd29d7c26b0b8619541ae4f3d908e261414588b89dcb25b42e685c911f6264476fc087010212d42f5846c9d573b942d38eaa985f021475a80871dbe3b942ef898921f225c21f3c5ef07cd18f634a8697060e18da2c8c4c90c7a16420a3c11b028e05f253bc3e31e7a1b8253aca77185e14bc53a4a778a5a14ac53b53ad957214bc6914a83950614bc2968c7ca757444c1eb84d122c912261f18e7109121d4a9d4c37704860afa956d2ad071d4e9e9a0838ea74b03946d153a39c0e15229d0c5cb146d4e7e9678b970b9e2e6a9cec2030ad94e6e1378278a733173c51842ff85fe099c140449b893618b29cbc60b26654e56305862ea5df49e49778a2c86df0c6c145836ea33341a41c6828523314e4e973802a9de7091c2f88ef2a723091c2f88596a31f0394106449b8936463a9c7c69703954e362ea8ac4a717133c33d814909fd4a5e33392970d3d1eae26787aaa71321d49c3c04b09b54bc624d9380a20717bc2ce4fd5a03216ac7ea43cb82e603ec0c28273029a136c1d6c64925e100ce01983ad07960196064806485c70b8c150505989160bda7f1d10320d13f86135827a9e8f15a4076856c9e7f3cfc7f085a51fc53cfe2d585a720b13bd677a8f3f03423d1a9c2c96d109608d4443538386e20e9a36fc02d0dbd4e0617486129cbf397c0b5815f1ecd4dfe0128136811700b4045537d81f20502777ceef0ae14dee1ba81caa6f30a9c16582eea6ef459c0fa5375887e1c129b9c10502a93bfe03e807b1dfd4dc62c99358a6df00a4013832d076d0bd616582f4a6db19d43444fb7953e2a5429b8a928abb3edc2ae42b783220adc11641038206053a865c03d21954dae0728212a6d312441dd80a2a6cf4d9c64789f503d22a3a9b3d3671586079c516536783e207b44d453658bd22b5a09fc5ed027d4d8e07d8150a6c305240bf535f86ba0d84140837f061a18aa9aec1fb06ea1e7a9add34d25fa187a9acc04d04a94d5e30485bea6ab19cc344474184964d5419f86970d2a1d042cb53558c96195434286930b2d4d4e283877082334bfc015811906814d4628a8d98a28b12fc8a2534f849615fc19f86970b2d4d362c284070b8545de0998cec8dab1b5434f47798cae192c27e41938a8a064c8bb8778a4670dc439951f986e2376e125873296530c3c35592590c6e18bc247861705ce09ea3adc6690dcd0a4e3348ddb2201066e1cd820a81230ebc23e805500fe075c91991f903362ca48a684570526062c048400b8eb6002a916c04f24594d2e5e4852b17954d069a08746a693095413e534787ae19029a1c661224124de117827e91ff199c6ed91e4886724dc9a188ff08661efa47fc8ff126f4d0c49b89150866242a49bc8e90a76242c2958936a6874d0c47443c581920f12741ce830f854d1687782589ca33da47288ecaa68714ac49e48ff91d2141c47f53418e724cf299fc5cb0fd123fe29588fea67b0c6c1b5533b87ae1382219c8e9086614ec29b88fea6731954323836088ab0c6c22a4e638e4a0c6c320845491d3017402b8e771cc623a2206c40d00c9456618f834aa11f17b435583090c5d391e33c8e469c8308a41504de586e6423a079c15901e51d4e04e875292ff0dc43cf47bd8d5a4562370c5ef0f790fce3528de4847f17c411f417181f605c20e9c1d11c81042e356897e801301ec37040018002002423e842902160fca079c1d301e54cde01e8074925b0ddc49653358b2a47f41e7533381da46fa998c37b20fd4cbe18d91cd8222447a8c7c2dd1bf938462bf8e10a1b33d3c764815b1ecd1e1e29b910087d317a41f483790496165c32a878687d30fa4446c3e30bd21aa425c91cd0c5a47ec8c7846887d30fa42f491fd21b20f8c709859d0b2a08bc32986550c8e138408f8ee30056016405f838506be2232771c081010e11ba6f7cdef1dc539e60a58e78a65b052c27f931109f94cae188827aa6531a5431b53278a56332a0a2c14506c14c960a487ab0cae2b6a98dc31b262544e617f860b0c6143662f486ab21b244e296dc67904d6489a709c5811c254b261458706969b174c5a650319d923ca4818902d1bbf03246ef43e98bd20fa4928516da2da3932471c50f0a2e238a91bc36106be099c1c2520d8cba4b222dbc5b70cb1477e1ba8203039d461e299856c91fb19e42e1488d90ae230c47c8e7711fa22348c3927f063244742ad9312a257380c093904c847f160c11f8596965f2cbc7265063816e084a4aad20d12aa34827f2d06325b50bee16282c705f60a8272ec12703fa071c08484dc823b0de40e781cb023a3f92729d12b23c50ab614582ac84b748dc58e41f99ca63a9472e8e8c814b096c05281f89fd30a140c1836c803b0f5400e4fe5810600aa7dfc695039d203e7f2880f1f7d37c66f88fe71e2e0aac7e04fc9810e4c6a7e1c6950c5d3c8e85184ab23bd3c467888fe91e460aa47e44f119e220a941558f1c9e233c441538fc2a64712342a7532185ae0a7210acfcb1e520aac80340a5a2aa02941538214a63f087414f531d8206053298dc3b5005503ce0798140a6330c24163531785c20a82981d30315cd))) (q (q (ReplayFast.packedGroup 6 0x9bc30b8551050209fc175822f08fa3cfc3818fdd0a4a224223ec70311290a3623f80bb070a4db4460804f010e020403b80850456406c80c8f5f1fda3c94214847d075e075c07c80c9005a1034146922c913b19a412c8e6f0e46057c39788b088ff02ec886845787124ec21b3c6712212115a048c09106ce11fc62b91b90d261a94401883f87b23b8a3acc90311551d0641f852b1075165e3a085a70b4a3f4223fc3670b2e0f2c23f80bd017626244bd884b0eb2177e45e828b0c2e02ec0428997070a177a3acc3670b2e0f2c4258989010a22f41458eb106ce165c1e5884b131222f4145847f12f602f405d8081010a1d6413988970c2226442fb8feb1e3e0aac7e248978bd22ca23acc3670b2e0f2c4258989117a0a2c23f80bd01761d6441ac61726c91d6623f897b131202f405d80850c2226442fb87418e8240022cbc47f012202f405d80850b2e44341878303131225ec45e86111322212c14585f71d76400413a87418b563f4a2cbc75906ce02443a0847f0eaa0c1c425897b1312021413882770b2e1d7e14588bc8eb30d9c048847f0eaa17a41f1859c8eab1d044bd80bb01660c544c885f1048e17442ce83d911f51d0605d80b30102021462b91b90d261a5496c83148b530dec6e4447f8122470c1b3409186ce02f405d809108fe16a413b827524b21d022d4c57f0b524e442a447418c2617022d4c0bb07023b022cbceb50b563a9a23fc5971cc20d9c048847f017a02ec30b85a90e8230ba2cbc3670be2024423f80bb0102379418383810b521d6223fc081010a165c2f88de52722091c32382c50d2a1a1423f459784ee02ec0598549062a17a42cb8647221211fe05d8381004209bc7ea897a852302ec1c3409181220d9c1e58e6081230d9c0438081010a020c23f8755131208ac45e8ecf1d423acc7458ed11d7a3a54147828b05220334048475586ce11fc05e80bb0eaa185c2d487590d4617a431745a9817602f430b802104de16a47554759817602f430b8975130225c42fc8ed88eab02f405d90f905be184a3a0c75912e216a62d5875e8a4317bc73e447f8b5220d40438085010622743aa88970e821b9c23f901b10fa0a2c43285211f0911fe117847f1cf51b9e04080851be111fe3348087045e09cc93f86e72032406c7ea847e912f021444b828b1fd91d561e5808701061d5441d92ed2041227644e893307962132499c98b0102021414590691e2e3f9c39d82ab21ba3f0431a824b1111245e04282ed0bfe40344a58537126520d641a80bd0176020404288b5122e1a4c34a86a50d460b0c2a688ad1182184c45c88331b66405248bc0bb00421a14338826f11a73f544594835922e227c48b83cb106a234405e80bb010a36a435188df11a6184c2ff4da991a220d414588d1017a02ec042868511be19c46d488ce922f020404285490be20dcc16145a9931202ec0428021276223641e5884b0b5209bc139925913220bb445e828b1fcd16a61e5884b1312226c0428fd512f615fc2e085c3045622f42fa8677063e0a2c4cb89171fee3d7427692ea879702040428e0a86cf02ec0108367079616a44b68e1f12f609bc2e48fd5132202ec1c08e071cc1387e2d48e1f12d9398605d8e8e9c3f387c7304e8f8a920e02730c085113602044cb8e6104ea09cc15e8df1109539864c485c10bea22f48a187c30e721e3c8de92bf1c6b148449d4db78c96419a2d4c6e5010e0204863868b0d2611b4771844510050f2e9b683ca8b4725142958928879725b41e589910b9225ec33c83f984d6115a1e5c367132e02f405d808513120fe41c585a3117a0f2c191892d10960a2c2d4826b12f636a630b85df8bfa3ff22d4c3230102007c041835b1c6a1b8c41590b302e636da1e5c083010a22f4040800f004216a4139825504ee0d6c2f682c30d2a0dec31b882b21660f2c6db45a9810202142d48307057916a6042884b270a0a2c7e045a38716149e05d838487f326244cb80bd0176003c042802111b20c3c70388bd10960a2c1fc938504aa3f844bd86170bfa3f121fcc8d906ce0dc44bf91171c2e42f21b3ce6107f202f405d8087010a0d9c4bd910d070a3b448dc86150bbe25c21b3ce6107f23b142d485a50b463a3c2e685c91d2223ec4c88e17132e22f405d8087010a020c1c28eb31da23a846d483670f861e8c293893a9d2344348dc80bb070a02f430a8ed89d1f02f405d896d221a0e1476c91b90c2939861fc8ec50ebe16ac4b880bb07121d624acc0bb017a185a3afc0bb004209bc1c48ea88eb302ec05e80850c2e1d642efceb30bbe3b623acc0871da10fe605d8ec107f219e41c443f987f21d6422bc0bd017639821fcc45707f204e47608ec501761d7c3298503071246e404380831276245c2768ee90a423a8a3afc5c30eb33b0405d826b07110fe61fc8457817a15343aa845712d9120e0d081f688af37844c885d711f612cc22743f99d82021c042808307f23a7c75b8e911d72149422b43f989060fe40438ec688af02ec1c480bd017619e41a985c10c26442449d43f99d8a3b042cf84571d82167c76280bb01060fe43ac915b0ebe0e221fcc3af08fa167c05e80bb003e0fe4272815506a617043098de112b23b2a3afc34906a6086474e85251d5d115e1d7847d003e115c3af91c91b560fe41fa84e5084a05541a4835304323ab2241c59f1d8a) (ReplayFast.packedGroup 6 0x209c9c785a926f63b8c423831507c60954788447f800211fc30886bb0b2e23dc2e9922112e91aee23f8611126a00044b385d911ee021c04083d708d612cc22b461188fe00042eec087010217542ed85cf0bba120447783d708d612cc29589448bbb165c91088f48b2f17bc41f4525800222042ea85db0b9e21c442d922510ed1206710800088ff02cc6f08213041a381c35583750166021c040800f0bd6062434c80751c9a45b40524367801e00841b3447d86f204cc70144578a56253a206c52d10350f2e296882680bf005c0408023001e008408e400180be000441b4367860e0952146c5eb2359000600080bd0046007c0078021215638e438580a282771a54826405f800202f4011805f019e4aa4051405f9bc2017a048c3070c5d017e048884b1b76017a048c05f1b5e20ac45e89891322265c05e80bb01020214041828b0bf2184c7c681a91e3d017e05d83851312264405e80bb010e020c4cb86130bf2412471a8fa2806702ec22b400182764db402f8001027600cc4bd88d923f225b42e485cd1322385c47d405f827600cc9b6897b1dca0244000803302760e2c9b6828d12a622f4191892d109625ec02f80b3010a162c125898905061d3c14582eb0eaa20ac10886bb0c3207b424084291f590a360008091006604ec1c5936d00be0a3412582831bc21d52146c03312f625b42e48de1132104ee01980010176008413789010702234c00089010066024402f813b11b20a34467413b806602ec010826f0002024402f808307160e0409d828d109a02ec1c58381010e38d480d428d81760e04010826f017a02cc0438085010609fc1408243109a0c5435186850ce6154430b8f3f0b2e3f742928759107504ee05d800107160e04019802104de024402f827f0276090c421828b12e100ce000809100be02f405d859f006611fc33883670d0a09ac1c386930d2a1a94351822b0a9a4ecc309923b048609c43298503051a22d44c588d1108a245c4c2428d851a227c45388c1115a22e4419853b20290a3605d838702760a2c3a0413b810202141e540338b3e0004048805f0102021445e803302760a34496884b1cc2262414583cb9e2e00b40648087010a3fe43b18ff6851b192c32a85bc8277024402f800100660204042813b06ee090c23e413b913622f442585f51312265c14590691b3a450a019c8bd064609ac49685c111fa0a0413f884b0bea15cc175822f13120ab414593070e250006048805f017a02ec1468001027623641e5803304d6103449585c08067024414683cb0276236402f80bd0176003c0108033061e0a0c41a825480670244146897b0796212c04288bd017a02ec0438081132217242e8896d11f6262430885f70516400c78f803307b23ffa1e5c00101220a3409d88d900be02041818e071de60a044c8896d04d617244bd413b80020244146805f0276177418385ed05220f2c34a896d0c6e177c4bd85cd096a23ea2efc26b050117760008091051a221c42585dd0cf209ac7228989270a4c3445e45dd81220a342ef884a890300b42ee806509021b4a35dc579010202141578f190e26169498345df81220a344bd8989071602f405d85de82770e2c0008091051a017c05e80bb016602144c8813b10960c54176840d12f6262430885f70ebe3faa206c00f004219e41358e45269104ee048828d13220e2c000813b12da17242eb897b11f609ac47e8653222504ee2f88247079639f43aa400181220a3409d88d9081a2644443889b017622f41c080010d760bac1c6882f26811aee443831901061aec4178f8e8d77020404282ed10960af41178e7b03464c4a000c091051a04ec46c889b01760e0420689910002055c443808510561b7c35d82ed07c2212a35dc081010a3f9c3818f211bf61aea36fc8d9110e02ec0598081010a0bac18a870306f608bc23ec5f305891036048828d0276236420688bd11360c1c425847d0516262223ec2eb1fc51036048828d08fa04ec443889b0176020404288bd0702103415e837b045e20ac4178e7a881b221c206884a88fb0244146813b1136221c05d8291109622f41c0840d8dce08bc31a872313120ebe72a92c8852302040428dea82770004048828d1c2a37ca000c091051a221c44d804f010e020403b801f001e1fe40a68291105604dc088813b1e723d2c7788f4d01f20002148c091051a1fe400f814d01760ebc148838102bf3ec40af8f5e85232364443889b0ff2007c0a68291081a07047af815b82b63d22206ce03117a043444e8996875f0674048801f029a017c05d8081010a00841c593b106ea37241cb828104de167c1d78fef200a3c9c16582a70dbd0ebe048828d010e02041d78f651bbe3bf21d7c7f900be021c0408163206104ee0278087010201dc0418f531f2a3c047c9813b000304f41d780c9005a10a4000840c851b11f4146847f0176020c1c38f90909b3e6c2d58f8088fb0a3423f805f017a02ec041867518ae46e429393af0d261a54352861327661534426847d1302374c4b8484d810624d44c9894f0a6e3e8223ec5c908fa2224460898b12de0c6c2bc85f7048e37a4426447d810617ec7d1428d88fe0a3446f80bb070a02f434486730aa2231c86b88ca851b02ec23f8385017a0a3423e86890ce6154443090d710c911f602f936d017611fc1c280bd010e008434486710ce6)) (q (ReplayFast.packedGroup 6 0x17e42fd8d748bef35ec6c085f71afd057e0af8ec092e319dc27f496f86a6065a46fc2e3057914c6247837323a61e7c07685308937126c31b448191be120477c455f8abe407a4b6c569249215b24b3c57f23e9257e075821292bb13fc07d92d2866b0c6c19a494f85ca09ba4a5c371067e192c3434945a1ee0d2a4a0c31f0f450ee688387bf0f6e155c1dc493d8a2a441a49ac183274d24ce11a892f9bf2441a495cdff0f2124a62889106924720042df49178a0e3cea489cce7199a141c65949078212071a481c5d70baa339a47bc30d074d23d6422858921b6004c09b48ef8d4602420cdc0eb033523b61ec910291cb124c42648e380ba48c246fc08909023d5c1558f5a91a70ef417948d1816e082a467c5f924ed232e0ba835a918f30640f88c0c918302cc10848b984c6187a45ac28b247922ce080914a9163052433d826b115641f41b084ff0ca21954203926b2616081c035817e823b04b426e865709a2134c08e45e38bc6379c1b448afa6ce083c7d948ada5fe393432c48ab8cee09ac89292f50292195c328865509fa13fc37e8497080e031498582db00d621dc13c48a392aa35723e4c7c920a2228c2ec85d31ac1228e82888a31ad9229e32280ac9147162c82892ba913f17ac4d5489d899e134496d43cfa66a47f43c983cf24a1225631a90ef2285167635585ed061218da1a2c5990b3a195434b834491230f94270488986e248cc024911682530c8c094834290cb0dec0e443af875e197432f8d350cc62fb43308cf510ca221e201888184d61702432c65d10ca34b42ec8cc090ef012401f817c90cb19743318bed0cbe444469a462b8646187a1d7c65f0cba18ec6918d350c562e244328d3b10ee496411787f5162e0cc439183af187121de32e8d2d0cba250432f8d350cc62fb43308cf5127a196c135934d0bb2330420184bf24be170c8c88e79005521c618385ed250d219632e8d3f0cbe34d43318bed04d6197432f8d350cc233d432d85d50bb634b466084031c8918ae32e865f1a6a198c5f683230c5634fc2ea934f1a5918ae32e89410cbe34d43318bed0cc233d449e865b0c161824191826b06c24d340a5862b25224caa430c37704861cca42dc371064648cc8f483a0909b0ed48514847840a15aa422c027002a04da421c6930d2e0e82420c4b308e120fe1af933a90770d7c26e483787ae11c20b4d0d9106e3ce40b48e92906f058c0ae8e8c86bf192432b835e8f671ab41ba87b2906b0c241d04833a5e23962168cba10b9e2ea2029c2d100a5149672f8524905f0c648e6482781ae426240fc34d09d2440240dc31f027a143c6eb481788de204e071809e901717cc97b48018caa191c1ae47f58be2091c73e475f81ae1d7a3f6c2dd0c4e0c523f0c371222d1f268178cd919b6338a3b1c00101891d7e16791ce8eb303bc3ac45b78b6616ec32c45b18b6216da3acc2dd237d1d5600a80748e830edc6c146df8926460a029c07d00a50976861825c8da70ba41c44311862218dc07482828d7701b422846118bda0c1c9d445dd82ce058479c45978c1e0a0a292cfb31d4a058c7aa448189020aa41528efa89033bdc1538f5888ff0df434c4457a5fa2b6a206c0e9266d0fe65b2825918310f2e3339262852307c4737411da5220d0a043c42d20b500062d4800080bf133c8fa4017887e1652000c00100be005c08e85d9010d093e11a930c810f021c0c48610823b005c02f811d060e0a441bd840c834b1ad41c6411d9082257c02f8087010a020c70c88ae802f00042ee805f0796005c02f8081010604740e381fd08ad0476093801680bf017c00080870b52062449485d911c9017e0008481126a176c2e788e5244a24ba00bc3f9002e219400b805f0b2e000436f89350bb6173c47286bb125d005e00b805f0b2e000445c85db0b9e228c91288b2802f005c2cb83f90a49005e00b805f08fe093c0008597034a173c08e85ef1c2104760408083038e207c4b88dc71085005e2cb83f908fe005c0408023001e008429686d31102047441346d38a5a017c1fc847f0002176c2e786d28dbf092c02f46d38102020c369880110ee216c9c791268da704cc405881f04961aee1ee925a8b5317bc2d4405f8b2e000424086d30baa0f2c35d847f00bd1b4e35d847f002e0204011800f00421b4c08e881a8da7165c29684808d77165c1fc80011102175443841a58102020c0e388271e7a06922cbc47f07f2165a2d1d07121ca41a20d5c1ab1de9165e00b80810046003c01085970b460474409852b0d75168e432852b1bc221aa1fcc3f91dbe168a35dcde1102d168e1fc85a311ca18462958de111d9168e1fc832f08fe0004040801f001e020c2ec8611026e4e3c6f085a90b4518460408083038e165c40d85e90b51165e297852d1bc2248a1fcc32f08fe00042cb85db0b9e0fe4308808101061aec36981ab0dbd1aee04080830d751b9e1ee8c328dbf020400f800f010604dc77a86d39016489440f46118002165c2ed85d508fe23bc2408081010614b440d938f07ae3b8a1fcc0010b2e173c2ed85d5065e11fc00f86110fda23bc4ae850f120e133c33b840307f24b4a308c081003e003c0418611026e1aee9c785a88c231f2443a88e30fc116a61f18ee28b2f00043fa85970a1e145c489870b11ed165e23f832f126a02ec0598081001e021401080830a5a) (q (ReplayFast.packedGroup 6 0x2d143058b4c91a331745a8911921d60774391856d20ee4ae222bcc5b169e3a0c88040fd88f20ddc102837b019e115c07e891d0a6623447c18e5f14de14b45f5491d8d2a15b40ee8f831cde234659e852d149d18f673385c51b2a14cc1b982050706017402d847910ea18f47ea897c8c7b016402b8377021a3c3431e817f03ba477231ec88b109e397c44c4205840a12e431e480781020af23aec38505b6461231ec63d04091c3634a848b225d081634a82050e862b6c9c583b30a8e1c3438583208e1b08149c58743076621d408d867b1cca379c26783730d2236ec01580bb070a09ac97a46db870a4c9224fce6f071e1d1483b91230b250816102847900a20dec1bb8e8f093d164e5c3852d14c1127e33d84cf1bce21d4086813701f6365c27e8533093e164c72f85b504b239bc391872503ce41dc3a38add0d421b5e30e838c8b6b287c29689a68b27164c4cc852d1381164e2c98a5f14c2145c52985d50b9e370c2018b968b27079c2968b87231a448a24fc49f0947164c531449f90ea043424f8a211351127e12c849f15c2145c3858a9e893f1c943a38878840b0dec4038204890730e42968a7c840b081433d837b06ee0dcc96e8de710ea211409b92fd01f648da102c37b06ee0dcc34881490cf6379c43a87431cca3a3497d8e23026e081497e447986e60dec067847909061c2c9118a7f0bb22a1a241c52d0e16488c63085d918fd11e6546852d190908161d9938a815f017422788c280cf02ec0a48de70e864e2c1d980ae80a3014434a80670ad215c42a38479029219ec1028de70e8639949c583b30ec602ec057d2fd015d11e61b984758706407a22bcbb70a5a299207ecbed0a5a29c2063c239048a00aa057c67b2302115a033c05102ae0dec34a82a310ea2b6c3a181990ac6119c03381731f2e3ecc79481a125e5019e43a81991f2e1d0c23380671e51029e89485b704d60cb2033c69515b6158c0ab855309ca3d9c153919b0e02120c7d9405186f60ddc1b98695014e379c43a8743026e03ec07e805100ce119c69b8f07035e3dfa033c57111a20e147cf405186e60dec1518377014e21d47868a5111a21a546f3813701f634dc2b485470ece0e142da8025108a007c48e80e51bfa01ec07f84cf0aa61a5c24d8051015e1c3403340af8c2a128c4b84051818e34bc7988051015e1d7482586d70db611e421d849e80cf403c773905f20ba013c06d40518b6a014423a80668b6b075c7b740679eee3bac0eb806689471a442da861480a301ec0338eeb1d323afc02886210945019e027802d00ce412a69bd0911d39294634a87430ae2119c6e04a218a5a2882033c47500cd164e2968b88814f0dec1bb8373014e298c5288593019e29822c9c6951d35029e34a80a706f61a441bb8d370a661efc43a869506f60dcc3488377203e1bf41058571070a0ba416d80bf01760e0c33d879d0d2e211426784db1bce4bf423381370cb20af473c8593087e02c43178a9d1596175c56e40a78d2a1a441bd86971e8e029c2b64d3794fa0c6c2678de710ea043409b833301f603fc35887b71d3e365c0588ae120e2447c538865f15aa100c69b8a9f0bb22b3274fc65b0ce61a045704e9d899e425426d4e9b9cda1efc74bc1dd230d1e361c787470e921c943d8878c9d2b037c1054e91a2d64b02747c69501613a3632a92369d172e2c52d81ed16b539b63c5910681e70c649878e4f071e434c19980f301ae0b3439086f69cd3026c09b4e5fa68a448a724c22f1cf538d60cf838e9c53192c32886571c8138868b48ac89c3f46f41b482a722be260a171c6550c96194432b822923e60b8c2df4e19899614f42774be18cc619745f04e15a56219bc6054e0b92aa3502704c11b025600aa703c46b1e8611a2241c1d10905078607681e09adb07c46b6469b8cce1a6a066c0cd26f1380e35691a8908f1ab49ce43d98be60f62260c4c1108d1fb607787ec814b45d40524dfb82e6432a6f8c22126e104fe184813e80cb00b4032417582ea4daa6f5c6772699377e33e8dde9baf17b46eb4de980f23bfa6f3c4cf2711170e322864d0c1a170c24c93811c9911ee195930485f717b417d40db88f6036a6f2c6911c51282650492349bbf19747f24dd786e64c626e9c5f1231136ee19492129b6717ac85b4da9994a330429d8cb48e0b0b54382846c8b2f165c1404d9d80924412241c0cb09050a9e0eb937c81170a9c045439987260e6434c4d838c924192361c6c31cd240aa4a5c131023e3f6214ac6a71295097e14a825e9b0304b443a4d6d871e382449e4d3b8bda421a691d1130c92442266dc5ef07c6384c73686530b0613843cc917099b30f8c90c4503899e140a617c375061a07fc1d34531a11e14c42ce4bab827a2e3a5d4c21d05c52e860c782b28df7114437d844e971f0c7c47f4b8382560f7c26f42d185a22e0c5c74b99863e36b24bcc667071a392434f40d9829e03ec06c4357a6e60d5c26e47b38d5a0dd44bc87b296d70f3426d4b29824e060258bc10d251906960d287b687b30f6484e487983ce0e3a168c8791752431c5d58b6b05a217549128b9895b71eac4d5c875099e25b426d487990f21ea24c9c1e72395262e26888452525261635491b490fb0f8c8fd48798bd61aa443c887d0972126c2b8483586e61aac41a49819a82062c570497592ea35dc2fe8d7c92eb) (ReplayFast.packedGroup 6 0x140242ec381157a04b442e8dc30b8a21b42e58872909f23c455e812d017e4b7442748f180ae01640bf81dd157a043447847178e2e113a478c0af00b6015c478488380ae01640bf8abd118a04b444181dd021a02bc96e91191131236e6c19112817f02fc1a4838709d5222e02c80570a4a02fc4458349070e407c05f888b06920e1c02b890b02c7058c760488b80b2015c0b4810d03ba02bc46d92dd109e39bc445490b80b23d7a46dc157016a016402b88db041604cc0b448db80b2015c292485782660de4270865706810e06057805b00b20e046c188d511b6077402d805709ba0434096885711e30e3c3a38725126e0cda46dc0af118a0e0446a81dd11f202d4922820b00b239dc02e88db021a04cc42b878d0a1e238433d8d9691b739dc43a91cb11c1235602c805702fe016402b852524890e0646d80bf070239dc47084eb80b223547af84eb203d236e73b80bf00ba016c1c385c51faa23c246ac05d203123168639355086502be46d80af11d20304462853b12164d4c46a48c389da3dba057c8c300ae12cc05741ff8a1e441a049c1ff01252d2e025926695b7332c2eb8d58957b015c02c817c921b04b46c2890c952704b44114a83863e0c6c59f4a7d87ba308c34147638bea22522ddc649226916e697384d91b3916ce013801919da104439942f3955e2a8c29e8ac2806b16e413a803500ae01ac13282f3010216cc2dd800502ca38ea248c61b0c42404a220cc590bae307a179c26900de015c17987628643337c6b491531af90bce2458005092211aa002c2f3000a110402083b325860c8405c807502e621d2179c441076609d400292c326221d3426784fd0ce60f8c3e44005800a110413a80410766015c17980bd04ca41bc70484dc85e70ecc2dd85b905e6133c43a811b006a44a4000802a806b00d47264005888209d402083b300ea02cc05c90bf06420bcc2dc85b304ca00140b28874800b001472640878836021a53aca7f03163182538c07900fe3c12532cae1156e14f45554a638cc22f82529c5ed031913b652984ed09d2410a529d04509d6413a26fce0909bd29462f988409067005c161463390663932262c4c50c65293e8918d6e945b4cbc5cd415b82b63b02411c3771045288685792d4938314dc29a8cb2935341c483c914282cb015c01e939281a3418430e901080c30e0c80e402f805e03440b28060933f01f416591ce8a1313947dc8ccb0a1228122fbc9750bed266603e80791e31260635484b90c6e11b407088d092fb195c26884d325221d3a4a2cfb9142632c42898cfe9253139c2748f6c8927124c8ae9130923b192c32a85be91a311b47ce846881231a5434b80908ed7136c27187a10ec3134c09b473789a639a2390c77f0ca61b8222cc505099614d422c46f787ae1f220e9c6950d2e074a33fc945071d074e18381d30c5d164e2978b8c88f314b45bf42d38a5627020e9c6950d2e091c0e9909c802f03cc00b837b1d1e482a153c737237903ce00b837306f603cc5414205899e136c9c582d30f5503ce7c182a701e611e4102852f04b21c8c72a887b0e4a1d1c83b8e77054613942c980170002176c2e986f70a2e19fc3908e5f1cde4cf41c6869d03aa07ac0c587070596121c48f90988e432fd451688b11aa11bde7c182a701e6081429791210a5a0eba102c479002e0dec10282a71f0603cc12c86b10f6e11e400b837b125214ac9d6447986f611e4297870b0c7b14ac549459384b21ac43db814120e1128e039936088f311e400b837b094614b46e18a94894711e400b8dc3196911e600b837b08f2127e55d84958a5a346223cc01706f6172c23c8abd0a5a346a23cc00108f22a54241c52d196911e6267867711d21d0c43a83cd07be100c92f84ff01f600aa169c3b326210b2626788752716362c70442a7802e0dec1bb8a56840b17642e98abb0fea2af207ec52b133d03ce1bd801714e9014624a884c802f3e0c07e847901e60c7c02880cf09ca0dec1bb80170b260ccc391872520ee1cbc72a874720d246f443d89810cd239bc34e9101261e0e3424382d302c21d8200bc0fd08f203cc18f869500a2033c31e84e506f60ddc34b82a30cc6050424184a30e421ce48de820503ba0e3c956849f1b961d2429981390da215a428090af069612fc20180170b4e4b3c5cb42058002198c18f84e50ada15c429984ad2246127c72782930592035c0b082a70dee08143b547218d2a1d1c3e1838f1d2e448a241c2a309ca014423c80fd01e605041bb84830bb6173c2ea8b690fea2d9a241c2a309ca014423c80fd01e605042418663063e1a541bb87210a2e17643b588d1224614cc2b681dd071e372c3a3874911bf1ce43688e1f069523465cf87f5174d1dae18f87c30f8a1ce4368834b1c3e0d32390c2a309ca014423c80fd01e605041bd837714a614b45b1448386ee1a5434b85cb0ba62db45b38457848e0c1c92b862f03a708fc58c846711bd0506331831f1b9a0ccc39187250e5e39543a3924d237a0e3c1c682cd03a603e40b080d70282387c37b82058b9e1c82079c0fd0d2a0814067863d08f20dec1bb869705463e0c468848310ea133c3a1896d0a66448c8ee87c303ba1c942b880f30bb6175422b8dc317762d2a22bd0eb168903ce29991230f961ad43e286d10f861c9472782eb23ba077400084e508ae03cc498862f0ed6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2dbc60f8bd3063e23ec71d8cb1099e43c443a8de70cee047c4ae8e4d11de029c196821f12d138ee334853d099606926e1c13d11fd368609e853d052525ce00683c9826623ec6e1400d801a0f2484b85d51b150f2666d800d801a0f242ea87b3199214ac65e43c98f660eae66180478a5632da006c45d0792240c3e483ab0706011c2ea8e91063e1974000800d024e43c426e8caf197a132429e81a58daa163493f400d9406393440d800d195d011e3e48001075606940238d9512e6330a023cda1024e43c40fe84dd0b72138c324865309a23efc023922704ca1fda6d0c383169e3934006c4cf0cee21d46f3874326de047c4ae8911001a029c4b4400981ae00221d5c45d079200043e4890307560dc44868e3b0baa280c40d8caf099e19dc26d88751bce04844ae88e3080e03021d5c3c908ba240c6d087c900020c7c3318e091c76425c2ea83ab00a638fc33f91dd255a372c12b85330bea04e42748a21195d38fe0f3811d140538ee7048cda9c1f0a2c4674e0988fa04cc6e14daf8d5a383a029c31f0cba26a48388d990f5e1eb43db8df503aa1ce439786b5090e41a41a5838d01ae014a0d2c3c91206334c63289a920e218740d247b3840636bc3d988469bfb45cc65b43c987922f32481ccd712063392284c52d0a1137e629789fa9b8724dc26e4ae996762ba45da8dc3046a37e26e1cbd3139a41d45e34dc1899e23ba6cec7cd09b9365666a91611985362e2968cbc8f17079c3c54d87952e14bc6614d8394fe14bc6314d378a5e2f2a697ca730a5e30625e4ca670a5a2f2268dca730a5a305a182c2f9060a031266fc52d18c1336e54b8c398a5a32da611c0b704212fd605c820a97db44c40e64be196de26f42878b60969f33544fe850f19512d361e8802a957b18d4875822f021a0e42525ccbf13f2143c652498d83e238fc5cc497d845210ca4bbd23f16c925ce2838a8487232cb41c8838092b7256c5b7443386f610ca4b4c27f04f6039c03a445d88ba307a4b1c9110b7d2276329889c92b708d458245b99cba049c0fe84e308ce15c2031c30d00c5003600685b89297003471d44df801a137a164c00d0591019e0068066928b00346ce4937801a25f2063c00d018d24560068e08922300344a541e1801a07823d9c00d0f65126e006849a920b003466d4531801a14c2018c00d00610476006811c9163003445848b3801a22ca47cc00d1fb123be006929c9157003445548e9801a4d6a456c00d11591d0600687408eb300343ac48e1801a4c2a3c9c00d0f25018e006806291ab00349004899801a4e5a447c00d266504660068118879f00341e747fd801a3f223fbc00d25f11fc600692fe8953003425447ef801a4bf23f4c00d25210f9e00683e68fcb003480447e3801a37f23eec00d1b0d042e006810a8ecf00343b34411801a1042384c00d0e111c460068710811f00340474301801a0c023e9c00d2115031600680c4895b0034256402b801a00aa3e6c00d20dd1bce4878cce8d9f0a2c2f14563871a0a1417583e08a1314bc65a44eb86060e020bfc3710606090c0bf445d9836175460e444d83fa2cb2219c5f3013a0b121e4cbd10baa2f4a1d5cc690baa31aa1ccc09d03990bee2f688ee82ff208c14190bd074d030600692b4816b14244a240af837e1bcc09b4065801a04bc980405da0ea328a02dc09d039a1bac17d405984da4ada02bc0fb029d003605790ad00ae1134006405787ae003200cc6ad21c10036057800d0032080c46a401b9dde1d0a00cc8f9111e02bc18780c100321fc42ed87dc8033223c057800d1496016c02b8019072e0e6472d8133003609fa00cc8e911f2145480f400d818200343f287cc801b019400680af099e0064447830f00ba016427f864b0cee44cc3e4401980ca030405a805d00b2015c6ca8525041a158c227400d801a0064060813710ea01960608065001a006409b817f0756030444780af061e1fc43f192448757003400c80c100ca04dc06087f702ff016402b816880cb02bc447806523f248cc723817f111e02bc187898d0fa625a2032c0c1001a02bc05a888f0606027c02e805900ae39dc21987f7122a226447c813d1ec63a4c77e802d00ca1b3c22e83d71ec20eac1e44433818202bc447830f0866238427587f10fc71ff42ea87e889d70304470888f015e0c3c28789110ffa175448244338182003405780b5111e0c0c04f84330f9a1f8c0578f2909d60e5c0d78fb28867223c02c80570a4a02bc1cb901e82ff092c057830f086605fc3f784338b9617544b9417f815e0c3c1258962818305fc060843292171aac58c4907845e0e02478c72f063236b2470c8e10a2e142c3f148e18fba143c47048db86e223166c28340911f016c02b828085731ab41ba82b8911714cc4234873826621ca3fec05d00ae1ff20bfc0af00b2015c103817e91073d0483948738e9e195c270486d8bea3df22d5cfdf0b56411a226c05d00ae113242ec37b057d213e176870289db13b47b847ef8b9e256a3e9c5c912ed1c5e48387268b8b0bac1c0c37b013a17cc16340bf86f617c48a740af911602bc1c088c50fee17143f180bf25ba1f4a2e2c5c51b864cfc3f740af815e02d402c8057157a05fc0938210815f0e0402d805911b6220c427885d00ae01641c0817f157a077408680af0e2e4464447471783fa017402c80570e2e) (ReplayFast.packedGroup 6 0x2a141d68726950b176c4ad867d160e240c5428c64960f01cc8e085de95fb19f40008d950a2a141c5068a7594ea27e257dc1f10f1a0e3c08687490f62245c43a8d088c3b18740f88a7294ff43c468146d7a20e1edc35a86d71ef929d648888748c3b3df4883861d23e129ce51a93531efa28342fa888693df325c53989ef110e14544364a73992e4d4c63947578a5e2b2224ac52f092906ae1fe826b0cf20004191886106ba0d8437e8757042247042ef827b234a1fa407d81aa91bf0c8c3f088df01f60d82525c6790b7e292c47e4a67a31623f41de92da949710043094a2188f64c524fcc26b24a92616131823b04fd04a6124812892ef330c2ed8d4692b7219424f49418a76141c67948df8fd248ca432c52f0a562ac2365c20911ed18f63e6927a8b8b14bc6624591845e10ca284c93709c10f2611785c483ef002447d8009034a1b2c006c009001a0696665852b197d003600488fb034a00245b7800d0d52339c6358c1f07062f4c18f8cd508ea16e45028e4d1a76256c5da41a5801223ec00483c8814f17ac56b40098c7a142431e800d0012029c0fb8591034a4e8c29686ab10ca17ac25c88c78936389a432ce031356292a31ec00d0012029c3c1863d15291e0e355877b861e1b762f59286834b1aac88387af0e721b7468d8df5237a14cc0c58dfd034a24344fc881b194a26ac29787008dbb1aac5398df50a663edc701899b103626ac548459180122a7c2968cc08a8b054c7b3448386e2474a0fbc0091791029e004800d0ef61e0c05381f71a5e360c2c886dd0a8a07b42414701831632d22a2c31f0cc60e3c8ee8dcb0a8a19fc3a385cb09d235b443246dd863e198c54a8a211ada4d4c2ad869f0526172c3e188df0f89164654b8cc303da299a0fbd1070f7e16443d787b70e721ad48de8fb7031631848798cb4814f1dec053898503ee337c53f41f78d52154c33188c703ee15140ee856d0a661a7c4bb87c283ef0c7c2a98663144207742b685330d3e393c14985cb0f861f1406b86dd02c21ce436881f720d20d2c4a0870094430c7c33191dd255a372c33f85cb0a6617d409c84e904ae2a645108a90918f231c533cdfd054d261660688c716764772053c6a9220e1efc3d785330e7226148de80a714e9261660687bb1b311e0e6108a9f0f0614bc666478398da2a7c4638783054d25de39c81a323791dee5ea8a67178234dc3bd88c7071d1dee3a290771676448a2a2c31f0cc60e3c8ee92ad1b960a9c33f87470b96121c27486dd03161ce42a290690ef625066d58982918f077471348658e72387a3c1c18b198116466068a7321423062004c00906ea00349d186ab10ca16443c18941118e25dc393864f0e1d25de28a852b13f1231e32e8c1919860c7c4bb8b6526ba2bf446385cb0e621f0c43a8cc506961a7448882570bea4b524bbc133121a21d4463494197962f6428a90f113991e0e5838ccc8b23261488387ad20ee4d2c5a98977182e1e1c2c881a5a20e1ebc39c8b63125e46ec383822f034a2bea2c8d1070f5a41dc3c3831f0e5e19741a582571efa1ebc2fa87830cba32ec2bb85fd1282164465c4c17863e441c3d6872f0cba0d2c12b8f7d0bea1ebc3c18cc70aee17f44a08cc50b222bf45b2459182661644117891d0e9d2d4e60c852b182d2616666852b198125de88387ad20ee330c3c38cb6918f27ec40d8ca690cb0024365c00d07f31aac1b5c2031c490696142813e801300344c28865118e1b2c0048c6326a6317c87889e70a2a37d429b8c6080130c7c3318a8500120dac878872709920fe44bb81a5168b36a429b853d194d0fe6393847d126d0dae05a8875021a04cc1b589fb137a397c2ad8e6e86d735b45b28dcd02c239ba004c31f033a41c473680091bb21ebc0ee81591ada1c9439c83f906d60de4099928c950b330c6b6935312e72a144fe46cb930a231c18f800d10ca198c1c186a90b7225cc4f3881b18be133c87e88750e862d4c08686cb12d925ce354831f12e6029c7048e4d1a762d1426788750e8604344b685330526477472f816113792d165f08b45135e27dc11a875b09d249fa5a2c31f10362be411a8bb492e727f440d8ca9099e43f443a874316ce04344b948c7801a26144328c0d168a30649a98c1521e227544639350968b303433186a90b722754053850f182a133c87e88750e862d14086896d06321b2e19985330d961c8a432cc2119ae31b46d08ccd10ca2c1e28a891321e2281a432d0711b321ebc0ee81f10e72281c8de8127030607244328379160e46ec5b84da198420c7c35485b9140e36842878cb321fa21d45b8810d1b9a05040b082352625368618f86631bb2366409e81591966447c87e8b7095fb1c9439c91a723c641a457e822f050a17b41bd919c976b1d6c0b0931280130c7c8388df5135239b46ec87af0f6e121c39c86b520d20dac1c682cb00112cee29987a889f7140427d8407166d029e6cc87bf03ba029a574c37b0ea126160068bd5179a2f044c28bcb1ada4d4c4e690f1178d26161c18bd5176a1aa42dc8e09167639347da8ae9099e21d408684db12e725b42998e5e814f14cc4c2400d801a029c47dca9d11df14b465f40a7801a32fc053800d183e2f4c18f8ce70a56332c10186ad0b7228146d08cb110ea1d0c08f8571029a10342328ddd2105029e00683830f9233546738973197e)) (q (ReplayFast.packedGroup 6 0x1a043d787ad0e4a060461542e981de011c2ea8455099a38844d290750f5e1eb4392857305d2297a2b9c5d5134a143c330818114f1133602385d5024a13344e390750f5a2e1494d8bb0899b133402341e38a1e078c73644cd8cc21754266850f124628742fa84cb0ae648a452145738f86278c2a0c7250636478c2c687a2899b19842ea8f3b0f5e1eb43928181186a4a6c62d4181a242443c0c0440f82e213720f1c1e31e761edc35a87ad20ee1ebc39286612242478c891838d0302044c08782330a821a743af84cd081d1156077845502061dc222ac0ef008e17542608e208303478c2c6845481df011c2e585d501de06046a642bba2ee4b3a0c0c0470b9617542958d3081df011c2ea85d90cfa03bc6648903195e06042978e20830309ac33c8001128222742fa896309b903be02385d501de101415d8679000209ac1fe818119fa28a4330857311be30fc9978b908ae7175451489931915060629782ba81df19e4000826b07fa01cc0a285df04fe15cc06386b7214a0c5407791eb03021e8426c89448d6f0ff4000867904d60514039827f018e1fa42ef8a4b0caa37c49af840111021d6422542bb808e175415d88b1120e2afc9a98aa889df197433c88fd0b7e0fac2fa84ef0d6e39d24adc86d1245241e2ea89230bea241a491c26b0cf200042df89178ca6244426e4907880a3df2458c0470baa4a046ad47178f5e1eb41eb8e62880b101467e850f1451101628a850714210aee02385d505762afc554935315bd0aee33c826b028a00041fe807304fe031c2ef8573080a0aec85281270e2d101633c826b028a00041fe807304fe1fa45a94047808e19f45b18907008e19ec000840519a609ac6f58917159222c451885171ade19744918c9303ce39b2491c26b11be28b462248b1800222c248bc26b11d2011a483c917080a176c61c8907122f2ed40234907808e176c2028a9704d623a66f5867b0002133c43a8de7122223842e185be880b1874023c405008e1b5c56447bd824200aa36bc52d1a51011e2e78047080a2b142e785b38a5a349223cc209061a0282023c40511d2198436b86790bb6101433e826b008e11e44818a9708ba27f45a7932f16ce0c8c4008cb688f309ac33c800107fa237c483891708f216cc28787bc8b67248c2d98c309247198418d91cd0f79245e3308b9f146a3124287932e920f19e456689a31562143c29e880119e617d448e40478dae176c202804719b6081e33c826b028a081c00083fd149601cc329864d04fe25140c046d7880a1b5c474caa50a5a33aa36bc5db080a1b5c66d48018a7a132c1b08139252d1b5e20286d7150e14b463f46d7880a011c26086d70a1e268c3dec52d14311b5e79d87b70d6a1b5c1c78acd03ce28d2260c3fd04d619e40008073028a177c13f80c70ae60c5425d84c08ae719e42b942e984d619e4191836116761bf4105814f23820e1407d85df05d2445c44084430dff1a542b8457385b60b74491414586560512208c6ff23c51016202867d0f92011c6ef84111a0a35846b780471a5214f42b98a310a1e41d467987ad0b4a1db470c44118b9e340c6b287b30b9e3244208857383fa01cc5944411945e143c36b4405882235bc6828661008e0004135812517361ef41ba86ad0406048c1d183a7188a0dfc186831b018a34a4265853d0daa15cc96d840511f91ef62088d05100228c43de90749003104468280470206334c2858f3b0f7b1eb469490771ade14f45274411808e1ecc20845b38a7a1efa091c37504061ab41d1837f02460e9a208c0470bb6104433e85b312062d3c36b8c648b674b3402344ad821a2c4a208c7710f66040a091c30d095a031420087bd0e122202081c1fd04d619e400083fd00e6060409187ef160e0d72023c95b008e351c4bb85cf1a86040c023895b1a8e173c6a1812512ee33dc2088c8716a6352c51190750f5a4a6c68c4411808e256c6a38d4b22c61b5a136c26d11f9049633c812506f20c8c0008ced0b661ccc135841106c237ac0a74047808e49d23b8c127113a1372081c00114e9011e4ad91770b9e011c2958d24808f176c08180470c3b09ac6f58679000227e420188870c9a19542c3880125e24e042478af1217601b413f87410895040e30e88e90bb6256c33e8917020614ac67541038bb62bf45be81030ee23122081c31b0cc20ff4135867906ea0004340911f0f5e043439291e3045e3f8413f806d0fde0d741b0839702060722474c61d0b9e176c4ad89070a0e29fc0fd88e916a632a2483c67d120e49bc3e4490783f623a44834b5384d619e41ba81fb00e6177c13f83031496194c32685870df2373c09181ce949701cc2ef82fd04d6292a483c5db120e14ac5bf48e984d619e4000814911d2048c0358178920f09ac33e8907045e09fc039891792064d4c6544907920e34244978c26920f245c3d7872523c64d4c624461d8b9e256c30e8db5172e32445a98a2f0a2a07c44838d03176b19f45b1c70b0f91241e2e78661122e45243d782eb05da1c944838b1e96a7173c8788d030a0e19f43e480730cc2245c9a187af021a1c948f1822f05060bac8a481dd03012a164a284e094e714ac63f49ef9b4a0e32483c90723c518762ed895b150a2bf45a989ef14e6187457d8b9e96a719f44818c651ada27f259dc26b06b619e497193af0806053a542c26b12b6) (ReplayFast.packedGroup 6 0x11c33e805d0302048c0a281ff020e066c001850b17c1066e9528b5a8007011c02e8123030205140ff806b0336197400186a910da081c258863105d615bc0ee914883ff09ac33c81fe833709ac2998cf30bea170424b820682470cbc0c0804700ba000c3548123028a227426e884525b619342f5819a828b06041358679028a0004174412384d6000444e84dd09b62444091420784d619e489b891d11a617020f1c30714a5066e36e819b1c4d0606023826b024a017400184bf0d5215442b4412980621b72092c6090802170202ec26b0cf2000418785311fc2177c01f805d00de0fec9d2897f04a901be18785df1fc200fc1358679000205140c0806f11f20dfc9ab80c480bb00fc135867907fa01cc46f83fb04a9000e1358679000601740948fb9024a078c0ffc323057504960358125115d04a602e8003025201ac0f1c10726a606ae5b285d91715041e5b085d916e901ae5b885d9173d0176001804700d601740d5810716b106ae13586790646081c1ae4107a6a62d52035c0030cf209ac083806b03562dcc5058cfb06460494430820f15460d748aa8b0b184a079c1458fa8835701ac083805d000619e413581ab137e143c1918861144e26d41ae9155222a276c14592791fe906ae001805d020e01ac0f1867904d607fc191880103562aba0ffc9c313262962035c10700ba000c03581e303fe145422a41ff80060174083806b03c607fc0d58d6d133907fe2978a5483c704944df895a80d74d4c02ec003020e13bc02e8b95024a06ac561405d8006041c277805d0a56485c0d58ab880bb04942958b888007000c02e835100d64d4c63985d918bd01ae64385d918c50176001806b00ba078c4f48c710a2a14bc54089230bea48ac67941e380ba000c035935313da07fc3d6929b18f90176001806b0cfa011c64f89f518f6323c64b805d0f5e14bc3c784cd151d000e03584531f72148c0f1800319ee17646534003a20e1ed4363865d0c3a17644fb81f10a5e000c548461d9ada28320f1d3530c3a17644fd88e711d6078c60c461d9f72227426e810d268630ea291c4530ae6148c68485d9196515ce8f68d4a8a4701ac2298fb91e761ed436386610a4607c400183170bb214bc54f43178a5e2b32001c89d000213740868911223e05bc96d8317000635ca291ca350bb2281a229c06b008e114c2b9861d0a462a8c2968ce88c3b19f42958a088ae701ac22980470a0e143c29189a10a5a285a291c3fd12461824851818889df13bc6808515142913be283929888a7011c22984dfa20e1edc35a91ab1ef91156297899c88a701ac22993670f1a0e3c3a487b11e7628540888aac88a7011c22a84df1a02355c79d89230f5e17d43c78453257d137e26f852b19e9137e79d87af0f6e1e3c35a90ff147e133649185770bea1784229c453031111566a58afb146901ae33e826b00d6041c36c835108aa176462f84ef18c1115633e86d904d631cc2778c7e86a331b42ec8c96820f11540234103990e14bc543406b808e06041358679028a19f400084550206227439384c1122613340838361231636ec1a88d7309be23e43a0806b04fd041e54a8107222a30643808b451f3113369a9852f1521130628885d923fd040e081818088ab060403983ff85fe0e121fdc02506524c5215dc35d0dfa470495e4207a3820e142ef860b2272110c440418184d619e4000835d275e247424c860b018a00c403785de825309ac33c8145000204a2081c26b0cf20514000810300d623e42df81478c160e12081c26b0bbe09fc175822f13dd0366135867925c6053c1ad4047808e2ed406c40ef899e0004039938b21e2051c5c1936107fe0fec0158c230fc6098c14040478cfa036402385d90baa09ac30e88e91b16425a06cc0470b96175406c80ef040e2b42077c0d9008e0aec02385d501b2172c9688d0d01de28dc2878103189903be02385d501b2172c33e87c901de01cc0c08ad10b961754103c52d1a6106060fe8b2882073cec3d787ad0e4a060206cc679008e175407785d9000209ac0818207195e2de41fe88df09820362103c26b008e17542ec867d040e11544818a030a1e13bc65e44558206081c02385d50002115433c826b07fa237c4e3850f170a13bc5d840d9864603641b04129864604a41ae88f914cd040e08180470baa133408180470baa4b44291850f02221754890852d1869148e10380470baa117408144ef899619e4400853d0caa13ba103c52301de040c02385d50bb2081c6c545238206011c22a85d5099b14b46784455808e1754077810308aa1334287845c899b011c2ea80ef02061154266852d1905133608180470baa3cec3db86b510f211762968a1c88ab09ac33c8001028a1304174c89d09ba136c09588f902474b6c1d988fc820709ac33c80ef008e17542ec867d0002040c22a82e90246388452f83fd11bd048e000812502463a4222acaa9024632ba174c2e9020603bc02385d508aa143c3d989a488ab040c02385d501de4b4422a8a79156a132c2a087af220e2b7a22ac0470baa176433e800102460ae4481845d060624cc58142e9820603bc02385d90cfa081c84b87b301dd040e07780470baa17641748aa9195e04940818b7908aa248c2fa85d519e2284496885d51a2a31dc615831b255a394c34e81670b1a1f0c2918e5e88ab17540928b7925a2))) (q (q (ReplayFast.packedGroup 6 0x4fc18385ed054613940798231045e07b428887e3190e2fbc55d8b8b18764b7c0a08e7b033e4c4a180c4cf24f6245443a4231857e47cc13d413f80a604fc029908f0c161674304830906e617b411c82a10586038c180413f827e47cc8bc4053a442051402987bf0fc607b6001847480a70514029410380020472029c2310f7e176402983170bb2000c4008103103245f46cc4053825a014c43a84c080a7000c2ec880100a6040e5438abb21be2b32029c0030bb220042cf87a10206366402981ed187508c60a287bf04610c5e28b8511144508c62ec82310a22127a118c0030bb220042cf823116b63a2c6cc42318cc61764903810d10ea08c418b85728463447433192070d021edc35a87ad0e5e41dc118852f035a366464348198a5e321a400ca6b0a5e2fba3f1c5110a2e176426090f114451efe18786ab000217ac31786370c160ffa3dec18301124dea3ddc7230e5e434a300c9a90c021efa3d8c5f5030108c618c8aa514922064543823113523664880838d21a6121c06b85431c851e866b58b250ebe3122300c60120e21edc35a89a9090e36641c681d5104d0b8e121861105c60cfa3bdc0b704d24af23b8c0030cfa00242ed832117f22c84622875fa0e2439476147418bb61764001867d06422fe45908ec318891c5e44c80a08b7f23e42df43d38b020f4a388c0b90629074e0e98dd287a70f4c6c447018afe39141d9922689af135c27746e784961c8236cc6d90b9e48e236ccb6d0ba62e8a1a2c24b0689000e00184ab8bde12aa35dc5ef0dcd1ade2f7881d2206047c298465d87ba136c88184d10c3b134c11e43cf903a047c1e745af8d5a420a126c303057108f6126823d0055160e868844687470e8c2b687110ae10d160008599068a15462c08583035515065fa856e8a63384c00085950ca619343238a84889f113c72643c58a4a4bbc79b8eed1ef20f147d345238932112a277c67b265912f62f484ab87c630ca229cde30002423c2ce81e110690ffe25e84ab01890ee6187890a842302e410842178d5221c2103c6a90b71000e103800283df1aa40c085eb097247544c041798bb2427a023d369243e11c2001c179008e186422985310cbe000c6a58c8707fe45dc5c583b9144613bc67b850f20ea1ebc3db87390d6a30ec4978e6d071a3df438381ef0bfa085a277c8751876043412c87231a8a41dc8c943ff88a6000c29885d3198605e46438abb0772288c385899319ed0ee622980030a62174c2918cc28007114c001852b1a59000e001845307720ffc9a9861c87ff0ee429885d308a613941ff870b1ada25ca1ffc3b90006114c29785408773114c0bc8a7281df14bc552400389de14c42e9845302f2011c00183b90a0e32a42a5915700e60ffc810400382f2000c077820489df14c42e9845302f2011c2778c648a8335b44d1453188a6000c6b2800302f232446a18d6d145e4d4c68180ef0f56333c29985110f7d13de1e687f689bf08a415f445389ee114c2e581790006011c2988c891aa2289426f850f0e1633e2298c4f708a6172c00185311476314428a870b1bbe1a043d78541174e45dc2978ad48a831c949a385408a63172c00185310a2a141c3858a0e8a630ee42e58179000627c4608853116ba45dc2978a888a63145432e892f127a163438b452389de011a27bc04708a613be25a83d70f4113368798aa688a7000c2e585d902f2319c6628cdd08a635b44ff4453800617642e58cc50bb2172c0019353040a32aa0bcc0470d561dec02384cd02f20c3c35584f500020dfc24784bd018905e60bc8047061e474c050845306ea1bba0bcc4cd008e1aac000890d09de0dfc298830f09ea0004311848f03c20314074831105020d4c131817902560952277c4cd008e0c3c05084ef05fe0b9c46544f58bd618da277c00108a6223c05044cd814e011a257c17106b5115635588430c5d114e3558401074107fe0ff836086031aac0008301272a0312227ce870149100634b932887f70134015436587be1aea1a8c4af09860312174c6971f850aee00b82c483ff0c8c0a780fb068106ae09a87bc833701bc26e84db07a22452037c4d10f9a24541f284e280bb161c3298585122a1372026d38709b9000e33c8047000209ac0018deb009a0c3c46f853104f6177c01f87ef04aa0d741b0925f06fe048c20480c5227a1be2026c047000601bc0ff804d057606ac02e82e9033635b403542bb857601bc0268047000607fc035865d220e1eb483b83510bea1a721a8c181008d0ba64de85d913890aee023800300de07fc026805d040e0aea0ffc05d03fd0aee92081aa840f011c0a2c00102531aa42f581258972231c3d4404d808e000c026826b024a17042048128824b011c0a2804c820f1eec1c7404d865e011c001805d04d619e400084cf020e4b5448e85c1009a102427b8365006218c426d812508ce17ac25e8df10fba20ca083c003008e46cc267826b1bd619e400084f923d616bc08388e083031aa42f591b0828f1aa436e41458c1204a635480010251013613585c108124b5432991371bd619e400084fd029600c447c804d159e04c44a28dfb04f90496318818504f9048e32984f511f901360269252820f182c3048001018a00c403485de80df011c001826b0002100c44381250c16031403884c3089d0176135861f25ea01bc0a3891c8007) (ReplayFast.packedGroup 6 0x2e09e852b0cc613842648b7d1a4e249c49284f10f3613cc88e8e850a7215f42bd83f50072043c00542e38cc61a043d68b8b11e233da147d2a7255503be004870b0012000424f805302f2040c2ea828f01de143c08185d502f203bc33190710f5a41dc1718abb158e2b342fc869a85c714bc6a2877d1a9503be0778cf6851f288c29789a280a7014c1478457052d0a3e00482419c1212cc88983d706ca090422890d100e2381a029c00902f2040c02992cd0b9e17542d9831682f31aec0044103801205e40818253a4de0a5a081c10302f3014c0048003068a1174129817917e2300c4e8847517f214542bb81df051e12f45a086810f5e1eb41eb8e63177905e6129845d00a6002425e8405000605e443a82e3273e10a408685151d09101600483d70cc6014c22e84050d021ebc39284bd04a6130488e86410f36163493a8d468983014c5c8852b170912f60008009068a127e09989372675094e0f6834481e704cc43984e104a603ca22ec34508af4b34004434588ae0a5c00483dd0689115e02980090006115c22e89a514da2a2c18b8663093e05e45549075027a143c3d6876d156a132c25983d709e60fac223449f80a6000c53689a5157e14540f88d9888bb014c001849f0012014c22b845d085213040f38509092a41d409e850f0f6a1b1c25e45098e160022260cc930b96326222ec00900a6115c001817908ba14b46789075027a143c3da86c71906079c25ed28516251176029845c88af0a5c02980090006000422b89a514da12f456f8a7910362aa222bc0530006115c24fc52d17d1115e0008009052e12f40298457093d12f61b888751bce1d0c09083cd0805127e2148003092a04f42878544892b34142e58d0c88af014c004800302f211742968d3f186a206c6784429a74228c2201c7f101810c5e24a85cf27190a5e004829706ca0f5c3b542e39a8e172c6a6429788060a5c029800900060b8c2ea84ab08510b8e18b82e308ae2e4458d822f046a23b46a3449595a2172c564447580062fe42e58bfe88af115c171911d172110a62148a5b0a5e2e2a214c8010e162c4c08684291d090c5e385831688af0b8c5f8445586e60c0c6d74297852e100e2598008852f00241ec80090e16000c14b85d5080610a624a8e3c880721945c58bef095a3a1214bc05300120f5c3858003051e0a5c18bc317157e14b468f43178a0e14bc554429780a6000c34087af0e4a0a5c1718bf11aa62e4418c857724e50b8e295852f15690a5e3ab8d46851f19843318bdc84830004324925f0f99058e0b18f5e8463012427141f38f9a07cc09b802b079a252a0f9c4dd16d624520f7c65f0461011e2f584b50e160f5c023818883d70c3c14182810c1e0b9c172845483bf43c40bcc6770806133c4ae8874825f04cc2844065825e092411d8064825f0de43a78347025e1fc2032c37900ca1fc41a0410b86a218c2029c009096a0f5c2c1818880130024029867d0f921b9c0ef40098006042c0bc867d001105fe18f86ce82f3077c0f981df0216014c12081ef03d5042e0ef8053048205fc2e985d9000619f41f48bf7021614440a281788483000c3088243060e0a5c13d42318cc2198c5ed41f38bd60f8c40e9257024214c20efc1df000619f425581f680130fa400441eb9b0e172c2e28a9883bf014c33e85d90ba607ac36c8b9707d2174c52e85d9172e077c2c941ed87c61ada0f5c0530ba6176c0f585d9095635820f5c05303d607b410b85d30bb2000c33e83e917ee198c3f186810f5e1c942e985d900062fdc1839195070107b60f58001120a07ac0f982070ba617640298a2f0a2e174c2ec8053000607b20f9c1eb000224142e985d900a6000c3f181ed82162fda0f5c17f042e014c0f585ed07c642720f5c5d30bb22b14297817883bf1aa42f484b907c61b74238819124ad05fe25e80530bb2174c562852f03de05e209fc5ed08ad042e2e985d900a62c7c6af875f188503ce12087cc80a74884029800300d719f400440538bb2176c029806b027e05fc28585170fea0a8c0018c090002359c5fc896512c2341451880f310ea43c408e810b1ade04347108b9b192643ac88c8d290e461c940ef81eb20ee1d1c8a1853f25120e320bfc13f0fea04fc03580530bb617640018d6702fe324c5fc896112ca0a8c3008d6e82ff000c5fc8c0900020dcc3568303021605fc5cd882f05722b2209fc0530bb2176c09f850b0a2e48846828a3121e21b5c710410b821628c20a0c4bb0add04fe91080530bb21dc2035d22100a6176c2ec859f0006359c5fc89770a2201ac151813f1926311483887b70d6a1eb439786630b4636648ac838d051e260c0f990c4827f014c2ed85d91ade176c2ec800317f204fc51890890f5a41dc3c38d28827f176c2ec83030a22000c5fc866315262e6c34083190f5e1eb4392872f232a09ec12b834a812305dc26e406b80a617644bb85110bb6000c5fc86630d021ebc39c874080a7014c10b80530fea014c035837705c501ae029813f060e000c2ec8001070605042608a630d021ebc3928091045e08e412287cd09b607b42fa8f7d17fa18d403541ed8c624dd42e08273203210a476040918006298c34087b70d6a1ebc39c85ed012217d47be8c9717fa31240f6837b2331024618385ed012208c20f6c003192e15cc56690a117f905062ec80530006)) (q (ReplayFast.packedGroup 6 0x92407ec63d0af900b601681a101fa1afa0bcc315273505ce9b1852482cb17dc81c40ef921a03bc46d41158a96045208cc4af014103be077811903fe0a5419d800707ae444c12086490c9e194c26880bd1442028c92e41198e16001a08ac0a5206903be48082950476001c1b880ef02422dac09740a78a563562052c9551146382c29a8d1680cb14ac6994007814a019400383710b1a24342c940a58ca21a340038371219e0d0413b90bd27050196003811506e2029c03292330fc2222413b8273217a190431580751bb602cc14787c880cb029c052890d1202019400a800706e211f403a80b7061a0e2405040a792fe001c1b890bd08fa029c1a340a5814a001c08a8371120244cc1258a470fa6192c32a832502ca04640b984ff02f2166208cd0bd007a01d41ea830d24c2166a052c0a5000e0dc41218303104642f41d380a10d264ea42a883cd0fb9029600380a504e609dc01f8549234a04541b881190682195c32587f11bd60644129839f050d094e2a8854d09f1064605090a924d5046608a8dbd0232056e33b87c88233001c052803f0a92045411d88b306760dc40ad811902e60ef427f415b800e029401f8549022a08ec19d8371081a15f41db8e2d0b4502960038371068e42f4052827b01420b941c440a58a92433c0038371068e00f43f8864b0cae469408a80e704ea01d46f581730ef213fc85382868037056c7af40079c120dc400d8651067e090c1b8801b0ca20cfc12583710cc61ab400d8651067e0d040c885b3000e006c08a8663019e0294868864d0c8a0bf487d85bd0f91006e1299233022a19ec19186630036120c1b0821b0fc2222413587430242365c1db8e3889070dc435683a1074e08246d783532579006e08a82530cf6198c356801b072e216a00dc6630d5a04541b8801a850f2cdc0bc846a814b0dc43288341067e012434682430b060c3c0528482800f393414380a504e2001a331c1151b7a18422d1c46908d61a4c2f985a30dd11846004920a82f305e4471442d885a10f421884371db51416565852d1a5510be3088505083a10bc8204611a07a3b34211903a8a8b1c247e3447da74a184221dcf771b1e3a62081c47d0266040a216c43b085a10d477541159c120452282cecf082e3b4a08ac90d06e204542c980b304810a569198252822b0dc408a82952466433c1a38549064a04d42be83d10a8a0a5614a8483061e092408a83710a0a163404f80a5113d07fe13581fe8c1f29042eb8a3283230644374450586e214148678325068e04d408a92330a9215f41e885450a0b24341b882950d56141405a82890e1d141614a890f0c1d0a56282829504961f22282c5050bbe094a282c90d04e207fc12940b58a0a02d208ac90d022915f63f8857c8a0b3ee42824419883237ba330c2d50d8519061b886a7074d184685e83468877415c21d8edc8c1f44340f54177a1361bba053c6ab06e209dc0bb83a70742445c48080a70da618c2053c1e1014d18066fc899a83ff0dc4191867903fd17165a28da9138233322d9c0a50741168e907846a8b3b341c695853d1ae1164e6d18075026a0d1a2c6c6ad0d95160e8a388f7013d040e1e881028a0b160c28985051425160e515850d19fd09061b88240884f3b842138f0e8afb06ac1a0457b827a2fca2b9c54f0aa3030c1c4417782ee37522a2d2d7219d0a561b886a70d0e192c1a08649052a443426d8121120208ec1e8812e81c71e4c3f78e22803b007453b4045897615aa00ec5a907c617bc00e9165008a252c11f809f0172038c85190d48a7f389c74a8538898b0f5c262453989724abc3d445319ae623e447042d7870210cc16b8e408a234cf471a825884a329dc1f1823f04a2252a162c08501020b12226c1270899142605980bb062901be2f785a907c61dfc921806e82fb13749b9817c89e71a542dc410382060d02278d22318491356098811f0f250b6673887fd101509be16c826e89970d4431b44c58966136c34a87650dbe15a2260c52f19f112f60d68f7a893f1b842d4855114ed12461c18e4c8207195c081405b86f6016a22ec6a90989024e1b9809288af198470a40c98cce3862045c0c901150f9e1e983e681e711f407940598b0e0162214c07b14e11016348868f05f10766333881e832707640c94403a6c6054426984e087eb46bc7858a58822b208c09a830302290f362f980971cd50d9600a809b0096459217cc2c7058a0be41504115848604548f9892d048609e401d8075112602dc71443458cae49ec3f843179bc20472171c65709a613443f4834281a3034426d4297a64209ea147c3230cf209ac1b0814b09aa1fa2129c3711202090607784db009a137409083d1080508b69d6852b0a5a2b0a0bcc24900960d1a0b6c6572526040a097c1ab0fd20d1a081c325035622443f840ef86e2195c26984d1018103461ef83cd03563672005c8f90015014e24880d08017099413d827f045a0b5c0388314801305e40018009020617540058053052e4b3490240538006040c2ea800b0012173c5fb82410012040c005800107ae04bc2ea80031001002e004800b04a6002c004812d1625002e0298179020617540058a230a562862005c009020617542e7817900a603bc28483d70cc60a3c34087b50d8e1eb43b69077082a0b8c2958ceb027a002c0868e8502da0b442ab922f173d) (q (ReplayFast.packedGroup 6 0x9fc32b91d881f70cac07d8386877b0044026865726290ed65d785c917490b5616a870508dd0e7e2f583ff073e38c48db439f8bd60ffc0628db311a10ce619c8cca870f09ac8e34379a38e03ec98a4085810a020416143778e1608121b8c09b07b629421aed31723e60d72177c26b25ea149c455425d84ba0bba1acc085100d0d1e012832904c64c521a2c4f711a90d0e889876116250cf600583d722262c4c52892b30e6d0cee3e182718e4a1ce4138431787ae2c4c0df88408623198423442e3831a1fda150c1c902121382147c75921f6202a143c6450d3109c612c8b17267903fe07f832c84970f5c125425b89660f5c2b484db09c615c436f914708d5092e1b986ad2102136a124c53b1541076683b872f03b109060c593768327000c0c9423b861e3f82105c02709ad07fe2728456831b134493d417d8b7629f20b6d16d1c9a125c2a6868d0d220b6c1c280010745050600586f8815f010c05740f9890e03e209ac205023904b632984d509c104868f98e2905420094371411d90ea379c267884509de04da08ac54b206a40b48198ec908461712073c0e7058d03be5d0872881c31a640e781fd0d5d03061db80c0808f12a402387670ae1006e00d825a81a317a40c640c1a1720efa059c0b317be19ac60040b38cda19bc687401b8036145428389b0803726d42878b0a8017006c855800b0646006c13580b3018219dc1ae80ef0a4e006c19180ef0cee09ac1ae91c72316052c09a8dc0816703bc00d80c10cee002c191826b06ba462c315886105c633b43e0828f016620ac42588bd1312082c6e340c1803642ac005917705c603046f9811c8183002c00d8679064609ac8e3931500ae007c0ff401b80164db400d409f87fe18c2023c4a908d9006e704801b013e0344000800b008e1ccc11d817c808f04d40908d81001619ec3738861008e17ac191869101c2090401080c081a321d404fc16d025a0344124800b10c2006c02385eb01de045425c86a9013e05042384115825a0b8c05a811482db006c0b68317067505b600580d1222e006c34a827104761b9c94a85890d220c8c7a08a2081a3002c430801b008e17ac1a480ef0f821ccc09a812d0d2a1a4414380d112d2099c1ac8047033205b43d384b91026083c05a832482db17ac718831124962342068c12d026a0d1a00dc01b0e16092a00dc01b067a08ec09a812d05c603bc12580d10d26482c259816c81a30f5c77180d0867f3a2434c433d80161ccc171824b098a482a125c6e70f91006e00587c104961bdc00d4287864604b43878121067a4c5424f826301c1006e88b8697003506ae13981ab00e9030600580c1081a0a1a0bcc1791ad10cee171920a867317346a74327805622cc07d84fc850f261401541ab8dfa0d72060c67b064603bc01580c104c61a543ae835c81c304d40908286813f027c07081aa84e31a5c1338271064e1cd4200432784e218ba192c54b07890c463f6828285c7000c00542878d221a5c12085890056196426c8ee282db15a425d816c84831a5c1e883c10481064e5fc85cf17ed03e607c8192835738c422e417d899e49ec0d58874828305f4468846d01be0502108c4dd10ea1924950401b9dc60842005c00b0dca002c0a2801a81070c4403a401b81060de4308400d808201d2005c00b07ae0032005c0830d2a1a2c005801a82db082c2b8400b81de020c1bb800b02da0842005c0ef001a020c1bb8339067a05b407781350242002c09a88d484a71c3417b402da11a1372006c02d218e003400dc0ef0706094a006c02d01061a5c07792a9003638440064241902e1d9200dc01b01060cf40778377005a4aa40b681fe82fb0ed422f88e50a82428a0b6c009017602f4143401b81061a5c73e802d255203bc00d816d1b0a0d0a0b6c695025a42f4192401b80120e0c1208875068605f4193815100361fe40b6424187060cec096936302c604ba108c2e309c107fe17184dc82f3311c1458b22805b020c01686971006092411d833d1b3900b6041802d06861a5c401816c82bf084488d402d868a0cfc04180ef07060ddc1bc8697025a04d41079363068e057c30081792586083c0af81990a9609049778467005905e610793630706057c0bc9059264607fa1a3d1a5081a01d41a3846d017221321a3d1a5081a11c21a2c33f01061a5424f80b10f910cfe041869507520cfc0778383025a0d0605a901e867f03bc041869507520cea0bcc42f05ee0c2c06180b9005205e219dc00906720ddc348805f026a04842c388f90b0a42ec05d8286864b10342b842878c260a1a14ac0c3070d0a1e04283831312212c45e89970bfe2642081c5a70b4a3f6a041c0830206215c041426f816e02e430a4087a0a6021c82b842120a9090e141826f04fd020e041812d118906465208a390b9228ca0b1c163203d03f62e48a4081a31f34068408381fa092411d808300021f32041c08301fa06441a0823b00022dac0d541918cae0cec26e402d9f423eec76b8f71005a3cca07ec08325060cfa041c0830b2601a40598191047603f2097c2430c1d020e09780ef0166082c1c1822b010614943eb87cf1bda1f9a129c60d001217dc81142438bb617645184241884e412c76a8423208506461a2833e825f064409741ffa5de3b5c81f841d208904be19f8dbf0cae0c9493d812e8343030c38841918476) (ReplayFast.packedGroup 6 0x1cea044c0ef0112397406f820300162d0c5e281dd01b2274c2a99209012a39bc5df40df8112397406c86ff0112397406c81cb01be11c42358693022b124c2b740df81120f5c1f18de517a6037c5fd40d98966036425c8c0717a60f8c08a40d98972301c2598bd301b217bc08ac5d717f503662598bd30e86022416a8419096610342714089811212cc23380d9243200ea044c08913a60416093872709e607f408481c881130224077c5ef0bd62fec9668c070bae2f4a069c00b168502260ab809d15da022444d80d30076002c32e83c516262d0c5fd8c070032043411a8bc5066e0bb407740d3813a026444d82e3004a041418b914710ea034a082c157029a149206cc4672432274c2338743013a055c378914702e502560ab8bf3021a21d406c8095162601d437880d397a6061c18883e317f6034c06fc89f0bae301a069c15702a6034a06cc15717e6043443a80df038e08040a980d9096620da06fcbc502ae002c5a1810d01be4c740db81050bba05647b341059eaa05747d940df839e07340ee8183274e2efa06cc07502d1034e0e281c303f103364dc828b13c9032e267922310ea136c6a4810d078e002c5c980cd1582037c11780ca819b03640058b93099e136c1e38875021a488c6a4818d0e161c9c0698bf30632002c5c980cd163a467c6aa40cd92a6033206fc18d12a6133c02680d90056002c43a810d033a04dc06f87890d6204145f987ef1171041600590eb1725037e267800b1726136c1e392231a92037c58e82351b3e355206fc4cf009a03640c689530056488c6a4870b15b60ce4183826504f503660058b93099e136c1e38875021a488c6a480cb045e08d458e88750236133c026870b002e0f3403a92231a922b6c183828281a7002c5c984cf09b60f1c43a810d24463524026818d0e16254c33d80d3004a41b4105832709fe09ac24b8d5523a208bc11a8b1d002e0c141e692c481a7002c5c984cf09b60f1c43a810d24463524026818d0e16254c09b80d3163a03360668ada81a708d406540cd860e031c1c040cba3a23552047c72701171924344406d84de084a034c92909d9013e4af81ce806f0bdc18580b90ea900be98f8296802311a40088069002200bc3d9803700da0d0a01bc02f002209ac3d98037108a0f5c160403789ba138c32484d307be0d1c0f9402f802200bc036804f07fa09ac3f78379006d013e0088e17009d00de0368d9d04c600dc26e402f802200bc33c826b0bbe0d1c181827f070e0952034c037222500be017830f009f44340018068805f00bc14040378c920f52017c037005e0044211846f1c664434001854b014a39440c84037805e0d541a782630022013c01b40698c1a152c0528164809f013c0988344809f4304106926d01da013c47a8658809f13642244037805e0e54008803704c6137426983db0f9900de860820d01da1bea017c0a1005e0eb4207835a805f004401b837304ce210c050802f009e06fc09082c2809f43040bb86fa805f00bc41f4037805e0d7c1318457050500be050814f020a05c499d4011811609ac027802f061a01d40088015029e4ce496d402f809e022c017803704d6023c8e382b9257a0cac03487ef026e4a52047c6ad128e19e41a3814f002209547f0404f811600bc3568037009e177c1c983a28117013c017910d006e1ab41bf808b08461f24871847a806f00bc0278209072e4af40178209006e42f403a804109c500de027802f0d5a0e5c1ca826320fe00da027c02f0d5a013c05082fd0ae2023c2b6404f81b200bc23c804f217a01d4008814f1075013e017910d009e022e18787c8809f1ab43ba804f06b609e40a78057804a004412a404f84c600de141825526b208c2017d10d016a00bc1ba8057006e0ef43e4403786fe0dd40ce838b0d560c3c3cf8c2f200e03140278ec900764e947948fcb1bae00dc8aa82cb1fe5013e23990070d5618641c5804f1fe64cc48aa404f81a6013c0ce834900fa065416582f51fae1c7438d8e33229a1ae47b3808b03ae3ca40da8f9680af03648e987c8805f443405a838b069200bc01d8f2906820dfc8c78fb30196015c2cf867904d60d1c7eb80cd05460c0c80382cd04b903361c5834905363fcc10c8dab0e3e033480382771f960aa400181e880af463c3e4830f1bc60e7a017d10d016a00bc3e486ab061e407c1bf8057128e0e7a02bc0b52182083417b80ed022900be33c826b068e03640178ff3056a0a62017c26b1fae3b241c5834907ee36ac8bd871f0d9a037c7d9802f1e9e03ec02b8199026e010c19240df98a6083406f9007019a3ca2116c2f3045a14dc124447d8cf2171a23dc0c509621514864446f8d560c3c1bf84ca80c715fc888826b11fa1264031826b0afe19e488885c308f623f424c8fe1047a0ecc2ca9381108511a60c687210c3a1dfa22ec6750d0a1a4c70d8e7d0d1a15fc1358e4508f60ecc11e445784aa4d648ec442f99ae14dc65b43798cf20de205ec7cb23c902ee96580bd0176153436d44278e521c8c0c78e5505661ef499e41e9963a26e40f48a4c88471a4c34b83a6883b483434f43ff82622d2c27043db81322fb21eac6530cae28821e2c6a9097e24c424d9144878301341a243bf831a1fdc1f2813109c50ef644e8679068e09ac10883bd09b603ec98a802b076636da1c3c26b0cf2004403683df262a))))) (q (q (q (ReplayFast.packedGroup 6 0x67e1598325171a067c0e14325801242ac5c9419f80122e4c4358325033e117459f419f972a0b441598b9100122e4c192890f033e11dc5ac4325971a0acc5c88009172617440be8b6485670acc5c6800905be2e4a159c16505a200245c98ae523722cfc14b8b9482e717a40b941b1899e0f020d7c325046a0bb415981af03620cda0d7c7250e8e06bc7bd4325846a1c540c790dd0e9612f419b404587ae1c2c259825b1cfe48748a3804482cb059461d8009064905960b2800906710c961928c40867305f4620431780064db46204165862e31041a0833918320d2c5dc81650ba630f20b2c00b02ca2d221a5c317000631021a0c34118820c5e19c90ab0dca0c5c61f43418672306428584f0867330ec19c8c410bb2306219ccc3b064b42ac61e86e50b9230fa18bc17d1832174461e431182a63d7a186caf309020c2e61689e5027a2efa17ec22f046a23b469542f5970e2adc7028bea85e715ec67f40d381a62bb2171c52b143d0b762958a2a85a717a41e742a5854a431c16989c2859b012412442c18a5a2a7215ac00b16dd0ab68818b19030a0a0a090ca650241034e0698bfa855706341fd42a98602262a152c009139108061458200841b0dec04e820d08650056014801504a906669cf819885370bac2fa8e4a852f15e42fe817e851f1264247844683af197c0eb427b801604da137c7950ad5099e18c87bb21d503f607e9399146503f62e580fc84bb00240524249826e040426d423d868600ea118c043037e1c6400390cc82cb059488e421d851617e41b485e30d6618e43e5877c84330ab46ff8714841b07341428776841317e41c083e1045e0a1446787c720d61e42100c5770f8e18ec2f141fd83e60b7414741f387022ea41f041e987a608f41f341d98fde0d8a0e4c64d272103460688c4e8347068c08682590e461c9472a87470ac61c1a0d1c09d06f62cb40e681dd126903466bd81d900ca326c19781e905d603448f192e10d621c9414287470392353c0d183e116560bb40a38d7681a307a4175832f00ca326c0fe87070d661ce43a381c91a9e07cc1008b2b258e0bb46b18d7701a20fa2100c3c903d107f611781e9050a0a94595843303e70cbc0d141e9865e019464d838d08221d1c392873904b21c1c0868285045e068c21992c714ee358a0e4c06519361f2c8f28d0f21e643fc56990f11471068e0328c9b174a2b4c0a787cb0392096473787231caa068c99e41c9821a21d4687841d0a7a34ca077c09d01de1d1c392873904b2450499e40ef871e0e340ee82eb0ea20e040c18e48812b1aac69d4065989e07a46bd80ef00ca17c44bd809502e70f3c1f4409581de01942f889750c1a39642d781c880cb358c0328d750aee0254600831f1af617dc334869d0f861e3c3d192bf0a3e34ca032c0ef061201940a38d4e81df34cc0f981d903922cac07787231caa2cac6ba92c9189d03be0778d63012a469c6004095839207a48bb8ba5012a1ab41018d7502e6251c595417382e6313a04ac095039301946a74095821a07a41ba82030392477c3f08ba5189e02745958d7501de02546b141f38a5a2b4a08cd1f306461f84919821d23de0d7498b867b023107a6569852d1a6507660058ba481df07645d280ef000d07666ba8c4f051634cc6bd92c90e7a1acc25287cb07f235dc2fb85e50a36312a0ebc66d0cca302a034c0691185073e00582d0838f12340624037882a00dc961830b20b2009c0a8843a83872e442e48b8a836f17b442e419f96b22e441768ae483330ed45ce419580264dfa0bdc12702f506467e7900b05563cb2016c02d0012338a0b9c28b027f43b412c4107827a36b414986d10a661d24083402da6da04fc0169355017d00b62728c1d215a31a41c18ce517a20c7c0168a03203e0764391874521d60e3c08681dd02f604e46778b8f05263e446648533033e0fcc54d402d827e00b460e41718cd20d2c9749100805b0c6c0b886a52596033c5e880bf1b5a1cc439290eb021a00b20b8ccc902e231a4353831b19ca05cc0588bd102ef370c05f417182e233920b9d2cb199233948868c6902e307c40b4ce6f02ba043443a80be82bb46348f2413f80162db205fc16902e6317c0b88ca9017e04fc44b822f02ba2f1c31a87231caa2be460a8ec31959057605f91b9000632c209fc17318be02fc355813e817f05746598cab195e17ec05f8af9195a15e460a831b0d9d02fe0c8817702ba32ac6598caf0bf605c46548195017e183472c4195994a14ac6534191995e32c40ae85cf195505de548815d195632bc0bb85cf196105de8638176827f05c409f8ca882e705cc65941778a5e329a0b9cc1502ba0f2c0b88ca9063605cc729869d045e1f0c3e587390d6a053c1b4838d15220a1417582a515f217c442e417382ba32ac2fe8cac82e330540b88235261a32b20b8c15d195617246578af902ba32ac6598c1502e2172c65891b90bda0bec5e385f5112a450c11787c30f961ce435a814f23320dec548417182ba32ac62f90ad0b9632c20b4c00b16c10596117852082bb42ac0048cb082b307041be414f8d6a1ac43598510829b14ec4bc412195562b844bc8a8c8213330c0f88c6481e72444270408981122faa077c3dd01e5034e11a80d281bf1ab40ed40898a562fcc296808914dd036611a831b0d81025611a831b0aee060c084836f23c2) (ReplayFast.packedGroup 6 0xb0a002c2750d56004c00d84010c6218dc34783a105ce0394139800524660d4c01e8709018a12642808010807b3f844ac401b80261aac00d83a100020b940f0809e803706140098273000a48cc1ba839509b60d7c6fd84e280271aac1d3840105d203a4173848f00020312002c00509c60014020801301ca2c4c03a4013830a004c132800504ea108c6e8801a8027010c01e8013000a09cc856805316261f22029c6ab0bd6385c0414043807a009401081e8807b00144a793b10037138c0208d9c800b09d4005803d01fe02bc05080050d560e9c34883750412065426c8185129e16c43d3400584ea02bc050896f01fe00f40058273215a014c34a869106ea0dcc104819500860a6426c8185000a253c2d8857112e2006c0328f1080a709d40578423001609cc02982c7013a010a029c00904ae09cc13a800b015e02841d380b30d5a25bc01e90ad00a608240ca804309b200144a78971042a019619280b480a702bc13a800b1b92095c1d3868d01fe043485680891766302c11e81d700a6019448b805e8113095c13a800b015e0e9c356810d215a02240c1826717e5022600580fd215a022207ec10d04ae42b4334823d01fa05c418f8b5081fb14dc5c340b3821a42b40048aed15ce099c59c40af807a043413a800b04e642b40d980e5217a02bc0ff84c90202136409b9103099e13443d98225005609941308223018a0af4147810b0166129c00d40b3857a02cc240819901fa064c18680d10322096418d85a10de907fe88990bc80a74ac40ff8d16803742b400d80530677002459a4225a7620d6473040ff8016089407f4339973209c43984325807a0d0a189ce81258610b2183c0b70172130c189907a806f055c09e83f10a1a00dc7ba93631ea10bee0058b76859b1ab412d42b3868e0952151cb050b9a2c8a0c9c1930baa0a8c23a41938566064c09e8d028567172c2e78193054704f424a40fd81fa28dc517829b8baa034214bd1e302c908f618c86ed21d5010e021823c84db0f8c00e82cd0e41097e124825f13ba05f4055826d13be17444f1800b054a46e44e589e106321a8c05889d7111a05942bc845913b109b612f922113b9097e124825f13c61724136425f8492097c05585cd04db277c95481650a56276212fcd23049300244f24237921e315c1c142178bae02aa104c24909c506de0558217036e17344db41b7842e033c4d886711376199c0a3818105d617d48858e4b135902ae0558a00835b1b940164109882208d408440f78afe0aca055c0ab017f162c08440ab84be01ac13680ab121e114c4ff85c9005902ae503825f0156199485589fe8157097c3ed87df00160a94503806b0aee279c05f8237046606dc01680ab139a03dc4cd852f259627ea07bc00b054a281c03589e7036e00b42fc826d1c960bac10440ab8bf2499418c86690f861f2c392878f0f461ad487585e1076203dc1c781ad015506de05f822f140e279c00582a504da01ac12f91b9060e0bec4e685f50cd2450c3e387c30f960a1439286b5036e43ac1c781ad133502fe1368a0700160a9412f80bf005a46e417d8763139902fe503800b054a01ac2fc89d51ca6199c8fb80be84db01ac00582a5135e08d498689d484bf0024502425184b20a9211fc1f102b907be2c3826c83a716a412840b383de02ca0e1c009175d06ae01f81aa833f4d5412f417b8bd614fa0bbc5eb0a7104e663582ed16090426255806b9836074c0bb8cd702123194197806b02f646e45e68669033e04e435185eb038612e411f413980d646e45e68139198508fe3d3829b0c6d070e2f586a3050e44220cfc06b0d462a5c1be852f0bd60a1c11f417b99b604240d18c64821301ac229810902ef335400181f682132bfc0848bcd19a2335c14b86f2821346e4035c10900d633520b4c4cf0d5a21d42b68de7108e433427e406b80d6000c5e6410980d62f34084910d18c901ae0848c6519ae0d240358cd50d4e05a42998cb7085e14f466189ab017d05a660d8169152e335c88087c30e7246f40c58cb682d30424632800716ce335c1ba81691986080c60d833b220105a61a4810918ca001c5b38cd722021f0c3928bbb021a0d240358cd5021231940038b670632335c945887502ee27f209cc00b16ce0c6466b8169017e23fc29d8dc3027247744fe81dd02f505a643a90f1021a2ccc4fe4109833e306c5e681f703860a8c6618109064a02fa084ccc30716335c87e90f116ce27f40848168864b263404789fc8547306c0fb81c3179a0c7c66b86a5019e02fc2dc810713f9070e54b81c3199e19c4297823fa0e6330a0e9c00b16cd067e1d58003033d070e66b802d12321f2c005814f16cd067e9658cd483070c940e18b9103062e340cf85f30fea2e2c2eb8b6514ae02749d541c3838600245c941c383060b7c5c641838306000c5c9819f23722e440e185d107b22d920c1cb95167e2d640cf81650546450c3e1873920d20a140c18b930b9e172c5c881d31715060e59f91430f861ce483482851506167c0cf8183067208fc0e982471722090c2e8807316c9060e8a187c50da21f0c39c91bd030619b40cf82a51b5a4ab45b981dd07ea005c3a843398dca070a151c16515062d6459f8b950cda067c43388690bf6180c30285a702e20a8c8ac867f0da207543a4882707190c9600490ad17250ace33887010b31)) (q (ReplayFast.packedGroup 6 0x12c45080530bd622da029c6a50ba2014a023c6a50b72011a029c3a90ee5011e023804d8d4a21d43a18159038a06ec2b8845f0851011e023804b009a229428688a0809b012c95488a1114a01ec03c877304a60fc479a81bd1f49012e3dc8049821a220a023c07900fa1f643e887d510f61cf40c788590f0a1fac44687f2806742b40194041a2a244c201ad16710dd00ce01988290a5a24e2019c98700162214019896b0ed21e5c359887b117500ce2448849130e00cc03c807d0016221401a8713055e00fe17582b8806b00cc01a896b111a263c03f807d090a17944ca403580f201f43214033806642b42958938806742b44a840218bde2082007c30f0d5613d2002c15708a600cc0208049000a008400793a304aa08ea002c157006601040248453000a08ec01f80350c12182c0234049877206148fd4047807e09ac33c801504aa0acc3f7858703b2471c062913d0246196201ad11100b20952002c03300820c3c3558157000a18bc3188843006a1dec221928e800b00cc18780410d56055c30580350c6e03a40028e1725790016020815700090106019830f0d560a042ef8269274600d456b86370e2e38cc0f08524806b0e24421403388a60c3c019828303d60a041318035001e25649b28254806b0c3c019828103d60bfc020835306aa055c01a81870506114c3558011008e4d943178631002a108c07681c70e9a140a023c03303d60c3c17f86ab0c2e123c27a4041861e474c05080010802223c17440358d560c1c0f582ff08a60c3c01a8ad712b2132a01ac28104c60bfc14185e904aa4d6400780c502160d4429140339c2e42b41878157005e00cc6d180b7017203a483d403382ae00ec2298023215a0c3c35582ad00120a8c40781790b9a307c1458ce0805f00240684023874a00ba00fc5eb23cd005e911801f0be621d43a184cf002e118c22f92af21a209ba00bc0130e1621d400b8023031a02041c181f70a8e025c3a18467092217cc3e4803300ba4cdc80f8ec108724072019c6771bce21d426792e7115a0c1402440238e86119c43a870b099e15ac118815b09f9005e00984910be6005c23685610be611b443a87430026133c74e896d20da1a3411585f30e16133c15587c90cee42e4029401f8026005c2488f088037005c00f8399002e1c2c878801f099e0ffc020801300460e0c760901f003610f4055401b8706407c760816302d606cc00d4023831a004c01984cf006a047c011894505ad008e453801f0026008c0d98ae88047133c26d870b0046425427d880a8047008c00f80930e1642d4853880a8047133c00b870b21e2007c1ff8041006a04cc0868023002602547848009008e0e0c80f843d1d8101260098017099e19dc02f832d043e137a023c0ab18d6332c5e98b3316dd010685e807501ba072a01ad0f10e16004c2678dc50c8a2574726913f032e4cdc27e816d0e123caa011c0230d1a02c2011c74321e221d400984cf0ce625741d9811f215a43f400b801f07fe00f4352813b008225144be401f90ea047c898401b87063ec2009c70b009600d402680490036008c009801f012a1f2200fc68d128e4e940c340138046006c0258035009a004c33d84cf003e388c85c80c107861d4a011c01b001604d200fc1ab030d006e01a82450026008c023801f10ea006c3a140478046005c83f85f30026012c6e08dd1010a18a440188750ace372413d40238046193433d8e4d248e365a011c4cf080e102426d80010016393486880230a9a133c01a91db0cf6137411c83268047133c01a91db0d1a1a3c0258875008e008c16d82e107c1012e009801727161eac24b870b040a101c025868f0d1a05b42a690a3010a019c023404ba716133c2db861e806b012c9c58149002619ec267870b0be61d0c26e837707ca0f44032803506c1012e38588750be6379c025801700861d0c032c017058a004c33d84cf09fe38741d98533092e4c4400d868d02da39346cd82bf05c2011c2a6401b899e388c29889110035012e00b82c5002619ec267814b0e86012c0218187076e00ac11484330016008a029c229057501361ec8de70026133c0e489671c46160400b85f1048e0b1410580e2809342b4009867b099e01240a480b101760d8434691290591012643a84cf009a1d0c0058023009202745978de48093004c33d8743076e388c43a84cf009a005c0058023023e42b406780b10082413434982210452089c0ec91c1057d008e00d813680270c8c194832b0092004c2f98ee300460c04567802b026e0eec3a94013a7160124009832b06520c8c0118acf026e014c574404980920ca4195806501022d32032c04900260cac191806510ea38ac09b845509460bbc09a406586520c8c1958017099e1c2c2f982ab0b520be4401836701090126194802280270ca40098023802e133c2f9809b1122012417c40138ca2005c83f832b06520c8c00988750ace15943d582d9026d004e349801700261fbc042839d00c9004e194832300460aa494a86930ca2004c1cd8329004606c4355832b0cf6005c26781bf05863904061911b05b1004e194802305921a4c00b820f252a06fc109895f016e004a032d12b1181014e1959130808700ec0738074808300ac826813680370f5c00d403d802e41fa00dc01b001603ec08e4027825e02aa00dc025003e009c48a40139c52) (q (ReplayFast.packedGroup 6 0x1ab403d8ce119ce01f44a38b0480fb0c6c10e802c80f732fc9938c1f00162dbc03d8b05197e01f463581a3058101f603d8b050612051a03dc07b0d5632fc295852d19960dac54e407b80162dbc60f8cbf18d602fc0358ce7046a39ec20891e305d61c8c295851d20ee332c35086a9003f17d400f406781ae019a03cc0690042040c2d54077852e060a010c02100ee000c0684077a6da00866888bdb00fa31d40058b77004201dc67c800901a21a9461481a3154e053c3e591010a6615b40ee8e6f034e0a9a03bcbdb00162ddc03b91010f0e050a03bc07d18ea00843e187cb0e4a1ad455e84cc80430bec03c8d03161a08d403e8c7500ee344403c8d03005e002c5bb8b0d046a46e45ed8d0b0aee01f463a91a70e4a1d1c391907724fe116c1c78557004101e6017807f141e2c3403d800b00f22dda03dc00b16ee01f463a888d237233e403d8bda80ff01fc863802e80ff130466c8aa680fb42b4017402192123444880838f2286121c1c680d703aa0b3c010407b863201ec1988333234e08bc0868a771a0501ee0f886c480f301e48568c7480f301dc11782350e42340a03bcd0d05da104461440758306355458e821902c9008601080a880cf00848b740658042036a02ec0210815012e025870680b32bd49348b1080a30c648cf404d9a720a2c1b781a90561010e0048d41008633040268d3f02fa34b485585c91a6901360048d410086348c6604043801235043728d3f0ba242ac69a403d8a5a2b62014cadd15b217e4570402780a20076013803d13e628f400582a5003a13ac4dc8029006628ca014c03d13e6009c00e83750d5a076c32686e0803b09244d38027147a002c152802913720334522801d0e521c8c0c784a51caa493c1b780d10352148442c8a32803b00740058250805317cc01e89f306e600744d380270d5a092c83f9167143e062c6dc81f506ca010a00ec9a7004e00f44f986ad147a002c152810d003a2c4c519825f049e26e41b985f3210241fc4488a1f00860902013c24900160a9418d803d13e61ab40138373210201340868a3d005228cc11788f2809b092401e89f30d5a009c1b9800b054a08bc51e802914660cd439484a121024a8a013c03d13e6009c3c18a40804f00a430c8027007a0b344f94033849e097a014c033009a1c8c72a82490052002c152831b147a38044dc404d845e002c02682a4806708bc00582a521ce00f44f9803300a70dcc0e480de806709244dc8791147a223452088b5006501461718a2a809b478c12f40478bda39c440580510c5900f601e85b506f6002c152804181de097a01ec03d1482287c0208a33111a0b72020c9b900160a9411a8a3d261a097a01ec03d0c32287c295852d1456269c9668026807b287c29681ed134d00d6086820c806748840684029821a074a010c00900520084019852d119100a6014803d00420164297883c80530084020807900fa016401487850e2641dc29790ab0ee624644ab40298082016402986e512990086014804d005200cc404803d0ff6010403c807d00421a8c41287850e2639540234021805200cc197803d006a008423f403d805200f449f852d105900f6029803d00b214b44904059808200a4019807b25960e0c8b38f90807b00a40298815007a181c02c403d80821a940148811006a01ec03f8b01007a203202cc73f008d014e014852f0a562042026c00b0ffd011e014807b00fa0db44024041927200a42968828805300a445d80330052235c00588850082212403d807d10f61ee48588739021a08bc3a38390808300a401988d700f601fc03c807d0016221445d887b21621cf41178235031e12944b58785131e3d142f38986805300cc023802900fe01f47f8879d203500a67de802900fa01047fa4029809a014c0148065107900a6029802902ca14dc454402980521dcc026807b00f201f41b6873d031e129402c805d12921da415891a312850166029807b00fa0db439c87470a6e155c1c788c880a701ec03e895711ba22fc1b687390e8e480a014c0290082014c02c807900fa3c5202cc1b910e9014e2cf80410052013403c807d26d201640298067123601d44cc84e71e3901d603e81b500ea44b42ab8fae80eb01f47d5855b1ff5019e03d807d0a7619946fb88a480b30104014859f26d2016403c807d133216b4789913b1e2d0106020802880b306f40dc81b508c60a82014c04d00b20a7414f80c30052428a032c5371071017603d807900fa019202cc07b00fa3e2c02c805c80cb23340b2883d129a0db43c0878480bb01f403d8f8d00ba255c4a485f90bfa3e144a687730d4608da02ec07b00fa37a423085551f0d016603d807d1f1637a402684611f0e17d403d807d00a615647c4405380f601e403e88cd12ae059441e8df706da199439e8773031e0b7c3c2894c809b01fc0268079013a01f478d879d1e5d013602c80c3070a014c026405980b201dc18283e0809b01348e083e0809b027402640598f3a014e020809d00f601e4781404d80f201f478b404b8d6602f2023c6a5008e4cc403f807900fa21bc04e8da7008236c2023c6a500fe01e403e804710de36446d38e3722fe118408a40478066002c02386a504b5011e352807900fa011c42a85291062453c429804b10fe1e1438a85b9009a1b44152885f17324b2c428404b80ee0492023c047229e) (ReplayFast.packedGroup 6 0x2eac6074033801600cc024805880cb05f400f405989562dfa024c00b0091013e0e58fe905850126019804900a62cf2024c0490082010c019800b170a2b8c1688b47063e0872024c041006600740058b85013a17cc04a40418dca007a019c033006f007c047801c806701640208049006600dc0f88043003e0c643348b33009e19fc6e1810d045e095c43a8ceb02fa03da02cc0410092488402c4041806600dc0f88041046a013c98d807700a62fa47bd85d70e8e00b439284ad066d01260208033009200dc0f88235263601940278c3500ef007c8dc8bb680cb00cc01b81f10082012411a804f003e18649b68064809300cc01b804300920c645998dc300ed01260298082806f00dc0298083006e010c019801f063201243528089020e43ac03bc10d10ea0212024c4ab1a3100de01b801f0d4a010411a804300ee01248dc801f05be44245f386490aea137426d810d078e383419b40498086010400f86a500ee0124954806480ef02248d340658b16035201bc041046a00dc68f884f05da2f8c2088316806f01040198043046a0cbc00f801d033a059403b831b0e4641dc3978e55237200dc5f1405980a62f92020c059003a006c020404f86324c4a020c01f26da0104027891f19d2010c0198be3063204f46d682930e621b2436881530a861c943e5874921d6450c1c6838f021a01940ee816709c607e40c28f76809f010c020838b003a01641bd803303e2014c11f8bd706322ccc989810d045e02740278380811b144c01640598082010c1c5801f1622016404b808d23ba4db4575409780820e2c02c8875021a39bc5774041808601040248aeb0632007c35280330162041c58440418092007c352801d071612449984033808226cc50d803309562862020c01d06f6010204ac5d7275600b203fc5d1005901f60f6801c80a74db400f4049a596007a01ac7390e4a478c12c822f0069007e004801e806f19a4880807d237a1a7407c834c803f24ec00e80371a7a007c0b98d2a803f30dc00e8049003e3212024cc3700922fac18f80371a7a17ac00e86ab210a34e42bb804d162a3b0c0bf873b0bea0a34003927d170d013618481f3211d012601b8d3d0bd6007402483750d561a640268b15013a0c248ba8774809b007402480371a7a0dd469c86ab0bd61a6461b828b049e2e1c08c8e2e809330dc642801d003f012458a81a3003d012600f8c37046a4c3469c4037806e34ac1f1801d006e34ac49d812d006e362469540378086175c005802d170e00dc58a82fd186e34e44958e0e806f002c5c3801d06f602742f98037058610cc1758303045e32142088c36806f175c016807f0c3224ec00e81fd23e61704868880b087e1d4a00fc00b170d007601b8009009234f455b804d003e0074029806f1a5606bc58a833d00f7175c01640498086007c02992cb006e01245f48a69009a42ac5f3807b176d012602986a5009a007c021804901131c8c39290770e8e02248804049809243aa026c00b00a600248638b86806f002402986e5127604a200fc04d00a600248638c84803b00dc00f8a1900a6002400e86a5211a1dfa00fc053001200dc00e86a5009a27ac00582a5008602544e78097143a026c11a8703112a0bac00f409b806e025c50e800900a600744d981e3036d025e005803700a6024c10b4095806e002402992cb003900de029800b02ae00dc0168093808a0dc41a1408389562f9201bc083006e013404a8c8503ce024c0888e6f186d025604180930222145c2ec809503ce1e3204ac053009a31fc44685db1905024e0058083009a2d5c0298553006e2e1c1d785170f161a02041c03700122ada01bc037010612ac5584083806e020c2e68ab281074aa40294037806e014c04192a9259648545f385d10b9a2fa44468be4806f014c0418111009a4aa464080cf26da31bc01b8bc28107002c0298083111a0b7c5bf85cd1701020e0058b850016014c35286830ce217445c040538c221b94029804d0a5e002455b808307064d54116854b2041020e029852f00124db455b40538016060c026816518fa2abc68f805317c6000c9b68d2080a7010c0a787cb24ca3472026d0ad009a000c049404d801601341b9920b00a60c246d78005004d014e905804d08aa34f490586ad009a0dcc00580930be6014c69586990c9a1724009898b04964b6c068404d810634f458a8ab700162e1c61b920b111a34ac11a91e30e521c8c0c78e550099020e9058045005a186449d80930106018c04b4083810600b2049d0ad0012482c04a8093008a00b204ad0ad0012024c016833d2415024e0498009215a025404bc5d71a5502560498009215a002c037802705ea1c8c83b922101a224640214093a15a024c0048d3c812700243c190ad241502162558cea808b011458940838ba2176c0684081885600b203fc5c9053501ae62e8c590bf23152016c00b005a42b4035407d8cce1e92035c07f00d6319c0418081005a01f4352806b010a192432d867509ba2f3c08690eb0e461c9483b87470d3e022674b838e810b01f4839802c810700b403e92a900d63372040c02d00d62da4954807d80fa01fe855802c80fb01ac662806b0a5632e2035c4ab00d600b42e481ac80f724640a787ca805b002415a8c1f11de2a7403d807d18d600b40d18b050272042203ec8fb034a001c5b78c1f0406)))) (q (q (ReplayFast.packedGroup 6 0x1f92009c00910ea0434003803b0026000c00c90f1004e133c02f8059046a46848e8863f0e5601d4031873b0d8e05bc964816503e2033202fc01f0305016605280a10522022a00cc01d10ea001c08f80190a56032a00cc3750e86080c00c84672262072a020c089001603140d181c280631ecc003402387c6002402080030062002c0e18009078e008c06f800901b6002401bc31b0d8200ea011c467006e008c72e80068047008c0c2805904ca08e413f405988ce1194018800b0012070c1e38089063600ec360822f05f20dec00340378062000c1f18009003e0372018c00707ca0004011803104ca0f443fb403180b2008c01886490ca6133c94f4031800212ac02c805f09160ecc9ba90bf003643c422f8467030a113c01b803104f9017e02c80230b82123c30586250c46475c34c80231b6e000448b82110e4e23f402f811f0382009c0c281510a4901660118001088a0f7c21f8007068a09942e086270501008e01180030175008e37290ad017a000c1f18023069201fc84980bf26aa4c8c1ab80690042016468240bf9b1a0a54263402380fe1b949b683e317f2008c03f936d0dca2ffa03fc0bd000601fc03d83e3003e350a05ec003218e02ee1f180b7805e0164004402d87da00b2058c3ef005902be20b802c815b108401640ab883e00b2054c4370059027e212802c80ef106c0164075886a00b2031c4310059011e286802c80870fc4016403da6da067a00bc0170386007c0c186a9000e12e40234033802e070a014c003005a07b401e40078066005c05f80070c221e0c0a382eb01c5005e2558042800f184400e852d00ea488c0048743078e01dc01d8007002e02f406c820100c600a46c0817a800f1844047801d0a5a01dc01d8003244600243a183c710ea043433b800702d2018c18d919f017a02b400280290c65023e001802d005e12ac2e68008810f14ac052405b888e021c016404d862600b2008c00b0021008e2e68022800b016c003804d08aa0014013404d809a184202dc6ab06120bc2027c4ab007600242f6805b009e01be00f8164809f027400d837b034601f40c180cf029a05748f282eb03ba1f0c39c804e80b7013400d8577012e02dc06380cd00560c6c29d866723ca012c36a87c5050a13242c891e08087000c016803d8bae002201dc03b007a02c40478033008602ea01dc03b00b602ec00181ed0641016e005819d007602bc04f803d01620b440d7800900de09b201dc05b003a14ac0558207000602a42f586a902ee389c01d82891ee502a6001802d040e009c28681771c4e02a40df88748087068c0e740098012010a035c00900d503a600493088053002401440278012009a069c00901a5039e004830a81c7002409040cb8012032a070c0092605037e004851881bb002456d40db8012110206ac00911b103460048c2c819f00245bd40cd8012304a063c009191903160048ca08183002456040bf80122b7205ec009149902ee0048ad8816f00245af40b580122d42059c009168502c60048c9c815f00246be40ab80123552054c0091a25029e0048bc4814b002458e40a180122bda04fc0091661026e0048b38813300246ac40978012328a04ac00918b9024e0048d5c811f002462a408b80122bca044c00918b102160048bbe8107002445e407d80122eca03bc00914f501d60048ae080e30024587406580122b9a031c00914c100fe0048aaa807b002400e803d0012007401f824d243500fe00e8009007a002401f820300c900fe00480650012002c1688b3100c6010c11a8c5523c600fc21340638012315400582d100b601c41018063180a35fc1ba82710f86222c8804063801201c44468d7d00b6080c1ba8c5500160b446bf898904e21f0c48c806280e30024032c01f1aa9018e03180d080b700240198ad880b31734016405381e61962022cb2d03f60dec04e81cd0be6016c07086eb0809010e90880430a0a1ecc64a4043808600741c58d71188e0c6c0298d070b3a199c34f87c30e7201141b44053988e14140d18875021a05e409f40498e5a36b2022c179192a14b456581a30087002c5ce402b808631dc2558c730056000c01685cd05be0082021c4ab18e60106001807a8057002463c4023805a000e001808b22250046295818280070024001920b00060cf40224003a59a00241eb870b0006097490c8403003a00442a58f688023009c29582f28007000c1eb80431dc600440399219162604ac08d819b09b6063402091650fde098c329921d056e031c13c401180160044049936d241500469b683d70e16010c77192cd002200ac25a8e7105a6002c0c4854b014a434422580231fea40a40bc858f1f9a09dc00a8f228023002c008854b014a395a015c3d709c64b349b686af0e16152c05280430092014c04c83d71dc6047c0e2802b050e0d1a029c04326da0ff494a860d0bee071419f4049a756010e2f9936d0d26096c00485ef242200249b6801d001617cc349825b0bd61a3c1eb870b014e14ac9058b1d0306254c90c8235002201d41768c8c80830f5c03884b708a100de8ed8140806714b400e401f8a56007603e801f006600740208c82803b007c0198c7f003a01ea00fd0ad003d007600f936d003e00dc856803300ca31fc8e28c83003a077c2e48c80806f007c863801f215a014c021803318de31f45e1803713d6) (ReplayFast.packedGroup 5 0x1ec43e34011803a0044002c00500260cbc01d8017009e007a00bc00900de007412780868027004c00c80170036026a00bc0190026005c000801b00e200c4175814700520cea00dc009046a008a00cc1450006036c00440138006004c00480010be6027422682d5004e006406880470036000c06d401b9ce63ed200cc1a3002f000c0098005000200ac04b80cd002e006c2268035004e1dbc0238018803f00a4020401b802e0014066831b012e00040158003002600240508105046a009c19880470e461db400cc0c90039005e002801f018d004e0038017003200b400d80350f8600140ce80010026068c04b91e5018d006e01680070032005c1f580050002000c01a844d03461cc401380d500562e6402180a7003600ba016c037005a0004068802f0006010a01bc007000a000404a8019002e0e0c0428037024e00e4074927f045e011201cc007089a006201bc00101ce0c42016c00701060fac00dc1ef077d0066003801707d600240008019046a006c04a80d10006010c0178037020a00fc0168653232d00b600d80170012006411a8095000203440018043005e0fac31f802d0f8a00e400e403f80020214073875a8073000406882350a7a218c93f85f508fa0212016c009000e006400b82350c7e1f1400d8799012a000c00080d1006e04140138553008600bc0168083033a015432686550c8e23e4029803b01e20f1c36091d1063a044c02e841310c617d40c0806a806f006c0374023a61a00ea00dc0190006005c004823500ee00da00cc005000e005c0ce8009000202840458071013600640528105004e000c018866700aa02c4016801b00461a7a018c979004714f400e401b8f861f2c39287390d6a478c12c8707267a0e3c1198039021e0b2c0e88066803301540ae814d23ca012c11f81e501ae1f0c392873923c6096499e803901ea000c08b80b10d7a267a00bc0190016005c03240198016002402f807d016a00cc01d87b104010016018801d000a14ac04c802900310016047887d001217ac0028ad7007617d400f809304020592002c005003e029200cc52d0181004e01581a3007d003e00580168003133c6c99355001e000491180090036002c05980d310ea043400c400fa6aa00ec00993550036488c004800300f60cec0058065099e21d426d8145021a008c065800f01422ccc00390f1004d004e005935524460024001807b0002133c43a84db021a008c02881c3028a003c065801321e2009c1c1808d203d006e9aa801b000d00668e8803a80274d540034001a446002c9b688750cf6133c003811f0262000c00080130e860f4415587ef04c602dc0a285bf0b86)) (q (ReplayFast.packedGroup 4 0x4c04080ab204a0bdc2a89016801b00140168015005e0034001911a801b00b400a802f0002004c007804d05ee0394006805a801f004c016800100560054017854f004a00cc0a9800500721a4c34a800f0df6202c0199369002209cc13a8b26802b008c3248001005a004c002801500060134393803a802b008c3248090801f003c00980050c19003e00d8033000200b42558013000a002c01a801d01d600dc938854f001e004417b80a300e6005413f400f801600c40078154806b00cc00084ab001600d402b8155001612ac00d80230c9221dc12a821b01220a0201ac01b004619240488282803700b4009803d0066001401a859701ca006a004c009146d0046014807880130044004403d8022418a01dc01102bd00e6008806c806f0044284403580224292002c6e5000900ce9b68004806300440ba402f80224b92016d0c7000900ae3458004805300441c140278022321a012c011041d008e3448004803f0044645401d8022068200dc0110425006600286e526aa004400290ab00e643a437d9369018602e42cb803d10160c5200bc00526da00440304013a1560012008d0ad0009003e0128057048500266bc8c99047e0082003cf6b207213a481b40058956001c0048005001d002601d8011000a0024000800b00fa033c07080330cce) (q (ReplayFast.packedGroup 3 0x1c004800b004e172400f400b8066003c24e801900160014255802d000e0024008818300561a540068bef19ee351c18c86210091003600285c917e2002c0c180050956004400692150b9233f455f833902c9004651185c914510026019849d00120034014855c801300cc24e800f0032054c0028013005a00442b9800d203e3ec42af8f5f2046058430d8a28800f003c002802d0066127400c80130012054c00385730022186c8114007800a004c007802d0066127400c80090042186c3068006801300246a64011a1ea2eb2007c0a90026003c96180ad2059003e0198013001e409c057902d05ee154480f400f8066) (ReplayFast.packedGroup 0 0xc01980290002001400b801320b2406404f901e800b00042558005005a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32291 : (runProg 6 (evenMask 217) (s32291,get4 s32291 0) p32291).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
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
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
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
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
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
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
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
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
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
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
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
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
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
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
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
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h46 h52 h64 h79 h84 h92 h93 h102 h106 h108 h109 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s32291 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4060,Z7672,(R u1 Z6 1)⟩,⟨Z799,(R Z4845 u117 117),Z799,Z799⟩,⟨Z1797,Z5501,Z1797,Z1797⟩,⟨Z2840,(R Z6316 u31 31),Z2840,Z2840⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4304,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),Z4982,(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨(R u7 Z1993 7),(R Z5627 u109 109),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6676 u108 108),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4592 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1217,Z5253,Z1217,Z1217⟩,⟨(R Z2240 u108 108),(R Z5801 u127 127),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3471,(R (R Z6922 u28 28) u92 92),Z3471,Z3471⟩⟩,⟨⟨(R (R Z598 u92 92) u108 108),(R Z4708 u127 127),(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,⟨(R (R Z1600 u79 79) u93 93),(R Z5392 u109 109),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R u121 Z2541 121),(R Z5872 u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3763,(R Z7323 u31 31),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4107 u117 117),(R (R (R Z7738 u28 28) u31 31) u92 92),(R u65 Z29 65)⟩,⟨(R u65 Z847 65),(R (R Z4882 u109 109) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u52 Z1824 52),(R (R Z5531 u93 93) u127 127),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u52 Z2897 52),(R Z6416 u31 31),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4375 u93 93),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5021 u109 109),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z2053 u38 38),Z5650,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R (R (R Z3235 u31 31) u61 61) u64 64),(R Z6770 u31 31),(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R (R Z3235 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4623 u109 109),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u57 Z1254 57),Z5300,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u46 Z2304 46),(R Z5821 u109 109),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3550,(R Z6983 u31 31),Z3550,Z3550⟩⟩,⟨⟨Z654,Z4744,Z654,Z654⟩,⟨(R Z1654 u92 92),(R Z5408 u117 117),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u52 Z2614 52),Z6044,(R u52 Z2614 52),(R u52 Z2614 52)⟩,⟨Z3833,(R Z7367 u31 31),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4232,(R Z7777 u31 31),(R u65 Z65 65)⟩,⟨Z899,Z4901,Z899,Z899⟩,⟨Z1848,(R Z5570 u93 93),Z1848,Z1848⟩,⟨(R u57 Z2947 57),(R Z6500 u31 31),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4420 u93 93) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1125,Z5040,Z1125,Z1125⟩,⟨Z2074,(R (R Z5686 u109 109) u127 127),Z2074,Z2074⟩,⟨Z3327,(R (R (R Z6839 u28 28) u31 31) u92 92),Z3327,Z3327⟩⟩,⟨⟨Z515,(R (R Z4648 u109 109) u127 127),Z515,Z515⟩,⟨(R (R Z1337 u92 92) u122 122),Z5324,(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨Z2418,(R (R Z5837 u109 109) u127 127),Z2418,Z2418⟩,⟨Z3596,Z7070,Z3596,Z3596⟩⟩,⟨⟨Z690,(R Z4791 u109 109),Z690,Z690⟩,⟨(R u65 Z1703 65),Z5431,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2662 u116 116),(R Z6136 u31 31),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3881,(R Z7503 u31 31),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4280,(R Z7845 u108 108),(R Z162 u20 20)⟩,⟨(R u84 Z944 84),Z4950,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u102 Z1954 102),(R Z5590 u109 109),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u57 Z3021 57),(R Z6584 u31 31),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4478,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1169 71),(R Z5056 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z5703 u117 117),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3385,Z6864,Z3385,Z3385⟩⟩,⟨⟨Z553,Z4681,Z553,Z553⟩,⟨(R Z1391 u92 92),Z5354,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2488,Z5854,Z2488,Z2488⟩,⟨Z3668,(R (R Z7249 u28 28) u92 92),Z3668,Z3668⟩⟩,⟨⟨Z762,(R (R Z4822 u93 93) u117 117),Z762,Z762⟩,⟨Z1754,(R Z5480 u127 127),Z1754,Z1754⟩,⟨(R (R Z2740 u54 54) u61 61),Z6236,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z4004,Z7612,Z4004,Z4004⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4071,(R (R Z7694 u28 28) u92 92),(R u1 Z17 1)⟩,⟨Z804,(R Z4868 u109 109),Z804,Z804⟩,⟨Z1808,(R Z5507 u127 127),Z1808,Z1808⟩,⟨Z2857,(R Z6336 u108 108),Z2857,Z2857⟩⟩,⟨⟨Z247,(R Z4312 u127 127),Z247,Z247⟩,⟨Z1027,Z4986,Z1027,Z1027⟩,⟨(R u71 Z2007 71),Z5633,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R (R Z3121 u92 92) u108 108) u116 116) u122 122),Z6708,(R (R (R (R Z3121 u92 92) u108 108) u116 116) u122 122),(R (R (R (R Z3121 u92 92) u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z431 65),Z4601,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1223,(R Z5277 u109 109),Z1223,Z1223⟩,⟨Z2249,(R Z5806 u127 127),Z2249,Z2249⟩,⟨Z3503,Z6934,Z3503,Z3503⟩⟩,⟨⟨Z606,(R Z4716 u117 117),Z606,Z606⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R Z5396 u109 109) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R Z2556 u117 117),Z5972,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3783,(R Z7339 u108 108),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4115,(R (R Z7745 u28 28) u92 92),(R u65 Z33 65)⟩,⟨(R u65 Z854 65),Z4886,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u52 Z1828 52),(R Z5554 u93 93),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2920,(R Z6436 u108 108),Z2920,Z2920⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z4391 u93 93) u109 109),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1082,Z5026,Z1082,Z1082⟩,⟨(R u102 Z2058 102),Z5674,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u126 Z3304 126),(R Z6809 u31 31),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z480,(R Z4628 u109 109),Z480,Z480⟩,⟨(R u121 Z1276 121),Z5304,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2321 u61 61),(R Z5825 u109 109),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3568,(R (R (R Z6997 u28 28) u92 92) u108 108),Z3568,Z3568⟩⟩,⟨⟨(R u46 Z661 46),(R Z4750 u127 127),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1659,(R Z5412 u117 117),Z1659,Z1659⟩,⟨(R u52 Z2621 52),Z6060,(R u52 Z2621 52),(R u52 Z2621 52)⟩,⟨Z3841,(R (R Z7424 u28 28) u92 92),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4247,(R Z7786 u31 31),(R u65 Z69 65)⟩,⟨(R u84 Z904 84),Z4931,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1866 u108 108),(R (R Z5576 u93 93) u127 127),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u121 Z2956 121),(R Z6520 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4439 u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1129,Z5044,Z1129,Z1129⟩,⟨Z2083,Z5690,Z2083,Z2083⟩,⟨Z3339,(R (R (R Z6844 u28 28) u92 92) u108 108),Z3339,Z3339⟩⟩,⟨⟨Z529,(R Z4659 u117 117),Z529,Z529⟩,⟨Z1341,(R Z5333 u93 93),Z1341,Z1341⟩,⟨(R (R Z2449 u79 79) u109 109),Z5841,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3616,(R (R (R Z7128 u28 28) u31 31) u92 92),Z3616,Z3616⟩⟩,⟨⟨(R Z701 u110 110),Z4797,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5446 u109 109),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u52 Z2667 52),Z6176,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3885,(R Z7518 u108 108),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4287,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z950 84),(R Z4958 u109 109),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R u102 Z1971 102) u110 110),Z5595,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u57 Z3031 57),Z6604,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4486,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1175 71),Z5210,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2196,(R Z5789 u109 109),Z2196,Z2196⟩,⟨Z3412,Z6871,Z3412,Z3412⟩⟩,⟨⟨Z561,Z4686,Z561,Z561⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z5358,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z5858 u117 117),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3691,(R (R Z7254 u28 28) u92 92),Z3691,Z3691⟩⟩,⟨⟨Z771,Z4829,Z771,Z771⟩,⟨(R u106 Z1758 106),(R Z5485 u109 109),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u126 Z2809 126),(R (R Z6256 u28 28) u92 92),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z4026,(R Z7639 u108 108),Z4026,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4091 u109 109),(R Z7723 u108 108),(R u65 Z21 65)⟩,⟨(R Z808 u79 79),Z4873,(R Z808 u79 79),(R Z808 u79 79)⟩,⟨Z1816,(R Z5516 u93 93),Z1816,Z1816⟩,⟨(R Z2874 u117 117),Z6360,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4340 u109 109),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1041,Z4993,Z1041,Z1041⟩,⟨(R u71 Z2016 71),Z5638,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3199 126),Z6752,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z452,Z4610,Z452,Z452⟩,⟨(R u84 Z1227 84),(R Z5285 u109 109),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2259,(R Z5810 u127 127),Z2259,Z2259⟩,⟨Z3522,(R Z6955 u108 108),Z3522,Z3522⟩⟩,⟨⟨Z620,Z4724,Z620,Z620⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5400,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5996 u31 31),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3805,(R (R (R Z7353 u28 28) u31 31) u92 92),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4191,(R (R (R Z7755 u28 28) u92 92) u108 108),(R u1 Z38 1)⟩,⟨Z869,Z4891,Z869,Z869⟩,⟨(R u52 Z1832 52),(R (R Z5560 u93 93) u109 109),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R Z2927 u116 116),(R Z6460 u31 31),(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4403 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5030 u109 109),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2064,Z5678,Z2064,Z2064⟩,⟨Z3317,(R (R Z6819 u28 28) u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u106 Z484 106),(R (R Z4634 u109 109) u117 117),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5308 u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),(R Z5829 u109 109),(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,⟨Z3574,(R (R Z7005 u31 31) u108 108),Z3574,Z3574⟩⟩,⟨⟨(R u46 Z670 46),Z4775,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u1 Z1677 1),(R Z5416 u127 127),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2652,Z6080,Z2652,Z2652⟩,⟨Z3860,(R (R (R Z7444 u28 28) u31 31) u92 92),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4255,(R Z7795 u31 31),(R u7 (R u1 Z99 1) 7)⟩,⟨Z909,Z4939,Z909,Z909⟩,⟨(R (R Z1870 u108 108) u116 116),(R (R Z5580 u93 93) u127 127),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u121 Z2960 121),(R (R Z6548 u28 28) u92 92),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4456 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1141 7),Z5048,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5694 u117 117),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3353,(R Z6850 u31 31),Z3353,Z3353⟩⟩,⟨⟨Z543,Z4667,Z543,Z543⟩,⟨Z1379,(R Z5338 u93 93),Z1379,Z1379⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),(R Z5846 u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,⟨Z3633,(R Z7154 u108 108),Z3633,Z3633⟩⟩,⟨⟨(R u7 Z707 7),Z4810,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u106 (R u102 Z1743 102) 106),Z5451,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨(R u52 Z2672 52),(R (R Z6196 u28 28) u92 92),(R u52 Z2672 52),(R u52 Z2672 52)⟩,⟨Z3983,Z7571,Z3983,Z3983⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4292,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z997 84),(R Z4965 u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R u102 Z1976 102) u110 110),Z5618,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u121 Z3046 121),Z6636,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z387,Z4494,Z387,Z387⟩,⟨(R Z1205 u20 20),(R Z5230 u93 93),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2212,(R Z5793 u109 109),Z2212,Z2212⟩,⟨Z3422,(R (R Z6891 u28 28) u92 92),Z3422,Z3422⟩⟩,⟨⟨Z573,(R Z4696 u117 117),Z573,Z573⟩,⟨(R u126 Z1539 126),(R Z5362 u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2506 u108 108) u110 110),(R Z5862 u127 127),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3722,(R Z7262 u31 31),Z3722,Z3722⟩⟩,⟨⟨Z777,Z4833,Z777,Z777⟩,⟨Z1773,Z5491,Z1773,Z1773⟩,⟨(R u126 Z2816 126),Z6272,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4038,(R (R Z7646 u28 28) u92 92),Z4038,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4099,(R (R (R Z7734 u28 28) u31 31) u92 92),(R u65 Z25 65)⟩,⟨(R u1 Z823 1),(R Z4877 u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1820,(R Z5525 u93 93),Z1820,Z1820⟩,⟨Z2878,Z6392,Z2878,Z2878⟩⟩,⟨⟨(R u102 Z291 102),Z4362,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1070 u93 93),Z4997,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2022 71),Z5644,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R Z6760 u108 108),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨Z469,(R Z4618 u127 127),Z469,Z469⟩,⟨(R u57 Z1239 57),Z5293,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u46 Z2296 46),(R Z5817 u109 109),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3534,Z6975,Z3534,Z3534⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z4735,(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1641,(R Z5404 u117 117),Z1641,Z1641⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z6016 u108 108),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3818,(R (R Z7359 u28 28) u92 92),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4223 u109 109),(R (R Z7767 u28 28) u92 92),(R u1 Z43 1)⟩,⟨(R u84 Z891 84),Z4896,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1836,(R (R (R Z5565 u93 93) u109 109) u127 127),Z1836,Z1836⟩,⟨(R u57 Z2939 57),Z6476,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4412 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1108,(R (R Z5035 u109 109) u127 127),Z1108,Z1108⟩,⟨(R u102 Z2070 102),(R Z5682 u109 109),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z3321,Z6826,Z3321,Z3321⟩⟩,⟨⟨Z493,(R Z4643 u109 109),Z493,Z493⟩,⟨Z1320,(R Z5312 u127 127),Z1320,Z1320⟩,⟨Z2406,(R (R Z5833 u109 109) u117 117),Z2406,Z2406⟩,⟨Z3591,(R (R Z7043 u28 28) u92 92),Z3591,Z3591⟩⟩,⟨⟨Z683,Z4782,Z683,Z683⟩,⟨(R u65 Z1695 65),(R Z5424 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2658,Z6108,Z2658,Z2658⟩,⟨Z3866,(R (R Z7457 u31 31) u108 108),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4267,Z7822,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z938 u20 20),Z4945,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1895 u38 38),(R Z5584 u93 93),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R (R u121 Z2964 121) u122 122),(R (R Z6568 u28 28) u92 92),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u7 Z343 7),Z4464,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1161 71),(R Z5052 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u106 Z2171 106),Z5699,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3375,(R Z6855 u31 31),Z3375,Z3375⟩⟩,⟨⟨Z547,(R Z4672 u127 127),Z547,Z547⟩,⟨Z1387,Z5345,Z1387,Z1387⟩,⟨Z2459,Z5850,Z2459,Z2459⟩,⟨Z3649,Z7204,Z3649,Z3649⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4818 u93 93) u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u102 Z1750 102),Z5474,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u52 Z2680 52),Z6212,(R u52 Z2680 52),(R u52 Z2680 52)⟩,⟨Z3999,(R (R Z7594 u28 28) u92 92),Z3999,Z3999⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4298 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z4976 u93 93),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u7 Z1986 7),Z5623,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3059 121),Z6656,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4506,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1209 84),Z5249,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2236 u108 108),Z5797,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3430,Z6905,Z3430,Z3430⟩⟩,⟨⟨(R Z593 u92 92),Z4703,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u126 Z1545 126),Z5387,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u57 Z2518 57),(R Z5867 u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3752,(R Z7287 u108 108),Z3752,Z3752⟩⟩,⟨⟨Z783,(R Z4841 u109 109),Z783,Z783⟩,⟨Z1791,Z5496,Z1791,Z1791⟩,⟨Z2827,Z6300,Z2827,Z2827⟩,⟨Z4044,(R Z7654 u31 31),Z4044,Z4044⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4064,Z7677,(R u1 Z7 1)⟩,⟨Z800,Z4846,Z800,Z800⟩,⟨Z1799,(R Z5503 u117 117),Z1799,Z1799⟩,⟨Z2842,Z6324,Z2842,Z2842⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4306,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),(R Z4983 u109 109),(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨(R u7 Z1995 7),(R Z5629 u109 109),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),Z6680,(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z424 65),Z4596,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1219 84),Z5255,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2241,Z5802,Z2241,Z2241⟩,⟨Z3498,(R Z6923 u31 31),Z3498,Z3498⟩⟩,⟨⟨Z599,(R Z4709 u117 117),Z599,Z599⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R Z5393 u109 109) u117 117),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R u121 Z2542 121),Z5956,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3776,(R (R Z7333 u28 28) u92 92),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4108 u117 117),(R (R (R Z7740 u28 28) u31 31) u92 92),(R u65 Z30 65)⟩,⟨(R u65 Z849 65),Z4883,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1825,(R (R Z5551 u93 93) u109 109),Z1825,Z1825⟩,⟨Z2907,Z6424,Z2907,Z2907⟩⟩,⟨⟨(R u7 Z304 7),(R Z4376 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1076,Z5022,Z1076,Z1076⟩,⟨(R Z2054 u38 38),(R Z5652 u127 127),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u126 Z3301 126),Z6776,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z477,(R Z4624 u109 109),Z477,Z477⟩,⟨(R u121 Z1265 121),Z5301,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2308,(R (R Z5822 u109 109) u127 127),Z2308,Z2308⟩,⟨Z3563,(R Z6988 u108 108),Z3563,Z3563⟩⟩,⟨⟨(R u46 Z656 46),Z4745,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R Z1655 u92 92),Z5409,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u52 Z2616 52),Z6048,(R u52 Z2616 52),(R u52 Z2616 52)⟩,⟨Z3835,(R Z7369 u31 31),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4236,(R (R Z7778 u31 31) u108 108),(R u65 Z66 65)⟩,⟨(R u84 Z901 84),(R Z4902 u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1851,(R Z5572 u93 93),Z1851,Z1851⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6508,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z332 71),Z4422,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1126,(R Z5041 u127 127),Z1126,Z1126⟩,⟨Z2075,Z5687,Z2075,Z2075⟩,⟨Z3328,(R (R Z6840 u28 28) u92 92),Z3328,Z3328⟩⟩,⟨⟨Z519,Z4651,Z519,Z519⟩,⟨(R (R Z1338 u92 92) u122 122),Z5325,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2420,Z5838,Z2420,Z2420⟩,⟨Z3613,(R (R Z7072 u28 28) u92 92),Z3613,Z3613⟩⟩,⟨⟨Z692,Z4792,Z692,Z692⟩,⟨(R u65 Z1704 65),(R Z5435 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2663 u116 116),Z6148,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3882,(R Z7508 u108 108),Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z163,(R Z4283 u109 109),Z163,Z163⟩,⟨(R u84 Z945 84),(R Z4951 u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u102 Z1957 102),Z5591,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u57 Z3022 57),(R (R Z6588 u31 31) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4480,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1171 71),(R Z5200 u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),Z5705,(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨Z3386,(R Z6865 u108 108),Z3386,Z3386⟩⟩,⟨⟨Z555,Z4682,Z555,Z555⟩,⟨(R Z1392 u92 92),(R Z5355 u109 109),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2489,Z5855,Z2489,Z2489⟩,⟨Z3670,(R (R Z7250 u28 28) u92 92),Z3670,Z3670⟩⟩,⟨⟨Z764,(R Z4823 u93 93),Z764,Z764⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5481 u109 109),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6244,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z4014,Z7622,Z4014,Z4014⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4076,(R (R Z7696 u28 28) u92 92),(R u1 Z18 1)⟩,⟨(R Z805 u79 79),Z4869,(R Z805 u79 79),(R Z805 u79 79)⟩,⟨Z1813,(R Z5508 u127 127),Z1813,Z1813⟩,⟨Z2858,Z6340,Z2858,Z2858⟩⟩,⟨⟨Z268,(R Z4314 u93 93),Z268,Z268⟩,⟨Z1032,Z4988,Z1032,Z1032⟩,⟨(R u71 Z2010 71),Z5635,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R (R Z3123 u92 92) u108 108) u116 116) u122 122),(R Z6722 u31 31),(R (R (R (R Z3123 u92 92) u108 108) u116 116) u122 122),(R (R (R (R Z3123 u92 92) u108 108) u116 116) u122 122)⟩⟩,⟨⟨Z436,Z4602,Z436,Z436⟩,⟨Z1224,Z5278,Z1224,Z1224⟩,⟨Z2250,(R Z5807 u117 117),Z2250,Z2250⟩,⟨Z3505,(R Z6937 u31 31),Z3505,Z3505⟩⟩,⟨⟨Z609,(R (R Z4720 u117 117) u127 127),Z609,Z609⟩,⟨Z1606,Z5397,Z1606,Z1606⟩,⟨Z2560,Z5984,Z2560,Z2560⟩,⟨Z3800,Z7340,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4116,(R (R Z7749 u28 28) u92 92),(R u65 Z34 65)⟩,⟨(R u65 Z856 65),Z4887,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1829,(R Z5556 u93 93),Z1829,Z1829⟩,⟨Z2924,Z6440,Z2924,Z2924⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4392 u93 93) u109 109),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1088,Z5027,Z1088,Z1088⟩,⟨(R u102 Z2059 102),Z5675,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u126 Z3305 126),Z6811,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u106 Z481 106),(R Z4630 u109 109),(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R u121 Z1277 121),Z5305,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5826 u109 109),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3569,(R (R Z6998 u28 28) u92 92),Z3569,Z3569⟩⟩,⟨⟨Z663,(R Z4770 u93 93),Z663,Z663⟩,⟨(R u1 Z1663 1),(R Z5413 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u52 Z2623 52),(R (R Z6064 u28 28) u92 92),(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3854,(R Z7425 u31 31),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4248,(R (R Z7787 u31 31) u108 108),(R u65 Z70 65)⟩,⟨(R u84 Z905 84),Z4932,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1867 u116 116),(R (R Z5577 u93 93) u117 117),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u121 Z2957 121),Z6524,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4440 u109 109),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1132 7),Z5045,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2095 57),Z5691,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3341,(R (R Z6845 u28 28) u92 92),Z3341,Z3341⟩⟩,⟨⟨Z535,(R Z4660 u117 117),Z535,Z535⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5334 u93 93),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),(R Z5842 u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3617,(R (R Z7130 u28 28) u92 92),Z3617,Z3617⟩⟩,⟨⟨(R Z702 u110 110),(R Z4799 u93 93),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R Z1735 u38 38),Z5447,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u52 Z2668 52),Z6184,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3886,(R (R (R Z7527 u28 28) u92 92) u108 108),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4288,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z952 84),Z4960,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R u102 Z1972 102) u110 110),Z5596,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u57 Z3032 57),Z6612,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4487,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1182,(R Z5214 u109 109),Z1182,Z1182⟩,⟨Z2198,(R Z5790 u109 109),Z2198,Z2198⟩,⟨Z3413,(R Z6874 u108 108),Z3413,Z3413⟩⟩,⟨⟨Z564,Z4687,Z564,Z564⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z5359 u117 117),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R (R Z2502 u108 108) u110 110),(R (R Z5859 u117 117) u127 127),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3696,(R (R Z7256 u28 28) u92 92),Z3696,Z3696⟩⟩,⟨⟨Z772,(R Z4830 u109 109),Z772,Z772⟩,⟨Z1765,(R Z5486 u109 109),Z1765,Z1765⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z6260 u31 31),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,⟨Z4027,Z7642,Z4027,Z4027⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4092 u109 109),(R Z7729 u108 108),(R u65 Z22 65)⟩,⟨(R Z809 u79 79),Z4874,(R Z809 u79 79),(R Z809 u79 79)⟩,⟨Z1817,(R Z5519 u93 93),Z1817,Z1817⟩,⟨(R (R Z2875 u117 117) u127 127),(R (R Z6364 u28 28) u92 92),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z287,Z4344,Z287,Z287⟩,⟨Z1044,(R Z4994 u109 109),Z1044,Z1044⟩,⟨(R u71 Z2018 71),Z5640,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3201 126),(R (R Z6754 u28 28) u92 92),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z454,Z4612,Z454,Z454⟩,⟨Z1228,(R Z5287 u109 109),Z1228,Z1228⟩,⟨Z2260,(R Z5812 u117 117),Z2260,Z2260⟩,⟨Z3527,Z6959,Z3527,Z3527⟩⟩,⟨⟨Z621,(R Z4728 u127 127),Z621,Z621⟩,⟨Z1634,Z5401,Z1634,Z1634⟩,⟨Z2596,Z6004,Z2596,Z2596⟩,⟨Z3806,(R (R Z7355 u28 28) u92 92),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4200 u93 93),(R (R (R Z7759 u28 28) u92 92) u108 108),(R u1 Z39 1)⟩,⟨Z873,Z4892,Z873,Z873⟩,⟨Z1833,(R (R Z5561 u93 93) u109 109),Z1833,Z1833⟩,⟨Z2928,Z6464,Z2928,Z2928⟩⟩,⟨⟨(R u71 Z318 71),(R Z4404 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5031 u109 109),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u102 Z2067 102),(R Z5679 u127 127),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z3318,(R Z6820 u31 31),Z3318,Z3318⟩⟩,⟨⟨(R u106 Z485 106),(R (R Z4636 u109 109) u117 117),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5309 u117 117) u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2401,(R Z5830 u109 109),Z2401,Z2401⟩,⟨Z3575,(R Z7006 u31 31),Z3575,Z3575⟩⟩,⟨⟨Z679,(R Z4776 u109 109),Z679,Z679⟩,⟨(R u65 Z1689 65),(R Z5417 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2655,Z6084,Z2655,Z2655⟩,⟨Z3861,(R (R (R Z7449 u28 28) u92 92) u108 108),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4259 u93 93),Z7798,(R u7 (R u1 Z100 1) 7)⟩,⟨Z910,Z4940,Z910,Z910⟩,⟨Z1871,(R (R Z5581 u93 93) u117 117),Z1871,Z1871⟩,⟨(R u121 Z2961 121),(R (R Z6552 u28 28) u92 92),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4460,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1145 7),Z5049,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5695,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3359,(R Z6851 u31 31),Z3359,Z3359⟩⟩,⟨⟨(R Z544 u79 79),Z4668,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1384,Z5340,Z1384,Z1384⟩,⟨Z2454,(R Z5847 u117 117),Z2454,Z2454⟩,⟨Z3642,(R (R Z7178 u28 28) u92 92),Z3642,Z3642⟩⟩,⟨⟨(R u7 Z710 7),Z4811,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u102 Z1744 102),Z5452,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u52 Z2674 52),(R Z6200 u31 31),(R u52 Z2674 52),(R u52 Z2674 52)⟩,⟨Z3990,Z7577,Z3990,Z3990⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4294,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z999 84),(R Z4967 u93 93),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1977,Z5619,Z1977,Z1977⟩,⟨(R u121 Z3047 121),(R Z6640 u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4495,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1206,(R Z5233 u93 93),Z1206,Z1206⟩,⟨Z2213,(R Z5794 u109 109),Z2213,Z2213⟩,⟨Z3425,(R Z6892 u31 31),Z3425,Z3425⟩⟩,⟨⟨Z574,Z4698,Z574,Z574⟩,⟨(R u126 Z1541 126),Z5383,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2507,(R Z5863 u117 117),Z2507,Z2507⟩,⟨Z3735,(R Z7268 u108 108),Z3735,Z3735⟩⟩,⟨⟨Z778,Z4836,Z778,Z778⟩,⟨Z1787,Z5492,Z1787,Z1787⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6276,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,⟨Z4039,(R (R (R Z7648 u28 28) u92 92) u108 108),Z4039,Z4039⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4100,(R (R (R Z7735 u28 28) u31 31) u92 92),(R u65 Z26 65)⟩,⟨(R u65 Z840 65),(R (R Z4879 u109 109) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u52 Z1821 52),(R Z5526 u93 93),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2884 52),Z6404,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u102 Z292 102),Z4364,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1072 u117 117),Z4999,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2023 71),Z5645,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6761,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4619 u127 127),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u57 Z1242 57),Z5295,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u46 Z2297 46),(R Z5818 u109 109),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3545,Z6976,Z3545,Z3545⟩⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),Z4739,(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨Z1646,Z5405,Z1646,Z1646⟩,⟨(R Z2611 u122 122),Z6020,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3821,(R Z7363 u31 31),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4224 u109 109),(R Z7769 u31 31),(R u65 Z62 65)⟩,⟨(R u84 Z892 84),(R Z4897 u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u52 Z1837 52),(R Z5566 u93 93),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u57 Z2941 57),(R Z6480 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4415 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1114,Z5036,Z1114,Z1114⟩,⟨(R u102 Z2071 102),(R (R Z5683 u109 109) u117 117),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z3322,Z6828,Z3322,Z3322⟩⟩,⟨⟨Z496,(R Z4644 u109 109),Z496,Z496⟩,⟨Z1322,Z5315,Z1322,Z1322⟩,⟨Z2407,(R (R (R Z5834 u109 109) u117 117) u127 127),Z2407,Z2407⟩,⟨Z3593,Z7056,Z3593,Z3593⟩⟩,⟨⟨Z684,(R Z4783 u127 127),Z684,Z684⟩,⟨(R u65 Z1698 65),(R Z5425 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2659,Z6112,Z2659,Z2659⟩,⟨Z3868,(R Z7458 u31 31),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4268,(R Z7823 u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z940 u20 20),Z4946,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1897,(R (R Z5585 u93 93) u127 127),Z1897,Z1897⟩,⟨Z3018,(R Z6572 u31 31),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z344 7),(R Z4466 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1163 71),(R (R Z5053 u117 117) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),Z5700,(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨Z3380,Z6858,Z3380,Z3380⟩⟩,⟨⟨Z548,Z4674,Z548,Z548⟩,⟨(R Z1388 u92 92),Z5346,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2461,(R Z5851 u127 127),Z2461,Z2461⟩,⟨Z3651,Z7227,Z3651,Z3651⟩⟩,⟨⟨(R u7 Z723 7),(R Z4819 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u102 Z1751 102),Z5476,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u52 Z2683 52),Z6216,(R u52 Z2683 52),(R u52 Z2683 52)⟩,⟨Z4001,(R Z7598 u31 31),Z4001,Z4001⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4299 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),(R Z4977 u93 93),(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨(R u7 Z1987 7),(R Z5624 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3060 121),(R Z6660 u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4508,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1212,(R Z5250 u109 109),Z1212,Z1212⟩,⟨(R Z2237 u108 108),(R Z5798 u117 117),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3437,Z6906,Z3437,Z3437⟩⟩,⟨⟨(R (R Z595 u92 92) u108 108),Z4704,(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,⟨(R u126 Z1546 126),Z5388,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2524 57),(R Z5868 u127 127),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3753,Z7295,Z3753,Z3753⟩⟩,⟨⟨Z796,Z4842,Z796,Z796⟩,⟨Z1793,Z5497,Z1793,Z1793⟩,⟨Z2830,Z6304,Z2830,Z2830⟩,⟨Z4055,(R (R Z7656 u31 31) u108 108),Z4055,Z4055⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4067 u93 93),(R (R Z7690 u28 28) u92 92),(R u1 Z10 1)⟩,⟨Z802,Z4847,Z802,Z802⟩,⟨Z1803,(R Z5504 u117 117),Z1803,Z1803⟩,⟨Z2843,Z6328,Z2843,Z2843⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4307,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1023,Z4984,Z1023,Z1023⟩,⟨(R u7 Z1996 7),(R Z5630 u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3119 u92 92) u116 116) u122 122),Z6688,(R (R (R Z3119 u92 92) u116 116) u122 122),(R (R (R Z3119 u92 92) u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z428 65),Z4598,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1220 84),Z5256,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2247,Z5804,Z2247,Z2247⟩,⟨Z3500,Z6926,Z3500,Z3500⟩⟩,⟨⟨Z602,(R Z4712 u117 117),Z602,Z602⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z5394 u109 109),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R u121 Z2547 121),Z5964,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3778,(R Z7334 u31 31),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4111,(R (R Z7741 u28 28) u92 92),(R u65 Z31 65)⟩,⟨(R u65 Z851 65),Z4884,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u52 Z1826 52),(R Z5552 u93 93),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2912,Z6428,Z2912,Z2912⟩⟩,⟨⟨(R u7 Z306 7),(R Z4387 u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1077,Z5023,Z1077,Z1077⟩,⟨Z2055,(R Z5672 u109 109),Z2055,Z2055⟩,⟨(R u126 Z3302 126),(R (R Z6783 u28 28) u92 92),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z478,(R Z4625 u109 109),Z478,Z478⟩,⟨(R u121 Z1270 121),(R Z5302 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2310,(R Z5823 u109 109),Z2310,Z2310⟩,⟨Z3564,(R (R (R Z6992 u28 28) u31 31) u92 92),Z3564,Z3564⟩⟩,⟨⟨Z657,Z4748,Z657,Z657⟩,⟨(R Z1657 u92 92),Z5410,(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨(R u52 Z2619 52),Z6052,(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3837,(R Z7379 u108 108),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4240 u117 117),(R Z7779 u31 31),(R u65 Z67 65)⟩,⟨(R u84 Z902 84),(R Z4903 u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1857,(R Z5574 u93 93),Z1857,Z1857⟩,⟨(R u121 Z2954 121),Z6512,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4434,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1127,Z5042,Z1127,Z1127⟩,⟨Z2076,Z5688,Z2076,Z2076⟩,⟨Z3333,(R (R Z6841 u28 28) u92 92),Z3333,Z3333⟩⟩,⟨⟨Z522,Z4652,Z522,Z522⟩,⟨(R Z1339 u122 122),(R Z5328 u93 93),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2423,(R Z5839 u117 117),Z2423,Z2423⟩,⟨Z3614,(R Z7073 u31 31),Z3614,Z3614⟩⟩,⟨⟨Z695,Z4793,Z695,Z695⟩,⟨Z1706,Z5441,Z1706,Z1706⟩,⟨(R Z2664 u116 116),Z6152,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3883,Z7511,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4284 u109 109),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z947 84),(R Z4952 u93 93),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u102 Z1962 102),Z5592,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u57 Z3029 57),(R Z6592 u31 31),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4484 u109 109),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1172 71),Z5201,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2189,(R Z5706 u127 127),Z2189,Z2189⟩,⟨Z3388,Z6868,Z3388,Z3388⟩⟩,⟨⟨Z557,Z4683,Z557,Z557⟩,⟨Z1393,Z5356,Z1393,Z1393⟩,⟨Z2490,(R Z5856 u127 127),Z2490,Z2490⟩,⟨Z3689,(R (R Z7251 u28 28) u92 92),Z3689,Z3689⟩⟩,⟨⟨Z768,(R Z4824 u93 93),Z768,Z768⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z5482 u109 109),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6248,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨(R Z4018 u109 109),(R (R Z7633 u28 28) u92 92),(R Z4018 u109 109),(R Z4018 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4087,(R Z7702 u31 31),(R u65 Z19 65)⟩,⟨(R Z806 u79 79),Z4870,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨Z1814,(R Z5509 u93 93),Z1814,Z1814⟩,⟨(R (R Z2872 u117 117) u127 127),Z6348,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R Z269 u38 38),Z4322,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1034,Z4989,Z1034,Z1034⟩,⟨(R u71 Z2012 71),Z5636,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3195 126),(R (R Z6738 u28 28) u92 92),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z440,Z4603,Z440,Z440⟩,⟨(R u84 Z1225 84),Z5280,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2251,Z5808,Z2251,Z2251⟩,⟨Z3517,(R Z6942 u108 108),Z3517,Z3517⟩⟩,⟨⟨Z615,Z4722,Z615,Z615⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z5398,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u52 Z2564 52),Z5988,(R u52 Z2564 52),(R u52 Z2564 52)⟩,⟨Z3801,Z7342,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4119 u127 127),(R (R (R Z7750 u28 28) u92 92) u108 108),(R u1 Z36 1)⟩,⟨Z859,(R Z4888 u127 127),Z859,Z859⟩,⟨(R u52 Z1830 52),(R Z5557 u93 93),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R Z2925 u116 116),Z6452,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4396 u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5028 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2061,(R Z5676 u117 117),Z2061,Z2061⟩,⟨(R u126 Z3306 126),(R Z6814 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4631 u109 109),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R Z1282 u93 93),(R Z5306 u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R (R Z5827 u109 109) u127 127),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3570,(R (R Z7000 u28 28) u92 92),Z3570,Z3570⟩⟩,⟨⟨(R u46 Z665 46),Z4771,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u1 Z1666 1),(R (R Z5414 u117 117) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2632,(R Z6068 u31 31),Z2632,Z2632⟩,⟨Z3858,Z7427,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4252 u127 127),(R Z7788 u31 31),(R u65 Z71 65)⟩,⟨(R u84 Z906 84),Z4935,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5578 u93 93),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u121 Z2958 121),(R (R (R Z6536 u28 28) u31 31) u92 92),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4443,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1135 7),(R Z5046 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2097 57),(R Z5692 u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3351,(R Z6848 u31 31),Z3351,Z3351⟩⟩,⟨⟨(R Z540 u79 79),Z4663,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5335 u93 93),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),Z5844,(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,⟨Z3619,(R (R Z7131 u28 28) u92 92),Z3619,Z3619⟩⟩,⟨⟨(R Z703 u110 110),Z4801,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u106 Z1740 106),Z5448,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u52 Z2669 52),Z6188,(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3974,(R (R Z7528 u28 28) u92 92),Z3974,Z3974⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4290,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z958,Z4963,Z958,Z958⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z5597 u127 127),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u57 Z3033 57),(R Z6616 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4488,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1197,Z5220,Z1197,Z1197⟩,⟨Z2207,(R Z5791 u109 109),Z2207,Z2207⟩,⟨Z3415,(R Z6878 u108 108),Z3415,Z3415⟩⟩,⟨⟨(R Z569 u28 28),Z4688,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),Z5360,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R (R Z2503 u108 108) u110 110),Z5860,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3716,(R Z7258 u31 31),Z3716,Z3716⟩⟩,⟨⟨Z774,Z4831,Z774,Z774⟩,⟨Z1767,(R (R Z5487 u109 109) u127 127),Z1767,Z1767⟩,⟨(R u126 Z2813 126),Z6264,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z4028,(R (R (R Z7643 u28 28) u31 31) u92 92),Z4028,Z4028⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4095,Z7731,(R u65 Z23 65)⟩,⟨Z811,(R Z4875 u127 127),Z811,Z811⟩,⟨Z1818,(R Z5523 u93 93),Z1818,Z1818⟩,⟨(R Z2876 u127 127),(R Z6368 u31 31),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u102 Z288 102),Z4352,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1046,Z4995,Z1046,Z1046⟩,⟨(R u71 Z2019 71),Z5641,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3203 126),(R Z6755 u31 31),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z461,Z4614,Z461,Z461⟩,⟨Z1232,(R Z5290 u109 109),Z1232,Z1232⟩,⟨Z2261,(R Z5815 u127 127),Z2261,Z2261⟩,⟨Z3530,(R (R Z6972 u28 28) u92 92),Z3530,Z3530⟩⟩,⟨⟨Z623,(R Z4731 u127 127),Z623,Z623⟩,⟨Z1635,(R Z5402 u127 127),Z1635,Z1635⟩,⟨(R (R Z2607 u116 116) u122 122),Z6008,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3808,(R (R Z7356 u28 28) u92 92),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4204,(R (R (R Z7763 u28 28) u92 92) u108 108),(R u1 Z40 1)⟩,⟨Z882,(R Z4893 u127 127),Z882,Z882⟩,⟨(R u52 Z1834 52),(R (R Z5563 u93 93) u109 109),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R Z2929 u116 116),Z6468,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4408 u93 93) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1103,(R Z5033 u109 109),Z1103,Z1103⟩,⟨(R u102 Z2068 102),(R Z5680 u109 109),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨Z3319,Z6822,Z3319,Z3319⟩⟩,⟨⟨(R u106 Z486 106),(R Z4640 u109 109),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5310,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2402,(R (R Z5831 u109 109) u127 127),Z2402,Z2402⟩,⟨Z3579,(R Z7018 u108 108),Z3579,Z3579⟩⟩,⟨⟨Z680,Z4777,Z680,Z680⟩,⟨(R u65 Z1692 65),(R Z5419 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2656,Z6092,Z2656,Z2656⟩,⟨Z3863,(R (R Z7450 u28 28) u92 92),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4263,(R Z7799 u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨Z915,Z4943,Z915,Z915⟩,⟨Z1885,(R (R Z5582 u93 93) u117 117),Z1885,Z1885⟩,⟨(R u121 Z2962 121),(R (R (R Z6556 u28 28) u92 92) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4462,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1148 7),(R Z5050 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2123 121),Z5696,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3372,(R (R Z6852 u31 31) u108 108),Z3372,Z3372⟩⟩,⟨⟨(R Z545 u79 79),(R Z4670 u127 127),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1385,Z5343,Z1385,Z1385⟩,⟨(R u46 Z2456 46),(R Z5848 u117 117),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3644,(R (R Z7192 u28 28) u92 92),Z3644,Z3644⟩⟩,⟨⟨(R u7 Z714 7),(R Z4814 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u106 Z1746 106),(R Z5453 u127 127),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u52 Z2677 52),Z6204,(R u52 Z2677 52),(R u52 Z2677 52)⟩,⟨(R Z3995 u93 93),(R (R (R Z7588 u28 28) u31 31) u92 92),(R Z3995 u93 93),(R Z3995 u93 93)⟩⟩⟩,⟨⟨⟨Z189,Z4295,Z189,Z189⟩,⟨(R u84 Z1002 84),(R (R Z4971 u93 93) u109 109),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1981 7),Z5620,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3048 121),Z6644,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4496,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1207 u20 20),(R Z5239 u109 109),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2230,(R (R Z5795 u109 109) u127 127),Z2230,Z2230⟩,⟨Z3427,(R Z6897 u108 108),Z3427,Z3427⟩⟩,⟨⟨Z577,Z4700,Z577,Z577⟩,⟨(R u126 Z1542 126),Z5384,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2509 57),(R Z5864 u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3739,(R Z7274 u108 108),Z3739,Z3739⟩⟩,⟨⟨Z779,(R Z4837 u127 127),Z779,Z779⟩,⟨Z1788,(R Z5493 u127 127),Z1788,Z1788⟩,⟨Z2825,Z6284,Z2825,Z2825⟩,⟨Z4040,(R (R Z7649 u28 28) u92 92),Z4040,Z4040⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4103,(R (R (R Z7736 u28 28) u31 31) u92 92),(R u65 Z27 65)⟩,⟨(R u65 Z843 65),(R Z4880 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1822,(R Z5529 u93 93),Z1822,Z1822⟩,⟨(R u52 Z2885 52),Z6408,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4368 u127 127),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5000,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2030,(R Z5648 u117 117),Z2030,Z2030⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),Z6766,(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z472,(R Z4620 u127 127),Z472,Z472⟩,⟨(R u57 Z1244 57),Z5296,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u46 Z2299 46),(R (R Z5819 u109 109) u117 117),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3546,(R Z6978 u108 108),Z3546,Z3546⟩⟩,⟨⟨Z652,Z4742,Z652,Z652⟩,⟨Z1652,Z5406,Z1652,Z1652⟩,⟨(R (R Z2612 u116 116) u122 122),Z6032,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3823,(R Z7364 u31 31),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4227,(R Z7771 u31 31),(R u65 Z63 65)⟩,⟨(R u84 Z894 84),(R Z4899 u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u52 Z1838 52),(R Z5567 u93 93),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u57 Z2945 57),Z6484,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4416 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1123,Z5037,Z1123,Z1123⟩,⟨(R u102 Z2072 102),(R Z5684 u109 109),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z3323,(R Z6830 u31 31),Z3323,Z3323⟩⟩,⟨⟨Z503,(R (R Z4646 u109 109) u127 127),Z503,Z503⟩,⟨Z1331,(R Z5319 u109 109),Z1331,Z1331⟩,⟨Z2413,(R Z5835 u109 109),Z2413,Z2413⟩,⟨Z3594,(R Z7059 u31 31),Z3594,Z3594⟩⟩,⟨⟨Z686,Z4787,Z686,Z686⟩,⟨(R u65 Z1700 65),(R Z5428 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2660 u116 116),Z6128,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3875,(R Z7460 u31 31),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4278,(R Z7833 u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z942 u20 20),Z4947,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5586 u93 93) u127 127),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z3019 57),(R Z6576 u31 31),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4467 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1165 71),Z5054,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R Z5701 u127 127),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨Z3382,(R Z6859 u108 108),Z3382,Z3382⟩⟩,⟨⟨Z550,Z4676,Z550,Z550⟩,⟨(R Z1389 u92 92),Z5347,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2463,(R Z5852 u127 127),Z2463,Z2463⟩,⟨Z3663,(R Z7229 u31 31),Z3663,Z3663⟩⟩,⟨⟨Z758,(R Z4820 u93 93),Z758,Z758⟩,⟨(R u106 Z1752 106),Z5478,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u52 (R Z2692 u20 20) 52),(R Z6220 u108 108),(R u52 (R Z2692 u20 20) 52),(R u52 (R Z2692 u20 20) 52)⟩,⟨Z4002,(R Z7602 u31 31),Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4300 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z4978 u93 93) u127 127),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1990 7),(R Z5625 u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3071,Z6664,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z418 65),(R Z4510 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1213 84),Z5251,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2238 u108 108),Z5799,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3443,(R (R Z6907 u28 28) u92 92),Z3443,Z3443⟩⟩,⟨⟨(R (R Z596 u92 92) u108 108),(R Z4706 u127 127),(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨(R Z1547 u93 93),(R Z5390 u109 109),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u57 Z2525 57),(R Z5869 u117 117),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3754,(R Z7298 u31 31),Z3754,Z3754⟩⟩,⟨⟨Z797,Z4843,Z797,Z797⟩,⟨Z1794,(R Z5498 u127 127),Z1794,Z1794⟩,⟨Z2836,Z6308,Z2836,Z2836⟩,⟨Z4056,(R Z7659 u31 31),Z4056,Z4056⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4068 u93 93),(R (R (R Z7693 u28 28) u92 92) u108 108),(R u1 Z16 1)⟩,⟨Z803,(R Z4848 u127 127),Z803,Z803⟩,⟨Z1805,Z5506,Z1805,Z1805⟩,⟨Z2848,Z6332,Z2848,Z2848⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4308,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1025,Z4985,Z1025,Z1025⟩,⟨(R u7 Z1997 7),Z5632,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3120 u92 92) u108 108) u122 122),(R Z6692 u108 108),(R (R (R Z3120 u92 92) u108 108) u122 122),(R (R (R Z3120 u92 92) u108 108) u122 122)⟩⟩,⟨⟨(R u65 Z430 65),Z4600,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1221 84),(R Z5257 u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2248,Z5805,Z2248,Z2248⟩,⟨Z3501,(R Z6928 u108 108),Z3501,Z3501⟩⟩,⟨⟨Z603,(R Z4715 u117 117),Z603,Z603⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5395 u109 109),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u121 Z2548 121),Z5968,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3780,Z7338,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4112,(R (R (R Z7744 u28 28) u92 92) u108 108),(R u65 Z32 65)⟩,⟨(R u65 Z853 65),(R Z4885 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1827,(R Z5553 u93 93),Z1827,Z1827⟩,⟨Z2914,Z6432,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z309 7),(R Z4388 u93 93),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1079,Z5024,Z1079,Z1079⟩,⟨(R u102 Z2057 102),Z5673,(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u126 Z3303 126),Z6806,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u106 Z479 106),(R Z4627 u109 109),(R u106 Z479 106),(R u106 Z479 106)⟩,⟨(R u121 Z1271 121),(R Z5303 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2313,(R (R Z5824 u109 109) u117 117),Z2313,Z2313⟩,⟨Z3566,(R (R Z6994 u28 28) u92 92),Z3566,Z3566⟩⟩,⟨⟨(R u46 Z659 46),Z4749,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R Z1658 u92 92),(R Z5411 u127 127),(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨(R u52 Z2620 52),Z6056,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3840,(R Z7392 u108 108),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4244,(R Z7781 u31 31),(R u65 Z68 65)⟩,⟨(R u84 Z903 84),Z4925,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z5575 u93 93),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u121 Z2955 121),Z6516,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z334,Z4436,Z334,Z334⟩,⟨Z1128,(R Z5043 u117 117),Z1128,Z1128⟩,⟨Z2081,(R Z5689 u117 117),Z2081,Z2081⟩,⟨Z3337,(R (R Z6842 u28 28) u92 92),Z3337,Z3337⟩⟩,⟨⟨Z523,Z4655,Z523,Z523⟩,⟨(R (R Z1340 u92 92) u122 122),(R (R Z5332 u93 93) u109 109),(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨Z2432,Z5840,Z2432,Z2432⟩,⟨Z3615,(R Z7078 u108 108),Z3615,Z3615⟩⟩,⟨⟨(R Z700 u110 110),Z4796,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1712,Z5445,Z1712,Z1712⟩,⟨Z2665,Z6172,Z2665,Z2665⟩,⟨Z3884,(R Z7513 u31 31),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4285,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z948 84),Z4954,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u102 Z1963 102),Z5593,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u57 Z3030 57),(R Z6600 u31 31),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4485,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1174 71),Z5206,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2194,(R Z5707 u127 127),Z2194,Z2194⟩,⟨Z3390,(R Z6870 u108 108),Z3390,Z3390⟩⟩,⟨⟨Z559,Z4684,Z559,Z559⟩,⟨Z1464,Z5357,Z1464,Z1464⟩,⟨Z2500,(R Z5857 u117 117),Z2500,Z2500⟩,⟨Z3690,(R (R (R Z7253 u28 28) u92 92) u108 108),Z3690,Z3690⟩⟩,⟨⟨Z770,Z4826,Z770,Z770⟩,⟨(R u102 Z1757 102),(R Z5483 u109 109),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6252,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R Z4020 u109 109),(R Z7634 u31 31),(R Z4020 u109 109),(R Z4020 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4088,(R Z7719 u108 108),(R u65 Z20 65)⟩,⟨(R Z807 u79 79),Z4871,(R Z807 u79 79),(R Z807 u79 79)⟩,⟨Z1815,(R (R Z5513 u93 93) u109 109),Z1815,Z1815⟩,⟨(R (R Z2873 u117 117) u127 127),Z6352,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R Z270 u38 38),Z4334,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1038,(R Z4990 u127 127),Z1038,Z1038⟩,⟨(R u71 Z2013 71),(R Z5637 u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3197 126),Z6748,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z443,(R Z4608 u117 117),Z443,Z443⟩,⟨(R u84 Z1226 84),Z5283,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2252,Z5809,Z2252,Z2252⟩,⟨Z3519,(R Z6950 u31 31),Z3519,Z3519⟩⟩,⟨⟨Z618,Z4723,Z618,Z618⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R Z5399 u117 117),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u52 Z2576 52),(R (R Z5992 u28 28) u92 92),(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3803,(R Z7344 u31 31),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4120 u127 127),(R (R Z7751 u28 28) u92 92),(R u1 Z37 1)⟩,⟨Z864,Z4889,Z864,Z864⟩,⟨Z1831,(R (R Z5559 u93 93) u109 109),Z1831,Z1831⟩,⟨(R Z2926 u116 116),(R (R Z6456 u28 28) u92 92),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4400 u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5029 u109 109),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2062,Z5677,Z2062,Z2062⟩,⟨(R Z3315 u127 127),Z6815,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z483,(R Z4632 u109 109),Z483,Z483⟩,⟨Z1288,(R Z5307 u117 117),Z1288,Z1288⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z5828 u109 109) u117 117),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3572,(R Z7003 u31 31),Z3572,Z3572⟩⟩,⟨⟨(R u46 Z667 46),Z4772,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u1 Z1672 1),Z5415,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2651,Z6076,Z2651,Z2651⟩,⟨Z3859,Z7433,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4254,(R (R Z7791 u31 31) u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨Z908,Z4937,Z908,Z908⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z5579 u93 93),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u121 Z2959 121),(R (R Z6544 u28 28) u92 92),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4452,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1139 7),(R Z5047 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5693,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3352,(R Z6849 u31 31),Z3352,Z3352⟩⟩,⟨⟨(R Z541 u79 79),Z4664,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1378,(R Z5337 u93 93),Z1378,Z1378⟩,⟨(R (R Z2452 u79 79) u127 127),Z5845,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3620,(R (R (R Z7133 u28 28) u92 92) u108 108),Z3620,Z3620⟩⟩,⟨⟨(R Z704 u110 110),(R Z4805 u109 109),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1741,Z5449,Z1741,Z1741⟩,⟨(R u52 Z2671 52),Z6192,(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3976,(R (R Z7530 u28 28) u92 92),Z3976,Z3976⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4291,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z969,Z4964,Z969,Z969⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z5617 u109 109),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u57 Z3034 57),Z6632,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4492,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1203 u20 20),(R (R Z5227 u93 93) u109 109),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2210,(R (R Z5792 u109 109) u117 117),Z2210,Z2210⟩,⟨Z3417,Z6889,Z3417,Z3417⟩⟩,⟨⟨(R Z572 u28 28),(R Z4692 u127 127),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5361,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2504 u110 110),(R Z5861 u127 127),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3718,(R (R Z7261 u31 31) u108 108),Z3718,Z3718⟩⟩,⟨⟨Z775,Z4832,Z775,Z775⟩,⟨Z1770,Z5488,Z1770,Z1770⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6268,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,⟨Z4030,(R (R Z7645 u28 28) u92 92),Z4030,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4096,(R (R (R Z7733 u28 28) u31 31) u92 92),(R u65 Z24 65)⟩,⟨(R u1 Z817 1),(R Z4876 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1819,(R (R Z5524 u93 93) u109 109),Z1819,Z1819⟩,⟨(R (R Z2877 u117 117) u127 127),Z6380,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4356 u117 117),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1049,Z4996,Z1049,Z1049⟩,⟨(R u71 Z2021 71),(R Z5642 u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3208 126),Z6758,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z462 u42 42),Z4616,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1235,(R (R Z5291 u109 109) u127 127),Z1235,Z1235⟩,⟨Z2262,(R Z5816 u127 127),Z2262,Z2262⟩,⟨Z3531,(R Z6973 u31 31),Z3531,Z3531⟩⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),(R Z4732 u127 127),(R (R (R Z649 u79 79) u93 93) u109 109),(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨Z1640,Z5403,Z1640,Z1640⟩,⟨(R (R Z2608 u116 116) u122 122),Z6012,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3809,(R (R (R Z7358 u28 28) u92 92) u108 108),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4220,(R (R (R Z7765 u28 28) u92 92) u108 108),(R u1 Z41 1)⟩,⟨Z884,Z4895,Z884,Z884⟩,⟨(R u52 Z1835 52),(R (R Z5564 u93 93) u109 109),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R Z2930 u116 116),Z6472,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4411 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1105,(R Z5034 u109 109),Z1105,Z1105⟩,⟨(R u102 Z2069 102),(R Z5681 u109 109),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨Z3320,Z6823,Z3320,Z3320⟩⟩,⟨⟨Z487,(R Z4642 u109 109),Z487,Z487⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5311 u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2404,(R (R Z5832 u109 109) u117 117),Z2404,Z2404⟩,⟨Z3589,(R Z7031 u108 108),Z3589,Z3589⟩⟩,⟨⟨Z681,Z4779,Z681,Z681⟩,⟨(R u65 Z1694 65),(R (R Z5423 u93 93) u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2657,Z6104,Z2657,Z2657⟩,⟨Z3864,(R Z7456 u31 31),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4266,(R Z7808 u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨Z917,(R Z4944 u109 109),Z917,Z917⟩,⟨(R Z1893 u38 38),(R (R (R Z5583 u93 93) u117 117) u127 127),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z2963 121),(R (R Z6560 u28 28) u92 92),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4463,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1158 71),(R Z5051 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2125 121),(R Z5697 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3373,(R Z6853 u31 31),Z3373,Z3373⟩⟩,⟨⟨Z546,(R Z4671 u127 127),Z546,Z546⟩,⟨Z1386,(R Z5344 u109 109),Z1386,Z1386⟩,⟨(R u46 Z2458 46),(R (R Z5849 u117 117) u127 127),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3645,Z7203,Z3645,Z3645⟩⟩,⟨⟨(R u7 Z716 7),(R Z4817 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z5473 u109 109),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u52 Z2678 52),Z6208,(R u52 Z2678 52),(R u52 Z2678 52)⟩,⟨(R Z3996 u93 93),(R (R (R Z7593 u28 28) u92 92) u108 108),(R Z3996 u93 93),(R Z3996 u93 93)⟩⟩⟩,⟨⟨⟨Z194,Z4296,Z194,Z194⟩,⟨(R u84 Z1008 84),(R Z4972 u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1984 7),Z5622,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3058 121),Z6652,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4504,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1208 u20 20),Z5245,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2233,Z5796,Z2233,Z2233⟩,⟨Z3428,Z6903,Z3428,Z3428⟩⟩,⟨⟨Z583,Z4702,Z583,Z583⟩,⟨(R u126 Z1544 126),Z5385,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u57 Z2512 57),Z5866,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3742,(R Z7283 u108 108),Z3742,Z3742⟩⟩,⟨⟨Z780,Z4840,Z780,Z780⟩,⟨Z1790,Z5494,Z1790,Z1790⟩,⟨Z2826,Z6292,Z2826,Z2826⟩,⟨Z4042,(R Z7653 u31 31),Z4042,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4104,(R (R (R (R Z7737 u28 28) u31 31) u92 92) u108 108),(R u65 Z28 65)⟩,⟨(R u65 Z845 65),(R Z4881 u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1823,(R Z5530 u93 93),Z1823,Z1823⟩,⟨Z2888,(R (R Z6412 u28 28) u92 92),Z2888,Z2888⟩⟩,⟨⟨Z294,(R Z4372 u93 93),Z294,Z294⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5001 u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z2052 u38 38),(R (R Z5649 u117 117) u127 127),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),Z6767,(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u106 Z473 106),(R Z4621 u109 109),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u57 Z1248 57),Z5298,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u46 Z2300 46),(R Z5820 u109 109),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3547,Z6981,Z3547,Z3547⟩⟩,⟨⟨Z653,(R Z4743 u109 109),Z653,Z653⟩,⟨(R Z1653 u92 92),(R Z5407 u127 127),(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨Z2613,Z6040,Z2613,Z2613⟩,⟨Z3830,(R (R Z7366 u31 31) u108 108),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4228,(R Z7773 u31 31),(R u65 Z64 65)⟩,⟨Z897,(R (R Z4900 u117 117) u127 127),Z897,Z897⟩,⟨Z1845,(R Z5569 u93 93),Z1845,Z1845⟩,⟨(R u57 Z2946 57),(R (R Z6496 u28 28) u92 92),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4419 u93 93) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1124,Z5039,Z1124,Z1124⟩,⟨Z2073,(R Z5685 u109 109),Z2073,Z2073⟩,⟨Z3326,(R Z6835 u108 108),Z3326,Z3326⟩⟩,⟨⟨Z514,(R (R Z4647 u109 109) u127 127),Z514,Z514⟩,⟨(R (R Z1336 u92 92) u122 122),Z5320,(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨Z2415,(R (R Z5836 u109 109) u127 127),Z2415,Z2415⟩,⟨Z3595,(R Z7064 u108 108),Z3595,Z3595⟩⟩,⟨⟨Z689,Z4790,Z689,Z689⟩,⟨(R u65 Z1701 65),(R Z5429 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2661 u116 116),(R (R Z6132 u28 28) u92 92),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3880,(R (R Z7502 u28 28) u92 92),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z141,Z4279,(R Z7839 u108 108),Z141⟩,⟨Z943,Z4949,Z943,Z943⟩,⟨(R u102 Z1951 102),Z5589,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u57 Z3020 57),(R Z6580 u31 31),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4468 u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1167 71),(R Z5055 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),(R Z5702 u117 117),(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,⟨Z3384,Z6863,Z3384,Z3384⟩⟩,⟨⟨Z551,(R Z4680 u117 117),Z551,Z551⟩,⟨(R Z1390 u92 92),Z5350,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2472,(R Z5853 u117 117),Z2472,Z2472⟩,⟨Z3665,(R (R (R Z7248 u28 28) u31 31) u92 92),Z3665,Z3665⟩⟩,⟨⟨Z761,(R Z4821 u93 93),Z761,Z761⟩,⟨(R u106 Z1753 106),Z5479,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2735,Z6224,Z2735,Z2735⟩,⟨Z4003,(R Z7604 u31 31),Z4003,Z4003⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4303,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),Z4979,(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨(R u7 Z1992 7),(R Z5626 u109 109),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u52 Z3079 52),Z6672,(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4590 u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1215 84),Z5252,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2239 u108 108),Z5800,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3469,Z6920,Z3469,Z3469⟩⟩,⟨⟨(R (R Z597 u92 92) u108 108),(R Z4707 u127 127),(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨Z1584,(R Z5391 u109 109),Z1584,Z1584⟩,⟨(R u121 Z2535 121),(R (R Z5871 u117 117) u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3756,(R Z7303 u108 108),Z3756,Z3756⟩⟩,⟨⟨Z798,Z4844,Z798,Z798⟩,⟨Z1796,Z5500,Z1796,Z1796⟩,⟨Z2839,(R (R Z6312 u28 28) u92 92),Z2839,Z2839⟩,⟨Z4059,Z7666,Z4059,Z4059⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32291 ok32291)
