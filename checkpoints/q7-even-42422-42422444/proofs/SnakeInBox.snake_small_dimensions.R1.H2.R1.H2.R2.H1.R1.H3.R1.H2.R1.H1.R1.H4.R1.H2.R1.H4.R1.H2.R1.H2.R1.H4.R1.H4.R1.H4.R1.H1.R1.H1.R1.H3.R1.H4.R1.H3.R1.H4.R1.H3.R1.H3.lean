import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1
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
private def s18088 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8412580074508629049372) (lf 155653) (lf 155653)) (node (lf 15503646887) (lf 828744804203675660) (lf 15503646887) (lf 15503646887)) (lf 6375989323) (lf 3244315)) (node (node (lf 1155211) (lf 8855491096656953032756) (lf 1155211) (lf 1155211)) (node (lf 35737416605713) (lf 828753600967917590) (lf 35737416605713) (lf 35737416605713)) (lf 14967070927) (lf 3391845)) (node (node (lf 12013756563) (lf 1053968763756265544) (lf 12013756563) (lf 12013756563)) (node (lf 12819341467) (lf 8781541988576371720240) (lf 12819341467) (lf 12819341467)) (lf 131407546245347) (lf 981879282806915083)) (node (node (lf 2214846487) (lf 6051207670890045292552) (lf 2214846487) (lf 2214846487)) (lf 15235375299) (lf 1728691) (lf 1053967664244621323))) (node (node (node (lf 1204359) (lf 8855473069064303984668) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 6494019602851450667020) (lf 1400875) (lf 1400875)) (lf 16174948559) (lf 3375405)) (node (node (lf 6346382602072256233604) (lf 100063611895862) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3557187619) (lf 7453277323980437848090) (lf 3557187619) (lf 3557187619)) (lf 15504023779) (lf 3424627)) (node (node (lf 84022336846697872777953286) (lf 128650914381910) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953559213) (lf 8781650087062056714310) (lf 12953559213) (lf 12953559213)) (lf 1974509) (lf 98964099989515)) (node (node (lf 35736342732825) (lf 828750301493461000) (lf 35736342732825) (lf 35736342732825)) (lf 98531217785703672605851654) (lf 2105581) (lf 126453166309478))) (node (node (node (lf 4630683653) (lf 1026915281094344748) (lf 4630683653) (lf 4630683653)) (node (lf 1351106279510458404) (lf 7453376395475658784780) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 14094467220) (lf 3522871)) (node (node (lf 1695879) (lf 1026926274868215872) (lf 1695879) (lf 1695879)) (node (lf 169328347856916) (lf 7305793446681575456800) (lf 169328347856916) (lf 169328347856916)) (lf 129757741613220) (lf 3441023)) (node (node (lf 85232590831888008332066826) (lf 8855491123045232099428) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 12819292335) (lf 132507192090831) (lf 105561169854475)) (node (node (lf 12013838499) (lf 7674593206973476683784) (lf 12013838499) (lf 12013838499)) (lf 4899512329) (lf 3252619) (lf 1080962874132037656))) (node (node (node (lf 1237127) (lf 1080962874132201524) (lf 1237127) (lf 1237127)) (node (lf 7449485359) (lf 8191075026037589147668) (lf 7449485359) (lf 7449485359)) (lf 12765570287405265141786) (lf 3342663)) (node (node (lf 11879456909) (lf 125351037157448) (lf 11879456909) (lf 11879456909)) (node (lf 11437512784544503480342) (lf 882806693175001126) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 7584145509) (lf 9060679704)) (node (node (lf 2214830093) (lf 6272523563778688778248) (lf 2214830093) (lf 2214830093)) (lf 141300197695665) (lf 132507192107185) (lf 125353386082390)) (node (node (lf 125905692565667) (lf 7305793433487435923464) (lf 125905692565667) (lf 125905692565667)) (lf 14027415693) (lf 3162383) (lf 1026940568519524376)))) (node (node (node (node (lf 286731) (lf 1035913683047874588) (lf 286731) (lf 286731)) (node (lf 12416508069) (lf 828747003226963980) (lf 12416508069) (lf 12416508069)) (lf 14027448523) (lf 3178785)) (node (node (lf 1155085) (lf 1080962875072053300) (lf 1155085) (lf 1155085)) (node (lf 12953460911) (lf 882806692101259286) (lf 12953460911) (lf 12953460911)) (lf 2105567) (lf 3359083)) (node (node (lf 10182728842672787832836) (lf 1080992560946430024) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12819194011) (lf 909831590682116158) (lf 12819194011) (lf 12819194011)) (lf 131407411765419) (lf 1080958476085461003)) (node (node (lf 4228112407) (lf 7010438362724686807048) (lf 4228112407) (lf 4228112407)) (lf 15369543875) (lf 8121147495) (lf 1080989264223535204))) (node (node (node (lf 1335435) (lf 8043591158634331406380) (lf 1335435) (lf 1335435)) (node (lf 11745468587) (lf 7453250294686092181516) (lf 11745468587) (lf 11745468587)) (lf 16174948497) (lf 3522861)) (node (node (lf 647179) (lf 981884782781349942) (lf 647179) (lf 647179)) (node (lf 12282405043) (lf 7674737332057157451802) (lf 12282405043) (lf 12282405043)) (lf 15772475619) (lf 3408249)) (node (node (lf 100065692762246) (lf 8855464095949909688410) (lf 100065692762246) (lf 100065692762246)) (lf 12684992669) (lf 1941677) (lf 100064618414134)) (node (node (lf 10805829789) (lf 7453205256490795139080) (lf 10805829789) (lf 10805829789)) (lf 1035941177349128326) (lf 69826975096895) (lf 128651317035019))) (node (node (node (lf 10000375941) (lf 94566456688684) (lf 10000375941) (lf 10000375941)) (node (lf 97318390292621) (lf 828744804740546580) (lf 97318390292621) (lf 97318390292621)) (lf 52232641372183) (lf 3375425)) (node (node (lf 7600842271574581133446) (lf 105561572573248) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 103916265447573) (lf 828753601907441700) (lf 103916265447573) (lf 103916265447573)) (lf 6912794663) (lf 9059893259)) (node (node (lf 10537361555) (lf 125352782266468) (lf 10537361555) (lf 10537361555)) (lf 35738356162593) (lf 131407411994831) (lf 125353386082376)) (node (node (lf 15235113123) (lf 7305676339897124077576) (lf 15235113123) (lf 15235113123)) (lf 12175256455500754599946) (lf 3514795) (lf 1026926274868150296))) (node (node (node (lf 40133852209157) (lf 98964100268084) (lf 40133852209157) (lf 40133852209157)) (node (lf 7449600047) (lf 891813891221798932) (lf 7449600047) (lf 7449600047)) (lf 122060489244826) (lf 3244363)) (node (node (lf 11879587985) (lf 8053768264) (lf 11879587985) (lf 11879587985)) (node (lf 135802102669479) (lf 8781559997477323096102) (lf 135802102669479) (lf 135802102669479)) (lf 7584145481) (lf 774704900767711243)) (node (node (lf 88521223397517) (lf 5682263782215928414216) (lf 88521223397517) (lf 88521223397517)) (lf 9445602264933595480224) (lf 1085498367919390896) (lf 131950455947350)) (node (node (lf 12148056197) (lf 7674737322161552801800) (lf 12148056197) (lf 12148056197)) (lf 15906513093) (lf 3293455) (lf 125352782102552)))) (node (node (node (node (lf 548899) (lf 1026906483659030556) (lf 548899) (lf 548899)) (node (lf 12416589989) (lf 6272613637970259607564) (lf 12416589989) (lf 12416589989)) (lf 14966972619) (lf 3195173)) (node (node (lf 9731940485) (lf 1026920777310076982) (lf 9731940485) (lf 9731940485)) (node (lf 106114751766673) (lf 999900282413105174) (lf 106114751766673) (lf 106114751766673)) (lf 1712289) (lf 3539307)) (node (node (lf 10537312389) (lf 131949851967560) (lf 10537312389) (lf 10537312389)) (node (lf 104466222497946) (lf 936857586492899398) (lf 104466222497946) (lf 104466222497946)) (lf 1071986469458493610) (lf 864790088797028363)) (node (node (lf 12819112095) (lf 7674521149379438624776) (lf 12819112095) (lf 12819112095)) (lf 15369543813) (lf 8523800663) (lf 125352782102539))) (node (node (node (lf 1597603) (lf 1026915279751938092) (lf 1597603) (lf 1597603)) (node (lf 15772016811) (lf 855785093665898508) (lf 15772016811) (lf 15772016811)) (lf 1794259) (lf 3375413)) (node (node (lf 1302673) (lf 1026920779055136822) (lf 1302673) (lf 1302673)) (node (lf 1499315) (lf 7305676353091263610912) (lf 1499315) (lf 1499315)) (lf 15772442787) (lf 3506553)) (node (node (lf 18143619768329) (lf 1035947769519194202) (lf 18143619768329) (lf 18143619768329)) (lf 69823350956063) (lf 69826572574823) (lf 1053942375476805643)) (node (node (lf 12953329809) (lf 7010501413119470108680) (lf 12953329809) (lf 12953329809)) (lf 44535120453701) (lf 1720444884563509310) (lf 131950724448368))) (node (node (node (lf 13221666949) (lf 8043645206227906461748) (lf 13221666949) (lf 13221666949)) (node (lf 8707709976289488486564) (lf 6272586620770541846548) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12618104419007622332438) (lf 3506497)) (node (node (lf 2214731785) (lf 981890279936835648) (lf 2214731785) (lf 2214731785)) (node (lf 828761849185206420) (lf 8781442902787499622436) (lf 828761849185206420) (lf 828761849185206420)) (lf 135805726941383) (lf 9060286488)) (node (node (lf 14698111123) (lf 126452293894246) (lf 14698111123) (lf 14698111123)) (lf 106115691421881) (lf 8855513644349823500462) (lf 126453166161992)) (node (node (lf 55528894341157) (lf 855785093397463048) (lf 55528894341157) (lf 55528894341157)) (lf 14698504387) (lf 3211529) (lf 125351037042712))) (node (node (node (lf 9740205138888510980100) (lf 981883682867068980) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11745452199) (lf 7674737328758622568468) (lf 11745452199) (lf 11745452199)) (lf 1826911) (lf 3424599)) (node (node (lf 1812111379) (lf 1080983764853276744) (lf 1812111379) (lf 1812111379)) (node (lf 9076626847213796245654) (lf 7453376411968333201450) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 8121000009) (lf 1035913683047514123)) (node (node (lf 88521223348365) (lf 7231790284410349322248) (lf 88521223348365) (lf 88521223348365)) (lf 13356277955) (lf 811059) (lf 8456421387)) (node (node (lf 125905692565637) (lf 8191291192222633558024) (lf 125905692565637) (lf 125905692565637)) (lf 129756332376260) (lf 3227927) (lf 131949449314328)))) (node (node (node (node (lf 1204357) (lf 981870488727535644) (lf 1204357) (lf 1204357)) (node (lf 101166882275492) (lf 828752500785184780) (lf 101166882275492) (lf 101166882275492)) (lf 16040845519) (lf 3309863)) (node (node (lf 95118293049477) (lf 100063611781174) (lf 95118293049477) (lf 95118293049477)) (node (lf 16174686353) (lf 7305631313796454940698) (lf 16174686353) (lf 16174686353)) (lf 6913040483) (lf 3457393)) (node (node (lf 1237015) (lf 125352379449430) (lf 1237015) (lf 1237015)) (node (lf 1548469) (lf 8191246189211708604484) (lf 1548469) (lf 1548469)) (lf 15906726117) (lf 981883680853491723)) (node (node (lf 12819095703) (lf 7453178234893030866952) (lf 12819095703) (lf 12819095703)) (lf 56630687899719) (lf 7986667575) (lf 1080990361923141643))) (node (node (node (lf 2483101701) (lf 8412697176895033917484) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131685) (lf 1071957875780075532) (lf 26941055131685) (lf 26941055131685)) (lf 14698569875) (lf 3506485)) (node (node (lf 1433739) (lf 1080963974181027894) (lf 1433739) (lf 1433739)) (node (lf 1466515) (lf 882806692772347936) (lf 1466515) (lf 1466515)) (lf 129757741859012) (lf 3416479)) (node (node (lf 1261025489527685128) (lf 119855224127578) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 12953575599) (lf 69826438291535) (lf 100064014286859)) (node (node (lf 2886000675) (lf 7010510420318724866056) (lf 2886000675) (lf 2886000675)) (lf 44535120453641) (lf 2105537) (lf 94566053412888))) (node (node (node (lf 188423) (lf 981883680853655604) (lf 188423) (lf 188423)) (node (lf 8707709976289488437388) (lf 6493974571253223391252) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 6376087579) (lf 3211591)) (node (node (lf 5436088337) (lf 1026926276613275712) (lf 5436088337) (lf 5436088337)) (node (lf 34638307581975) (lf 999900283352629284) (lf 34638307581975) (lf 34638307581975)) (lf 1071983720075411622) (lf 125353386082328)) (node (node (lf 18143888236557) (lf 5460866824533992112136) (lf 18143888236557) (lf 18143888236557)) (lf 106115557171377) (lf 1974385) (lf 9060679752)) (node (node (lf 10773348923200854310916) (lf 999900281473581064) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 129207314768067) (lf 3178765) (lf 8053653528))) (node (node (node (lf 106507) (lf 1026919679140855860) (lf 106507) (lf 106507)) (node (lf 16040452263) (lf 7453178242589612261398) (lf 16040452263) (lf 16040452263)) (lf 69825364451359) (lf 3473755)) (node (node (lf 12013707411) (lf 1053967664244621384) (lf 12013707411) (lf 12013707411)) (node (lf 12416639157) (lf 909828291610361904) (lf 12416639157) (lf 12416639157)) (lf 1630363545429098570) (lf 819749693805658123)) (node (node (lf 846764701413228684) (lf 8191020976244990836744) (lf 846764701413228684) (lf 846764701413228684)) (lf 13624729795) (lf 2023635) (lf 119854821228555)) (node (node (lf 10847144912193109417990) (lf 7305577262904345001996) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 129756332327052) (lf 3408153) (lf 810733699665920028))))) (node (node (node (node (node (lf 286725) (lf 85767678918684) (lf 286725) (lf 286725)) (node (lf 127005875298467) (lf 7305586270103599759372) (lf 127005875298467) (lf 127005875298467)) (lf 6375989319) (lf 3277083)) (node (node (lf 1269899) (lf 1053941276905127988) (lf 1269899) (lf 1269899)) (node (lf 62126769446957) (lf 7453250300183650320406) (lf 62126769446957) (lf 62126769446957)) (lf 14967070879) (lf 3424613)) (node (node (lf 14161240211) (lf 1080990361923141704) (lf 14161240211) (lf 14161240211)) (node (lf 12684976283) (lf 8781560002974881234992) (lf 12684976283) (lf 12684976283)) (lf 131407546245291) (lf 1026915279751708683)) (node (node (lf 6375612447) (lf 6124994647185017716744) (lf 6375612447) (lf 6375612447)) (lf 8338874188302428700867) (lf 135255098540210) (lf 1080989262411497479))) (node (node (node (lf 1335431) (lf 1035913684256079900) (lf 1335431) (lf 1335431)) (node (lf 58827026571307) (lf 828755799320117260) (lf 58827026571307) (lf 58827026571307)) (lf 16174948559) (lf 3391789)) (node (node (lf 139275) (lf 8412697182392592056374) (lf 139275) (lf 139275)) (node (lf 3557187603) (lf 8781442897289941483546) (lf 3557187603) (lf 3557187603)) (lf 15772459235) (lf 3539315)) (node (node (lf 84023517438318590189256710) (lf 131949449314390) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12953559197) (lf 16175177901) (lf 98965375615028)) (node (node (lf 35736342700049) (lf 7010483398720960593928) (lf 35736342700049) (lf 35736342700049)) (lf 98531217821735768159698950) (lf 2105533) (lf 126452293746699))) (node (node (node (lf 9463472261) (lf 1035922480349102124) (lf 9463472261) (lf 9463472261)) (node (lf 1351106279510458380) (lf 7674737324360576057356) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 52232641470535) (lf 3277119)) (node (node (lf 1433759) (lf 1035933474257174592) (lf 1433759) (lf 1433759)) (node (lf 169328347742228) (lf 7674728328156437577760) (lf 169328347742228) (lf 169328347742228)) (lf 1892455) (lf 3473791)) (node (node (lf 10404368998033136959498) (lf 1053967665184194660) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 12819292319) (lf 132507192090799) (lf 105562445381696)) (node (node (lf 15235063971) (lf 8191102041038283653128) (lf 15235063971) (lf 15235063971)) (lf 5436416009) (lf 3318163) (lf 98964099989528))) (node (node (node (lf 1368199) (lf 98964100153396) (lf 1368199) (lf 1368199)) (node (lf 3154468903) (lf 8781370836397368541204) (lf 3154468903) (lf 3154468903)) (lf 122610245066907) (lf 3375433)) (node (node (lf 14026940557) (lf 126450683002952) (lf 14026940557) (lf 14026940557)) (node (lf 105015777091751) (lf 1071957877524906022) (lf 105015777091751) (lf 105015777091751)) (lf 8121016421) (lf 8053260299)) (node (node (lf 1946329101) (lf 7010393326728413020168) (lf 1946329101) (lf 1946329101)) (lf 141300197630113) (lf 132507191877809) (lf 125351037157387)) (node (node (lf 12148121765) (lf 7674728314962298044424) (lf 12148121765) (lf 12148121765)) (lf 15906463941) (lf 3211535) (lf 119854821228568)))) (node (node (node (node (lf 548875) (lf 1080949679992668188) (lf 548875) (lf 548875)) (node (lf 11208532105) (lf 7305604284502109274124) (lf 11208532105) (lf 11208532105)) (lf 14027448519) (lf 3211553)) (node (node (lf 80999653353768227677749252) (lf 98964503199796) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16174686383) (lf 891813891356016662) (lf 16174686383) (lf 16174686383)) (lf 1826977) (lf 3391851)) (node (node (lf 10537312403) (lf 128650914381896) (lf 10537312403) (lf 10537312403)) (node (lf 12013887643) (lf 891820490707484740) (lf 12013887643) (lf 12013887643)) (lf 129207851638955) (lf 94566053412875)) (node (node (lf 6375596055) (lf 7231799291609604079624) (lf 6375596055) (lf 6375596055)) (lf 15369543875) (lf 8121147479) (lf 125353386246244))) (node (node (node (lf 1597579) (lf 810742498980167724) (lf 1597579) (lf 1597579)) (node (lf 11611234467) (lf 7674611223571009454092) (lf 11611234467) (lf 11611234467)) (lf 16174948497) (lf 3178801)) (node (node (lf 81605370723245044590002182) (lf 8486529194683838267446) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1482931) (lf 7305649331493499338784) (lf 1482931) (lf 1482931)) (lf 15504007363) (lf 3424633)) (node (node (lf 819742003734659206) (lf 1026940569861783642) (lf 819742003734659206) (lf 819742003734659206)) (lf 1564735) (lf 1957999) (lf 100064618528822)) (node (node (lf 12953329823) (lf 7674566185375712411656) (lf 12953329823) (lf 12953329823)) (lf 126457193447558) (lf 69826438225983) (lf 131949449314311))) (node (node (node (lf 11074117765) (lf 8043600170231632674868) (lf 11074117765) (lf 11074117765)) (node (lf 97318390243469) (lf 7305586274501646270484) (lf 97318390243469) (lf 97318390243469)) (lf 65427317907479) (lf 3408193)) (node (node (lf 1140957193) (lf 1026926274868330560) (lf 1140957193) (lf 1140957193)) (node (lf 101716973625493) (lf 828755800930730020) (lf 101716973625493) (lf 101716973625493)) (lf 61029808136231) (lf 9060286475)) (node (node (lf 14698127515) (lf 1053968764695822438) (lf 14698127515) (lf 14698127515)) (lf 175926223028272) (lf 131407411994799) (lf 125353654517832)) (node (node (lf 8338730055520019054755) (lf 7453250292487068925960) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12175328513094792527882) (lf 3547567) (lf 105561169854488))) (node (node (node (lf 40133852274697) (lf 8412697181293080428596) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879702699) (lf 909828289731313684) (lf 11879702699) (lf 11879702699)) (lf 122060489179290) (lf 3260747)) (node (node (lf 14027071633) (lf 8456421448) (lf 14027071633) (lf 14027071633)) (node (lf 105015642742935) (lf 7305703380186586021930) (lf 105015642742935) (lf 105015642742935)) (lf 8121016393) (lf 810733698323546123)) (node (node (lf 103914654638235) (lf 5903624711100845686792) (lf 103914654638235) (lf 103914654638235)) (lf 9445602263833815416992) (lf 1153054011731607728) (lf 9060679766)) (node (node (lf 15369412773) (lf 8191246156226359771144) (lf 15369412773) (lf 15369412773)) (lf 14027366541) (lf 3326223) (lf 1080990361923141656)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8412697168098940895260) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879620745) (lf 7305631306099873546252) (lf 11879620745) (lf 11879620745)) (lf 16040714443) (lf 3227941)) (node (node (lf 95118293082253) (lf 1035927976699035702) (lf 95118293082253) (lf 95118293082253)) (node (lf 132504104607917) (lf 7305793441184017317910) (lf 132504104607917) (lf 132504104607917)) (lf 2105505) (lf 3285391)) (node (node (lf 12147990677) (lf 8456699976) (lf 12147990677) (lf 12147990677)) (node (lf 103366039781530) (lf 1071965575314260038) (lf 103366039781530) (lf 103366039781530)) (lf 1062978719843958954) (lf 98965106786356)) (node (node (lf 10671579287) (lf 8191029983444245594120) (lf 10671579287) (lf 10671579287)) (lf 15369543813) (lf 8523800631) (lf 1053968763756265483))) (node (node (node (lf 7158066364012550996100) (lf 1080958476085690412) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15771984035) (lf 891813890684928012) (lf 15771984035) (lf 15771984035)) (lf 1728707) (lf 3391797)) (node (node (lf 1433745) (lf 8855473083357955145782) (lf 1433745) (lf 1433745)) (node (lf 12282388643) (lf 7453250305681208459296) (lf 12282388643) (lf 12282388643)) (lf 1876069) (lf 3539321)) (node (node (lf 18143619751945) (lf 1053962167626055770) (lf 18143619751945) (lf 18143619751945)) (lf 11732417495893667069982) (lf 69826438324327) (lf 1080963973643681803)) (node (node (lf 864779649745649808) (lf 7305649318299359805448) (lf 864779649745649808) (lf 864779649745649808)) (lf 4899528773) (lf 1720444884026638398) (lf 8456699915))) (node (node (node (lf 13221798021) (lf 8412580087702768582708) (lf 13221798021) (lf 13221798021)) (node (lf 8707655931444491223180) (lf 7305604288900155785236) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1794139) (lf 3522881)) (node (node (lf 3288473609) (lf 8486529200181396406336) (lf 3288473609) (lf 3288473609)) (node (lf 846776247694688404) (lf 882806693040783396) (lf 846776247694688404) (lf 846776247694688404)) (lf 135805189808295) (lf 9060401176)) (node (node (lf 8043492070650799079562) (lf 1080992561483350122) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 106115691389105) (lf 1080995317913600174) (lf 131950455947336)) (node (node (lf 55528357404677) (lf 882806691161735176) (lf 55528357404677) (lf 55528357404677)) (lf 15772246211) (lf 3227913) (lf 126450682888216))) (node (node (node (lf 9740205143287027277830) (lf 981883683269722164) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12819226795) (lf 8191246162823429537812) (lf 12819226795) (lf 12819226795)) (lf 52232909938767) (lf 3490135)) (node (node (lf 1812127763) (lf 119854821228616) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651826838) (lf 7674737340853250474026) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 8121098313) (lf 85769960259595)) (node (node (lf 103914654638221) (lf 7305577260705321746440) (lf 103914654638221) (lf 103914654638221)) (lf 13624713411) (lf 679987) (lf 1026940568519524363)) (node (node (lf 8412526040113556504708) (lf 5534689831825006821388) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 114362766885004) (lf 3277079) (lf 8456699928)))) (node (node (node (node (lf 1335429) (lf 8855464061865049227292) (lf 1335429) (lf 1335429)) (node (lf 96768164659336) (lf 7010501415318493364236) (lf 96768164659336) (lf 96768164659336)) (lf 8781650092566125297862) (lf 3162411)) (node (node (lf 10537246853) (lf 100064014434358) (lf 10537246853) (lf 10537246853)) (node (lf 8855301943827497320592) (lf 7453205266386399789082) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 7181475939) (lf 3482023)) (node (node (lf 30238247673875) (lf 125352782102614) (lf 30238247673875) (lf 30238247673875)) (node (lf 1548461) (lf 8191291225207982391364) (lf 1548461) (lf 1548461)) (lf 1941739) (lf 1026919677798285323)) (node (node (lf 14966841503) (lf 8191047997842755108872) (lf 14966841503) (lf 14966841503)) (lf 56630687883331) (lf 16577781943) (lf 1080990363735162982))) (node (node (node (lf 4630585349) (lf 8855419034664868462636) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131661) (lf 7305766414088694906892) (lf 26941055131661) (lf 26941055131661)) (lf 1728709) (lf 3522869)) (node (node (lf 1695883) (lf 1080963974583681078) (lf 1695883) (lf 1695883)) (node (lf 1482805) (lf 891813892027105312) (lf 1482805) (lf 1482805)) (lf 129757741858980) (lf 3359103)) (node (node (lf 1261025489527668744) (lf 8855473108646722584676) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 12953575583) (lf 69826438291503) (lf 105562176553024)) (node (node (lf 6644097059) (lf 7231871349203642138632) (lf 6644097059) (lf 6644097059)) (lf 4899528713) (lf 3187075) (lf 98960878764056))) (node (node (node (lf 319495) (lf 1026919677798449204) (lf 319495) (lf 319495)) (node (lf 3288719403) (lf 828750302298767380) (lf 3288719403) (lf 3288719403)) (lf 6107586635) (lf 3227975)) (node (node (lf 5436219409) (lf 1035933475465379904) (lf 5436219409) (lf 5436219409)) (node (lf 11437260579116744491030) (lf 7305793448880598712356) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1108012517094375590) (lf 126452897726488)) (node (node (lf 15944730714125) (lf 5534653800828964536328) (lf 15944730714125) (lf 15944730714125)) (lf 106115557171361) (lf 7584210993) (lf 8053653515)) (node (node (lf 11611185315) (lf 1071957875511640072) (lf 11611185315) (lf 11611185315)) (lf 8634058124478159274122) (lf 3195149) (lf 8456306712))) (node (node (node (lf 221195) (lf 1026919679543509044) (lf 221195) (lf 221195)) (node (lf 16040583343) (lf 828750302432985110) (lf 16040583343) (lf 16040583343)) (lf 69825364418639) (lf 3318163)) (node (node (lf 14161191059) (lf 1080989262411497544) (lf 14161191059) (lf 14161191059)) (node (lf 12953526455) (lf 1071957878195994672) (lf 12953526455) (lf 12953526455)) (lf 1630363545429098538) (lf 864785690750451723)) (node (node (lf 846763051944411276) (lf 8781316786604770230280) (lf 846763051944411276) (lf 846763051944411276)) (lf 14161600707) (lf 2023603) (lf 119856096542810)) (node (node (lf 12282290339) (lf 7453151215494289850380) (lf 12282290339) (lf 12282290339)) (lf 5436465223) (lf 3490073) (lf 8855247889082935050268))))) (node (node (node (node (node (lf 548869) (lf 981870486714122268) (lf 548869) (lf 548869)) (node (lf 8486322024707295297670) (lf 6125012663782550487052) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 7449731143) (lf 3293467)) (node (node (lf 1400971) (lf 1053941277307781172) (lf 1400971) (lf 1400971)) (node (lf 11215908654132681342992) (lf 8781442895090918227990) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 122610177917086) (lf 3457381)) (node (node (lf 1220629) (lf 126451891093576) (lf 1220629) (lf 1220629)) (node (lf 12819259563) (lf 8781650074967428808752) (lf 12819259563) (lf 12819259563)) (lf 130307900137643) (lf 1035922479140667403)) (node (node (lf 2080595991) (lf 6493929528659879837704) (lf 2080595991) (lf 2080595991)) (lf 1613893) (lf 2023543) (lf 1080989263955099748))) (node (node (node (lf 1597575) (lf 1053928082765594652) (lf 1597575) (lf 1597575)) (node (lf 58826892337187) (lf 7010528436916257636364) (lf 58826892337187) (lf 58826892337187)) (lf 1974481) (lf 3440941)) (node (node (lf 253963) (lf 8855419040162426601526) (lf 253963) (lf 253963)) (node (lf 3691405347) (lf 891813891624452122) (lf 3691405347) (lf 3691405347)) (lf 15369789635) (lf 3252619)) (node (node (lf 84023517546408279781031942) (lf 131949851967574) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12685058221) (lf 1941733) (lf 98964502642699)) (node (node (lf 10625473221738958618640) (lf 7231844327605877866504) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 127007486173379) (lf 1941693) (lf 128650914381835))) (node (node (node (lf 10000343173) (lf 1053936878858616876) (lf 10000343173) (lf 10000343173)) (node (lf 1351104630041640972) (lf 5682272796012252938260) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 47834326425623) (lf 3309887)) (node (node (lf 1695903) (lf 1080969471201968192) (lf 1695903) (lf 1695903)) (node (lf 101716973740181) (lf 7674737335355692335136) (lf 101716973740181) (lf 101716973740181)) (lf 7449927751) (lf 3506559)) (node (node (lf 10671595675) (lf 1080989262948466788) (lf 10671595675) (lf 10671595675)) (lf 864796144030826654) (lf 132507192058063) (lf 9060401224)) (node (node (lf 11476983971) (lf 8781397851398063046664) (lf 11476983971) (lf 11476983971)) (lf 12101424440460528091144) (lf 3449251) (lf 100063611633688))) (node (node (node (lf 1630343) (lf 98964502806580) (lf 1630343) (lf 1630343)) (node (lf 4228243495) (lf 7305658332095684329492) (lf 4228243495) (lf 4228243495)) (lf 122610245001371) (lf 3457353)) (node (node (lf 10805715081) (lf 128649974693960) (lf 10805715081) (lf 10805715081)) (node (lf 105015777091735) (lf 7453376409769309945894) (lf 105015777091735) (lf 105015777091735)) (lf 6913040457) (lf 9329115160)) (node (node (lf 10477894764999764770828) (lf 7305541231908302716936) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 9445602264933595545776) (lf 1153054011731837136) (lf 126452897726550)) (node (node (lf 11611185285) (lf 8191237149027105013768) (lf 11611185285) (lf 11611185285)) (lf 13624713357) (lf 3244303) (lf 1080989262411497496)))) (node (node (node (node (lf 286739) (lf 85769960620060) (lf 286739) (lf 286739)) (node (lf 12416589991) (lf 7453178237092054122508) (lf 12416589991) (lf 12416589991)) (lf 16040730831) (lf 3244321)) (node (node (lf 9887580933094851559428) (lf 8412580088802280210486) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12953460909) (lf 909828289865531414) (lf 12953460909) (lf 12953460909)) (lf 17248805025) (lf 3441003)) (node (node (lf 12147925139) (lf 128651317035080) (lf 12147925139) (lf 12147925139)) (node (lf 104466222563498) (lf 936856486981271620) (lf 104466222563498) (lf 104466222563498)) (lf 1071986469458690250) (lf 94567329103916)) (node (node (lf 6375858207) (lf 7305586267904576503816) (lf 6375858207) (lf 6375858207)) (lf 1876165) (lf 8121147447) (lf 125352379449355))) (node (node (node (lf 1335443) (lf 819749698234925100) (lf 1335443) (lf 1335443)) (node (lf 15772000427) (lf 7010555458514021908492) (lf 15772000427) (lf 15772000427)) (lf 1728595) (lf 3211569)) (node (node (lf 1187979) (lf 8855464076158700388406) (lf 1187979) (lf 1187979)) (node (lf 12148170915) (lf 828753601639006240) (lf 12148170915) (lf 12148170915)) (lf 15504007331) (lf 3449251)) (node (node (lf 18143619768341) (lf 1026940570264436826) (lf 18143619768341) (lf 18143619768341)) (lf 69823350956087) (lf 62129856929895) (lf 1026920777309929483)) (node (node (lf 10805813393) (lf 8191075019440519381000) (lf 10805813393) (lf 10805813393)) (lf 126457663250566) (lf 1720444884563640414) (lf 131950456012912))) (node (node (node (lf 13221601413) (lf 819754096281436212) (lf 13221601413) (lf 13221601413)) (node (lf 103915728511117) (lf 8191029990041315360788) (lf 103915728511117) (lf 103915728511117)) (lf 12618104422856248672326) (lf 3440961)) (node (node (lf 2214731789) (lf 8412697187890150195264) (lf 2214731789) (lf 2214731789)) (node (lf 846777897163571364) (lf 828759099465662500) (lf 846777897163571364) (lf 846777897163571364)) (lf 131407143526599) (lf 9060401163)) (node (node (lf 10671579283) (lf 1080990362460094566) (lf 10671579283) (lf 10671579283)) (lf 175926223028256) (lf 1080995317913796814) (lf 126452897726536)) (node (node (lf 1351717) (lf 7305703361494888349704) (lf 1351717) (lf 1351717)) (lf 14698537163) (lf 3383707) (lf 5771952152))) (node (node (node (lf 9739988966106397196292) (lf 8486484157588052852788) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12819243183) (lf 7305766418486741418004) (lf 12819243183) (lf 12819243183)) (lf 120410617757850) (lf 3359063)) (node (node (lf 14027202705) (lf 1026940568519524424) (lf 14027202705) (lf 14027202705)) (node (lf 7010591510958326464662) (lf 8781442906086034505770) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 8121098341) (lf 85770967253020)) (node (node (lf 86322065875085) (lf 6124985639985762959368) (lf 86322065875085) (lf 86322065875085)) (lf 4765294659) (lf 1153054011597390000) (lf 8053768203)) (node (node (lf 15369281669) (lf 8781541966586139164680) (lf 15369281669) (lf 15369281669)) (lf 15906513037) (lf 3195157) (lf 126451891093528)))) (node (node (node (node (lf 1106053) (lf 8486484144393913319452) (lf 1106053) (lf 1106053)) (node (lf 12416491657) (lf 7453205258689818394636) (lf 12416491657) (lf 12416491657)) (lf 14966972615) (lf 3227943)) (node (node (lf 10537279629) (lf 1053942375476953142) (lf 10537279629) (lf 10537279629)) (node (lf 12953460881) (lf 7674737329858134196246) (lf 12953460881) (lf 12953460881)) (lf 140752388227232) (lf 3309935)) (node (node (lf 12147925125) (lf 119855223881814) (lf 12147925125) (lf 12147925125)) (node (lf 104465551409306) (lf 7674737351848366751806) (lf 104465551409306) (lf 104465551409306)) (lf 1071985919098699946) (lf 98960878764043)) (node (node (lf 12819095707) (lf 8781325793804024987656) (lf 12819095707) (lf 12819095707)) (lf 1630279) (lf 7986798679) (lf 1053968765970890854))) (node (node (node (lf 872488965) (lf 94566053642284) (lf 872488965) (lf 872488965)) (node (lf 8633859947400709554314) (lf 909828289194442764) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1728659) (lf 3424565)) (node (node (lf 1695889) (lf 1035927977907241014) (lf 1695889) (lf 1695889)) (node (lf 12282388627) (lf 7305703374689027883040) (lf 12282388627) (lf 12282388627)) (lf 6778806309) (lf 3187075)) (node (node (lf 1261025489527685140) (lf 1080983765390327898) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 11732696719070564040734) (lf 69826438324303) (lf 100063611633675)) (node (node (lf 2617548835) (lf 6272640657369000624136) (lf 2617548835) (lf 2617548835)) (lf 40136939708425) (lf 2105585) (lf 9329164408))) (node (node (node (lf 1105927) (lf 864790092555223092) (lf 1105927) (lf 1105927)) (node (lf 8707709976289488486540) (lf 6125039689778361270292) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 6376087635) (lf 3547567)) (node (node (lf 5435957257) (lf 8855464081656258527296) (lf 5435957257) (lf 5435957257)) (node (lf 846777897163456660) (lf 891813892295540772) (lf 846777897163456660) (lf 846777897163456660)) (lf 1108016365720846534) (lf 119855827861528)) (node (node (lf 1286173) (lf 128651317149802) (lf 1286173) (lf 1286173)) (lf 106115691389089) (lf 1080995317645164718) (lf 131948912115723)) (node (node (lf 55528894275589) (lf 891813890416492552) (lf 55528894275589) (lf 55528894275589)) (lf 15772377291) (lf 3260681) (lf 128649974579224))) (node (node (node (lf 79174032212100) (lf 8486529193584326639668) (lf 79174032212100) (lf 79174032212100)) (node (lf 16040452267) (lf 5903651740395191353366) (lf 16040452267) (lf 16040452267)) (lf 69825364451415) (lf 3359067)) (node (node (lf 10134659219) (lf 119855223881800) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 7674755355251759988778) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1925227) (lf 85771236081692)) (node (node (lf 103914386137229) (lf 7453151213295266594824) (lf 103914386137229) (lf 103914386137229)) (lf 14161584323) (lf 1666396739890462770) (lf 1035947767908483083)) (node (node (lf 10846928735012479320070) (lf 6272559594774731063308) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 129756332376204) (lf 3293463) (lf 774704902646890524)))) (node (node (node (node (lf 1597573) (lf 1026906485001322524) (lf 1597573) (lf 1597573)) (node (lf 101166882275464) (lf 7305658327697637818380) (lf 101166882275464) (lf 101166882275464)) (lf 1712209) (lf 3244331)) (node (node (lf 11610988677) (lf 1026920777310191670) (lf 11610988677) (lf 11610988677)) (node (lf 1466419) (lf 828752501724708890) (lf 1466419) (lf 1466419)) (lf 6778806307) (lf 3359091)) (node (node (lf 47830836387863) (lf 126451891093590) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548445) (lf 8781560015069509140550) (lf 1548445) (lf 1548445)) (lf 15906726061) (lf 1035926877187244043)) (node (node (lf 1318945) (lf 6125039683181291503624) (lf 1318945) (lf 1318945)) (lf 56630687948871) (lf 16577773750) (lf 126452897874022))) (node (node (node (lf 2483134469) (lf 981879284820557868) (lf 2483134469) (lf 2483134469)) (node (lf 24741897609229) (lf 7305793435686459179020) (lf 24741897609229) (lf 24741897609229)) (lf 1728661) (lf 3359031)) (node (node (lf 1302663) (lf 105558888218688) (lf 1302663) (lf 1302663)) (node (lf 1387137825643986964) (lf 909828290536620064) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 125909249589412) (lf 3383707)) (node (node (lf 1269787) (lf 1035953266674679908) (lf 1269787) (lf 1269787)) (lf 106115691372719) (lf 110620845065368920025317422) (lf 1026926274868150283)) (node (node (lf 11208532131) (lf 7305658325498614562824) (lf 11208532131) (lf 11208532131)) (lf 5436416069) (lf 3195139) (lf 1026919677798285336))) (node (node (node (lf 581639) (lf 1035926877187407924) (lf 581639) (lf 581639)) (node (lf 3288719399) (lf 7305631310497920057364) (lf 3288719399) (lf 3288719399)) (lf 6107521051) (lf 3260743)) (node (node (lf 9731940489) (lf 1053947873974894656) (lf 9731940489) (lf 9731940489)) (node (lf 11437512784544503578662) (lf 7674737337554715590692) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1108016365720617126) (lf 126450682494987)) (node (node (lf 18143888187405) (lf 5682227753418909384712) (lf 18143888187405) (lf 18143888187405)) (lf 106115557105825) (lf 1657386792661942320) (lf 9329115208)) (node (node (lf 12148056227) (lf 7305766411889671651336) (lf 12148056227) (lf 12148056227)) (lf 14027415749) (lf 3244301) (lf 125351037157400))) (node (node (node (lf 352267) (lf 8855473082258443518004) (lf 352267) (lf 352267)) (node (lf 1450033) (lf 7305631311597431685142) (lf 1450033) (lf 1450033)) (lf 69825364418591) (lf 3342687)) (node (node (lf 10403111059) (lf 125352379449416) (lf 10403111059) (lf 10403111059)) (node (lf 12953526453) (lf 7305766433879904206896) (lf 12953526453) (lf 12953526453)) (lf 1630363545428901930) (lf 94567060275244)) (node (node (lf 846764701413179532) (lf 5682272789415183171592) (lf 846764701413179532) (lf 846764701413179532)) (lf 15235342531) (lf 1859795) (lf 1035953267681312868)) (node (node (lf 15503515811) (lf 5903633720499123699724) (lf 15503515811) (lf 15503515811)) (lf 6376005711) (lf 3162395) (lf 819740898920677404))))) (node (node (node (node (node (lf 155659) (lf 1026906483658915868) (lf 155659) (lf 155659)) (node (lf 11879637157) (lf 6272586616372495335436) (lf 11879637157) (lf 11879637157)) (lf 7449862223) (lf 3391773)) (node (node (lf 1663115) (lf 1080962874669400116) (lf 1663115) (lf 1663115)) (node (lf 11216124826914795126800) (lf 855785094336987158) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1827025) (lf 3539301)) (node (node (lf 29139004497941) (lf 126452293746760) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819259547) (lf 882809992917844030) (lf 12819259547) (lf 12819259547)) (lf 131407411962027) (lf 1053936877918584843)) (node (node (lf 6375596059) (lf 828744803935240200) (lf 6375596059) (lf 6375596059)) (lf 1614019) (lf 8523817079) (lf 1080989262411497483))) (node (node (node (lf 1204363) (lf 1080949680529866780) (lf 1204363) (lf 1204363)) (node (lf 10994466657705893576714) (lf 7305676342096147333132) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 1712273) (lf 3457325)) (node (node (lf 385035) (lf 981884782378696758) (lf 385035) (lf 385035)) (node (lf 3691405331) (lf 909828290133966874) (lf 3691405331) (lf 3691405331)) (lf 15369789603) (lf 3375481)) (node (node (lf 86871553228934) (lf 8486529214475047567450) (lf 86871553228934) (lf 86871553228934)) (lf 12685058205) (lf 15906676909) (lf 864791188308672523)) (node (node (lf 10625612834976808796176) (lf 7305631303900850290696) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 113263053914246) (lf 17181802684) (lf 128652189565034))) (node (node (node (lf 11074084997) (lf 1080958476622889004) (lf 11074084997) (lf 11074084997)) (node (lf 1351106279510409228) (lf 5903633724897170210836) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 65427317907527) (lf 3350935)) (node (node (lf 1695919) (lf 105561169920064) (lf 1695919) (lf 1695919)) (node (lf 99517816152213) (lf 8781541979780278698016) (lf 99517816152213) (lf 99517816152213)) (lf 7449927719) (lf 3539327)) (node (node (lf 120407194837147) (lf 1080989263351119972) (lf 120407194837147) (lf 120407194837147)) (lf 1581121) (lf 132507192058031) (lf 119855827861576)) (node (node (lf 12013887651) (lf 7010528434717234380808) (lf 12013887651) (lf 12013887651)) (lf 1663051) (lf 3482023) (lf 105557948629016))) (node (node (node (lf 1122313) (lf 1026919677798563892) (lf 1122313) (lf 1122313)) (node (lf 7449468967) (lf 7305703368091958116372) (lf 7449468967) (lf 7449468967)) (lf 122060489244874) (lf 3195211)) (node (node (lf 14026940553) (lf 131948912230472) (lf 14026940553) (lf 14026940553)) (node (lf 135802505339063) (lf 7674737338654227218470) (lf 135802505339063) (lf 135802505339063)) (lf 8121098343) (lf 9060728856)) (node (node (lf 88521223397525) (lf 5534689829625983565832) (lf 88521223397525) (lf 88521223397525)) (lf 9445602264933595545760) (lf 1153054011731837104) (lf 126450683002891)) (node (node (lf 15369347237) (lf 7453376393276635529224) (lf 15369347237) (lf 15369347237)) (lf 15906463885) (lf 3260687) (lf 125352379449368)))) (node (node (node (node (lf 548883) (lf 85770363273244) (lf 548883) (lf 548883)) (node (lf 12416508041) (lf 8781343810401557757964) (lf 12416508041) (lf 12416508041)) (lf 13893198023) (lf 3277089)) (node (node (lf 9887652990688889487364) (lf 100061330079798) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11879686289) (lf 936849887629803542) (lf 11879686289) (lf 11879686289)) (lf 2105553) (lf 3457387)) (node (node (lf 99516339626117) (lf 131949449314376) (lf 99516339626117) (lf 99516339626117)) (node (lf 104466222563482) (lf 1071964475802632260) (lf 104466222563482) (lf 104466222563482)) (lf 1071986469458690218) (lf 819754091852234763)) (node (node (lf 10805829787) (lf 7453160220494521352200) (lf 10805829787) (lf 10805829787)) (lf 1613957) (lf 8523800679) (lf 125353654681700))) (node (node (node (lf 1597587) (lf 864785694508711980) (lf 1597587) (lf 1597587)) (node (lf 11745452195) (lf 8781442889593360089100) (lf 11745452195) (lf 11745452195)) (lf 6107619411) (lf 3244337)) (node (node (lf 1187975) (lf 1026920778652483638) (lf 1187975) (lf 1187975)) (node (lf 12148170899) (lf 7305658338692754096160) (lf 12148170899) (lf 12148170899)) (lf 15772442819) (lf 3473785)) (node (node (lf 13745439023113) (lf 1035947769116541018) (lf 13745439023113) (lf 13745439023113)) (lf 69823350956079) (lf 69826572574827) (lf 1026920779927552054)) (node (node (lf 12953329821) (lf 6493992579054663139336) (lf 12953329821) (lf 12953329821)) (lf 1035941177349128326) (lf 1720444884563640382) (lf 131949449314315))) (node (node (node (lf 11074183301) (lf 864790089333997620) (lf 11074183301) (lf 11074183301)) (node (lf 6936768500368374268044) (lf 5903651739295679725588) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 12618104422856248672278) (lf 3473729)) (node (node (lf 3288473613) (lf 8855419045659984740416) (lf 3288473613) (lf 3288473613)) (node (lf 846777897163571348) (lf 7010555471708161441828) (lf 846777897163571348) (lf 846777897163571348)) (lf 127008828350631) (lf 126452897726475)) (node (node (lf 14698143899) (lf 1080990362862747750) (lf 14698143899) (lf 14698143899)) (lf 175926222913568) (lf 1080995317913796782) (lf 126450682888203)) (node (node (lf 29140078338083) (lf 8781442887394336833544) (lf 29140078338083) (lf 29140078338083)) (lf 15772278987) (lf 3178761) (lf 119852807815192))) (node (node (node (lf 79791760533807327459983364) (lf 8855419039062914973748) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16040468655) (lf 7453376399873705295892) (lf 16040468655) (lf 16040468655)) (lf 745501) (lf 3408215)) (node (node (lf 1543675923) (lf 1035947767908483144) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925158) (lf 891813892698193962) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7584129097) (lf 1026906483658555403)) (node (node (lf 103914386186381) (lf 828743704423596040) (lf 103914386186381) (lf 103914386186381)) (lf 5033746499) (lf 974899) (lf 9329115222)) (node (node (lf 125906229502117) (lf 8191264170624869285896) (lf 125906229502117) (lf 125906229502117)) (lf 15906414733) (lf 3162391) (lf 128650914381848)))) (node (node (node (node (lf 1138821) (lf 8855419025868775440412) (lf 1138821) (lf 1138821)) (node (lf 828759099600830600) (lf 8191075021639542636556) (lf 828759099600830600) (lf 828759099600830600)) (lf 16040714439) (lf 3260711)) (node (node (lf 11611021453) (lf 1080963973643829302) (lf 11611021453) (lf 11611021453)) (node (lf 16174817457) (lf 6272613645666841002010) (lf 16174817457) (lf 16174817457)) (lf 1859683) (lf 3342703)) (node (node (lf 810733704834072708) (lf 1080989262411497558) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1581245) (lf 7674737355146901635140) (lf 1581245) (lf 1581245)) (lf 16175177963) (lf 98961818288139)) (node (node (lf 14966579355) (lf 7305604282303086018568) (lf 14966579355) (lf 14966579355)) (lf 47833655337027) (lf 7986798647) (lf 1080990363466727526))) (node (node (node (lf 1409359877) (lf 94566053756972) (lf 1409359877) (lf 1409359877)) (node (lf 1417261) (lf 999900281742016524) (lf 1417261) (lf 1417261)) (lf 14698569923) (lf 3473717)) (node (node (lf 1302667) (lf 1053942376416755766) (lf 1302667) (lf 1302667)) (node (lf 1466531) (lf 855785095008075808) (lf 1466531) (lf 1466531)) (lf 1603336999258325028) (lf 3219847)) (node (node (lf 1261021641035644936) (lf 1080983765792981082) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12953575607) (lf 69826438324271) (lf 100064887242806)) (node (node (lf 2885984291) (lf 828753600028393480) (lf 2885984291) (lf 2885984291)) (lf 5436416071) (lf 17248952513) (lf 85769960259608))) (node (node (node (lf 73735) (lf 98961818452020) (lf 73735) (lf 73735)) (node (lf 8707709974640019669132) (lf 6272613642368306118676) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 6376087627) (lf 3162439)) (node (node (lf 3288604689) (lf 1026926276210622528) (lf 3288604689) (lf 3288604689)) (node (lf 1499191) (lf 909828290805055524) (lf 1499191) (lf 1499191)) (lf 1108016365720846502) (lf 119852807421963)) (node (node (lf 18143888236565) (lf 131949852033136) (lf 18143888236565) (lf 18143888236565)) (lf 106115691323553) (lf 1076488969238724782) (lf 131950724382792)) (node (node (lf 10773132750418740527108) (lf 936849886690279432) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 129207314800843) (lf 3293449) (lf 131948912115736))) (node (node (node (lf 1138699) (lf 8855464075059188760628) (lf 1138699) (lf 1138699)) (node (lf 12819226791) (lf 828747003898052630) (lf 12819226791) (lf 12819226791)) (lf 69825364451407) (lf 3391835)) (node (node (lf 10403094675) (lf 1035953265466703944) (lf 10403094675) (lf 10403094675)) (node (lf 106115288719541) (lf 891813893100847152) (lf 106115288719541) (lf 106115288719541)) (lf 61030076604459) (lf 810742494416699403)) (node (node (lf 846764701413228692) (lf 7674512142180183867400) (lf 846764701413228692) (lf 846764701413228692)) (lf 15235326147) (lf 2023651) (lf 1080983766665396314)) (node (node (lf 10847144907794593103878) (lf 828743704692031500) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 129755929673868) (lf 3326231) (lf 8412490002516081475612)))) (node (node (node (node (lf 1138823) (lf 1026906485403975708) (lf 1138823) (lf 1138823)) (node (lf 101166882259080) (lf 7453232280287582666764) (lf 101166882259080) (lf 101166882259080)) (lf 1712335) (lf 3309867)) (node (node (lf 11611119757) (lf 1080963973643943990) (lf 11611119757) (lf 11611119757)) (node (lf 3691421747) (lf 7453250302382673575962) (lf 3691421747) (lf 3691421747)) (lf 7181492323) (lf 3391859)) (node (node (lf 47832447000599) (lf 126452293746774) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953559221) (lf 8191291226307494019142) (lf 12953559221) (lf 12953559221)) (lf 16175177957) (lf 1080962874132037643)) (node (node (lf 18143888220177) (lf 6493974564656153624584) (lf 18143888220177) (lf 18143888220177)) (lf 98530627489893313900199942) (lf 25233924214) (lf 126451891093515))) (node (node (node (lf 4630618117) (lf 8855464070661142249516) (lf 4630618117) (lf 4630618117)) (node (lf 26941055082509) (lf 7674728317161321299980) (lf 26941055082509) (lf 26941055082509)) (lf 1613973) (lf 3424567)) (node (node (lf 1433735) (lf 981890277923422272) (lf 1433735) (lf 1433735)) (node (lf 169328347856932) (lf 7305766425083811184672) (lf 169328347856932) (lf 169328347856932)) (lf 1062975421309026468) (lf 3408255)) (node (node (lf 10404098780955983101962) (lf 1035953267077333092) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 106115691372703) (lf 132507192090855) (lf 1035933474257109003)) (node (node (lf 11476967587) (lf 7453232278088559411208) (lf 11476967587) (lf 11476967587)) (lf 44535120437257) (lf 3227907) (lf 1035926877187244056))) (node (node (node (lf 1122439) (lf 1053941275965325364) (lf 1122439) (lf 1122439)) (node (lf 4228259887) (lf 7453205263087864905748) (lf 4228259887) (lf 4228259887)) (lf 52232909840411) (lf 3293511)) (node (node (lf 10805715085) (lf 1080969471739166784) (lf 10805715085) (lf 10805715085)) (node (lf 11437512784544503578646) (lf 8781442903887011250214) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 9076870067985174806694) (lf 131950455947288)) (node (node (lf 2214830101) (lf 5903588682303826657288) (lf 2214830101) (lf 2214830101)) (lf 106115288670369) (lf 132507192107217) (lf 9060728904)) (node (node (lf 15369281699) (lf 7453340364479616499720) (lf 15369281699) (lf 15369281699)) (lf 15906513099) (lf 3293453) (lf 8053768216))) (node (node (node (lf 614411) (lf 1035926878395613236) (lf 614411) (lf 614411)) (node (lf 35737416622125) (lf 8191075027137100775446) (lf 35737416622125) (lf 35737416622125)) (lf 12913148743045081579550) (lf 3514795)) (node (node (lf 12013723795) (lf 125352782102600) (lf 12013723795) (lf 12013723795)) (node (lf 105565532897460) (lf 7674737344151785357360) (lf 105565532897460) (lf 105565532897460)) (lf 1630361895557480490) (lf 94562832187403)) (node (node (lf 2214846491) (lf 5903633718300100444168) (lf 2214846491) (lf 2214846491)) (lf 14161633475) (lf 1859763) (lf 1035953265466703883)) (node (node (lf 15503581351) (lf 6272568601973985820684) (lf 15503581351) (lf 15503581351)) (lf 5302214727) (lf 3195163) (lf 8412535038512355262492))))))
set_option maxRecDepth 524288 in
private def p18088 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x158414d4bc7832206ca1bec37d06f6160a2f9c2d901de05fc2f9812086c70d8c1ae85a6978b102c1d74bc385520b325a3cb4704812f061b88b7e86b30d642d34bbf8a36144a5dec63d06952eee25184b897730d1418e8bb88d3700d434d4bb985620c4a5dbc33b01912ce60cd8b38976b12a428945418a8203225ccc4190d592ce613d8b389727128c2894b8f8952136a5c0c5170a251a6e34d806c948313245204b7f88160e9a35ec2bf0c66192c1a546098caa182235cc02d03e51ade0cd869c8d6b0db42f146ad84f61552129c19901ea04aa127c2530b4a093a352c51b0b4d03fe01680ff059e07ca2e9c5d300d91a8e30e806c821300dc084806c8d3f147412a43778ca60d321bac37706ea160a34ec27b06891a6e2e885db01190bce2ee808c85db0bb42bd82f283f307e45cc83a0850b01e4142408f80f2023a317c05b0c5d1a5e02d8b8e8b7701fc2dd469588022e4a349c181170101c602b807080db015c036406f80ae01ba0fac05b03e9050603d8140828701ec0a143a180ba0e82045c07901150f2e03f83ca873f01741cf43a380ba0e8a0fcc05b03f1049602c812482470164091412180b204821e4c07f0791023603c808c8bf71ab42fd46718d5a19c231fc6ad0c7d1a0e35686828c471ae431146078d72181a009c6a50025184e35286128cab1ad434f46538caa194a31dc6550c7518a632a86288d1f1a6c34746658d361992342c69b0d0916fe35e85be8d131af434446478c8e1a5a33ec6470cf919ee33d86948c1f1a4c30745bd8d6e16f2308c6b70c2115d635185748b7f1a742ba40138b7e004a2dec5bd002505fe02d8b7e827f05fc09f4b59810a2d62138c08504e108160318204846b021411a412b80c204aa03ac05f00e9028604080a082530184094412780c2049a081c0830205054e0418152875701941d543ad80ca0eb259ec37916792c960318b2497670fb42d34bb18a4a169a09fc07b01e2055c09f4b9f895e00ca2f6c03701a62e7c084c5d10d6e17b40844baf848a2d1e31b86278d36189a52fc0d3173d28562dc8b4693f728540ac815713f5285650a815b14bd2eb62dc83211665191629483f0875f01941d745a98b52167a2fec31b0621179e33d86448bb31ad42fe41f780b607da055c5e70155023e2ec808e97570a240644b918516032232bc6570b9d2e3e5c780aa96ff098c5bf46678d6e199a32dc08504d603222f2c0ab1722048a2f0c0ab0bc2179435a86a50b9e196c5d5839e87b7021c1ed4bab800a01c2006c2d9001918762e9861c8b77034c1ff85ba8bd717ac0554b9d8b560cd25c4c0ab0bc21ad42e780709703015c09881228b770eec02b85ba8d3f1784055462f970207da316c6b90d3e15d230cc04f0596045a2ebc0570bad17d62e9862e80e7015c03945d7807201b2006c0570bae19ec30c81f5001a000c5c445d780ae175c2fa862c971f2e3c0fc46438d26190a2f1c0130156178c2de46618c8e19822ecc5d901551b1613785648c3f1aac1a7422780fa089a2efc61f0cf6177a125c08101c2092c5ce46ab8cfe193233bc6b90ced19fe35686aa8bd317a405546738ce619fc3624ba9825a0b025bacb75057d1a6606f8698971b03745c6461b8d6a186a30ac6a50c29174e35285d2973f016c5cf4ba780b202ac5c88124974b0dcc1fc4ba380f208fc0474ba1808a2d125cfc03700d9176e35b85da8c5718ac1434b9d809602825c7cb8f0c292e5602d8b948bb3178435a85d8971b020402180a08b83179405545bb815617842f285bb0b82173c32d8b8d00e12e6e352865a9733186433d865e972f10442424b95837207da5c9c36f08920e8a316c06d00020482142c08b050a176c35b862c8be31a942f84b918be22e3e35285e4971b00141d04b8b871212e234cc08102e21a622f7c6b50bdd180e34986028bff1adc2ff46578d6a195a2f1c6b70bc5185e30186930cd5182630481a48be717cc3498616971304840368b878bde1ad42e745c38b8618625c2c1af09292e0e35f868b8d721a2a5c0c6190156170c2f44b7f837207d2315c0ab0c561ad42f04699809202822e3c5c70d312df623884948c83105424245cb8b96190215ec105039a0af235dc58716f217362e686ba96f702541fc4b798b0e16c25bbc59f05822dd635486338d7218ca2e6c5cd0d4e167a5b9c27d06952dc619385a696df16541cc844c96db0aa41674b6b820a0b025b4c5870b3d07060e0803296cf164c2d8463d8c9218d635e863c8b8b18d41a685c50c992d9635d86bd0c612d8e14f82c08d43047c16f45fb8d4215d22e4c5c90bf519d635e867496c3171431f82de8cdb1af43364b5f861e0c4415b823496bb1ab431a4b5b812a06b40bc4b59839209d411a4b57823e113a138c27104692d56292838d07e12d4e28d83d507e12d462c9832d05b92d3e1878313010a06fc1398234969b021c207837907b52d2e17e831f05992d2618d8312968f0c842d343a780ca0e9a5a2c05f01ca01d25a1c65d16831a4c2f94b3f86320aac16641c38176030401941c18382070c2c14b3d80ca103c1d34b3b8636211a59cc41901910ea6205806506e20ea259bc3290b4d2cd619185a68d031ae43404b338a52169a598c5af165f1a9c596c6bd0d752cae2c5859e8207040c0a94b298b1a167a593c433086a00ca592c1c504e20812591c2830481) (ReplayFast.packedGroup 6 0x3272651cc7f12f2019402f89e9077a10fc4f04c7f878225e463f8487087e01941e183bb162d2b0e56083b9158531fe03283bb087e2c62539c3b313a525e64bc806500be25cc53983c314e129ce4bc8065090e29ca4bcc3bb12f11a6e0ac869a92f3017c4bc805f090e31fc4bb4ca180f201fc4ac83e512e9197632e8b9b168217040038122990f008400a8c86993f128425d4c9d887e278e1d989e2993709940064c998b6e316264bc6330585325627886d889bb1e74278838d0ef9136626e857709b12ae654481311571324e1da8b0c82eb05d40504a99878627520adcc931532056c5094c9382ba055c505456f8ae615bc2264c9180ca018453e812f14b9323e2c385ac991b0f542864c8b8a52027c1fc4c89836a31aa643c2c9063a045a1a8c0bf017a0d441a24c858b6e148462c4c8396162752640c06500be0edc4ea4c7f80ca017c1db897298eb018402f8c7498fb0aac1674b0b87720efc5854c7b876e0f0c4f546bd8a4e169a2fac29f0d790a1e2fa828698f30cac17a4c7594b631d44b7806100be31de096898698eb018452d805f1341296e52d81310266292252dca5b025e29ea547c12f151d26b6030805f132626b4096897898e70cb45b38c718696194c36347a386521e8a637c31d029605da636c31706d12a2e032806100be2a2c4ea813115751756031806105520bc2037c4a109b500162ea865d07720e7c002806e98d709743174c698562037618d830e8087010c06e8074875f105c1d74c6781e2056c0a04b9d8e7e0282134c45f028506360c682691739022e12d808a98cb01640c585e898c7037c0b480a08ad70e042c145698ad216842b54c618726013c25f4c5f85f60d9a62ec12705e92f9e18b8be698b70f1c27c4c59862e169a62bc3d507ed315625084b898a7168424783f8976b0abc08682d2961f021c0428bb493b72c3c4ed83b51625314604080850a4e07bc12b4c4f83c60b52567c087010611aa548c11f1521295e28985150a2e1552528c53f0acd27d629089f48d0b1a1431b424f83ce093a523c29f020e0b02516c081010605ea11cc23d047228b250dca1b04762b3a4fac087010210941fa49f3810a29444f9815902b6295a4f9ca51010202144fa815714211a8652289f302b2291a2ccc5990d413136043808317912a5e37a846f0ef5294604080850106281c54b815d14a12f5601a83ff17a92d865b086c098970b7c2e586b2989302040418178988f009c05b812a988b17ec36041c7838e07242c14c438b0607241894c418b1e16ba61fc191019130f61f185a69877105c1d64c3986be0d5457e4c37808e01d261ac4f109da240a619c4e709d6138c47d4c318a62243a5fbc49b096d2f4661680c901060c4a2efcbf716510b865e8839e85b70b6c2b782e0811708ec04585df044d30be29284b8985b021413980c89857146c28745bd8b7a17422f2c0590bc9187630e8226985308ec613c1b9044d30962558c238b36160a148c0b50166154a12ac291064214a404b82549823064c07e812a8eeb10541d6440f881e1dd2603c32b04420c32601c30717712f9e19b82b1061914d623b85350b591e8e04f817c8f3f078c16647998a5e16ba3c9c27306891b3e367879e8eff145c2d3477586f20eba3a7c51f0ad91b3e367877f09e21d3a39fc31d0b4d1bc60a5846c8dbb0aac189446188ea1182367c6dd180e1aa4311868b18221b3c2d3831d0de211bc3ba470588621102367c7a300fe01f42dc85b50e7e1e6427e879318461c14367807700f601e403e8c03045a1bc45c9846f17cd308e03c807d17e13086249817698231e8c03f807d0a3e14646088798983f027c0a5817a982f161c25183d508ce305c28647758eea3076218838d0881306e2db82970acd30662da85a6982f14ac23885ac982b0a7c19682de97cb0c7c2d342d185520b425efc31f059d1d9e0a5871d87aa11b236ec7a30b0e1c742cf86f10ece1dd4218810500f601fc03c807d0d521a9c30386230d162cb40b28bdf0dba169c18d8705048a090c0e68be507aa1e4c5ee84ff0efe125c606c38d097d2f963b387750f46161c23384710b620d245f246dd80f2041403d860702ca16e439f81a10db91c76089871d0ece1dd4218810500fe01f460386a90c661a2c1608571029613fc606846c8ecf04143d1807b00fe11bc37881130e3a301c35486330cee0b042b9846108ea1d9a609c22d169130463c984fd8a5e13f2607c4a30a1930361ea879298170f542334c09829611a2603cb690f4530162db829706d5300e251809f0b461684116851304ae281c1e981f103c205240194bfd97fa0b02600c11108812ffe25384a500652ff62b7859e97f710c42334bf997ea12525fbc6ab06992fd60d681a901912fce08982d297e30a0c1214bef885e11825f6c52917d70c6c2d346298c5209125f4c22d0a1d2f9e1ea877497cb0c5c39f4be3845a0c325f0c1bf04692f7e28d85250f261dfc5eec07f00fa07da5edc28d06c92f6633f859e83ef126c27f400980b6197c5cd85c30b8200240fb4bd786e20e9a5d2cba507b52f561b783bb0742195e32b8070968701642248695168604925e9c4a90a190cce12f83490bd2179c1994bd18cae01ba5e7c52907ed118e2318102979b062416c8120972714645c94bcb813e05e25cfc4b1173d133626684d10b052f26218846c8ac3)) (q (ReplayFast.packedGroup 6 0x9740698a5f0316173c2f785d90caa048c23981410daa052c554417580da019403183c315ce2bfc58a825d01a63272036c06500c201b20b7c283069d0426084835f02dd05ce1e0895882df02fc0578521194d04261af80bd015e06cc06dc4930e7d00de05e80af0366124c0b985a6801b03640478065001a2aec06d8ab50212019401b8a13019605bc17980651426032c0828c9102e905be0328a130196018453e8063155e0414648803702b605bc55f8189193505be0328309156205bc11e8211155505be0318065155e06e413180cb0d46089a06dc08f00ca01840068a7d01de018c557810501b2324452f825d0b9e186c2f78bcd157e036c0b78a1302b60c246148ab082df0364006810980ca0f0c1e08ac507d62b0206dc06500c229f407781051922018c2f68aae80db0f0c54a400d82de003403680d9011e01840328a9501de04cc0688108801b01b406c808f02660344057806500c6018400a815502ba055c0b78ae7152a290c5548181014208dc006824b04922b7457985d7036a098c30e400d80c2019454a806315ce2bfc06d8a5f001a173c58a861b0612309c579416f8786036206dc06504ba09941318afd06122baa046c0af002a05bc20e406d81b6060406c808f00c2019409980d1006e0f04549806d07d6174450185db011905d601b85d281b70364047813301a200dc06d85d30c19036e06c808f02660344032806300c206940ae80db143a056c501817506020c0c51d85f3144d05d6032808f01b2036c0ae813f07d20f0451e413f891e169a06dc44b02e90366032805f011e02fc057806113aa2634077817f01b6269c0968181024617c430680d913d204fc06680d712ca27340ba83ed06b20934212829a827f017c0328061131a060409681a5027e05740ba896481b3017c0328061131a0604077812d024617c430685f70cfa02f40578021002a03640d2813f02aa05740ab8965132e02840a9852908a6169c24489eb07fa11fa046c15d019a023206dc05f00ca01844c680ef031a06bc248848b13d227ac366876b01b6273427884eb09e61d843b2876904221284134c5210975036e02f806500c226340c583fd00c626f405f80bd04ba036c5d382d705b20d144ee418d80c6019402f89bd00c2263405e80af091606cc4f5835f06aa12440c589cd13ba27a412e80db05b20ff43668ba682ff017c03283c513d2023c030898d01de27542d4811f025a04744d38493091627ac2ff85a70a520ff4031806500be26f405f80af0c1605fc12e826504ce273461c856113d905fe331806300ca017c4de80bf00aa008c05585c10c06190c30a817f139208d4282850313ce27b4134818d132e0c244ee4663817e019402f802300fa01fc4e489e70a0a08d2305c0bf015e019402f80db139a14841af829a8bff02f4057860a8b5316a4249806500be275405e80af0dc217fc2d3860b86b60c740d945a98dc2182c2da85a88c17023c02f8065134e0f144f480d9027e169c37085ff8a4216a627986de827f017c0328061131a06040778063137a16a40d2860d0c1617c42ff8bcd13ba0c0409f89968b53019402f815d12ca112e057801502aa107618d80a0878b017c0328061131a023c24889a7025a121c4f5844b00be019424389eb083a1b8403280630cce13ac1c286db078a136433186650a561b9c59686af0b5216ba4b6c38d097225ae2be84408013132412e80d700120e8c005801118d51b664d289ab0762269a199c97712d62782047c6d90666019402f808f0abe27844d3849112d70ef44f4455f80be0ecc4d2849112ed100603c825d019e17aa047c6d90666019402f808f14e62752047c96b0db20ccc4bc806500be157c4f0808f12e505d62478bb2811f019402f83bd13d2123c047896507da169c6518174811f017c03283bd13d2123c0c180cd007e023c64385a6811f02fc032805f00aa008c294851b07be08d44f389c90802098c047823b047a273410889b28abf0ccc36c8979033a25ac238806500c625b42d0849512e2132422487650ed61364279855f0ed125b64bc83330db225b42d3848f12f611244ba497b80c2017c4c583b1132125de1db89e292eb0ccc36c896d0b4e16d4654497180c2017c1d9898a92db017c1d98c8712e125ae36c833300ca018c02f89bd076626ea36cc3c107760ccc03286d912b30f0c58b46d980ca0ccc1dd80611526124456081310dc2199e27584f309e21b6c36f86d90797147c62a4333887e0cca1b0c06100be060c0c5897e866725e41998a4b06c20eec0c58403018202fc031805f00aa25dc4b68ca107ba0fac2128491099225d44ac896b0d2a0dbc06686591736199c2e083cb04ce13d42a9897a86c3017c03083bb12cd0d661b0835894970edc199c06500be0ccc21f8a71078625ca34dc531065a3102199c979087e01941f4848f0b4e124452e805f00ca25cc0308a4b03160f741f5842514de27e403f84010d36294c02f806512e603440308a4b00c6299405f80af00aa0c5c18d8301053629b453382d906651a6e098869a995b04c452e469b81a21a6a655c44919531da4279876a994f14a414d4ca3804200541928329022d2e561318b94993b06240064c7f8a46169a0bac0af002a05d24bcc97900ca017c63f8c9d090e27ac1d9843f13c932764bc8c7f193a328a652c14b05620c3a64ec05f076e) (ReplayFast.packedGroup 6 0x267e2168573133d26ee63885ae935711d464749a98406269e26d84d7082f105c1d349a58186066c5af49a38a4a1cfa4cfcb6b08812676292834f871a1302121c31d0c4a19341a5834f06560674186817d0442022412149958a4a0e3462a424b97ce0cdc1254991857e19be319866e931b263427684f311f126364a084f1121117d614181d10be925761c68c2e8ed325743b4498796362c7c1da89f092bb32142da843108d2053c12e852112b926162918bea8b8b041c0d085c48ed332143b44983914e234419689389303166c256858292ff01244bdc0e1014125c62be857912e125e604d838f07f125de189830f04e608d24bac29f16ed24562c3858b12291da629085b50e7e1da24b9c1050ac125c610184de8ed32fac3b449598afe0c323b4c5210b6a10942a78769018a25624b2c63305860734260495f967a1362342c68517ed213e278884e92bb10942a781b301d215b24acc0b5081206cc2a7490385620d0418641578b36055a480c5330cfa2e0c62048f785620c523b5c32d0be91da61ed8ba5003a037e06f8b9c8ccb08043324765846a0c323b0c6c50c3d1cee1958b728dcf091c0b0834e8dc30a5c1b246858d0a0b0a362c6c50ad91b7e63885da8db70ac436ac59b05e1198e250859b0cc51b4e06181b28d9b074430dc61b1651092e084824a8d93109424a46af884a159214cc29917211a8e0e8856b853e0afa132c31d04c90dfe1bf856a8d2f327c26c82070ad11a560e882c28cfb127c29984f88ccf0c5c1588337061d19962cd824a8cc7080426d45c5865a1712330c43902a211a2321c19d026918a61588c248c3f104c2ab437786ee1b1a2cac88b10fe1654431461d85620d0c186461b853e2dd22b0c5610b3d173649989531242255448585cd1295185e27684f110c1184e27684f11015183e1ed840907f1183606283448c1706842f645ff89da13bc48545f7871e30022f9c0090eb117be004873a8bdb0cb42ef45cd8a6217322eec61f0b3d176e2c9832d0b5d0e061c083da8bb3064c07e81528b8b17145b145d38826154a230c28d08c1173623a85cc8ba3163c29885ac8b9b0e6459045a98a62276a2cac53313b5158e29785331205158664b86a88abf11d4548454f8b6a12520d2c1a51211153602983f88a0b13f429784dd8d1e1b0c2d741f1872207c425f447f8a623102239c0090e2511960f384c088c72034276880a88c3079c12c445380121bb2225c44309b1111e1478258888709d42a9441d8a36305a07fc0f501fd0a160678284800b0354002408b819e022a11cc2391435023628e808c880300f45d143e189c630d21e2c42f08c10d8618e8c1e82ff065c0bf406d81c201b21afc32d16cd076615581d886b714646074359864a31421a8c19708c50c062838b5885e7012c0f94271829611aa132c14b08d21604189426383a2091212ec14b02b909365ee81d10c521a42125c2b105dd089e38a85210e3e1494277871a83b30c6418641c58946146425d41bd8b2a162c2c889508377166c1d541b589de13a4279893c834f0694483852d12190696298852f120106363ec84e70fa505d627084ef09da24120b5c8fd186623da0aec43108d1055e2c18375028312b40194123868a0c5c1894109838a09c2078c51b095e0f4c28640d9865216d463f40cd837a0812047c54d018e153a046c22d04a101b61248037809a0282006c07b01e606142f14009801a0eec03684870922018402f8037001a023c4bf899306c2042409f808d02ea00244ad408d8806018402f83eb011a262c1f0897d06da263c078815708be0f2430b81408013018402f803700da0034084813f0922121c4c9836112fe023c066815d0636017c01b806100c6260c00684c90806036405f80af001226040da8c890c5e261413383590536158c4ca400980be00dc030806313060034264840301b201541088985001209746358447088602ac34b82a5037615d430785cb034e0d2416f410987d225c2036c06100be00dc006806d076e2642077c5dd0c26076201bc06d006d03061d889f0806f023c0068037018204b42af40c1806e003402f89770da6121c22483b313c900de09180d9001a023c031805f034a063409780370182267426484dc8183018c02f8491138213242458765089227c201bc12f00be030401b852107d226ac2458cab13e1030602f8226806f04bc2d384c301de041403280630496136c254812f0b4e10ec082806300be015401b899d13560fac1ee8487084a257c4d489ad02120ffc34a818b133e19842004037818202f405780250922122c1ad81b3006e05ac1fa846907b5092e26180bd015e166c1a8824b06b606cc5b882fe8497018c02f899d1356268c1ee848703120b644d48b431359089e247849313550696047812d031b1b841c68c94830317342d6417f88ca054a0bac07b00f201f402f817512ba0c0c4b0417580f601fc02f808d07c22662084c0bf015e0d642d3831b05350366047810501b231d402f800d00c204244c383b909222a3a084c05f01b2023c097810518ea12440844123876e003206cc05f00da0364084cc8113ad036602f806100da261c00686d30892121c4ec406d8776003606c806500da00341e18491162101b604780d9001a124408480bd015e0194031805500da04bc07786c902ea0d540d9848b02aa0f0c5738aff163e))) (q (q (ReplayFast.packedGroup 6 0xac409482ff007e06ec0a2814b02d2169c2d4848707be0c144c181c903a22b6422b8ad6860b21a442687c310e2157c44541bb85620bfc08882b703e60c741888b5b021208d403a826b042d05ee1e384fe82af0c7401f830f029626940a2830d02122874088802502d216a4213841f048601d432d822f021f07cc10d403f821e17cc01f805c81d302cc0588344807f009408782b7022207cc21f832b056217d417f831d025217cc183830516b601d4096803f02f2055c5a185a1091e0fc40bd80c301d2174c0dd89830392074454e845915b1072641b8849105a157c3dc41bb90aa221c415886910e22aac445417b85fe300c1368277042d05c642181d110fd055e1828afd090a031c601403f887e0cac2fa82ff0afe15ec0aa81a9092205c45d28c03078e2d34136827b04ee137c01f8641120216540e88842825b16046268a9108d9043e012831d021e168424784890926055c0bd816902fa010c1a08343063a26944bc809517a204b40dd8441011e0e1c1f283ab083504b64bc8341063a09744d28a1d065615e42be843b164e0fc41e38b4d0ba604b44b885cd15ce19020ddc31d143a1a0a0bdc25d06560c744bb831302ee05e401881c9044210f421f80430b0626042c282e70376023c26e85cc82af043c244825d0926123c2d0802502ae05145644169887e05b46294157863a25dc3c981770062031421f83db07e1043e4ec831d143a169c08785f702d20d0c1a0833102f60c4c4d282430b5211041c38c3d07de055c0be808f0756122c20d8bf4934b1eb427787588b5310fc0b3816d092a2e5c1f9417b868217dc195831d04420c2411a8b5b152600c44c080750b0a0b9c0dd85a9087e0fbc0bd45a9811e13744a98955129616a448544dd8c8213742978533129919064ab891312a214b44ed4169804a0bfc0b48145143117d64228883116e254c2fa88dc8373073410b4169863a1e4c4d281a916b1043e18e89d9004a10cc218843d03720514564810f02fa2d0c04d84850c82070c20c89711739043e01285790afa10c40dc814515920d044ec812708760cac248848b02d20fcc5a685d3025a0bc410085cd08760fcc1e3857905e20804087412d8682174c5a683c7065604b417184df021f2b9c0874ac985fe28661a280b304da09dc5d141b9863a2d3c4bb831316b6006c1178109053601d410d412d908a24cc44188dd12aa24843f781d108ea04b2045c371075500fe5648acd14322b2c56981b9007e022a5d9c88709de218a5d3c49b09f101762c0831d145a01725d2c43f02e20fca5d1c21d186e0862012c31d0556044c16782fd00492e760ba890f172313944a64b178b222c5a573c90114db25342778904821f05d44ab402585560c7408982d3169e051416789d9143a043c573802514d92b9e0ee8ae696af11d45ab4b838b7206bc18e8b7d866e317a5bcc2fd18092dd60ce8b7c96e7301c55442cd95820b325b8c32d06952d5e2178b5696b32d0c0bc489f8b3e162c2c684ed113d2d1e2da8ab09687169c1f684949307234441e88a7126a260c2fa4a9588ea2a52351c42f0b7d15d642381d1110d11560e885930d462abc14f863b08aa15d257ec31d028a2692339c5910ce616b2547c5910b262282208c41117491ad62c98475085e047c3398a6686ef0cb41bb85da8d030d041a183308a6b0c740a5830f06720cec198c31d143a052c4bb8b5b004603241e6848104e1090e213841f019101765478440808311d421781d10b0e126c2cf85610d521a9c33f81050d0218b4596866d04862fdc15082a30a6a2de4226827f05020104198805d0d69050625581408ce31afc36086810ce22bf45fb4b3193b20c74186830f0212051462e412d8b2210bc19582e305ce16c458b86c10c621924338812c94cb12b45324b1b88662b7258bc66d165a10bc23a844f0b62046463c4b1582960c3a582c591023e0d7c339c673089d277617d86e18b6e1b82341cc251302277225bc68316ba0b0c15f81050ae212dc2204aff926a13bc4794afd87661132579c29f14792bae08f8a7a94db07740f482f914d92b9e5608b2715bb0e1c2204ac183ba07a40194abf868a09ec13b84d88bf70a7c2c985fa95770884184836904fa2d1c15f44fb8a5e299c5c184fa956b16dc558410f821e07a41694ab18a421cfa074c29b01c203a40bc46ab869a1aac59546df865a14bc36f412d869a0b0c096844e93b30c7401689d8955711d455542b9813605f2094cc11025200b415c8976896f0e1425b4aaf86be2d942b54a3d83a228f2555c52f05062c1226ec4dd1553126c27d4a95850631ca549cc4312ed2a461e889cc951f17dc1c389cc8bf318cc2fc4a7d8536086a539c3db07e529c60a58bc894df2cc42cf4a6d863a0aac50e803313d202fc1a281d88f270c4c3c9830e94cf14bc2c985ac94cb07f426d4a5f894212f2525c29f05bd290e2508c22947b2ebc15f43918a4a007404d83910c1d269605b89a48da30024368401f8106007c4f14a3b939a0c324f4c9e913b92876041802912ed286e24f852d09f5280e26d84d503fe154a4f4c0bf046922060c8817690bb13cc42e485f910213cc42f49e3861e0c4404289cc93c3020c042831093bb0c744e6803313b305244bb49cd856e0ae4019460f8c1e0fda4e4c28306950c0618683010b0527062c38b76937b166c10084a109ad) (ReplayFast.packedGroup 6 0x26c411c803d036e075a4d7c7b513ce166c4d749e78e6e279c4cb874293cf0cb44e849d586422f6a4d7c20109b615fc17745fd810a020c2fe40ef8e861ec405c80ad002e00a414d870d03e603bc14189ae932f0214041831706211b76042808306321b72171ca7313aa265c17185f7090b02ec05b848485c702e405b8085010615e42be858109b60b8c041808506290b8e1718122932f020c4cb808713cd29ce3d0878f09ca1d724f3c46b13ce1dea4b5c38d12d61002124c31b049209b41898195019129be18d8a61045628ea198c387091e0cc2530c03302a2278a35ac3cd0902119a22cc085010e2e4a204c38d19161ad42048a6107021162530c09f063609740a5848b02f11ab620986ac94a7039461b4a4d8f8607443f345678a8e159a1a8c59b05e90c2e28e84a90a1d0c0618583510601071e0e3823488b3079c29384ba832f065c22c4a4585420b020bfc4310e39040628e822d06220c342bf810102fe144a51ec525098127e617c8bc28aa710941f8440b8a7e2f4a1d6c40b0759086617d82010431131e2638ae5098a2ba2263c4c9098e2c720acc15913f108fe2a98b8f0aa9056652e815914a503be3c7870d03a21c8a067c03d047e03bc0674285806a0a1250ec27b0aa528660168116942b0c8c0bc49e793d6117c4f349e9878e119a4b4ca45026225a24edc07d00f6281a0c9c0fd0325247e28f8c1a850f146448f4279862e01740ec865b06c901c6069828700e1033613c80cc93b30c6416949ad8b1214cc2d649a5988a16c24d0c4a909ad0bde18f82f693230c7c0f582f693070f64233497185fa078c59f42f785ee2f0a4b7c59316c22d9a492c0571711110e2848442923f128c28741b984fa06e23cfc32b0f3d22ee25486c4914301844d688a114c204c452648a1825e04cc53f489f863a0c3a445c5b70efd21a619586ba90ab138c3a4403b807616f62de8070909b148c2db82930acd20ae2c1843d05a51e7e032806300c2166c3aac5850afe0bd237ec31b17c517562cd85d48d8b14745f444618642118235ac09f179d1a8e18f8b788d2716e45c241f18a5207c232ec52708c910062928c0c811b0c6c04640cf819e100232bc51b18ad14d6293853485c30c6463e401180b21972002c00300220ffc1dd8657073d0006098800507722d04349800f00020b82341c3250f3d19c60838b768cdf030c06285528c3f0e3428f85b5084a1b142b283cb09720fc4251861e8c83020404383f68bef020c043846c8beb103c5e283f08b9b168c2b6401f863a020c04280b701722ee400f45bb894216ce2cd8201134d16a62528b8a8b2b032c5ea41298b0e04a22c7c323035e05f22c2c59b09b5157e23985f30012186c3944535894e078425d41bd806605244f1412d837a04b227fca5b134231dc4b744fb863a306226fc38d07f113761c5843308810dce043837288b3066c18744578b46159a20dc579134d09ae135826f0a1d064e0c9812680a7014c25c437386e600ca0ccc2f105de06640934129837a04a2208c27b0aad0ede2c98c1486630f441f84147828e11a2183c58718962da2120c59b0482160a182c25b0b750ad61db8a98855f0ab4157803284830acc15a8032842f161c53741818b0e06020e4c42f08ea2dba0b4c09f07e903ee31f86c081f303e407d858282af2cb42d9412d8b12247a04ac51d045a0ca404f81e704ad017619c8bb68083147450a403f96e61e62012c41107e9008e18e80230b7206bc5be8023156a00fc0128041156a185a01fc02300ba00fa044c1d1096e1894120405d8b7206bc18e8b7d156a17cc044829d025a01740828095126622dc4aa89210fde164c5ab866f0581025657f8095151e055c24d82c109de18c43518922812b05a448940898a6a02244228933116e255449087ef03a2164c14f899116ad022655a8aff156a022441b8849108e20b435a87b881132ad40ab85b9035e0c740e88169151e022425b86c1012a13bc491409583a211d427785b111720cac14f830f15760c32044c15702d22a3c0e8849b063a10b421e817d01122d0c04a8471065616c433886c10bf622820b4c4ef12ad055e48988e91132243c35a87d8807f008c0128ab51765008e5a3803f00460ac40b4889f0d5218cc0ab829d16d60172096c5810bee052c0964023968e008a0dfc5870b1624920ddc5870b1a22ea020c4f109da06ec3668896804700fc0b4898d004606fc27884ed0376239c4788755008224420dfc4f109da23120ddc4f109da20ca0d6c0090df905a601f80250c2d055e00487290d9a1bf2011c31d02960974187897706262d6c57e8481004630b201fcb47007d04a62c7891c812b0c3411081ba807f04a401f85f300b900fe18e8129145a00fc187830d029604240e48157166215e4220838713d206fc117816902fa010c04a8a7c82d306b45a28a7c82af0c74094803f061a0c3c0a581c9004a055c0b441c9803600741c7809b046a05f4063849114e505a645b88dd12aa0cb42fa4157863a00fc187814b004a055c4c1830d044204a424d816902fa02240dd88371092211c416847509f506ee51e829f117213bc44c4169804a0c7401f82ff134a0c340848129145a06b45a281bb08820e1c0b489e883770bfc0848b2702d306fc117829b042d055e42a8887105621a44268871152a222a094c0250222055c15b81f3063a)) (q (ReplayFast.packedGroup 6 0x99c0fc45e599062c422f0c5770afe117a2ebc76917f5154e1c6865c852718fc16e40eb909a03ac14945318406072a026c883009a217a06fcb3d0c89013629885c3084a14842da89850ed2154c1fa804d01bd173e219835515b9170e2da86c88a6310942da85210aca220c238852b03022212102c205164a0c32296c52d129a14cc4a9452d8a5e14c44a5440592a2255c296895483af075c4e841f9880a132c0fc40eb881a0c843708c0501d6084a289c5130a1a09d42aa45bd8b722f922cbc233039509de5568a81026226da102c277040916560ca83448aaf18f416e41858a361cfa09cc5190309016611d857d0e39015e02c8057027115461e38bfa8a832e7c5c044f789de13b448943fb852a0daa000c3fb0001136e1be83a6899f02cc36944c78b723162262c52f1551127e0bc804902ed0c1e5ff81ef060d121607b818f02a5118608381350bf22d8a22fc37d0755116e17e82e0836b16d43bf416b82d606d422d84f109d624ea22dc1b508b6251222ec51b1919116e25981b517211166258823a88af1474116831b04ad10462908c18880710cc2d943ff8ad62d942ed43fd8a7e22ea149c5b70a460a4c2b643e18a8615021e4c4bd098215fc2d282d2873f0e3c220437b8b921ac21b7c4250ad90da619281e313f10d56017801d022d0d4e4138107110d0d3e14f8670857b15c424b838d08020af422043078a4e12fa182c32717e50bae06b862a85bf047c18342858a3a08b4289425b8cae0e1c11ec033096208cc11dc3d5177d08e607180a0844b026c1c783f682d314a40b442238a4e079c64f421384f630fa105c32306d105d6022807482d705ac1f08175121d07d604785550826144a0c3c3cf02b1048615589d880e704845c385d68007015c32a85c1124a17842e78615000601cc08f81f4830b128c25f415b899e134c2c141598a362f4a099c011073d03561e180d507fa2492095cb29116103be18d80ee82372ae44e9410f86f61102079c53f1341003e2f28011001e0e7a077cb49032a0c32065c1a106ed02ee4f883bb163d02de100821c815b021c0428b8080cf021c0428083062a1604236403d8a4a0e343204035839a327a002c00513ea00d401e875709d626543cd403d93ea00d4002878909e21d5a01ac00509da13cc273874b132a1d42014c52708c1003619381131459001600280bb00560e9a002c6dd010a00140068be70e8500364fa8347000a00f402b8067017602e405680870102021404187b1016e1c3414d828300521e84270878f08b21e9c2a8852d16062c045768aa3145e06dc1ff836f044608940658035001a2a1417588f68053005c014859b040201bc08740b78f6202dc3c784ef0eb902de29381e7193e0f22002c03d0e461cdc14f805700ce02dc043808100ee009c00b86e50256056c37a8117020e2d8c3188635030e265c07783550236292453489f714d603cc00240ef8656021c040808314b604cc0ac89f30d4203bc1a989fb030a04c41828a58830f005c0138117016e04ac05682ff036613fa0adc18702b5075e55b8131150d056e0ad831d13c1061e0aa803d0e6e02dc013812b00ce02e4040808500520d1c4cb832318920d541ab821d040a130c0c38aef15ee28cc12d823b0509061e01e80870102061c54685951401061e372811f0edd046e02b8087010201dc0418a77154e2824552811b000b047c1b780cb006a0eec00285bc8267019c0c3812f026629d20c3c969149d05ce1dd817281df165c16e82df099232b201ec03d030e075c38682130e86082c11c87a1007a11643d3818701de02ec042808311ee0ac420883130f6a1694299834f036e0a0c3d8420b84261d0c01e818703ae1c3411c87a108b21e9c05d80b90102021420185510f6214b41418aed145e273c11e820b15a1100e01e818708b208e4077851f069f02ec042808311ee0ac420884570625084e07780830ccd061e1a7803d01de08e43d084590f4e02ec04380850106081c10988f708221ed42638533030e13244f6434f807a08e41e4851f069d0f263d087b109d21d721d0c08501060ac45a4423981de198c01e40ef807a116405d80b9016e0214041823906560e840ad81230822160414e891f0f621cdc3d387b50f4211fc2cb849f12021afc316845b01dd056e05c80b7068905660ad8158874308e401e8459017602e405b8085010612841a281230af6280c171c51f193108e60428083062a0c442c08238849f149464f4239863a17dc54b41d78102021412741b795be1324580403d815a005c03a803c81df17dc3bd403d807a021404186dd17ce0ac45a489f501dd00f601e82e3036e13243d041b7817202ec05b8085010608e42ab81b70afe075a11cc0b90052081404389bf010a061c4e284c50f2a146c28841d782460c520dbc0bb0172021c0428a56830f26d427b89c4807b00f4242818705c6021c041877b0ede11244f7845d133500f601e80b9016e021c042808308da15e42be858109b608040914187830e31342424187830e02dc0138126830f130c17180870102020c4be895b1326263c22f8403030e0dbc1e486690cd62e6c30183a118ce0ecc4b3843f131500f6042808311ee26bc3da84c305c61cdc4cb8743065a0bfc04389df06de0ffc04289c70102258c39b82bb188e1b944c4811f0746196432f86110b862e544dc8209041a) (q (ReplayFast.packedGroup 6 0xaba121c00304850db60018ac086c7000c4e6435d8006278a1abc0030cb50c460018c2c8603000c5fa40c980060322019c00300650bde0018b26859b0c7406c81b500450a9e5f6818500450a96237880684b70bf418f828d03c6096a12bc529013e095a13bc89709da2262135c8c509da231a12dc667043e2e841b5423d86360c4211dc387071e018a0e9c0030e3a054460583d50a2e0c242a08511167210a4048c09107e906b611689590509040600184310a32128c0d681d302022e4c1ad846d046608c4181830108320544019855509a20e2c1c141d380060c740a58a7107b2278a0d6c39318c211020cfc00304b60e3c32b411b8b021bc2069c26b01c20a6a05fc0bf06121c7205fc51b07aa08ec28884a9173101ce605857d00e502f621887668127044c13b407387aa08ec184846a80cb000c34b89830065018e001871d02a208f202fc58300ab000c5cf403b80060b32010c0930cd1005628d8c588013034c03940038006005419185b9035e169c010800902260fbc3a540098042000c00a81af0be6002427f87128043000c17e847300120bec39485f300be0a340d68015064616e42d386cd00c9005602a800300be0054010803b022e1b4463a835706ba02f403185810da60c3a031c03b00aa000c02f80150042045c3688c7506ae0d8c1ae848b051a02fc05e844107c6119c0a9851b0885015636885f300060bec364800900761ca400486ed069e11ca01dc00305fa00ec1558bde8077000c17e805f0076264417b85d500c6017c00182970f5a13843c5403b8be61b24004859f0d4e1ac431a85c90e521b44004810500060bf418f805500761bb202ac009033a04d408f87448077000c2dc8009020a01545458367087e0cac36587450236166408f836d054e0a9409a8137033e00ea031c1eb00060a5c0e980630bbe074e27184ed0f2d018e001829703d61e1202fc1d30006018c02f821b043a073417d855e85a7146c2de41f98b6e1d3a0e9c00300c6017c17e821c80c3018416941b9876a2b120d1c31d194900e603f807b14f1000e0dc80090bde1b4400182f90e521d6401c8453034217b43af40af87be119a01cc0030072002436d874d000606e400482f90e5217bc3ac8b290d4e2cb43a9869b0ebd0196292874880c316042204039864e1042001c6db037200243a686d108e61d6417f85890b3e1a9c5968003020e1bb401c85790ebe1d1403087530c3e2152030c0090ba211c423a8c090e8d00e600487590b12167c35986530d4e1d141588060800706e400486db0e9a0bfc3ac85ef0b12167c354863308e61d7c16082a3053a15cc35885c90da2068c52285610d66194c353866d05ae1b2c031805f00aa1d14030857700ca000c3a38475090a0604227839d073607e429d811d0bc600e44e14065839a162400486cb00aa11c424484e70302113c22687530a7214ec08e839b04d226142e080130e92074c0d640038bde06e423980090db61d343ac82ff0b12167c35386b30ca61aa431982c1053a01842bb875f0d62172436881a30d9602f4057806500c6008400a825d0366114c08b88a1034211f423d8737026a297452a813b065e000a030c0090ebe17bc368806300c20bd458b832b0e8e0d3435d81a108e2097437646db8be600243af806300ca136429580090bde198c10b879f0e511aae082896a8bbf139c3be44e189c21e7216cc329013e14a412c4277891631ba0dcc5ef00c6018402f80090be61cac1c281b90db61d2c22986d1034209dc53d86ab0e520b642ef46db88e606e42f984ff8da213fc082800900c6018402f827715161d142c58b77053e1ca417686db06561d343af84cb042d06e639583850be600242f780bd015e06740d986ab0e521d2c0dc84728e97044c193874388821604167473780120194031834d0c9a19fc2c2859f0b121d32395c5ef0e561cdc0ce85f30d57018403182ed0656002435587448e6f13fc368843f0237018402f811a89ff018402f84fe8e57002439485f30bde018402f872b087e1cdc0ce84ff89fe1b4239bc1b905c211ca0dcc58d0b3e1aa4319806300be0a7c15f81b90bb91cae0048729017e02f4031806115c22a2416c8345160d1c8e18c84108deb160434b86e184660c4a188c22d18260c442bf82b103361a7436246d38862040a364c58b0b1a1caa0d1c1a30bba034c09d45ff8a4a25b2099c98d128617fc4a9400f801e002c09946a180f201fc506469f964e110234bc439086e00ca335c28508261b12334c31b045a1a7a333c325189d0fbe1f7817c8cc72ca459785da87af0f5c296465f939a1e4a296c48108d5101629684048cbb01f403c8a268adb16d4212856d07ea038401b4659845a0a1a2bdc57b0afe135a01bc3f5006e0fc22abc55706991956237886e8c8b1f8c320c46f0f6d18fe45f84f1119907960ed81e5006518f640784f1103d18b61a6864b0c9a18cc33f8bfc86a70d4c3f8462b8c2e2eca309c6131035121621784750899110e4f08b5e82030c6c080441b8afa106a011c4b3004500ae2098442802f00ac00b416782ce121230ac5191775102e28b840a8c2301e44ed41bd863a06f220dc437083503fe2c88b56803f006407f4017802e007a096c5870259147e159898086e3147c34b410f86e2043a2fccb3d17820fd213ac31713c5070602781c084cf09d42848be083f3) (ReplayFast.packedGroup 6 0x7e2038c0470a420c542b6401f80e2007c17a82cd05e20dec1a84369808e0dbc295827d07290b3603882cd05ea007c03884f109c616d41b7827d1186202409683690fa50e562ee85c303010dee5b486a7165a161c2da804706de1094295827d0b5a2dd42ee4369834217721a8c8d309d623021a1c5b5008e148421287610ad90c562958c5a85eb01c418b833713b90bc647f82e589d624fa10cc46f11dd049e09382f083e7145c29f856483ab16942e641c785ee09020a3c34106860322093c2a905ca049c07a82ce823314842b640eb822a106a023c5b50a421aba01dc7c909e21f1a016c5b506dd007e038802d01d6007c01d884f10a500ee03880eb003e10b459586a70cda0fec0ea85870b6a080401d8047084615a413e8495033a177201dc587085a01c42cd80f30a56151c10b832b072a0ac401d83510326071c18a40eb80e200b40758119040207540a381f30a56086402341f396d21a9c3368b2d06d2161c2cd821713560cac31f839508ce11a459e81930ea907561008471030214ac26c8415008d051e5b486a706d2166c0a3857b09ae136458b857d167a119c31f414796d21a9c3368b2d0b0e01c42da80050a5615142a3821713561134195863f08560e540a380c881d701c4016820101d607cc0ea852b09b2011c20a82198846157c2a741d596d21ac42e48587042e0cac10c82f503aa200c278881085eb1f3427887dc84330604238821706562da435885c90d4e2cb42c380710b3603cc4d5821903aa0bd427885d710090bd62eb88128433086427885d70f9d08662eb87e083e708fc31e82f5020e0684316832b0b162cac1bd81d481d72d1c03840478402166c2bd84db09b100b6100859b000a0bec14b80eb043202dc023802d14a61a8c0f9442d90ae13c443343fb90ca13c443d4369919613c445e433d88e2154217ac91b09e223aa11fc7e909e21f6a0eac1070ce2068409a829d07f5046646484f111b100b601682b305de118c178407182d601c408c801f0c5501c606e823f023213b40df84f109ee23143eb8b690d621acc08381a10b92194c2b085dd069a04ec0ea81d104be01c211fc119047e13b427888e6847f046427686130402166c08c84ed09e213dc5b486a708060ac43058341162e08fc37888f0823305ac06e83690fca235419e881b0342245c59586b30ca60d3419586b10b92166c15882010cca0bd417c811910ee041c09a441b821a00ca11fcb3d09b2104c11f436982d60374279836911c100ee158803b05e90da62cd858b040213cc460833d100e13dc3e881a105620da42ee832b05060bd401d8830872b166c216857d0b02161417a83950232114219ec16b067a08044a389170b362cac35385f31252106c60481a308e221a22f9c94705622c5a19ec20109e60014321832305f616e40d7836706d60cac19e833f052a032427b88e10be623b423a86ba8c8713cc100859b09ee23041b4832b0c170ac42f7889e8be7106c35a45ef83260bd22c7c2030b0912d619581a288c70cfc093445b821600ca0e0c1c108810fee08c835086d32da43598653042e05062ad834a81bb0cdc17d86648077064c06e401f85f22cfc0f4836906320ac4002859b04020bc400f803b02820df42c242778b0a0df42d9426b84ee09ac04983fb0c5613b422d86cd1065116e5d6809287f70aac5a581dd03d213b44b8800505a6008c17b880b08de0b6447843ed8a36131a1f1c43105b31ad42dc86dd05560c5c5a582fd169e053c13c81b183620fea135c8fb09ee024c1358b69100e224435386b1165a172423785b9098e23b428d843111f2299c2388bfb0fa20f8c1ef88e10882125408f81050c8509ae04984f716d2224447d86a90d4e18cc596819110b60a7c160810503ee23e453384c70b1e11c41f6869283ef16e40c241918226116a049c09304d62302049c4f7012609dc2ef846309da182c3eb409384ee13dc16c809309da18ac13581f711e206445b441f7865a0a7c27684b511cd06463538b2d0d521a2c319814b002e0c741af847118120994138858104420f1c58a879303ee064427f849f020a000c5b1804c8127024c16c84f704ee13b413588f1065a1aec23a88e685b313dc13b88c1065a0b64476825d08e21aea16cc27709ee23042f9885b11f605ac16c8831050617bc63942d9865a163404f865b11f214bc3cc83ff0d8e073432982d904fa2dc232dc8bb08ae14ac0e683fe8be713dc13b88c1065a024c47686bb0bdf11d44704093812609722f1c53f18350dbe290836e8bbf201c460860b0fa1170e0ce85c28bab0ca45e545c388e2170a25ac59308ea10bc25a45d1823e11d44b744b5934a12d4557420b8b7206bc105427784ee224227bc8ff09ee24422e0c5490a9603222dec58d10b20d3c3e7458383422baa2b9c46f11e5157e05a80c5036515061ef8bfa84af0ca412b44038afa100a27fc19511010e7614a839c89c31fe43fe86cd0fe9000e00186f4890b000c34f447380061a5a0e0c0030381079600181e484eb000c13a44538006197a075c00301d50a660018298889f000c2a0430780060c1a226c00317f10506001814087c3000c1f042138006084a124c00304910fd60018a6e8483000c12043ef800629821dac00317fd0e760018baa8737000c51d4279800609e20dec00303790dce001837280bb000c02e42af8006))))) (q (q (q (ReplayFast.packedGroup 6 0x94c18742a9856a139c276893e84f312bc0ff41c3895e0da40e1855483ff0f4c5df41b18a3607d20c8c3d3172503461f8840f02e50036006811301a103b60c882fd063e03b40d882d483570f4c25483830556056a093c19305d9048e28d83f681db0b4c59f80ed063e1042076c36d03d605ac18f81dd0e86045409386dd055e03b421e89710246087414482a9167a0e92091c5b903ba09e4163831f040e07fc1b583650356048c16c816684f308d405980c3018e09e2076c491063e16e41b580ed06ce1b7420f805c87871fc427787e6824f25c40f583c3024e05aa1e1c10917cd0b3e3ef87e308ea1fca0d3c3a5167a05ca025c1a700950abe15782ce877b15e41c143b7967a105c28a43b584d61f620e7c08b039d0cfe19f8c3a83eb07d428740c193ca03044f543698a1e14440438054867f105c268837c85df00c41d342a9895613642e98382824f0c7c154859b05de0cfc154859b024d069e0d3836887630f0c1e08a3e874b25ec1f9439b8596110408785790afa0eac10489a681c7038c1e183bd13a50dbe1b784ef07172464495847512910dbe491893508ea255a16acc3700ea045416a41b18b7206c21b6c43f05c10d662f283591926275a068c38701a10b3e07582ce86d3158c488435996160ec44e941a59626132457140e393ae0f04586404b834a243201ec96b007a0e3429284dd0c1e012c2428535014202d407183db16a90d5e180849e855b06f41568032864b19543fd40d181a20b3a183c11102160ed2156c14909fe114a0afc15f02dd08de0e686aa80c30c945da8307022a0182068c5810559009e01382368003034400041ad863606b21a8c07b0d410926040824884f31b7413c434f8b1a0d3a0cfcc4d033d0cc62d083308667019c1f7430786b20c1a18ac5fd07e90c164f0839a85eb322c294813e812f14a404b844685e304fc1fc42eb8486125216fc7ff08de228a156c2ad01d60e7c15742d186ae0c32146c1fd051909462d085a304a10ad64a384e3129d0a3611581ca84df15e42be8a0284b7065434e423f8292079211bc31b005e00641cd835d0452053406441bb8ed211aa037c2ab06322cfc0378595169d01be1558319167e2f84186403b837600ec0b5806f031b07ac4ce40b786520524610406f837608dc00e826b038208dc01d81bb031a02dc07f858d069e01ba11bc03b09e213ac11b80b70c3e21d211bc4eb09e613c401d81bb127608dc0e0c38d038108de0dd803b09e613ac410801d116616341a787ea83772d1c10181ba842f148c1c68464841716341c685ff020a10620ddc03b0685063640484e7101503fe00e889309ce225a01dc0ff044603fc01d801d040609aa07fc03b003a03fc4ca826a81ff26542da8ab10e46321401d801d01fe06342ef88fe831b00ec00e80ff09c211bc2da803b000a14842b6804706de1da42098299090616f207fc891112a226c24d8b690d521a2c038403b81fe088c07f803b09e613c400e89410376235445687830f0e08dc0c689468377007445681bb0b720a343f2825b10ee0a7c1a7881b04160cac48b82df128d03fe4ca8217003a13cc01d84f1115a235459486a70cda08fc40d831d0fca245c13782ab060a2d3c0a580fe84df007445687e5023e235459486a70c6a21dc1db8946847f1f940d085ed128d085e01d84f309e200744ca88ad042e064443b81af0fca16344ba859f020a1a9c637866d122e03fe49480ff128d085e01d84f309e200744ca88ad0fca1634309834f08de21dc1f18928807700ec101c5b5130905ce0b98332839f0ad44eb83bb162100ee4ca8b470e46321410184c309e216342cf86b30ca61a9c31a8b2d008e14ac01d8217069e186c0e7881e842f214c33183fa807700ec331823e840713c42da801d111a22c42c3836883b30c640ec8b4f032a2afa0c6c32d0cc6063435d41cf853e20443fb86ef1002073c33185ed06be2dc45a8840701ae11f4635418d8a6e06320dfc4f3128d063659486b30ca6198c20385ed16e2060c175418186da04820bac0b303fe2e8a00fc4a1000a16a425c89a70406007a037c18d0fad007e1c582f4803b0074178801f00de02dc096c4030c5216ea037c2f903d60b4421f806e816f02dc273885c816f2184275887c80df07ac1a8401d803e0e340df84f309ce007c30a801d00de238c48381a7042e06041958475034623ba037c01f037e13cc2018315148611040e6829d020a27042b0858b11d5007600f806f037e13cc27382f1003a2024096841a80df007c1c681bf09e6105400f401d8c2a00142cd84a1040226f420185b3062a01bc148866f0a3e00bc00e83a501921214137861902ea02da20acc2f094206320dfc01f037e0f261c68614837f06fc1c6801e837f0bc40df84eb1212239c488853316d20604354847108ea1a2c4788bfb078e19f20dfc2f1037e10541e4801f083620840e0c5250bfe28f408581c08837041c20cc561039a28f220ac3c905e21fac27587d687930bc400f84a1080606fc2d98315071607344b98440872b16e459a439388e6119a0f6c1eb13f1077e0f681df00650dee33e847113d10d4600284bd0792129425380ea862b12842cd800514be0e4c1c589a9038d0bd62508393038d03160628419036612520e0c5a9000a12e42be857703810bc630f801e859b0e4c1da42978852108406441f9852e) (ReplayFast.packedGroup 6 0x196411681f104f20c141b1827b00c907d62dc8bb083df02641d541ed949a1ee205dc3370b720bec4ea80ba83d711c409440e38456038a060c98701820ee41df8b1883d315f40f882f68117103c1d6808b07e107961cc8ac6806f149425180368177131c28d80ba824f128c22e410f859a042204cc355021d008615886fd18260d0404c8127051e008204cc4af029201540f2809908ad04a609485b083bb0ac437e41cf967a17e41fb4027828e009a089c2b10225039e18e851b12f205f40dc402b805616d4073417d8a360e1c1e983f081a7026c2a6402b800a00ac04f83290076146c59b813f092605f2015c1d900760014259826b0056146c00682ff063a1cfc09f849302fa010c069402b8a36036c00682ff0a360c7409f817d0086073c015417d87f210fc0be40d38952003406981dd043d078e1e9803283bb12a406982f303fa08720ecc03b03ee00120eac51b079e10341f840e7854e001203ac0e700e9044608882b883a70bdc02f40e781ce2dea0e1c0f1185608cc01940038296302424f8002837306e40de400589e212cc135803b000a038629f8046800b138c27880050076202410c83d5017e0462046cb1b08620e7c0314081863608b4046845704f2020404e8363060a070c070417588ae05d404e836280cb08b403241b984660c120d5c43104762d4a0d3c3ed0075067e11480c8833314ac45d40bf87aa0a140d6857d017d063611686fd0cd6095402e40158b6e00520c0c22d1176152c03241678b6a059c205853f040e257a027c04f0d72045a0bac6fd0e7602320b9c4a90481059e28b8a5082b7145c2f1415982ea13c4172410d895a0562080c0950811038e256810c818b12bc071406183de0182033c067020102d605a80c482b30adc14640bf83a601ce05f807281c3038412441278a3a08b436280ef0b8207d2090c3730725045615885ef061d044e0fd8596821315f4183844081770ac418b833717ce042405d410d856614c205bc033087e02da01bc3d508ba144c0cf840d006d03ce0e2803a81d70a5c0ea40e9881e0ebc288403d983a00f206fc6150075003606f83190556003417c859b04021b545b680f50331037e3918319001a07b40b540a18c1e012411c80a107e202d41c040d18b36080407940bb824e0c3a056c0bb0159032e01983d9089d031e2e08c2a817715f42fb40938db22b0c1df81b8801b1c8c0c6800c80cb0c341a28045861a0654189400d801a05aa015c51b01a10036006802b042a0484076800d005608541078065008a0b141648075016602d40748291012e136418682ef046901960908043059210fc0f5402b81da00ac1938065145a04840ee81e916360ab2032c1130057024c01583e9063204fa015c093005602ec220848f17da019205dc5790afa10cc5bf826f081a1352032c10d001a0b2416282cb012600ac07686dd027e10f41ef80af055e19bc14d821b03fa056c03280ea812703b4049802b019602ec0f180c7087e0482063c0bb01be05ca05dc02b017610fc00680ed06320aac09081dd0412031c5eb8166818f031c0e187648177003407680930056032c0b9839b01760482065c3b5121e203446389131132242c29780ca817710f408a800d05960aac0b9815b034e086a015c02b063207fa015c4a9012603b401583b5101a231c489889903420ddc237852b08ba23ca015c00d05560c640ac809301da10fc0908209087606ac26c8181061a140c01585a709122fec05d4181957e1adc0ca815d01770dbc05d4159863207fc0498159101a2d4c2b94159801a0aac18c84a902e60e6c59e81591055059e22581d881270604076803b01261b7418c82ab024207740f482f7035607fc00681210412136429586dd03c60aac18c80ed0076084c18682670a06169c2448bfb09e613c405d8167128d084e01d854901d2084c55f86b7032a125418985a104ce00da0acc4d102b1060621f818083572cf42668158830300ec08681150dba094c0fe818105ee06aa129c00d058a03b401d810d05920b2c2548597030207fc049803b02e60cfc078420588de20720ffc48f0d4902be09f8487015d07ae28d82f083af1fbc3f8852f0fe5060636e80eb030102e625880b8801b0c6400640b980aa02e404283688387031c306406589560ef426a400d80ca00343a58064833f02cc05a85548173023c02a85070a0202e40e141978b2616bc14986c082eb241c48984e311fd059e1b784f309e222b433188d4817731ec05d40e3846207fa058cbf70265019603282d501da03a402180b101660aac59f82e10f260c3434181dd021a054c0cf823480df0ad41e1406588222cfc0f5806501c60ed2032c2ab167e077434180ed00ca16d43bf806f051608740ba820480cb03b403280e9178e0aac1708253167e07ac07681670126231c474880d0b0622620b3c06505c210fc15580ed058e121c0cb8359068a1dd4136817480cb0aac1708253167e07a40f581dd0d0603b4187806503ae038c169406585c2043436e84cf0916059c032806e85a7024c4638899065a244a071c2e1087e0b1c24380e2858f0b8421f810d05561a0c07682c706b2123c09f82d30a820aba169c0c30d4a01ba163c2e1021a1b7459f81dd01d60aac34180ed06f20df45fd859d09a60abc14d821c856b13cc27887e48537030c058829a855f054c3c942539822)) (q (ReplayFast.packedGroup 6 0x1e442dc86bc8353019c0ec86a90d1601fc03e81e309fa1e44345807d14361b3c29280ed006a18cc311823703521be211bc07900fa09120f1c06703b21aa4319862300f201f41f687310f021c1c006804d16c608dc12241a98ad61bda056c067003a091c3938067007601e403e81a90df602b439e84a30356189411582448353019c01d80770352019439e41a98056019a0cfc01d00cd064e01d8066815b01e403e8af2813b2ebc2b540738e3211bc3754067833e08f403f807900fa1d0437981a90f5e078c21887b30d6a1db42c880670e1601cc3d284fd0a0a14bc347832b065a1b0c39a85ad17da31a4238833109260c541d386e3032602740d080ac80e7019c38581e300ee02fa033c1e30f6610c411e874103521ebc03f807900fa2fc4310868909fa1e9403983d50eb6019c277878c83c7067c12086f2835306a401687788353067c23786f2833f01fc03d819f0c4219d40d482510ef106a60cf86210d1201fc03e87b3005a1ebc27e80bd0f49067e0cf870b047a1d0403c807d17e21ebc30f878d04c6078a0cfc31b00ee01ec03c807d013e04043c6819f0ef2094c33c868f17ba1e941168457140e09e411f419f813e01dc0a58b5b0baa0d4430881a9079a067a129c07b00fe09463b683c50f6509365848abd06922be2125c4cb141509262d584490ee1091e0068710847b08f4263424188de1de211ec3ed0f4a16e42d2800d0e422ccc5d8870b0f1a01e403e824c83ef01fc03c8a41143d078e0068720835b08b428e81ad03ee096c288409b8a360fc41fc809b03c508ee028806283ff07fc48941e3810e078a037c06f0421026604c83a68473052413c80550a360c1412d850e846b003417f41ab96ba06ac2b5421184221f5411a83c9043d08d60fd87d88457073420040ff895203fa108c2110fb108a62c68a4a842313d401d41138962044a039c02d00e5076e256858e821b076c086420982a2221a0c3c549030d02c625980b080cf019c5fd401f8b36007a090cacf024102e625480b8816b103405a4207863a0a9c5d8821e836f188c1438221164506960d5876a8097087c1c6804a81ff166c10082768097087c30f821f01fe08a429284c109420f24047804b0aee0ac40f3822b036e2bec00e820700c217840d241b78422082400e806108be06da115c103046a0bec1154235849608ae00e88c7050620d2114cc2f043d03fe10f80ff0c3e040a07fc21f0ab222644ca80fe843f087c01688ed0a4213ec152421f843e09ac47e421f803a23f20b1c0e70462090a0afc15f03a20a0c123821f02c60b0a10fc6330c9605840b7415f83a218943138b5d0c9e057c161421d828e0b4210dc8711032291c45340d181a21f043dd821b0f7e265427787bc84371eec06884e90f81034630f87bd01a21f0a075c65708621c1408b871c81a300ec27684e30f8203443df40cb81760762056ca17142611244fe409188de203202cc00d10c5014e02984ba805b16d401680eb0a420f54056805908b21444065814f0a860f8414b809081d703ac101852109f60462075c5210ed2169c1e680870436120c29080eb0532159a10dc52104061cfc1a1402d84360f541e680850ed2120c14c802c843714842d383031791086618d825904a2027411580328237052c29784c5174e08841e3811b062505b61588681034505460b68150842b0e3406f41f1884e2dea0a8c88916d21aa435383250d162cb4218861710ee10740268151132a21f20b6c01d038200ac43b4117809203dc0b6811681a312a406881f104d200ac3de41f182ce00ea0f7c32d137504a60a5822d025106ae0e680f282e30a0c3b540eb853203aa0a8c37b1359043e2938bea81df0254077406182e205441c6806106362ccc294810f1046085446d8c53027e124c48280430fda07bc0d0809282e30544101816a82a3043c4118151084a11bc49787a103560d0a0a8c10f104611bc49784311086085446d894d0506003443f8151127a05c425b86250c9a1b9a0a8c00d10fe25340a8810f1046210c10a88db0a4a0e343f681a102de25943254151821e208c3f6810703e104a611e8264821f0c7410a88db02520cac4a8832d116a0ac41878149021e05420f5c22b0466008a0a8c93d063a1044536410f8f42043c4ae4129863a10440a8884312a2085446d894d05060d2c3248b2d03d624bc48e8475025107ae0f5825c82a304040b540cb82a2032a10ac213190a05aa109c5b9062e2ec20f8c00d10fd066e006804c8323006c50c418d9176242a0c0c19b0621040e487801d04d600ec0e281cd112e16342cf86a90c6615ac10940ef894607c418d80bf045a1b141428191060a0d8c3568c13031a03bc0c0810302e503ee2c982dd01f62d9a109c00d10c107fe6188904825b07fc10a88bd04262384171812d11c6239c27388e8842b23ac09688e3042a14cc47282130792238210ac21507fe223c00e88e8842b0734109899d11c1084e09688e309c623a20ffc00d10ad04b609681ff11ce238427688e883ff085429f81fe825b04b4109421583fe0854473840b167a08641b883dd0795086647488e10056085447380d103fd0856474821509da238210ac9bd0427003442b888f053e084c3548633057e0734127421391d22da447541ff807623a20fec961144e0ee451541fb803a00aa0fbcc130afe0a12032c31b0946) (q (ReplayFast.packedGroup 6 0xf60f481e101c500e629284de806b0dfc1ba83f680030004304403180020352017c001191100a60008c64804b00042f5401f800202aa00dc0010bd1004e000801280330004317401191ea24e4006887309e6007401d84eb09e224dc4548517126224b401a861a800f00443f88007190a1f2a008c55900de001c10987ca800f007c008801b0fe2148c00c8007084a027c0b480250ed1007e00d87f1003e187c3f3401f8032001c3f180230c81006e00d855900dd006e00387e308de07043db40198a36004418e801918321fc200cc01907921f9a00cc0190f720a0c00684b303da1564008831d0a36034437287f302e21f1400d822103d6022409f897905ed006e15880110a360c743f980070dca1874481830d0626090c195814912f20d2c05c81c3059e19242958156803300442ac8007001a0344372822d04ae07343f982cf155e00843e240118c8a001e3f9802d000e01ba007cba700170cf42d64007805a001c3f88101017a1ee43f781d705061f7c36f85910f8a12d44dd40078dca00b400380ef0a4e0c6c00685a7071a00f4004cc530912045c0ae4007805a1fc43dc8283000e0d2c19687c5056210c4521821109d20182003c02d0fe20034068864b0c9a18cc21882bd0a4a0e34108899f0bf613a43e2801f00c10006033801d000e0004354806716d21ce2003c0010d522ca40334001801a019c00e8007039a00040c98029068e0202003c007033e0004319819300520d1c033807700ca00140f14007833e064c0008633012a001a000c00d0016000431180670012003c38484ed0e05003e014807900fa2fc438f81d10f0d002631180088017188c0c984a3080207340068009846e18cc03386f70ad6007437c40018c3e0004033823f03f6019a003c0670056078a000c00d000e0004311802900f201f411386f717e21c7c27d802d00e5001e00086a7165a003418d8193045a1474014806718321c5c10487250b1608ac195832d03ba1c3a000c0670c6600040e6856b000e0e3400740078c6600040e682c3020a2c6c2b580770082110438284350012077c0034009888215f458d81c103260044004800a8023146c1e781d50a19002618e81930a3601dc00481b903e2051a004c31d0326146c0698491022100060c9851b0082000400d8019071e04e400483d5000e0c7409f809a800f188c03c807d000d00261c781930a36188c03c807d044a048c0248705000f001c131870108de1ba2003c77308de1bba000c0770c6601140c9851b000200c4017843301e20f4c25783870706074c268808a800318cc033804100020a7c00880770326017c1198033053e001c052807b00fe041408580f701ea0b0c0318699171a25fc0368a9b007226645508131001101b60c980670a161004007406380ee064c119803301ee00a41a3807b00f20d4450485090a1608d450781c701f21b3c174840f0496281202fc29f032601dc02f809d00da184407b80550802018a04ec19300ee01ec03f807d153e2efc07b805480db064c1f2813900c7067c005c00b00cd017e14f8067002325ac007c19f001700ac39640018d4e2cb4319819300ee0b04082896b000215f421a82f7038614ac089802900ce00ac39685db0f210006319802900ce0b0408280770082064c1a38441000208cc019800b07ca003c00e8234801f00a403d807f154e318c184814900da0932005c077032608cc019863305820414220807b00fe01e40058a35141214241e78bd706060c2407e8a3914661a945188a010912092451b400b80ce00740148347046900063198029058204142208077008a01043538193068e01e403e800114461844005831d029208e40dc82e700bd002e0c9807900fe01f451483cf0c6600a41608105088201dc0228bd700c60f743088a23001601540198153039606540c7820d144a28441a48a20801701f403c86110bb227fc32e80290c660b041a3814d001628440d980e503fa25840978210801718cc33b807b00fe2ea4005844917de1b5a005c0670146002c05480a5014e004400784eb074500060c9851b00ce01dc03d807f00fa0f941f58a9f177e2bd463184970952015455986cf01d2052407e858915e22e3454185bf1396111400040458b020a74160810516360e7c1b1404180521acc3298633032601dc116827902ea064c18d802900ce08b41a381cd05860afc082829d18261bf4022832b069a0d2c0ce827d0f4619a4369844107ca00740d64029815a32140148067015a010401480cd001a1c7c033801d01e61ccc0e681e7013a1c22066c0ad00ce07e448f81a90076007406f815b07ba0ea41f586cf019a07da0d4c0f300cd00a603380ad005200740ec81a9047e019a04ec07900fa02720d4c0ad0ab2019c00e81d909e6139c367800d047a00ec03c807d038a0734111804b03521bfa11fcb2b0ec508f6033820909e61c520d4c1ab0c4a0912014c0ad0052084c64281a883c71cb42b5871a8353019c020c0cb0f0d00a6056819f0d5206a40f1806703b200a40208780845716bc23f852b06161b3a014c1a90d52078c2ac8077001a00a4077804c805300a40d486a903c61aa4319823d04561cc211ec55900ee03ba115c22b0ad500a60d4800d0d52078c19086a7165a15fc25184a10f521b3c23f832b061e00a40f3811712d5078e190806703b21a2c03f807d09fa) (ReplayFast.packedGroup 6 0xb44a28031006a250a018c16f0c922cb432785c7050614bc3cc855d0b5a0cbc01840538b9219440b7802d1289002621f800880932074023c31b008e10fc17a40478a52036c3d1403d92862ad44a289490a5e131c0d787e7007a052c50a83e714e100f61a3803d115e00144a489190716047c2178672807b2e0c46b403b86262d6c0c0402f90f21f9c3c7832b06760cdc19c88af0b26291c3188b2d0b6211c42dc82ea8057207408387e68053003443c402587420ac401e8a42803b00b40024001803a000200fc317052a0e74144805d029e110a008c049022e09d2000c2150056069c000800b111a00ec012831d036a13cc46a4001834e00ec005801f004a000418e81b5037d000600f81a7004a0034008803b0052002c00084f3107d00060aa800b09e605443c18b29053e0cb435486a70d6618cc59686350ca600bc2ed835f04522dc41a685390a762ea40c582810001007e005801f008e13cc4564047805a0b7a00fc03b063a019c0da88ac8023069c0088025113a0094458872f00762cac3548677035a01b41e3813d017e0f140024011834e00ec00580110d4e2cb4336801f116222740948005039226ac0cc88aa803f003401d800b09e613ac00f815907fa251a00fc0110d4e1acc596802f01b20542008cb69025500160028011003e00ec014c51709f50086100859b0229004600f803b003e00340238011125221bc010883b003a1b34452402180221ddc00280210022011c494802b003d004600f80470052007427688cd114600442c6832d00a620e44e48bd90c99014e00f801d00520194023800d0052007c0e684ed119a004400f8587003a13b4451886b065a01642b540478052007c0238067119d011e00f8053008e0074452405380220b5c00f85190946014c002800d00520cb402b886f03561934360834d0bb60674295835b063a186c0e6813900aa0f940bc4057865a007c2c68005020200342738057034a20a443689c903de093c325852b039a06da02bc01f000a04040068283105206ac360855b0bb500a602b8029003e0014191805b0196249c273888b1251016e01d801e80af007c01d801f01ba0764014815b00ce24a2023c067003d00a62dc89a30009007e002801f168e24d200fc01312560e34002801312561dec0848013185e24aa00ac31d0562051c186889f04620514064401389de002a002c013000a001a009c00b0026007c495801509de24d200ac2030026007c4958029002a23440d0805b020e003441e81d1058618cc32584e502de018449a80438b9e10942da8047023207cc05a83da803f00a400a801311a2068402d81070c3e24d400f81cd058618cc325816f03ce20f200fc015002600a446881a1001a173c1c6852512d6093c2008139014217d4307810f0086123c2498092802700a402d8107122a13c403781a10ac218b42ee859f069e19c412f86a90d4e1ac415082a30c0e19b42e48057027604d4067806900d606240b281430c02181430185f10026179c00f8125072e0cd423d856e80df0054466861f09e6233a02dc00d10e200544288029034200442f6801d109500a6014881909e213cc01d8813102e059c0e24029903213ac40a4005842a007400a8025000a228a00ac0bb00160054014821309de24aa014c067002b00a400a8935000a24a200ac0150052001401d815b001613ac4934015805224ac101800d002a24cc24d8007043618dc3478070805300a430f8934805300a402d820b1149016e00a803a805300344378871000a187c4354025801a0b5c01280051002214c1a787c8804b0b5c0028025103e00a423780108053009401484c3005a0aa2014c02505ae001401d802901c2019c4a3402985ae001449f4025804a00a45b8402580de0cb401d84f51652198c35d85ed0d4e156c1308183080e035c31a80250a7900a6326867f16510096323867b004a00a402d82da80df13ac005406d807605fc16f406789e6002a032c081007501663188633165a192c0a085ae8037065c2ab80fb080e14f40c1867b0035012e27484f300c100fe218808d0b9e00d611d80ea801700d410f800b005600740054035842a002e02c803f101a0c7400588c700ce040c489804b043e019401a814b02520d842ea890b020a067408d868d0d222d743298b63069a12d444c40359226002c46388f3042204b401a8899053e0cb42e84035807e20340328067009605ac04f8529039e1cfc3ae82b10b3600d4010860f071e299405b40658096087c01f880d004620d400588c71226019c081821f03a205c444c82b101fe05aa025c03f0382203201fc04b106a019c0818913007e14ac297818d03fd00fe032821f1226012c41a831b00da2264158806702061d7423788f308621ad405f8529166604b448583310b2200fc25b81cd012e009c0a3821918d2053c10e403f8d1a1b0401f406580da0192025c00b118e019c081815f009601b600588c712261714003400b80ce040c5d6883501da218c036880d062e11bc47984310b7207d43528913043e242c09681d10a5e126c2c884b70d1a1b0400584f880db16e41034067805a23cc5a3809080cb12cc0254063810a021c5df405f856e1b8202ac0830292015418e8519097e08e41c48233061206f2020c661024100be2ed835f080e0cb414f86530c76172c1a5834d0ad62d4406b8183005d)))) (q (q (ReplayFast.packedGroup 5 0x74006804d0a4e2fac0058bfb167a0114038803500de012400381a10b8a124c035802500c201fc04781e4808b000c0808010803b00440018101003a0012008c0110265007623780708023080c001c19b00ba00d4037800300da0a0c024800700ce0074035832d053e004200ec067003a01c40058049004605b401e8001000a1684244848f071a0e4423a8b5500ea2d34060401d8016017401a806f000601b40248069000e06840b7864b0c660034026815f0b8a11bc000806b000a01142188a430095000e001807108de0072001c61f004600060008002800f0004003406180020182041c0010ae90206000835280ff0004202407d80022cea03dc0010f5501e6000892280ef000446f40738002209a038c001104901be00088dc80db00044a9406b800222da034c0010f4d019e000892080cb00044234063800220ba02ec0011089016e000884880b3000438640578002255a02ac0011059014e00088b880a3000441b40498002255201ec0010046268c0014035990a131c29281328063000442388450a5e2122017c469000900ae25480630166030c11880c6805330940b9402188b605da00fc3410a36052418480b900660edc0ed81b08007007c0018004803f081400f803511ad007e0148005040a0c74014894912320e2c2c8801f1082008401585b10d8e194c1a58283036a2512015c021063a25243c7832b065a22bc158889f061a05140b14021803e21040148919129216441c5831d128610444a282830a5e31cc4dd88af065600840b5401f82aa0122008cbbd0b31000e01488d701da0c5c2dc800317f630f4008870480071e3c01488d701da000c18b8481091616e44a4881d16661a94017801f18d900a6001881d005206843f340298052000c4a4802b057624643c7800b005a001c2e78591128a004404689430a5e00f44208053026a04ec08e8069006100f6218839f0d6a00b418d8b33062a124c50e8a628023000c008800917d900ae01580039292246401a88d70b22000c195832d034622ba001c31d02961e3c01e847104ca30242c0830f04e601441eb83010005014613883c704ca08840a58943037614144a2403d8f1e0c740a5803511ae003443c85b10d7e1b1c319868b0ca60d340ce8177020a2d8c16088af0ae20a740d18313044200f40a383d70a5a05ec4a1403d863a052c5ad4035864616e4352803c80232104218819106aa20744a48007020a21e40058035115e0a7c5b185c50c6218e446b86350b92246408f859908c204dc195831700220ccc0288161015e0ec201ac00b103a25240038105123202ec2c888d70342014c09d813500d2047421883550f1e) (ReplayFast.packedGroup 4 0xd601a80058026001201cc5b90079002e1cc800a800b11ac002403788da001201ac3cd000900b61ea8004804f0f64002402587a2001200ec4810009004e0a58004802310dc002400f88720012004c00b038200da001c00d0006146c0128b0f001600244ca8001007e001423784ef00e5002600180e10049000e0128003005a080c3918c850085000e0068025000626540004003803a11bc00280030026082400486870c76020434a8b6300ca009c0294009803a11bc002801300ae01e42c88209096610c435a80030016009401c8705001200d40828bed0c6202640278083001e1a14008852b076613644d9820f15a900e610484310d6a31341c2838f070e2f5c05881cd03a2020c03e8bad012e043418a8041028e120c55f403584121c14004810517da1a54032400f965a1a2400740278862009428f8c4d006a1ad418d8bed00120e141c786850066073404b802680130024382401d80e6002c00e803789de0002012c00b008a0184024861f0a4a00741c684c7011601cc03c800700ee11bc1cc81a1000a00dc3828025011e2b1c248869900710126005806109ca0002022c2030aa605aa01ac4370c510096295812700fd00760058995009500461dd83c115b5000e0018011003a085c036401d80ce156400180110a4e2fac24480110006)) (q (ReplayFast.packedGroup 3 0x146c003805b036a018c028842f08ea2c1402a813f12f2007c0734021803a05140238059018a090c0be401d863a011c02c805f030a146c09f849302fa25e40104017800a004e2d080470a3600f2008c3950a36011c01c400580260014007c395002d001618e801d000a017c00880250b02003c1878313006609cc1ab4025805a00da002c047063a00142be857f0aee2a4a002c01d063a009400280370b0200ec1874025803a0c742d38047004e00bc57e848d093e00d4189802506c500d618e8b5b004a0c441ae4027803a011c18e858106262d3c4bb822f03d60c04000817907ca12fa00ec01d006900460088027006d) (q (ReplayFast.packedGroup 2 0x11e424e8499050209fc00c801a801f0024104400b808e000427d8023001e002c0b5401189f60e54004807680170c7401581870602044415880150052109c21d8b7a800f011c0288007002e0c74208803d0026008c000805b0062265423a8061011e022c244800b1641001e18e804700b2004400e8021002e) (ReplayFast.packedGroup 1 0x30382004c27d80010012015a000c00d09f6011c0088001004613d400280070016003c0e8800900f6014c14f8593155e11543b5832d08ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18088 : (runProg 6 (evenMask 217) (s18088,get4 s18088 0) p18088).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1.H3 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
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
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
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
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h84 h93 h102 h106 h107 h108 h112 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u100 := (R u112 (R u108 (R u106 Z2279 106) 108) 112)
  have u124 := (R u112 (R u108 (R u106 Z2280 106) 108) 112)
  have u76 := (R u112 (R u108 (R u106 Z2281 106) 108) 112)
  have u110 := (R u46 Z2348 46)
  have u48 := (R u112 Z2454 112)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s18088 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4985,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z952 84),(R Z6907 u28 28),(R u84 Z952 84),(R u84 Z952 84)⟩,(R u7 Z1992 7),Z3445⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z5412,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1196,(R Z7217 u28 28),Z1196,Z1196⟩,(R u112 Z2429 112),Z3776⟩,⟨⟨(R u65 Z430 65),(R Z5698 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u93 Z1476 93),Z7717,(R u93 Z1476 93),(R u93 Z1476 93)⟩,Z2746,Z4223⟩,⟨⟨(R u7 Z710 7),Z6750,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u65 Z1704 65),(R u121 Z2963 121),Z4679⟩⟩,⟨⟨⟨(R u65 Z25 65),Z5048,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,Z6971,Z1023,Z1023⟩,(R u102 Z2059 102),Z3527⟩,⟨⟨Z294,(R (R Z5479 u107 107) u124 124),Z294,Z294⟩,⟨(R u57 Z1244 57),Z7347,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u121 Z2535 121),Z3837⟩,⟨⟨Z514,(R (R Z5812 u107 107) u124 124),Z514,Z514⟩,⟨(R u126 Z1541 126),Z7831,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u126 (R u102 Z2812 102) 126),(R Z4307 u124 124)⟩,⟨⟨Z770,(R Z6783 u28 28),Z770,Z770⟩,Z1788,(R u126 Z3201 126),(R Z4704 u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5301 u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1098 u30 30) u54 54),Z7016,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R (R (R u106 Z2187 106) u110 110) u122 122),Z3579⟩,⟨⟨(R u71 Z329 71),(R Z5592 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z7461,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R (R Z2612 u116 116) u122 122),Z3883⟩,⟨⟨Z621,Z5857,Z621,Z621⟩,(R u93 Z1590 93),Z2854,(R Z4463 u124 124)⟩,⟨⟨(R u65 Z845 65),Z6813,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u52 Z1834 52),Z3322,(R Z4796 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5360 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1139 7),Z7079,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2321 u61 61),Z3651⟩,⟨⟨(R u71 Z363 71),(R (R Z5674 u100 100) u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1366 u28 28),(R Z7589 u28 28),(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R u52 Z2667 52),(R (R Z4042 u76 76) u124 124)⟩,⟨⟨(R u46 Z667 46),Z6719,(R u46 Z667 46),(R u46 Z667 46)⟩,Z1650,Z2908,(R Z4598 u107 107)⟩,⟨⟨Z897,Z6856,Z897,Z897⟩,(R u102 Z1954 102),Z3382,(R Z4877 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4997 u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z998 84),(R Z6922 u28 28),(R u84 Z998 84),(R u84 Z998 84)⟩,(R u71 Z2007 71),Z3469⟩,⟨⟨Z247,(R Z5416 u127 127),Z247,Z247⟩,⟨(R u84 Z1213 84),(R Z7249 u28 28),(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R u112 (R u108 Z2486 108) 112),Z3801⟩,⟨⟨(R Z462 u42 42),(R Z5702 u100 100),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u93 Z1487 93),(R Z7735 u28 28),(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2761,Z4243⟩,⟨⟨(R u7 Z722 7),Z6755,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u102 Z1744 102),(R u57 Z3020 57),Z4684⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5200,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1051 93),Z6976,(R u93 Z1051 93),(R u93 Z1051 93)⟩,(R u102 Z2072 102),Z3534⟩,⟨⟨(R u7 Z310 7),(R Z5487 u127 127),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u121 Z1265 121),Z7378,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u121 Z2544 121),Z3859⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z5825,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,(R u126 Z1546 126),(R u126 (R u102 Z2818 102) 126),(R Z4322 u100 100)⟩,⟨⟨(R u112 Z788 112),Z6787,(R u112 Z788 112),(R u112 Z788 112)⟩,(R Z1814 u100 100),Z3230,(R Z4719 u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5312 u124 124) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1105,(R Z7043 u28 28),Z1105,Z1105⟩,Z2207,Z3614⟩,⟨⟨(R u71 Z333 71),(R (R Z5597 u100 100) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1326,(R Z7491 u28 28),Z1326,Z1326⟩,(R u52 Z2623 52),(R Z3895 u76 76)⟩,⟨⟨(R u93 Z631 93),(R (R Z5862 u124 124) u127 127),(R u93 Z631 93),(R u93 Z631 93)⟩,Z1614,Z2863,(R Z4490 u100 100)⟩,⟨⟨(R u65 Z856 65),Z6822,(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z1893 u38 38),Z3337,(R Z4832 u76 76)⟩⟩,⟨⟨⟨Z156,(R (R Z5388 u107 107) u124 124),Z156,Z156⟩,⟨(R u7 Z1149 7),(R Z7130 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R Z2344 u110 110) u125 125),Z3665⟩,⟨⟨(R u71 Z368 71),(R (R (R Z5678 u100 100) u107 107) u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1376,Z7622,Z1376,Z1376⟩,(R u52 Z2672 52),Z4055⟩,⟨⟨Z680,Z6732,Z680,Z680⟩,Z1656,(R Z2927 u116 116),(R Z4610 u107 107)⟩,⟨⟨(R u84 Z904 84),Z6864,(R u84 Z904 84),(R u84 Z904 84)⟩,(R u102 Z1962 102),Z3388,(R (R Z4893 u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5023 u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1007 84),Z6934,(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R u71 Z2018 71),Z3489⟩,⟨⟨(R u102 Z286 102),(R Z5448 u100 100),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1222,(R Z7254 u28 28),Z1222,Z1222⟩,(R u112 (R u108 Z2498 108) 112),Z3809⟩,⟨⟨(R u106 Z484 106),(R (R Z5706 u100 100) u127 127),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z7749 u28 28),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,(R Z2769 u125 125),Z4263⟩,⟨⟨(R u71 Z739 71),Z6759,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u102 Z1757 102),(R u57 Z3030 57),(R Z4691 u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5252 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u93 Z1064 93),(R Z6992 u28 28),(R u93 Z1064 93),(R u93 Z1064 93)⟩,(R u121 (R u106 Z2115 106) 121),Z3563⟩,⟨⟨(R u71 Z320 71),(R Z5498 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z7427,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,(R u121 Z2551 121),Z3863⟩,⟨⟨Z551,(R Z5831 u127 127),Z551,Z551⟩,Z1563,Z2830,Z4355⟩,⟨⟨(R u112 Z804 112),Z6797,(R u112 Z804 112),(R u112 Z804 112)⟩,Z1819,(R (R Z3234 u61 61) u64 64),(R Z4724 u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5344,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1124,Z7056,Z1124,Z1124⟩,(R Z2213 u44 44),Z3618⟩,⟨⟨(R u7 Z339 7),(R Z5630 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1338 u122 122),Z7521,(R Z1338 u122 122),(R Z1338 u122 122)⟩,Z2656,(R (R Z4002 u76 76) u100 100)⟩,⟨⟨(R u93 Z644 93),(R (R Z5868 u124 124) u127 127),(R u93 Z644 93),(R u93 Z644 93)⟩,Z1633,Z2874,(R Z4496 u100 100)⟩,⟨⟨Z882,(R Z6839 u28 28),Z882,Z882⟩,(R u102 Z1902 102),Z3352,(R (R Z4843 u76 76) u100 100)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5395 u124 124),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u71 Z1167 71),Z7153,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2401,Z3719⟩,⟨⟨(R u1 Z392 1),(R Z5684 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1391,Z7667,Z1391,Z1391⟩,(R u52 Z2680 52),Z4103⟩,⟨⟨Z689,Z6740,Z689,Z689⟩,(R u65 Z1689 65),(R u57 Z2946 57),(R (R Z4619 u107 107) u127 127)⟩,⟨⟨Z909,Z6875,Z909,Z909⟩,(R (R u102 Z1971 102) u110 110),Z3425,(R (R Z4901 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5034 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z6949 u28 28),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,(R u71 Z2023 71),Z3505⟩,⟨⟨Z290,(R (R Z5452 u100 100) u124 124),Z290,Z290⟩,⟨(R u84 Z1227 84),Z7300,(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R u57 Z2509 57),Z3829⟩,⟨⟨Z493,(R (R Z5805 u107 107) u124 124),Z493,Z493⟩,⟨(R u126 (R u93 Z1533 93) 126),Z7800,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,(R u126 Z2803 126),Z4283⟩,⟨⟨(R u71 Z748 71),Z6773,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1773,(R u57 Z3034 57),Z4699⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5286,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1077,(R Z7000 u28 28),Z1077,Z1077⟩,(R u121 Z2128 121),Z3569⟩,⟨⟨(R u71 Z325 71),(R Z5506 u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z7445 u28 28),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,(R (R Z2607 u116 116) u122 122),Z3875⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R Z5837 u124 124) u127 127),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R u93 Z1581 93),Z2842,(R Z4367 u127 127)⟩,⟨⟨(R u1 Z823 1),Z6809,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1825,(R u126 (R u112 Z3306 112) 126),(R (R Z4782 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5355 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1128,Z7071,Z1128,Z1128⟩,(R u46 Z2299 46),Z3644⟩,⟨⟨(R u7 Z343 7),(R Z5642 u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1358,(R Z7528 u28 28),Z1358,Z1358⟩,(R Z2662 u116 116),(R Z4026 u76 76)⟩,⟨⟨Z654,Z6713,Z654,Z654⟩,Z1643,Z2878,(R (R Z4506 u100 100) u124 124)⟩,⟨⟨(R Z887 u20 20),(R Z6845 u28 28),(R Z887 u20 20),(R Z887 u20 20)⟩,Z1914,Z3372,(R (R (R Z4847 u76 76) u100 100) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5406 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1174 71),Z7182,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2417,Z3738⟩,⟨⟨(R u65 Z421 65),(R Z5694 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1422 84),(R Z7691 u28 28),(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R (R Z2740 u54 54) u61 61),Z4195⟩,⟨⟨(R Z702 u110 110),Z6745,(R Z702 u110 110),(R Z702 u110 110)⟩,(R u65 Z1698 65),(R u121 Z2956 121),(R Z4643 u124 124)⟩,⟨⟨(R Z942 u20 20),Z6894,(R Z942 u20 20),(R Z942 u20 20)⟩,(R (R u102 Z1976 102) u110 110),Z3433,(R Z4940 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4993 u100 100) u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z958,Z6910,Z958,Z958⟩,(R u7 Z1995 7),Z3446⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5413 u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1197,Z7232,Z1197,Z1197⟩,(R u112 Z2431 112),Z3778⟩,⟨⟨(R u65 Z431 65),(R Z5699 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u93 Z1481 93),Z7722,(R u93 Z1481 93),(R u93 Z1481 93)⟩,Z2749,Z4231⟩,⟨⟨(R u7 Z714 7),Z6751,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1706,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4681⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5049 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1027,(R Z6972 u28 28),Z1027,Z1027⟩,(R u112 Z2064 112),Z3528⟩,⟨⟨(R u7 Z302 7),Z5482,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u57 Z1245 57),Z7352,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u121 Z2538 121),Z3841⟩,⟨⟨Z515,(R (R Z5814 u107 107) u124 124),Z515,Z515⟩,(R u126 Z1542 126),(R u126 Z2813 126),(R Z4308 u124 124)⟩,⟨⟨Z775,Z6784,Z775,Z775⟩,Z1791,(R u126 Z3203 126),(R Z4707 u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5305 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z7017,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,Z2200,Z3610⟩,⟨⟨(R u71 Z330 71),(R Z5593 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z7463,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,Z2613,Z3884⟩,⟨⟨(R Z625 u29 29),(R Z5858 u124 124),(R Z625 u29 29),(R Z625 u29 29)⟩,(R u93 Z1591 93),Z2855,(R Z4464 u124 124)⟩,⟨⟨(R u65 Z847 65),Z6815,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u52 Z1837 52),Z3326,(R (R Z4797 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5361 u100 100) u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1141 7),Z7081,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2334,Z3652⟩,⟨⟨(R u71 Z364 71),(R (R Z5675 u100 100) u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1372,(R Z7596 u28 28),Z1372,Z1372⟩,(R u52 Z2668 52),(R (R Z4043 u76 76) u124 124)⟩,⟨⟨(R u46 Z670 46),Z6722,(R u46 Z670 46),(R u46 Z670 46)⟩,Z1652,Z2914,(R Z4599 u107 107)⟩,⟨⟨(R u84 Z901 84),Z6858,(R u84 Z901 84),(R u84 Z901 84)⟩,(R u102 Z1956 102),Z3384,(R (R Z4881 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4999 u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z999 84),Z6925,(R u84 Z999 84),(R u84 Z999 84)⟩,(R u71 Z2010 71),Z3470⟩,⟨⟨Z268,(R (R Z5417 u124 124) u127 127),Z268,Z268⟩,⟨(R u84 Z1215 84),(R Z7250 u28 28),(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R u112 (R u108 Z2487 108) 112),Z3803⟩,⟨⟨(R u106 Z473 106),(R (R Z5703 u100 100) u124 124),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u93 Z1490 93),(R Z7741 u28 28),(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2764,(R Z4247 u124 124)⟩,⟨⟨(R u7 Z723 7),Z6756,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u106 Z1746 106),(R u57 Z3021 57),(R Z4686 u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5206 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1054 93),Z6977,(R u93 Z1054 93),(R u93 Z1054 93)⟩,(R u112 Z2076 112),Z3545⟩,⟨⟨(R u7 Z317 7),Z5494,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z7404,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,(R u121 Z2547 121),Z3860⟩,⟨⟨(R Z545 u107 107),(R Z5826 u124 124),(R Z545 u107 107),(R Z545 u107 107)⟩,Z1553,Z2825,(R Z4334 u107 107)⟩,⟨⟨(R u112 Z794 112),Z6788,(R u112 Z794 112),(R u112 Z794 112)⟩,(R (R Z1815 u100 100) u107 107),Z3231,(R Z4721 u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5319,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1114,Z7046,Z1114,Z1114⟩,Z2208,Z3615⟩,⟨⟨(R u7 Z335 7),(R Z5619 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1328,(R Z7502 u28 28),Z1328,Z1328⟩,Z2632,(R Z3927 u100 100)⟩,⟨⟨(R u93 Z635 93),(R Z5864 u124 124),(R u93 Z635 93),(R u93 Z635 93)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2864,(R Z4492 u100 100)⟩,⟨⟨Z859,Z6823,Z859,Z859⟩,(R Z1894 u38 38),Z3339,(R (R Z4836 u76 76) u124 124)⟩⟩,⟨⟨⟨Z159,Z5391,Z159,Z159⟩,⟨(R u71 Z1158 71),(R Z7131 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R Z2345 u110 110) u125 125),Z3666⟩,⟨⟨(R u71 Z369 71),(R (R (R Z5679 u100 100) u107 107) u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1384,Z7636,Z1384,Z1384⟩,(R u52 Z2674 52),Z4059⟩,⟨⟨Z681,Z6733,Z681,Z681⟩,Z1658,(R Z2929 u116 116),(R (R Z4614 u107 107) u124 124)⟩,⟨⟨(R u84 Z905 84),Z6866,(R u84 Z905 84),(R u84 Z905 84)⟩,(R u102 Z1963 102),Z3390,(R Z4895 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5030,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1008 84),Z6939,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u71 Z2019 71),Z3491⟩,⟨⟨Z287,(R Z5449 u100 100),Z287,Z287⟩,⟨Z1223,Z7265,Z1223,Z1223⟩,(R u112 (R u108 Z2499 108) 112),Z3823⟩,⟨⟨(R u106 Z485 106),(R (R (R Z5707 u100 100) u124 124) u127 127),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z7753 u28 28),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,(R Z2770 u125 125),(R Z4266 u100 100)⟩,⟨⟨(R u71 Z742 71),Z6761,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u106 Z1758 106),(R u57 Z3031 57),Z4695⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5255 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1067 93),(R Z6994 u28 28),(R u93 Z1067 93),(R u93 Z1067 93)⟩,(R u121 (R u106 Z2117 106) 121),Z3564⟩,⟨⟨(R u71 Z321 71),Z5500,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1276 121),Z7428,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2560,Z3864⟩,⟨⟨Z557,(R Z5833 u124 124),Z557,Z557⟩,(R Z1574 u29 29),Z2836,Z4359⟩,⟨⟨(R Z805 u76 76),Z6799,(R Z805 u76 76),(R Z805 u76 76)⟩,(R u52 Z1821 52),(R (R Z3235 u61 61) u64 64),(R (R Z4731 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5346,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1125,Z7061,Z1125,Z1125⟩,Z2295,Z3619⟩,⟨⟨(R u7 Z340 7),Z5638,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1339 u122 122),(R Z7523 u28 28),(R Z1339 u122 122),(R Z1339 u122 122)⟩,Z2659,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨Z647,(R Z5869 u124 124),Z647,Z647⟩,Z1637,(R Z2875 u127 127),(R Z4502 u100 100)⟩,⟨⟨Z883,(R Z6840 u28 28),Z883,Z883⟩,(R u102 Z1903 102),Z3353,(R (R Z4844 u76 76) u100 100)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z5396 u127 127),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u71 Z1169 71),Z7155,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2412,Z3722⟩,⟨⟨(R u1 Z398 1),(R (R Z5685 u100 100) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1392,Z7668,Z1392,Z1392⟩,(R u52 Z2683 52),(R Z4115 u124 124)⟩,⟨⟨Z692,Z6741,Z692,Z692⟩,(R u65 Z1692 65),(R u57 Z2947 57),Z4627⟩,⟨⟨Z915,Z6884,Z915,Z915⟩,(R (R u102 Z1972 102) u110 110),Z3427,(R (R (R Z4903 u76 76) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5044,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z6950,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,Z2024,Z3517⟩,⟨⟨(R u102 Z291 102),(R (R Z5453 u100 100) u127 127),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1232,Z7301,Z1232,Z1232⟩,(R u57 Z2512 57),Z3830⟩,⟨⟨Z496,(R (R Z5806 u107 107) u127 127),Z496,Z496⟩,⟨(R u126 (R u93 Z1535 93) 126),Z7809,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,(R u126 (R u102 Z2806 102) 126),Z4291⟩,⟨⟨(R u71 Z751 71),Z6776,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1779,(R u121 Z3059 121),Z4700⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5289,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1079,Z7002,Z1079,Z1079⟩,(R u108 (R u106 Z2164 106) 108),Z3570⟩,⟨⟨(R u71 Z326 71),(R Z5507 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1288,(R Z7446 u28 28),Z1288,Z1288⟩,(R (R Z2608 u116 116) u122 122),Z3880⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z5854,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R u93 Z1582 93),Z2843,(R Z4422 u100 100)⟩,⟨⟨(R u1 Z827 1),Z6810,(R u1 Z827 1),(R u1 Z827 1)⟩,(R u52 Z1828 52),Z3318,(R (R Z4787 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5357 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1132 7),(R Z7072 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u46 Z2300 46),Z3645⟩,⟨⟨(R u7 Z344 7),(R Z5645 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1362 u28 28),Z7539,(R Z1362 u28 28),(R Z1362 u28 28)⟩,(R Z2663 u116 116),(R Z4030 u76 76)⟩,⟨⟨Z657,Z6714,Z657,Z657⟩,Z1644,(R u52 Z2885 52),(R (R Z4507 u100 100) u124 124)⟩,⟨⟨(R u84 Z891 84),(R Z6847 u28 28),(R u84 Z891 84),(R u84 Z891 84)⟩,Z1923,Z3373,(R (R (R Z4848 u76 76) u100 100) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5407 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1175 71),(R Z7192 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2418,Z3756⟩,⟨⟨(R u65 Z422 65),(R Z5695 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1425 84),(R Z7696 u28 28),(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R (R Z2741 u54 54) u61 61),Z4203⟩,⟨⟨(R Z703 u110 110),Z6747,(R Z703 u110 110),(R Z703 u110 110)⟩,(R u65 Z1700 65),(R u121 Z2957 121),(R Z4644 u124 124)⟩,⟨⟨(R u84 Z945 84),Z6895,(R u84 Z945 84),(R u84 Z945 84)⟩,(R u7 Z1984 7),Z3437,Z4949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4994 u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z969,Z6919,Z969,Z969⟩,(R u7 Z1996 7),Z3447⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5414 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1203 u20 20),Z7247,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R (R Z2453 u107 107) u127 127),Z3780⟩,⟨⟨Z440,(R (R Z5700 u100 100) u124 124),Z440,Z440⟩,⟨(R u93 Z1484 93),Z7731,(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2755,Z4235⟩,⟨⟨(R u7 Z716 7),Z6753,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1712,Z3018,Z4682⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5052 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1030,Z6973,Z1030,Z1030⟩,(R u112 (R u102 Z2070 102) 112),Z3530⟩,⟨⟨(R u7 Z308 7),Z5485,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u57 Z1250 57),(R Z7355 u28 28),(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R u121 Z2541 121),Z3854⟩,⟨⟨Z519,(R (R Z5815 u107 107) u127 127),Z519,Z519⟩,(R u126 Z1544 126),(R u126 (R u102 Z2815 102) 126),(R Z4311 u127 127)⟩,⟨⟨(R Z780 u48 48),Z6785,(R Z780 u48 48),(R Z780 u48 48)⟩,Z1803,(R u126 Z3208 126),(R Z4715 u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5308 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z7037,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,Z2204,Z3611⟩,⟨⟨(R u71 Z331 71),(R Z5595 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1317,Z7469,Z1317,Z1317⟩,(R u52 Z2619 52),Z3885⟩,⟨⟨(R u93 Z628 93),(R Z5860 u124 124),(R u93 Z628 93),(R u93 Z628 93)⟩,(R Z1604 u127 127),Z2857,(R (R Z4478 u100 100) u107 107)⟩,⟨⟨(R u65 Z849 65),Z6817,(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z1840 u44 44),Z3333,(R (R Z4811 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5362 u100 100) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1146 7),Z7100,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2336,Z3656⟩,⟨⟨(R u71 Z365 71),(R (R Z5676 u100 100) u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1373,Z7612,Z1373,Z1373⟩,(R u52 Z2669 52),(R (R Z4044 u76 76) u124 124)⟩,⟨⟨(R Z673 u30 30),Z6724,(R Z673 u30 30),(R Z673 u30 30)⟩,Z1654,(R Z2925 u116 116),(R Z4602 u107 107)⟩,⟨⟨(R u84 Z902 84),Z6860,(R u84 Z902 84),(R u84 Z902 84)⟩,(R u102 Z1957 102),Z3385,(R Z4891 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5000 u100 100) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1001 84),Z6926,(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u71 Z2013 71),Z3471⟩,⟨⟨(R Z269 u38 38),Z5437,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u84 Z1219 84),(R Z7251 u28 28),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u112 Z2490 112),Z3805⟩,⟨⟨(R u106 Z476 106),(R (R Z5704 u100 100) u127 127),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z7743 u28 28),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,(R Z2766 u125 125),(R Z4248 u124 124)⟩,⟨⟨(R u7 Z725 7),Z6757,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u106 (R u102 Z1755 102) 106),(R u57 Z3022 57),(R Z4687 u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5220 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1058 93),Z6983,(R u93 Z1058 93),(R u93 Z1058 93)⟩,Z2083,Z3546⟩,⟨⟨(R u71 Z318 71),Z5496,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1270 121),(R Z7413 u28 28),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u121 Z2548 121),Z3861⟩,⟨⟨Z547,(R Z5827 u127 127),Z547,Z547⟩,Z1560,Z2826,Z4347⟩,⟨⟨(R u112 Z799 112),Z6790,(R u112 Z799 112),(R u112 Z799 112)⟩,(R (R Z1816 u100 100) u107 107),(R (R Z3232 u61 61) u64 64),(R Z4722 u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5325 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1116,Z7050,Z1116,Z1116⟩,(R Z2210 u44 44),Z3616⟩,⟨⟨(R u7 Z336 7),Z5626,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1336 u122 122),(R Z7512 u28 28),(R Z1336 u122 122),(R Z1336 u122 122)⟩,Z2651,(R Z3939 u107 107)⟩,⟨⟨(R u93 Z637 93),(R Z5866 u124 124),(R u93 Z637 93),(R u93 Z637 93)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z2872 u127 127),(R Z4494 u100 100)⟩,⟨⟨Z864,Z6832,Z864,Z864⟩,(R u102 Z1899 102),Z3341,(R (R (R Z4840 u76 76) u100 100) u107 107)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5392,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u71 Z1163 71),Z7138,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R Z2346 u110 110) u125 125),Z3716⟩,⟨⟨(R u71 Z370 71),(R Z5681 u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1388,Z7642,Z1388,Z1388⟩,(R u52 Z2677 52),(R Z4074 u100 100)⟩,⟨⟨Z683,Z6735,Z683,Z683⟩,(R u1 Z1663 1),(R Z2930 u116 116),(R (R Z4615 u107 107) u124 124)⟩,⟨⟨(R u84 Z906 84),Z6868,(R u84 Z906 84),(R u84 Z906 84)⟩,(R u102 Z1966 102),Z3413,(R (R Z4896 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5031,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1010 84),Z6940,(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u71 Z2021 71),Z3501⟩,⟨⟨(R u102 Z288 102),(R Z5450 u100 100),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u84 Z1225 84),Z7273,(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u112 (R Z2504 u110 110) 112),Z3824⟩,⟨⟨(R u106 Z486 106),(R (R Z5795 u107 107) u127 127),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R (R u93 Z1499 93) u125 125),Z7777,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R Z2771 u125 125),(R Z4267 u100 100)⟩,⟨⟨(R u71 Z745 71),Z6763,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1765,(R u57 Z3032 57),Z4696⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5256 u100 100) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1072,(R Z6995 u28 28),Z1072,Z1072⟩,(R u121 (R u106 Z2119 106) 121),Z3566⟩,⟨⟨(R u71 Z322 71),(R Z5501 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1277 121),Z7437,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u52 Z2564 52),Z3866⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z5835 u124 124),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R Z1579 u29 29),Z2839,(R Z4363 u124 124)⟩,⟨⟨(R u1 Z814 1),Z6806,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1822,(R u126 (R u112 Z3304 112) 126),(R (R Z4732 u124 124) u127 127)⟩⟩,⟨⟨⟨Z88,(R Z5350 u124 124),Z88,Z88⟩,⟨Z1126,Z7069,Z1126,Z1126⟩,(R u46 Z2296 46),Z3620⟩,⟨⟨(R u7 Z341 7),Z5640,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1340 u122 122),(R Z7524 u28 28),(R Z1340 u122 122),(R Z1340 u122 122)⟩,(R Z2660 u116 116),(R Z4018 u76 76)⟩,⟨⟨Z652,(R (R Z5871 u124 124) u127 127),Z652,Z652⟩,Z1638,(R Z2876 u127 127),(R Z4503 u100 100)⟩,⟨⟨Z884,(R Z6841 u28 28),Z884,Z884⟩,(R u102 Z1905 102),Z3355,(R (R Z4845 u76 76) u100 100)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z5403,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u71 Z1171 71),Z7173,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2413,Z3733⟩,⟨⟨(R u65 Z415 65),(R (R Z5686 u100 100) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1393,Z7673,Z1393,Z1393⟩,Z2719,(R Z4116 u124 124)⟩,⟨⟨Z695,Z6742,Z695,Z695⟩,(R u65 Z1694 65),(R (R (R u57 Z2948 57) u58 58) u61 61),Z4631⟩,⟨⟨(R Z938 u20 20),Z6889,(R Z938 u20 20),(R Z938 u20 20)⟩,(R (R u102 Z1974 102) u110 110),Z3428,(R Z4925 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5045 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z6964,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,Z2030,Z3521⟩,⟨⟨(R u102 Z292 102),(R Z5475 u107 107),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1235,(R Z7310 u28 28),Z1235,Z1235⟩,(R u57 Z2516 57),Z3833⟩,⟨⟨Z500,(R (R Z5809 u107 107) u124 124),Z500,Z500⟩,⟨(R u126 (R u93 Z1536 93) 126),Z7822,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,(R u126 Z2807 126),Z4295⟩,⟨⟨Z758,Z6780,Z758,Z758⟩,Z1782,(R (R (R Z3069 u107 107) u124 124) u127 127),(R Z4702 u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5290 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1082,Z7009,Z1082,Z1082⟩,(R u108 (R u106 Z2166 106) 108),Z3572⟩,⟨⟨(R u71 Z327 71),(R (R Z5589 u100 100) u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1309 u28 28) u30 30),(R Z7447 u28 28),(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,(R (R Z2610 u116 116) u122 122),Z3881⟩,⟨⟨Z599,(R Z5855 u124 124),Z599,Z599⟩,Z1584,Z2848,Z4447⟩,⟨⟨(R u65 Z840 65),Z6811,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u52 Z1830 52),Z3319,(R Z4793 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5358 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1135 7),Z7075,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u46 Z2304 46),Z3647⟩,⟨⟨(R u71 Z361 71),(R Z5648 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1363 u28 28),Z7547,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R Z2664 u116 116),(R Z4031 u76 76)⟩,⟨⟨Z663,Z6715,Z663,Z663⟩,Z1646,(R (R Z2902 u54 54) u64 64),(R (R Z4508 u100 100) u124 124)⟩,⟨⟨(R u84 Z892 84),Z6849,(R u84 Z892 84),(R u84 Z892 84)⟩,(R u102 Z1951 102),Z3375,(R (R Z4870 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5409,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1182,Z7195,Z1182,Z1182⟩,Z2420,Z3757⟩,⟨⟨(R u65 Z424 65),(R (R Z5696 u100 100) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1431 84),Z7698,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R (R Z2743 u54 54) u61 61),(R Z4206 u100 100)⟩,⟨⟨(R Z704 u110 110),Z6748,(R Z704 u110 110),(R Z704 u110 110)⟩,(R u65 Z1701 65),(R u121 Z2961 121),Z4674⟩,⟨⟨(R u84 Z947 84),Z6902,(R u84 Z947 84),(R u84 Z947 84)⟩,(R u7 Z1986 7),Z3441,(R Z4954 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4996 u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z997 84),Z6920,(R u84 Z997 84),(R u84 Z997 84)⟩,(R u7 Z1997 7),Z3452⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5415 u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1205 u20 20),(R Z7248 u28 28),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u112 (R u108 Z2485 108) 112),Z3783⟩,⟨⟨Z452,(R (R Z5701 u100 100) u127 127),Z452,Z452⟩,⟨(R u93 Z1485 93),(R Z7733 u28 28),(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2758,Z4239⟩,⟨⟨(R u7 Z720 7),(R Z6754 u28 28),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u106 (R u102 Z1743 102) 106),(R u57 Z3019 57),Z4683⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5054 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1044 u29 29),Z6975,(R Z1044 u29 29),(R Z1044 u29 29)⟩,(R u112 (R u102 Z2071 102) 112),Z3531⟩,⟨⟨(R u7 Z309 7),(R Z5486 u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u57 Z1251 57),(R Z7356 u28 28),(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R u121 Z2542 121),Z3858⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5823,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,(R u126 Z1545 126),(R u126 Z2816 126),Z4319⟩,⟨⟨(R Z782 u48 48),Z6786,(R Z782 u48 48),(R Z782 u48 48)⟩,(R (R Z1813 u100 100) u107 107),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z4716 u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5310 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1102 u30 30) u54 54),Z7038,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,Z2206,Z3613⟩,⟨⟨(R u71 Z332 71),(R (R Z5596 u100 100) u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1322,Z7473,Z1322,Z1322⟩,(R u52 Z2620 52),Z3886⟩,⟨⟨Z629,(R Z5861 u127 127),Z629,Z629⟩,Z1606,Z2858,(R Z4482 u100 100)⟩,⟨⟨(R u65 Z854 65),Z6820,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1871,Z3335,(R (R Z4826 u76 76) u100 100)⟩⟩,⟨⟨⟨Z141,(R Z5384 u107 107),Z141,Z141⟩,⟨(R u7 Z1148 7),Z7121,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R Z2342 u110 110) u125 125),Z3663⟩,⟨⟨(R u71 Z367 71),(R (R Z5677 u100 100) u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1374,Z7613,Z1374,Z1374⟩,(R u52 Z2671 52),(R (R Z4046 u76 76) u127 127)⟩,⟨⟨Z679,Z6731,Z679,Z679⟩,Z1655,(R Z2926 u116 116),(R Z4603 u107 107)⟩,⟨⟨(R u84 Z903 84),Z6863,(R u84 Z903 84),(R u84 Z903 84)⟩,(R u102 Z1960 102),Z3386,(R (R Z4892 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5001 u100 100) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1004 84),Z6931,(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R u71 Z2016 71),Z3472⟩,⟨⟨(R Z270 u38 38),(R (R Z5445 u100 100) u107 107),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u84 Z1220 84),(R Z7252 u28 28),(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R u112 (R u108 Z2497 108) 112),Z3806⟩,⟨⟨Z483,(R (R Z5705 u100 100) u124 124),Z483,Z483⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z7747 u28 28),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,(R Z2767 u125 125),Z4255⟩,⟨⟨(R u71 Z733 71),Z6758,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u106 (R u102 Z1756 102) 106),(R u57 Z3029 57),(R Z4688 u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5245 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1060 93),Z6991,(R u93 Z1060 93),(R u93 Z1060 93)⟩,(R u57 Z2095 57),Z3547⟩,⟨⟨(R u71 Z319 71),(R Z5497 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1271 121),Z7416,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u121 Z2550 121),Z3862⟩,⟨⟨Z548,(R Z5830 u124 124),Z548,Z548⟩,Z1562,Z2827,Z4348⟩,⟨⟨(R u112 Z800 112),Z6795,(R u112 Z800 112),(R u112 Z800 112)⟩,(R Z1817 u107 107),(R (R Z3233 u61 61) u64 64),(R Z4723 u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5340 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1123,Z7053,Z1123,Z1123⟩,(R Z2212 u44 44),Z3617⟩,⟨⟨(R u7 Z337 7),Z5629,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1337 u122 122),Z7513,(R Z1337 u122 122),(R Z1337 u122 122)⟩,Z2655,Z3955⟩,⟨⟨(R u93 Z641 93),(R Z5867 u127 127),(R u93 Z641 93),(R u93 Z641 93)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z2873 u127 127),(R Z4495 u100 100)⟩,⟨⟨Z869,Z6838,Z869,Z869⟩,(R u102 Z1900 102),Z3351,(R (R Z4841 u76 76) u100 100)⟩⟩,⟨⟨⟨Z163,Z5394,Z163,Z163⟩,⟨(R u71 Z1165 71),Z7152,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u62 (R u46 Z2358 46) 62),Z3718⟩,⟨⟨(R u1 Z389 1),(R Z5682 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1389,(R Z7645 u28 28),Z1389,Z1389⟩,(R u52 Z2678 52),Z4099⟩,⟨⟨Z686,(R Z6738 u28 28),Z686,Z686⟩,(R u1 Z1672 1),(R u57 Z2941 57),(R (R Z4616 u107 107) u124 124)⟩,⟨⟨Z908,Z6871,Z908,Z908⟩,(R u102 Z1969 102),Z3422,(R (R Z4899 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5033,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1017 84),Z6943,(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u71 Z2022 71),Z3503⟩,⟨⟨(R u102 Z289 102),(R Z5451 u100 100),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u84 Z1226 84),Z7295,(R u84 Z1226 84),(R u84 Z1226 84)⟩,Z2507,Z3825⟩,⟨⟨(R Z487 u76 76),(R Z5804 u107 107),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z7798,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,(R u126 Z2800 126),(R Z4279 u107 107)⟩,⟨⟨(R u71 Z746 71),Z6772,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1767,(R u57 Z3033 57),Z4698⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5283 u107 107) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1076,(R Z6998 u28 28),Z1076,Z1076⟩,(R u121 Z2126 121),Z3568⟩,⟨⟨(R u71 Z324 71),(R Z5504 u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z7444 u28 28),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,(R (R Z2585 u54 54) u58 58),Z3868⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z5836 u127 127),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R u93 Z1580 93),Z2840,(R Z4364 u124 124)⟩,⟨⟨(R u1 Z817 1),(R Z6808 u28 28),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u52 Z1824 52),(R u126 Z3305 126),(R (R Z4749 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5354 u100 100) u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1127,Z7070,Z1127,Z1127⟩,(R u46 Z2297 46),Z3642⟩,⟨⟨(R u7 Z342 7),(R Z5641 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1341,(R Z7525 u28 28),Z1341,Z1341⟩,(R Z2661 u116 116),(R Z4019 u76 76)⟩,⟨⟨Z653,(R (R Z5872 u124 124) u127 127),Z653,Z653⟩,Z1640,(R Z2877 u127 127),(R Z4504 u100 100)⟩,⟨⟨(R Z885 u20 20),(R Z6843 u28 28),(R Z885 u20 20),(R Z885 u20 20)⟩,Z1911,Z3357,(R (R Z4846 u76 76) u100 100)⟩⟩,⟨⟨⟨Z194,Z5405,Z194,Z194⟩,⟨(R u71 Z1172 71),(R Z7178 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2415,Z3735⟩,⟨⟨(R u65 Z418 65),(R Z5693 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1421,(R Z7690 u28 28),Z1421,Z1421⟩,Z2735,Z4191⟩,⟨⟨(R Z701 u110 110),Z6743,(R Z701 u110 110),(R Z701 u110 110)⟩,(R u65 Z1695 65),(R u121 Z2955 121),Z4640⟩,⟨⟨(R Z940 u20 20),(R Z6891 u28 28),(R Z940 u20 20),(R Z940 u20 20)⟩,(R (R u102 Z1975 102) u110 110),Z3430,Z4931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5046 u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z6965,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,(R u112 (R u102 Z2058 102) 112),Z3524⟩,⟨⟨(R u102 Z293 102),(R Z5478 u107 107),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u57 Z1239 57),Z7337,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u57 Z2518 57),Z3835⟩,⟨⟨Z503,(R (R Z5810 u107 107) u127 127),Z503,Z503⟩,⟨(R u126 Z1539 126),Z7824,(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R u126 Z2809 126),Z4303⟩,⟨⟨Z769,Z6782,Z769,Z769⟩,Z1787,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z4703 u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5300,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1088,Z7011,Z1088,Z1088⟩,(R u108 (R u106 Z2177 106) 108),Z3575⟩,⟨⟨(R u71 Z328 71),(R Z5590 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z7454,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R Z2611 u122 122),Z3882⟩,⟨⟨(R Z620 u29 29),(R Z5856 u127 127),(R Z620 u29 29),(R Z620 u29 29)⟩,Z1585,Z2852,Z4451⟩,⟨⟨(R u65 Z843 65),Z6812,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1831,Z3321,(R Z4794 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5359 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1137 7),Z7076,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2310,Z3649⟩,⟨⟨(R u71 Z362 71),(R Z5650 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1364 u28 28),Z7587,(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2665,(R Z4038 u76 76)⟩,⟨⟨(R u46 Z665 46),Z6716,(R u46 Z665 46),(R u46 Z665 46)⟩,Z1649,Z2907,(R (R Z4510 u100 100) u127 127)⟩,⟨⟨(R u84 Z894 84),Z6850,(R u84 Z894 84),(R u84 Z894 84)⟩,(R u102 Z1953 102),Z3378,(R (R (R Z4874 u76 76) u107 107) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5410 u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1184,Z7199,Z1184,Z1184⟩,(R Z2423 u48 48),Z3763⟩,⟨⟨(R u65 Z427 65),(R (R Z5697 u100 100) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1443 u76 76) u124 124),Z7713,(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,(R (R Z2744 u54 54) u61 61),(R Z4207 u100 100)⟩,⟨⟨(R u7 Z707 7),Z6749,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u65 Z1703 65),(R u121 Z2962 121),Z4675⟩,⟨⟨(R u84 Z950 84),Z6905,(R u84 Z950 84),(R u84 Z950 84)⟩,(R u7 Z1990 7),Z3443,Z4960⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18088 ok18088)
