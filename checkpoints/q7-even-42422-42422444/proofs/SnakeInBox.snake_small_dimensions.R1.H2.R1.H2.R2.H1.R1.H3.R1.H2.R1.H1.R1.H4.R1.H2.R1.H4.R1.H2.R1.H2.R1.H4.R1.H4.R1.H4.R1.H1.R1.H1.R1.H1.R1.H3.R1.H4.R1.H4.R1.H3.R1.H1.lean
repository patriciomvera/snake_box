import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1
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
private def s37928 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162431) (lf 57349) (lf 57349)) (node (lf 3422871587) (lf 3489988636) (lf 3422871587) (lf 3422871587)) (node (lf 14564335753) (lf 1144034160575987764) (lf 14564335753) (lf 14564335753)) (node (lf 123710025212065) (lf 1103503968992739416) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 1188972292462395396) (lf 3506533) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 129204227498147) (lf 981902372551442460) (lf 129204227498147) (lf 129204227498147)) (node (lf 14027448519) (lf 1053954470105104460) (lf 14027448519) (lf 14027448519)) (node (lf 15906726061) (lf 8191020978444014092300) (lf 15906726061) (lf 15906726061))) (node (node (lf 10805715081) (lf 123151744991243) (lf 10805715081) (lf 10805715081)) (node (lf 3691421747) (lf 1026932871938015272) (lf 3691421747) (lf 3691421747)) (node (lf 9003002017000365523092) (lf 9371999957110039068772) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1859763) (lf 7969930276531855818784) (lf 1859763) (lf 1859763))) (node (node (lf 12416458889) (lf 136347495333899) (lf 12416458889) (lf 12416458889)) (node (lf 13356277955) (lf 8855401020266358947884) (lf 13356277955) (lf 13356277955)) (node (lf 122610379350171) (lf 1103472079396962336) (lf 122610379350171) (lf 122610379350171)) (lf 3293449))) (node (node (node (lf 1204357) (lf 3342663) (lf 1204357) (lf 1204357)) (node (lf 29140078370853) (lf 963864884028997660) (lf 29140078370853) (lf 29140078370853)) (node (lf 129207314784459) (lf 1080992560946430004) (lf 129207314784459) (lf 129207314784459)) (node (lf 6913024067) (lf 828744803935240200) (lf 6913024067) (lf 6913024067))) (node (node (lf 81000833945388945089052676) (lf 3408241) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390292645) (lf 123152148201500) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192721) (lf 9371972926716181774420) (lf 62128917192721) (lf 62128917192721)) (node (lf 69826438324327) (lf 909828289194442764) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14161191059) (lf 139647037456412) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503578662) (lf 1117012562409111592) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135804250415303) (lf 1103478674856214536) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986667575) (lf 828755801064947750) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698143899) (lf 963886874261880839) (lf 14698143899) (lf 14698143899)) (node (lf 11953868503918561476612) (lf 1144008871808647212) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15101305045) (lf 1103490771363348516) (lf 15101305045) (lf 15101305045)) (lf 3227925))) (node (node (node (lf 2483101701) (lf 3391829) (lf 2483101701) (lf 2483101701)) (node (lf 125355869642884) (lf 6845530140) (lf 125355869642884) (lf 125355869642884)) (node (lf 1495237412451287052) (lf 9150539923744552026166) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 61029808365639) (lf 747672309095251976) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 647215) (lf 3187075) (lf 647215) (lf 647215)) (node (lf 3288719399) (lf 1144042956669141020) (lf 3288719399) (lf 3288719399)) (node (lf 15101206673) (lf 1008923971121053782) (lf 15101206673) (lf 15101206673)) (node (lf 1080995317913600174) (lf 8191102047635353419796) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 14295408787) (lf 136348502523944) (lf 14295408787) (lf 14295408787)) (node (lf 1515703) (lf 819749693805723692) (lf 1515703) (lf 1515703)) (node (lf 66526963769429) (lf 1103475376589717516) (lf 66526963769429) (lf 66526963769429)) (node (lf 1121531563521802424) (lf 8191327237512327004198) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 4228128799) (lf 1008923973335646294) (lf 4228128799) (lf 4228128799)) (node (lf 125907840311429) (lf 963882476215304244) (lf 125907840311429) (lf 125907840311429)) (node (lf 105785658228184424395685918) (lf 1103478677137915946) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3277089))) (node (node (node (lf 13221666949) (lf 3473755) (lf 13221666949) (lf 13221666949)) (node (lf 26940786663461) (lf 954875276826345500) (lf 26940786663461) (lf 26940786663461)) (node (lf 8707800064226900869260) (lf 1080963973644075062) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1630363545429098538) (lf 8191246156226359771144) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 7600842271574581133446) (lf 2684583947) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 26941189365801) (lf 112155286732840) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430134467) (lf 8855491117547673960538) (lf 14430134467) (lf 14430134467)) (node (lf 16174948529) (lf 972878684648833046) (lf 16174948529) (lf 16174948529))) (node (node (lf 10805764245) (lf 123151745187851) (lf 10805764245) (lf 10805764245)) (node (lf 1432179319744348190) (lf 8412535047308448284716) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 15101272277) (lf 1103496267847827476) (lf 15101272277) (lf 15101272277)) (lf 3187075)) (node (node (lf 53328528777233) (lf 1117015861950873696) (lf 53328528777233) (lf 53328528777233)) (node (lf 14564253893) (lf 1117009263874179124) (lf 14564253893) (lf 14564253893)) (node (lf 8265145767599913156766) (lf 134706147819630) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3244331)))) (node (node (node (node (lf 548869) (lf 3350935) (lf 548869) (lf 548869)) (node (lf 12013838499) (lf 117653515862044) (lf 12013838499) (lf 12013838499)) (node (lf 1663051) (lf 1080987063388209204) (lf 1663051) (lf 1663051)) (node (lf 123709890961617) (lf 6124949611188743929864) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1138699) (lf 3424615) (lf 1138699) (lf 1138699)) (node (lf 8633859947400709554314) (lf 1053959967663112220) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14966972619) (lf 9372026965513663807564) (lf 14966972619) (lf 14966972619)) (node (lf 15906676941) (lf 7674539165976971395084) (lf 15906676941) (lf 15906676941))) (node (node (lf 14027071633) (lf 9060532252) (lf 14027071633) (lf 14027071633)) (node (lf 1499315) (lf 963886874261880872) (lf 1499315) (lf 1499315)) (node (lf 52232775720983) (lf 1117024657037197414) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007269) (lf 6494019616045590200356) (lf 2007269) (lf 2007269))) (node (node (lf 828750302433935496) (lf 139646432870411) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 13624729795) (lf 8412697176895033917484) (lf 13624729795) (lf 13624729795)) (node (lf 122610245066955) (lf 134702523744288) (lf 122610245066955) (lf 122610245066955)) (lf 3244301))) (node (node (node (lf 1335431) (lf 3342667) (lf 1335431) (lf 1335431)) (node (lf 55528894275589) (lf 94564845453340) (lf 55528894275589) (lf 55528894275589)) (node (lf 129207314768067) (lf 1144046255204073524) (lf 129207314768067) (lf 129207314768067)) (node (lf 15369789603) (lf 8191029983444245594120) (lf 15369789603) (lf 15369789603))) (node (node (lf 774698310208405636) (lf 3359091) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130303739125925) (lf 1144037459110920220) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027448525) (lf 1144030862041202772) (lf 14027448525) (lf 14027448525)) (node (lf 110620845065368920025317422) (lf 8191264172823892541452) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12013756563) (lf 3489988619) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957911) (lf 1144037459110920232) (lf 101717107957911) (lf 101717107957911)) (node (lf 122609976533143) (lf 1103490769484300296) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114783959) (lf 101166210334758) (lf 17114783959) (lf 17114783959))) (node (node (lf 18143888236557) (lf 981901273039798283) (lf 18143888236557) (lf 18143888236557)) (node (lf 14295802051) (lf 918834384642424884) (lf 14295802051) (lf 14295802051)) (node (lf 1826911) (lf 1103503965503078436) (lf 1826911) (lf 1826911)) (lf 3227927))) (node (node (node (lf 4630618117) (lf 3359063) (lf 4630618117) (lf 4630618117)) (node (lf 56628003282983) (lf 139646432870428) (lf 56628003282983) (lf 56628003282983)) (node (lf 114912724082829) (lf 9150548930943806783542) (lf 114912724082829) (lf 114912724082829)) (node (lf 13208400242012121219142) (lf 7969741112153366380552) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1302673) (lf 3383707) (lf 1302673) (lf 1302673)) (node (lf 4228243499) (lf 94561490010152) (lf 4228243499) (lf 4228243499)) (node (lf 1728595) (lf 1053959967663243350) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 8191237155624174780436) (lf 1974385) (lf 1974385))) (node (node (lf 30238650327059) (lf 94567328546860) (lf 30238650327059) (lf 30238650327059)) (node (lf 12013887643) (lf 981879282806980652) (lf 12013887643) (lf 12013887643)) (node (lf 1549304248956297300) (lf 1103492968776024076) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 16376496348) (lf 118759604551742) (lf 16376496348) (lf 16376496348))) (node (node (lf 6375596059) (lf 1053959967663112203) (lf 6375596059) (lf 6375596059)) (node (lf 56630687883331) (lf 112157031759924) (lf 56630687883331) (lf 56630687883331)) (node (lf 123710025162959) (lf 1103490772168654896) (lf 123710025162959) (lf 123710025162959)) (lf 3309861))) (node (node (node (lf 73735) (lf 3277151) (lf 73735) (lf 73735)) (node (lf 1333091880732508196) (lf 1053954470104891420) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1695823) (lf 9371999931821271629878) (lf 1695823) (lf 1695823)) (node (lf 131407546245347) (lf 5903624713299868942348) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 3288473613) (lf 3489890311) (lf 3288473613) (lf 3288473613)) (node (lf 11215841098488869093392) (lf 123151745187880) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48933972369429) (lf 9150612004428334268512) (lf 48933972369429) (lf 48933972369429)) (node (lf 811091) (lf 7231844337501482516506) (lf 811091) (lf 811091))) (node (node (lf 10805764233) (lf 9060532276) (lf 10805764233) (lf 10805764233)) (node (lf 12416589985) (lf 9371765739143089799212) (lf 12416589985) (lf 12416589985)) (node (lf 16711950553) (lf 1103472078725873686) (lf 16711950553) (lf 16711950553)) (lf 3285391)) (node (node (lf 1319071) (lf 1117018060974129252) (lf 1319071) (lf 1319071)) (node (lf 1712327) (lf 1026938369496236084) (lf 1712327) (lf 1712327)) (node (lf 9371950412022486253726) (lf 134704670638142) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3244337)))) (node (node (node (node (lf 286731) (lf 3227973) (lf 286731) (lf 286731)) (node (lf 15235080355) (lf 128649974317084) (lf 15235080355) (lf 15235080355)) (node (lf 99739700883462732043010058) (lf 1053967664244621364) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1013431976714764448) (lf 6124985639985762959368) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 614411) (lf 3391851) (lf 614411) (lf 614411)) (node (lf 26941055131661) (lf 1008926169741606940) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040845519) (lf 8855401042256591503444) (lf 16040845519) (lf 16040845519)) (node (lf 62129856929895) (lf 7969714092754625363980) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1543675923) (lf 128649974218763) (lf 1543675923) (lf 1543675923)) (node (lf 1466515) (lf 1053958868151468072) (lf 1466515) (lf 1466515)) (node (lf 52232641372183) (lf 9372063010803357253738) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147495) (lf 7453277329477995986980) (lf 8121147495) (lf 8121147495))) (node (node (lf 972878685320429704) (lf 963870384875814966) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 15235375299) (lf 8412724198492798189612) (lf 15235375299) (lf 15235375299)) (node (lf 999920078253867210) (lf 1103500666699710496) (lf 999920078253867210) (lf 999920078253867210)) (lf 3211535))) (node (node (node (lf 1597579) (lf 3490125) (lf 1597579) (lf 1597579)) (node (lf 88255274414894044026257412) (lf 1144008871808172060) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8634058123378647646346) (lf 9150503894947532996662) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 195719848542276) (lf 720650711330979848) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 918828891447050372) (lf 3252619) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 130303739076749) (lf 1117018059967332380) (lf 130303739076749) (lf 130303739076749)) (node (lf 16174948559) (lf 9150666041026793046100) (lf 16174948559) (lf 16174948559)) (node (lf 132507192090831) (lf 7969714097152671875092) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 46731190509587) (lf 116553870016519) (lf 46731190509587) (lf 46731190509587)) (node (lf 100617327796375) (lf 128649974825000) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571222) (lf 1103503963624030216) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2039929) (lf 936849888703545382) (lf 2039929) (lf 2039929))) (node (node (lf 1946378253) (lf 116557293076564) (lf 1946378253) (lf 1946378253)) (node (lf 125908377182403) (lf 1008906378532012084) (lf 125908377182403) (lf 125908377182403)) (node (lf 69825498701911) (lf 134701314981926) (lf 69825498701911) (lf 69825498701911)) (lf 3162395))) (node (node (node (lf 9463472261) (lf 3178841) (lf 9463472261) (lf 9463472261)) (node (lf 88859811084653856798556166) (lf 981884780365135900) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130305886871693) (lf 1008906378935009334) (lf 130305886871693) (lf 130305886871693)) (node (lf 1974501) (lf 7453277314084833198088) (lf 1974501) (lf 1974501))) (node (node (lf 1433739) (lf 3506559) (lf 1433739) (lf 1433739)) (node (lf 7449600047) (lf 963864884028997672) (lf 7449600047) (lf 7449600047)) (node (lf 6107619411) (lf 9372026971011221946454) (lf 6107619411) (lf 6107619411)) (node (lf 202317723467824) (lf 8781650059574266019860) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 10256777031044682629126) (lf 100064618266676) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11946770586) (lf 1053936877918650412) (lf 11946770586) (lf 11946770586)) (node (lf 14564384981) (lf 1103469879568367636) (lf 14564384981) (lf 14564384981)) (node (lf 1720444884563640382) (lf 999907981276201030) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10805829787) (lf 1144031962157006934) (lf 10805829787) (lf 10805829787)) (node (lf 12027736550504384708614) (lf 1144026463994478644) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 140202833862815) (lf 1103503966308384816) (lf 140202833862815) (lf 140202833862815)) (lf 3260711))) (node (node (node (lf 1122439) (lf 3408225) (lf 1122439) (lf 1122439)) (node (lf 1400875) (lf 981901273039798300) (lf 1400875) (lf 1400875)) (node (lf 7449747535) (lf 8265096220299510841420) (lf 7449747535) (lf 7449747535)) (node (lf 1071986469458690250) (lf 6493920523659648335884) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 5435957257) (lf 100064618266652) (lf 5435957257) (lf 5435957257)) (node (lf 132503030849709) (lf 131948911951912) (lf 132503030849709) (lf 132503030849709)) (node (lf 1531272257522515988) (lf 1117015860944093280) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2023669) (lf 6125057710773940551712) (lf 2023669) (lf 2023669))) (node (node (lf 14563860617) (lf 128649974415371) (lf 14563860617) (lf 14563860617)) (node (lf 1441952) (lf 8412670155297269645356) (lf 1441952) (lf 1441952)) (node (lf 1794139) (lf 1103489670912180246) (lf 1794139) (lf 1794139)) (lf 3482023)) (node (node (lf 15100813457) (lf 1080992560946429963) (lf 15100813457) (lf 15100813457)) (node (lf 1630345) (lf 1117010363385823284) (lf 1630345) (lf 1630345)) (node (lf 53332689952801) (lf 1103500669115629636) (lf 53332689952801) (lf 53332689952801)) (lf 3473717)))) (node (node (node (node (lf 548899) (lf 3211591) (lf 548899) (lf 548899)) (node (lf 1351717) (lf 94561490010140) (lf 1351717) (lf 1351717)) (node (lf 120410416455883) (lf 128649974825012) (lf 120410416455883) (lf 120410416455883)) (node (lf 1859683) (lf 7969660047360073564168) (lf 1859683) (lf 1859683))) (node (node (lf 1663115) (lf 3285391) (lf 1663115) (lf 1663115)) (node (lf 3288703013) (lf 1080983764853276700) (lf 3288703013) (lf 3288703013)) (node (lf 62128917192783) (lf 8412724220483030745172) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826572574823) (lf 7969732107153134878732) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 82814444134824463330082835) (lf 136347495137287) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1387137825643986964) (lf 1026938369496236072) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 103367511405016791359471638) (lf 1103464381204840456) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8523800663) (lf 972878685588357156) (lf 8523800663) (lf 8523800663))) (node (node (lf 85232590831888008332066826) (lf 1116992772206690358) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55531042021443) (lf 9150593961442522431532) (lf 55531042021443) (lf 55531042021443)) (node (lf 999919527894007962) (lf 1103478676735262756) (lf 999919527894007962) (lf 999919527894007962)) (lf 3326223))) (node (node (node (lf 7158066364012550996100) (lf 3260753) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125355869642914) (lf 117653515960348) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535388921869) (lf 8412670160794827784246) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906676901) (lf 738665109840494600) (lf 15906676901) (lf 15906676901))) (node (node (lf 647185) (lf 3449251) (lf 647185) (lf 647185)) (node (lf 1062944631225090188) (lf 136347495743516) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 132506252353741) (lf 981902373356781654) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203773485263) (lf 828752501322055700) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10182836931262867980292) (lf 117653515862027) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1107986675685277846) (lf 1117021358502264872) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1777753) (lf 1103466580496564236) (lf 1777753) (lf 1777753)) (node (lf 25233924184) (lf 7969885243834116915238) (lf 25233924184) (lf 25233924184))) (node (node (lf 1946329101) (lf 1117009265149542484) (lf 1946329101) (lf 1946329101)) (node (lf 15369674949) (lf 1080963973643681844) (lf 15369674949) (lf 15369674949)) (node (lf 69825364451415) (lf 1103496269055787046) (lf 69825364451415) (lf 69825364451415)) (lf 3293467))) (node (node (node (lf 10000375941) (lf 3342681) (lf 10000375941) (lf 10000375941)) (node (lf 95668720124038) (lf 1053942375476805660) (lf 95668720124038) (lf 95668720124038)) (node (lf 121509793800333) (lf 8855464076158700388406) (lf 121509793800333) (lf 121509793800333)) (node (lf 1925227) (lf 972878683709308936) (lf 1925227) (lf 1925227))) (node (node (lf 1695879) (lf 100064618266635) (lf 1695879) (lf 1695879)) (node (lf 11745452199) (lf 1053936877918584872) (lf 11745452199) (lf 11745452199)) (node (lf 14698586323) (lf 8855464095949909688410) (lf 14698586323) (lf 14698586323)) (node (lf 132507191877809) (lf 7305658333195195957270) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12282224791) (lf 119852807651339) (lf 12282224791) (lf 12282224791)) (node (lf 368669) (lf 7822239236948668891180) (lf 368669) (lf 368669)) (node (lf 1777879) (lf 134702523645972) (lf 1777879) (lf 1777879)) (node (lf 17114775790) (lf 999917876880851032) (lf 17114775790) (lf 17114775790))) (node (node (lf 14966579355) (lf 1080983764853276683) (lf 14966579355) (lf 14966579355)) (node (lf 14430036163) (lf 1026937269984591924) (lf 14430036163) (lf 14430036163)) (node (lf 140202699612319) (lf 134703731900490) (lf 140202699612319) (lf 140202699612319)) (lf 3457321))) (node (node (node (lf 1122313) (lf 3375461) (lf 1122313) (lf 1122313)) (node (lf 10994736874783047434250) (lf 1053958868151468060) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6375989319) (lf 9150548943038434689100) (lf 6375989319) (lf 6375989319)) (node (lf 1071985919098699946) (lf 7305577262904345001996) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 9731940489) (lf 119852807454727) (lf 9731940489) (lf 9731940489)) (node (lf 132503030833297) (lf 1008906378532012072) (lf 132503030833297) (lf 132503030833297)) (node (lf 121510330671253) (lf 1080989262411513956) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023651) (lf 7305658338692754096160) (lf 2023651) (lf 2023651))) (node (node (lf 14563942549) (lf 131948911951883) (lf 14563942549) (lf 14563942549)) (node (lf 5033730115) (lf 9371900847131911159852) (lf 5033730115) (lf 5033730115)) (node (lf 1558297154224209946) (lf 1103500666028621846) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3178761)) (node (node (lf 2617548835) (lf 1117024658043895920) (lf 2617548835) (lf 2617548835)) (node (lf 1777861) (lf 119853613269044) (lf 1777861) (lf 1777861)) (node (lf 12986944728738332016672) (lf 1103496271471706186) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3408183))))) (node (node (node (node (node (lf 90117) (lf 3244351) (lf 90117) (lf 90117)) (node (lf 6644097059) (lf 100059182333980) (lf 6644097059) (lf 6644097059)) (node (lf 1712265) (lf 1026943867054456884) (lf 1712265) (lf 1712265)) (node (lf 123710025179345) (lf 1103512765085892696) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1188972292932182022) (lf 3539301) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 15772000427) (lf 1008923970718318620) (lf 15772000427) (lf 15772000427)) (node (lf 14966989007) (lf 1144026463994691660) (lf 14966989007) (lf 14966989007)) (node (lf 16175177957) (lf 8781316788803793485836) (lf 16175177957) (lf 16175177957))) (node (node (lf 11879456905) (lf 125351036682247) (lf 11879456905) (lf 11879456905)) (node (lf 3557187619) (lf 1053954470104891432) (lf 3557187619) (lf 3557187619)) (node (lf 9003002018649834291348) (lf 1080992560946430054) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1728691) (lf 828753601907441700) (lf 1728691) (lf 1728691))) (node (node (lf 14563942537) (lf 136348770959412) (lf 14563942537) (lf 14563942537)) (node (lf 13624713411) (lf 9150548925446248644652) (lf 13624713411) (lf 13624713411)) (node (lf 121510733439179) (lf 1103473178908606496) (lf 121510733439179) (lf 121510733439179)) (lf 3326217))) (node (node (node (lf 1335429) (lf 3162443) (lf 1335429) (lf 1335429)) (node (lf 55528357437477) (lf 981879282806915100) (lf 55528357437477) (lf 55528357437477)) (node (lf 120410416439491) (lf 1117021358502264884) (lf 120410416439491) (lf 120410416439491)) (node (lf 6913024035) (lf 675614715057192968) (lf 6913024035) (lf 6913024035))) (node (node (lf 81000834017446539126980612) (lf 3441009) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292621) (lf 1053965465221333020) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396644407632502292496) (lf 1053958868151615572) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 61030076833871) (lf 936849886958714892) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 10403111059) (lf 139646432673803) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544503578646) (lf 1026943867054456872) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 119311441649815) (lf 134702523547656) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114800375) (lf 828759099599880230) (lf 17114800375) (lf 17114800375))) (node (node (lf 14698111123) (lf 963886877550231636) (lf 14698111123) (lf 14698111123)) (node (lf 11953940561512599404548) (lf 9150638997438796218412) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15101305037) (lf 1103492970386636836) (lf 15101305037) (lf 15101305037)) (lf 3277077))) (node (node (node (lf 4630585349) (lf 3424597) (lf 4630585349) (lf 4630585349)) (node (lf 1368103) (lf 128649974415388) (lf 1368103) (lf 1368103)) (node (lf 1495239061920055308) (lf 9371900852629469298742) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 56631493189671) (lf 7305658325498614562824) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 81605370723245044590002182) (lf 3219847) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228259887) (lf 1117024657037197340) (lf 4228259887) (lf 4228259887)) (node (lf 16174948497) (lf 8855446079352376918102) (lf 16174948497) (lf 16174948497)) (node (lf 9372026984762365821102) (lf 8781397857995132813332) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14295408773) (lf 139647037456424) (lf 14295408773) (lf 14295408773)) (node (lf 16711622839) (lf 918828887084269612) (lf 16711622839) (lf 16711622839)) (node (lf 1549291054346977364) (lf 1103478675124649996) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 2007277) (lf 8781623047872106397734) (lf 2007277) (lf 2007277))) (node (node (lf 6375612447) (lf 1008923973604081750) (lf 6375612447) (lf 6375612447)) (node (lf 125908377182341) (lf 981896874993221684) (lf 125908377182341) (lf 125908377182341)) (node (lf 123710025195727) (lf 1103500667370799146) (lf 123710025195727) (lf 123710025195727)) (lf 3326241))) (node (node (node (lf 13221798021) (lf 3490139) (lf 13221798021) (lf 13221798021)) (node (lf 22542605918217) (lf 963882476215304220) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707854109071898132620) (lf 1116992771199909942) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1630363545428901930) (lf 8781650052977196253192) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1187857) (lf 94567060045852) (lf 1187857) (lf 1187857)) (node (lf 62125695688745) (lf 116553870114856) (lf 62125695688745) (lf 62125695688745)) (node (lf 14430134419) (lf 9150666044325327929434) (lf 14430134419) (lf 14430134419)) (node (lf 1085498367919390896) (lf 999900282413105174) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10134659209) (lf 123154631229492) (lf 10134659209) (lf 10134659209)) (node (lf 1432213954964602910) (lf 819749697026965548) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 16711885013) (lf 1103500665894404116) (lf 16711885013) (lf 16711885013)) (lf 3195139)) (node (node (lf 1297054836638056464) (lf 1117015862219309152) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 1630405) (lf 1144030862041055284) (lf 1630405) (lf 1630405)) (node (lf 9371954918371161194654) (lf 134703328297022) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3309867)))) (node (node (node (node (lf 155655) (lf 3547567) (lf 155655) (lf 155655)) (node (lf 15235063971) (lf 119852807553052) (lf 15235063971) (lf 15235063971)) (node (lf 50033081294923) (lf 1117015860944044084) (lf 50033081294923) (lf 50033081294923)) (node (lf 123709890961569) (lf 630578718783406088) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 106507) (lf 3457383) (lf 106507) (lf 106507)) (node (lf 1417261) (lf 1080981565829988380) (lf 1417261) (lf 1417261)) (node (lf 16040714443) (lf 9372062994310682837068) (lf 16040714443) (lf 16040714443)) (node (lf 15906676909) (lf 7969687071156861091852) (lf 15906676909) (lf 15906676909))) (node (node (lf 14027202705) (lf 6845333515) (lf 14027202705) (lf 14027202705)) (node (lf 12282388643) (lf 1008922871206674472) (lf 12282388643) (lf 12282388643)) (node (lf 48934106488855) (lf 1144050653250650214) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007253) (lf 765702100767555620) (lf 2007253) (lf 2007253))) (node (node (lf 972865490509791368) (lf 139647305891892) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 14161600707) (lf 981879283612598316) (lf 14161600707) (lf 14161600707)) (node (lf 122610245066907) (lf 1103489671583268896) (lf 122610245066907) (lf 122610245066907)) (lf 3260685))) (node (node (node (lf 1597575) (lf 3375437) (lf 1597575) (lf 1597575)) (node (lf 88253503491431971867082756) (lf 1053936877918584860) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8043708269824413548682) (lf 1144050653250650164) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15772442819) (lf 6051252706886319079432) (lf 15772442819) (lf 15772442819))) (node (node (lf 918813498284261508) (lf 3391859) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 97318390243469) (lf 125351171489820) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085573325) (lf 8855491114249139077204) (lf 123709085573325) (lf 123709085573325)) (node (lf 110621361578709332567638062) (lf 8781650055176219508748) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 14161240211) (lf 9328558120) (lf 14161240211) (lf 14161240211)) (node (lf 101717107859607) (lf 125351171489832) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116066455) (lf 1103492968507588616) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783927) (lf 882806693175001126) (lf 17114783927) (lf 17114783927))) (node (node (lf 2214830107) (lf 1008922873824018516) (lf 2214830107) (lf 2214830107)) (node (lf 15369543875) (lf 954863182198259764) (lf 15369543875) (lf 15369543875)) (node (lf 53332690034775) (lf 1103512761596231716) (lf 53332690034775) (lf 53332690034775)) (lf 3277079))) (node (node (node (lf 2483200005) (lf 3408215) (lf 2483200005) (lf 2483200005)) (node (lf 56628540153895) (lf 918834384642424860) (lf 56628540153895) (lf 56628540153895)) (node (lf 121509793849541) (lf 9150566945342316298294) (lf 121509793849541) (lf 121509793849541)) (node (lf 13208400242012121219110) (lf 8191102041038283653128) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1433745) (lf 3408255) (lf 1433745) (lf 1433745)) (node (lf 7449468971) (lf 819749693805658152) (lf 7449468971) (lf 7449468971)) (node (lf 5839167571) (lf 1117010363385954390) (lf 5839167571) (lf 5839167571)) (node (lf 62129856716849) (lf 8191246162823429537812) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 47832446984211) (lf 1026915282100977708) (lf 47832446984211) (lf 47832446984211)) (node (lf 1458346) (lf 1008900880973856812) (lf 1458346) (lf 1458346)) (node (lf 123709622509781) (lf 1103496267310956556) (lf 123709622509781) (lf 123709622509781)) (node (lf 2089087) (lf 122058139484222) (lf 2089087) (lf 2089087))) (node (node (lf 4228112407) (lf 1080981567373705302) (lf 4228112407) (lf 4228112407)) (node (lf 56630687948871) (lf 1053954470104891444) (lf 56630687948871) (lf 56630687948871)) (node (lf 140202833862871) (lf 1103492971191943216) (lf 140202833862871) (lf 140202833862871)) (lf 3162407))) (node (node (node (lf 188423) (lf 3318163) (lf 188423) (lf 188423)) (node (lf 1333088032240467976) (lf 1117004865827602460) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 5436465227) (lf 9150666024534118629430) (lf 5436465227) (lf 5436465227)) (node (lf 131407411962059) (lf 6051198665889813790732) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 5435957261) (lf 9060122652) (lf 5435957261) (lf 5435957261)) (node (lf 91882494582086001678942224) (lf 125351036878888) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 46734814781461) (lf 9371972933313251541088) (lf 46734814781461) (lf 46734814781461)) (node (lf 811059) (lf 7969714100451206758426) (lf 811059) (lf 811059))) (node (node (lf 12416458903) (lf 6845530123) (lf 12416458903) (lf 12416458903)) (node (lf 12349472928) (lf 8043699245025388494892) (lf 12349472928) (lf 12349472928)) (node (lf 1843417) (lf 1103473178237517846) (lf 1843417) (lf 1843417)) (lf 3318163)) (node (node (lf 15100813471) (lf 1144039658134208523) (lf 15100813471) (lf 15100813471)) (node (lf 14027382921) (lf 117654589980724) (lf 14027382921) (lf 14027382921)) (node (lf 1843297) (lf 134705073340478) (lf 1843297) (lf 1843297)) (lf 3309873)))) (node (node (node (node (lf 548875) (lf 3260741) (lf 548875) (lf 548875)) (node (lf 12013887651) (lf 131948911853596) (lf 12013887651) (lf 12013887651)) (node (lf 99740291179273090748661770) (lf 1080989262411497524) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1013431976714698912) (lf 6493920521460625080328) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 1155211) (lf 3441003) (lf 1155211) (lf 1155211)) (node (lf 3020251173) (lf 1026940568519524380) (lf 3020251173) (lf 3020251173)) (node (lf 8781650092566125297862) (lf 9150548947436481200212) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826572574827) (lf 6125057699778824273932) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1812111379) (lf 128652189450268) (lf 1812111379) (lf 1812111379)) (node (lf 3557187621) (lf 1117009263874179112) (lf 3557187621) (lf 3557187621)) (node (lf 65426780905495) (lf 9372063014101892137072) (lf 65426780905495) (lf 65426780905495)) (node (lf 8121147479) (lf 7674638258362913259556) (lf 8121147479) (lf 8121147479))) (node (node (lf 972878685320413320) (lf 981884783385329718) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 8338874188302428700867) (lf 1008900881376870444) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 999920078253867162) (lf 1103503965234642976) (lf 999920078253867162) (lf 999920078253867162)) (lf 3244303))) (node (node (node (lf 1335443) (lf 3178833) (lf 1335443) (lf 1335443)) (node (lf 125905692565667) (lf 100059182432284) (lf 125905692565667) (lf 125905692565667)) (node (lf 8634058124478159274122) (lf 9371864823832450269238) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 195719848542244) (lf 7674566185375712411656) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 139275) (lf 3375481) (lf 139275) (lf 139275)) (node (lf 792728653582860428) (lf 1144039658134208540) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15101206733) (lf 9372026969911710318676) (lf 15101206733) (lf 15101206733)) (node (lf 132507192090799) (lf 8191075026037589147668) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 46732801122323) (lf 116557292929064) (lf 46732801122323) (lf 46732801122323)) (node (lf 135801968320663) (lf 131948912361512) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076770979996205891734) (lf 1103512759717183496) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 206716307161176) (lf 972878685722574886) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 18143888187405) (lf 1053958868151468043) (lf 18143888187405) (lf 18143888187405)) (node (lf 14295867589) (lf 1026920777309929524) (lf 14295867589) (lf 14295867589)) (node (lf 53332690001951) (lf 1103489671985922086) (lf 53332690001951) (lf 53332690001951)) (lf 3195163))) (node (node (node (lf 10000343173) (lf 3211609) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120685952419553286) (lf 1008906378532012060) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 130306155323589) (lf 8855446061760190873654) (lf 130306155323589) (lf 130306155323589)) (node (lf 2040037) (lf 7969786148149640167432) (lf 2040037) (lf 2040037))) (node (node (lf 1695883) (lf 9059926027) (lf 1695883) (lf 1695883)) (node (lf 11879702699) (lf 1008900880973791272) (lf 11879702699) (lf 11879702699)) (node (lf 5839151123) (lf 8412724223781565628506) (lf 5839151123) (lf 5839151123)) (node (lf 132507192107185) (lf 828747003898052630) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10256777044239291965446) (lf 112155286732807) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11946770586) (lf 1080958476085526572) (lf 11946770586) (lf 11946770586)) (node (lf 15101272279) (lf 1103472078591655956) (lf 15101272279) (lf 15101272279)) (node (lf 1720444884563509310) (lf 936859785516154954) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10805829783) (lf 1144031961552699403) (lf 10805829783) (lf 10805829783)) (node (lf 12027736550504854511622) (lf 963886874261880884) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 122610245099727) (lf 1103512762401538096) (lf 122610245099727) (lf 122610245099727)) (lf 3309863))) (node (node (node (lf 1237127) (lf 3440993) (lf 1237127) (lf 1237127)) (node (lf 10994466657705893576714) (lf 1008922871206674460) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5302214727) (lf 9150539935839179931724) (lf 5302214727) (lf 5302214727)) (node (lf 1071986469458690218) (lf 828743704692031500) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 3288604689) (lf 112159246352412) (lf 3288604689) (lf 3288604689)) (node (lf 16174686383) (lf 136347495333928) (lf 16174686383) (lf 16174686383)) (node (lf 1531270608053633044) (lf 1144037459110969440) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007267) (lf 6493992592248802672672) (lf 2007267) (lf 2007267))) (node (node (lf 14564139159) (lf 128652189450292) (lf 14564139159) (lf 14564139159)) (node (lf 12349472928) (lf 954857685848326188) (lf 12349472928) (lf 12349472928)) (node (lf 52232909840411) (lf 1103490770423824406) (lf 52232909840411) (lf 52232909840411)) (lf 3514795)) (node (node (lf 1843361) (lf 1117021359509012586) (lf 1843361) (lf 1843361)) (node (lf 14564335813) (lf 1144031961552699444) (lf 14564335813) (lf 14564335813)) (node (lf 53332287299617) (lf 1103496271203270726) (lf 53332287299617) (lf 53332287299617)) (lf 3506485)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227975) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528088969251) (lf 819749693805658140) (lf 55528088969251) (lf 55528088969251)) (node (lf 129206509478091) (lf 131948912361524) (lf 129206509478091) (lf 129206509478091)) (node (lf 6913040483) (lf 8191020976244990836744) (lf 6913040483) (lf 6913040483))) (node (node (lf 1155085) (lf 3309935) (lf 1155085) (lf 1155085)) (node (lf 26941055082509) (lf 1117012562409111580) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192781) (lf 1008922871609426004) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856897071) (lf 8191093036038052151308) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10134659219) (lf 136348502523932) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 117654589980712) (lf 1499191) (lf 1499191)) (node (lf 119311441748167) (lf 1103469878763061256) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523800631) (lf 999900283352629284) (lf 8523800631) (lf 8523800631))) (node (node (lf 10404368998033204142090) (lf 1144014369970962486) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 55531042086981) (lf 1026915279886385196) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101305051) (lf 134702523777060) (lf 15101305051) (lf 15101305051)) (lf 3391763))) (node (node (node (lf 1089541) (lf 3293521) (lf 1089541) (lf 1089541)) (node (lf 1026915284114751620) (lf 119852807651356) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 42336231399437) (lf 954863183406465078) (lf 42336231399437) (lf 42336231399437)) (node (lf 15369543845) (lf 7453223270889304653832) (lf 15369543845) (lf 15369543845))) (node (node (lf 385035) (lf 3473785) (lf 385035) (lf 385035)) (node (lf 1062946280693858444) (lf 139646433280028) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 123709085556881) (lf 8855419057754612645974) (lf 123709085556881) (lf 123709085556881)) (node (lf 140203773485231) (lf 6494001592850987663380) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10182981046450943836164) (lf 119855827861544) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076626847213796245654) (lf 1144042956669141032) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348821) (lf 1103469879031496716) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130777) (lf 8191246172719034187814) (lf 16712130777) (lf 16712130777))) (node (node (lf 1302559) (lf 1144030862645379156) (lf 1302559) (lf 1302559)) (node (lf 14295801989) (lf 1116992771199516724) (lf 14295801989) (lf 14295801989)) (node (lf 105785658228184424664186958) (lf 1103500667102363686) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3178785))) (node (node (node (lf 11074117765) (lf 3359067) (lf 11074117765) (lf 11074117765)) (node (lf 100066766635142) (lf 1080963973643681820) (lf 100066766635142) (lf 100066766635142)) (node (lf 130305886822541) (lf 9150611981338590085174) (lf 130305886822541) (lf 130305886822541)) (node (lf 61030076604459) (lf 999900281473581064) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433759) (lf 136348502523915) (lf 1433759) (lf 1433759)) (node (lf 16040452267) (lf 1116987273641295912) (lf 16040452267) (lf 16040452267)) (node (lf 14295916739) (lf 9150612001129799385178) (lf 14295916739) (lf 14295916739)) (node (lf 16175177937) (lf 7674593214670058078230) (lf 16175177937) (lf 16175177937))) (node (node (lf 14429708439) (lf 119856096297012) (lf 14429708439) (lf 14429708439)) (node (lf 173726327210012) (lf 7896026213243641315372) (lf 173726327210012) (lf 173726327210012)) (node (lf 16711885015) (lf 134700107022356) (lf 16711885015) (lf 16711885015)) (node (lf 17114775774) (lf 1071975470918910040) (lf 17114775774) (lf 17114775774))) (node (node (lf 14966579351) (lf 1117012563415990362) (lf 14966579351) (lf 14966579351)) (node (lf 14430101703) (lf 116555078336564) (lf 14430101703) (lf 14430101703)) (node (lf 140202699579599) (lf 134704134553680) (lf 140202699579599) (lf 140202699579599)) (lf 3522857))) (node (node (node (lf 9740061023700435124228) (lf 3391845) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11745468587) (lf 1080980466318344220) (lf 11745468587) (lf 11745468587)) (node (lf 7449731143) (lf 9150593979034708475980) (lf 7449731143) (lf 7449731143)) (node (lf 16175177963) (lf 7453151215494289850380) (lf 16175177963) (lf 16175177963))) (node (node (lf 10805715085) (lf 119852807454731) (lf 10805715085) (lf 10805715085)) (node (lf 16174686353) (lf 1026920777309929512) (lf 16174686353) (lf 16174686353)) (node (lf 9003002018649834406084) (lf 1144039658134224996) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023635) (lf 7674593220167616217120) (lf 2023635) (lf 2023635))) (node (node (lf 12416360585) (lf 131950724382772) (lf 12416360585) (lf 12416360585)) (node (lf 5033746499) (lf 8043744281021662281772) (lf 5033746499) (lf 5033746499)) (node (lf 1558295504352788506) (lf 1103503964563554326) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3211529)) (node (node (lf 2885984291) (lf 1144046255204073483) (lf 2885984291) (lf 2885984291)) (node (lf 14564237449) (lf 1053962166686400564) (lf 14564237449) (lf 14564237449)) (node (lf 1585320401054597152) (lf 1103500669518282826) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3424567))))) (node (node (node (node (node (lf 155653) (lf 3277119) (lf 155653) (lf 155653)) (node (lf 11208532131) (lf 112155286634524) (lf 11208532131) (lf 11208532131)) (node (lf 1777801) (lf 123152148201524) (lf 1777801) (lf 1777801)) (node (lf 123710025179297) (lf 5460866824533992112136) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1122437) (lf 3359079) (lf 1122437) (lf 1122437)) (node (lf 15772016811) (lf 1026938369496236060) (lf 15772016811) (lf 15772016811)) (node (lf 16040730831) (lf 9371999943915899535436) (lf 16040730831) (lf 16040730831)) (node (lf 16175177933) (lf 6493947545257412608012) (lf 16175177933) (lf 16175177933))) (node (node (lf 14026940553) (lf 125353386082332) (lf 14026940553) (lf 14026940553)) (node (lf 3691405347) (lf 1117004865827602472) (lf 3691405347) (lf 3691405347)) (node (lf 1761367) (lf 1117021358502264934) (lf 1761367) (lf 1761367)) (node (lf 1108019663920054450) (lf 7453232293481722200100) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14564139169) (lf 139646432870407) (lf 14564139169) (lf 14564139169)) (node (lf 14161584323) (lf 9371909854331165917228) (lf 14161584323) (lf 14161584323)) (node (lf 121510733439131) (lf 1103475377931894816) (lf 121510733439131) (lf 121510733439131)) (lf 3178765))) (node (node (node (lf 1597573) (lf 3195211) (lf 1597573) (lf 1597573)) (node (lf 55528894308389) (lf 1008900880973791260) (lf 55528894308389) (lf 55528894308389)) (node (lf 129206509461699) (lf 1144042956669141044) (lf 129206509461699) (lf 129206509461699)) (node (lf 15772459235) (lf 7305586267904576503816) (lf 15772459235) (lf 15772459235))) (node (node (lf 112711552868493) (lf 3457393) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304007577771) (lf 1080987063388209180) (lf 130304007577771) (lf 130304007577771)) (node (lf 12396716465226540220432) (lf 1080980466318491732) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 69826438324271) (lf 972878683977744396) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 12013723795) (lf 3489988615) (lf 12013723795) (lf 12013723795)) (node (lf 11437512780695877238806) (lf 123152148201512) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122609976631495) (lf 134699301715976) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712130775) (lf 7453277330577507614758) (lf 16712130775) (lf 16712130775))) (node (node (lf 981871590588432522) (lf 963886874261880843) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 11953940565910645915652) (lf 9371999926323713490988) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 14832804045) (lf 1103496268921569316) (lf 14832804045) (lf 14832804045)) (lf 3162391))) (node (node (node (lf 1409392645) (lf 3473749) (lf 1409392645) (lf 1409392645)) (node (lf 30239321546787) (lf 131948911951900) (lf 30239321546787) (lf 30239321546787)) (node (lf 114912724082885) (lf 963870382661222454) (lf 114912724082885) (lf 114912724082885)) (node (lf 65428391780423) (lf 7453232278088559411208) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1187979) (lf 3416479) (lf 1187979) (lf 1187979)) (node (lf 7449485359) (lf 1144046255204073500) (lf 7449485359) (lf 7449485359)) (node (lf 132506252353681) (lf 9150593984532266614870) (lf 132506252353681) (lf 132506252353681)) (node (lf 1144046262788145326) (lf 882806691967041556) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 116558232961156) (lf 94561490010119) (lf 116558232961156) (lf 116558232961156)) (node (lf 16711622839) (lf 954857684640104492) (lf 16711622839) (lf 16711622839)) (node (lf 1549304248486510676) (lf 134699570151436) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 2007261) (lf 8781650069469870669862) (lf 2007261) (lf 2007261))) (node (node (lf 2080595991) (lf 1026938371845161046) (lf 2080595991) (lf 2080595991)) (node (lf 8412670172895966150788) (lf 1008918473160097844) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 140202833862875) (lf 134701986070576) (lf 140202833862875) (lf 140202833862875)) (lf 3195173))) (node (node (node (lf 7231862348606289805445) (lf 3162463) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26940786663433) (lf 1026932871938015260) (lf 26940786663433) (lf 26940786663433)) (node (lf 8707854107422429315212) (lf 1144014369366786102) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1630361895557480490) (lf 5534689831825006821388) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1140957193) (lf 94560953008139) (lf 1140957193) (lf 1140957193)) (node (lf 62125695672361) (lf 117653515960360) (lf 62125695672361) (lf 62125695672361)) (node (lf 14698569875) (lf 9372026973210245202010) (lf 14698569875) (lf 14698569875)) (node (lf 974947) (lf 8191246163922941165590) (lf 974947) (lf 974947))) (node (node (lf 12416376981) (lf 125353386082356) (lf 12416376981) (lf 12416376981)) (node (lf 11732696719070564040734) (lf 8855256905078282829868) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1777877) (lf 1103503964429336596) (lf 1777877) (lf 1777877)) (lf 3227907)) (node (node (lf 10625756950164884652048) (lf 1053967664244621323) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13356277897) (lf 981902372551442484) (lf 13356277897) (lf 13356277897)) (node (lf 9371954918371161129118) (lf 134703730999358) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3178801)))) (node (node (node (node (lf 286727) (lf 3178821) (lf 286727) (lf 286727)) (node (lf 11476983971) (lf 123151745089564) (lf 11476983971) (lf 11476983971)) (node (lf 58829174317131) (lf 1144037459110920244) (lf 58829174317131) (lf 58829174317131)) (node (lf 123709890896033) (lf 5534689829625983565832) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 221195) (lf 3539303) (lf 221195) (lf 221195)) (node (lf 26941055131685) (lf 1117010363385823260) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972615) (lf 8265105231896812109908) (lf 14966972615) (lf 14966972615)) (node (lf 15906480301) (lf 8781343810401557757964) (lf 15906480301) (lf 15906480301))) (node (node (lf 7674638256168252833928) (lf 128649974218759) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12282388627) (lf 1026937269984591912) (lf 12282388627) (lf 12282388627)) (node (lf 52232641470535) (lf 9150666053121420951658) (lf 52232641470535) (lf 52232641470535)) (node (lf 2023543) (lf 828759099465662500) (lf 2023543) (lf 2023543))) (node (node (lf 972878685320429716) (lf 918834388602028086) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 15235342531) (lf 8634058105779951190060) (lf 15235342531) (lf 15235342531)) (node (lf 122610245001371) (lf 1103490771094913056) (lf 122610245001371) (lf 122610245001371)) (lf 3326221))) (node (node (node (lf 1204363) (lf 3391821) (lf 1204363) (lf 1204363)) (node (lf 88255274378863047984037892) (lf 1080958476085461020) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8634004080183119200394) (lf 7896125297933001785398) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15772442787) (lf 6125039683181291503624) (lf 15772442787) (lf 15772442787))) (node (node (lf 7527046280383705464964) (lf 3424627) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130304007577765) (lf 1053967664244621340) (lf 130304007577765) (lf 130304007577765)) (node (lf 132505178595533) (lf 9150639019429028773972) (lf 132505178595533) (lf 132505178595533)) (node (lf 110621361578709332299202606) (lf 7969687075554907602964) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 7748434236364146507923) (lf 100059182333963) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 1117018059967332392) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571270) (lf 1103496267042521096) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577650871) (lf 891813892429758502) (lf 16577650871) (lf 16577650871))) (node (node (lf 15944730714125) (lf 1008922871206674443) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111747289283) (lf 963870381587218484) (lf 117111747289283) (lf 117111747289283)) (node (lf 69825498701915) (lf 1103478676869480486) (lf 69825498701915) (lf 69825498701915)) (lf 3293463))) (node (node (node (lf 4630683653) (lf 3424599) (lf 4630683653) (lf 4630683653)) (node (lf 56628540203047) (lf 954863182198259740) (lf 56628540203047) (lf 56628540203047)) (node (lf 112713566560397) (lf 9371927874227233570870) (lf 112713566560397) (lf 112713566560397)) (node (lf 13208400238163494748198) (lf 8781397851398063046664) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1695889) (lf 3441023) (lf 1695889) (lf 1695889)) (node (lf 4228243495) (lf 918828887084204072) (lf 4228243495) (lf 4228243495)) (node (lf 6107603027) (lf 1144031961552830550) (lf 6107603027) (lf 6107603027)) (node (lf 202317723713616) (lf 7674755343157132083220) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 47832447049751) (lf 1026915279751708683) (lf 47832447049751) (lf 47832447049751)) (node (lf 1458330) (lf 1026915279751774252) (lf 1458330) (lf 1458330)) (node (lf 14564384981) (lf 1103503963892465676) (lf 14564384981) (lf 14564384981)) (node (lf 69826438225983) (lf 909834889216999492) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6375596055) (lf 1117010364392734806) (lf 6375596055) (lf 6375596055)) (node (lf 12027664488512300269574) (lf 1080976068271767604) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 123710025162911) (lf 1103496269726875696) (lf 123710025162911) (lf 123710025162911)) (lf 3211559))) (node (node (node (lf 319495) (lf 3342687) (lf 319495) (lf 319495)) (node (lf 1333091880732508168) (lf 1144026463994478620) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 5436465223) (lf 9372026953419035902006) (lf 5436465223) (lf 5436465223)) (node (lf 131407411962027) (lf 6124985642184786214924) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 2214731785) (lf 3489890315) (lf 2214731785) (lf 2214731785)) (node (lf 11216124826914795094032) (lf 6845530152) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 48933972254741) (lf 1053965465221382240) (lf 48933972254741) (lf 48933972254741)) (node (lf 679987) (lf 828753601236353050) (lf 679987) (lf 679987))) (node (node (lf 14563942551) (lf 128649974415367) (lf 14563942551) (lf 14563942551)) (node (lf 1507504) (lf 8265060173910305767468) (lf 1507504) (lf 1507504)) (node (lf 16711950553) (lf 1103478675795738646) (lf 16711950553) (lf 16711950553)) (lf 3326211)) (node (node (lf 15100813471) (lf 136348502524006) (lf 15100813471) (lf 15100813471)) (node (lf 1777863) (lf 1053959967663112244) (lf 1777863) (lf 1777863)) (node (lf 53332690018385) (lf 1103492972534120516) (lf 53332690018385) (lf 53332690018385)) (lf 3326257)))) (node (node (node (node (lf 286739) (lf 3342661) (lf 286739) (lf 286739)) (node (lf 15235113123) (lf 136347495235612) (lf 15235113123) (lf 15235113123)) (node (lf 99740291233317385788735498) (lf 1117018059967332404) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1013431976446263456) (lf 666607515802435592) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1269899) (lf 3457387) (lf 1269899) (lf 1269899)) (node (lf 24741897609229) (lf 119853613269020) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 9371909876321398472788) (lf 1712209) (lf 1712209)) (node (lf 62129856929871) (lf 828752500785184780) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1812127763) (lf 131950455947292) (lf 1812127763) (lf 1812127763)) (node (lf 3557187605) (lf 1144030862041055272) (lf 3557187605) (lf 3557187605)) (node (lf 103367511432038939215151174) (lf 1103458883646619656) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147447) (lf 7969786163542802956324) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269787) (lf 100064618659894) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 8634085127377715462188) (lf 1613893) (lf 1613893)) (node (lf 999920078253801626) (lf 1103473179177041956) (lf 999920078253801626) (lf 999920078253801626)) (lf 3260687))) (node (node (node (lf 1597587) (lf 3211601) (lf 1597587) (lf 1597587)) (node (lf 125905692565637) (lf 112155286732828) (lf 125905692565637) (lf 125905692565637)) (node (lf 1679437) (lf 7896161326730020814902) (lf 1679437) (lf 1679437)) (node (lf 1603336999258325028) (lf 8191075019440519381000) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 253969) (lf 3408249) (lf 253969) (lf 253969)) (node (lf 1062946280693907620) (lf 128649974824988) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16174948557) (lf 9372062998708729348180) (lf 16174948557) (lf 16174948557)) (node (lf 140203907735759) (lf 6125057704176870785044) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 46732801187861) (lf 117653515862023) (lf 46732801187861) (lf 46732801187861)) (node (lf 828762948696850582) (lf 139646433280040) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 9076798002144061472918) (lf 1103463281961631756) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 25233924214) (lf 999900283486847014) (lf 25233924214) (lf 25233924214))) (node (node (lf 2214830101) (lf 1080980466318344203) (lf 2214830101) (lf 2214830101)) (node (lf 15369609413) (lf 100062403674164) (lf 15369609413) (lf 15369609413)) (node (lf 69825498701903) (lf 1103490771497566246) (lf 69825498701903) (lf 69825498701903)) (lf 3244315))) (node (node (node (lf 11074084997) (lf 3227993) (lf 11074084997) (lf 11074084997)) (node (lf 88859811120685952352403462) (lf 1026920777309929500) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724033677) (lf 9150593966940080570422) (lf 114912724033677) (lf 114912724033677)) (node (lf 2040049) (lf 101164197068808) (lf 2040049) (lf 2040049))) (node (node (lf 1302663) (lf 9060024331) (lf 1302663) (lf 1302663)) (node (lf 11879702695) (lf 1026915279751708712) (lf 11879702695) (lf 11879702695)) (node (lf 6107586579) (lf 1008926170144309338) (lf 6107586579) (lf 6107586579)) (node (lf 16175194321) (lf 8191075027137100775446) (lf 16175194321) (lf 16175194321))) (node (node (lf 84023517546408279781031942) (lf 116557292929076) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 434221) (lf 1116987273641361452) (lf 434221) (lf 434221)) (node (lf 15101272279) (lf 1103473178103300116) (lf 15101272279) (lf 15101272279)) (node (lf 140204310388959) (lf 972888582535184458) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 14966595743) (lf 119855827959898) (lf 14966595743) (lf 14966595743)) (node (lf 98531217821735768159698950) (lf 981901273039798324) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 140202699612375) (lf 134703329247300) (lf 140202699612375) (lf 140202699612375)) (lf 3326247))) (node (node (node (lf 1368199) (lf 3490145) (lf 1368199) (lf 1368199)) (node (lf 90068884478223274941366282) (lf 1026937269984591900) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989323) (lf 8265105227498765598796) (lf 6375989323) (lf 6375989323)) (node (lf 1071986469458493610) (lf 666609714825691148) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 5436088337) (lf 116557292929052) (lf 5436088337) (lf 5436088337)) (node (lf 11879686289) (lf 139646432870440) (lf 11879686289) (lf 11879686289)) (node (lf 1531272257522401300) (lf 8855491120846208843872) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2007251) (lf 6494001599448057430048) (lf 2007251) (lf 2007251))) (node (node (lf 10805747849) (lf 131948911951879) (lf 10805747849) (lf 10805747849)) (node (lf 1597507) (lf 8634031084182186917932) (lf 1597507) (lf 1597507)) (node (lf 1558297154224275530) (lf 1103492969447112726) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3547567)) (node (node (lf 15100813457) (lf 1117021358502264843) (lf 15100813457) (lf 15100813457)) (node (lf 1712325) (lf 1008926169741606964) (lf 1712325) (lf 1712325)) (node (lf 1585320401457315920) (lf 1103500669249847366) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3522869)))) (node (node (node (node (lf 1106053) (lf 3260743) (lf 1106053) (lf 1106053)) (node (lf 55528357404707) (lf 918828887084204060) (lf 55528357404707) (lf 55528357404707)) (node (lf 120410282221763) (lf 136347495743540) (lf 120410282221763) (lf 120410282221763)) (node (lf 7181475939) (lf 5903633718300100444168) (lf 7181475939) (lf 7181475939))) (node (node (lf 42334217805837) (lf 3342703) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288702989) (lf 1144034160575987740) (lf 3288702989) (lf 3288702989)) (node (lf 53331750395921) (lf 9150593983432754987092) (lf 53331750395921) (lf 53331750395921)) (node (lf 69826572574799) (lf 828753600296828940) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10403094675) (lf 136347495137291) (lf 10403094675) (lf 10403094675)) (node (lf 34638307680279) (lf 1117010363385823272) (lf 34638307680279) (lf 34638307680279)) (node (lf 122610110881991) (lf 1103472077786349576) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986798679) (lf 8191237164420267802660) (lf 7986798679) (lf 7986798679))) (node (node (lf 10404368998033136959498) (lf 1053954470104891403) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 55530505150469) (lf 9150611975841031946284) (lf 55530505150469) (lf 55530505150469)) (node (lf 14832853205) (lf 134701180764196) (lf 14832853205) (lf 14832853205)) (lf 3178773))) (node (node (node (lf 872488965) (lf 3342673) (lf 872488965) (lf 872488965)) (node (lf 125355399856260) (lf 123151745187868) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535388872717) (lf 8634031089679745056822) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307497435301) (lf 7969732104954111623176) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 385055) (lf 3506553) (lf 385055) (lf 385055)) (node (lf 1433647) (lf 1080992560946429980) (lf 1433647) (lf 1433647)) (node (lf 132505178579089) (lf 9150566962934502342742) (lf 132505178579089) (lf 132505178579089)) (node (lf 1144046262788374734) (lf 828753600833699860) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 10182981059645083369476) (lf 9328967720) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1107986675685179542) (lf 1144046255204073512) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 66526426882133) (lf 1103472078054785036) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130745) (lf 7969930279830390702118) (lf 16712130745) (lf 16712130745))) (node (node (lf 2214846491) (lf 1144030862041055243) (lf 2214846491) (lf 2214846491)) (node (lf 15369543813) (lf 1144014369366392884) (lf 15369543813) (lf 15369543813)) (node (lf 105784551419033653416149022) (lf 1103503965637296166) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3211553))) (node (node (node (lf 13221601413) (lf 3391835) (lf 13221601413) (lf 13221601413)) (node (lf 100067236438150) (lf 1116992771199516700) (lf 100067236438150) (lf 100067236438150)) (node (lf 8707854109071898132676) (lf 9371972910223507357750) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 58830516477995) (lf 882780298319216648) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1695903) (lf 2684583943) (lf 1695903) (lf 1695903)) (node (lf 16040452263) (lf 1144008871808172072) (lf 16040452263) (lf 16040452263)) (node (lf 14295916691) (lf 1117012562409209946) (lf 14295916691) (lf 14295916691)) (node (lf 16175177905) (lf 7969741119849947774998) (lf 16175177905) (lf 16175177905))) (node (node (lf 14429905047) (lf 123151745187847) (lf 14429905047) (lf 14429905047)) (node (lf 69823216672815) (lf 8043600165833586163756) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101272277) (lf 1103489670777962516) (lf 15101272277) (lf 15101272277)) (node (lf 17114710238) (lf 999917870841004094) (lf 17114710238) (lf 17114710238))) (node (node (lf 1318945) (lf 1053965465221333003) (lf 1318945) (lf 1318945)) (node (lf 963883583311200390) (lf 1053958868151468084) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 140202699579551) (lf 134704671424600) (lf 140202699579551) (lf 140202699579551)) (lf 3162411))) (node (node (node (lf 1188959098322862084) (lf 3424613) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 129204361732267) (lf 1117009263874179100) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449862223) (lf 9150611993433217990732) (lf 7449862223) (lf 7449862223)) (node (lf 15906726117) (lf 7674512144379207122956) (lf 15906726117) (lf 15906726117))) (node (node (lf 11879456909) (lf 119856096296988) (lf 11879456909) (lf 11879456909)) (node (lf 1080961229026328720) (lf 100062403674152) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9003002018649834406036) (lf 8855491123045232099428) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023603) (lf 8191102054232423186464) (lf 2023603) (lf 2023603))) (node (node (lf 14563844233) (lf 136347495333895) (lf 14563844233) (lf 14563844233)) (node (lf 5570617411) (lf 8412679162496524402732) (lf 5570617411) (lf 5570617411)) (node (lf 12765570287405265141786) (lf 1103469879971020826) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3227913)) (node (node (lf 3422855203) (lf 1144050653854679160) (lf 3422855203) (lf 3422855203)) (node (lf 1613961) (lf 1080983764853276724) (lf 1613961) (lf 1613961)) (node (lf 123710025212121) (lf 1103500669920936016) (lf 123710025212121) (lf 123710025212121)) (lf 3522871))))) (node (node (node (node (node (lf 286725) (lf 3309887) (lf 286725) (lf 286725)) (node (lf 11476967587) (lf 116553870016540) (lf 11476967587) (lf 11476967587)) (node (lf 972891882010476680) (lf 1053965465221333044) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 123710025113761) (lf 5534653800828964536328) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1187977) (lf 3408231) (lf 1187977) (lf 1187977)) (node (lf 15771984035) (lf 117654589980700) (lf 15771984035) (lf 15771984035)) (node (lf 13893198023) (lf 9150666036628746534988) (lf 13893198023) (lf 13893198023)) (node (lf 16175177901) (lf 7231817308207136849932) (lf 16175177901) (lf 16175177901))) (node (node (lf 11879587985) (lf 125351036682251) (lf 11879587985) (lf 11879587985)) (node (lf 3691405331) (lf 1144026463994478632) (lf 3691405331) (lf 3691405331)) (node (lf 52232775721031) (lf 1144042956669141094) (lf 52232775721031) (lf 52232775721031)) (node (lf 2040053) (lf 7969741127546529169444) (lf 2040053) (lf 2040053))) (node (node (lf 14564139145) (lf 139647037456436) (lf 14564139145) (lf 14564139145)) (node (lf 15235326147) (lf 8265123224305089069100) (lf 15235326147) (lf 15235326147)) (node (lf 121510733373595) (lf 1103478676466827296) (lf 121510733373595) (lf 121510733373595)) (lf 3195149))) (node (node (node (lf 1204359) (lf 3244363) (lf 1204359) (lf 1204359)) (node (lf 55528894341157) (lf 1026915279751708700) (lf 55528894341157) (lf 55528894341157)) (node (lf 129207314800843) (lf 1117024657037197364) (lf 129207314800843) (lf 129207314800843)) (node (lf 15369789635) (lf 7674521149379438624776) (lf 15369789635) (lf 15369789635))) (node (node (lf 112711552835717) (lf 3482023) (lf 112711552835717) (lf 112711552835717)) (node (lf 95119232770189) (lf 1117015860944044060) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396716473473078771728) (lf 1117009263874326612) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 69826438291535) (lf 999900281742016524) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14161207443) (lf 9060122664) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957927) (lf 1117015860944044072) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804653068487) (lf 1103489669972656136) (lf 135804653068487) (lf 135804653068487)) (node (lf 16712130743) (lf 7969786164642314584102) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143888236565) (lf 963886877818667092) (lf 18143888236565) (lf 18143888236565)) (node (lf 13758931139) (lf 9150666019036560490540) (lf 13758931139) (lf 13758931139)) (node (lf 1008927827197329612) (lf 1103500666968145956) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3211543))) (node (node (node (lf 2483134469) (lf 3490133) (lf 2483134469) (lf 2483134469)) (node (lf 30239724216359) (lf 136347495333916) (lf 30239724216359) (lf 30239724216359)) (node (lf 121510062301387) (lf 8855401025763917086774) (lf 121510062301387) (lf 121510062301387)) (node (lf 61029808136231) (lf 7674593206973476683784) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1187975) (lf 3359103) (lf 1187975) (lf 1187975)) (node (lf 3154468903) (lf 1144050653250650140) (lf 3154468903) (lf 3154468903)) (node (lf 8855446076609906966672) (lf 9150611998930776129622) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1144045712696787118) (lf 999900282278887444) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1237015) (lf 94561490010123) (lf 1237015) (lf 1237015)) (node (lf 2039993) (lf 963864884029063212) (lf 2039993) (lf 2039993)) (node (lf 1549304248956297302) (lf 1103490769752735756) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 1941725) (lf 972878686393663536) (lf 1941725) (lf 1941725))) (node (node (lf 4228112411) (lf 117656804704342) (lf 4228112411) (lf 4228112411)) (node (lf 1630279) (lf 1026932871938015284) (lf 1630279) (lf 1630279)) (node (lf 123710025195679) (lf 1103489672657010736) (lf 123710025195679) (lf 123710025195679)) (lf 3227941))) (node (node (node (lf 1105927) (lf 3244383) (lf 1105927) (lf 1105927)) (node (lf 26940786647049) (lf 112157031759900) (lf 26940786647049) (lf 26940786647049)) (node (lf 8707854109071898083468) (lf 8855491097756464660534) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13355938164155175485482) (lf 5682263784414951669772) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 2214731789) (lf 94567328481308) (lf 2214731789) (lf 2214731789)) (node (lf 62125695639569) (lf 119852807651368) (lf 62125695639569) (lf 62125695639569)) (node (lf 1744981) (lf 1026943867188707424) (lf 1744981) (lf 1744981)) (node (lf 974931) (lf 8191327228716233981974) (lf 974931) (lf 974931))) (node (node (lf 14563860629) (lf 125351036878859) (lf 14563860629) (lf 14563860629)) (node (lf 11732696719070564040734) (lf 9150404810258172526636) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 16711885013) (lf 1103469879702585366) (lf 16711885013) (lf 16711885013)) (lf 3260675)) (node (node (lf 1297089471455674384) (lf 1080989262411497483) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 14564335815) (lf 1008923970718318644) (lf 14564335815) (lf 14564335815)) (node (lf 9371954918370892693662) (lf 134704133701694) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3211569)))) (node (node (node (node (lf 155659) (lf 3195205) (lf 155659) (lf 155659)) (node (lf 12013854883) (lf 125351036780572) (lf 12013854883) (lf 12013854883)) (node (lf 58829979623499) (lf 125351171489844) (lf 58829979623499) (lf 58829979623499)) (node (lf 1013431976714764496) (lf 6051198663690790535176) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 352267) (lf 3359083) (lf 352267) (lf 352267)) (node (lf 3288703019) (lf 1144031961552699420) (lf 3288703019) (lf 3288703019)) (node (lf 16040714439) (lf 8412679184486756958292) (lf 16040714439) (lf 16040714439)) (node (lf 1957999) (lf 7231844329804901122060) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 128651921014812) (lf 1204243) (lf 1204243)) (node (lf 1466531) (lf 116555078336552) (lf 1466531) (lf 1466531)) (node (lf 47834326425623) (lf 9372026982006338224234) (lf 47834326425623) (lf 47834326425623)) (node (lf 8523817079) (lf 792723698531827748) (lf 8523817079) (lf 8523817079))) (node (node (lf 972878684649324680) (lf 954863185621057590) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 14161633475) (lf 9150566939844758159404) (lf 14161633475) (lf 14161633475)) (node (lf 120410684874907) (lf 1103496268653133856) (lf 120410684874907) (lf 120410684874907)) (lf 3162383))) (node (node (node (lf 1335435) (lf 3457357) (lf 1335435) (lf 1335435)) (node (lf 88255274414891845003001860) (lf 1116987273641295900) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8634058124478226456714) (lf 8412634131997808754742) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1876069) (lf 6493974564656153624584) (lf 1876069) (lf 1876069))) (node (node (lf 918828891648401546) (lf 3506547) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 130304007577741) (lf 1080989262411497500) (lf 130304007577741) (lf 130304007577741)) (node (lf 15101206735) (lf 9371999948313946046548) (lf 15101206735) (lf 15101206735)) (node (lf 140203907735787) (lf 8781343814799604269076) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1220629) (lf 112155286634503) (lf 1220629) (lf 1220629)) (node (lf 135802102669463) (lf 1144039658134208552) (lf 135802102669463) (lf 135802102669463)) (node (lf 8191327264458147414166) (lf 1103500665089097736) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1144050661371592886) (lf 909828290939273254) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1946378261) (lf 1008922874092453972) (lf 1946378261) (lf 1946378261)) (node (lf 125907840311491) (lf 981884780365135924) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332690001999) (lf 134702523793446) (lf 53332690001999) (lf 53332690001999)) (lf 3326231))) (node (node (node (lf 4630814725) (lf 3490135) (lf 4630814725) (lf 4630814725)) (node (lf 88858040197222780681601030) (lf 963870381587218460) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 121509793849485) (lf 8412724203990356328502) (lf 121509793849485) (lf 121509793849485)) (node (lf 13208400242012120989734) (lf 828759097586614280) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 1302667) (lf 3473791) (lf 1302667) (lf 1302667)) (node (lf 7449468967) (lf 954857684640038952) (lf 7449468967) (lf 7449468967)) (node (lf 5704933395) (lf 9150666042126304673878) (lf 5704933395) (lf 5704933395)) (node (lf 202317723713584) (lf 8781559987581718446100) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 10256632915856606773254) (lf 1053936877918584843) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1392794) (lf 94564845518892) (lf 1392794) (lf 1392794)) (node (lf 136903762043093) (lf 1103464382010146836) (lf 136903762043093) (lf 136903762043093)) (node (lf 1720444884563640414) (lf 936856486981271620) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 6375858207) (lf 1117010364661170262) (lf 6375858207) (lf 6375858207)) (node (lf 12027736546106338197510) (lf 1117004865827602484) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 140202833862863) (lf 1103500667773452336) (lf 140202833862863) (lf 140202833862863)) (lf 3227943))) (node (node (node (lf 581639) (lf 3375457) (lf 581639) (lf 581639)) (node (lf 1333091880732491784) (lf 963886874261880860) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 6376005711) (lf 7896161338824648720460) (lf 6376005711) (lf 6376005711)) (node (lf 131407411765419) (lf 6272559594774731063308) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 3288473609) (lf 9328558108) (lf 3288473609) (lf 3288473609)) (node (lf 11879702701) (lf 128649974415400) (lf 11879702701) (lf 11879702701)) (node (lf 1531272257522516036) (lf 1080987063388258400) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1666396739890462770) (lf 999900282681540634) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12416376969) (lf 128651921014836) (lf 12416376969) (lf 12416376969)) (node (lf 1507488) (lf 9150503889449974857772) (lf 1507488) (lf 1507488)) (node (lf 2040025) (lf 134702523662358) (lf 2040025) (lf 2040025)) (lf 3350935)) (node (node (lf 1319057) (lf 139647037456486) (lf 1319057) (lf 1319057)) (node (lf 14564253833) (lf 1080981565829988404) (lf 14564253833) (lf 14564253833)) (node (lf 53332690018337) (lf 1103496271069052996) (lf 53332690018337) (lf 53332690018337)) (lf 3391797)))) (node (node (node (node (lf 548883) (lf 3162439) (lf 548883) (lf 548883)) (node (lf 8338730055520019054755) (lf 139646432772124) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 113813212455107) (lf 1144039658134208564) (lf 113813212455107) (lf 113813212455107)) (node (lf 1013430876934635680) (lf 7674512142180183867400) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 1400971) (lf 3506539) (lf 1400971) (lf 1400971)) (node (lf 3020251149) (lf 1053962166686400540) (lf 3020251149) (lf 3020251149)) (node (lf 62127843434573) (lf 9150566961834990714964) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856929839) (lf 7231862344203410636812) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 3422740499) (lf 131948911755275) (lf 3422740499) (lf 3422740499)) (node (lf 3557072917) (lf 1008923970718318632) (lf 3557072917) (lf 3557072917)) (node (lf 103367511432038939215151126) (lf 1103463281693196296) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523800679) (lf 101166076117028) (lf 8523800679) (lf 8523800679))) (node (node (lf 10404098780955983101962) (lf 1080963975187660854) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 55530505150531) (lf 8855446056262632734764) (lf 55530505150531) (lf 55530505150531)) (node (lf 990912328639266970) (lf 1103475378200330276) (lf 990912328639266970) (lf 990912328639266970)) (lf 3293455))) (node (node (node (lf 1597603) (lf 3244369) (lf 1597603) (lf 1597603)) (node (lf 94569074278532) (lf 116553870114844) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535388921925) (lf 8265096208204882935862) (lf 44535388921925) (lf 44535388921925)) (node (lf 195719848296484) (lf 828752500516749320) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 385041) (lf 3424633) (lf 385041) (lf 385041)) (node (lf 1062946280693907596) (lf 131948912361500) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14027432081) (lf 8412697199984778100822) (lf 14027432081) (lf 14027432081)) (node (lf 140203907735727) (lf 6493992585651732906004) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 46732801122309) (lf 117656804573224) (lf 46732801122309) (lf 46732801122309)) (node (lf 1107986675685277862) (lf 1080992560946429992) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 9076798001593970114710) (lf 1103464381473275916) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 206716307161176) (lf 1071957877524906022) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 2214830093) (lf 1117009264881107028) (lf 2214830093) (lf 2214830093)) (node (lf 13758931077) (lf 1053942375476805684) (lf 13758931077) (lf 13758931077)) (node (lf 69825498701855) (lf 1103492970520854566) (lf 69825498701855) (lf 69825498701855)) (lf 3277083))) (node (node (node (lf 13221568645) (lf 3277145) (lf 13221568645) (lf 13221568645)) (node (lf 819750800901554310) (lf 100062403674140) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121510062301325) (lf 1026920777444524086) (lf 121510062301325) (lf 121510062301325)) (node (lf 16644964580) (lf 936849886690279432) (lf 16644964580) (lf 16644964580))) (node (node (lf 1433735) (lf 9060122635) (lf 1433735) (lf 1433735)) (node (lf 16040468655) (lf 94564845453352) (lf 16040468655) (lf 16040468655)) (node (lf 14430150867) (lf 8855446081551400173658) (lf 14430150867) (lf 14430150867)) (node (lf 16175194289) (lf 828753600967917590) (lf 16175194289) (lf 16175194289))) (node (node (lf 12282159251) (lf 117656804573236) (lf 12282159251) (lf 12282159251)) (node (lf 434205) (lf 1144008871808237612) (lf 434205) (lf 434205)) (node (lf 16711885015) (lf 1103478675661520916) (lf 16711885015) (lf 16711885015)) (node (lf 140204243271902) (lf 972891881070067792) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 10671579287) (lf 1053962166686400523) (lf 10671579287) (lf 10671579287)) (node (lf 13893165251) (lf 1008922871206674484) (lf 13893165251) (lf 13893165251)) (node (lf 140202699612367) (lf 134703463465030) (lf 140202699612367) (lf 140202699612367)) (lf 3424553))) (node (node (node (lf 1630343) (lf 3514795) (lf 1630343) (lf 1630343)) (node (lf 10994736874783114616842) (lf 116555078336540) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 7449731147) (lf 8412679180088710447180) (lf 7449731147) (lf 7449731147)) (node (lf 1062978719843958954) (lf 7231790286609372577804) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 5436219409) (lf 117656804573212) (lf 5436219409) (lf 5436219409)) (node (lf 16174686381) (lf 954863182198259752) (lf 16174686381) (lf 16174686381)) (node (lf 121510599237781) (lf 9372026976508780085344) (lf 121510599237781) (lf 121510599237781)) (node (lf 2007219) (lf 828753601639006240) (lf 2007219) (lf 2007219))) (node (node (lf 12416458901) (lf 131950455947316) (lf 12416458901) (lf 12416458901)) (node (lf 4765294659) (lf 9150539918246993887276) (lf 4765294659) (lf 4765294659)) (node (lf 1558297154224275482) (lf 1103496267982045206) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3383707)) (node (node (lf 1335331) (lf 1144042956669141003) (lf 1335331) (lf 1335331)) (node (lf 14027366537) (lf 1026940568519524404) (lf 14027366537) (lf 14027366537)) (node (lf 1585320401457315872) (lf 1103503967784779846) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3359031)))) (node (node (node (node (lf 1138821) (lf 3293511) (lf 1138821) (lf 1138821)) (node (lf 55528894275619) (lf 954857684640038940) (lf 55528894275619) (lf 55528894275619)) (node (lf 129206375243971) (lf 139646433280052) (lf 129206375243971) (lf 129206375243971)) (node (lf 7181492323) (lf 6051207670890045292552) (lf 7181492323) (lf 7181492323))) (node (node (lf 80999653353768227677749252) (lf 3375473) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3020201997) (lf 1026943867054456860) (lf 3020201997) (lf 3020201997)) (node (lf 62127843418129) (lf 9150611997831264501844) (lf 62127843418129) (lf 62127843418129)) (node (lf 69826572574767) (lf 882806691430170636) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12013707411) (lf 136348770959388) (lf 12013707411) (lf 12013707411)) (node (lf 34638307581975) (lf 1144031961552699432) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610110881943) (lf 1103473177297993736) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986798647) (lf 7969930278730879074340) (lf 7986798647) (lf 7986798647))) (node (node (lf 10671579283) (lf 1117004866834595916) (lf 10671579283) (lf 10671579283)) (node (lf 11953940565911115702338) (lf 9371972904725949218860) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 14832853197) (lf 1103489671851704356) (lf 14832853197) (lf 14832853197)) (lf 3195157))) (node (node (node (lf 1409359877) (lf 3375445) (lf 1409359877) (lf 1409359877)) (node (lf 1026915284114751620) (lf 125351036878876) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1495239061920104460) (lf 8855392018564662329398) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 9003074083391570215076) (lf 828753600028393480) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 647199) (lf 3539321) (lf 647199) (lf 647199)) (node (lf 3288719403) (lf 1117021358502264860) (lf 3288719403) (lf 3288719403)) (node (lf 16175079633) (lf 8412724221582542372950) (lf 16175079633) (lf 16175079633)) (node (lf 1144046262788374702) (lf 7305658332095684329492) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 83418980840616371454885892) (lf 128649974317063) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1107986125593821334) (lf 1144050653250650152) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 66526963769431) (lf 1103473177566429196) (lf 66526963769431) (lf 66526963769431)) (node (lf 16711884985) (lf 8781587019075087368230) (lf 16711884985) (lf 16711884985))) (node (node (lf 2214846487) (lf 981902375571374166) (lf 2214846487) (lf 2214846487)) (node (lf 125908377247941) (lf 954875276826345524) (lf 125908377247941) (lf 125908377247941)) (node (lf 105785658228184424664121374) (lf 1103512761730449446) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3244321))) (node (node (node (lf 11074183301) (lf 3440987) (lf 11074183301) (lf 11074183301)) (node (lf 819750800901554310) (lf 1144014369366392860) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8117504253868195217548) (lf 1053942375477198902) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1630363545429098570) (lf 936823494652968968) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1695919) (lf 9060024348) (lf 1695919) (lf 1695919)) (node (lf 1450033) (lf 100059182432296) (lf 1450033) (lf 1450033)) (node (lf 14698602707) (lf 1144034160576086106) (lf 14698602707) (lf 14698602707)) (node (lf 132507057660081) (lf 8191102048734865047574) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7896026205551422750854) (lf 123154362794036) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 69823216672799) (lf 8264961094718503436332) (lf 69823216672799) (lf 69823216672799)) (node (lf 136904298930389) (lf 1103490770289606676) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162371) (lf 8191327255104513048646) (lf 3162371) (lf 3162371))) (node (node (lf 53328528793629) (lf 1080987063388209163) (lf 53328528793629) (lf 53328528793629)) (node (lf 14027382981) (lf 1080980466318344244) (lf 14027382981) (lf 14027382981)) (node (lf 9371954918371161194702) (lf 134705074077790) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3195179))) (node (node (node (lf 9740061023700435124228) (lf 3457381) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11611234467) (lf 1144030862041055260) (lf 11611234467) (lf 11611234467)) (node (lf 14027448523) (lf 9371972922318135263308) (lf 14027448523) (lf 14027448523)) (node (lf 15906726093) (lf 7969660049559096819724) (lf 15906726093) (lf 15906726093))) (node (node (lf 14026940557) (lf 123154362794012) (lf 14026940557) (lf 14026940557)) (node (lf 1466419) (lf 1116992771199516712) (lf 1466419) (lf 1466419)) (node (lf 9002984002601856041108) (lf 9150639028225121796196) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1859795) (lf 8191246169420499304480) (lf 1859795) (lf 1859795))) (node (node (lf 14564139157) (lf 136348502523956) (lf 14564139157) (lf 14564139157)) (node (lf 6644359235) (lf 963864885103083564) (lf 6644359235) (lf 6644359235)) (node (lf 122610379350219) (lf 1103472078994309146) (lf 122610379350219) (lf 122610379350219)) (lf 3260681)) (node (node (lf 2886000675) (lf 94560953106460) (lf 2886000675) (lf 2886000675)) (node (lf 1777873) (lf 1117012562409111604) (lf 1777873) (lf 1777873)) (node (lf 123710025212113) (lf 1103503968455868496) (lf 123710025212113) (lf 123710025212113)) (lf 3178813))))))
set_option maxRecDepth 524288 in
private def p37928 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf72865c7a91005432634082b6a18f1abc3ae480790d6201a5bdc5b116f520a640488288f6323043d850c5811603a414d8047013d430e088814ea18300d41e250bf812a076485550bd836a079285dc6d705f942e61128f7ea16f081485ac2dd04b301d412c50b383a60382822c037078909e68228278a1630b6c36347958bd6079a061c795018542be2b58616a15b042c24080e0a157042c854c48301c11f2e3e580a28f4722643d150a78d961292852c08f2079428e40b87788ec301a40488761211542863d98818a13f15ac307509d9156221a82cd05903cd41fe1bd907e9feb0b1c7fa509b82162cf280fc819104b230c4124b3d812e0b4c070442f813210ba40dc06916791e4e061901f02a11e3e061878f0f262304458877910362cf603e8009079910ce04c843296672ccc59b86a11679426603a82d501c1425e0f98370a07f40fc0f35093838e0234849508580d2421284ac4830bd11f4e18f87d2a127045418f903ca12300f4051508f867e05ac19b508d8efa1f82845c46b00d20dec1e7508980d20f3a843c83309494216004807c8f331e64061508380d20542840c11b028941fe32d84149f1b17c47c6507d8efa20da83dc78f0185090612082509157231445586eea0f301a4131804100f541de3be87e8a0eb405c041507381da099416087d2a00f17c425347d380d2409c43587d3049e00540039006a04f01a43c087ad204d41c63a68364900b2264402506f8dc20bf2805c0c32016079a836c7a90f69404600d80c320221d8a3f1c86b0fc520464588810a0d7081c15b4821901220823e5c7cb018541a602d82a720cf081c11b47918f22030a7c6c0c3094e3e343c75065a07e078a831c06901ca027c03e90618efa1e2282fc115029d417626885ab0aed229603a88a4a0b713342774273811e09ca82cc7a90f7d415e41e88090f1940d604980fd055640d282ac1f30c2d095e16a82568fb3229c3ec4ff181863fc403e505382ca41460b0836e8ee71dcc42348a585aa22927d8cfb10bed413e465885d918a2172826c5f71f621cda45bc8b9116d1e5e3cb80c2909f213c43b88d090832314420504b8e3216c43a948c79192231c7f1479f8f3e230c3bd5049890a0382823c4910bc91dbe07c876e8fa301b43ca87d101861a9c12a5045818640443ef47dd91821f72821c6030a6541060ff864704a91f3e45887cea07f1efc3bec8b10ef940ee0368265207540f603580c3203e055281dc03f00f51e1e46187868fcb1f9417550399ede21e281bc6331ff71bbc7fd8878a06b016c054502b811e01b40ff902b04ea1f34819c8c30fbd40c6036902a8f971e3c46087848edf024c02880a88ed728a4520822715551d8641080c30ede1e6203fc7cb0fa61d843b58779103e01fa80ec793018501fe80e807ea05f22c440d502d8fa621ac40f502b83fe0942814c37b0a220f52813c07b000a053a3f3c8c30fcd409604c902388fe0382810d01f01851da63b480c28f5322c43d4501f8f5222c43c947698ed21e523f5c76b0fd5407600483cea0371a845a747a591821e9280cc07b202f030c7f8cff10ef11ede44c87b68f57205c3dd47698ed21eac0a75003a0061f2a80ac1c5029d404e46087ca8f67230c3d948179182205a808c8c30f21403e3dd81e4a01b03cc0f180c320173fc43dd50098f5622643e85007829e01ec802c7a5200723043bc500183c604e47ffc7bd1ffb230c3cf4ffb919222a27cfc0991f3d3fe63b587d29fef232c448c8c5112109063e980c30ed61e5a11cc239004609027fac1ff049d3fce17487e581861f947f8c8c10f1d229610282568ee31dc44524fef8e1e3f843a84fed804a00dc11b4f718e1e3dc27f5c70f0e691dde463877711661cd2185c72d0682057418583388ffb1c2c1d985a509f51dd63ba87fc9fd3083c10887049fcf13c442387370ee71dcc45e4fe19fc2231a7f2c7110e653f8e38787528fdf23143f74fe18eee22cc39b4fdf8e4e1c1c1a187409fbb1c3c39b4fdb841600e27ecc5f7099621cc7ebc84309e11fde46487f69fab0d5c5134fd3899a13c27e8c59f0e9122b645686ee9f9f12f437148439172210a7e6c7230eb13f2e2e78fbe9f9320fc42dc8c910b53f1e42d88c911653f160fa80e0909323244244fc3869a0d3c18782889f830dc47dfc2fb05e603827dec21505b60a227ddc2d905113ee633f859f084211727dbc74f0d9a231c464889e9f6b1ccc7d9c5f51f6322dc45c88729f5f132c2774fad8412081c1a84535871214d27d5c099090e0e242194fa9891a076c29485e0900323044004fa780120014000846d0a160f340a88fa5903a3e8e44c87aa9f43034c06c80388417082410587049f3f12242194f9d8e461c942ef4f9b8b46118a7ccc4831f2f07542f04865918221927cac5a308cd3e4e34687489f231c1c39187409f1f128c40b8f8d918220ca7c5c2d70d8914d604c8487085514be29a86fb0a5d3e2630687489f0f17fc3a44f8387be14ba2f1c09907063e0a2efc5e301ba177a7c2c1d50c0e120c2f24f83888a11fc2154f81881e198a7bfc7350c663df645a887b918a21ea7bdc6f51ef31a347bbc5a30e913dd6207857a9ee712bc26080e09ee31cd43a888b31edf23244634f6d825606927b5c7150e6d3da626d84dd00713d9e10682d904bd3d962d58f6389a215d27b0c24b04d1) (ReplayFast.packedGroup 6 0x474e3458748a3a318c48e7c877112547363408748a39703fc056482f905e11028e4c5ad0bed471e2ce84d909f94716420887b0c621ba4277457d8b7215f28e1c4cb108213ba8e0c4d90a0146fe3848748a37b1cb419c51bb89ae13fa8dcc4bf0c2d46de42184eea36b222c33251b389ae13f28d8c3bf0c7d46be396815d067146b61418350a3571a4c33151a98c4a19c28d3c34d0dee1d228d2c59f084216428d1c5411fb946862d685789faf3f5c42f519f916a1cda8cec59f23371c248675199872a18c28cbc4d90b214656048808f0cc5464e3788748a3231adc070518f8cfa1d228c6c6fb0eb5462e2ae860ea31317143ad518785ee0dc28c2c2830ce5460e2d4875a92d70a0c1a5490b92160d5c4b5518185ee1b8a8bfc207051145f6048808f22d945ee3999179916e224a21fc49b087d45de0ee8370a2eb41748b9d16f10bd45c60ee836ea2df22dc39b44c589061314070516d8c3a19928b5c4cd0af5207e036881f205e3fe480e801104a145a604980fb01c1459e2cf8596a13b427432550f783c643dc04f516580ba02aa7cac42f08660e0c7ca5163879e4586851807aa153075408490a8a2bf01ac28888b11f4a05528aec2c306c1456e384823ca2b30b0c8abc797100e0d828aac0e908760124051515380860f3c8a8d0a300f9453e02880aaa29b0b5c36c84850d81452e04a85cf0b8a038401381a4a293174c26f8590a28f162c7b651458e521d628a1c56b0c29450604f90f703c941960e09064a27f072c18f814ea27b18ec1e283f90b3a13f289dc15f0a3e064a89cc0eb009210f405150f58cfa43d2117c77900f504fe3d087c70eca08bc09f50d18c5a434289bc03507b944d62d2838d8e161d221c5c38d07161c1213cc08f059209e2899c5a308b944c635a8756915f00f445750799f461dfc03e500383f241e4801824ea25f12341ee512d8352078a895c1e321e343c43df512988de208a893c7290b961d6a892c03d087a448e03e9121a0c2028288fc783107a129a88ec03d00f9446e002807ca2331b8426351178cfe19da88ac7a5201d444e33d91118d5e19d285dc2d72175443e2389086a16701cc85946df8dbe1d22886c2ad0e91442e165901ca213010403e51078d0a1d22882c30906a1440e2a684d70ff944062f984a2a1ff0ddc1e650fd8d62038287dc681057143e608d815ea1ef1e1c3de50f58c4a19da117c399045d43ce3d08788a1e31df403e50ef887a0282876c5a509f943ae2f981e4a1d3054480482548ecf3e8c3b350e78db61d22872c0ff08ae02aa871c8230f321de4410807b00120f32870c7070e91437e2888154a1bb208c80750879046421a86dc4ed0275436642b86aaa1af0e041ee50c3805208da158c2b10e9142b6105823ea05b03bc81650a79ff21e04041509386ee0f3a848c61b1efd422641984a2a10719fc3a4507f8ef201f283dc09f20561e22839c77d0105418e07f845501590e1e3f18274870b0e1c1c28704a0830724411502d8d9611c4252502b8efa01ea19ec8750be90cd619a86fd067940a681683ce8f97022c3e5424180da09023e8c2cf0fa1401e07b90a68ec311cc3b0407f80de01fa464c0f10945231623790069187024483f48c1859a424a45cc06f208122c623a9028915f022c83148ad837e430a454c0772159229e0df9082913b06fc839489b88da422244cc08b21212256163902a911f017c11b407b80d201ea040c069010101f6034807c810701a40414197811a065a127c06d049d028e04580a284eb023c13a4199811a06620cec08d03390f4603783d0879f01bc1e7409f8116027a209c09108250f3603783cc87ab01bc1ea43d380de0f4a0cdc08d03350956036825484a301b4128425380da094a0aac06b02a90546035815082a701ac0a9414f80d6053a208c0910821028604580a0882b024420a4277811e09da444c8b9115921f645c8888909b22e442647fb91721fea3ebc8b90fad21de45c887c8233231408c482d918a20b23b2c8b10ec9215645888548f8f22c43e347a191621e82411c8c120f51d7e460875e9017230441147f590161fd23edc80b0fb521d643b887490c721dc431484790ee211a418c8771061222e4538894910b229c445482f914e20ba43fc8a710fd1db6464876c90db2324447486b91922212404c809113921a6404886c90b3202442c483d901220f240ac8091029215e435889a8f9321ac3e4480f913221a23ffc89910ad1f0644c87c08ec7230c3b147c59186203a3cdc8c30f891bbe45786ee8edb22a4377435b8ffe0d6a08cc79b0231006e3b6801a8ecf1d9c00d47658eca006a3b1c76300351d7e3af801aa0cb03b40349064a1ab071c16483609feb01b47fa5015822a01ac80a50d3837a434a12bc07504ad3ef604b8fbc9f77025c7dd442b813210aa058c093016102b604980ac885b02642164431813210c212fc07504bd096e03a825a84bb01d412e4289812e0a2227ec70b09f9057e039815e8157024c05540a9812602a2057c093015d18fe384863e8a071c2c28144ff8e1613fa27dc70b09f5140638585008e831c1c3a04f6d812a3db20d2c09503493d9e03a8f66a0cb419403d50d3811a044c0d38196a1a318ac01c503b81de40ea867c6890e911f9e16180f305d11f7e3f387dea19b1a3422e505f838e01b418f905e9f33181c7cc43dd80ee)) (q (ReplayFast.packedGroup 6 0x4fa4e0c7110c364afc39a49ab938226ac29f89a29383150429e89c0a66f4cdc39a52e98c8e4ba29b7c6890e123dda7f0cfe10e9d4db6301936b8ae217829b4c58d03494d9e0df80f30f254d9611b863ea6c71eb4403915ca4b709cc3f1925aa6c301149afc1b321ef039c87b535d81ae031c17e493392664d6e46f8135124d3a2e0d981a71d154d660e6851102a14d5e0e5932ca6ab1d249a9c6dd05f91dce26587130ee61cca9a8c59f08c54d3e22b90e6a1870074861534d8366039c050534b8e5a0cfa9a4c5a3220d43ce02280e721e54d1e91586cc913b0c7c44e53458536028a9a1c8bb0e714d0634c8648a67f1c4c39b47738ee613ba99ed22b1fd54cee1ab88f6a0630b1c818500384c6400a97cc6870e91257e0df81e691ff1cac97c420391fe0d5c4af4201840608043b653398e664cde3b688b2a66b20748178fa3203a003c0a8533384962502998c35712fd4cbe41287cca65b0b343e94f1f9e3e098c1338f3d0dc23c9a78fcf071e3e09943708f14a65725fc994c357123543ce0d990f288b7116c3a453278e1e1d3a992c4210ce14c7e06c802b263d4c8e1bd8410a497071492553218b3a1d22879c0a121e604ea98fc6850cf610b28b1c019000e458a98ec04300fa0e8c3e2877aa637186c318498f931e24ca98cc779102e0f3298bd1d304794c5636e8748a61b0c04986515386ee454a989c26104c6394a988d07705d54c3e2d28f92a607036406a807700e6179c98185e4a61b186c8f7871f1ff54c2e03b807309ae14ca4c7c9b10496263a97fc0d901aa1c9497f53098f8a0e82980c34726014c1e2d29082a60315bc980807300ee14bc03a8f591ea23b8c79a850b0e821c9c982c9c71322092c49b530389be14ca980c0d901aa1d0493492ff8e46179a97ec753067a234297dc5e10eb5252e110822512954be603a807325ef0c2419f4f0d84ca098c78652f580ea01cc19a4fd18d1a3f4240dc77f103a206a8aec1c122b94bce03f8250a5e31bfc3818216a5df0c241a652ed950a14fc54f52eb83f24ba61678250a5cf128c815d02b106d4b96012802b006200dc7b484fea5c7204441352e185b208341528fbb0cf60bf296fc44d25bb0e0c21552db8e561d6296cc2c501d2407296bc57303394b560e2811502a94b4e03581cd0f2d4b462c68534a59f0b1c12a51498b3e10648a452cd83ea12ec3095297891619ac1c8842ca4df152c8d9926f02c24a5a965cf812593222c43052c786820dba962c07300e24b0e0f9818aa58301d412c802f01c14afe45a887b0c614af626b872d0e094aee2b187fca5731bac18c52b78c3a18c295ac72b0eb548062d692010dd21b9c32f8ff70e9d48062d6920125554ace37484eb0c6911962108464a56320c444052af8d264ab630e91d1a3a2197a955c5ad0ae94aa6348861f0cbd4a9e1d583bd0071430601090c0a54b0db416f86cea54721dc45152a18c323dfa2b3c5670e814a7e4248516a53b088c31b529b805e097a93ec5a324f94a660f9818ca52f135c2e587290a614a562598616a5273dbc3a8528b8132024c33f928aa22319ec88852918dde4a3e42384eea51b1564298527d8d0a49f2945c4b308c54a26049801f012e00bc11e82b88567024c04b82b705661a2c93852878aba13ea942c87f0fe149ce049809705ee49ca941c747056d4a0638a8734a36716842a591b2a4ff1ab442b8796a4fb026404984b908c549ee30e8632a4f3103c32f5277881e15d293ac099012a167426c8596a4e71a1c15b5271803e00bc11e48bf917e1cd2888c099012e4442191c71506461cdc45fc775117d49be2e58610a4db16b42bb526b807a01f48308898a4d31c943a052678d5e1b8a2adc7250ab61d02748c1ad1d21499616c9263841a0962802d005029d498616a9258a4bf0174056525d84260854382525b811e0afc3cb5259840a096292bd01f0829495630285e6a4a7042c263525180da07e43af524f88ee0dec32383d4a49b191c1e9524b822a1e4a924c09108ea208a923c2cd039e4072789c0ef01e23c4a922c5ed0b81490e38b8750a483041c91fc1d501c148f6169828905fa19ec33848c7918e22ca91dc61d1efd48e62668576a46f18dc91acf7d0e6948960399224a467187431a5231887210dc73b522fa2f21982916c6cf24571dc445d522986f611cc8a8d151079919e633c867f0855489e414801aa44b01dc2975223821203ec73e5221807a487e21c80a0a1b7013486d521d9f5614d433f8672a43703c403e521989da150a3cfc4ed0f3e01f290bc111022a399a3cfc79f0275447e88f807ca42b00fc03e479380d61e4a846d08d04e5484e031863b047948460318038a41f07ec14a8272a41b0bd434680a5056d1f7e15f82e90fbe09ca905c2bf03f60a3413a52098d960bb2903c1d70246057a810c1bf2042054a902c661240709c41a5520190c62344430888b0d26197c372874ea3ff03f405651fd86120d2a8fdc6990d9d47e624d8fb6a3ef07cc1b751f58d323eda7ecc53b1fb147ce29d85b123da21041b7887123e307742fb51ef8c3618ca8f6c4cb0a7613c27a2c24b0d323d128f5c64b23d321ac43c51e38996478a81bc61b206d479e2fb91e590ea23428f1c53b209613c442188cca3c316843a451df8b4213ea8eec6930ea1476e26c87fca3b3136427d51d78cf61d228eac3470e81) (q (ReplayFast.packedGroup 6 0x92c8f5542b86ae2b02680cb3b044a3402a14ca7114fe509e9008a7a99df1a4c3508cee994b1a4c3508ca4a84b1a4c3508c1aa8470d1c1b65421867a34faa0fc863283b1334955541b97ba2fec6038c23184a506626692ab0e1e50227e4cbfb180e308c61284cd0a824aac7e484eea39f18748e78630998316e46605417a38a22d2a0ac43307060a8c25a8466a82703dc8434eb9844a3ae2a08c61d2171503e219940d804a08f27cac4b91f2950267e38734a36b18748da88609a7f0bdca048433006a50348d3844705ee0d3437e875b1a7d50360d2940b83a20dc2a04c4ad280f122c37154058a8213d287cd0f90321473e8e78664a7e74fcc33354038d2232a2463c8c70e6d199e30f86a10ccd500609a91ec867b0cf49fb53ff908e22f47ee53fd828e145a9fdcf6f27dd4fe61da863ea7ef167c2c993f58dea1d227f7c6931fdd1d4644588cf0ea10f061e0858f846a18fa19ec58f06794fc645b8feaa7a32b0c09a8cb08b1f167c3a486f10eb60d249e8858f083209c404c8409259a4f4c039807500ee0cfc29b93f10e121c1c9ee8357121e24144908915123623dc478861d23561c3c265830127e7222444953f18972427a9f7c69924854fb60e880e0a7a3163c2cf8419083a09c404c8409034609fc3a486f10eb64fb49e98039097602943098467020e4f429f6c7090de21c1c039807712ca25bc4bf8955130e14dc30e870f12ae199429e917aa7d70b7c15d53e988ce4f4603182baa763464c3ad433d8b3e1d24378875b06794abe1ab8a72867b0cf420c8099255e080c25b93d2a55f1c2413f81a3067a4f442cf8419083a09c404c840908ce0e5410193d30072018c15d82f9255e4f7c1ab8a9f141a08949d8502180d64082957cc03180e30349578c08a7cf0d5c54653e586820cd29f1d1791fc94f861ab8a78a763187433291b7a762224a8b7c71322dd357e9c9875c9ab71c8c3ad4d4b823a051269fd0b10dc51116103823c867b4f442c7859f0832107413880990516068c1a4827f0e921bc43ad833d27a600e425b83b708cd0cf638486f10e0e102421a801d00e601d403b8145067e14dc6a58495088a0cf469f8d4d86ae23d269fc07700ea01c40338d3f1ab604d46a64d5b9aca356c6ae8d551abe345c0e78049059a11e407287ca9a7f01d40398d451a6a34dc69f8135063e23c219ec95512ca261c9ea896f12ae187433285b1067a225a6a5c07700ea01cc0388467072a46dc6a583571a9b01d40398071115e23c46928d1f063e34626a5cd451a2a34d46a38d4b1a9a34dc69f81cf01e211e40888511059a1e4a8dbc7090e0e25544b293d512de255c30e8665099646dc44953d18832113422480a527a14f7e1ab8aa2a7a709ec0d080e09b274f4c2f685f31b254f7647a93db86ae25529ecc2db0d854f5e387871517794f4615193d0a7ab150429d8bf0a7a302641b881d106da09ec9e880e0a7a736442f88e00a7a301dc0388185080d4b9e07892e6a27b018c89e514181ce450289dc1db227509e60e38278827b013409e53418e2e4d0240dc0f110354b6604592d8a41303dc904524780da491a922c46f2489457e0e6915e86cf0b241b3514b83b2452a89bc48f226d401e23890068ec303c43b053798d024de29a2c047268948063499200a5af072496b44658b3e119295ec70b2579493623d924ca1df03ac877525583aa4952837c10b20dd15f6268857ca24b03ac89253cf859209ca462c0f51189230e23988c291730b2c45c48b180de22c2943c5a1250d4e7e107939ea70b018c9c2537f88d64dfa9bec1d926f94f360ec9368a6e703f49b9534d808a4d32945c5a32515159e1a38566915b01ac456489981ca22628d4c67d2351156e1a3855aa28f07648a350e580b243927dec66d1f794f2e34386852796033405753cb8d0e19ec342842d004a02c29e4c64725e54f1e07d80fd06e1245e1ab89169e23032c0668289006e10b2728c49105b6038271dce511c7609947884e5184c2098c72853c5893617d29e1c6fd06954f0616f8370a77f15ac9dec1f30c21253e1ab8910929b4ef44a6867d129d4ef6345868113c94eee2ae8616a773224c9dbc8b70e694ed61848336a767089431953b190ee18ca7c1c60f0c2205847c153afa2e63d929d6c54d09f54eae2ae84d923bd4ea634792daa74f156429753a5844647ba9d1c2d504b904f6276813ca74300cc010823c8f1f1e3c001801322a14e7e193825aa73b081412d46798cf219ca9cdc0ef25e517e60ee85f8a7330ddc1e850f9a1f2064a9cbc0ff015d4e5614687e6a727122c16d866f0d814bce8b192f2a59f07fc967523380be0512775c39b24653a461ab835916a93a2e7458e911dd54e4638e87130e32342a9c7c10b020e1852640d1ef0c661874640538d826a478a83dc03d20f54e2e2f984a6a71307e4166824ea29f03e48a75387943a289c1cd8a1ea70b0a849c1c63b0477081c11d538189b2164a7f0c70f1fc14dfe1bc843708213eee1068fbaa0f7039483d537d891216342f2537ba6f64df450c8225144d4df61108223147d4dee4ff8a0f044e2802198c09900e60ccc1988fe90e0a0e4401c46bf840a097a35ec6bd01be1afa9bcc283056947ae30d91ef0d3247aa9bbc6f90de61bfc7f4937585aa0962836d06d03394dce151937180ba02a295fc08d022a0714808413f809a) (ReplayFast.packedGroup 6 0xdc41b6834d03ba1bf42fb816b0b6214dc5f64e8d88fe10b2744c39b1382306227ac82d108213d267ac2f704e210248b68893112e21dc4188cf51d0b0e6c77584410432026c15d4cf5881209c48b6888b119e0bdc4d68bd119ea2f3c870859b0b06161c5e28bc90d421c5c3a785b106e20db41a689fb178133d620489f5a87e45b2333c40911f60bdc4d68c1713ea3054870859b0b06161c6018c0f182209c435086670e2e222c467874f0b620dc41b6834d17d227ee37e816b0a6d27d660b870f182209c42048c0f13e34ee433349e7873627024efcce90a76331a4ecc39b1f5d26f651a8a3f136b0e6c8e744f589ea06e422049ad8712121c216433d867a253a4d4d3c30eb5256629e8a82929f0bdc15a82b7089e198c15848fb867a23ea480c0a7056d23ee2cf88d38e92198e37b834a882f253c4b8433da89a102419e88d313be26b46af895904f650f422784170ca6198c4d48d5f04e21024485808b13b21a441ab8eab120223ec2d68922935b46fc20b49a9936a26b44d49201137925664ac897112c225e4900898893b327eca2c89d893bf194420bc8d3082e111c4f3847f0892111ca0a89de93cf438446982710812357c8bd49df84fe503c15d466393ba275c4fb8911136627d409a8fd6882f234c13d833d011a022c13884091a7e357ca1e917b21c2113c9e98e891d1a105c17a8e850d9627ec4ef89f112f226d49f589e6882f09ec67a827f0cc600d401284168cc734fc67a8662882f026401c8417285e03829f4c0c927e54f4e469840904e234fc6af917b19ea4f4c01a8662a7a710241388d5f22f650bc0d248d3a7ee0cf49f484190132234c9e9810902160dc29f4d3f70346167c20c841d04fe0cf404c88d300724f4c05382f527d1234e46b835711a5508639487049f8f3f1c2bd53f3834a033401a8432996f16c465b53e3912621dc95b53df8a72475299bc301063133d60158cf4a36b12dc07051ab8972183a8d1cc15185646d46054cf581b210ca677c61f0e224cda670c61f0e2e4fca655c84711010cf619e827108125084a11944f0e12357c6708f7719560d5ca148a7899572f546558bdc99c31c24670944119de4f7c7bb835719ea46ac44988b723464804a2c8aa0a347468c5484cf586ae33d49f18abaa7bf0d5c5608a9728323ddc5514cef8e1251046778f7727be46ac44988b7288e4804a2c8c04a88f2fd45fc85411fc94f7e6008a49181a13342a088430cca1b949ef4cef8e123ddc6775441a8820d5c55f94471eee2a9aa20cc2328823ddc6054ce18e12517ca2b835719c22b1454c9459156d515e7bb9456a8bf50c4613545d966e509e9f888cc8aab15542964cf58a82509a670cce11eee33d2a2dc6ff0df214b2a2cc4cd0c3e1c5c3338893112e222443182ff287245aaa2bcc29181250645fe5455916e3f72a29c33928a3075ca21c1230349210e2668893112e210c4319442a89f508ca10833d0812357c138917b289b168c259909ea8970d5c53d5449832a4bbaa1ec48b0d8550c61ab8ac2a8370d5c55f53df8e6622d4420885d288545eea0d93df22f60d5ca14d42914e545ee8bd835715522a9ca228aa4a2f750c41ab94470a8245ec900943d156545ee54e91ab0e1e45eaa23ca9b24022b1aa18c357158a4fac55753dfa7c250c49ef5437916a1cd2a18c357152e2b04a0c8abe99c3343c67094371a1a3f5ea0e84cd0a823f5aa0dd41b28622f54655ccab17c550c6a188c0d18163024a22d1ab287f1c3c9dc5431a87e51042a09447288a50c4524544797ee480460b54458c3a19944498897116e210c4318fdd0e6630043739443a2d606bc278544197fe4804615543f97fa30a460991b5a36a5072a1ec61d0cca224ca1dc8b70e714f8e9f192a8a87306541a6543586ae2abaa11d42308fe105c06c833d2842194c3315433832a222417f834ca85b0d5c55d542786ae2aa2827c89111421b3275cc357153933be6038c21184a2f745fd8c190b5a50748278b378e2e1a643a746638e0e1d2422785a31ab609c42048663166d32ae5ef920117ad198e3318caa99b30d5c55946639d72198c66c8357284e29c2331ccef0cc60d5c4498a9f141a21dca0fc61d2765336666c91ab2402224c1ab88771526282c54a8cf9844a47ba66cd3eb19b233e4a0e92c90ccd4fae30e866506ae225ca0f8a989d730d5c5598ac515761874954889310ee4ecc50b4cab995650943318893112e224443b887d10c62284a1293eb180a300c5748eb918114faea1a93eb240250745ef53eba84a2fdc5fc8bfd1d73187438b8d01a3de1b3c130864a995730a460b8c1f0d224aa4449889110ee22848f786cf04324faa59bc4091ab61c1c3a485a3089e3ae438387490896113c6ad827f1f56499459b8d0119560154a194d0180a650ca655c08500c931a6a1c8caa966f026401c823d068e0c4459b8d4b06992cde59b856f0e812cde386872718d22cdc1ab8aad14222ad452c8225285931a65608caf1676341c6808c69026a092c75a4eb99822301c6108c2517ba2fec26692ab10be218443b87711d720b7c15d821923de306275cc6cf19fb1a6460c45578e4a155c2964b37966e33f4a1b8eb8a8470cf4a1154398d32328aa1bcabd026a32aaa1acaf124022b9aa19c56f080d508e219802b28460bd4a178b3ca86328ec9008a44a85f0d1c0f4836ea85b)))) (q (q (ReplayFast.packedGroup 6 0x308ca0c8c06947f4fac51f4f958caa3e52966d2cd085d3e5627a8f9528c651eaa33c47f28cd51ee742842f28bf10c406f80dd006e00d4a2f547386aa288aa36c27106a1507635087170e9d3e56328884309ea1024a31946d283a51cca3b8b8f971e1334a3d83551f2951ee30e886110c6222c8b6835504e247f45b383010e361bba5c7c355171d51de1aa8b9ca8e71024387944f28e651d4a3b547986024ce2a3bc61d06aa42e45695473a8e62e1e1aa8b86a8e710242a083550e1e1cdc45a889128822e2aa38c39b2389513e5c4941906aa2e425c4c35517115076a36840928e230545ff8c0b23461874266941d04e2217c8fe8bbb0e36513c4445471881251c4a398a3d28eb133430e870f283a217c430888911160bfc901916ca8e72fd45a485410c3a3f7445a887b112218cc149916ca8e31024a3752b184463dfa5e1cbf517861504958546f97ee5064601546d949251ae1aa8a30a87b0e6ca1e884509dd513e17f834a9087518c421944ea8d300dc1445467897210baa31c4f5067a10bc23f92cd89164602421c35710853a1604c85a31d0a1d2406f80dd0dee3f0c1a581a500660a227cacb8f283a2e62742c433004a168c7ca92cd0151210e27a840928c60cf41ac8b57108651045a7484386b22d2444b884310c614e474291ab8b4646aaa31c42f0862037c06e847f091600dc01a918128bf0a240d2834e9d0b2d24a0e8b4a89eb517c27a8e8528c61a1ca0a54659cf214447404b0d84422c32a31c35728bf13d43438e85280f2d141ac8a369d0b13d47428747288e3c46342931f0d0e02643ae89a909161adc78880e0a03712fc8a14e8589ea1a1c74293f30d0e513a742d01b06aa3a127eac27123f93a1680d8fd509e913a61cd861d062e3a1477584e91ff53f56341868708123f54a2f83571452501c5185461844a2b72a2fc6850d0e473e1ab8a1c9fab1a0c3438fd4a03713d4341840920364744a2f839b053e45b414b8293239d0a7e1cd829ea80f51044498877280d517e3428359146951661ac8a32a037406c27a54578b621d3aa2ac359148147461ac8a3ea0371a14341868708122d345a1839b0d0e1a0c5a6861d20364742a23c1a1231a164a333c86b116513d633384f4a853089ca07c61b0e223dfa9fbc3010e3e1db29f8c7111769234e2a08c0489eb4fc446984f528514fc61ab84f527ee234e469859f237e4fc4a0788d309ea167ca23835521c228baa23d0e1148d50fe5d1835518454fc6a0784f5288e4fc4a0788d30b3e106427a809928ae12e4307853928aa12e43098905287d515ea23940f09ea4fac1aa8a250a82515630e8739116a21eca2a5447a81e290ca0788d30b3e13d4a2b84b90c1e14e4a238a3ea8af28fc51e8541288f1874a239455a6f618caa23c87f11763f74524543f8e924b3437b81ed1f7e0384a1f86e2a81f13d4469835727be503ca17543f85b60d2aa07c59f281e1874204835916ae406ca1f865ea037406c5ab48d38cce234aa1ec87f256d26d6388873491a713d446989b5285145ee5ba835517b926d646984f51369289e24a868f0dc526d61ab93f691a726d4a2388d2937b0d5451748d389ea26d446989bd144e26f41aa8a2f287a4382513c355144e4e1c4e08a28937b026450c89bd0e124d9421680df1f86161c3a449bd8812290c51a8a3f073618744de8631052e45ea469c4f511a6513e1ab93de91a70d5c469544d8a7a150465f48d3936a234ca23d43d237d4d9601b802526c9510630f86a10cbd234e4da88d3287b161c1a748d391a613d4a07d0e11d21234e27a88d30b3650bc30e940f07360d645ab8b4b0a823df2469c9b511a550be1ac8b4ca81f0d645a149b589ea26d4a079429a82a28daa11c35516e950561aa8a1ea81f0d5c27a89b527ef0d645a249b589ea19441388409136a4fcc9fb93eb22da224c1aa8877143a501e9bd8eeaa7ef28d450c8a3f073645b414fc893112e21dc4188eeb053e11029f9ca4327e30d5451553eb86aa289a4dac4f50ca209c42048357136a4f7e1ac8b50936b0d645a689b516854d961c8838326c94f4e02d80aa89eb199c27a48fb8a82294a27ac4f511f60bdc4d682b5056e016c05580cb01fe1b1c8c053c3a8aa23329d8c2df056d4ace07f80aaa5630e6c7bec6311efa3f728e7ceeb22f74ac42204fd7a7c22f72755cbe106ae29f2744cbdb19c30d5c53b49fb8b361d2227ac65109e926b623f940689eb19544fd89ad0cce13d49f0866704e210248b68357112629fc9f88a7c93f719544d6866709ea0bdc13888fb081227ec536839b19c22afc4e08ab49d0b1cdc45a887b10824acc2774ce18cce0d5c27a4a6d86ae29a24fdd16d06ae224c44b887710623a1445b8a6b1fd629b24fac34106d926b633384f5135a0d5c55649ad8cce13d44d689f186ae29d24d6c66709ea09c420489ad21c2161c977835715662954555830119c2132c2ad8a84935b199c27a827108120d5c5588ab315561c3c4f84667a7621d6c2c385838dfa0d3227ac2f704e223ec4d684090cce13d45ee8be322da222c46789f517c243842cd85830b0e2f5c97789fb19eb1a845ed49fb97561c6c3a785b106e20db41a689fb17a527d6204827113ea2f7227ac8fb19ea2f2c1cd8e89184643842cd85830b0e301c27a93df0a761c945f644f5980e2f2c6128a4305ee26b420484f510e2) (ReplayFast.packedGroup 6 0x541e16180f71fe54f0e9e1904aa53f4a7c45951758a7e45d2a82c4090ae9540e180871b11113fde34994bf1fee1982a80c729230648e2a7fd057094553f6a1d885e90b7216c91c534390fe4d0a8dbd1b7114221ec448927b05270a4ca7653e3a7c653b292dc2bf24b553ee1aa8b5aa8f31c54a3c54f984e219927b0ccab1dd51f6e44187db1ec14a4e949889ea9ef030c40785bca9eb0c04390888897132e245fb54f3973e0d5460b51e7a3ce1d4aa78c6930e9e518681c927a9f6751841aa8fb2a8c351845ab548d8a7627625bdcb7b06aa5232a77c1950aed46de30e86cf051e0a648db94ec997716b42d88cba8f231e44412937e96f716b45bd47518ea253b630e8660a9d71a4460f54e98c3e1c7c34894e78496192aa72cfcd0922356aa71c3d70725538624485e0a36b12a48da54dfa2d65376964865e87170e2c1ee4861995618da417c82f10c1536e06685e6a2eb1c4c8ba53b98e224ee495454d981be0b6ca6a54d789221782a6ad1450bc21d72a69c699294948ae91586d0a9a3122421754cf85ca1b3aa66c47f085d532e3498e9aa99310241ca845ca98f224490254c58b622cdaa61c40f25515306435889ea97f1a4c38d874e8eef1c3c3bb9462a97b122421654bb9d0a48ac7f254b99176221432554b783f61d943f08272a96b081ca3d54b38ebe20341d154b1868246baa57c5a9295b1ca43ad5173a2e65222a55c2d306e152262ba94890af5525620794951ee94d2e0ae934aa95313347ba54a789364eda936c4cd24d948be9178734a94b0b9474d54a386021c5419054a18e22307aa4fc41908b952762ef8f58a93752041a55499812a0d32a4bc70f0e2a1c4463254958aea52260ca9488a927187c3488660a9231c543898baca91f523460085ab17e552362d885ad17c9522e1a6834f012e5202a44c5a90b05521e04a8097069d52162488f96a90703342f05481861e0c4401c547f859a400aa3bc34f069a025c37e9476a8fb037c06682fc8b07160c3ad547b85a60a22a3bcfc3069e51d616d8758a8df1784a35c4910eb151a606f85e09f7b0d2c7de87049fff04ec7ff81e4a8cf0e0c21654638d264c9aa2fc355174d508e2079200a68f4d1c7ee52058c3e1a8490253b78d261b328fac70f23e946fe1a093b4a3174edc451517b8b724c9a74dd22d1fd53a1634c86cc8d071a0c8df4d5f8b6214fc7f04bc3841608da218c38308612dae6af89a8908b0164054429f853e508c8c5917b284610bc245847f1e3a2dac5e1942322f610c47428c11006e10bc012823f019a02b45a88c0717f62f2c4228c250b5a290c577809d04463a6a5b5d17b28be508c5b5545f9786210aa27c843285d508e14f859d17861c2c3a48687284650be9ef8a42a8471c2c2ce87490d0e210aa0ec35715552e2e1aa8b8aa7d70d545c94cb78b5a32da5e1c65517854f2e113822515a5462e2d0946723154ebe113822515b5468e1ab8ab897872f0c8bd91a2a6cb51545a7528f96ae48d61ac8a48a34710bc23f848b1e3a517a8c0c22515ad45ee14f8fc98d0a44d27cac30925793c462dc8cbe9a7f1c041a54bc3853e1c2c2ce87490d0e2f0c69f8e979d22291a69fcbc3053e167438587490d0e26f61ab89bc97870a7c26c859d0b26068438587491e22102469f8bc314923a5c5204bc39a7e0a7c26c859d0b26068438587491e223e5414f870b0b3a1d24343868309b250bc3878565178613ea7cac6871f293ece1118af49a7f0a7c385859d0e921a0c34383571a7e1c3c9f5861d06aa42e44ff4d3f89b216742c981a10e161d24788868728d5253e1108b228a031c2c343932089eb224c43e864a867b018c02f8500853f0a7c19e8bdd284613d44a78d3e9d0b1a0c9b24d3f853e0cf48bd84f516d710bc245847f1e390cf632a829f09ea3ecc19e894f234613d44a78b6b053e10247e44b8d85120d2a4a7c6851a7e253a19ecfb30d0a2dac14f84f508122f545f1833d1d0a2f5c2d68b8c9f672dac14f84f5085e11fc2458fb323023c748d1c35516ed460623f848b1e3a10247e48fb2a13f089c5864fc986aa2de474b8b729f67501c78ec68723013a5e38793b9288132f67d98fdc97870e545ca4ba586220d2a5cad235256d2e3e29f93ae971b2f6ca208ff728390a7e14f8b6b89ea21143ae833d16d52e1e947888096db132c65e4b6b891610ba5aec35727d521163ae89a909161adca348432867b1a1419e484386aa13a61ab8a2a853f13d442187470d0a0a7c217847f213d0a7e32a84f510861a14341868708120a7c5d28b8d172a30447e4839b17950a7e20484f510861a1c9e586830d0a10bc2188383004a00dc11f80df0512211414f8bc323fa2e3c3878b5d099a51d41aa861d16da2d7c1cd83010eda13a441f84f296bb2e1c1aa85410e1e2dac5ae839b06021cdc27488b5108250125e1d44f28ed0a7ea31829f18162f3c5aa8bff234616b41cd82931e390a7e30e946f178651d45e2839b053e45b414982971d2d51be5a594751691518ea378c14908b102442292cda59a51aa422cc2b17a2305c6068b5718020e6c2a084cd09de0a7c422916d10fe0a4c77552cd86ae3e561ac8b56908719544218f9527e6518c27a833d28ce4b32a31cf9509ea518c2048ba5171a2e54a3d8b8c972b51f41aa8b94971b2e341aa8bfa974b30941aa8ba4a8fb50641aa8ba2a8f7)) (q (ReplayFast.packedGroup 6 0x1d403b8f3b00e63b944638f51063e0d044a849ed840624144ab89870b62036406a85e70e4e14fc39889ed00ea01cc76f89572af60d0439749ed929625a24dfc68f1fc1252e3238fe09287231c18f929f267d1cee039831f1dc51c9e48282030e4e25fc4ab93010e4616c44c34727920a080c4a18727139a26fc4f7894b0eaa386c4f6872b13320c0438689b7099601d4013801d0e7647b40a2883f1d8619043b649ef920a250c39389bf0e5626644f689cd13c226dc03b807500e64ccc79c8ed9029a3cb44f4c07700e201d4721817f030a3afc77c89db826a04dc4cfc0ed2255252e4a18727120a2734101894b0b56276c4df872b133227b44db89e10e1a01d4039851113de386c76e861b0c3e27a44f983ff07f219447dc8edb133e27e276ec301099622ac3fc83249c3727b43959333133127be4f6807500e64ccc76e494b92861c9c4df872b133224144e689b709962784386820300ea252c425851713de3d0418f8f5c93df24144a18727139a278410189bf0e5626644db84cb0e1a27b44a5884b0a2e053428a8871060217d42fb80f503ba27bc41f8e1b2a6601d47608ec982fe0dba70dc07500e204d409b81e30f7e25043be824b00fa392a4f7c0f5099601d403884ef23da04d40f187bf12821df412589cba2a2392a4dfc20312861c9c4fe89052b36036406a85e7136e27344f0807700ea272c7a08f5f137e1c343a7864713d9272e10189430e4e27f4482959b01b203542f389cd136e278446d870d00e2019c013801d07f226fc3a9874f139627464a5887093970b442fa85f708e203d40e080c310461f043bc81e3026a051470d91511d9126fe465894b908247b439dc13512351c9e39380d500e2009c00e81450e75250e48286fb040601dc03a807326524c04391872725fe565c95d8563129616c4ad089ef1286092cac88edc92971bc437d80d9005627444e38937260a16b44df859d0b224764216874907724c7c34089c51396252c8f555a180ee01d42d885110a1227bc4a1824b1e71567636b86c4933f126c4cf559b93fa16c44e65597932216c44cd49058e4a2414acb897e920b566c394959d120a48961ab8908920b566c394959d0e52036406a854d244a17948ec8395077227041ab8904ab3b036406a89690aa248942f28965a3b20e541dc89c112c9566e39282030ab248942d4959b12fe2554386807300e2009c00e959cab371564101959b2b2d5676acc81dd2b39566eacd959f80e601c4013801d2b3b05140c5559ba44a07742d4870d1a9a56662a0904cab2f1c949945595828a063aac9c72900ee01cc26f9592a617153498555938baa14da8c5d18b0d9d55ee03b80751e5a144479a52518aca55ea117c04124a208baac8c5071db1563e184896aab1b21ec44891ef2b1753b410c8271056956267ee91c31169561e16f93789a03186c46588cd119e21ec43e87711a0156162bf8748ab074614ac0c2831a7d55fe34c87112552187c3308e851d3611d432581ff2afd46163409184aaff03dc92d557d872a101aabdc3b923b13fc60218ff0aad318bc32b49e18a0a26ac4db853b13c147ae38b91ea903711b440d5209858a48221b3c1c706cd15a62d1856887831a341e051b18d1246c29a2c0e92689119633f8464a3b316748ec526f8b4249ba99ac727068a55a23b4c06b0ed145660e0915888c301ac99a445f88c21d1c22f50298c8e40a49745579837e551a8a8c04300f9229e40d8fa3114e005c0029150aaef01547ed557585ea0bbc070557390f618daab8c55d0c2148ae9158734aadf1cd4ab6c8bb0ee24f04368556b8d1e1b32ab4c56d0e813c060d384371e01559e0849048aacb09ec1a755638eb20b6c25d834f025206928c8c6b5232155861b6955f85ae4902aaecbb706ae2962aadc1f506e14ef62b093bcaab347f4aabc2a106e11b0e06580cd0d85555604a80990b2d54d637d86fd025939663d9877a995b329c3508cac89c313841c9473d9cb23c6439e82631e654e469c89534aaa71accaa786e29e2f1d3478b554d81325532aa8c4830bcd553e16982d70ce543be02490eeaa9b0e0c01c554b9616092c64d554982a2003c411554782220542aa2c2f70575550e32d8274aa830e3c21555298e061c04a94553f9cb23d1c1328f32aa3b0324a8e524b8a22492a7adc41d08b9325e7ac874d1eb52db6a3a8b6d192d54f632391529e1b26b42174e4f837e1e4a71bce4f1c6e3c34781506380ba418aa9dc1db0321393e727826704c238faa9cc5a9284d41ee0ae83348e7b396483d8ea48e771cf4392873b02be063a727cf231e1a393a3c7c06f0f1d54de34090e099e32c9c1258cf0aa6b1c4466654a18e6a3faca5055338c861db2a13d427264d54c600e802b00e201dc1e28406aa5f1a4c7db552d85a60bf2a95c29b20f554a61c99480aa4f187432f5521aa421d22a92d20329d948b6349922d1fb9548e2b591b8aa430dc43698758aa3f0b6c1a74ba7974e0d54613484f8e32213c3a75295904a20d22b4c5692529547606685e8a3ab15b48ea551b9ff647baa8cc5cf0eb9545e25990aea8eb13342688c92897751d41a544ab897612ac07052c9a5923dd2a8ad1770bed544e29f8c8eaa230d54569550f8b725422a86c7152561542e2d4875c909f213c28b5509916a2174a1c8576a563187495848c78e1e231a9a1d3430c65) (q (ReplayFast.packedGroup 6 0xbac252883d0fd9261e01f8113034e03b40cc8e5900f925969cf83dd071600dc196825a92ab07342849546929711e487f494388da142c87f4941812e0b64070493b88e60dec1e64937822606f40cc49338876448a479c12327991e7e01f879e91b7073486f484b86ee1cee27683a08b5f19bc9ec451981fe11fc22480ab004a10aa1b1c6250ce50cee3578672845f16749c042019e660c7c7a4418981de01ea0a6c263045d052e10180d901aa179c1b1814b120a05344c38539267e22cc7b7904b0b623f8416888d7117a21d442488b510821c4c03a807100ce15944aa84cb23da3ebcacc85f50a2e145426981bf01ea11b480e87690efa250c4e5414d83120c8c1b1814b120a0534101833b0a3214e4100933e867706241918363029624140a6853901b203542f3820302fe06142d785b1137e0cea2d7c14d0a330d044cd433b80ea01cc03885b11fc20cec76f8efd1c960914760433b80ee01cc32388f31dfe3b94765824581da22b401f907883130d8c0a589050a72080c99f88b31ede1c4c06c80d50bce01dc0398301031216c48258fe10402091418f86471dc9091603b807500e63cec76f86410a1e1db2100c5b10e2614e428c8565136106261b1814b120a14e42b28203267e22d442085ae829b14e4101933f11663dbc45a884101b203542f38189029a159449d41898a72080c06c80d50bce01d40c491bf1335062603b807500e616c47a88f3512960cd44ca414d80ea16c439d904a8297052c49989cc82970d8c06c80d50bce0c8c101807500e6052c0bf814d260225fc0c4833b133106260bf812f0a7225944fe893723c6212c18f957a829b0d8c101856f2b35052e1b180d901aa179c10181890ade061429c807700ea01cc038806713fa566c46d897f0aca26dc100884b11b601dc03a807100ce0d044cc8941029a052c18f8e4b13b63b020a5c14b0602132c9c691e3026e0912425c4cb0e3201dc03a807300e2145c4278e291dbe3b94425847b0c8e03b442091531f5d09160a6899f1cc2392c0a68719063e091c122904b25fa232c07a846d11560dfc80842019c6a3acc77e8eff1daa00fc099820083130d8c29c820300e601c40c481dd1266566c4bf893712cb15944db433b86120cea49bc9d10bed24ce2b7836290df080c29f89048403143c38c85b10bee21c443788411ede08047d7904b06ee1d9c89f436386c6248649089868e771cec79a43638406036406a85e700ee01d403989332602241438c893712fe14fc7af8f411dce143c4a1836312a124de980832304064ca438c807700ea01cc29f8f5f1e823b9c287894306ae01d403992f711e124ce10185b1120b4cec4ab44d38222134c28b47ab88f607e4814472f881219c2393c66f08590c8e48283230e4e0d8c398872e8a33132c45a88b3117a21047b7884910ea47b47d78fe3264e14542fa85f7026a0ddc0e0847b01ea078c3d583ce86c701d403993e48647241437886fd01b203541b185e106460d342c087488647080c386872712ca241428c8737117a21d419185f703ba0dc449986810cf64d72499c2030dfa035c014834b05120a94a8a48f380ee01c473086471cc51466101853f0a32271a1b1c0d5004e160c0d28583064625941018727120a1c3449b859d0b3e161c4d58737116a22f442088750bea353499d801d018e02ac8f68faf026a23cc21e84371d510c8e4b282030e4e2414191836326764894386872b0a7e1cdc45d8885116a14440e685a9126603540138583034a1d74347872b0e1a24dc2ce898f0c9d24de37886fb13d924ce420853f23da04d447884e700ee01d4499935b049627a479c4933aaf6092c49945198e1a1bec06c80c700ee01c429c89ab0ffa146420384c70ca224dc4e28225212114661ca83b9138227121b1c90506c6080c2d8892112c90c8e4b28203064614642d8892186ae248249dc2030b5f26ec8f68135124114664828363a6762592191c9650e4e2414386872b064626441809305117e0c92191c72b0e9616a44b282030e4e1c3429f85b30b5616bc49d899513aa0c0499f832311661fdc1928363099627bc4d84363859a212428c876d06fe0f3c40e880506c524ee10187270a7e2594386893b0e6e22cc3fb88490a32264c18083250c8651e24c6c997093626324c9c72b06ae23c249dc2030b561cac2d4807700ea01cc265850d1db224ec4f7898e927701dc03980751db21cac4c9824b127527be37886fb0b3a27b62c88749263e2daa4b2c90512ae080c4b289ed0e4e16a429f870d0e6e22ec45988850fee27bc4f9872b12a225a438683250dd61d74347864a93df1c344b4872b12a216a428889ef0a7e1cdc45d88850eba1a3c327496593da1c9c101890512ae14fc386807700ea27cc4b28f39267e159445989551092132c28a49658406241439389ed13e61cac4a8896912ae14fc386807500e21cdc45987f7109227e428b89651c961d547268e410c820c743b649f98dda143c19249658e1a1c9c101890512ae14fc4f689690e56254439b88b310920f2446b80670a2e052c4b289f912a9259648289570e4e080c29f89ed12d227cc06c80d500ea15947a089650bc127e629f88b5116622f442088751f5e17dc02180ed00fa1de43af83050c461db24f9c72b12a225a44f7c24b124d27b63938203120a255c29f80d901aa179c4c385b113da) (ReplayFast.packedGroup 6 0x36343ba888d0e1630dc64987070e162c4c3848c9f044a056ca8a80730dea1bc429c852d0e0e1c2c589831b0de61bdc3a18371193a1d641a6834b26fa3d9c3388cad194e092c6df4c9d8e12124416b9575215608e46d285f31b0130de1808539025e006c0c581470e2a1cd445987f7186e0c9264dcc9b0e121c2cad58ace99371c24385909e986f0d543b3870b230e2b3c1258b72911b051c383870b193a32345eb815d186e0c0438a88bf2a960c923bacd8d0a7204bc00d818b028e1c24383870b078e3ac4ad7815d2b5a327464c8bd7186e1c541808c9b2a96186c32683250eea2232ad7c70b191a56b61f4958a9d6314e4097801b0316064c384870b03b614a402a8341240e057c9d08a6f1b02069c6bf4d8faaea0dc26c6c5391b0b1d148dc8766934b03b403e47678e121c1c32b401b803613b43b385390e8a1bc437a83f107fa100c6ea8def0c2e05bc2f98d710a6655e40df8be70f5204d43df8ed88ecf0ff46c5401b8a721bc437a801b00aa26946c4816f0ecd2696ad6801b2b4e17cc4d2816f0806376a4d2c0550a721bc437a876787e214ca02ac7090e162c24647822517a5006ead6801b00aa366c0b78d692af21ebc42c84030a8617cc6d240558e12015411e81f708060fc41fe876702de37546ed8dd70be611b42a190ff1343205c42847678a721bc438586f50a6626844d28c8d0be637bc6f98d77009a0ddc08887671d61006e3848d891b0205bc20180551ace363c11e806b022207dc1038d85011e0fc46c683fd1b1601344a18377003556b629c87450806185aad5c22516e156a61118b44ab4f1c243858c99161608945eb55a58d1e4612ad1d0a312750ba607b82e8ab430c5ca074ffb9ff618c2acdc0a50575565e8518080ab1714e46c9958b1b1d564640b880cab1717bc2f98dfe88ab11548b24a758e121c1c53a8ab0ab1304d45e7557f92760dd41c183cd08da37e2abdc3e31a4d55860e59546aabf0f8c6ea555581e24542a99c70717e21c1c3858c93026a2a32898c5db2261265ea9995070de21bd44cb80e0935726ac4e655338de21bd40ea81d30a6129d6384870b14ea150454f55158dee5262a83c6f10dea01cc03b8532a9cf2ba409a8a0ca9cb186c38890b8a1531d1426081f10c2d37ae0c78d3106d237ac6e881cb01de1e3a6f3c7070e16273c2a089a69a8b1c24378870703aa351406f85e70eb21adc32b4d4583aa52944d181110de242a40708469092212243ac85df0ae235140e581510f5e3e8c41090ff127637b46fc881b07fa34aa6a2cde71bca0dec49d8819104a4dfc2088de3086a10e48b28d449097013442554a58e8a1bd406995550bc151863858a8317ce04d464649a38e16268c47b813512ad4ffea3091dca7cb1c7ca73522f8c3e1a4491753d983aa07442c153c3a9ca356c9e18fcca7930d248a38fbca78755841b749f38d2227cc95453ad823a4f329cdc2df138d0e3e1c785890865497692e8288a71b47148cf538184fe0d429adc05901610efe2d283bf09f54cce248955ea6531ca42ee875aa64f07641a64e2580d201ac0378e24a64301a407782bf01853d0677e82671e814c7e0f79190a60b1cb40ae8532a5ff1c2c99052fd8b5a4c9a97bc7130b563ed27ffc111037e3ffa971c59b03494b861bc841325c60e8a951c06109f549de2689276a53f1a4c330529b8d020a0c1a7834b0e0204a49e68676a44b1b5c9c951e3823a04842c951bf89ae4eb2899c6990e2e3eda895c4b92265448e04b82db2acd3ba623d93c89d63142cabc4e8f81ca01ea6bec1c101ea1e6265ac6bd0d8212443ad4cad8d1e32b43ac8cb49a7716942814d399a7635f40d98d389a7706b40d38d3a9d0f3a1c0d681a71d1d3a1e74381b31dd13ab673f8ead03523ac2814c47b03f20ddc81450eb965a2bcc1138adaa1bf08841118c1496c3437c5d9822116c1437e112822316812f0e02a8bc2a1234a6c0704efd80823bf2827c25d04b20cb47f45045807a027a811c11502a140461fa8616871b16841c6500b822a06627afc4890b1a4b727aec48925b93d460df899e9e9315c40d24f41a0ee0ba279dc2c320153bfe97087489dfb099c03d4ef98f82079a773c50b0a853b961bd8473079d3b7e87881e69c8346cc2d08561032618440c584fd0682076c093c12702bd0ec60318039076239023efc1fb051a1f7a76ec1bf20b2053a76dc8150f193b6607a90ea9dab294c506824b15413b2e243838907b93b0e009801904813b061c194bc9d7f11f423885f486c719f41b14eb380d601b41924ea98d0e0ad270dc3251c3601ac3b34e638d3a16d43a74e6185ba097272cc15d03213936077931100f5392e2d585f6847f018c822823e9c8711ac2524e4180c608fa71ac53f278538a6265853d27fe13c270dc321064a072c0a84d4d891210aa4fec69923de21ec45092a493f31b34951863093e710dc36649ef88de073ca8349ed910a233a4f4c1cf06ba272a4edc34f06e20744ab349d5a7de40e48f749d18d261c3c30f8feb1ee2509ca5288b51176073c44888850ee21924037957e939703dc2378ff2938f187443f888b2b1618ca4e2c69306e20b7c74d49bfa09e197a4ddc0632a9926c629e958893370b049cd499990f6210431b831709e5265e85484810a5926560e880950212408a00dc8210035264e0349018931f3fa412d47ed81ee))))) (q (q (q (ReplayFast.packedGroup 6 0x498415c49af81e244248a88d9e92931e4c230857f802e0f320f5c1eb0c29112e225857f1eb923be343928891cf23bc1ab88e691df252447749a7934e14f42a089c2934f269c29f89ae9b7f45bc4394d8f893617ea6c6c4cb0a7a13c24a4c3591291361e7458eac9b0b15748dc48e786aa239a6c1c3b9237d35b607b87de8aeb103ca6e85749ad7026404983b508bd35161648768888702742214d398d8a19d267ac097194f02548824c9d8352079264dd02f079d324e4108d7c916322c485092d6991b30e413f949a987300e40d1948a86a3189401a82830622461487a83510916068c215458f812e026487a43c38d160f0c2c74c3585064de453ac2b901fa02aa4d1c70923a5265e1a487048f3b0e6c95b405580aa2f822e9c41b0ce1056e08881cd02a101561cd8bce80371e7453a801b0a7204bc378870b0dea01542e9818f1ade056c080840307e213b46ed85331bae32342f68d451bbd1e7629c95071345174e00d836914ea1c1c38589970f3a174c5e9479d932e006c0c080550a721bc437a853307c6324c68c8d27022204f43ce8d250f4a55824cbc0550a721bc437a8997186a0f6c2994c3594ea30d4a3085412a6530d63858c34932f006c37b8c39132e07441a64c399936006c0c083e907ea32743d78fa310421dfc6538d2709da30e2653c03f00fa02e40778dc921fe371a64ec3f51936329a4cbcc9b0036060464e803f16b201f402a87090e0e1d0c32b86c9132e1b8a656c58d1f2d329e02a8c3909da35c4ab08de2993b1d1438587431a5a327468a8ca71a4e119c276843d18dd329e69680551a3229d41f18d2928c229d400d85ed1a6207bc6a24c9d9a5a015468c8a75003614e409780fb22d20af464e83e31a5211b46a294610bda37aa64ecd2d14ea1bc437b870b1a4e13b464685ed1a6212ec2f34c9b8036060402a85390de21bd42998c932af63464276804d02223494ab087a71ffa0d5c09d4c938e0e1c2429c80550dea1bc429986570d921d0c1f486e3007e2d6403e8997932e1bc437b833f157349941a549979cc22ae44cb4b5981e203bc6e64ab98ef21e043d287eb2ac235dc6b58d6d01e2099416082ec932f37146d880ef04ca40ec160907705d9253e6d286e11b31015600d81ef02d605a4691803f03a601cc29c87090e16265c6ed80f100fa1dfc3ff894f072a13b42a185ed1bbe101c294848d134e01540708d9b192608e24a7c01b02d605a4691803f132e376c078807d0f0620f43bc881703de074c0398a750a7237543b38b592a2a557c3648ddb0de61bc43a186f51bae14b4236957f127612946ec8435297a12244a74997803605ac4cb84ed1571265e00d81ef02d614e4384870b187254544cb8c930472366c64d8ae32b522f62649c2ef06d930e63858c3797a630d61ab8a6e96b3376c37987431baa557c3b38dd70d9255fc236893b094e12946ec8de70bda10d46ef8489297a179caa986af24821b8a55cc3f51ba929d60f9801a929f554c070488d993e089458947759566089450b415b831e0ff46ea401b8a72361444687750a7204bc00d818b0e0e056c0ae85d3a7aa2f9a0adc775111a174c53a87070a7204bc00d818b00e61bc437a9515129e0fa455c815b27a92ae603986f10dea2f9c0adc15b0a5a120c6c7494f8eea22342e98a75129e150455c918718112ae638487070d92195a4a7c707111a006c3ba85d314ea08642768c0b15e630d41318267129e17cc6c38d8305de09724a7c7431b9a36e47b3894f057129d6384870714ea150460a8af304462d5253ac70913832ba460182231695174e446877509da04bc29c801b03261c2438383410ba608e468e8d811b3e00fc0768a7507c60fd403e8da11b4a1de42f9846d102e302c60189c107a529d63a290108ba714e4097801b031601cc3a295150ba6185c308848303b6363a2e9c01b0e0e22343ba84ed0e122ae45ac85d31816300c5d88715246d174e29c812f0316545438384ed00e61bc437a854127aa056c2968a751a72510c2e98d8e94eb1c1c5798709186a30dc6cf903500b608f46e3820514e930de3838af30e1201740da8d81206a08f46c3820504ca360a61acd1b1a4e17cc1fa8d2c96b31c1c51e8541148d2ae64468539025e006c0c5877507d22ae4a8a807328c2056c1ed8d8e95731c1cac5852927a929d61328db2929f1bdc151834a917f4f2c4a78b90911b2d64446853900361dd445f8d85026a2ae453a822529cd2ae638385eb0a8229d41128a14917f14e4097818b06021c1c09a84ed028e22fc2f5854114ea55cc3fc8c350e3e2ae261ac707142a0c941258ab8917f04d429c8c35117e36145064c358e0e361455348bf8a7204bc0c58301026a051c38a88bf064a092c6c28aa096b304bc29c801b15ef0d040c9488d8eea1c1c29c81351b0a223247dc2651dd1223647d8a5c8eeb14e4097801b031601cc0c986f10e161bd46c68775111a30dc64983412a2a30d40ad852d0e162bdc3848c39044a1c1c62086f10dee0dc464e875918863fac1aa88b516b20d2c43d828324f630f2649c70b17a605745d54c378a7204bc00d818b1b1a1dd444680730de61bc437b87070e161d0c37a9515186e2f4c5f0815b0a5a16a46498be3284e1a3c1a6937d0ce233d45ee4c9386e21c2c3848bd915c61bc42ed87592aea56a464e4c378a7204bc00d818b0e0e) (ReplayFast.packedGroup 6 0x539c70241eb83d6259470295332c012596af981eb03a639a4076806903b63a0473a89650376032406d807b0ef21e043be87dd0fd6518412f8f6703ee08147378e6b272a56fc9e78e7108fa11bc14582fd1d061b6473e5461aa6607aa87dc04106a7496473541ebabfe0d4ca3081ea86a70d4c73281dd21f6062a1a9ce6903a2083c1068352a1f738144b280ed2bf23a0caff8205041a39ac737804100f61e043f58e75272a43eaafcce052bf657e4af9c0412be639aaafcc9652bf203b40dd960500f6003c802560580d225940dd80ed203255fe1688e7483d70fc4a73818d1cfe3994b00831b1cd2259473c850b223e1ebc41096051d0214bc23c85ef2afe07ac58b5605ac020c9cb02820d2bfd580606d825f1ece083cb00960583b20d4ab00c9651ece036c12f820f07e239e4b008e651ce6061c73f850b29ce39a474093a70bde2c5c2018614ac03075c1a94965ac0239942908964ac0358044b256038f5e20841e9560181b6097418d94e71cd210141fe83f1080639fc73b8e791cfa447c7d2894292cb036c702925904ba39acadd8e651c0a39cc1338e7106d2259473455ff81b6096287dd0fb1ce157f6283894b0b82203c40e55fb88f611c473c83e71cf90d9e1b38e6eabf30c6c06d825c92cb036c4b2831b04b957d6adf877d2211259670280ed1cea037406d8d352be639ac1338e711ce643ec74182d12bea39e412c926512ca39bc2828525011e3a0423e9020a1f7037406480db0dae42ec360926521f557d60dd82d108f657d42888e8103b2399c90b95f7811a1da2afad021011e4b5aaf9c0db24b157c677e8e6aabdf3d9c0478e6eabdb0a8417e467981e2264a1c7c5890cf20e3aaf5d4611c0957a624783dcabcf0b0c1688e711d06042c2429098abcb122474055e385aa498412e95bb1cd5578608390b2abbf11ac1bc8412abbb003c0a750e9839601ac18f90e9203a40f43e7801504a943a6007801121d1576e15e82d51cda39d40ff831f25ab095480492d4a8271b2ca0955d98f2e201c18d915cabab040c70281071cd2042c73e80e30196575473695d92bae0962aecc1071cd2040c70281bf00d2038c884877d2b7e39d24afc7c112bd575e69a846b08da11bc73d8e791d02149476555d5837e098c9968e74ab171414288958aab6307340e18e651cd205a4ad88e04aba714a47404f8d88de3e32ae8c3e91cf9552641b88330f525522ae7c0991cf6100cad98e7cab9b01c408180e095ef01e457b55cb9d02572c28395c11cfd572e7408817214e038c1e68013001239cc03e832b0efa39b4ae4d2471ce9571e0858e7d020e39a407180cd019239dc91891510ef21e0c405883d26fe128c2b885eb0be2178474055c583820b0c41155bf811e0b2480e50a7a14e5704adf95c382d639caae0c1731ce5429e0b890a6a1370b041638e71213639ba853c1692b82429c73e55c182ba11b42358e791d9639eaadfc15d08d234d40c9832f0652429c73e846d2a0d429e853810515ed429e0ac8073063614847028193065639b485395bd87d239e2853c0b9018211a4239847b1cf63a0c04c80e105b60b5c7378e7103fe0994853824eab77098c908ce73065639b21c2c385242156e603a8d351dfa01ec735803b040a010c01c83851ced56de0e58e732b6b0cac73255b3a4d60ff491894dd01ea11ac2f991011df220e2931c2bd057e0b0473792631cd956c60378e7101ee099c020807b0ef2205c80995b11cda0b040fc88fb049e3a0c18d849109163a0473d9249127607340e485051cca481c73355b19ce203dc133804100f61e043f58779102e56b4741849109163a0473d893b0a22141c73295af82da39faad6ce7104ce03dc16286cb24ca0bacad5c28d1cdd56a608092231c0a099cad3c0412aa5562e0af8e64aaff43fc1fb8e76aaf70da4739555f8e9a4912aa9c0f100f5552e16d848b0cde4e4c216842f006e161c97c8288aa670cac7395507871639e2a73c1811ce5510e1328e05051e100c73e428f8c8e11ec07b86cb11f638147398187030239fc7349105106e40bc1e783d306f60a3c2838e7b28863a02a6ece7f28c3061c73948fb81ee0b3c47d47d38fa63992a21c1bf037a39944798e66a79734d43a4538b83de0382355d2891ce50a3e1bd8e7b06ee39dc0098375058a1b2c07b846d00de1e643cb908710121f8c21a828f0d521aac3238e6d10563a047ae8589227a39ac90592d7a4ca39ba415c74d1ce911061338e6a851f0dec1bb837f003203dc236806f088220ac4368665051e496a944c52724d7070473a452782d639a2290c16f1ce5146e290851b0e09149629285271fd148de30d864c9e1f42d4107834a9e1713442ba4ecd9e163b3421d8e7c9e1710f421b8e7a9e133c3c78482c31e153c3e15f82c91e1d40ae078902b1bd542166d38d691b4242146a951b9891e42d401b83dca2df05cc691511f837e142c0a9510588da4e2a850c1110ed135160478d44a10b142c00d489ba10a226a84fc063078940ee072926aa02301640a24eb19d161292756c4371bd6196c745c835104a104a721c061028937ae21b8e429bc703c488f4ce980362236383870b111a33a429d853f17c133a644687071bc6569a446c7090e0e2234ad3853d19d20894593488d8e121c1c385853b0a7e22326f3c17f1a45378e29e8c0a9bb3415c25249c3a4ca)) (q (ReplayFast.packedGroup 6 0x38142f6846f12ca0f8c73b915111361de43c18865107a16f44648571086a14d2108c06908de25947f8420fabaa34d42928e81041e084428d8e7f0bda3a0c1068e6f0596023c238896507c60fc473b8e0500d23a2c90e84df1fd214ac73281cd1fe13a2e23884951cf63b34824865b06f23a2aaeac03707ba3b2caf48469091a39ec7418e812baa39b41068e6f0cb60fb41f883e31cfe381473b92310bda0de474588c8abab123474084692ba957760e18f8cabab0fb41f883e31cfe381473b92310bda0de402188c925ce20d413188251cd6104c103865b1cdd4b5616785110c8e4b52addc74b1cd206fc18d80e3018a39c416e801500f2043473a95e706ca200c3be92592be154f60e5806b12ca54f4aa187790efa1e940a9814f0a0a003c9bb8e83237239e423692d7ab7e4b5aaa1c96500f954f602092611cd54dde23882d1203941e60368e6f011e1de4411906f9ce6149e73a81cb1cca07042934c9b8ef2205c1f483f51cea39e473b82cd06ee20ac73781ff19360b5c741847b0c8e0f3a64dc82b1cde1de43ee906f051609ca415c2d32bf10e3e2f881c31cf211b42028e7f105657f2198ce771cf20ddc236806f0132259400a848920f23a0ca9e8e69066201c40819099167a39b47378e750c8e070464d95be8663026424490791d0639e473b80151a6a3814aa186471cda498416a909926ee39ac0329265274609647378033006e57541c783311cc9550e236896522a554f673c846d1cee259400a94e7020e381484c953d1cd941e673c8e7720f2447eabd8e68a0f31b5c00a848905ae5734702846d00de25949c98e6f1cea023c0e082c91fe141264b284951cf63b3423584a29dbb0d0473948c185ae41223ead5bf1cdd02063ea901310421de41e7800901011f463e8889b839e39d23e8c96508f601bc165808f0186208c3cc8fa30ef220843e886471cda49849d18e6b0636010403d95e31cca14442bf88da8fa3023c165847b00de25943cc882110461de444d427785aa0bf4145848904f239ec845881920661f4473782cb0cb609da3e8c4891cf6422c410878312ca0a847b38e6b008201ec73a95bb05a239940e5876088c339bc0fb83438596550a13cc2791cda0b549d182fd13861a2c32b83431ce509e6236896500de00543238e8309220b5c3608f8b0cb21d2c73a8367167a0384737809503fe09e47334367859a01cc73281cb063e0d9440188050f5257740614255a4ca39b20f5c461079902ee7fc92ce802b1f4473e896506ce39e40f58e6d002a11bc74081db03b2399473a8e67063e02ec702901503af3e8c3bf905881770d9c73c95ff03d639b43e88e7d002a11bc7408e7503b6399418f81d51cd2076490b89650be63b7200ace750fa239f44b288c120f2381405d911f1cd207ac736806d03760b3406187c1002a39940ed8e810be2079a00ac1eb1cda01b43e88e7d12ca02ec0dd82cd203a1f3c18f8255002a1da205dc7d11cfa25941b38e7903d639b404680bb1cce075c0ec8e651cea3a0487485092bff0fbc73f50798fa239f44b281eb1cda57fc0468003001e399c0eb8e651cea41e489f55ff83d639b492283671cf20f8c73b87d11cfa25940f58e6d00da06ec7f85059a2a2416288fc7d11cfa25940f58e6d0376074c0e8911f1cc9259607880f512c923061b38e7911820fc470248c1918207acaf9ce6d248b0b3473a48c186ce39e4460905987c639da460c1eb1cda01b40dd804322a257cc3bc824b0f4a208c046800f1cce053c0eb8e6486cf1f4473e81eb1cda01b40dd80dd01b611b44608e6503ae076c0e98e751cce3a0473482cd011a17c407a901d0186208c8178805106649147028f8d09461b2482c85071cfe57fc74196010d8a1d2c1fc8e7700863b344c9939304960d9ab00c3cf06ee0fe473b55ff8fa239f49228e0503d639b403688c11cca074c73480f508da075c733808d037639d4166901d0efa40bc32395f780fa00241e7505983d639b44608e651cea0b340dd81d71cce02343e88e7d03a639a407a81db1d0201b47c686c908da030c407901d205e17c406e80db20b21702922c7d11cfa11b44608e6503ae399c04681bb03d639b403681d31cd203d473a82cd0186203c80e902f03b63a0406e80db1f1a1b242028e7f0a0e491482cd24d0e961b1474148c18fa239f423681eb1cda06ec4608e6901ea41642888e8103b2447e73a8e67242e0b3418f95f6a0b31f4473e88c11cd211b407a88a71c0a4164a6e48c18fa239f423681eb1cda539c0e881d51c0a399c7408e7501e2144446050598fa239f423681eb1cda142c82c8e6929ce07447028e671cea03c446050598fa239f40dd80f50be641640f58e6d28c2447aafdc31f27111f463e8905f880638123e8ce7503d639b40dd82cd0fa239940eb81db03a6399c7408e69011a03b4afd87bb20bd57ee0f58e6d00da06ec41184792b79417e0f385ef07fe39fa3e8c1eb1cda0c7c0dd87d120be054c73381d91d0214242888e7f07ce39e23e8c1eb1cda0c7c16681bb01ba036c3d68fa3100e3fe4afd826304ca39ac7388e7320de1b841b482a11cd239bc1b280ed011e07fc3a587d11f163a0aafdc1eb1cda0c7c0dd80db265a4e247fa80ef1cd639bc73895f9854241baaf9c1eb1cda01b40dd9019011a399c0eb87d31ce9518618f8e74a79f03cc07789659cd2) (q (ReplayFast.packedGroup 6 0x39d2262c5072b5d0c360348f670d7e39bc735808f0592010480c41d783864922096c10b118104ae7348e05025604b473886d91cea01dc73c84731cf602e406080751cda035c06384691a6a0c7c8018e6b05fa0ab43a48f87088e131a095c155002a04ac16b90aa82ab026473d84732b7904b603a812c825739a47028e7102aa11a400a80e1025639b418695bb03ae131436241d7863639a47028155017e11a400a85e70bca075c2828571242e399c8368152861b38140aa80b901821afc7358f411ece56aa0ebc469002a34d42f3937d1cf611cc73c852504b1055616e812d9cda04ae44e8e74816734d401a81d71cf204b47338129025602cc234847b08f211cc2368e831d0239ec73e858d086610ac33587050eaa12cc9be40b381661eb473440bb90421e0c04140b383ae39e40aa8e8301663a0427194e71c0a426c732904900d61e4c05d830d0f9a0f8487144e382aa3a0c2718e6d01663a04013802d0f5a39a4a7393331c0a099473847ad8176055474187cd01663a04186879321363994824810f1c9d055605d80b31d021e4c84d8e6509c639b4186904903ae1ee473c40bb8f26138c73681d71cf2426c73290490176207c3dc8e828177037c3c984e31cda075c73c909b1cca043c05a8965279e39f473895fd05ae0b4c0aa8e831cde1eb432380ba903f1e4c2718e6d21363994824810f05b639d473781cb063e42923dcc6470f711e4e2718e6d01663a040eb8e792136399400a85050a1639fc40f8965279e0c3473e8e7101be180cafe82d705a617847418e6f0c8e4b3c9978792903f426c73283e11cea426c73284e31cda4124087831f103e3a0c3e68768903f426c7329049021e1da40eb8e7909c639b4323890a89c702cc7408ff105b239bc16e8e83011e412416a8e71279e426c732806b1cea072c3cc88290f26208c3dd80df021e00cc00a84e31cd257c40e585050f2a17823c9c12d1cce075c73c85710b1a230c73d44e39fe20b64737808f20920b5473893cf213639940358e7503961e6441482dd1d06037c0598e81025a399c0eb8e790f2614142858e7f0c0a138c7cb8e7b0ae2230a3c9cff105aa39c49e7909b1cca39d40e582d91cde023c824810f006657c2271c48919590c36013802d002a038c4b280e1090639f2059c0b31cda00cc1868e750f26075c73c810f2136399427188db0f5202cc73681cd0a2204b4733812900d64124019903d2b7e39bc16c87cd04be3a0c19c91bd0e561d344e9479383ae39e4087909b1cca138c46d87a9016639b40e6806b25ae04b4733812b1a6a4f3c73882d5209d138e0598e6d063600cc12d40b383ae39e43c98e830c8e426c73285112092138c05987b9a1d239d2271c4e31ce2075c73c87931d06191c3dc81d71cf2426c732810f05a639bc73a831f2012236a3dcd09b1cca1ee4a3090d48f27138c738909b1cca07340eb8e790a22412408782d7243a1e4c3e6c12d1cce00d43e644e389c63814a738e6903ae39e484d8e65021e39d418f936311b5138e9e7909b1cca07340eb8e790a2204b47339049006a099427186471d061ee43e6c08f012239bc73d848b0cde068c21947b9a136399482481cd03ae39e4288810f0f25138e40f8ec307a9067623c924a825b39d42718e71025a39b484d8e65063e0672271c7cd1d0604b4736909b1cca071404681d71cf241240878027005a005416b921d09c603840858e7d08da51843b444e38f9a3a0c84d8e65038a02340eb8e7900d64124234848b09221e6473d8e8110420dec28883cc833b06749e7812d1cda57fc0eb8e7921363994013802d002a11a423680e11cfa04149118e05113a39a20ced3cf0f9a3a0c0968e6d21360654a9a8e65038a075c73c810f006a005406f82db1cea39bc18f87b92bfe067423c847308da15c47408e7b1cfa10cc35d85e9208e138c82147cd825a39b484d8e650f9a39c49e795668f9b22c406f81d71cf204b47368647213639940e2810f002a0b4c7378e7503fe576c18f92d50a0a142c45c915f1d0239fc3e689650f6639f49b6819c9163075c73c812d1cda191c84d8e65021e009c01680152c02038c4b280e11cfa120c23f8e81116239eab00d09b1cca04b47369567a8c2457a9bad08b1cf5457e0eb96011cf143560eb8e79213639940878027005a0054071896501c239f4241847f1d02457c73d412d806604b4186d3cf26ea39c2096c195025a00cc86a95fe825b075c73c909b1cca009c0168033002a11a423d847908da3a0c7408e7d05ba559c855825f01c20c34082812d1c0a139427195bb2a39580623d95ffa136399404681c5021e41243b455fda136399401680152bf9075e0eb95d0abfb042c73a9099063e39b20ebd09b1cca075c1f0c1cb1ce9075e01a83e107ba426c1f88e0512ca1414732810f03ae05421f0d09b1cca41240878469091a121c2408e811cf639f40e6809112ca1e4c2408e7d12ca426c732806b08d2123474081cd2092121c73d809110461de42848e7f07c20fbc73b91511c0941669e79058abf301ec003824ea013402496755f1a07a435618d825a8f731ee4403831f21a9578e1f88e78a43b009c016801501c6259407084851cf9426e091812506994126af982bd1fe300cc12c4fe980122692745c2cf1d060054242909a8a5717b42378965107a21a425184350a6a15c444d85bc8a37) (ReplayFast.packedGroup 6 0x3efa03fce7900fe095c23480310026381413b8e6d2af639a4076838f1cfa07ac7418491091609e47408e7b205e0244ae441eb80263814167838704c639ac73982a11cde149c3e8876103d50e3e0098e052af639a4076846901be036406980690166005433590ab08fe3a2c7418e811cf6070c048901d205e493c76e958a870f004c70289651dd109e60098e050cd6122c9ba8e7c84ef095c3a389c284af00c406f90bb05fa3a0c0098e050dc239f44b286c908d201a412b8e6d24c239ac73983691cd239d440f81c11ece57d473742578026381423482cf1ce60da47348e7503821d8473d84891d0223143a6883b10ae1ab203fc0df1a6a01fc9aa80131c0a4f2c15282ad1cde39ac1318e6d1ce60da47348e7502aa4e8a03fc0311cf2004c7028d3504ae39f403f90bb091639ec84588210f06554c020910d1cd501fe2348e790026381401882571cfa259403f91631a6a3a0c9748e6d04ee39ec2448e810fa23bfc737427788d239e401880131c0a095c73e896522c601fc74192e91cda34d42048493262a09da12bc03108d2037c06c80d3002a19ac37090ab08fe3a0c17e8e811cf60a2c12b8e6d04f239ac4158e6f0cb6225212bc37b070e0f5440c881d206620141c782571ece11821c7c89b2afe138a1c3c0b3002a0e3a13cc37b0f5508b624a8ecd20560de4aa986910ef2202c2094031898a39b40098e05002a00c436b86e11d0639f416786471cf201dc1f18e77008609e459e822c84f312342438e811cf602441084031898a39b40098e05006242ec17e8e83057a0b4c3238e7907c639dc021822d802638141f48e7d12ca11c483c8065934a447a018c4c51cda004c7028069002a0bbc2908e7d12ca08b473c807707c639dc02180651cde023c16381ff04223a0424680e1012a00c404c8e6707ba39ec294846b06f24afc732421187c639dc0098e0511360842032c3e300ee004c059801505422cf403283d707b657547d0422d898a39b42908e7d12ca0a2c0098e050c8e11b413c8e831d0208b432b83871cde48941508e7b1cd6098c020807b0ef2205c49d85070ade39fa1c3ce8112ca004c7028069011e0b1c0ff8e751ab6073c35e87970cb20e1a116ce7d08da0f1c4b2828b00263814317822d1cd618ec1508e77080e39bc1bb808f1cea491c8178e730fce0f32116c26303f20104aa9822d0f921e02290c66b1d06191cade44c5a74649948fe438f9ce61444ada958a8663574c73242eb851a0baa0f5d5e51cf5004eaf183311ce2498c2908e65080639f4a738e6912ca537423681bf0a1607ac00989488663539c73495cf071e0cc4741438f880639f4a738e69002a1314ad98e7a86630ff473b84031cfa539c73483f1071e56cc74083311cf5131624582d72b9907ae0df850b03d50a3e2369092817739e473682c100de259423480b3002a0a3c741848b092239ec740809106f602ec3cb8823203a3fe43bc902f079a562c283831b1cfe57e4af540bb838607347348e6529ce131470280bb1275083616f8e8309223a040fb806f12ca11a4102820d1cd639bc14695b124b50cce199848f041f083c12c4333913a0054960425b802a123412d82d5113a4b0212dc48d1a6a39c419983dd0a0a14a42928e6520b21de43d2825a9003259416c82dd1cea39bc74181cb011e4dda12dc25b06360f840a9433392ca00dc1ba8381071239dc73d846b24ca42d47378e830d963ab20aace73066639c416a82c9011e49ac076831b00ea0054195881f1cca39f40aa90211a8a485c04a90bf115251920aac10b002a11a40aa909886670b24138808f24d603b418d806905be0ccc1338e6b2bb20814400807d00ea02cc01d80431cee55341f18e7b08e639e2400c77910024572199ce711cea329c935831b279e02cc184915d1006201c3be90272b720ccc732489d913a4e8a458d13b1d0122760858e7d105339cc40fc31b06563994a9e8e74861b032c92c8e6b0f021fac73a881f1cca0cac0b5830d038239a240fc7791cea032c92c8e6b0f021fac3d280cd1a6a072c186831b065a0c9c0a985050a16541a186c0e301960c3412f8f672bae39bc91193951cd11f4e13293cf20e514ae3c1826505824f3c76585050a563a0429487cd9cea39940e587d284ab11ec16293cf04aa39bc04787cd1cda510c77447cd9cfe4e7473a832b1cca142c0e5894884ab0b149e7825524ca510c73647938c4a18fa36cc041058a4f3c774807b1cda1de403a87dd002a0b149058ee91cde250473642559dd20952335c793020a38143358e71090a1b5473986d9103e39b413287cc903f032c12e86c5065656ec73247e78a2205cc73247939ce619ac73887930806381436c87cd9cd24f3c04187810fd60fd473b80431cea1f9c1ac90648f5b07040f34793890a00543c98e6d04ca417a36cc485002a539c0848e050db20994736879385ba4b0236cc109279e1b5424287930f9a39bc3bc87dd0f5a39b416e86d88f9b539c3dcc0831c091eb68098ff502d651847324793a9ce381408486d5090a005404b82db224642cc03b8e651cf2061473f850b0106428c49d93931cf51b6600a8075128249643608e6f1cd61964905466b85ae042c36a8485002a45349608e6d1ce60da47348e7505fa0704166868108060fd47028e7701da010c03e8c9b1cd60ae41318b3d00e61f4a271c31b20e2)))) (q (q (ReplayFast.packedGroup 6 0x4c7028e71017639b4132803101c61f4c41b81551cfa11bc2f684a307c648c473b8e7b0a5609020aad5bd00cb39c405d8e6d0582004c7028265010614140ff8779102e404c032815504a200641e840658026019401841ff8026381473882d90177020c0ae8e710062038c06580131c0a39cc0b986bf1cfe39ac133830d1df9020e059801502be48440ff8e71017639e4059801502be00c407180cd0026381412182650422055408681f102d6020c3bc95cb0bce1cac9da421183fe39c416080131c0a099405d8e79016600540af90a70062038c97941ff9cea00c40838e69017639e4059801502be429c18d80e3019a032c0098e0500d207040ff8e6d059a400c73582110c8e3a0c36b959d045a39dcae391511cf61df49c987d4845b18ec32b83f9068a3e42108c03101c6004c70282cd200639ac0838e69038201a48a98e77270a09e473741ff81660054a99815e81775704059801502be00c406680131a6a02ec9118193065e0ca41c540bb83fe02ec73841ff80263814059801502be00c40838af68177004c24a803105be0196ae1810c806302ec73c82550062123444d8e808063095401883e11cc900c613b82111cfa07fc05d8e7900ee00c40328e6d0582004c7028265016600540af831b05d61de48098ff5049e094c7378007012e3b2c86b80e11cf639dc16d822d1d050bae0098e050062019416cce6d04ca4f3c04142779cea095405d8e790396073c1984255842239f40ff80bb1cf201dc01880651cda0b040098e0504ca4f3c00a82551cde025c13b8e77008609044c9878101221fac73d848701c20b6c9048e8284ef02ec1f18e7884ab07fc01880651cda0b040098e05279e01a4047901d0026381401880650fa639b2120c0432aa5084605d95bc83ff00c40328e6d05824f3c0098e0504ca1f3405d8e7901660054853815f0a523a04237847d03fe39f20aac64703fd02ee05d8e7d02aa07fe3358e8282ab004c702803100ca39b41608265279e3ba205dc3c70062019473682c10026381413293cf002a23ec05d846d1d060554737809705b603840398e6507c223540ff415582aa39d2106c581034907fe034907482ab0194736808f08da004c7028031058209949e7806920ea072c1b3406580ca0b74741803104aa39f416c8e6f011e39d415e80d1279e004c70282411cd6055423893cf002638149ce81ff040a01d40098e05016600ec02180391cee0eac11e41558062019415e82d91cde095473e808f042239e410681548423004c702821104b7096c74041559cee004c70280311ce64f3c03282bd05ba3a0c16c8e6f1cea090473582551cfa11c406f8069078e0ddc203939d02aa0cac1968e691cca200481783cd0a0a1444740875924a9095603282d91cde0b7474182bd00624f3c0098e05048239ac73983e907fe095473c42418082099c14681fb211a01ea106c0131c0a099c7358205242507feadb899280cb01d401880131c0a00540328e7d204a39ec1068e7903fe083e1338352841b0194ae841ff80ca39f403a80310026381400a81ff1d02120c4a08e6f0cd63a0c32d86d906a507fe239809100ca39f401893cf002638143358e83058a226c87d899280cb019473c803105be004c702801524b239ac02082672aa61e043f595ad04b20834960407f857e0baa032c20f002a123c960403180263814738806500fe39f40188e6d05aa0cca018c07f1cfa39c40328077002a07fc018847108d63a0c73d82d701320382018c1ff1ce2019403b801500623a0c16b948701c100c67388031048239bc163807f1cfa25940098e0500d241bc047901d0f9e4b3c18d879910d239cc03280b3002a39d418f8e6502be05cc28285291cfe557c74041ff848239bc0ff82c700263814739807f1cfa25947388065006201a406f8469091a121c2478e811cf63a0c13b9289039a399213bc65b011e1e643cb88090fc61aa41a186c905160bf2120c0131c0a090473982631cd601fc73e89651ce2019403b8069002a2cf412b848d090e123c36483691d0239ec7418e691cea024416781c11f19090603f8e7d12ca39c40328077006200547398387167a09dc234848d090e123c7358e811cf63a0c0fc809125d60b3c7fc838f04810e1e739807f1cfa2594738806500ee00c40098e0500d20054737808f058e40c43e78ff9070e24f40708469091a1e5c740838fa5124b4c73243879cde023c4b280131c0a01a416b8e831cea149c9bb427780fe39f4738806500ee004c7028015167a095c9c284870d9239dc73d81eb808640aa03fce7107d201960188e7900fe19ac74183f51cee0ddc0098e0507ea39dc021847b079e20843c1806480ff01fc73c8031002a39f40f58e7b04ee39bc04b8b3d213239b40398e65002638141f092450ec109de73c80310026381473e81eb1cf609dc73682c7070e1d841b3c6ab1cc909de138807f002a01d416a91fd212107ae73e81eb00fe005404c90991cda39e423689650062004c702806904ee3a0c16b80e100e639941c38e6f0b5e1d2c1b38e74870f11b40098e0512ca01a47398e750a4e0c7c13cd5bf0f9e4b3a13bc46d002638144b2803100d20b3c1c382631cd639cc1b48e691cea070412b8e6f20f256fc81795f684af0b4caf641eb80fe005404c90991cda39f473c80131c0a1b5c74182cf070e098c73582f72186) (q (ReplayFast.packedGroup 6 0x30644f38c10863b1a1c9ef41fd8b424ef208bc4bf0caa308c452896f12e6229c371811703fa2f7429e8bed0b9217347df41fd822e14e40a7c5a120a9045e458865518462294453889d116621247b788bb0fb222d437182df0b522bbc0a788b90b8e17442e68116829f2bbc458865518462294453889d116621247b788bb0fb222d437182df0b5217242e185cf022f2fb45fd8c250e2613447f185150a2e072c4b689711832190432383c9115609b41348117063a01040fe87630f4e053a45cc8a5114e1b8c4b789731f7d22c632a8c23114a229c37185a912de25cc7f08c250ba23f2a453c8a7115315ac82a48a78d1e195461185a90b42168c2cd85fd0c022f745218bcb17f613344538bed0a7a227445a884110ba3ebc6c68f631e0215da453c5cb184a1954a9c8c22914b1a1ca17489d9fba30942e5933f17d9226e44d8d090d42343244dc6930d32341244acd0b1a261a4468848698c3e1a84325485783860704463482b8c362cdc4f69340905319dc33882db0d89207e94986cc90131a6412348018b4a13ea3f3c69927de27b43254217850e085a3f1d3fb10f11f5620792c90cbd1f4e30d82d88acf1c8c2b347d190ba21c40da85f68f9b1a3c7e647b98d1e45123c9c715245514ae295875a8ec319f43c946d38da61d843dc47c98baa1d6a3dcc5411d2228ba3d5c5a9166d1d8629d85390ab62dfc3298b7d15a23f7c1a38b5b1f22092c5c291eb044a2d1a36cc8a310fa4f92293c3410a4d1b4e5a28357143d1afe23684a48d6701241d08edb01411ab629f933e8d5708e411e868720d51aa623688a68cd706fc0f2465b8da61d222e0d329232114ae1b7836d26661d62293c309235d1496a5f9039256d10ce233859f0866117a290c69329d9146e031906689eb1abc96d44e388f217bc28383cd1342150a05cc8190ef60f3405c807c898b14d4203847f08551186089879e88830374064911887c3554c236931887ab458449d43d180b24aca1c7c11d071707440d2438781f60e1602c80aa86cf1abc8a243538cee0ae424592de868b19fc99243438de23e4a19bc337068638bc1318ef48687099c1308e2c866f3bcc71582651de10cce340828305710cc624d86cc865f4b8c3a4432d90f61fbc95c863286532fdc5738b49274a2fe2186c6af0eb10bae35990fc85b30e6c31842c79d72300213cc1f1228509de04c8489247d096e2d58cd084ab32e42d88cd484a7335c65d8ce484a30764a70424f8df61c0c19c424da882187c27a424985ee0db2123c61b13f1090e26b83be845b1a4436642118d1618fa107c4d12a1d07fe3d0813a82ab14f44ec412b96be0d545d840b38d020a0c33b40838842445a032c7010df20cda018c46f039e208a00ac11d0349004e07a912880231af4362848b0ced003e00795f3001e030401880c50026381400a8e750586579c7388e7d105202ca007c0650062038c0098e05001e0044041922302561f34736401182aa39c40098e0504ca0044736408380260554018810d001e020cade401182aa39c40098e05002211020aac00f010639e403280310026041c1f6818a8257020c73c80131c0a11bc12d408380ca3994018801308da11ec23c8e7d24463a0c0958e808023081401880cb04b1003e0328e650062038c0098e0500d239d40e580111ce2003c736831f2006020c735400f802239c40078e750167004c70288a51cd6010401880651cca042c73e81cb01c601a47b38e6f2b7e1df4aa14011801e004c702801104ce09940ff8e6b040a39b2008c03101c6004c70280651cca39d40e58011265a39b2008c00f0026381400880411cd6081401880cb04bd00460328e651cea072c0098e0500d200c40719019001e39d40328e650062032c0478003002239bc0598e6b040e07fc0aa87792026083c35f8e6c841f0c7c12741ff8062032c0098e0504ca097c73641558062038c009807b1c0902ce00780651cca39d40098e0504ce02cc736831f125902ceaf7800f9cea055473680b3001e000c18d80651cca072c01880e300263814802807c81670c6c0328e65039600c407180cb0026381403488230ef208440ff80b31ce239dc1078240842300c407180131c0a01a473e9223021639a48ac8e708167019473281cb00263814034803101c6208c3bc80c7018a02cc69a849503fe39c40868e73064e0cb410895a91cd50846102838483ff004c4148e0482ab0c6c0328e651cea072c01880e300263814034932d200609947358e710107020c41187690ef2446a041c03100ca399407180131c0a023c0078e6f029e4e147d18e770efe4542032c08302ba019205dc5f10b8101960328031002638140aa803100ca041c734808303fe39e42948e810386042c73e846f0a4639fc2f980131c0a4e3c05d80e300d208445928c511216091c4114211806201940838e69021639f404181ff1cf2148c73f85f30a524e3c74080bb0a0a038c0098e0500d2146c73d81d70492093457c41ff8176205c0188065020e39a40858e7d0106141407180131c0a02cc236924d12763a0c73d92251cde0b1c3c781c3251222c205dc0310026381403280bb02ab227473640bb8ef200c4032810b1cfa020c28280e30026381405d82631cd639cc8a88e77270a39bc1f182c71cf211b4293878e817700c407180130f71019604180651cf214a474085231cfe) (ReplayFast.packedGroup 6 0x2fb4121853f09a6308a121c117180e07e45f68433184a16c42698c230486231c2fc8bb706be30847f087190e6622f443a869d0d3e20ac4b68971197a17dc2508823285e0a2c47d835b036a15947148bdc8bf3090c6108433184a134c6118117180e07e45f685b11fc21c6439988bd10ea1a7434f88c712da25c418d8cbd0bee128442b915689a707e45f68433184a1c6408b8c070b62090c2fc8c20886710cc611896f12e60d1c9e14433905610cc37a84d3127a2f2a269c117180e090c610849b09a5162e38186fb0eb6162c1a6482b83f22fb43898117180e14fc5fd8733116a22f442e887520ba392c0d58a428aaf36fc2fa4433886607e45f68713022e301c29f824318421ccc45d88bd0ee221d42fa85a909a62f2cab5855689a7045c6038243184207e45f6853f0e261ccc45e88750bea16a445d877106621a3c3ae4433886607e45f68713022e301c29f82431842126c5e587330b3e22f443a84d30bee16a43e6cb6b0b21134e08b8c0703f22fb429f824318421c4c39988b5108215945ee8faf09963f9c02688b3109212842f8851709a606fc0da90008e4b186c31194b2886710cc0fc8bed0e26045c603853f048630843928bcb09361ccc45e88752a1617d2392c1f917da1c4c08b8c070a7e1ccc45a88bd10ba21d43fe8bdd09963f9c3928bfb1c9641740d38a428e4b10cc2cf88c10de21d622abc7250ead10ce34781f917da1c4c08b8c070a7e1cc41218c210aae10cc2348c191fca22d445d884110ba1dc41988bcb0ffa2f742658fe71f5e0134ab48bcb03f22fb41218117180e3044970882b1eca2fea2abc68f03f22fb408b8c070a7e090c61082d718323f9445d877106622f2c3fe8bdd022e301c0fc8bed0aae16a42d5875b17f61c96378893c8aaf045c60381f917da1c4c8bb95988867090c360422b86e20b7c8c541f9848607e435e8729295a17742ea85db2ac61b020fcc96517ba10cc29c84d7022e301c0fc8c23063a090c61091031796126c4b78973228a30941158c1923ea16b4a178bfb0b3a465c646838323b107e608b8c0704863084219896517ba440c5e5849b09ae1c2c29c87251fbe194c5db8aef1822306438f824b131e07e43e684330a723f7c5db896517ba440c5e582431842045c6038331298225220fccc190a0a308461286bd03f21a6479f85a907d2155a4b2c433022e301c2a089649293194c6088c1911722bba219ca4308663094394896f12e650bc3ad93290baa176caba956327160dc2219c243184233f421949018d1a0d2448094808867045c60382431842156c61184331796126ca5d8c1888671c3c3a5822b022e301c39988bb11661dc47b7835925fa2d445fd84df0b3e45242c8841d0d1a30844b789730d9a125464683b7014e10ca1e8cfb1267d090e08b942f230e0f445f68c0712de25cc12185a90b6230942c1875d03a24c7a121c117285e09248c381dd07a22fb41218c070bee21cc45b933f12910f4608b942f180e195461183d10a7215045ee910309ae0c7432889b1015607bc8c349b18d0e0bdc355954487a3194460886551846045ca17868705ee301c5218c1915de3f9430d88b5117622f443d888510ea47bc10c8ea9057649941e88f1d0d1e4f945db830926950f4624a840307fe12d41e885fb1e3e06d470c49658ab6308a4a4c347184524f62cf88c09057167c34483b50d8212a4a4f479ba0ba06ac7254499849609b2115c5a9184a1c3c115424f89924ff41274243822e301c29f84988457045c11585050bbe301c612896d12e2090c610879b184614fc71a933f1fc222cc45e869d0d321a7c424887511f615945ee84cb1362566441585f491f7045c603853f267e22f443a85f5022e301c29f933f116621247f0869f0d321a7471a896d12e2126c5e591db17ba132c4d89599105714546be8821051d1e6e1218c21184a17e63298c1915de23ec60842438456045c6038c250caa19446118c1915de304429f82428aef1a3ca13431d82860eec27f422b84560c7424cc65518450c763288c1115de306408b8c07184a090c2a08bdd1486509c347942f063a4bfc78e8f85230d090e08b8c071fc23f9434788b5117a21ec43a93a516a23c748c384950bf108ae5f68c25184208ac60886531846306408b8c07166e1a644678fe10ee214e42a08bdd04860cc45e5422b984230640fcc117180e309459b869911f6186c899882b11962334467849910f621f43b891ef0c62192c367804f21fe07e440c879b053208aa08bc1170aee475461148b18dd60c8208bc117184222c42d4857718461c8c6128c190e1a2bbc47d8653182124b638b88fb8d32340459b455f8abe13f246dc3a909f515de45885a912de25cc46d8c250b9617142e885cf17da2fec38984d111f61cd445a885d0aee0654aba834f06e209ec7e248fb91b6309445885c517f6172c5f684d10e2616a4a3b8195281215da46dc117184222c42d48cfd284d23562d093ba91871a647b848b1a77e07cc57792c7176e22c446181f30b362fec61281171842235461183470ab60dcc5f68c190d7a4e8c2dc8f4491ab045c610956d2501230e0f984952285230652183590e921a345a848b98c364f92458c56b03e61854453c75d229a0dc2452cf8323bd22761cd89d9195618c2320d3f50b21045e2b584bf022e183c2d08bdd23562f2c32a8c230ca2))) (q (ReplayFast.packedGroup 6 0x9c4d582030646052c3ad85a90056012c03389cd1322413206bc0d7018e0bf485d86dd0e921bc43ac814a80ef238c101802706de3d14191814b23060d044d5802b0096255c033d33127b61ce445988490fee22ec44288b510821c4c82681df01e2019c26583570ee647b428a88d712a2010c1bb9555026211b43bc877d22a61d7c1258623060a0c849bb93e48097246c47a88f70e261ce42658f11116a22cc420884923da145c01f8f50805700ac48d855711ed00ae2fa887110e6210445b8739136e2734a00897e804f384c47f8f4511c6278410180d7018e00ac00e8e17068205fc191814b066e009c07a80770e860dc43ac865b00960bf44d1868d07890d961308d1e80ef01dc03a807300e21d246928d171a3e346469481cb059a0c7c088846d11b21da2025c0d7018e01d403882fd05161a34157898d009606fc1b28e1126c23822025c07300e2383470f8e231c0e012c0e0935e86cb01c40df831f1c2a397471c8e0b009e4d7a19bc3410406035c063807500e601c41b28e1d1c5a346c19b87490dba38c471382fc9c2f0dbc47fcf4511c627840ee81851c2e080c03a807300e2052c47f8e211c7e348c7098e370e921b7472a8ebb1c4f0c7c346898c93c3238c7a289ab00e601c4acf8e13197238f41b48e5292af0d5c4ab49ab93c226aa70bc365030a01c41ff8e5686cb01c471983ff2b3d009e7a288e301b203547c285e703ba009c00e959f028a01d4038836507fe391a1b2c74b07fe01cc0388e171c4e06fc0888e5f059a0c7c89f90cb06c93e167a288e306461d6c0a54f4591c63c7c78cc0d5004e564c0d2872900ee01cc1a687030ab214ca709c01d0052384c11b4e539e8a394a75dc0d7018e4d4a75bc6810ce525a657c8f6d06fa13ba471cf1912d2238a709c01d0052456c98b492181ae031c03a8071003a00a417e82371c6d238e47188f111c624844b4c3411f6124861ab8950921f3aec70982631d6d238e2b588e3121e07cc06b80c706e24d74490914b069d2486490875901ae0a0c65a492181aa009c37e86f106960d34152832e91c715ac47185a9121f07f47c248e39f8a07f4995928111663dbc49088e3122a0d5c4bb48e3a8ba52fc4b4835706aa243c94d88e29f8b15ac7c24fb18ad63ec27e1c56d1f6301cc03881f303213c660f98f189f1b16041a64f898b0226a27c2c027003a05149624f838b3a47027b6c46d07993d8e2b881989eb71c243458f889e8b01d4038826704c2392278ccd851e313cfe29f83d09e3325b478c4f1f864601dc039814b0ab24c0c9d340b5816a01f278cc56b097e1944a9847738a7a1dca788c9912b313b860e181e4840308047704f0180ea01c471b4eff936a186ca5c4efd89964ce2392c6210e493bd61338e489b0b16846c24b4d96ba47445a64ef389b23db2778ca2d06ae2d4a4c8c7130e2a2642774c4091ec9399e73386cc8b8317048a24edd969615045a249c18872226245fc8bf13812a0e5488a830b722aa2766c09527d939aea478e6b17e93b0e3a2860e8b13162424495409d73580c0a841d78be2075a756c47b07a53aa63d387c507453a4623584390946415c0514e8f8aba1684281419d811a067259dc69116753a2e27684e29d07306427f43a589da01341d24b178a7a150458b4e81808a06b490f4e7f88e21b2c2534e7da25e101a73dc735116a22448c5828d0cc139e622c91649cef1c449174e758166122c8c24e7380b608f20f8c1f1021939c614190c88e4f122c3934e51812e3942737c08d208139b6284882a83af11ac07a81d7211139ae60685b917cd33ae7888cea9cd318ac3168c189ccf10dc32f4e659fca45e4a494e59844608945ab405780ae0f12727cbf30a7a2f8a725c3571441390623894129c6b142c49d4e2f874e25c2715cfa51055226e04782bf2039225644d88949c532d7c80f893a9c330a0c1b14e0588c64dc422e4dbf89164b726a2c72b23110efe1df86ff236134d62b291da8ea71c5c2d68752995b126c368415d8ab205740c68cad023e46ba689c5411fa534463b081169a173c647a382611e6530960758c249a13187c9f24d05876a1d8267ec48b0855335e65e818a99ab0b0407b955504ca4c4265ec035004a051265cc01d004e01c4aca4cad82ba063472c80530289327664e87be994f14d4aa08532993b1ea44154c258872309264dc4d723bd309623587ca98470b341648f2098430d5c55e4c198282050c01c4c11a90e3f0a460c1bd118121a638b8868930f06f44c34c0781ea44125fdc71928ad2fb6388923697bb023c9904bcb83e639025dbc0db29b12d7e239932296a310dcaef455f8b42157a18ec565063909e626082788687168c1a14af988da43fa57bc68522552bbe072911c94870bdc7544a1f819e52924fcc03d1d1d27b62b590a88b5f122c2d7494b8a0e252a49bc1a7126d0cee33d833a928301d44a0496f8e6225ba4f3c6872a8927662ce919693a71ca4898445581fe11524e1c0712aed25ce079915892e3167c7ad496f8e1e4e424b6c5a32a2d25962ec9446929308e411e8207250524f607d916491f703ec05542518b1a0942463c05f1fb523060738c9c90570714811469d85224112106c1d9023a08322fcc58d1f3d134e16d866f22fd10ce0e7874d24fd0d6e1cd85412719090ea0b873883f3186ca468cab05b1045e08b8c0703f2) (q (ReplayFast.packedGroup 6 0x39061628e40a043036cab14933809224ca80fc0f32b89004e0e180128177070c05d491ba90e246a61ac68118693d060778f40a03311b48804921a90e2482804d487121140160e8883ea00748ec08b495992b2150429f8a6ea00329e46c68a889ff301841e24ff5a8da19927e9cfd32392434c9364ff187ee2f2a7f3c2ab23fd33960ba861699a333442688ce492db07cc4b644678b3e1a3423380a712413f96574854115c53b7676e8359146e150451e4fdb976215045d54fd986ae281a7e7c35728293f360f981929f97150429e8be69e3f0d5c78f8a1a9f8b0d5c5454fc386ae296a7e0c5a923193efe5d98fbd86ae29527dacc090a822f7a67dc69319f53ec60c9811b03213e162a691ba9ee70b047264f698776017c2814cd38e7a236e2b284fd0aca236c4bf4cb7996e334a2cbcc030a822f622cac1a10b2e165438193268b2f06842cb419f806a008448488d704f6067c0704c99a89a326278cc71527e133063888f1884ab09542d68cc093ff0d5c1aa89fe91a7234c5ed4f519ea227fc1aa8a009ea30d5c7a84f5394023d461ac8ac88b8f07b42e3443388fa10ca7a7c05f00713d362b291d89e8b0d645004d8583e6361278fc35528b13c663898715188938c671882b49e23391c9b24f0181f60ada766c68f25f9382e2d48e0a9d931a3489a4ebb8eb217160ec85c49d4303fc9e94e9f86ae280a729cef11ca60d645224e8395d639ce1ab8a0e9cd30db41b781e90ed1397e0bc8ec89cbb036ca344e5783b6178272ac9052ab51ade35b92da9ca70d547784e5186124812723c35506ae28a271ccbcd022e103c5fe4b1781b6032417e4b0b86ae284a06fc0cb01be131a309cb171615171e2e3861298eb150429e8c749c672e841aa8c1e94e70d040acc159066925664ac8a729c634f4c15b44bd897a12b40704ceb83e6548a669cceb19a515860b08334829f15840a74e2d819203342f24e278192536a711c35715e9388625884c301c1387e8e188ca9933544c64c4b0b961214fc5854e1d8bce07642cb4e17856a39cc15b4e15834e4dea709d2a309f9383638785ad1f69382e20489d89c134ad424892da9c0f0c24a2992ee9ab7166c30b86110b8e1d5a13cd51d04f1326e1ab8116914b135c2d088a48a97152c64d48a5a366152c45247db8d260c8a1b3c7db27490356357867b06ce0c3486386fd0df203541a64d3f85f63f3a692d1870d5e0d9c8638f991e390f4629f83d08f931ca43e4452b8e560d042954cb9996a1d62646c87910da53b261cc219254130662ed80e0970f2e1c60c8439086e3a7a60ccf4d087a3a825c3cea31ea610ec7a74b3d8ba21b043ae49e18ba21d6a4edc75b290a1d624dbc5d1136e556c47b4977a90e0d1c4bb49cd8bae1d724dbc2fb136d26ee47b8758936f1da447b95188f9b51bc3ad458b8b161f322e2d147034a0c447de40758b8a01d24d5c0fd015d007600e8e50932b00747664991803a3a0a4c6c01d1cd1231e00e88c692ff007460c4977803a4f0a295c01d0a55240600e890084ef007413b4957803a3f02175c01d05d5170600e85c092a300748124927803a26ea096c01d0259248600e8c8c9237007461c43b1803a0ec248ac01d2245242600e949a920b0074aba48ff803a265247bc01d232123d600e933291e300744ed48eb803a54a2471c01d2a9912ae00e84aa91bf00748da48d9803a520246bc01d291521c600e92a690df007459e485b803a490241fc01d22d11f4600e90be8ed300747df40e1803a03823abc01d1ee500e600e80388e7b00747b446e7910e4f92318c891110d0f462d583d08aaf186c38e951a888f1ba416c43ad8d1a43821adc39b06b61b943738b870c610cdea38919e865f0894986420385ee1a14357832f0dc61d2422382030ce10cbe378830c835716ac1978fd31fb220fc0d5885a865f06bc3e8923886471dc49cd86ce818f444c063833a855f103c95642038df20c320a5c2831a7e02ca06bc59b0d5e19ec8c980d681b3007486840d78b8a1d5a06ac2510ce1031e3158d4c80ef167c84140758eb61bc437d875d1352160c0d181a10b3616441978b6b0d0a552a039c01d0126404401c8f6900e30eb4400402baa06233200ec01d068e00aa025c56f1fbd00ae00e8fc30ab64c042d48d5b0295009e1bb83a0803b007401389268053272c3664027803a0d5c46f401d91c6009c025859d1e3e564c4d5802b06824cac2cf8323040626444828737117a21d401493dd0e6e22d442084cb23da13bc026873711661fdc00e80c7015601d4038807306ae23c418083551212092ca51832503823d4487b8e0880e706d4475404b91c63c7c19180d901aa1d6c78c85e08057238c191802b261601cc2ac8cb88057238c995814b25ea0c8c101899110de1cdc45e887506de0774014d1830bed009e471820300ea01c400e8029004e1c2c0258077064608f49858f0102960b7c2b292f50e92035c3ac86dd05160abc347802b06ae4cec39e853f123501de328804b13462482033c53f25ed012e01388e306464c2c0a5804b0aca01dc06c80d500cd01de191930b02961c2c0bb95208097238c191802701b203540a585650096019e8e392fa8097052c1a0832302ee0dc43ac82df0d1e00ac1ab891b122a26448c5402b92fe52448c58976804f00ac1a08026805701d40398335004f238c7a2807703ba) (ReplayFast.packedGroup 6 0x1a4c1ae835f005128de10a8217022e2b8c3338bda945b0ff41fc81931f62390a4b4cfc31771085e4b482171b061d824c7c357149925a610b8761146641e424ec3591681085e38a876107c60fe41fe83f5072a3c5410a8735116a21044c78217145a306c6048af1179a2f7c12585410ee63c1c79e8e491e72127488490a312d1085e3b09079042d1b4e2a0900c842f1c5439a88b30fee085c1808eb3042a263c45e887511761dc41ab8355144a239450e86d32019085e3b09079042a263c38a8735116a2104416876107560ef41ca8625146e3b7482d82171236342a51bcb4517ae2efc51b849b088528b61aa90791459263e4c7876120f2394a4c7c7150ec241e43b0898f212d360e83c8f1e9a172d241ac8a3a931f19f438482df28fa462c34791a913f64b7210ac3b91a16263c6c183b90ec21944852853923b23d1c868853f042a1d1c8df94fa842b0ee43b0863f20621c0410a4f4797622ee45d48bb5022e3d1c5d750a5a14a0ee43b0865121ae342ca278e530cce391a86bc3b90ec2194468590d6a14b0ee46858f50931f0ee44c78d0b8d16084437f86270c52342a835cc091de3199c6024d0b863a41ac871498f877219443b08d0b1ea2263c3a390d70aca13ec26494791c8e187ca274d0b9e3e51645a0498f8e120ee431f86ff0df2263c3b086511b063d4468582df0e2a1ccc45d8771214a435c1aa8ef0a1c715944c84ef19de21b4424d91ce9a17159471e8d0b02f613fa86bc1171ca6199c9b250d5a1922ba2868c35714a5432e1ab8a04a1930d5c5064d838b42268c6c185a10d0541060f690409b07394c2d0814f03e612546c18cc12add430e384918ea17f290404e8bc8a177426451e50ab8e5252b48a285d50b893f3e7e79406a153424c51a50a7822e1a449b250a5a132426e5128355147942661ac83571695424e1ac8357168542461ab8b56a11b07a40f79064a1171084059435385060d4a83ccc3500ba0cca83bc1d901c1085e1878216a0eb064c0c781d302bd20a62108345105219b42428e04945b0d5c51642179e2a085a5b4c66716d141cea3d834aa0e331cc04e8b76a0df15045b8506d8b3e441a835c097137141962c786b8a0bf0324a415059890a120c3ae505784a22daa4e6ca15160a027456d465b8ed2196c4e65055a29e23ec0c54cdb8d5e38843714c7d98fa336c2078cfe8837106c0704fe7aafa4f8a646cc8d24f539f625f8e7d228517f62fe818a95ab0dec9138b5e8d731aec35c80e0959f016c7f3433795aa2b34567833715a126fe34889be9e8f187c7a349bf881e26fa827c67b24cd41365038a7729d229327aaca0f141a281c1ad8a049e8f1a44207849b137d18c6207863094df332c53784d114e1327e5bb8b830a762e6263dc61d0c3e2caa318d2a90c6253a2333d2810cce53a2373c61d2b1a1b9a63ccc7918f5277e4ef8c9e999713342658a8098c7126c03347218e42312438e8c628e431c7c3908cca9d4b3d5475284391e8d41260ee950b0bed26ae4d593970dc52c9e3098b27163a14ec5894c798a7631e2822caa714fa14ec5464fa185ca462a7b2ca2514423d945114b3d81b6037459e4f9b89563e6a16ec4df2841097e16e825e9adb0e549434cfb986a01641994cf38c324662666c2eb0ce5192e30d864a996712444144caf8cfe3dda2dacebf0b6a3f8210ac34b042a0d3400a8b8d81b62e32652cd6d0d9d31a624885e881b318b406c4669aa7643e206cc0d90cd2025c33a49e393c632946344a758df61be41c9466d8196033436246698d7a0364336866901a233ea4f1ccb3280632ba4e7cccd19e50f5e1c483d7105126e653a82b4934f269c4dc89e30a76273a777c1cd1ddd15862b0836a99f718ac33a8fa10d89107e20f911699bf1a4467d4ccd84aa337c2d58ccc99e709546795043a92e1cd2793c41f21e9384629b81670a59383e96e882884c3383c1308e109e2b3d9c73083629d4719e44c980e51d452b4e56d8ad315a2357c56e4011802219ca33ac6730cea026406c4ef585e62e3271ecef5262638f41328f149deb3c9c77a8f06a08307d447b4f4b85823d2a81ecf031d3a0a547904f4b81de0994176c2ed20ee01ea67bcf4b1dc60c7c79a4cc3854252d2007c03f007a003a40fc0ed03cd096e349881e84a7096c1294cbb960a103c5904253998633dc2dc825284b732ec12d82528db31b64198503390f6224495b94c92a4d0b7616e875896eb28ac09a8b748eaf09ec3ab50318aca0ee431f86ff09fd266637484f2888f111c4cc500d89360cc46c793c50da23afc16281c320190cde29e83368573025c04982b89eaf187c35093e49e8f3d5c3708f4698e31a2c97f4b8589aa0b2a5bccb790a7a2e12165d17d2a4e45b416594b698df31c429f8c6e9f973f2c5e9853f17ad39961388e6492ff5264813897e91bf1a3446f845ca05706d46c75027861e09fc1a5487190e2084264dcc9b151125c61cd82ae875f1a241d789709fdf4e8c73086e29ee709947b949ef8d2648b47f7946313de1b3260cc5dd18311a8e5f4835715090f2e30f86a307961922812c357179124ce64d8aac833f0394499402d805a067a2e3c59b0b8d34fe3428d3e86b715041ad4e8181d63a0273fc0f71cfd1a76072869c817711bc05d501981ea4062354c0ed0d510d4e1a9867291e3521c478424d8d420932811c06b2a91)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x221443d850300521d1c2ce8e91072a0954097935b09320ca4112832c8653050c0a088e70b3a1d1c1948b4b169e2d042d692fd1eae1a64347944f1ca60db41b790530cea26349d1954f05f60a1c91e827719ed09567f588b510f600a43988f850bbe09547638f1b284e4dec3478657037226ac75345cd819e140c38580290b9a1b7c3a9cfeb1176221445a87ef0ea63c7c1aa822506ae4cdc3cdd5a114511d4e43d86a7169e2d0445c8f570d32513c8eb8e528dbf00a45a645cd9fd622d443d94970b3a2d3474885cd06aa1a9e9d294548b9b17341128357281e28a22e6c3951fd622f443a88b31ede22ec44288b510ba21ec5a5832914322d3c5a08947128a2d0c3a985ad25fa186ca2e824b072e0b44353864d1ca60f1c2b285cd0a7e2d1c7c2817702f60dc437084068b9b1e6c70691c919260f32281c0cf00521cc42d0814f0e16439c32b44c187ee05ec281449990f6088c1aa93a5217e3a5213cc1fd029e120c0f985a10e16521c1b8810b0dbe2c5c437834f06963bcc18788da819f00a4067827884ab2dec12a8cb7117e47ba13cc27917220cdc4ff8fe4866f3b747e794e5145509e6a4b8733116a21ec79e8b4d1f9e0e6c849937b23de299a137cab306ae305a067c0290e62033c32b41f18982021c0f840cf8052033c2e68b79169a3f3c29e839b2126298a067cf391e2a00a42e68279015e33ac3a384bf03e6406c2b594970e6622ec3ec8337019e124424686e3080e0b7c03c8498819f07cc80d856b0bd2033c0ec81db1cd20dc416f826f19ae39f2137c07902f609bc6c3937a866f0cdc4ff8f448933525c39988bb0fb209bc9bd8b61093239224abc0330349173647381f3203617342e489569f1b109c14f4f6b8ed20db27a3c7310cad2de67a38b4d1d2222d47f58b7906aa393a7a3d4971e7b1ccc45a8e9116993ce639880290b3633ac32b4b918b2e0d548378b909e2b0e54a4b8029169a50dc748c87b263618dc9bd8e4986b20d5c5a74a7381d63a42397c68f0e5d154626b8551132128ae2a086d386ae2a82014c6d3077200a41a08f4d13eb47f4977926514551b4e3698029068247f4932833502da0dba369c0290ca21b4c53989f49c7b1a645604a73868233d48fe926514e6019419a81571c7a09fc4384e3d85a651f4a3d95cd2bc2008c0a2819293eb27d40144d8f87f208426c1d42d183d05761a081f302b92d961a08248946f0d040324a2ba8a20cd24f9c5e72aa21244371492983e60d041b546d38ec20ee44f986d3125127ce3b083bd00520eac8fe8287123524a62d390c291c30d048fb46d3a3ee0d040144697a67a529a126c35516c9085e1dc8760842b23649c041e186ae295a0efce371c7a06148c340298ca200a44b482150052077ca258bde83bf00a40f08af1042e045c0ef87150e121b4c34589fb1c722ff460d84cd04960934614869722e51eae45a885d29111b4e0148e528d2f14f48938bee83c3085c01481df06ae0782277c1f32285078655e8a4506021c24729868b13f62a642668cef156d077e0148217042a1c240ef8357022e2bc460485411ca63dac34588bb110a306c6848f570d1e30a43a487590eba169c37e8f8c83bf1c540148217157a29145098735060222ec4428ab71a123d5c677868f158a132c8a28a8a8053085c01481df03c20d5c5d4811706ae1274384868b13f62ebc20793b91769078652c8a3314963c7c384868b13f6294420793b914ad077e014821503be263c5d541df83be00a410b83571762045c5d485410e7222ec3b888b5112207844f98bb483bf00a410b8a591496294c2a0849b0e7222ec3b8822d14ad00a60148357042a085c0ef87150da5077e01487150e6a0d5c45d8885042e1a5c01487150e6a22d41ab81df10ba085c10a870909de28444ff87730d16285c4fd9127141629bca4a44ef80521c5439a88b506ae077c4598f6f10820c0410b870906aa2384515868b13f62a5c26688ab0c3207cc108839509de14e429e8a8907ea449c55a86150f562b02470c0290e2a1cd445a835703be22ec442885d042a53a43b98abb224e01d4537949515291dce0f989c483bf1c5401481df06ae085410b86d38e6a22ec442904d14f1077e01487150e6a0d5c45d8885042e077c34bca0514d253a453341df80521c5439a8357060222cc3fb8eb3117a21d445d877103be238436990d483bf00a438a873506ae0c0445987f71d6622f443a88bb0ee2221410b869729d2077a34bcaa312221b4a0efcaa112161b4a014c7150e6a085c08b8a370052077c3338a41042e045c38a8735146e00a40ef8667117a21d445d877106b21a5c1ca8c0517922d3c2a093c5294e08442d48c1f0df21d6a34bc1170cce1a5c0f08bc88d2f41ac08b41e1917a21d445a88410a8240aca0241df822e22f443a88bb0ee224944948a0121aa2b841ac8541066232b46c786950d2e07840ef8ff2805328dc10b81170e2a1dcc01486671482085c08b8735116a224442e870906b22f245a7868b042227ec30c870117f252a420781951fe900a638a873511761dc445a889115c200a44f98aec8ee728dc10b81170e2a0e54014866714820e5410b81170e6a22d4448877306b20ef43848bc917d62d3c893868b1372307c4fd82710d263e045fc40298e2a1cd44598f6f11761dc4492892914021dcc1ac8ae5224e2bd48ee94bf2996) (ReplayFast.packedGroup 6 0x16d451e469596822d4c5a58b430e2a4a0424d88bb117a48ac3b8887505be0cc41b8868f2092451429f8b4681af031c36f801f01ae14064ff8225281e391a06bcf5301aa045ca3b8195073a330406b85012562196e5a58b4722ea2d2206bd2b116962d0c1ad8b44818f1cc400f80290cae031c06b45b589361e4a280c70b290e06842ce865b06da0dc40bb8185238d0e76a4389d30b824ca43b481df83de0dc208cc53d1df9035ea3b909705e60bec8a586d70eb9031e33d911101ae431c06385cf0ba20a143b48cda803f007c08c815d005233641128357281e2aea0aec357142d033e6978dcf04ce369a00fc15d003e046406781df073a13561ab8a05044a503c533439d8232007c067815d03be3fac1ce88bb0ee20d5c26a83330a024354a538a108a030d5c7f588bd10ea22ec3b888b510f60894a0f8637065a24344888aa3072a04bc8068f850a7e2a2226acc3520f233ec0128f83098a1bfc18e44c5816639d4215439d9fd622d443d802906ae3d54112940f0c6e29dc1cd8a6683bf3fac45d877100520d5c54f8a65155e077cac38cac82bb033c521827105ee007c7f588b510f604649bc8b65073a1404262835702ba29a4a0f8a0482bb3fac45a88910e1e135430e916d2172057226aca11044a503c55a44c5819e046417b937916ca3fac45d888500520d5c50783971559111e2da9186873b3fac45a887b00520e741ab8f55044a49ec31b8a69073629e21cec02906ae3d5455680291fd622ec442839794aa3d5c55543338e1e284ca088abc84ab21ec223401f83e6033c00f870b03fa053c8f0837105de0a943e8834e803f0e5c7f588b510f6046406782552196089493d801f14d909561cb83331fd622d443d8119019e0d5c00f82550ee629e4508839b044a55ca1cbc3330232033c014801f06ae2ab43b98aae86671a94067415d881e282a08cc15d0052305c5e88af5019e292419981191819052678e868f138d046614584c5022e1d4c614811923fa09c473b8c1e8233126c30e835b17c626149eb8bbd0e6a2e547bf922b116a22ec1ca8397073a086c173882d11221dc41988f4d0d2a3004207916d087e0b2c92d81b903621354183814902311d4e1ad8be3148614041388c01081e45b444988b729411316ac7937927ae0b7c17b8c29093648aa199c15d019e0ccc08b8bd10052305c0f992c727ae2e541ca839b17c64a1c747870309b625fa127c70b049d0cce4c59379186a41e4199802500a213122f3d3270bcd095655e879d14f505760ae8255019d165e37b896a86534bf45138e0c84ab3fac4598f6f11761dc445a889110f61c3c145832904aa165c08b927b0ea621bc5708953178a2f3410d87770a42532c73188e690df21ec08b92b724f6013c1ca861d11220e5c4378c091e9a25d408b889110ba38e45fe8b8525551d4e7f588b5112222ec34382f7148614044e382710d4245b45e4840f17f1165e12a83290b2e236c3878bcd26f20b7c3a948db9fd622cc7b788bb0ee24de483c8cfb05be3e0c3538cad17fa212697e868f2b051a9e9bc82df0e1e302446d918a8b6b07a4710425586523fac45e887511761dc445a889110f60a2c4248117256e49ec12a86a715c2254c5df8bc5179a086c2a085b50eee1484a6588e78b6e0b9c92d46a78f3a1a9ca538bd684ab1a1c17b89c70d420952424c5970e1e4de416f884926f20b7c7f588bb0ee21c3c353918b195a236e34c8c048d4f30241ad8bde86531a94353870b049e0ca408b486f8d26399a194cfeb116a21ec95b83950a961dcc5f7855d250e476438183288d4f1a947f588b510f6007c08b8773179a1e745ef401f986a41e4199801f004a01443534849979a1d4e8c5869917911a9e9bc84c585de07cc2b58d5b098a052a352c2f7212d165e17b937882bb033c0ae8029178e3fac45d87710b2e300c8fe8283022e529c5b28c128b2f47f414181170b2e1dcc609459785ee24a20aec02902ba2f1a0efca9f155e529c556415d82ba033c0148c0303be00a47f588bb0ee21a9c0148aeb1fd622cc7b7828b0d0e0bdc52189e70a024de47b3914f17ee3c3408b92fd081e38ec3528f251c8a3d0478241df8052057460180cf0b2e00a47f588bb0ee2077c353cc13294e32b4ac3811683bf00a457582f71486279c7b3914f03bd093e34091e082bb033c0148feb11762214387815d18261dcc08b937905be462c34c8c0e82bb2ecc57582f726f2045c7ab8c0e819f033c966928f019f1b7c067815d049e3d4411283551fd622d443d870f1efe0cb431b861906ae0c247ca812f072a28847c1820f144509e609783951d1d093e0ae80cf0dbe09e41274329841e2ff213ccfeb116a21ec3538f50849f09e418492ef16862d2c4a289471fd622f443a88b310923dbc387831b06821594a588b4720962fec2d8853f1d7e093c7ac93c50bee0c749be8b5312e602c4752415d819e1b7c014815c84ab2f241cd8bda82bb3fac45a887b1ea205741aa835704a905767f588b506522d0c5a28a1902ba0d6c84c432990f60ca20aecfeb116a21045a18b4502aa05745a34675850e0d2a2e6c2e51959111e1cd84468a07140c1aa92348a0742445184499873618da194d29d06b23f3c1cd8a3484ab4dec9c38636819f3d4401480cf29e63964a078e32819f033c38586df0ea6033c7f588b50dbe17344598f6f1176)) (q (ReplayFast.packedGroup 6 0x297a121c13f022e031c12180a700ce29249eb8be3181a1cd44cd88b51802210442e8d13035e45ac204814a8487019c10ec68d0b46165c3a4413f827e513c3158066827f029c033824f066604fc281944f06aa0d5c7e78a250a821ce412188b5072a210423289750f36344a09fc333049e029c0338117027e28645ab8b451696150439c8243116a0e54420885d08ca2d2468981af247252bc32d413f86663b74053824f0666045c28180670e7222d445d887b108221743b883592176394c7e788ed146623a48e28715072a119451d84cd1a2652249b2861b281e4e94455821d05320c1c368813f104e2d42232d4870b3e25942c58fb908ca01dc2eb80ff0dee1bc425d80e08667029c03383330956140ca43832909d112ae1aa833380ce029c08b928b0a060ca62d190830de21bdc33f834d069612ec3ad875903b2452c33784ab03ea3e6c22e937306e1093e053898b049e210c05380d52599093e08b80d50a05029e0338feb1176093c19488b510f649ec10c8457014e1a343ed888512d20d5c5788f571835029e1948feb116a21ec93d8219049e22ec033868d0fb6029c19984578d1a0bdc52189e7138e09ec052868f1e3a12b422b90e70dee461c4ca834c86670ccc52244b984f60382194c0a7022e0d5c0538329157a3fac0538a5911762214508890d15690ca6053891300ce093c3468feb11663dbc17b84b915463f2453c85410652090c54b8395096a38bc23344b9849e019c0538feb116a21042d184b91ef63c7434794270b520a7c8d58fc915ee164429c8a79072a416c54b441990164222127c24f1fd622cc7b788bb0ee222d4448887b0e1e106426a861d24f6394c34987772996477494f86cd01ee073c0fd846f0fbe496ca0f894489ab029ca274419814e093c7f588b510f61c3c1aa81170c3a49ec9588af10e1e1a4c73d424f9fd622f443a88b51082019c12784d508323f244c2835721323f3c76e89ab1a2513560338685014e3fac45a88910b3e1d2437b944f240a3c4220cc0a71fd622d443d84d4849f019c34280a70b4612e420c868f1a7e1b8c1278e05053e1d247cf86f7006e3bd226ac62f26f649ec9f9441980ce12e42d18685014e3fac45a9033289d093e25c85c724fa168c3428d3f0dc6381420c8768814f019c7f588b31ede262c26a824f0c3218cc1ab872f10921c3c60486a712c630e4053472f97fa256c39746338c32093c26a80671fd622cc7b78633109223f454c872fab02029e141841f0cfe25ac8c288d90d1e029c9d88e9a8c6718644c58feb117622145068a53154a24345504619849e019c93984b51e3a461c0f481ef05d5093e26a898b00ce3fac4598f6f130a093c729861921324bf434c8e488c3326147f588b31ede22d443d862f21364bf434c872f0c321dac319472f9fd622cc7b7898521364bf4347867f116a217419b84d1099a19c47e7840922063d941aa886e866f4bf439792aa849f13544c2898b1fd622f443a88b510821c3c033862f1f923f3c2668f51066e13c44d5937b2542093a4d5d099036a4722127cfeb11663dbc317937b281e28a41aa824e89ab1354033499b8842052a4c5c96d00cd2616685835712eb51cc68548d3948a2ff45ef8c090a821a56689869524d905567f288d3096a055226ac0770dea1bcc26a4695834e472226ac345234a1a3ca9c40678c5e019a1adc5b1150109e601a81a480cf09e403384d484f3019c00f8219281e2f220aacf1d0d1e22e2033c06706ae055400f8239003e086413c940f183d09e678c8f7f0c3a0956063811682ab019c00f821902aa1c3c1ab900282ab1c3c033801f04320d5c7f5940f1efe22d445d88b306b2186443d87711ede18dc1ca839b02aa2f6c12a8279180a4d94ad2833084f330245a98f4d230a3b345fe42558cf64bfc127cc0517f24d94ad292fc82ab007c4ba8bda80cf007c10c82550e2a503c03386951efd019e00f8219130a019c0aa824f04aa503c38a8735116a0cb4ab9812f072a3e0c7c28abb04f22adc5508a8718c62a5213ccd250471095600f8219281e295a127c01f0432093c38a8735116a0cb413c9572849f086452f926f149e1c4c127923b14b1093e1278f1e82ab007c10c8155003e086412a8a4d06b6294a0aac15504ab1c54a078735116a095453b415594be29341cd86371102449c4238155149d26164c2801e80cf1c3c00f821913163fac7bf88b50dd2187443d87ef10ba045c52c8637266e09541ca812f14f23e0c7c28e8f152e2a245518067086e4aaa4c5c01f0432503c387874b1fd63dfc45a86190dd21bac43d87ef10ba18dc1ca839b130a0d5418c812f14ee3e0c7478f85131628a454a80b308124aaa4c5ca2515222a0ca8280b2930b0864a078a4092eb093c11c49738b723c2a4a9c54b19e64af2279c39b09e5243634c88b892032b945a393a517d5239e54f83571805236e8a79165080d22de59b8507268121be5a3835914710f2e38e83ca8ea709943a9462b8e164c1a20fc62b083d01c626d80708fa3031472a407380b201ca219c2d108651e4e07a95dc8ea711b44cd46df812a240234ac61d156916d60dd85e0803f007c39880290cad031e141929b1351007e00f80c70a03290c4f3827b230e4f6441f86b520b23c72063c01f018e035e67a852a818f1b7c00f80c701ae14047a986951ca60d641728a351466) (q (ReplayFast.packedGroup 6 0xd9a51bcaf3146b0d5c50a4a318382208a517d54f1c6128ae13d82b68dbf00b407081a52ac9107e8d18c1c829725ac141958302964a6c20f86fd069e122c3ad8f8b0dbd1d4634082832b06052c94d8b6b091619b47c58e3084b7477446787710ea24ffc652825a933318d44238998944f268c32b4a1981da4372509ca5d026a31024fac357153523fe1ab8ab08ed307cc30a46b18b1a3532330c4d10cc10f3e3888efe810311ec323808125d200640039597079d19ee047910a8b8f15c42ef42878b8e2d52142d2ef23fa0a1450c867b050e19bc358876905f6265496347698dc623fc1b846b1850e109c4ff428786122ae451b91fd06122864ac781d1047219ec142949925de012c33886b113fe06843b480e106e2042441f9351142507461a08a190c4a47f4142828706125264ac792ef06da0dbc17d81d105d63dac91e82771f1a27d2511c3590141274e4e990ea943347f4142958f06822862510c3411c0d274e4e990df275e2d5250cc36d05fa07bc9634a13803e271a4ffc34113e9275658b940a93a72cb486f8b9c938f26f474b49b79fd622d4448885d081e4aac8d086e9032a53e41a743c18c4a0f041418f2711b225aa1a9c6251ce9020e345862505061d841a9808320f126ae0638cb8935319ec14182f71c2e0c3c4b5498b846a24824bac235046600e2007c00f00f925a64ac904492cb31e4639420b8e0a082c094892692c71a848c3494580de0244239901c92271e3441e878910220ddc35f83a30d9255a2486cb71161a2f62480c0930132118a47eccdd1896092c59048e98ca208e2456c35714b911962328b369053167c33f908b105114568d6870101650f2626587170b6214ec5fd84ab109e232c46688d11082213443a91ed0a2a17dc02688ad07923aa245bc68927f121261118afe90872d9c1aa8bba8fcf1e6c94a937e8fc70a8411c47df887a3e3c1474337916a22cc42e8f6f066d1f6e074889a8f3711ac21b88c88aff1e9440b851108f215fc9ac4777808601f4aaa80ed1df51dd61258a288ed72e340d2834c8e7b1cf427f46c58d123dda242c4850d891cbe1ab835a8da33cb423c8f348d9b19bc36346a78c521a9c94343d79d9619441eb95e923510d6e2d6835a8c531a2c31482330c7d1a9e37f83c30e791a867808e30875b167c1d646658e2e1f9a330c5ab0ae902c601180b08cb7187c2ba40118c4a0042319c5b10beb17d48f28b3685970814165462b8dba195a30cd0510669174e09a8b128b8f2ddc09a8a2e8b2f46045a7458b822e089408b822715b113a63509203191913568f7869913aa47ac43c887b059a3dbc4508b370d9a1b3c2db89ca884b10941d494e2899f3d8427944ad8fc64c6a255ce1f17f51276265871d2521119681c931a88af302c9ea8be088374bc427d439d8d0a33341758285083619c210ec67f234a108410e439998ea31ba185d2db061642d483d4333a84a045a191d591004d0c4e34682ad003d0c1e04b8093056d0b2e85a92610dc509ce1db84668453221c46588b6843b32cc338421b891a123c3ae415582aa3bbc7694155838a072477141498cfe179482385d2827f0824098c2070695046601b940c818310dc33240a78472007a033c067014e3b2406040a781821c2c09f8659014e0464281947721560d5409887130e2a2d6a098c119027e03041aa80a70a061c2c32c94772156187439a8b951efe22d41ca8357062622ac7a68a2109a2288a08cc98b01821c2c09f8659014e140ca3b81952156524439a8b95116a0e5442e8f4d217621bc82e8984818304fc4c581310232030430e898f0e2a42e47ec40c185161874033843502921c5418087351efe2e5445a88b30452087c1cc889111561fdc8be84cd099e3acc3b282cb0fc2209c20880c108ee09cc33041498c3a0d5c5298541043a4d0a08cc06702621a340a4898b027e086c38a81550e6a046445d8bdf06461a445ed41558e2a140410c927b10f221fc43588bb02aa1cca08cc68d0c3a1cd47bf88b511760864420885d08ae0c1c19981190d1e1d648a2875d0dfa1bc42d4834d0e9256640ca859f036a48e48f68be482331cd445a88911176521c30e83230cc2271c13882f505de0d2c4d48c1905fe04645f7433398120c8c3488c04860f1cd445d8a4506461a44520421b8d1a18747ed873911764d0c10c845717720c8c3488bb4826305244c5813f02623f3c30e8f1f0e2a0c041ab8355023228945108541295a51e42ea84cd144504c67e7813f13160c1c24e87150292187432c8f7f0e6a2e5402788b51176426476e839910f6210444888850ee204c472990a70d9a1b3c33093650942199c3ef413186b2251c4a28067086a2b241ce93651202086c12591ed03562fb40988ad505950c1e09f8a33143254345004149827e0c1c03380a7027e140c34693d70e6a22ec0a48c2929d60c8a183c0a706ae297c30e87150c5e1dd47bf4243a90e4d24378875b136e1d620a4c68d05ee12d40a4421d844a280a09fc067027e1a3489a813f04860874053830728560d5c5518a7914b2150439c88b51166210455a861b27ee568426690010f922a5a183c0670d1a029c2d183430e92557437b87150e6a0d5c45a8ac110ba1d6c03a9127069a16a454b8a6f29dd087606380a700ce08744cd824f0e2a1cd445a884106ae29fc54e8aa91a26568455d424f86ae) (ReplayFast.packedGroup 6 0x10f40eb41f785160a6c1488f030a363c82091c1231e5e032406580cd01fe3cc42f88ef7107e3a7404581011c7e01a40838f2308de07dc145829b05223c0c79084d322fe3cdc32c82c50d96390480385b721b220ea0fbc0c90196033407f8f310be23bdc41f8e9d020238fc01e8069020e3c8c2f68f3308de038c44c87890f1a40bc3be883d13f2129417187cb0b662be40ebc3f91e55048e07f8f310be23bdc0838f230192032c066883f1d3a040471f846f06f610e409189c10f121e14817880b127616ac208412381fe3cc421c80e301960a2c14d82911e063c848bf86590826209c405877d106627e417284a4802703fc7988f3508de090479681d71d3a004c77b8101020e38fc791803d00323cbc21c8ab114e60b849734019820238fc01e81071e461a7c07f8f3108de038c00c84a325ce20d471b878711320a2c1488aac8033041c79181011c7e03fc798846f019a10d421e87271e563c841c192dd085a196400c8a910fc1006614882bf070601bc13a920b03ee0064781892709ca0a5c3ed81c9039a3bb40918ed6852f40bc1e68511227a058476b4013811601bc07f8f3108de038c0e18297002640744198a91094638fc21e83fd1e550a5e14b8e3f02062aa2393c435087a1c9c1c18f2a852f1a7c07f8f3108de038c01e8a910f1220dc2518435087210f47978f2b07061c9c7908297036e027a34fc0ff1e6211bc0718f370f263c8c0818e3f0d3e3cbc21c87df09451a7e79b87931e46040c71f81071dee01bc07f8f3114ee1a7c46287df952220da34fc7931e46041c77b81c3020638fc07f8f3108de038c066869b0d3e1f7c7958a91106e219c25185bf086a15c496e4a918efa2bba53bce3f1dee022c07f8f3100261de45774793811601bc07f8f31058a1b2c73f8793106e3bdc382c77d02022a420ebc2411e5a01bc79a80ff1e6203f407d8f231dee1c14797809103ae3cdc16286cb0f25075e797837b01f63bdc07e8f2301f238fc03780ff1e623cd434781d714ee3caa0ebc46f00861e6c21b92e7106e20d40eb82671022209415f83a3191a2d4253bcf2f06f603ec77b81c301fa3c8c03780ff1e6211bc0718a771e42226c81783cd0a0e0fe47994a7780ba03ec77b80fd01f203fc7988a7715ee0a9c9c14af79c7e38dcad38f0294ef070c071903e8e0b03ec77b81c301fa3c8c03780ff1e6211bc0718a770ef21e0c3be8817107a226c38284a31cfe3c841ba84350e4e3cda53bc0fb1dee070c07e8f2300de03fc798846f01c629dc2538e7f0d923cdc9c98f2111362bdc817870495ef03ec77b80f91fd238fa382c0ff1e6203f47918e7f1e6e11bc07184a3086a4a5c25386c901f63bdc0e180f91c7e03340648daf079a14142888ed7272619b4790874b17ba203c2df85712a8210ac38280350e56057a53bc0fb1dee03e471f80ff1e62038c53b80fd15532bfc791424181fe3cc479a846f15522bdc797838916863a7407c80fd1c7e3c8c16282bf05ba3cdc79088370e4e1df4052844d09a63cac71b824096873cd45548af71e5e03fc798846f16861e243c6877d107a0b74791810315212d0e79a8aa915ee3cbc1c480c5168638fc08181011e463bdc16282bf1e6e3c84393866f086a3eac9a2934d0b3e3c0c75e91e3040e3d3a5a1caf71e5e02f407f8f3108de038c57787790f06219441e84a3086a14d42b885bd161b14147654af781fe3cc42378af7106e1df457f8f2301fa040c5488e9c95ff0b0c7944af781fe3cc407184a3086e2b62554c0ff1e623cd423780311d3a03e407e80fb1c7e3c8c55482dd1e5e0f8c3cd8f2a955338fc77b80ff1e62038c53b42dd81fe3cc407184a3086a0b7253bc069106e20cc3be8013000601f216ec53501fe3cc40718daf094e39fc3648f37252e3b2c16e866c8063022c07f8f311e6a11bc0718a771dee040471f806900622aa256cc3e31e552ac671f8069011603fc798846f01c610e42518833006300c47944a77811603fc7988f3508de2aa453b8012955303fc79880e30ef220cc251843d1e560f9488e8e3e94ef01a40438e3e8d3b3af40b8cad51e5d04260d991152af104160b88ed681ff038c07f81051d3a38fc01e810900f908ee11d8f2082170f8c796410982123bdc552877f0f82042477b80ff1d3a038c08581e39d7a06cc0f14603a1a63bb2085c6031e661dec3c38779102e29dc79b81051c7e03fc74e803d02123bdc0858f2301c6032455483e91e5a0fd4795894b1e6a2b5404f90c50d3a0a2c5584ad583523bb408e936895934f347764ab3a0764d14145829115633c0c556c4d31e412aa67978a790ef2041471f806901fe3a7404581091dee042c791847314d9180e0848ef7154a0f9c3014aa583823ca2301cf2d0efe1f043bc87a5020a38fc03481091dee03fc74e810b1e46038c55284730da23cbc30185050a3e3b5c41581511dda043c9e646038c0609448968eec954b1de40458a6c953f0ffc7994a9195de38fa53bc10b1e460b140828e3f00d203fc74e803d0116042477b80e3134a1de453b8f3508fa070c4114a778216041407f8e9d02123bdc71f803d134a1df40348f2314ee3bb40de92d908f629e61f48f2c94ef1de40858f23020a38fc03480ff1d3a022c0848ef714da11ec23b8f2d1e5e12dc9684a6da03e3ca2534c7bb01de17cc0f34a3d897a4d421b3c2e50446)))) (q (q (ReplayFast.packedGroup 6 0x2408f80071e9a4042084c0071e5603fc0cd80871c7e1ddc3bc880b00123cc40648129034a4f340844125800e3cac07f819b010e38fc3bb877910163bdc0048f31019206a41098eed1e5e04a40d2857126fd011e1f78f2c800f049471f800707f63cca003c1251c7e03e474e81031e4600240cd8ef7154a03fc79880e3019217cc02381a904263bb479780bf08d629cc1a48001000e496c7904047824a38fc07c8e9d03363bdc55280ff1e623b643e1883d0482011c1c083831e5a3cbc21c9018848303fc798819b1dee2a9476c87bd0f0e17cc0928e3f01f23a740818f2301c6450405082dd08720e0c797404781f23a7400486fd0e0603146d78047008a3c0c75e811f138504960cd8079024a0fe40c84213836609020fbc50b0d510496004800301920494184815e8337066c79580c5019a032c42d8f23019220fc74e81011c7e002437e870301fe3cc46d78aef0ef21f740fb843508723cbc1c186b1297a3bb432c82dd115e06b475e811f00c200e446382131e06482c79042dd8012031414d8f0300c623620cdc0c5019a032c42d8f23019220fc74e81011c7e002437e870301fe3cc40718daf087a066c7769125207606b4145829b1d7a3c0c08f805f118e42b41ba862f2639066e06480cb019a20fc74e80ff1e6210f4062885b1e46040471f80bf207504262b882dc817f002438086fd0e0636bc14880be8007002407f8f310a0a000c79581091c7e55543bc8783102e1e94405883d15f23cb428e85291e663b5c4158f291dda55840948ebd03363bdc272c38f0ae2163416ed37f1e5d066e2f9879b279a3cba084c0031e56141407f8f3101c6040c07c810103363c8c74e8ef71e5a022c21e851d0a523ccc76b85f300d606fc0848e411d7a3cdc02982dd0f121ea442a882b0a863bb42738d4a85bb002437e80ff1e6236bc877913903520a2c1488eed27923c820cdc0031e5603e474e804901fe3cc421e850515f2206441287870a35000e07f8f31000605c6236810a817f265c79040038a0a002438086fd0e0603fc79880cd019603146d78f2900063a7405f8ef70202216c71f8f230586048c0e381cb1dda3b5c2948f2d15de1de440b8f6d12760dd479786b1041610d43c941239c7e00f4045800901c6264c71b8209242502fe79481dd017e38fc081836a817f07040018e9d0116002407f8f3101c601a401e80bf1e6617cc4d287790efe208c3e08c2311820d24776400381fe3cc407180f901fa03ec71f8f231dee070405f8f330026000c09140bf8a3a139479640138be63b7a004c0ff1e62004c796846d02e23a740cd8f33001238fc07d8ef701fa3c8c05f89a5000606c6794812380d2070480f8a68817f03fc79881711d3a066c79980fb1dee17cc071877f0f821eb4794401395b2066c79980091c7e05c474e80fb1dee03fc79885f301fa3c8c00981230eee1dfc3c187c1107a1e6c79782dd017e207a0b8c69d1e5606c406280cd0026032c0b88ef710b63c8c0048e3f01fe3cc4577903b0ef21e0c145829b0522202c41e8f031e4240b48bf8f370cb219bc5a88f2e8d3b06c406280cd0026032c0b88ef710b63c8c0048e3f03ef07dc81d429d88d63cba0d8c0c5019a004c06581711dee216c79180091c7e03fc7988435087210f47978f2b07061ac4776829d036222ba20ccdaf0e9105c60048e3f007a066c799801301fe3cc42f989a50ef61dfc3c187870f8220f44608eed08323cac0b8843508721a7a0b8c0ff1e62038c064934d0142128c75e846b02e110660048e3f03363ccc01e89a50f0620f43bd878701fe3cc42f98013019210f4877879b269a1a72120cad51d7900260cd8f33002603fc79880e3019203e40808e9d1dee17cc0048f2b087a09040d981a91d7a3bb456a80151e5e15c4235841926fd090607c8e9d01fe3cc40048f2b087a066c79981011dee17cc07190ef0f161e343e0883d094602fc76c400980120f94796400981f23a740808ef703363ccc00980ff1e62038c1208f2b001210d421c8f2f07063d7435885711dda06a40de8835126e066475e81150fbd20d62f987b1201d002607f8f3108da040477b80f91d3a066c7998013203220dc41a902f104a1e1c9a68ebd0a3600241e688278a161f7e0b18ed68a3703e474e81011dee4d3475e80e30192028428d87db835215c4269c0151dd909060808ef701f23a7407f8f31087a406441b902f1022250c4258ed702c63af20cdc40509a63a741f68f2d002638fc0cd8241018a03340658ef710b63c8c577877b0f0e0a7444c47939e463c0c57b9061268909062698e9d01fe0904798419b9d3a38fc01e80ff1e6211b40718a9109ca1e243da87bf104e20dc0db8f2b0336128c460843508721b2e776869f9ebe3cba0cdc0ff1e6217ac82f85710a3610e4797858d1dda06a40de819a8a37038c064934d01422d7c34e41b7836e4492272c5050a3e1aa476b44d380260fb40eb812381f63bdc07e8f2301f238fc07f8f311e5a11b403780e3019a032c021807d0ef21e0c3be880b107a048c36486cb1e6e1b047948659038256fc5a88f210cde3cba091c0ff1e62205c57c850501f63bdc07e8f2308da01bc0718deb094e3cbc2f582511dda0234536401381fe3cc479a80130bda3ccc091829787da3cb2091c0c90196033407f8f311e6a17c477b883f1d3a17b479981230483) (ReplayFast.packedGroup 6 0x3cc42f981b71dae058c71f84071f5214a42b887e7039106de79881791e6606a40db8e3f041620dc80c820884173cc40bc8f33036e38fc817894304130fc479641b7828e05e40ee817d80f206420bcc29707f2059c76b81791dee3cc40be8e3f0d52144479a846d01ea15640018f2b008655541bb91530ef21dec3be87a5036e3a741048eed041a094442290cd07090826354850f0a2606fc03480f5011a045480a8763060a188c455909d0ff24ddc19041f79c562be20d4c003086a10f40cb419b86f625147728413057a1a6c32c8cb51e6d040e40d81f71f463bdc415838f1dd903ee0b08ef6817f159479980fb1e62040c0cd8f2b23b206a47968407104e02fa0d4c3f11c7e55543c1883d03521e6c0e4cecb1e5d02fe2b2819b23b23cac0818f3301f63cc427380bf1e5a0fc471f95550efe1ffc2a181a98be617b477b8f35091a3e5a05fc19b1e56159479980fb1e62139c1e38af9080e20743ff85430be602fa0cdc5651e6603ec79884e700060ecc1d483fd07c638fc7968125032f0e1474e412595de1dfc3c187c1107a065c283850b1e6a3b5c0b08ef70be6230480c8eed08721ac4797410381f615940818f2d220614147998f3109ce000c1c28e9d024a3cac1d483fd1c7e065e40d80ff1f461ffc79785430be617b477b8f350d623bb40b0882b1dad049657c8049087a0c8a081d1031e62139c00183f107c638fc79591d90086555429a83850ef63cbc5c387c5020503f6aaa843706f24c243bd40fb87ea3cac07d8f2f06f203f427380030aca3ccc1c28e9d009210ec1d0880d102a205c3c18aef1c7e0fac0b18f2d1c6a3b5a07dca9f01fa000c23f84c707ea139c29c91d90856550429a837509f63cb409285050a1603ec76b4125a1ca3a747968f2b08061b5471f8f3715de11ec3bc881721fd048e1c38e9c821326842a240fd81fa29e2081c379074103f62b28f33086a139c07e8ef707663cac40091d906ee135c2718f35095217840dd81d903b60cd47768ed7022a142c0a887a70f5e1f1442c839f00ce151207ec56501fa114c89a41018a1603fead18aee81fb3ccc795880123b2135c7cc838f02c23cd47768ed70a1238ac4a540fb82c23bdc2718e571e6902fe0ba8ef6817b0b6c79040a385ae122c859409f81d63764050408782da3b5a00cc47108de3cdc47a8f34801310f435940078872128a001c0071d3a03e471f80fd1e46000c79a80191dee03fc79880e3010e00247904087838617c42378ef917b900260038e9d01f238fc03480fd1e46000c79a80191dee070c07f8f310be211bc00487010dfa1c0c0718daf132e3bb4794808d1e75001e0018f3500323bdc0e180ff1e6217c423780e3010e128c41c87c103ca027c75e80191dee001c06481a909a5021e07f8f31087a021c795409f81fe3cc40018f3500323bdc2f8846f01c601140d981251e56021ca7f80a0810f001c07f8f31019a10d421c92dd1e5d00660018f35019a0324065883f020e3a7479180191d7a021c3da809f017e3bb40e481ad0226065a04fc0870f12032406580cd107e3a740808e3f007a001c07f8f3101c644e44e080a31e563cbc21a92dc810f032406580cd107e1c1474e40198192032c066883f1d3a040471f803d000e000c79a80090dfa1c0c07f8f31018a36bc08f838f1dda072400c80870412231c1ba823d046e18bc31d828b1e5610f489c8edb0745021e06480cb019a20fc74e808b020238fc01e81071e4603fc79880031e6a11bc0718e371e0627e4751829b0ef60b1415f87871e6e3c844e080a30e4e3cba00cc1071e46032406580cd107e3a740808e3f01fe3cc402f80611c6e3c0c79589f90536418489c40078006002438180ff1e6215c400380191dda164c3a3859f010e3a740d481ad1dee3af408081071e46027c02f80611c6e3c0c15d8f2b053610f4566409f801215c400380191dda021c74e81ad1d7a047c001822f0289021e00180090ae200641178eed000e03ec77b81a71d7a047c808401981fe3cc40018f3508de00247948349039e3c8400c8e9d01f203f407d8e3f1e463bdc5ee85f100631f0440f401980123ca41a48f2100063cd40e780ff1e6211bc07180191e46040c71f8069152256fa00cc00906923c840478f291846000c79a81cf01fe3cc407182df0522006471f81011dee17c404381e6803303fc79880031e6a11bc00487010dfa1c0c0718daf00f201a401e8679184a1f2c71b8f2f087a082c795400781fe3cc40018f3508de038c0038e9d02123bdc08081071c7e3c8c00c85ed1e6600c40b68ed7013e402c05e8eec813f00f4034808b0f6a1edc3be878b018627e4170809e817b041c79181011c7e02fc457403180063cd40e78f288033042477b8101000e3a740018f35024602f40188ab11e5a0064797412381c603fc79880031e6a11bc0038e9d02123bdc08081071e4604947958f290586048a084c1091e51049621e94ff21dd04260018f35038603fc79885f1000e3a7407181e5010f000c79a81c301fe3cc42f8808b08de038c3dd87c310ca20f42df88c509461d2c3a686c908723cdc3618f2f0cde308c018882300de3cb2003c0fd01f60daa001c19b1dee2a940038f2b010e38fc021899f000e3cac07f819b010e38fc3bb877f0f82000c77b8aa501c604243ca905e8213049474e819b1dee042477681a71d7a)) (q (ReplayFast.packedGroup 6 0x3bdc77681631c7e010c076807d0ef61dfc3e287c1004e230421a8196817f049474e80bf02063b5a05fc0bf0006049474e88450d1a001c2d1820b1e66045479583c70a1612cc798845d080e07dc7768175023a4f348a14125817e001c09284b31e6102fe1058f33022a3cac00183851d3a02fc797843b02a23b5c0b18e3f033e2bbc07f87790a0e202c0b08f3516be3bdc0ed87da82a302fc797847300060e1474e81151e5610ec024837704163ccc00385eb0a1643fc7148819103a15c43e28fa30ffe0e8c41585471dda019c0ac8014817f000c1c28e9d024a3cc41e3820b1e66001c2f580bf1dae142c0a886d10c0e3bdc0aa93ad1dd9055664e88c0817f082c79981151e56058c71f8aef0ef2205c4a58f3511e602fa0a8c20b1e66045479580070bd6142c87f881d1f461ffc41585471dda007c08e9232824b082c79981151e56001c2f5846d035203ac0a984a31c7e20dc0b1902f12863b5a08ac20b1e66001c2f58003024a39e42d1859b1d3a0f8c79681b11e5e178c2258dbf1e623cd430a86d11e6e03ac283838f02c23bb40aa8ed7033a04540a88eb910661a6c25341b18006049473c8e9d000e082c79985eb08e60dec0d88e3f02c63b5c0ba850b1dee0f34073895f103906c62398003024a39e474e820b1e66001c57780ff0f06141c41e8f35045e17fc798412584163ccc00385eb00060f8c796806f024a3cc422a8e9d011606c47978473042638fc57780e501fe1de43bf85070a161f0479a8ed70906181c0ed8ef711823bb404a80e1057a28c47944213824a08361fb8f308363082c0928f3107ee38fc22a8e9d07c63cb40308f3315de1de43bf87a50f821ffc0d884e7028a046c08e8ed71dda142c41541b184163ccc00385eb1dce150c76b85070236058479a93cd048104961f18f2d04163ccc001846d024a20dc419877d03623cbc1068e9d15de38fc0b181751dae3bdc28581bf02a108362268384824b0f8c7968125041a082c799846d00c2001c2f582371c7e03c4109822f09463a74797843515de0f143bf87c10ffe18ec00f85470a0e142c79a8ed70d620584120ceed11823bda11bc20b092a3394003420d84163ccc236800307063cbc0d88837045e38fc0ba83a71dee45941069018845f001c2f580f10426083425141b184163ccc00385eb205e1df449d850b104e3b5c71f816115de3bdc0d88e9c824b082c0018125006a0e0c0388f2f22ca3a7421c801907fa38fa092c4e71e5a000c1fe8e3f024a20dc3be8aef1d3a0ecc1c2412581e2082c799846d000e17ac10984a31d3a10d4092401995de1e0c41e877f0f821dec3c380e5000e17ac251846f08e211ac79a8f371e5e4f3404c8ab31dda3c8c46080191ded084e22a8f3100060e1400385eb01e2059a105c56b000d054e00385eb02a506ee07690f103c906de1fb8e3e82f30f9471f4167886a113414e84a28143039457780a10efe3cd43e08ee082470fcc79940fb87ee3caa05fceed000e17ac577877f0f82230407d40bb95de039489040139f96115a003c0bb000e000c00984490709004e0038013080638fa009ce9d0116001c05d847f00263cac001807900d22bbc07287790efa205c1ff83e91e663cb44a58f35017e131c36d86e10daa3c8c79b82c508f6407487f81bb0a0a142c4a889f31dae1adc0b090f8817f2bbc3bd878701ca004c7958049086a288c81d40bb817602fc0b38f328207046c80840bf8176058c71f80131e563cbc1bc800707d23cb423980bf1d3a2bbc21d80ff0ef21414283880b1e6a104424181db26d502fe02c80bf210202ee79780131e56001c0018ed707fe0fa42018f331e5a38fc285804301fe24ec74e881d10420e147d18783086a20ac4d28e291dda3bdc2b8838e80270fd4003cf3102f23ccc00385f31dee058476b8f3102f23ccc00385f31dee004c79a80bb1e56082c796850b07fa38fc081881b0ae23e8c4158eed0b1a3cbc71480ff086a048a0b8c49101c1001e05d8f2b1e62001c0b08ed702e202ec79581791e6606dc285810a836f02ec7958061017e082c79681b7038a352c776420d88723a72105c0bb15b106de0bc8f331e623e9c0a88779036e486c71f41b782ea001e05d8f2b07fa001a0a8c8170f4a0f3400b8150800f3cc477b80f500263cd405d8f2b02f23ccc71f81b11d3a2bbc05081910f06076c41e8ad51e5e11ac00341b181ea000c1c28435089a3cbc048846b094620dc3be91091e0640d40d88f22814303d401e8aef0ef61dfc3c387c10142488446084350d95004e79881791e6602ec79580131dee058476b81c9021603c40e68fa70afe41fa009c17901763cac00981dd07fa0642009c1c31e6203d423781791e6617b405d8f2b0006058c71f8031094610d48b28e9d007a004a018c1c3006220e205dc1791e663cc40db8f350bda11bc1058ef701763b5c0b18e3f02a755543c1883d0352232205dc1c301ea11bc2f68509041a02ec0d484a3106e408c79487a906ba054a106c0f5101e20e40d484a284173cc40db8f3508de05e479985ed02c23b5c284820b039a3bb41c785710b7a05d44338e3f0efa5552105c1b71e6a05e47998f3102c23b5c7368fa30efe55540e4c1751c7d06de0db8ef702ea02fc0bc8395036e3bdc0b08ed71e6238fc20395550ef21e9440584e51dda20ac2828cbd225d06de1ca81791e66) (q (ReplayFast.packedGroup 6 0x2a6228844f0831028600b8e9d000602bc00c8ebd01423cac026848900ae3bb4089808d002e3a74001828b01520094028805b085652f471f8f030ae2196403489871dee09dc15e827d1e4207ec13a87e10efa1d94aaa837714f23cc2054c0171d3a000c05540a382d238fa050c0171d3a000c6d7925f089647347604057802e3a7400180571e6a4f340108035025202a44b585f880af015c79880171d3a102404d914f089e1dbc3468418813738fc078800e80af005c74e80031b5e11fc22480570b0e02ac9cb8025239a10b202bc0170a323a7200bcf3300323af402280171dee039c0d9809b00123cd423f80571dda16342f18f2b09da23cc76b81111ffe43cc2f5843526fa09443948ca680af005c77b80191d7a06cc0048f33022606f409287a121b603ec79587bd0bc61ecc7b140179e66006475e80a31c7e039457780171dda06b42308121001204747954017814638fc79980571e5a2bbc3bf87ff0ef61f143bc88170812005c79a80191d7a163405085e31f323cac28284ed06ee43fc9cc8545074a11ec1e740578812028c00b8f351c7e006402b8eed11e6063a02bc38900323af40d680568147100c050c0191d7a06e4004409b8812005c00c8ebd1e66039c0e181b30bde00240f283f70f7e3cac817894b00b1005e71f80e5001f3ccc79780191d7a38fc01f8069001e3cc42f6846f00fa378c3bc877f102e1ffc04d80171e5613b44a58543161a3cb204dc865102e11bc2f68f2f090e122c7968f370a0e3ab432286991eda151c34d87350b760df47378fc6802f3ccc0078f310bda38fc23780191d7a00fc03e8783107a128c21a92dd0ae238fc7998f3100323af401f807d0ef2219440b85ed08de378c1f18f2d0a0e3db41e985bd0b760dfc0e78664801f38fc1fa8f3300323af401f8f2b00fa1de440b894b14f1002604d8f23002e38fc004800f00c618ec457828b052208ea04dc0171c7e0024007806300323af408281131dda02540888ed70016043c79880eb008a000c05d8aef086a10e43be8f2f0706238c35882071e6a3c8423780a11dee028c79b8f29039e19ea007c017001e026c4578e3e820b002400780191d7a011400b8e3f01762bbc45784350ef60a2c7fe813b09ce026c31d823e81370a2c04d8003027a54b481e409f82d23bda00bc3fd00133cc479590ef0f121e848928e3f00323af4022809f1e66002427580170272011c8778789102240bc3c2843d011601bc1bb8af9051e0e8c3af871d043e0c0c81b401780323af40888104801343bc3c487a101d6011400480170275027e87787890f4203ac27690db002e0022007cf3101d6006475e804502a23ccc0078f2b09da43bc0048789002e07fa007c6c91e62006475e8045001e3cbc21c846b013d003e00781511e661b2479880191d7a01140a98f350bda11bc6f1817882a7003c1c0817900af006475e804515de02ec21a85350d6215c40908eec801f054479986c91e6203ac00c8ebd008a026c796846d013e10d421c8f2f0706054c77b815508961ac42c48f5d1dda13f42b880571c7e048400740578706194402b41559e623cb42368f330d923cd42f68de3094e38fc419857f02d23b5a0a9c46d00323af4022809f08723cbc21a80eb0be6301c41c87c103ca23040e18eed0d623cd20a8c151008e1b2479880191d7a011423681531e5610f404f415387f605467988e3f224a075a0a2c0191d7a1414291815b1dad04f671f8f031e4638dca9540a180323af40d985f10141048600c8ebd035a044c3bc87b10332071c79440fb80323af40d381131e66048486d80fb1c7d049600c8ebd0f6a434a090c0191d7a06f476c8f3101da118479585e30ae2261a08ec5710bc5046e2838511020a3cca013c3e3004d045600c8ebd03b607540ec8ed71dee3bb40d3866a8207060c71f40278ad6009a05ed3d3003d014eaaa907d0f35009e00c8ebd004e3b5c0888f2b1e623ccc1f88e3f2aaa03c43bd879f1ffa0d5c09e4027804e05a400c8fcc804f00641f881928033001c10581151e56014c76b811b004e3cc40d4810302c638fc00c80bc820716840b08616804f009c53c4053804e3cb4029807387d23cc2029c0731c7e014c08e8eed004e3cb408a8f2b02a6555423887791e6e1e9489b8505105501ce013820880b30fac7964053828e009c796800700b201cc71f8053028a0fac46a4073841605f202cc1151e56082c00380031b5e016479a81d50c0e180479881a902ea38fc00c81531d3a11c442283851e6e0ac400e9011083601ca02cc0591dda082c79980070bd6142473687af1f4621643bf854309ce072457780bda0223a7202cc06b022a3cac1058f3302063cd428481cd024205d471f80591e6211bc0a94059822a082c1c791d902ea38fc2b880271e5a000c2408995028a0af400385eb00b2017c74e8f0301162bbc072877929ee1f7423e920f017a3cda090c1030416051c0138f2d000e18541f58190820702540a3806b004e3cb408a8f2b0416000c24681d9279a00540708f2f0ae20af404881031dee06440df83eb1e6211ac07a87908207045479580070bd6181c0ba8f310fce38fa05fc0431349009e08a820b1e66001c2f580bf09ce168427d8121004e3b5c2858ee710a2205c3d2857f127620ac79a8ac91e5d009e00380bf022a082c8ec84e71e5617ac001816128a2) (ReplayFast.packedGroup 6 0x3af471f803f0016009c49d400b9c7e002c76b8f2d0a0a14442858f351e66002477b860503aa006475e803f001e3cbc796837b08e60ffc79880f100fa1de43c18817101620f47728b5f08260094252403180123bdc0ea800f1e5e11ccaaa80f10ef21e0c8a9880b107a2d449bf8deb004b1a442b894d71e6d002e00c8ebd1dae003c7978f2d08e610d40058f31004a3cac21d8e9d229e38fc018850b153d00c602690ff004f20744108fa30f0602d4aa340259dae002c7988f2d004a3a740db800f1e5e0fcc0808f32804b002c22a8f30801710d40078f2f00123bdc21c84371d3a24f479540098016009479885f101ea003c797847500323af40048f2d004e3cac0268379086e014c2518e3f106e0fbc408873b1e65009e0858009804a002474e800b1e6217c407a800f1e5e000c1bd80271e560fe479985071eda40bc41b8086804f003c797837b0016009479885f101ea11d421b8053094638fc41b8045205e3db2012c00b0386003c79780191d7a0094795804d0062009c20083e71c7e3cb4076807d0efa2512013cf33001e3cbc04880251e56002c23a81c30062009c71f80191d7a13b41bc83eb09c63cb2022c11b001500c6018800b07d23cb42838a9e806302dc0188e3f00323af40128f2b009a003c797800b08ea01f43bc877f102e1ffc87f8f2d07ce3ccc2f792188063003c79780251e560de400580191d7a0fac2008f2d1d163cca012c123004a002c0e180191d7a17bc0db803f0375009600c8ebd0366115474e400b801e3cbc005847308d63cb4798802507be3caa012cf35004a003c797800b08d63cc423b8f371e66006475e80311c7e00fc4d2877b0f8a1de43ee800309da0de41d08435087610342058e9d130e024c77681d9003a04b47908f2324164f4c7814031801e3cbc00584731e5a11ac02b400b80623cdc79481c1004a3ccc79a800f1e5e024400c8ebd0006002c71f803f01da269404f877f0586308c3e08f23003a011408a81d91d3a17cc77682a31e62069c23090631e55002e0188f371e52009479a81dd0032000c050800b00a2308c04d801c80170094799800f1e5e006475e806b001601bc76b8f2d00b23cc41f28f2b09da10dc023405980de0162050cf35004a077400c80f501ce03cc7988e9d1e46024c096809b83b60632028cf2903820094799800f1e5e024400c8ebd0006407441188110f76011474e8051015610d40f385f31e620fac1fb8f2d10963caa022c1c10032078a018cf290382003c797809100323af416880311e56026c74e804501ce00240db809f80d2027a04dcf2905a207040078f2f0122006475e809b1c7e01a401f80ed013f405c4d2409b80623cac79482d1004a3ccc1f28f2d00de08340078f2f0122000c07a85f31afa20f4043c16722c900c679482d103820094799800f1e5e024400c8ebd09da009c71f803100d6002c0378ed71e5a011c21b805787d63cc2023c00f1e5e0de400c8ebd009a0e84406881310161e8c208813b0ae2069ca288eec8063003c7978091004a3ccc79481c105a2009c71f803101ea100c7984031801e3cbc04881c105a2009c71f837900323af4276804d203a20441d084350876453c74e402780d203b480b80be804b009479a400980323af40d98008804b0fb4796800f1e5e006475e83f90ad60094282851f1276026c76b402587fe3cac0078f2f07da3cb41bd84731e6203d421b84051c7e55548a987790f061df440b880b107a4dfc20986bf0ae21b2434885df1e6e1d5424885b50335005e70e85de801f003c74e80271dee006475e81b300ae0022007c0a9004e3bdc00b8f2b00323af400180571e6203d400780dd08d2121c244848b1e5a3cd40238f37038617c40f281a7229e02ac7768e3f004255548a98031034a1de4462857110ca1a642df400f80ae3cc40138ef7002e3cac00780191d7a021c01285050a3a147c7968ed708da43fc04dcfa52af1009604380271dee003c00c8ebd004a3cb429a92d10ae20fbc77689871c7d0096012914f1c7d009602b8f31002e3cac04380271dee006475e95550ef21ec401285eb04a2180a012c0571e62005c79595550efe1f04236806f010e009c77b80f50132006475e8003022a038415e809b1dda163435885e9085e00941c886b9230a02b204dc08d037a069c50c4087804e3bdc02b8f3101ea006475e8f35038617c485e8047802e3cac00787bf0efa555471f8047002e3cac3df877d2aaa38fc8178f3502362be202bc3ff001d009e00783ff001e3cc414b800f010e11b400780270136005c79580571c7e55543bc87a50efa03c4034800326b23cd4302825104ee3bb415e808d038a407204dc0191d7a044404340578306003a013c0171e56003c01387792aaa040a013c505002e3cac00788170f4a2be4796851d028a3cd200bc3f9001f026c00b8e9d001e01440508f3500ae3bb479980191d7a000c0558449089a34ec7988f2b0bda13b404f85430a9214142848731004e3b5c4b48169034e3bda04fc0191d7a044c42988511ffa1e9486d8955034e027a04dc0171d3a003c02880a11e6a3ccc00c8ebd00063cb428380ab086a11242268f311e562be4ac8884a801f028479a80171d3a3ccc2048e3f001e026c0778f311e4611241f48acf1e5a141c00c8ebd08aa007c79584ed0212252a04fc09f1dad028605080171d3a))))) (q (q (q (ReplayFast.packedGroup 6 0x14e4038830912fd06a62d58a9c834f243c130826704ca3ad20cfc22513f906761aa813c8337052c52940118c4a3adc008866d145d066693d8116832f0efc014419396162bc2041c58f010506461dc86a6830f136c212411f823e48ca0c1ccc10e4105f60288c2682f3061c2604167864e2ae20adc0c90fa1055e2b693350c2e055c308415983e6053c0fe8157880619a20aad3a10349054e30f849c82a333c462a414b86ae04f20a2c61f24f104f609c8c0b217604946048651180604ee5b280668273049432a8c08824b049408b86c92176049e0a58750824b0494093804b1815049e60281251faa39da092cae9024a302c7788bb0824b04e45d88067181604ec5f38125024e159c60641278e0e04f45e2861d21760a2c4ae89610d2625cc5fa8127180a03ec089413da61e42ea092c125178a42ec1d683470ade3e445748c05181a39ac4964125804a1e7443c886b024a2ba209dc0670ab6302a09cc653180504a6a74887d1146533a093c3950ac64762092d4e91809048e1788a2a82434b2c93b40838142020a08ecb3300122cea08dc2250c6e4a1418c4115826a0092089d31b10f6228443c8f6f0d324fbc4048b3713d21b3a087c24b0217000c084d3a306d9041634c8e9a8207132c5bb410186e20b7c13440f397fe2fc40798bce815702ac5b340ff91ee17643ad40fd8736186c98d889d10f608a207dc8b923d24c6a079d277022d03ae838809d2b11039e1ab8a9681bb1684ab840d798d2425437140c194262eea05fc34b069e0c4497140bd9e2e3c6a05dc0d101a61b1a05cc60b0c021da205bcb6115be2b2c1138afa816b3ecc5978b9f0442305a056c9d31b3502ae4248c5a814b167c34280a50842469c2c6829e814b1a1405284b526a1029625a80a48153345c68e8ce91a5d0296052859f0d0a4f1c70240a58d0a167c05480ab0b2a1a0c47782f7015a0aec15a80a504f6007425e86e2815b02ac342859f0e921a0c47785950cc609ec1538a3c815702a4342859f0b1a469a054c99b053e167c342864081470f8c249409f8d26096a049c21919190166619849b18d9014602c8bfd012625ec04f81170c4a394c0598e75230a1a3c0518c29078201444b595410a6a1bf4a1385a90b7215545f740a39ca6027c12a40518126189433e805917fa01445ef8c091f6a021c7ee409f813e302402c8bfd00a22f7c7da8739116a210468988bd10ea217452288d3035606bc614950117dd027e32c805901261c243628e39013e30a43878735116a2244a208c1a813f01445ef805917fa1334893948917de217c29e943a80b3024c04f8c090b361c2402c409f813e028c08b805117be2f342a08739116a22f4420889110ea02a45f784cb1b1a3ebc60d861f19de0bfc52281b5069617ec13880c0815302a43e48c28815301445ef854101461ce445d8885116a22445788117183648147ab83091771028e4bd8093013e00a472980a18c4a02cc119823506a210a401c409f8b3e466c049409b8b3e433a049cc1b0126304c03389b5116a224408b830901ae4814614409380a6304a043c4cd066d015e142811680a3014400f821900ae304ca078c1a80af015c02887511ca5015e0288057183626d445a88910e2230245e681170c3e49445fe8e39171e26dc32f8bef0f7230a2039cb95022d015e02b8c1300df2384033405780ae14e42d0805112f600a41dc86a71ed23fb4833890880af015c5fe805100de00a42d0870b0e9218f49d5406f9826019c609805717fa01bc6a28c2880df015c5fe84d900de186c60d406f9ada3df202bc057185201bc6098fdd00ce22d443d830912a6083c5f7406f8b421c2c02cd1d31ca5015e028926f17de13442d0870b00ae304ca7e8571231e38e4a444057803e086439c88b510f647bc60d4053850a019a028c5a50e163e4c729404d8d264d1a023c24b0005011652d869914ad00260048b32806349942b04025a55e2f5a00ccae504462d1a007c5a3003d002e56d835515e5002634c86931661000e0018ad900163ccc00c8ebd001238fc01f8003001e3cbc27680fd00e5002e1f6800280130fc4001c02500163cb40048ef7001e3cbc00c8ebd00063cc40b48e3f007e03c49144003804a002477b800b001e3cbc796837b00323af400181691c7e05b401f8f3301fe3a7449d80b908aa20743e28f2b0ffe212c2768435017a1512012c0091dee002c0e98f2d003214140128f330a0e3cd402380311e623e64aa891c71f22269c4b4852b00123bdc0e9800f00323af4001812702be481c0108eed22ce06b40558e9c80633cb40128f330016002477b81691c7e006475e803f03a614140078f2f08e603c4022807d0a761dec7fe803102be481c0878eed035e04ea018cf2d004a3ccc00580091dee011c0b48e3f00323af401f80f100fa1de43bd87871016141c79a850500623cac0018daf02ae013474e893d1cf2116a026c0091dee002c0e98f2d001e3cbc00c8ebd1d0210e47768f4916bd011e79680251e66141c79a80091dee002c0078f2f08e617ac3038f31014601160048ef7001e3cbc00c8ebd007e03c4029807d1e561e0c41e84a3086a10e449e8e9c804b002477b816d00173cb40048ef71dae002c012850b03063cca012ced7001e3cbc79680251275009e5d281a4804b006475e881d1f465584794400b9dae3cb40078f2f0032) (ReplayFast.packedGroup 6 0x177c4e78ec6828704543a086fb1f2249a427e90e1002e0ab42c88373071e3eb2051cec9022a03ec7c892690caa0ea41dd89210bbe273c0a184310145050ea9b84f91d8d028e35e83f5014504560a18653022603ec3a09269022a2204423815902720d5c1aa8a871452132c1a184f314cd05666708112822b044c670811301f61d04934813906ae2a1c265835514520d0c533839b0f3a045455a821919f641e47624139a83a044e09c811317b6050e7ef926902b104e60cb8bc90272050c7c88c1f0b621d0438686f91482195460d835909362d3c7db868f230a0cca0cbc11317b61d0437d87fc828749a45f54113a4d2044c5f5411587362184279411381f63e4460f91f723e604e207dc0fb025e050c08a8bdb022649a47ef8a41032e14ec276813d12da07cc94c8fcd229e28b49038e86832f1d0409780fb022a194c607814317b63e4460f86551836044c265819b022e0ccca1e91b7032e2f240db8b4e83374d940abc6fd12d504560a180fb1f2206bc0a1811501f6338208ac655026a050c8fb8157022603ec3a0870d156e0454533849b0b6254bc7db8ab50d1e0d54ac18a2882af050c07d9269033604542d181f302ad066e7c880fb028606bc2f5819a835f2aec09a8ca8822b0454550419b825e044c07d87410df21bec7c892690b6219540cd8135099614ec55b81970d262ad410e949c833703ec67081438caa03ec7c8812f0e821bec2af91c709fa1d1c27f90ed0df2050c60f813917f22f2460d9423022e383c73a936482871d0437d812f09fa1d1c27f91c721da157c07d86f91f220d5c55d8aa114ce2a5455b9423156a0d547078e751451044e07d926902172fac1ab8a8681f7066c07d81431f2249a432a86530216323c5848bd3192a3244112824b23d5042e32986550336050c3a0812f0e1a1bec7c892690abe43b48e384ff072a06bc08983570215044e7e28113197e06e463b41af97e62fbc5f48e6b08c9066e0cd81430e8204bc37d8fdf035e157c87684ff072a0424001824b036a19540c9814b0d3216c4a628465119e194c3b88331160106d60a18fdf0212000c1258f911c46066a0d7c19b01f6050c7ef81090006092c1ab8ae283373f7c084810b01f6050c3a0812f0e1a1bec9348fdf0006092c5038a010abe43b48e38ed5140a06e40c6c655032503ee0c6813501f6042e0a18f910216285a0c6c0fb1f22050c0bccaf50217092c7ef810a81f747dc32a814324d205e40c68ae504963f7c5f786990ca62fa430d892d0cca000c07d85a91cc213b464b418d826a05e40a187410e1a49a432a818d033613ac54581138d320d5407d89351272044a0cdc301062e40da0c6c65324d22a120bcc143099605e40c681350caa194c0c9832f155d063609c85b10a76132c0a18741025e1c347ef818d0a2e213443991710bed06360a3818d03ba479c18f81091e65065e2d8819717f505e6265812f0d3205e409c853b0b6253140cbc84f11a2051c43a91f1031905e60a187410e1a3f7c09a8133026e0c040bc810f141905e634c84cb0a7616c4a6284ab0c66213c465849b00d622ac30d87250ca6241a0a1d2691fbe06d432a8197033605e409a8a4f14b6050c0d78a52828706d432a8fdf032e05e409a8a5b24d2293c0cd81f30376194c0a141bb81fa15a4525417982f2065c7ef898e833705e40cb8fdf187604d452b4179832e3f7c0f087410df604bc7ef91c721da157c27f84e7032e19540da870d24d2066c1ca8f91025e3f0c0dc8c2d02f211943298c2e83731a6424d872f1f6d065e32a81b50e8204bc38686fb1f2249a47ef8bb517721a640cb855f21da471c09c8ba91cd647e20cbcfdf0e822ed40da865517721a649348bad0e1a2eac0cb865315be2ecc680835901fa2fec5a08ba9036f0d0c09e41b59f223f7c0d9c24f177906be2d8853b166e1a642fa88cb093621ec1e4831723dd065e7ef8a3282f316c42d58c43238e31320a1cbb3026a2952037c06f006207f40f985a10e161d240a180db06e207641898c10828714e4018806f029e07f40cb85a102f22f2c0a181af0e161d240f99095002a0dc41899476835f1c2c2d0874924ea4764229801f0c7a08e408c82a91211065e8fb803080df06bc0cb806f0a7a27c45ec406f80de00c20d7c197006207cc96380670d45065e3848197036606d40dc81af0d1606ec01883571512298c0f992c713f627145278a8119962a3c0db9280837706d40d7868b037206cc0cb87090062045c5e081f3258e27ec4e2949117ca393c39a84cd036d06e661b81b5806206cc0cb81b50a7a1c240dc8a611f9e07cc963868b138a29344fd8a7f250229c453781b6837314f41ab87091f9e2efc0f992c70d1627ec4e28bab17aa2f8c94084d1036f103c3d541b58a7a3f5a0d9d36f006106c61ab8050835b0d5c0be41978ca21cc40be81970a7a512a0cbc7310ca23f140be40318e6200c4009835712b100c60188067035a14fc47381ad0a7e04f4018819b06021c4c29c819704321cd445a87ef063204bc8e383b9026106b601881ad193606c41ab8beb175a2b94328866700a106c65278a87141219443338a8a835f21bc1aa8e4a82634b9427f870309ba52644ba81310ed506b6018806717d20d5c976407184422df2018c5390062471c4ff4031868247f40188fbb0c3100c6038801f068247f4150803080e3)) (q (ReplayFast.packedGroup 6 0x22d4047819d1c32045a0cec3571c322442047c891011e524c4854187830e0d641aa88ec830f061c4a34057916a015c448917d050a105a02bc8b5033e015c45a81a90e1221740d7828506aa25340da89dd13f606720dac28510ba20b40468091011610fc8d0899d233a275a0d7c6c906120a144fb92db0e5612ec65a419f9122067c8ca868f25b626241ab89228353224414289e5033e46549d489ea833f0344048808f28890676046809113ae45ac2be8579136627242d488a483371a0421385af1f160ada06cc0d9016506362b68006830f0d5c47240d181a2055e2b7800681a324741ab89808063019c0188359051618bc1aa8a491fd622d443d828526f60662018c19d06b2019c1aa80310d5a0d041858a3880631cc40338355006205f496d868f11761dc4a6780d1281e2bb2068c06725b61a3c1aa8731006205f445d877105321b3a018c06706aa4b6c34784f5022e18740188739268622d44488292806313d401883410615026604b809901a2034c69c41418e5252b42ea85dd0bb6521c810890503be306208ed00904f20d3a07cc46b094d0326150900880731534881819b0a9646fc7c28f4d0e8e055c0c38039060e0324813855081931d1c1ec80f902320aec87280c911b500e617b854d000e00e41ec819b290e195c314855080730474881854d03363e147a68157030e050426b854b063a0634a2886e124a6034c2418e1114ea00e20c6c4d72206066c08e854d1e9a152c297853309061ca422085e4823b135c881854d03363e147a68157030e101c0b1811d0a65061ea66853529a2101c0b193a682af135c0cd8f4d1f0a0c74881818702ae194411e8cfa830f00dc0c64157833e066c7a6854d2206135c0ab818d1321055e0cd8f8509ae15341ec818702c6055c29941878336152c2a6910307b23e144c68187237e101c87292531ce1067e04a80990a290636340862d050206320cdc54d000e440c0cd83a90772135c18e948711ae2364490945112fe41544f3865683370ea41dc84d7063a111480441978d0e0bdc4b14039842a00e209fd499027e00e20c6c67319fa19da0bcc04107c103e631384e08197156498240c981f2169c2a68406818b032406580c505f6388482741718e521d6c8a286bb183105666ac8748828707540b841398a0a2a0c2d881a882373d9c9d182b4800f0d1c003411585b21ba427940fba04a299a05ecf67273e0d2a051c22507360c643f887f310fe2662038cb1706e10066038801917d101c61128070800f19540038fdf01f6028c3298bb28147001c7ef80fb15be02f400380fb1f223f7c5de80a324d22eb408a892c81f7028c0038f9102f2001c05e80a324d23f7c07d80a3022a2cdc46787710d324a9208ac0070b6247dc09240fb821e2b9205ec00701463f7c08d8bb8800f028c7ef80bd0caa046c8fb8007017a3f7c32a8c3f24d2311c7c88c6d01f647cc62940078caa045405e87410dfa1bec7c892691fbe477c27f91d904a6177c3298109000e05d41b7411d8dfa29d44bf40078326001c11c811912fd045632a8115017a028c7ef811b821e064a08ac115017a3f7c3298c58822b02f47ef81150caa093405e81151fbe19547c88c6d01461d0437e8193044a25ac2748c66822b03ec1ca80a32636220c3fa9337044a063405ec653017a04540518fdf06ae280c0cf8a54817b194c05e8115072a028c3a0870d24d23f7c0878e830602186c98d84651ff621e4435934106ae14345044115817a0e5436480a301f61d0437e8f9124d23f7c08a8653021e2c7c597931b110221ec4188847114247dc59491ed162a0ecc5838a170936110c1988add12d6047208acf911fbe093a05ecf911fbe02f41278653017a04547ef8fbc822b02f40518fdf033e3a7a089c36d05420d2a05ec7410df602f405180fb0e1a3e449348fdf021e044c95d91d906ae285c0dc8a0482270d5c50b8a0923e6281a05ec0a30e823e449348fdf0ca6043c86486fb23be057473983011fb20d5c50484cb01fa155c502834326f5028e329811306aa028c3a08115164a3e4459a8ad724d22c6c32a81930b623f7c57e86fd12d62cc463d92031fed028e08a81130e821c3437e8f9124d23f7c0518c4518ca315c6288b630b6208944b58c5f29e2092463040a3822a044c07d87410dfa04e411293370fe221fc93d80a3172625ac67640a3822604e411280fb266e1fc443f927b0e821bf47c880a3174225ac68340a3822604e411280fb065a232c99b87f3108e1fc443f927b028647b405181150e822fec0ac823916e6046c05e41598226089493d80fb065a22843a0824906da0b7c0ab8ca31a063b246568c8082871d0437e926916fe25ac664411ba3b23e72051c0a3022603ec7ef8653072a0d545cd8b6315ae0c0408d40a3822a3e449348fdf02120ff40518653028632f47fc83ad20a6177c4e78e432742001c5928b0f16362bf429d82008287194c05183fd24d23f7c0a190c120e9050e08a80fb1f2249a41d681588147045407d8f9124d2028c0cb89a281471d0476486f91f22028c0a195370d02167432a8e0e828719541ca81151f2249a47ef8143164a2cd40c98b1b15fa2cc459585b10a49050e1dd8f9101461d04764946707fa3f7c084811501f61bec934819709fa005c2c889cf0286001e0038f1b04c6396a0a1c1430479065e2ce84f902b3) (q (ReplayFast.packedGroup 6 0x8de0338b4c83532784482419d8bb206842c140ff8352521c2958067169a1f240d49487033a1d6c2ec85d70eb224141b881ef01fe07220d4c7c90e1208dc0d486510e9206743ac875b19721604a8f41a98ca206a40638e528353163c384852b198206a211bc6890c7200a209cc13915060d6c547423386ae39aa117c3491f1108ae107904284532eec1258af284470be4acd40bb8b1e02ea110c96906ae004a04dc2db135a1b32041c7090136020a10fc6d30279077e07b846f03bd08764488e5082a72e0c0a98ba2842b187c3ea42138d6e3824070420f841e1cd438985270e222faa107c3550e72149c03787350e221c4cac78b7e80af015c887420d80ae4282105c05709a9082602b89ee840f015c806420180ae10ca0ffc05729ed07f602b8e1a83f7015c4c941f780ae272a0a6c0570299079e02b936683cb015c84341e380ae1e62061c0570185078602b882283bf015c3cb41d780ae1f920e9c0571fe5069e0d38ddc81470e6c11280a30dd61bb431a8cab09e5046e9ce811a8393055c32b418f84961cfc00140e7858e039c0c781bf12ee338a038c9db00e106fe16380e7031e19544fa8bfe83734f641b8418f8372063a0dec4bf0aa6172c3b441b98ca2521c2958067037e2fda0c7cbfd06ae2a62073c2c7130a06f40dc86c9290e049c29580e706ae282c52886671529062e32b818b031d071637e834b176e1b043ae932729a906fe1ab8a92837b0b1c0dc815713e906ee13886a0820307cc08041b982ae2b9c5ff895b130a14ac5d78bf90cce09520dbc563000d06d60da8295053637020dacd97052236620d3c01b1ab104b616d866f24b9032639480610349021636480c90eaa0212064c6fd069609ec394896b0e46002c030875d0d82416410d80c906e204b40c081850315032639183691986195c8a1818e810b1c8c39480610dfa1d7404281a705ea06d41a6914b019106d612b834a834f1ca4030872300161d741b88181030a07cc0f48f9929aa086c096818b8cae18ec203412d8e461ca41b881f300c203260c78656810b0bbc84b8e5c80ef22dc32b40638e4650c2030c0af00ee049c37c8723015e01dc0968747034e086c37d85d70eba122c0058061030a0dc403183930cae18fc11a80c880c70fe4030c72b0df6069c2eb875d0916166490386f104364164096859d00ee002c7e8806300c20ff437c86fb0726021449040618316352c030840680c706041b484070e8e24f415d80630c7625220d3c12d0e8e1bc403b8fd1015e521c0d383710d4207bc0f484b8834f0bbc17a86c101c217643ae419d80ee04b405781a7033906a60948108834f1bc47e8801f0df21bf437d834d12d60d2c4c585870b0209ec3ae86c10436067e31d8392833b02bc0cf412d80ee02bc3918a2680ef02bc72980eb00ee01bc03b86fd1e220d2c732944e80ef1bc403b801f025a08e2084c1090eb904b6378867d0e921c3437e834d0b0e46a4094c68f211a08aa084c67d2b0a46a2081cba7287e040c5dd812916a9040e30f835517322e0c5b386d904960c045b7909d1a6a040a083c691287d03ae39189c6815f02bc8c38723138e1bc483680af230e23a400f40af8dfa02bc1a640bd8ba62bca057c72b0e46002c0f781e9290e23dc3ae8177030a471c1b4818100ea1bc42c08683220e4be411c80af003e107c4e980bd033a069c060824b050e3c1c74980eb12d1002e0238651008e002c1b7836d020e1bf408482fd05a60d2a084c6fd02261be410883bd07562482023c00b0e560424001836f06da041c39186f1008e04b43a4859f035209240cf41a9815e08e400f841f13a6092c4e68e94825b0db4391862a808f1cac39180470e5604b2005c36f03e6002a096c0671f7d011e4568bba802b339c591824b189d002e02382490e561c8c0848003001600541b7836d0de20c4c3a486570b521d74a4381e9120a122c10d812d031e08cc155812b8df618ec0d4404780160db42d4875d05ae0dbc083948705fa1ad47344015883e23f40a885ab008d002e1b7836d0e460054095800b0e561c8c084800302560dbc0ee836d002a06d40db824b108504ae1b781dd06da1cac00a81b51e7e0dbc0ee836d0e56042400a81b5036e06e4001824b025506e6395836f03ba0db400a81b51e7e04f41b7836d0e5600540ee81b51e7e54420dbc723083e06dc85d83d117f106de391841f27d60f445c541b5821206d45bf835517d506d600181b515a20d5457241b584962d6c1aa8bac808f31240238b1c835f22dc01441a994ea117c87185a6831f1be44d1868b0c7e0ee445b85a6802b092439586f90dfa0d34089834b27b2481c00a82a5033e18fc1fe8d8f031d067e3918656833b2c9c4e68e98830f120c83b40d1a90e1b7a05cc4bf01724be204ecac3157e1a4c5634091873620bca54408faa4e382c3a7408d9eae531c4434089979e291c04e8b5480af034402b873501a21c444854057916a015c0448891033a45f40688053082d022e9d0838b2ab10226328891712f1015e45a80d100ae019c0c3808f011206a44d180c710ba20b4048808b011a275c03a859f033d0236046809122d615ec26889b3007227220d4c0c713c90226068806701120676483835712cd02260ce80d100ce061c14588b5011e2534044419f93ba10fc4ce40898d92022435e801185060f04008419d830e) (ReplayFast.packedGroup 6 0x69a081c3690e121bdc0818d9b022608e2081c1f306d200543a286f10dee1d0c07f8ddd07f20fb41ff8e5f02da37546eb8ddb02b235bc19c837701e204440a693a3000503fe38487070e16004c593888d044a326466340ab8e121c1c11c89d3015a34746c0817f02e602aa076c82103c503ae6c88dbb1bd2369c076947e81971bd406540ad8e121c1c11c80ac81cf1c2438588bf121a039c689926d1c2a4722073c709171100563848707002a195a062c7090fc502e671e8abc802b005428286f10dea10141f8853302c605bc0d3409f8f0620f44624057859e070402b40158e120bdc11c80b92a2a0bec2e082f3013e0b7c3a287070ab233ac36b8015083e274c6ca894f1b56369c0a886470be617b46d08d811b520f6c42d40158dae1b843a28ceb0e120bdc11c951505f60bcc16f870b00ce029c05b80e701d6005406288be802b1c246ca8d810be60052075c7450de61d0c0f48e05073a09dc14f40e78e1208e43858db9129e0054062c541121902de38482391bfa369c6dd8d2f1c0603c423880b704c602d402082cf03f60d7c6f440b9813e1bdc9a5409f85aa09740b3809e815735a41228d52813f1bdc8d740998236063a048c0990021022638b8693013e34049214071a9961a4c4e28f8105be06ea031c69311265492028c309097626aa019c02100661bf44b580ea808f0144019c7230042018c32b80710e461cac010841f00c6011c01980750e522db43a5896d01ce022462d8cc718fa53d442f9488811300cc04487230e56008403a806312da01c43948b6d018a0244055955d186203042674091811225b43918021083e011c9fb832f10f2274c59c8eeb1609022637882f701720dc2038c7230e56008420f8063006601d406286fd177630545ff811700e205f425f896d01fe022478e82f70d1e1b9c5794089979e103c0449439012103fe25f8747115101c6391872b0042045c0318c15083e00cc03a8bff17761a44038834316aa0d9c579407180aa0abc5e7406380e21c8c328806302f901c6038936f006501c639180710193506c08b40718e4600cc03a872916da107c395870d00e22eec5ff8bcf0c622bca038c61f00ea01c445640c580421c8c755405180661bc4657403380a200ca057c00b06e1011e30d861f19fd00ce023872300662f84057817d01d60314343872315e61cac20f872917e22eec30d889d179e12d410182f71e3a045c34786e6818b194460a40af8e461cac20f803304522bcc5f0872917e22eec09e80470df202145aa82e5015e2f3c062885f11461b3c34781070cfe0d143388ee917fd031657982e5083e21dc3eb887d274a09a4a748c150432341408b40af85ca07e42e68c151142228c42087d710fa3ebc13494e9072a08646884071860222244558893110e4aa4a748cba80671c8c4de808500661c8c0388651196101c6391841f008e1cac394870d00e231ac6678301099602bc686861f0dde211c9e884f0815f1c8c093945e80e31944019c0330e4623fa019c0af00e21c8c20f8729006502be391872b115901c63918a34808f1ca4391822080670cbc0308b6c804f0e644b2400b92ee009c01093d9290e07cc0f7852b00161f2420f818300661d6c3ac868f003a23dc1a7834b146e195c11789a3020500ce00587c900c1002ea4381ef03e64f644bb8027008e1bf4394834b069a2edc0d280e10066086c82c82890372002c0c281810315011ea43875b0eb240840a1402780e225dc0138657222203142e08047061901c64bb802706d2195c888830d018a170482790c7015e3e62013c1ef004e4f64832402783e61c24084865123520d8c5db827716d5008601080271346014400782350ca203fc03880c906e22cf417a8257023903260f9805080e3031c0104051804e00844d1865101fe521c093805100e21bf437c81c506960d3482c821b04fe415c06482a7025503263988077005101c602880270042194407f875b1cba26aa028c1410043014401380210e1203fc3ad8ebb28ed0146013858f00a2008438480ff0eb61d642e2834d069e1c0c096807102e23414834863b096e117a038c051004e163c1948651004203fc03887cc80a3009c014805100421d643ad94870e1203fc2e2834d28ee3eb438183110cfa1d242d383b11fda438a028c0210eb208f43ad9487004e1c2429580ff224e174481085c501c20d34a3b8fad03ea1c0c188867d111e2f0c0af85fd0e91008601386fd0ca20144014834d0252275401080c88253419c1a54051804e4dbc11f8027035e1944394870d0dfa03fc3a5834d20ae06548d480e722ea04a40288355170108fe01381af0ca21ca438686fd027a0d3482b91a906aa04a45cb41af8df2009c0d780ff0dfa0d2c5db917e847b51ac3ad41b991ee3c720aad3a1003d0346159927106260ae2013c0d101fe0554a3b80a70372009c0d28033051225b45db41b981a20554a3b81d9256a08da0aac0d100a62d32068c141018e03fc120801f01a206e411e86fd069605541a641b9a90e0bdc78e918703721ad4820823e81a3416412182f7098606e40684243a0b2031ca43823d0dfa07141a58b3d0ead090606380ff048212cc25a84a9038a08f2120c0ff1e8e0bdc78e8501230e090c0dc86b5047f3e5c3e693a10192160a0aaccc30372055211ed021197106c60d88aae847723c41b881b91229)))) (q (q (ReplayFast.packedGroup 6 0xfb45ac87430dc6009438487070e1657a48dc8ecb02320054078807b0f0620f40138b2700062d6400a80f100f61e0c41e87670d9217ac01a808101f237ba040c00316b203c403d8783107a1d9c364806b1bd636e46d282991ee500d66ba8db726ae3792013c7670d9237c46fe8deb1bf5009600c876700061c24383870b0e86076c29483e90dc60fb4af491b9023200d4078815f06360094593810901d50096084811c803300641ff80190ece12d425f802500061c2437887070e161bd404f852d0eb6028c088802702060fd459380ff022602046e38dc51b92374c1cd85070e9a3252040c06901de09940408db51b6636c416180e48103000c93280811e12367c6ce80e51b41044e0018dd11b5209946de92650101040e3b386d50031028e00c87670daa380404f8df508f237a40e780031b9e0b0c01280ef00d200643b386c91c0608040518647008636ec0fd92650102033a051c3f51be1027e1f48018807f03bc176402580321bc437a8d31007e346404f8d2f0a62142400d8d170ece1c24383870b097e12d40888013004e348c0bb8d1b0bde009466280a30c25027e698803f1a32073400c83e707e634a4693851108f243fc40e8fa32a8e379c68b403f9a4634c400c87450e1605cc0b581651a5e346c3088d170bde006c012850709da34a41ef8d268033006401f876700061d0c37186c90e8a1bd4081806916b2027c6bb8d7b1af211bc1f683f91ae635c4aaa87790f06205c41e8af9118a129c6f586bf1ace16ac2d885b31aea10f40df81e1091634dc2c982bd2009027e08187670d92044c1fc817302da37546ef8ddb1b12027caaa41138006040c5ac8767007e1b246fe8ddd1c0211bc0b581651b26358c253907d2429040e00c803f1a3245bc697406b8ece1b240018dcd1a4207ac6e54019828e1bc437a928d0ece000c3a186e3003242dc03581030e0e4f9c5f841038e121a8c0a386f10dee0cfc033406b80061d9c3a186e30e12006408c95e904720a2c85b803f0d1e1b24383870b00d637fc6988dd11bee36f4160846d04ca1d4c3f681030c86044c44e8b1282071c2438580210e261ccc45a887b284e2c543e98b2e80d701ac0e685110ece1b240018df31b9234a46da810308de0b0413281d6803300fc3b380030e861b8c34787090e0e006409480f124ca46e415a812b13a6008405a8fe10a2237241338d28825736a42888da08253000c3a186e30d1e1b243a287070e16044c0948b1315e6107c38e861b113a2c14095904f167240cc443864b0c920f2c2888dff1ba236a416082270fd904ae38380030e121d0c3718745167e04ac7008da907f2274c866809b056904ae38385b9014a2c82094c0030e861b8c34781130e1600844b78733117622140948b0f162a186c7f085110c9104a6089801f09de000c010896f0e6622d442087430dc61a3c3a2870700622b4c7d782b5072a026c86641138e123a0a00cc01915ca0d5c504401980061d9c035803f0e861b8c078926523720ad406783f9003234746d28da91b32365c6d08d9f16b20734237889b205e2be200cc7090031033e00180ce807f14e437886f5007e051c298870b0e8a183c0894103800604a201fc003020600fc094cb5901ee3482081c7450a72183c3b380030e861b8c3848d771bfe040c6b0801b0a0a141c6f9848f07ba33a408c8da4820705946ed403f8a7200fc69881031a3204ac0948d168257006c27685071a4e0f8c6944129800605940b08372807f1d9c01f85ed025220dc41c877d0f82555490a812b025a05340bb81651acd05366a8816b1a9d04b60e1881e82571d1438587431ade05646ea8161145900fe6bd8ddf00063744364874302ca0d046b28fef007e3d2c6de41298bda11bc3b386c9094d04763a290ae820734bc696870b1a623b0c2f6802481e303c40818d1d04ca3652081c26706c903c60018d211b32098c6d6408180061c243a18205010103b600181b51a8634f41468d4081cf099c0c440e5839e11e4076894a818b006c6ab40ab8156374a05bcd271a5234748148d1e8157000c6e38dc91b3240a46d6404f800603bc0728d42802b0054693804f1a39020670b823880af000c1b84015808601046cf400382064b1c0018f670cc5000e06281030e8a1c240e482f70dae33ac11c80b707da00541a08002802b040c06287450e12072467580b707da0bdc11c86d7002a000e69180031bae37846cd82630101005600a87070306040c06287450e12072467580b707da14e417b82390dae0b7c37881730eb2389405580670e66007c45a88bd086a210442e887500ae02d405280e680af1b244a78d1d1b2a36046ce8dab01e2015a055c70904721c1c4e980ab1b2a367418f8d68816f1c240e482f704721b8436b801505be1bc4383870b023a1d6405b80ff0222253c6ca8d8100ce17cc0a840c5802a1d143848403080a22a40e482f704720474094870903920bdc11c86d70e8a100c454840507e2040c00a86f10e0e05bc0bd80c50eb2421405a80ff13a6215c6c841298e121c2c0568ddd00ce326208ec3411bba03fc6cd41138e0e0882062c103002a1bdc0b78403080a05ec08980ff210a03141a541139af236446fe8dbb1bd237d46b1831f01ea0b34236820c822332644ef41098de21bdc847410386d2041c0818d22820f05a41f8840502ea35bc6eb8ddd0a16) (q (ReplayFast.packedGroup 6 0x2a545288a0b068e043a00bc005130a00840338a930d16194400b8091152d005e4c2800500ce2a4c3288a9900420b1c528871511f20a2ca658693284e3dc439a81cf06ba22ec3b893b703ee274454a4005850a012c54b8a9b004200141634015802a28ec549802100a60b1c54b870f0c3a42e450540158006261410788b5112221ec398835717ee008402991fd058e045c0cc8271043253b4290801f0d1e05f478e934f13cd001610788b511220c249028bf906ae2a52001c003000a060402b4003800a000c0838372800b1bdc1a680190ece000c3788743012a076400a858d000a094406b84bf209e4fa44dd40058032005400286f10dea15644798532802b00640ec8017000a16a43b380030e86198c0178035003603c400a80270dc62d64203868f003a01ec3c1883d00d60a2c01d8049021a00f428283d5004a368201ec019092249540108185015900ee01780270ece198c01a8017003603c400a800316b201ec3c1883d00d60a2c00c81d90e861b8c00e82db0e8a11740028407007a14144f6803b209e389a01ec709002e03c4383855902162c745729429163100ee0588288804f1d9c01a801b002a005c078802f0032076404a80050d92000c37884c3097e12d40c386d5057a1d64aa88505004e4e5c1458e4d0155009e00b80f1000a1d9c3648003009e01241ea8dc91b42010c6a3401b8ece198c01a802f0032076400b86c900061c24378906904721aac145803b00be00f425f86d507fe1d64aa88505004e3dcc6dd801b1aa900f6834800500321d9c00187430dc6101c248801d021a00f4827855924a900f600c876700061d0c3718491006f002c85840358cc60fd43a287090e161d0c01b801701e20e5433182710ece0064001874307ea1b8c3478491007a00d401090b0807b1d9c001874307ea1b8c347802f002e03c400280190b521b2401e8dc91b6a368416080411c9a0a2c012403d80061d9c1fa904f0cb200640ec86630e861b8c00e82db092200bc5ac83f90e8a1bcc01e883f007e185c0528148807b005c0788019009200f41bd805c807b00f40208d3c80bb11cc03d83d50ef21414405951d0ae21052024c01701e21d9c36480031b9636dc6d18d4905820104021c29b1c9900fe001876707ea413c32c801903b2198c3a186e3003a0fe400b80f1005e1d14384870b00ba23ec1e2861706ea389c71685050ae200fc6fc81791b4500fe2399257127500be331801903b2025400287670d921d1438486f30e161d0c6948d2b08e60dec01786590ce20bac07184c31a5a3ac421a8439086e3454693805d20d223ec1fc83c50c2e32f4054402f802e09c43b3801900061d14384870b0e8600bc1ca83f50dc61a3c24890b1004200d40788037823241a4231909e806b1c243838b3927c62cb2017c7670e0e001400b8d2b00321d143a18d27005e03c405b8d3309221b54858845d1a5a008421b8b04805f1d9c0028d2900063484384870720d208e468a86ab051603a402491550876017c3c489131a2e2044696884b07fe34ba013c003018a373a00bc70b0ece009c25f84b500061c2437986f10e0e1d0c00b8035004200bc12f8f67083e008c102833b056a472c0768b6716ee2dbc5ce8b55193e0c041cd8152805f00d400b8767004e130c378825f005e170201ac767004e130c00c8483000a1bc437b86f5006a156429981db12820d2a01ac767097e006424186f70bcd005e3b38027097e130c00c86f30de21d0c01a83ff24ca19cc01b8a1f007e036c3ac8016807f084caa84037800a032a00bc767004e12d425f84c30032120c00287450de21bd412c92c1006e076c7468533002d00d601386d50ecd009e00280190b521d9c36480030e121c2c3a186e3216e1a3c85a8fef24ca0ad40118037004a34746d28d991b423c4c6cb8d9b00d211b415f832b1ad236740e5889b03ca1df421a83c5135d0096384870713a6008401a400580060dc400c81d5000a0fb469783e90ece000c3a286f10e860db4a8a88a902ee07bc68b89bb003614144f9400587d200643b386c900061d0c3718b5907da0f8c01383d9000a37c46e78dfd008600946d380cf01ce07ac3c08dfb0fd6027c03f8f9f1b861f2404d40258006373c3b386c90e121d0c11c82cb05163dcc6dd4005804e14141f187090e16006c0028043002a35749d09232800b009c282801b00061d9c1f18b590e861c24385807d0ef21e94002823927420b2c145808124661d9c36480031aae358466a8d54800b001401383d90ece000c3a186e30d1e00642d487090e0e009404f8f9f0f92026c01f409f8ece000c3a186e30d1e00642d487090e0e1abc337803f856a274c01ad4270169009600280270a0a006c01280191aa635a441593ad1afd0016013850507c6009401f800316b200d441b877d00fa1d9c0028014807f000c3b387430dc64994787403580061d9c5ac86c90e1200d411c828b000a020401f87670d92000c6e68deb1b9502063b386c900060202002c7430e8a117400d80030e1200ec00280430d56371c6f78db31bda35c46ae838708d60b040f38d8a80d71d9c364800300d602066e38f731b6501ae0018b590ece1b24035803f9ee636dc6f58db8806b000c5ac8015006a0204078807b0ef2404c6ba8da31b6e57ec6f240358006005407887670d92371c6d982c1007d009e001876707c6) (ReplayFast.packedGroup 6 0x51247ba406786ae2b04a618aba80a7083c45a8891190a32246418fd5292501363968a20808700d4010850280831a447d0403583e600d40008651289e271472940359fd622cc3fb8f6f116a1fbc38780010ca20084004868b26de000c014800504320e3401a84cd0082045c1ab81f3258e296499b8301026604dc3b68ab50172092c310862322f607f2020c0010ca23fac45d888500421cc43b981f3258e00f201acfeb116a22443988fd7006a0d5c0be8071177d00d67f588b5112229ec0388a60804b4dbc000400da4a20006000800f169900060008021001e09ba000c001001e24ca000c00f0e6200340268773000100363528001801e239c000800d16ca3fac4598f6f004a029425a80051d9a3c72012d2730d0e007c012868f1e3a3a840918446804b003c6af9187006a0d5c5f4400d9fd622ec4428009001e0e5c5b280019fd622cc7b788bb0ee21c3c145800f0012010c020831b00a6398ca3194cb276e47742db82e705c60004481802480033fac45d87d9001e0d5c1b08803100a1f1c061806d00d20004006823104d5014e00781b0809b06b455740419fd622cc7b787310082001497e8693009901063988041009b05f4007943480833fac45d8771276e010424a868d0b3e38bc48082731241010e00788e68083003c03d804c8023163c328802100210026004802100a62bd200ecc7100090026020801d1ea20a2c0218067010619447f58193117622cc3b88f6f00e60024198808b276e17b4104892f009624c2045cb1100962c0a004cf510082019c04186510e960022039c0411ea2019c04186510e9601ca033c0411ea21d2c00e80050b5a019c32880738012509a033c0050b5a15dc70c404380823d44345801d0a823f7403386250106010a033c0730082019c00e85411fba22f443a88bb0ee219440c9808b127e081c581408b8e1e00742a08fdd11663dbc7a880410ca2064c731806711761dc414594a728c64edc8ee94cb125e16dc25082c303a501ce0208067005200742a08fdd11761dc47a8835700e624ac57080050142194408b94a70325019e00e85411fba22cc7b788bb0ee23d44145806706ae24940398005014a266c0c98209022d01ce2a08fdd117a21d445a885d10821a52033c01d0a823f7445e887511663dbc45a885d1082237403380050b5a50647e9926d1c1a4bf48e48fe308ee1edc0e382d101ea030a033cf5111ba00742a08fdd11663dbc45d8771051602944cd819304122842029c02102b900760208651008200740e891fd00a600840c98a17141a1dcc5084053803a014c00f8cc31252052a029d36f029501060078e82803b01047a8800f15d619440c98adf00422bd4492828b0032007408b4041801e3a0c1ab83551ea219440c98021142e23745018019003a2842018c699066242a2007c03100a601cc26c84db0dfe003c262802100ce083c45a887b0062007c10c8637072a014c03984d9000a135c38184c903320cb40978e8f00825422039c0670062007c029800f0c5e055408c830900e60cf409f4073a5de1674045405380ce026410788b5108221ec029809b022a0e6c16c84990dca0c5c039409b8062007c018820f116a21ec029821919010266018820f116a21ec00f821924f6014c9f0819880af0084560403180ae014c0108067068200c410788bb0ee222d41b682df01321b3c04d835714221a4c50b409b90f6507c67c8357156902660188067041e22d443d8193044a49ec61040578276003a018c05300ce083c08b800f116a21ec95b8395112200c48fe827b04e245b420489ff0b3e165446f4031801e18bc068400f81360264317809f00620d5411c8117001e015a04fc09b0132019c10788b50c5e029c02981170b160cb47e48b748137019c10788b510f60084317927b016a019c10788b510f649ec10c8099003e1a1404d8031001e00fa04dc067041e22d443d927b11220c249028596813318bc7a340878b22001201ac1f3006a00e402580a6806b156403381dd004207bc01a808717b22ecc60b85410e2a1cdcacc88bb116616b444287f7000a303c26f85a90e2a008460b8aeb04963d5c00a8933078e4694a2d801f27a6029c05991851352066a043c0671f7a019c01a89f100423364387854106ae1cdc50788bb110a28fc5558f57126602064d4812680c301841b8407f91fe305203ec75b0eb2107c2d4868f0cb501864828061047901ee010807b18ba31fc38a807d0e6622ec3b88cdf066101f62a08ca10072140a03dc69714ca0d5c5e3404d8d26357c0378c7709360132035c0490009017e3ba8a1a8007000c4fd405d80063dda02bc00323ad013e0018f86809706dc02591350d121a3411b91350d1a271a025c5a50766159427d86fb1e9a2882024c0031fa1010e0438004808308cc09c403f80061d2201ec19302fa0d5c52d8ac51eae2ada01dc59f000900d603388e6805f19d448d40278d26045a012c361100e077a00ecfeb11663dbc45d87710e1e4774a6593b7297e0d7c1ae81f68037000c9a4401780063de200ac64f0c9a1d344584005800a0d5c4c2801517ee1a2c328801717fe008400d8091022d006e0028357130a00545fb801717fe0084163865117fa2b9c4e88bf880331a2c04840178d16012c0038baf15ce02645fc4015800a0d5c00a815717fd0056317801500cd001600280171536))) (q (ReplayFast.packedGroup 6 0x16c0c68059013101a6070805fa95602fa02cc18d000607cc9e0818d006e0174045813500be228c04d805923f6009a02cc18d00ba07cc09a806f006601642e781a906e1017e0c6805d0ad607cc02f812f062a4b1c051809b0ff61f5c125871f04da0c9403c81472585017e050805280bb04bc7478ff1029d01663ad80dd006501562b8842e800b0684002405188460012026c41d000901262c38004807b161400240358b860012017c5d9000900860d18004803f166c002401d89be001200bc01b1971002e312800a802703340ad400b8cfa0f5a001c0030092001400581410051002e00580350006005c09e8069002606ac010400b9d92000e014801b02fa016400e813d0936020c00680030002187403b809b0d22091c4df80550016001200ec00300020164041800d0052006c0be8075000a103c04d8691028a25c49568897006a0e544318141013e3f0494340038136016400f8029003a00cc00d817d01060034348861f0d1600bc01e86310db20014001813c805f006c028401d8052006c0be8083001a1a4430f868b02820e34034813d0cc20072014c07f001300a402c804d000a1b240488001005e020c01a800d001225c2014c04d000a00a4346809300ba04f2026c04d00920162026c571086a00a404d86990122000402c8073005e020c01a8055001a03f44048465095a4f8c24d8497093e073c16481fe805f016401486c901220004041800d0012187401c80690e3225cc002859d00be026c017889f009a04f2048c65102fa026c05280590d1600a436486990122003400f80a9027a000c1c68005014e00d2054c09b0c3e00a434c86d9009a00f410e88a0814f187c38b8145081e1334449943329bd02969b7803702fa00a409e8093233a0012049c083001a15c404989ff0079024e2d694bf119a21f400f808fa9d2026a041c07d00ff00dc0be407d8d92049a030d203253d002e0ce800b0072018202fcf6f10da023a017c4d924ea15749438e13072a0ea446c931b08ca21e42d4886d13b21024954802f0019006e02f801b01aa51dc00583710dae1b7401f87590eba160437e81d912ae41ca02fc655006d006e00d818d00fa0164352835500bd01f66c28033061a063403a8005001a361401981bd010601f202dc03506ae003a023c357004d00de01b800d0ca226a201bc65100020bdc3438037096a1b8c3478047241a01fc1114047806e011c17b8687096a1b8c24784b50ca21a1c8c38249007e06140c0840708b20edc4d8404785ee1a1c01b84b50dc6012c32c9273230e016c16d90b10286011c3ad405b8ca20bdc3438a43056e016c08c9008806f00dc78e819724e609ec223407f84e2024a01bd18703de09248c3868705ee196403f868f0ca2000401b848f1c6209c40c281811fcd00de8c382f70d0e00dc718407f85ee1a1c25891870d4209ec11d90b08003000403f407d800201f2051c00101810276000809c8143000405e409f800203ca04dc001083d026600089c6811700049e8405580020152041c00116d90206000889480f70004a3a40778002260a039c00112f901c6000891880df000448f406980022fc2032c0011861017e0008b6e80b300045e740578002321a029c001142901160008a6a80870004553404180022b0a01ec001177500d60008be0806300046454029800230aa013c001158d00960008b0480430004523401f80022bca00ac001151900460008a5c801f000453e400d80020322004c0011856009c0be4001801a00240408000801b00040048681002100260078b4d0ca2394c010800d0012140c3648001001e4d945a6936f28ba189409288290069003600485030d9200040078b5d06aa0d5c9b7862514522894414803528b90026012801f0432029c281870f001208ac45987f711761dc444287d900020d541ab81d11452287450d805f118651740828e8506ba0d7c180826b002a0b9c24b800d064900960048503003e0864053822b11761dc43ec800126ca534c01881d121762d041258100801b14443c7400180ca00f401280010042002402580410ca200e4021835700a6003409c822b116a1fbc025802904320ee4a138045266e04bc2b2813080871cc411588bb0ee204f40be8117009a2f244e8866700b208b201ec021004a1cc40008651045622ec3b8888500ca00240348043007a015c6c1821f294e03ea034c021004a1cc400080410ca208ac4598f6f11761dc444280650012010c01e80571b06518c9db8495043e019e2d680051ad60ebc1da846680af274433381b28087008401280010082194411588b31ede1af434580650236019c004811706ae2a8c52c8abd156a015c05c8541298a092c54485591e85010603280210012010ca4b8f11289e394c02089d116d1019e000865100120084032806913c608ac45d888500cd01a66218c3b187a274461f40679fae34247444065808647f493280090682149c032833500de019c661836b02da05a4a9f40678e6201dc00f404d8662529ca7540438ca2000201ac5ad0009009601280350b3600044d18042806b000401a865100420024398804d00ce05f45de81170cce307a033c03500420004328800906ae014e5628ac114be199c55d404d8002001401a865100421cc410788b511220134029806702fa045ca618c1e80cf001410788b5112221740338d0f19a2) (q (ReplayFast.packedGroup 5 0xee400884f7080e05d40bd83728023026400180050c4a0ee4314858f0786334a007c00d013200dc0048001806e00a4007835700010036001804b0019001601186568007026400180990022004c1ab80150132004c0068033018e0504035875b000a036c00b401580fa0002009c09900221b2400440118046003e009817c801b0264063800d00060d5c0a080af05de0bd4a43801b0082011400a80850eb61d6411e85a90d1e03840ec802f069e09c40904005a6d608f42e34001801a00dc013809d008600040168527002900060218037013a009c0068011000200545fd88cd10fa023c0294001804e004438d8043006e0274037800d000e003c012827100021a2c015801f003a08d4018874f0b520d3c1a590090042001437e808700a20e2402689050a6e14b4350817306d500c601888cc805748042d684cd0cba00aa000c00d000e003c00880270002187401a85ad099a00aea5f802b012500d60008011004e01c4037828b003e086404d91eb0496082a012c02700220094449803190fa014c7ab809a805b47f41388bfb11962244012d4930135008601d800d0e8e00dc04a8021007a012400f8975046a000c023802d078e026c30f934110fa228c012402d8c4e067a00fc02d006e007c513402d806e00b432b8701061e0c44438402d806e000c0098003006225ac00686930516026c30f8717005a00d4000868b045a1b3c24a82df056a09c4a4983571116010c46794a70e9e019c02240358136187c016869300c621dc43e808910d249ec11686cf27664d0403682c105d203dc23687e903a61f3c1af93888063011c001402d91422244030402580520d5c06c80450086010404e8330804700dc04c401386ae0102003c00700720262003c54f000d002609380090cae1a2c02b936f00aa004c011823500b218ec1f4838d1eb6013c01286fd023e23ac04a875b01760172012d5570695008e00986570d16015c9b782b913460644304860d0bfe008c00688a701020fd410883e90e02516c03d809b069a0dbc0ca8341042a0194012808d0061008e1fa87608027004c00486570d1600d415c936f005a00fc4dc834b00461c04438403f8cae1a2c01a82b9001200fc02d8069005a09fc4388701264e13ba02dc1f503da038413d80be80af007c01f4035806a22a427781f30cae002400c8057017e07cc04b82a7054207c4034405783b20dc4661834e806b195c34589a3071a00cc0f984ef0ba2016a004c4af09de026c02f800d0c3e034c32b819126de16a42e485cf006a01ec040857500ae01141ab800880bf0d4c32b405d810201547578ed10ae63b3a02dc0c700be005a02cc05d031a) (ReplayFast.packedGroup 2 0x2ae000c002800d013200dc004804b0002004406f84851c32003a000c099006e00340018007000a002400580008023001404c800d006e004400c86bc8023001404c8003077218a400786250b1e0f0c00885650e79004604c80050006003c10b83630542)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37928 : (runProg 6 (evenMask 217) (s37928,get4 s37928 0) p37928).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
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
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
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
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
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
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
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
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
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
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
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
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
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
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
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
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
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
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h64 h76 h78 h84 h90 h93 h95 h96 h100 h115 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s37928 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3606,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u1 Z825 1),(R (R (R Z4905 u78 78) u84 84) u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1862 100),(R Z5396 u90 90),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2484,Z6690,Z2484,Z2484⟩⟩,⟨⟨(R (R Z165 u12 12) u36 36),Z3782,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1056,(R Z5021 u78 78),Z1056,Z1056⟩,⟨(R u71 Z2010 71),(R Z5743 u115 115),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z2807 126),Z6898,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4095 u78 78),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1239 57),(R Z5142 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2187,Z5859,Z2187,Z2187⟩,⟨(R u121 Z2962 121),Z7479,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4307 u90 90),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u65 Z1689 65),Z5282,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2325,Z6294,Z2325,Z2325⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3651,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z875,(R Z4928 u78 78),Z875,Z875⟩,⟨Z1905,(R Z5412 u90 90),Z1905,Z1905⟩,⟨(R u57 Z2521 57),(R Z6754 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z269,Z3827,Z269,Z269⟩,⟨Z1103,(R (R Z5037 u78 78) u115 115),Z1103,Z1103⟩,⟨Z2050,Z5778,Z2050,Z2050⟩,⟨Z2836,(R Z6995 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u65 Z422 65),(R Z4118 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1363 u28 28),(R Z5170 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2223,Z5986,Z2223,Z2223⟩,⟨(R u57 Z3034 57),(R Z7568 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u93 Z641 93),Z4553,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R Z1734 u36 36),(R Z5306 u115 115),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u126 Z2386 126),Z6374,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3708,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z4947 u78 78) u90 90) u115 115),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5471,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2625,(R Z6809 u95 95),Z2625,Z2625⟩⟩,⟨⟨(R u7 Z316 7),Z3866,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1135 7),(R Z5053 u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2074 100),(R Z5797 u115 115),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R Z2874 u115 115),Z7104,(R Z2874 u115 115),(R Z2874 u115 115)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4182 u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u96 (R u76 Z1426 76) 96),(R Z5193 u90 90),(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨Z2254,Z6054,Z2254,Z2254⟩,⟨(R Z3120 u128 128),Z7627,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z713 7),Z4594,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1757,(R Z5364 u90 90),Z1757,Z1757⟩,⟨Z2426,Z6450,Z2426,Z2426⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3738,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z971,(R Z5002 u78 78),Z971,Z971⟩,⟨Z1973,(R Z5500 u115 115),Z1973,Z1973⟩,⟨(R (R Z2741 u54 54) u61 61),Z6866,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4051 u78 78) u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1183,(R (R Z5077 u84 84) u90 90),Z1183,Z1183⟩,⟨(R u121 Z2123 121),Z5832,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u116 Z2923 116),(R Z7253 u28 28),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4287 u90 90),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R Z1574 u29 29) u32 32),Z5216,(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨(R u76 Z2281 76),Z6150,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3318⟩,⟨⟨Z773,Z4666,Z773,Z773⟩,⟨(R u100 Z1846 100),(R Z5380 u90 90),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2449,(R Z6566 u28 28),Z2449,Z2449⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3613,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z845 65),(R (R Z4912 u78 78) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1871,(R Z5400 u90 90),Z1871,Z1871⟩,⟨Z2491,Z6718,Z2491,Z2491⟩⟩,⟨⟨Z194,Z3787,Z194,Z194⟩,⟨Z1072,(R Z5025 u78 78),Z1072,Z1072⟩,⟨(R u71 Z2018 71),Z5751,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2815 126),Z6927,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4102 u78 78) u115 115),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5148 u84 84),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2196,(R Z5866 u115 115),Z2196,Z2196⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7501,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4311 u90 90),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u65 Z1698 65),Z5286,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2332,(R Z6310 u28 28),Z2332,Z2332⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3670,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z884,(R (R Z4932 u78 78) u115 115),Z884,Z884⟩,⟨Z1914,(R Z5416 u90 90),Z1914,Z1914⟩,⟨(R u121 Z2542 121),Z6761,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R Z294 u78 78),Z3833,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1109,(R Z5041 u78 78),Z1109,Z1109⟩,⟨(R u100 Z2057 100),(R Z5782 u115 115),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z2848,Z7024,Z2848,Z2848⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4127 u84 84) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1370,(R Z5177 u84 84),Z1370,Z1370⟩,⟨Z2233,Z6002,Z2233,Z2233⟩,⟨(R u121 Z3056 121),(R (R Z7588 u28 28) u95 95),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z654,Z4559,Z654,Z654⟩,⟨(R u100 Z1740 100),(R Z5316 u90 90),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2401,Z6390,Z2401,Z2401⟩,Z3425⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3716,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z924,(R (R Z4951 u78 78) u90 90),Z924,Z924⟩,⟨Z1954,Z5479,Z1954,Z1954⟩,⟨(R Z2634 u52 52),Z6814,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z320 71),Z3881,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1143 7),(R (R Z5057 u84 84) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2083,(R Z5807 u115 115),Z2083,Z2083⟩,⟨Z2878,Z7149,Z2878,Z2878⟩⟩,⟨⟨Z505,(R Z4192 u90 90),Z505,Z505⟩,⟨(R u93 Z1490 93),(R Z5200 u90 90),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2268 u12 12) u36 36),Z6078,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R Z7737 u28 28) u95 95),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z720 7),Z4607,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1779,(R (R Z5368 u90 90) u115 115),Z1779,Z1779⟩,⟨Z2432,Z6506,Z2432,Z2432⟩,Z3495⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3754,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5008 u78 78),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1977,Z5505,Z1977,Z1977⟩,⟨Z2746,Z6886,Z2746,Z2746⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4057 u78 78) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1203 u32 32),(R (R Z5081 u84 84) u90 90),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2140,Z5841,Z2140,Z2140⟩,⟨(R u57 Z2945 57),Z7299,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z4294 u90 90) u115 115),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u96 Z1649 96),Z5221,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u100 Z2285 100),Z6178,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3324⟩,⟨⟨(R u96 (R u76 Z790 76) 96),Z4686,(R u96 (R u76 Z790 76) 96),(R u96 (R u76 Z790 76) 96)⟩,⟨(R u116 (R u100 Z1850 100) 116),(R Z5384 u90 90),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨Z2453,(R Z6586 u95 95),Z2453,Z2453⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3635,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z853 65),(R (R Z4917 u78 78) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1893,(R Z5404 u90 90),Z1893,Z1893⟩,⟨(R Z2503 u128 128),Z6735,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3803,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1079,(R Z5029 u78 78),Z1079,Z1079⟩,⟨(R u71 Z2023 71),Z5758,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2826,Z6942,Z2826,Z2826⟩⟩,⟨⟨(R u1 Z389 1),(R Z4107 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5153 u84 84),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2207,Z5871,Z2207,Z2207⟩,⟨(R u57 Z3020 57),Z7516,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z597 76),Z4334,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u65 Z1704 65),Z5292,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2342 u125 125),Z6334,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3677,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z889,(R Z4936 u78 78),Z889,Z889⟩,⟨Z1922,Z5462,Z1922,Z1922⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6784 u95 95),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R Z298 u78 78),Z3854,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1121,(R Z5045 u78 78),Z1121,Z1121⟩,⟨(R u100 Z2062 100),Z5786,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2854,Z7078,Z2854,Z2854⟩⟩,⟨⟨Z447,(R Z4149 u84 84),Z447,Z447⟩,⟨Z1381,(R (R Z5183 u84 84) u115 115),Z1381,Z1381⟩,⟨Z2238,Z6018,Z2238,Z2238⟩,⟨Z3071,(R Z7592 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u30 Z660 30),(R Z4570 u115 115),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1746,(R Z5320 u90 90),Z1746,Z1746⟩,⟨Z2407,(R Z6414 u95 95),Z2407,Z2407⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3725,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z940,(R Z4958 u78 78),Z940,Z940⟩,⟨Z1960,(R Z5489 u115 115),Z1960,Z1960⟩,⟨(R u116 (R u100 Z2704 100) 116),Z6833,(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩⟩,⟨⟨(R u71 Z325 71),Z3885,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1149 7),(R Z5064 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2095 57),Z5815,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7171,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4254 u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5204 u90 90),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u76 Z2272 76),Z6110,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7751 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z733 71),Z4618,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1789 u36 36),(R Z5372 u90 90),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2437,Z6522,Z2437,Z2437⟩,Z3503⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3759,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1023,(R Z5013 u78 78),Z1023,Z1023⟩,⟨(R u7 Z1987 7),Z5710,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2766 u125 125),Z6890,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4062 u78 78),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1212,(R (R Z5085 u84 84) u90 90),Z1212,Z1212⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5845 u115 115),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2949 121),Z7398,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4299 u90 90),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R u96 (R (R Z1656 u94 94) u95 95) 96) u128 128),Z5271,(R (R u96 (R (R Z1656 u94 94) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u94 94) u95 95) 96) u128 128)⟩,⟨Z2295,Z6202,Z2295,Z2295⟩,Z3335⟩,⟨⟨(R u76 Z802 76),Z4711,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z5388 u90 90),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨Z2463,Z6614,Z2463,Z2463⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3644,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z864,(R (R Z4921 u78 78) u90 90),Z864,Z864⟩,⟨Z1899,(R (R Z5408 u90 90) u115 115),Z1899,Z1899⟩,⟨Z2507,Z6744,Z2507,Z2507⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3823,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u30 Z1087 30),(R Z5033 u78 78),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2038,Z5768,Z2038,Z2038⟩,⟨Z2830,Z6955,Z2830,Z2830⟩⟩,⟨⟨Z410,(R Z4113 u78 78),Z410,Z410⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5159 u84 84),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2213,Z5962,Z2213,Z2213⟩,⟨(R u57 Z3030 57),(R Z7527 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z621,Z4362,Z621,Z621⟩,⟨Z1720,Z5296,Z1720,Z1720⟩,⟨(R Z2347 u125 125),Z6358,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3692,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4943 u78 78) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1928,Z5467,Z1928,Z1928⟩,⟨(R u116 Z2599 116),(R Z6797 u95 95),(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R u7 Z306 7),Z3861,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1127 u94 94),(R (R Z5049 u78 78) u115 115),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2070,(R Z5791 u115 115),Z2070,Z2070⟩,⟨Z2865,(R Z7085 u28 28),Z2865,Z2865⟩⟩,⟨⟨(R Z461 u12 12),(R Z4155 u84 84),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1390 u95 95),(R Z5188 u84 84),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2242,Z6038,Z2242,Z2242⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7614,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u30 Z669 30),Z4584,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u100 Z1752 100),(R Z5324 u90 90),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2413,Z6430,Z2413,Z2413⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3732,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z966 u84 84) u115 115),(R Z4962 u78 78),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨Z1968,Z5496,Z1968,Z1968⟩,⟨Z2719,(R Z6844 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z329 71),Z3915,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1167 71),(R Z5069 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2115 121),Z5825,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2914,Z7220,Z2914,Z2914⟩⟩,⟨⟨(R u76 Z525 76),(R Z4283 u90 90),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5212,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u100 (R u76 Z2277 76) 100),(R Z6130 u28 28),(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨(R (R (R Z3259 u95 95) u125 125) u128 128),(R Z7763 u28 28),(R (R (R Z3259 u95 95) u125 125) u128 128),(R (R (R Z3259 u95 95) u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z746 71),Z4639,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1793 100),(R Z5376 u90 90),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2443,(R Z6546 u28 28),Z2443,Z2443⟩,Z3512⟩⟩,⟨⟨⟨Z141,Z3775,Z141,Z141⟩,⟨(R Z1049 u29 29),(R Z5017 u78 78),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u7 Z1995 7),Z5723,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2771 u125 125),Z6894,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4089 u78 78),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1224,(R Z5095 u84 84),Z1224,Z1224⟩,⟨Z2180,(R Z5854 u115 115),Z2180,Z2180⟩,⟨(R u121 Z2955 121),Z7416,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4303 u90 90),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u1 Z1666 1),Z5276,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6218,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3351⟩,⟨⟨(R u1 Z814 1),Z4722,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u116 (R u100 Z1858 100) 116),(R (R Z5392 u90 90) u115 115),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R Z2479 u64 64),Z6654,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3609,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z827 1),(R (R Z4906 u78 78) u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u116 (R u100 Z1863 100) 116),(R Z5397 u90 90),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨Z2485,Z6698,Z2485,Z2485⟩⟩,⟨⟨(R (R Z166 u12 12) u36 36),Z3783,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R u93 Z1058 93),(R Z5022 u78 78),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u71 Z2012 71),(R Z5746 u115 115),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z2809 126),Z6900,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4097 u78 78),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1244 57),(R Z5144 u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2188,(R Z5863 u115 115),Z2188,Z2188⟩,⟨(R u121 Z2963 121),(R Z7491 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z590 76),(R Z4308 u90 90),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u65 Z1692 65),Z5283,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2326,Z6298,Z2326,Z2326⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3661,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z877,(R Z4929 u78 78),Z877,Z877⟩,⟨Z1908,(R Z5413 u90 90),Z1908,Z1908⟩,⟨(R u57 Z2522 57),(R Z6755 u95 95),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z270,Z3828,Z270,Z270⟩,⟨Z1105,(R Z5038 u78 78),Z1105,Z1105⟩,⟨(R Z2052 u36 36),(R Z5779 u115 115),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2837,(R Z6996 u28 28),Z2837,Z2837⟩⟩,⟨⟨(R u65 Z424 65),(R Z4119 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1364 u28 28),(R Z5172 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2224,(R Z5990 u28 28),Z2224,Z2224⟩,⟨(R u121 Z3045 121),(R Z7578 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u93 Z644 93),Z4554,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R Z1735 u36 36),Z5308,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u126 Z2388 126),Z6378,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3710,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z917,(R (R Z4948 u78 78) u90 90),Z917,Z917⟩,⟨(R (R Z1950 u46 46) u54 54),Z5472,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2629,Z6811,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z317 7),Z3868,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1137 7),(R Z5054 u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u100 Z2075 100),Z5799,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2875,Z7106,Z2875,Z2875⟩⟩,⟨⟨(R u76 Z481 76),(R Z4186 u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u96 Z1427 96),(R Z5197 u90 90),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R (R Z2264 u12 12) u36 36),Z6058,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u126 Z3204 126),Z7629,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z714 7),Z4596,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1758,(R Z5365 u90 90),Z1758,Z1758⟩,⟨Z2429,Z6478,Z2429,Z2429⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3739,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z973,(R Z5003 u78 78),Z973,Z973⟩,⟨Z1974,(R Z5501 u115 115),Z1974,Z1974⟩,⟨(R (R Z2743 u54 54) u61 61),Z6882,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z334,(R Z4054 u78 78),Z334,Z334⟩,⟨Z1189,(R (R Z5078 u84 84) u90 90),Z1189,Z1189⟩,⟨(R u121 Z2125 121),Z5835,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2928 u128 128),(R Z7254 u28 28),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4288 u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1577 u29 29) u32 32),(R Z5217 u115 115),(R (R Z1577 u29 29) u32 32),(R (R Z1577 u29 29) u32 32)⟩,⟨(R u100 Z2282 100),Z6154,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3319⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z4668,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z5381 u90 90),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨Z2450,(R Z6570 u95 95),Z2450,Z2450⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3620,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z847 65),(R (R Z4913 u78 78) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1873,(R Z5401 u90 90),Z1873,Z1873⟩,⟨Z2493,(R Z6722 u95 95),Z2493,Z2493⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3789,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1076,(R Z5026 u78 78),Z1076,Z1076⟩,⟨(R u71 Z2019 71),Z5752,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z2816 126),Z6928,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4103 u78 78) u115 115),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1276 121),(R Z5150 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2198,(R Z5868 u115 115),Z2198,Z2198⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7503 u95 95),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4312 u90 90),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u65 Z1700 65),(R Z5287 u115 115),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2334,Z6318,Z2334,Z2334⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3671,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z885,(R Z4933 u78 78),Z885,Z885⟩,⟨Z1919,(R Z5417 u90 90),Z1919,Z1919⟩,⟨(R u121 Z2550 121),Z6779,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R Z295 u78 78),Z3835,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1114,(R (R Z5042 u78 78) u115 115),Z1114,Z1114⟩,⟨Z2058,Z5783,Z2058,Z2058⟩,⟨Z2849,Z7035,Z2849,Z2849⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4128 u84 84) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1375,(R (R Z5178 u84 84) u115 115),Z1375,Z1375⟩,⟨Z2235,Z6006,Z2235,Z2235⟩,⟨(R u121 Z3057 121),(R Z7589 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u30 Z655 30),Z4562,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u100 Z1741 100),(R Z5317 u90 90),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2402,Z6398,Z2402,Z2402⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3718,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z926,(R Z4955 u78 78),Z926,Z926⟩,⟨Z1955,Z5486,Z1955,Z1955⟩,⟨(R Z2635 u52 52),Z6815,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z321 71),Z3882,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1145 7),(R Z5058 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2086 57),(R Z5809 u115 115),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2888,Z7155,Z2888,Z2888⟩⟩,⟨⟨Z509,Z4230,Z509,Z509⟩,⟨(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),(R Z5201 u90 90),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125)⟩,⟨Z2269,Z6082,Z2269,Z2269⟩,⟨Z3211,(R (R Z7738 u28 28) u95 95),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z722 7),Z4610,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1782,(R Z5369 u90 90),Z1782,Z1782⟩,⟨Z2433,Z6510,Z2433,Z2433⟩,Z3498⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3756,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5010 u78 78),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u7 Z1981 7),Z5506,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2757,Z6887,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4058 u78 78) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1205,(R (R Z5082 u84 84) u90 90),Z1205,Z1205⟩,⟨Z2145,Z5842,Z2145,Z2145⟩,⟨(R u57 Z2946 57),Z7303,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z4295 u90 90) u115 115),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u96 (R (R Z1653 u94 94) u95 95) 96),Z5260,(R u96 (R (R Z1653 u94 94) u95 95) 96),(R u96 (R (R Z1653 u94 94) u95 95) 96)⟩,⟨(R u100 (R u76 Z2286 76) 100),Z6182,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,Z3326⟩,⟨⟨(R u76 Z791 76),Z4691,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u100 Z1851 100),(R (R Z5385 u90 90) u115 115),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2454,(R Z6590 u95 95),Z2454,Z2454⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3637,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z854 65),(R (R Z4918 u78 78) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1894,(R Z5405 u90 90),Z1894,Z1894⟩,⟨(R Z2504 u128 128),Z6737,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3805,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u30 Z1081 30),(R Z5030 u78 78),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2024,Z5759,Z2024,Z2024⟩,⟨Z2827,Z6946,Z2827,Z2827⟩⟩,⟨⟨(R u1 Z392 1),(R Z4108 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u30 Z1293 30),(R Z5155 u84 84),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2209,Z5872,Z2209,Z2209⟩,⟨(R u57 Z3021 57),Z7517,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z598 76),Z4338,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1706,(R Z5293 u115 115),Z1706,Z1706⟩,⟨(R Z2344 u125 125),Z6338,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3689,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z897,(R (R Z4937 u78 78) u90 90),Z897,Z897⟩,⟨Z1923,Z5463,Z1923,Z1923⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6788,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z302 7),Z3858,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1123 u94 94),(R Z5046 u78 78),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u100 Z2067 100),Z5787,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2855,Z7079,Z2855,Z2855⟩⟩,⟨⟨Z450,(R Z4150 u84 84),Z450,Z450⟩,⟨Z1387,(R (R Z5184 u84 84) u115 115),Z1387,Z1387⟩,⟨Z2239,Z6026,Z2239,Z2239⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7593 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z663,Z4575,Z663,Z663⟩,⟨(R u100 Z1749 100),(R Z5321 u90 90),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2408,Z6418,Z2408,Z2408⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3726,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z942,(R Z4959 u78 78),Z942,Z942⟩,⟨Z1962,Z5491,Z1962,Z1962⟩,⟨(R u116 (R u100 Z2706 100) 116),Z6835,(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩⟩,⟨⟨(R u71 Z326 71),(R Z3899 u78 78),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1158 71),(R Z5066 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2099 57),Z5817,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2908,(R Z7178 u28 28),Z2908,Z2908⟩⟩,⟨⟨(R Z518 u12 12),(R Z4269 u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R (R u93 Z1499 93) u95 95) u125 125),(R Z5205 u90 90),(R (R (R u93 Z1499 93) u95 95) u125 125),(R (R (R u93 Z1499 93) u95 95) u125 125)⟩,⟨(R u100 Z2273 100),Z6114,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7754 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z736 71),Z4619,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1790 u36 36),(R Z5373 u90 90),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2438,Z6530,Z2438,Z2438⟩,Z3505⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3760,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1044 u29 29),(R Z5014 u78 78),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1990 7),Z5715,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2767 u125 125),(R Z6891 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4078 u78 78),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u96 Z1217 96),(R (R Z5086 u84 84) u90 90),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5846 u115 115),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2951 121),Z7400,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4300 u90 90),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z5272 u115 115),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨Z2310,Z6206,Z2310,Z2310⟩,Z3337⟩,⟨⟨(R u96 (R u76 Z803 76) 96),Z4714,(R u96 (R u76 Z803 76) 96),(R u96 (R u76 Z803 76) 96)⟩,⟨(R u100 Z1855 100),(R Z5389 u90 90),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2472,Z6634,Z2472,Z2472⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3645,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z868,(R Z4922 u78 78),Z868,Z868⟩,⟨Z1900,(R (R Z5409 u90 90) u115 115),Z1900,Z1900⟩,⟨(R u57 Z2509 57),Z6745,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z247,Z3824,Z247,Z247⟩,⟨Z1088,(R Z5034 u78 78),Z1088,Z1088⟩,⟨Z2044,(R Z5769 u115 115),Z2044,Z2044⟩,⟨Z2832,Z6956,Z2832,Z2832⟩⟩,⟨⟨(R u65 Z415 65),(R Z4114 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1341,(R (R Z5160 u84 84) u115 115),Z1341,Z1341⟩,⟨Z2217,Z5970,Z2217,Z2217⟩,⟨(R u57 Z3031 57),(R Z7528 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z623 u29 29),Z4366,(R Z623 u29 29),(R Z623 u29 29)⟩,⟨Z1729,(R Z5298 u115 115),Z1729,Z1729⟩,⟨(R u126 Z2377 126),(R Z6362 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3403⟩⟩,⟨⟨⟨Z35,Z3694,Z35,Z35⟩,⟨(R Z913 u84 84),(R (R Z4944 u78 78) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1931,(R Z5468 u115 115),Z1931,Z1931⟩,⟨(R u116 Z2602 116),Z6800,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 Z309 7),Z3862,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1128 u94 94),(R (R Z5050 u78 78) u115 115),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2071,Z5793,Z2071,Z2071⟩,⟨Z2866,Z7096,Z2866,Z2866⟩⟩,⟨⟨(R Z462 u12 12),(R Z4158 u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1391,(R Z5189 u84 84),Z1391,Z1391⟩,⟨Z2243,Z6042,Z2243,Z2243⟩,⟨(R u116 Z3105 116),Z7615,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z705,Z4586,Z705,Z705⟩,⟨(R u100 Z1753 100),(R Z5325 u90 90),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2422,Z6434,Z2422,Z2422⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3733,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z967 u84 84) u115 115),(R Z4963 u78 78),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨Z1969,Z5497,Z1969,Z1969⟩,⟨Z2735,(R Z6845 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z330 71),Z3967,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1171 71),(R Z5071 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2117 121),Z5826,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u116 Z2916 116),Z7222,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u76 Z526 76),(R Z4284 u90 90),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R (R u30 (R Z1521 u29 29) 30) u32 32),Z5213,(R (R u30 (R Z1521 u29 29) 30) u32 32),(R (R u30 (R Z1521 u29 29) 30) u32 32)⟩,⟨(R u76 Z2278 76),(R Z6134 u95 95),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R (R (R Z3260 u95 95) u125 125) u128 128),(R Z7765 u28 28),(R (R (R Z3260 u95 95) u125 125) u128 128),(R (R (R Z3260 u95 95) u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z749 71),Z4642,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1796 100),(R (R Z5377 u90 90) u115 115),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2444,(R Z6550 u28 28),Z2444,Z2444⟩,Z3515⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3776,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u93 Z1051 93),(R Z5018 u78 78),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u7 Z1996 7),Z5736,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2800 126),Z6895,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4091 u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u96 Z1228 96),(R Z5096 u84 84),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2183,(R Z5856 u115 115),Z2183,Z2183⟩,⟨(R u121 Z2956 121),Z7418,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4304 u90 90),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u1 Z1672 1),Z5277,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6222,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3352⟩,⟨⟨(R u1 Z817 1),Z4727,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1859 100),(R Z5393 u90 90),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6658,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3610,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z840 65),(R (R Z4910 u78 78) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u116 (R u100 Z1864 100) 116),(R (R Z5398 u90 90) u115 115),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨Z2487,Z6713,Z2487,Z2487⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z3784,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u93 Z1064 93),(R Z5023 u78 78),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u71 Z2013 71),Z5749,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z2812 126),Z6921,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4098 u78 78),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1250 57),(R Z5146 u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2189,(R Z5864 u115 115),Z2189,Z2189⟩,⟨(R (R u121 Z2964 121) u125 125),Z7495,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u76 Z591 76),(R Z4309 u90 90),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u65 Z1694 65),Z5284,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2328,Z6302,Z2328,Z2328⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3663,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z879,(R Z4930 u78 78),Z879,Z879⟩,⟨Z1909,(R Z5414 u90 90),Z1909,Z1909⟩,⟨(R u121 Z2538 121),Z6757,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z289,Z3829,Z289,Z289⟩,⟨Z1106,(R Z5039 u78 78),Z1106,Z1106⟩,⟨(R Z2053 u36 36),(R Z5780 u115 115),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2840,(R Z6997 u28 28),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4125 u84 84) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1365 u28 28),(R (R Z5173 u84 84) u115 115),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2226,(R Z5994 u95 95),Z2226,Z2226⟩,⟨(R u121 Z3047 121),Z7582,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z647 u78 78),Z4555,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R Z1736 u36 36),Z5309,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u126 Z2391 126),Z6382,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3712,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z919,(R (R Z4949 u78 78) u90 90),Z919,Z919⟩,⟨Z1951,(R Z5476 u115 115),Z1951,Z1951⟩,⟨Z2630,Z6812,Z2630,Z2630⟩⟩,⟨⟨(R u71 Z318 71),Z3875,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1139 7),(R Z5055 u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2076,Z5800,Z2076,Z2076⟩,⟨(R Z2876 u115 115),(R Z7129 u28 28),(R Z2876 u115 115),(R Z2876 u115 115)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4189 u90 90),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u76 Z1430 76),(R Z5198 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z6066 u95 95),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u126 Z3205 126),Z7631,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4598,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1763,(R Z5366 u90 90),Z1763,Z1763⟩,⟨Z2430,(R Z6498 u95 95),Z2430,Z2430⟩,Z3489⟩⟩,⟨⟨⟨Z87,Z3750,Z87,Z87⟩,⟨Z976,(R Z5006 u78 78),Z976,Z976⟩,⟨Z1975,(R Z5502 u115 115),Z1975,Z1975⟩,⟨(R (R Z2744 u54 54) u61 61),Z6884,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4055 u78 78),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1195,(R (R Z5079 u84 84) u90 90),Z1195,Z1195⟩,⟨(R u121 Z2128 121),Z5836,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2939 57),Z7275,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4290 u90 90),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1578 u32 32),Z5219,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u100 (R u76 Z2283 76) 100),Z6158,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,Z3321⟩,⟨⟨(R Z780 u12 12),Z4679,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u100 Z1848 100),(R Z5382 u90 90),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2451,(R Z6578 u95 95),Z2451,Z2451⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3632,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z849 65),(R (R Z4914 u78 78) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1874,(R Z5402 u90 90),Z1874,Z1874⟩,⟨Z2495,Z6731,Z2495,Z2495⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3792,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1077,(R Z5027 u78 78),Z1077,Z1077⟩,⟨(R u71 Z2021 71),Z5754,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z2818 126),Z6931,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z386,(R Z4105 u78 78),Z386,Z386⟩,⟨(R u121 Z1277 121),(R Z5151 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2200,Z5869,Z2200,Z2200⟩,⟨Z3018,(R Z7512 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z595 76),Z4326,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u65 Z1701 65),Z5288,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2336,Z6322,Z2336,Z2336⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3672,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z887,(R Z4934 u78 78),Z887,Z887⟩,⟨Z1920,Z5455,Z1920,Z1920⟩,⟨(R u121 Z2551 121),Z6780,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z296,Z3837,Z296,Z296⟩,⟨Z1115,(R Z5043 u78 78),Z1115,Z1115⟩,⟨Z2059,Z5784,Z2059,Z2059⟩,⟨Z2850,Z7064,Z2850,Z2850⟩⟩,⟨⟨Z436,(R Z4131 u84 84),Z436,Z436⟩,⟨Z1376,(R Z5181 u84 84),Z1376,Z1376⟩,⟨Z2236,Z6010,Z2236,Z2236⟩,⟨(R u121 Z3060 121),(R Z7590 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z657,Z4563,Z657,Z657⟩,⟨Z1743,(R Z5318 u90 90),Z1743,Z1743⟩,⟨Z2404,Z6406,Z2404,Z2404⟩,Z3428⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3719,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z935,(R Z4956 u78 78),Z935,Z935⟩,⟨Z1957,Z5487,Z1957,Z1957⟩,⟨(R Z2637 u52 52),Z6817,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z322 71),Z3883,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1146 7),(R Z5062 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2089 57),(R Z5810 u115 115),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7158,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z512,Z4231,Z512,Z512⟩,⟨(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),(R Z5202 u90 90),(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125)⟩,⟨(R u100 Z2270 100),Z6090,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3231,(R Z7742 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z723 7),Z4614,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1787 u36 36),(R Z5370 u90 90),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2434,Z6514,Z2434,Z2434⟩,Z3500⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3757,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5011 u78 78),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u7 Z1984 7),Z5507,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2758,Z6888,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4059 u78 78) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1207 u32 32),(R (R (R Z5083 u84 84) u90 90) u115 115),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2151,(R Z5843 u115 115),Z2151,Z2151⟩,⟨(R u57 Z2947 57),(R Z7322 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4297 u90 90),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128),Z5261,(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128),(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128)⟩,⟨(R u76 Z2287 76),Z6190,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3327⟩,⟨⟨(R u96 Z794 96),(R Z4702 u115 115),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z5386 u90 90),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨Z2459,Z6606,Z2459,Z2459⟩,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3641,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z856 65),(R (R Z4919 u78 78) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1897,(R Z5406 u90 90),Z1897,Z1897⟩,⟨(R Z2505 u128 128),(R Z6739 u95 95),(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3806,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1082,(R (R Z5031 u78 78) u115 115),Z1082,Z1082⟩,⟨Z2030,Z5760,Z2030,Z2030⟩,⟨Z2828,(R Z6949 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u1 Z398 1),(R Z4110 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u30 Z1294 30),(R Z5156 u84 84),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2210,Z5954,Z2210,Z2210⟩,⟨(R u57 Z3022 57),Z7518,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z599,(R Z4350 u115 115),Z599,Z599⟩,⟨Z1712,Z5294,Z1712,Z1712⟩,⟨(R Z2345 u125 125),Z6350,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3690,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z909,(R (R Z4941 u78 78) u90 90),Z909,Z909⟩,⟨Z1924,Z5464,Z1924,Z1924⟩,⟨(R (R Z2585 u54 54) u58 58),Z6790,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z304 7),Z3859,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1124 u94 94),(R (R Z5047 u78 78) u115 115),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u100 Z2068 100),Z5788,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2859,Z7082,Z2859,Z2859⟩⟩,⟨⟨Z459,(R Z4153 u84 84),Z459,Z459⟩,⟨(R Z1388 u95 95),(R (R Z5186 u84 84) u115 115),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2240,Z6030,Z2240,Z2240⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7594 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u30 Z664 30),Z4579,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u100 Z1750 100),(R (R Z5322 u90 90) u115 115),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2409,Z6422,Z2409,Z2409⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3727,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z943,(R Z4960 u78 78),Z943,Z943⟩,⟨Z1963,Z5492,Z1963,Z1963⟩,⟨(R u116 (R u100 Z2709 100) 116),(R (R Z6839 u28 28) u95 95),(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩⟩,⟨⟨(R u71 Z327 71),(R Z3903 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1161 71),(R Z5067 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2102 57),(R Z5818 u115 115),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u116 Z2910 116),Z7199,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z519,(R Z4274 u90 90),Z519,Z519⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5206 u90 90),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u76 Z2275 76),Z6118,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3254,(R Z7755 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u71 Z740 71),(R Z4630 u115 115),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1791,(R Z5374 u90 90),Z1791,Z1791⟩,⟨Z2439,(R Z6538 u28 28),Z2439,Z2439⟩,Z3506⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3762,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1046,(R Z5015 u78 78),Z1046,Z1046⟩,⟨(R u7 Z1992 7),Z5718,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2769 u125 125),(R Z6892 u95 95),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4082 u78 78),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u96 Z1222 96),(R (R Z5087 u84 84) u90 90),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5847,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2952 121),Z7412,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4301 u90 90),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1659,Z5273,Z1659,Z1659⟩,⟨(R (R Z2316 u46 46) u61 61),Z6210,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3339⟩,⟨⟨(R u96 Z804 96),Z4715,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u116 (R u100 Z1856 100) 116),(R Z5390 u90 90),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6638,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3647,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z871,(R Z4926 u78 78),Z871,Z871⟩,⟨Z1902,(R (R Z5410 u90 90) u115 115),Z1902,Z1902⟩,⟨(R u57 Z2512 57),Z6749,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z267,Z3825,Z267,Z267⟩,⟨(R u30 Z1090 30),(R Z5035 u78 78),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2045,Z5772,Z2045,Z2045⟩,⟨Z2833,(R Z6961 u28 28),Z2833,Z2833⟩⟩,⟨⟨(R u65 Z418 65),(R Z4115 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1353,(R Z5163 u84 84),Z1353,Z1353⟩,⟨Z2220,Z5974,Z2220,Z2220⟩,⟨(R u57 Z3032 57),Z7543,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z625 u29 29),Z4539,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1731,Z5301,Z1731,Z1731⟩,⟨(R u126 Z2380 126),(R Z6366 u95 95),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3696,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4945 u78 78) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1937,Z5469,Z1937,Z1937⟩,⟨Z2605,Z6802,Z2605,Z2605⟩⟩,⟨⟨(R u7 Z314 7),Z3863,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1129,(R Z5051 u78 78),Z1129,Z1129⟩,⟨Z2072,Z5794,Z2072,Z2072⟩,⟨(R Z2872 u115 115),(R Z7097 u28 28),(R Z2872 u115 115),(R Z2872 u115 115)⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4172 u84 84) u115 115),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R Z1392 u95 95),(R Z5191 u84 84),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2245,Z6046,Z2245,Z2245⟩,⟨(R u116 Z3106 116),Z7623,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u7 Z707 7),Z4587,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1754 100),(R Z5326 u90 90),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2423,Z6438,Z2423,Z2423⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3735,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z968 u84 84) u115 115),(R Z4964 u78 78),(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,⟨Z1971,Z5498,Z1971,Z1971⟩,⟨Z2738,(R Z6848 u95 95),Z2738,Z2738⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4049 u78 78) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1174 71),(R Z5072 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2119 121),(R Z5830 u115 115),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u116 Z2917 116),Z7223,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4285 u90 90),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1571,Z5214,Z1571,Z1571⟩,⟨(R u100 Z2279 100),Z6138,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R (R (R Z3261 u95 95) u125 125) u128 128),(R Z7791 u95 95),(R (R (R Z3261 u95 95) u125 125) u128 128),(R (R (R Z3261 u95 95) u125 125) u128 128)⟩⟩,⟨⟨Z758,Z4659,Z758,Z758⟩,⟨(R Z1817 u115 115),(R Z5378 u90 90),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨Z2446,(R Z6554 u28 28),Z2446,Z2446⟩,Z3517⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3778,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1053,(R Z5019 u78 78),Z1053,Z1053⟩,⟨(R u7 Z1997 7),Z5741,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2803 126),Z6896,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4092 u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1231 u84 84),(R (R Z5097 u84 84) u115 115),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2185,Z5857,Z2185,Z2185⟩,⟨(R u121 Z2957 121),Z7420,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4305 u90 90),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u1 Z1674 1),Z5279,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2321 u61 61),Z6234,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3353⟩,⟨⟨(R u1 Z819 1),Z4730,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z5394 u90 90),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨Z2481,Z6674,Z2481,Z2481⟩,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3611,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z843 65),(R (R Z4911 u78 78) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1866 100),(R Z5399 u90 90),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2489,Z6714,Z2489,Z2489⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z3786,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R u93 Z1067 93),(R (R Z5024 u78 78) u115 115),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u71 Z2016 71),Z5750,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z2813 126),Z6924,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4099 u78 78),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1251 57),(R Z5147 u84 84),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2194,(R Z5865 u115 115),Z2194,Z2194⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7497,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z592 76),(R Z4310 u90 90),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u65 Z1695 65),Z5285,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2330,Z6306,Z2330,Z2330⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3665,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z882,(R Z4931 u78 78),Z882,Z882⟩,⟨Z1911,(R Z5415 u90 90),Z1911,Z1911⟩,⟨(R u121 Z2541 121),Z6759,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z292,Z3830,Z292,Z292⟩,⟨Z1108,(R Z5040 u78 78),Z1108,Z1108⟩,⟨(R Z2055 u36 36),(R Z5781 u115 115),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2842,(R Z6998 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4126 u84 84) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1369,(R Z5176 u84 84),Z1369,Z1369⟩,⟨Z2232,Z5998,Z2232,Z2232⟩,⟨(R u121 Z3048 121),Z7584,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z653,Z4556,Z653,Z653⟩,⟨(R u100 Z1739 100),Z5310,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R Z2396 u78 78),Z6386,(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3424⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3713,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z922,(R (R Z4950 u78 78) u90 90),Z922,Z922⟩,⟨Z1952,Z5478,Z1952,Z1952⟩,⟨Z2632,Z6813,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z319 71),Z3880,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1141 7),(R Z5056 u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2080,Z5805,Z2080,Z2080⟩,⟨(R Z2877 u115 115),(R Z7134 u28 28),(R Z2877 u115 115),(R Z2877 u115 115)⟩⟩,⟨⟨Z493,(R Z4191 u90 90),Z493,Z493⟩,⟨(R u96 (R u76 Z1439 76) 96),(R Z5199 u90 90),(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨(R (R Z2267 u12 12) u36 36),Z6074,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R u126 Z3207 126),(R Z7693 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4602 u115 115),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1765,(R Z5367 u90 90),Z1765,Z1765⟩,⟨Z2431,Z6502,Z2431,Z2431⟩,Z3491⟩⟩,⟨⟨⟨Z88,Z3753,Z88,Z88⟩,⟨Z982,(R (R Z5007 u78 78) u115 115),Z982,Z982⟩,⟨Z1976,Z5503,Z1976,Z1976⟩,⟨(R Z2745 u61 61),Z6885,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4056 u78 78),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1201,(R (R Z5080 u84 84) u90 90),Z1201,Z1201⟩,⟨Z2136,(R Z5838 u115 115),Z2136,Z2136⟩,⟨(R u57 Z2940 57),Z7287,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4291 u90 90),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1579 u29 29),Z5220,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u76 Z2284 76),Z6174,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3323⟩,⟨⟨(R (R Z783 u12 12) u32 32),Z4683,(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R u100 Z1849 100),(R Z5383 u90 90),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2452,(R Z6582 u95 95),Z2452,Z2452⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3633,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z851 65),(R (R Z4915 u78 78) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1879,(R (R Z5403 u90 90) u115 115),Z1879,Z1879⟩,⟨(R Z2501 u128 128),Z6734,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3801,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u30 Z1078 30),(R Z5028 u78 78),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u71 Z2022 71),Z5755,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2825,Z6938,Z2825,Z2825⟩⟩,⟨⟨Z387,(R Z4106 u78 78),Z387,Z387⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5152 u84 84) u115 115),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2204,Z5870,Z2204,Z2204⟩,⟨(R u57 Z3019 57),(R Z7513 u95 95),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u76 Z596 76),Z4330,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u65 Z1703 65),Z5290,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2339,Z6330,Z2339,Z2339⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3675,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z888,(R Z4935 u78 78),Z888,Z888⟩,⟨Z1921,Z5458,Z1921,Z1921⟩,⟨Z2560,Z6782,Z2560,Z2560⟩⟩,⟨⟨(R Z297 u78 78),Z3840,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1118,(R Z5044 u78 78),Z1118,Z1118⟩,⟨(R u100 Z2061 100),Z5785,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2853,Z7067,Z2853,Z2853⟩⟩,⟨⟨Z440,(R Z4145 u84 84),Z440,Z440⟩,⟨Z1377,(R Z5182 u84 84),Z1377,Z1377⟩,⟨Z2237,Z6014,Z2237,Z2237⟩,⟨(R Z3069 u115 115),(R Z7591 u28 28),(R Z3069 u115 115),(R Z3069 u115 115)⟩⟩,⟨⟨(R u30 Z658 30),Z4564,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1744,(R Z5319 u90 90),Z1744,Z1744⟩,⟨Z2406,(R Z6410 u28 28),Z2406,Z2406⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3722,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z938,(R Z4957 u78 78),Z938,Z938⟩,⟨Z1959,Z5488,Z1959,Z1959⟩,⟨(R Z2638 u52 52),(R Z6829 u28 28),(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u71 Z324 71),Z3884,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1148 7),(R Z5063 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2093 57),Z5814,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7162,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z514 u12 12),Z4239,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),(R (R Z5203 u90 90) u115 115),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125)⟩,⟨Z2271,Z6102,Z2271,Z2271⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7743 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z725 7),Z4616,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1788 u36 36),(R Z5371 u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2435,Z6518,Z2435,Z2435⟩,Z3501⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3758,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5012 u78 78),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u7 Z1986 7),Z5708,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2761,Z6889,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4060 u78 78) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u96 Z1210 96),(R (R Z5084 u84 84) u90 90),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5844 u115 115),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7359 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4298 u90 90),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128),Z5266,(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128),(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128)⟩,⟨(R u100 (R u76 Z2288 76) 100),(R Z6194 u28 28),(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,Z3328⟩,⟨⟨(R u96 (R u76 Z801 76) 96),(R Z4706 u115 115),(R u96 (R u76 Z801 76) 96),(R u96 (R u76 Z801 76) 96)⟩,⟨(R u100 Z1853 100),(R Z5387 u90 90),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2461,Z6610,Z2461,Z2461⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3642,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z859,(R (R Z4920 u78 78) u84 84),Z859,Z859⟩,⟨Z1898,(R Z5407 u90 90),Z1898,Z1898⟩,⟨(R Z2506 u128 128),Z6743,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3808,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u30 Z1084 30),(R Z5032 u78 78),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2033,Z5766,Z2033,Z2033⟩,⟨Z2829,Z6951,Z2829,Z2829⟩⟩,⟨⟨(R u1 Z401 1),(R Z4111 u78 78),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u30 Z1305 30),(R Z5158 u84 84),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2212,Z5958,Z2212,Z2212⟩,⟨(R u57 Z3029 57),(R (R Z7522 u28 28) u95 95),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z620 u29 29),Z4358,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1718,Z5295,Z1718,Z1718⟩,⟨(R Z2346 u125 125),Z6354,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3691,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4942 u78 78) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1925,Z5466,Z1925,Z1925⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6796 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z305 7),Z3860,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1126 u94 94),(R (R Z5048 u78 78) u115 115),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u100 Z2069 100),Z5790,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2860,Z7084,Z2860,Z2860⟩⟩,⟨⟨Z460,(R Z4154 u84 84),Z460,Z460⟩,⟨(R Z1389 u95 95),(R Z5187 u84 84),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2241,Z6034,Z2241,Z2241⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7596 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u30 Z666 30),Z4582,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u100 Z1751 100),(R Z5323 u90 90),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2411,Z6426,Z2411,Z2411⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3729,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z964 u84 84),(R (R Z4961 u78 78) u115 115),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1965,(R Z5494 u115 115),Z1965,Z1965⟩,⟨(R u116 (R (R Z2714 u84 84) u115 115) 116),(R Z6843 u28 28),(R u116 (R (R Z2714 u84 84) u115 115) 116),(R u116 (R (R Z2714 u84 84) u115 115) 116)⟩⟩,⟨⟨(R u71 Z328 71),(R Z3911 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1165 71),(R (R Z5068 u84 84) u115 115),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2112 121),Z5820,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u116 Z2911 116),(R Z7217 u28 28),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4278 u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5207 u90 90),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u100 Z2276 100),Z6126,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7759 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z742 71),Z4635,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1792 100),(R Z5375 u90 90),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2441,(R Z6542 u28 28),Z2441,Z2441⟩,Z3510⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3763,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1047 u29 29),(R (R Z5016 u78 78) u115 115),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u7 Z1993 7),Z5719,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2770 u125 125),Z6893,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4086 u78 78),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u96 Z1223 96),(R Z5092 u84 84),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2175,Z5851,Z2175,Z2175⟩,⟨(R u121 Z2953 121),(R Z7413 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4302 u90 90),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u1 Z1663 1),Z5275,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6214,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3341⟩,⟨⟨Z811,Z4719,Z811,Z811⟩,⟨(R u100 Z1857 100),(R Z5391 u90 90),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6642,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3649,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z873,(R Z4927 u78 78),Z873,Z873⟩,⟨Z1903,(R (R Z5411 u90 90) u115 115),Z1903,Z1903⟩,⟨(R u57 Z2518 57),Z6750,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z268,Z3826,Z268,Z268⟩,⟨(R u30 Z1093 30),(R Z5036 u78 78),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2046,Z5777,Z2046,Z2046⟩,⟨Z2834,(R Z6993 u28 28),Z2834,Z2834⟩⟩,⟨⟨(R u65 Z421 65),(R Z4116 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1358,(R Z5164 u84 84),Z1358,Z1358⟩,⟨Z2222,Z5978,Z2222,Z2222⟩,⟨(R u57 Z3033 57),Z7557,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u93 Z637 93),Z4546,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R Z1733 u36 36),Z5302,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u126 Z2382 126),Z6370,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3707,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z915 u90 90),(R (R Z4946 u78 78) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5470,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2611,(R Z6808 u28 28),Z2611,Z2611⟩⟩,⟨⟨(R u7 Z315 7),Z3864,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1132 7),(R Z5052 u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z2073 100),Z5796,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R Z2873 u115 115),Z7100,(R Z2873 u115 115),(R Z2873 u115 115)⟩⟩,⟨⟨Z465,(R Z4173 u84 84),Z465,Z465⟩,⟨(R Z1393 u95 95),(R Z5192 u84 84),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2248,Z6050,Z2248,Z2248⟩,⟨(R u116 Z3117 116),Z7626,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u7 Z710 7),Z4590,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1755,(R Z5363 u90 90),Z1755,Z1755⟩,⟨Z2425,Z6446,Z2425,Z2425⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3737,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z969 u115 115),(R Z4965 u78 78),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1972,(R Z5499 u115 115),Z1972,Z1972⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6851 u95 95),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4050 u78 78) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1182,(R (R Z5073 u84 84) u90 90),Z1182,Z1182⟩,⟨(R u121 Z2121 121),(R Z5831 u115 115),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2920,Z7224,Z2920,Z2920⟩⟩,⟨⟨Z545,(R Z4286 u90 90),Z545,Z545⟩,⟨Z1572,Z5215,Z1572,Z1572⟩,⟨Z2280,Z6142,Z2280,Z2280⟩,⟨Z3317,Z7827,Z3317,Z3317⟩⟩,⟨⟨Z762,Z4663,Z762,Z762⟩,⟨(R u100 Z1845 100),(R Z5379 u90 90),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2448,(R Z6558 u28 28),Z2448,Z2448⟩,Z3519⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3780,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u93 Z1054 93),(R Z5020 u78 78),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u71 Z2007 71),Z5742,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z2806 126),Z6897,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4094 u78 78),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1235,(R Z5100 u84 84),Z1235,Z1235⟩,⟨Z2186,Z5858,Z2186,Z2186⟩,⟨(R u121 Z2961 121),Z7471,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4306 u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u1 Z1675 1),(R Z5280 u115 115),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2323,Z6238,Z2323,Z2323⟩,Z3355⟩,⟨⟨(R u1 Z823 1),(R (R Z4904 u78 78) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u116 (R u100 Z1861 100) 116),(R Z5395 u90 90),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨Z2482,Z6678,Z2482,Z2482⟩,Z3598⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37928 ok37928)
