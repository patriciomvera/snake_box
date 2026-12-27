import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1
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
private def s11111 : Store4 := (node (node (node (node (node (lf 286725) (lf 5570601027) (lf 105557411708939) (lf 8053981242)) (node (lf 47830836387863) (lf 13208400242012121219110) (lf 6443073560) (lf 8053899364)) (node (lf 810742502000967812) (lf 1720444884563640382) (lf 819749694074175532) (lf 810742502000967812)) (node (lf 12148170915) (lf 3391845) (lf 100062001053750) (lf 12148170915))) (node (node (lf 1237127) (lf 5167996997) (lf 6443073543) (lf 105559962189888)) (node (lf 10537361549) (lf 69826572574827) (lf 8053981208) (lf 747680004065902600)) (node (lf 58827831877675) (lf 3293449) (lf 864785692898099244) (lf 58827831877675)) (node (lf 11437512780695877238806) (lf 3424627) (lf 100063611813942) (lf 11437512780695877238806))) (node (node (lf 1187975) (lf 12618104419007622332438) (lf 9060679782) (lf 8053768268)) (node (lf 35736342749209) (lf 202317723467824) (lf 1053928081825677340) (lf 999900282413105174)) (node (lf 8707655931444491223180) (lf 3309867) (lf 94566053888044) (lf 8707655931444491223180)) (node (lf 34638576050203) (lf 3473791) (lf 105558217064506) (lf 34638576050203))) (node (node (lf 3288604689) (lf 6510338081) (lf 98961147199512) (lf 8456699980)) (node (lf 3422855203) (lf 8523800679) (lf 85768350122012) (lf 8781505959779352690736)) (node (lf 16040583343) (lf 3375425) (lf 98962892226612) (lf 16040583343)) (node (lf 106115691372719) (lf 98959939239947) (lf 6845890618) (lf 106115691372719)))) (node (node (node (lf 7158066364012550996100) (lf 1459208065340948484) (lf 9060483130) (lf 105559559340096)) (node (lf 153933775577110) (lf 1630361895557480490) (lf 8456339480) (lf 8053981284)) (node (lf 10847144907794593103878) (lf 3162371) (lf 819749696624312364) (lf 10847144907794593103878)) (node (lf 1482805) (lf 3359079) (lf 100063611666486) (lf 1482805))) (node (node (lf 221195) (lf 5436448781) (lf 8053686283) (lf 105561572802624)) (node (lf 6375596059) (lf 69826572574767) (lf 774704906270769180) (lf 1071961172301299720)) (node (lf 783720904639398026) (lf 3211535) (lf 94564845715500) (lf 783720904639398026)) (node (lf 135802505322663) (lf 3424633) (lf 1053942375477149750) (lf 135802505322663))) (node (node (lf 1433739) (lf 1654938) (lf 9060728952) (lf 7516979276)) (node (lf 53328528777241) (lf 811059) (lf 864776896133988380) (lf 1071939182068809750)) (node (lf 3288719399) (lf 3211569) (lf 94566456688684) (lf 3288719399)) (node (lf 1414162721943142426) (lf 9060171800) (lf 105560632983610) (lf 1414162721943142426))) (node (node (lf 96767761850508) (lf 6913040483) (lf 864791188308672536) (lf 7517012054)) (node (lf 8338730055520019054755) (lf 7986798647) (lf 85768752857116) (lf 122058139484230)) (node (lf 11215908654132681342992) (lf 3522881) (lf 98964502839348) (lf 11215908654132681342992)) (node (lf 105565935485086) (lf 98965106982964) (lf 8456503354) (lf 105565935485086)))) (node (node (node (lf 4630814725) (lf 1663051) (lf 9060728890) (lf 105561169952832)) (node (lf 1269787) (lf 1071986469458690250) (lf 128649974775832) (lf 128650914381926)) (node (lf 11879637157) (lf 3293443) (lf 94563100737580) (lf 11879637157)) (node (lf 20669964324) (lf 3441003) (lf 8633941017687197483062) (lf 20669964324))) (node (node (lf 1269899) (lf 7449862223) (lf 9060728918) (lf 105561572819008)) (node (lf 14966595743) (lf 16040935630) (lf 7084369465202851627036) (lf 1071957875780075532)) (node (lf 26941055131661) (lf 3178785) (lf 94566053756972) (lf 26941055131661)) (node (lf 9076626847213796245654) (lf 3539321) (lf 100063075139638) (lf 9076626847213796245654))) (node (node (lf 1695879) (lf 191321466306588) (lf 85767007469592) (lf 8053882956)) (node (lf 53330676293657) (lf 2023603) (lf 8633941003393546321948) (lf 8191210140623480274976)) (node (lf 7449468971) (lf 3522869) (lf 819754095744565300) (lf 7449468971)) (node (lf 12685058221) (lf 6442647563) (lf 6845726778) (lf 12685058221))) (node (node (lf 10403111059) (lf 15772442787) (lf 7516667928) (lf 6845923424)) (node (lf 55528357404677) (lf 25233924214) (lf 85770363469852) (lf 55528357404677)) (node (lf 12953460881) (lf 3162439) (lf 98962758172724) (lf 12953460881)) (node (lf 175926223028256) (lf 98965107114036) (lf 8053882938) (lf 175926223028256)))) (node (node (node (lf 73735) (lf 1053955576127045770) (lf 105562176880704) (lf 105559827939392)) (node (lf 1286173) (lf 1071985919098699946) (lf 6845923352) (lf 8456700006)) (node (lf 1515697) (lf 3547567) (lf 94565516656684) (lf 1515697)) (node (lf 1499191) (lf 3457393) (lf 100062269636662) (lf 1499191))) (node (node (lf 81000833945388945089052676) (lf 62128917192781) (lf 9060614240) (lf 105561572966464)) (node (lf 12819095703) (lf 62129856716849) (lf 819740902544556060) (lf 747680006079299606)) (node (lf 1351104630041640972) (lf 3211559) (lf 94566456492076) (lf 1351104630041640972)) (node (lf 12416639157) (lf 3359103) (lf 100064014680118) (lf 12416639157))) (node (node (lf 7600842271574581133446) (lf 69825364418639) (lf 1053928081825431576) (lf 128650914381900)) (node (lf 88521290514576) (lf 8523817079) (lf 1053928081825824796) (lf 999900283486847014)) (node (lf 11745452199) (lf 3359035) (lf 864790090944610356) (lf 11745452199)) (node (lf 69823350956091) (lf 9060679704) (lf 8456339514) (lf 69823350956091))) (node (node (lf 1286277) (lf 1603336999258325028) (lf 1053947873035026456) (lf 128650914381920)) (node (lf 12148056227) (lf 2105533) (lf 85770363600924) (lf 12148056227)) (node (lf 3959857203) (lf 3318163) (lf 98964100350004) (lf 3959857203)) (node (lf 9445602264933595545760) (lf 100062001020935) (lf 8053899322) (lf 9445602264933595545760))))) (node (node (node (node (lf 548869) (lf 15235375299) (lf 5100748811) (lf 8456634426)) (node (lf 47832447000599) (lf 1925227) (lf 6845726744) (lf 8456552548)) (node (lf 56628540137507) (lf 1720444884563509310) (lf 7084369473998944649260) (lf 56628540137507)) (node (lf 12282388643) (lf 3424613) (lf 100062269489206) (lf 12282388643))) (node (node (lf 1368199) (lf 42336231399437) (lf 6443073547) (lf 1053947873035321408)) (node (lf 846764701413228684) (lf 69826572574823) (lf 8456634392) (lf 999881586956746760)) (node (lf 90067113590792198824411146) (lf 3178765) (lf 864785693166534700) (lf 90067113590792198824411146)) (node (lf 135802505339063) (lf 3252619) (lf 100063611895862) (lf 135802505339063))) (node (node (lf 1302673) (lf 1818826) (lf 9060728934) (lf 8456421452)) (node (lf 53328528793625) (lf 974947) (lf 85769423634460) (lf 1071957876451164182)) (node (lf 8707709976289488486540) (lf 3391789) (lf 94566456541228) (lf 8707709976289488486540)) (node (lf 1414164371814629418) (lf 3539327) (lf 105559559241786) (lf 1414164371814629418))) (node (node (lf 5436088337) (lf 6510223393) (lf 98962489376792) (lf 128649974775894)) (node (lf 2886000675) (lf 8523800663) (lf 85768752775196) (lf 1071961177267748926)) (node (lf 1450033) (lf 3408193) (lf 1053941275965358132) (lf 1450033)) (node (lf 106115691372703) (lf 864790088797028363) (lf 128649974775866) (lf 106115691372703)))) (node (node (node (lf 2483101701) (lf 56630687883331) (lf 6442926091) (lf 105559827775552)) (node (lf 153933305790472) (lf 131407546245347) (lf 6443155480) (lf 8456634468)) (node (lf 11745419427) (lf 3187075) (lf 819749697026965548) (lf 11745419427)) (node (lf 169328347856932) (lf 3424615) (lf 864791189114060854) (lf 169328347856932))) (node (node (lf 352267) (lf 5436465223) (lf 9060728908) (lf 1053947873035337792)) (node (lf 6375858207) (lf 69826438324327) (lf 810733699934355484) (lf 101164465553420)) (node (lf 1053937981793255562) (lf 3244303) (lf 94565516804140) (lf 1053937981793255562)) (node (lf 7010591510958326464662) (lf 3449251) (lf 100063075106870) (lf 7010591510958326464662))) (node (node (lf 1695883) (lf 794701) (lf 8456699915) (lf 8053850188)) (node (lf 53330676293661) (lf 679987) (lf 864776896805077020) (lf 8191102054232423186464)) (node (lf 4228259887) (lf 3375413) (lf 819754093328646196) (lf 4228259887)) (node (lf 12953559221) (lf 105562176487448) (lf 105561169854522) (lf 12953559221))) (node (node (lf 5570256915) (lf 7181475939) (lf 100064014286872) (lf 8456552534)) (node (lf 1351717) (lf 7986667575) (lf 1053928081825988636) (lf 111063023091786)) (node (lf 11216124826914795126800) (lf 3547567) (lf 98962489655348) (lf 11216124826914795126800)) (node (lf 105015575691422) (lf 98962489376779) (lf 6845923386) (lf 105015575691422)))) (node (node (node (lf 1155205) (lf 129206509461699) (lf 105562176667712) (lf 105561572606016)) (node (lf 10671595675) (lf 1071986469458690218) (lf 7516979224) (lf 128651317035110)) (node (lf 1368229) (lf 3318163) (lf 94564442914860) (lf 1368229)) (node (lf 12685058227) (lf 3457387) (lf 864791191529979958) (lf 12685058227))) (node (node (lf 1400971) (lf 14966972619) (lf 9060515936) (lf 1053947873974894656)) (node (lf 10671579287) (lf 16040935598) (lf 819740899189112860) (lf 6125039690877872898070)) (node (lf 26941055082509) (lf 3195173) (lf 94564845879340) (lf 26941055082509)) (node (lf 9076653869361651826838) (lf 3187075) (lf 100064014663734) (lf 9076653869361651826838))) (node (node (lf 1433759) (lf 1826911) (lf 85768349646872) (lf 8456536140)) (node (lf 87046200935750735069642768) (lf 1859763) (lf 864776898818342940) (lf 999887084515262496)) (node (lf 4228243495) (lf 3359031) (lf 98961147248692) (lf 4228243495)) (node (lf 12684992669) (lf 9328918552) (lf 128649974612026) (lf 12684992669))) (node (node (lf 12013756563) (lf 128658095751330) (lf 8456192024) (lf 8053882976)) (node (lf 55528894275589) (lf 25233924214) (lf 85768752889884) (lf 55528894275589)) (node (lf 864788446912544912) (lf 3293511) (lf 98962892390452) (lf 864788446912544912)) (node (lf 175926222913568) (lf 98965107179572) (lf 8456536122) (lf 175926222913568)))) (node (node (node (lf 188423) (lf 44535388921925) (lf 105562176946240) (lf 105559962157120)) (node (lf 2214830107) (lf 15906726061) (lf 7517011992) (lf 128650914431082)) (node (lf 101166882275492) (lf 3383707) (lf 94566053527596) (lf 101166882275492)) (node (lf 34638307581975) (lf 3482023) (lf 100062403854390) (lf 34638307581975))) (node (node (lf 95118293049477) (lf 62128917192721) (lf 9060679776) (lf 6443155532)) (node (lf 14966579351) (lf 202317723713616) (lf 864776894657544220) (lf 747680006213517334)) (node (lf 97318390292645) (lf 3227943) (lf 94566053871660) (lf 97318390292645)) (node (lf 12953526455) (lf 3383707) (lf 100063612108854) (lf 12953526455))) (node (node (lf 3288473613) (lf 69825364418591) (lf 94564442800152) (lf 128651317035084)) (node (lf 105563922088080) (lf 8121147495) (lf 85769423781916) (lf 8781505954281794551846)) (node (lf 12819226795) (lf 3391803) (lf 98961818484788) (lf 12819226795)) (node (lf 69823350956087) (lf 85770967285788) (lf 6443155514) (lf 69823350956087))) (node (node (lf 1482909) (lf 56631493189671) (lf 105560632983576) (lf 8053981280)) (node (lf 12148121765) (lf 1941693) (lf 6715425585324827770924) (lf 12148121765)) (node (lf 3557187603) (lf 3490145) (lf 98964503003188) (lf 3557187603)) (node (lf 9445602264933327044768) (lf 100064618610742) (lf 8456552506) (lf 9445602264933327044768))))) (node (node (node (node (lf 548899) (lf 15168258243) (lf 9060401210) (lf 8456699962)) (node (lf 86871553228934) (lf 1630363545429098570) (lf 7516815384) (lf 128650377511012)) (node (lf 56628540203047) (lf 1720444884026638398) (lf 819749695282135084) (lf 56628540203047)) (node (lf 12282388627) (lf 3457381) (lf 100062403706934) (lf 12282388627))) (node (node (lf 1188959098322862084) (lf 5436448837) (lf 6845726731) (lf 105560633278528)) (node (lf 4228128799) (lf 62129856897103) (lf 8456699928) (lf 999887084514967560)) (node (lf 90068884478223274941366282) (lf 3326221) (lf 864785694508711980) (lf 90068884478223274941366282)) (node (lf 105015642841255) (lf 3375481) (lf 100062269800502) (lf 105015642841255))) (node (node (lf 1433745) (lf 1818778) (lf 9060679792) (lf 6711672908)) (node (lf 18143888220177) (lf 974899) (lf 85770363158556) (lf 82468741365782)) (node (lf 8707709976289488437388) (lf 3457325) (lf 94566053969964) (lf 8707709976289488437388)) (node (lf 1414164371814629402) (lf 9060483083) (lf 105559827677242) (lf 1414164371814629402))) (node (node (lf 5436219409) (lf 1585320401457250336) (lf 98962757812248) (lf 8053850198)) (node (lf 11476967587) (lf 8523800631) (lf 1053928081825906716) (lf 111063023042628)) (node (lf 62126769446957) (lf 3440961) (lf 98963563315252) (lf 62126769446957)) (node (lf 105565935550638) (lf 98961147199499) (lf 7516979258) (lf 105565935550638)))) (node (node (node (lf 4630585349) (lf 56630687948871) (lf 6711361547) (lf 1053947873035124800)) (node (lf 1261025489527685128) (lf 131407411962027) (lf 6711672856) (lf 8456700004)) (node (lf 12282290339) (lf 3195139) (lf 819749698637578284) (lf 12282290339)) (node (lf 20669964338) (lf 3457383) (lf 864791190724673590) (lf 20669964338))) (node (node (lf 614411) (lf 6376005711) (lf 9060483158) (lf 105560633294912)) (node (lf 10805829787) (lf 61030076833871) (lf 810733701276532764) (lf 909828289194442764)) (node (lf 1417261) (lf 3293455) (lf 94566053675052) (lf 1417261)) (node (lf 9076653869361651925158) (lf 3473785) (lf 100063611977782) (lf 9076653869361651925158))) (node (node (lf 1302663) (lf 794653) (lf 774704900767711256) (lf 8456503372)) (node (lf 35736342700049) (lf 1666396739890462770) (lf 864776897073512476) (lf 999900283084193824)) (node (lf 7449485359) (lf 3391797) (lf 819754094670823476) (lf 7449485359)) (node (lf 12953559213) (lf 6442647559) (lf 6443073594) (lf 12953559213))) (node (node (lf 1237139) (lf 7181492323) (lf 105557411708952) (lf 8053981270)) (node (lf 55528894275619) (lf 2023606) (lf 85769423945756) (lf 1071978769453793374)) (node (lf 12953460911) (lf 3178821) (lf 98962758090804) (lf 12953460911)) (node (lf 1581121) (lf 98962757812235) (lf 128649974808634) (lf 1581121)))) (node (node (node (lf 1351813) (lf 15772278987) (lf 105562176749632) (lf 105559962075200)) (node (lf 10537361555) (lf 1071986469458493610) (lf 8053850136) (lf 8053981286)) (node (lf 1450151) (lf 3482023) (lf 94564711350316) (lf 1450151)) (node (lf 12148170917) (lf 3375473) (lf 864791192066850870) (lf 12148170917))) (node (node (lf 1663115) (lf 16040714443) (lf 9060532320) (lf 105561170247744)) (node (lf 12819095707) (lf 131407344681134) (lf 819740900531290140) (lf 8191075027137100775446)) (node (lf 1351106279510458404) (lf 3309861) (lf 94565516967980) (lf 1351106279510458404)) (node (lf 9076653868811560468630) (lf 3219847) (lf 100063075156022) (lf 9076653868811560468630))) (node (node (lf 1695903) (lf 69825498701911) (lf 85768618082328) (lf 128649974825036)) (node (lf 106113677910173) (lf 16510632114) (lf 85767678951452) (lf 999887084515278880)) (node (lf 7449600047) (lf 3424567) (lf 98962489425972) (lf 7449600047)) (node (lf 1564735) (lf 9060532248) (lf 7516815418) (lf 1564735))) (node (node (lf 1286291) (lf 195719848542276) (lf 105559559241752) (lf 8456536160)) (node (lf 10773132750418740527108) (lf 3080313) (lf 85769423978524) (lf 10773132750418740527108)) (node (lf 1466419) (lf 3359063) (lf 1053941275965521972) (lf 1466419)) (node (lf 141300197744817) (lf 98965107228724) (lf 128649974825018) (lf 141300197744817)))) (node (node (node (lf 319495) (lf 5436448843) (lf 105562176995392) (lf 1053947873035288640)) (node (lf 2214830093) (lf 15906717868) (lf 8053882904) (lf 128651317149802)) (node (lf 1400875) (lf 3178761) (lf 94566456180780) (lf 1400875)) (node (lf 11437512784544503578662) (lf 3359091) (lf 1053942375476985910) (lf 11437512784544503578662))) (node (node (lf 774698310208405636) (lf 5839151123) (lf 8053850123) (lf 6845808716)) (node (lf 14966841503) (lf 202317723713584) (lf 85767007715356) (lf 792716002487304214)) (node (lf 6936768500368374268044) (lf 3309863) (lf 94566456524844) (lf 6936768500368374268044)) (node (lf 12953526453) (lf 3408255) (lf 100064014762038) (lf 12953526453))) (node (node (lf 3288473609) (lf 14966964382) (lf 94566053412888) (lf 8053981260)) (node (lf 2617548835) (lf 8121147479) (lf 85769960652828) (lf 1071957877793341482)) (node (lf 16040452267) (lf 3473723) (lf 98962489573428) (lf 16040452267)) (node (lf 69823216705591) (lf 85770967449628) (lf 8053768250) (lf 69823216705591))) (node (node (lf 1482885) (lf 61029808136231) (lf 105561572507672) (lf 8456634464)) (node (lf 11611185285) (lf 17181802684) (lf 810742497772208172) (lf 11611185285)) (node (lf 3959873587) (lf 3514795) (lf 98962892423220) (lf 3959873587)) (node (lf 9445602263833815416992) (lf 100064618659894) (lf 128650377510970) (lf 9445602263833815416992))))) (node (node (node (node (lf 77978150488493595035746308) (lf 55530505150531) (lf 6442926087) (lf 105558888251456)) (node (lf 18143619768329) (lf 1630363545429098538) (lf 8053686296) (lf 128651317035108)) (node (lf 10846928735012479320070) (lf 2105536) (lf 819749695953223724) (lf 10846928735012479320070)) (node (lf 819754100241744018) (lf 3539301) (lf 100063074795574) (lf 819754100241744018))) (node (node (lf 106507) (lf 44535388872717) (lf 9329049676) (lf 105561170149440)) (node (lf 6375612447) (lf 69826572574799) (lf 774704904257503260) (lf 130854232637448)) (node (lf 129204227498147) (lf 3162383) (lf 864785694911365164) (lf 129204227498147)) (node (lf 105015642742935) (lf 3408249) (lf 100062404018230) (lf 105015642742935))) (node (node (lf 1695889) (lf 14899822746) (lf 8456699911) (lf 128649974775884)) (node (lf 35736342732825) (lf 811091) (lf 864776895462899740) (lf 999881586957139990)) (node (lf 3288719403) (lf 3178801) (lf 94566456623148) (lf 3288719403)) (node (lf 1414164371814563866) (lf 9060679691) (lf 105559961894970) (lf 1414164371814563866))) (node (node (lf 11879587985) (lf 1859683) (lf 100059450884120) (lf 6845923414)) (node (lf 11476983971) (lf 7986798679) (lf 85768618639388) (lf 12348686404)) (node (lf 62126769446929) (lf 3473729) (lf 98964100186164) (lf 62126769446929)) (node (lf 105565935550622) (lf 98962489376775) (lf 8053850170) (lf 105565935550622)))) (node (node (node (lf 2483134469) (lf 12027736546106338197510) (lf 9060679738) (lf 105560633081920)) (node (lf 153933775577096) (lf 131407411765419) (lf 6845890584) (lf 128650377511014)) (node (lf 819750800901554310) (lf 3227907) (lf 864785690750566444) (lf 819750800901554310)) (node (lf 169328347856932) (lf 3391851) (lf 864791190858891318) (lf 169328347856932))) (node (node (lf 1155211) (lf 7449731143) (lf 9060679766) (lf 105561170165824)) (node (lf 10805829783) (lf 61030076833839) (lf 819740897981153308) (lf 101164465651724)) (node (lf 26941055131685) (lf 3490073) (lf 94566456328236) (lf 26941055131685)) (node (lf 9076653869361651925142) (lf 3506553) (lf 1053942375477182518) (lf 9076653869361651925142))) (node (node (lf 1433735) (lf 630813) (lf 864776894657298456) (lf 6845923404)) (node (lf 53328528744465) (lf 2023651) (lf 864776897207730204) (lf 1071957877122252832)) (node (lf 3154468903) (lf 3473717) (lf 819754095073476660) (lf 3154468903)) (node (lf 12953559197) (lf 9060483096) (lf 6711509050) (lf 12953559197))) (node (node (lf 1269907) (lf 15772442819) (lf 6442926104) (lf 8456699990)) (node (lf 55528894341157) (lf 25233924214) (lf 85769960816668) (lf 55528894341157)) (node (lf 12953460909) (lf 3293509) (lf 98962892308532) (lf 12953460909)) (node (lf 175926223028272) (lf 98965107032116) (lf 7517012026) (lf 175926223028272)))) (node (node (node (lf 1105927) (lf 15772246211) (lf 105562176798784) (lf 105560633163840)) (node (lf 711654513434574986) (lf 1062978719843958954) (lf 8456503320) (lf 8456634470)) (node (lf 1515687) (lf 3514795) (lf 94564845568044) (lf 1515687)) (node (lf 846777897163571364) (lf 3408241) (lf 100062001201206) (lf 846777897163571364))) (node (node (lf 80999653353768227677749252) (lf 16040845519) (lf 6845890571) (lf 105561572900928)) (node (lf 14966579355) (lf 16040706222) (lf 819740901605031964) (lf 828753600967917590)) (node (lf 1351106279510458380) (lf 3162407) (lf 94566053838892) (lf 1351106279510458380)) (node (lf 106115288719541) (lf 3416479) (lf 100063612026934) (lf 106115288719541))) (node (node (lf 1695919) (lf 69825498701903) (lf 85768752300056) (lf 8053899340)) (node (lf 106113677893777) (lf 2023543) (lf 85768618475548) (lf 8781505953182282924068)) (node (lf 11879702699) (lf 3522871) (lf 864790089602433076) (lf 11879702699)) (node (lf 35738356244535) (lf 9060614168) (lf 8053686330) (lf 35738356244535))) (node (node (lf 1482899) (lf 195719848542244) (lf 105559961894936) (lf 8053899360)) (node (lf 11611185315) (lf 2105581) (lf 85770363502620) (lf 11611185315)) (node (lf 3691421747) (lf 3342685) (lf 98963563479092) (lf 3691421747)) (node (lf 7121298999747529801888) (lf 98964502642699) (lf 7517028410) (lf 7121298999747529801888)))) (node (node (node (lf 581639) (lf 44535388921869) (lf 9060401228) (lf 105561170116672)) (node (lf 10805813403) (lf 62129856929895) (lf 8053899288) (lf 8456700016)) (node (lf 32438613270563) (lf 3211529) (lf 864785691555921964) (lf 32438613270563)) (node (lf 11437512784544503578646) (lf 3391859) (lf 100063074943030) (lf 11437512784544503578646))) (node (node (lf 81605370723245044590002182) (lf 52232641470535) (lf 9060728928) (lf 128649974693964)) (node (lf 18144022470681) (lf 1657386792661942320) (lf 85768349892636) (lf 101165136658454)) (node (lf 8707709976289488486564) (lf 3195179) (lf 1053936877919060012) (lf 8707709976289488486564)) (node (lf 105565532897460) (lf 3441023) (lf 100064014827574) (lf 105565532897460))) (node (node (lf 5435957257) (lf 6510338129) (lf 94566456066072) (lf 8456634444)) (node (lf 2885984291) (lf 8121147447) (lf 85770363306012) (lf 1071957878195994672)) (node (lf 12819226791) (lf 3350935) (lf 98962758008884) (lf 12819226791)) (node (lf 69823216672815) (lf 94564442800135) (lf 6711672890) (lf 69823216672815))) (node (node (lf 47830433718291) (lf 13208400242012121219142) (lf 5771984920) (lf 8456700000)) (node (lf 12148056197) (lf 1720444884563640414) (lf 810742499382820908) (lf 12148056197)) (node (lf 12282405043) (lf 3375461) (lf 100060658876470) (lf 12282405043)) (node (lf 4765294659) (lf 100064618741814) (lf 128651317035066) (lf 4765294659))))))
set_option maxRecDepth 524288 in
private def p11111 : Prog := (q (q (ReplayFast.packedGroup 6 0x13a226ec4f109ba092c27744f1849e093432544d789e2092c12684d6898f131c304824f0995131e125824d098d13c6322824f09cd137e26f864d049e13c226fc24b049a137a256c6750496194a255c4ab0aba093c25644ab8496093425546f985561cfc37c815687470e8c161474785560b8417f471f82ee1c7a3a2c25505fd0c4618883a48e8709a416d86fc8e8305dc17482cc8e2b03bc38a86f28e7f09b4155828484e7080c139471582ee1c52393c0cb018e12320e6c1cd0e4d1cc639882f288b3032c22c473d837606aa39dc1d707311cb639682f28e7309b416d871e8e23076438e871103650dfe1bf871a864f0b6c19384ba8e6f1ccc0acc159077d1cd615181e68e670b8415182fe8e631c5c1d3472f86ca0bc2394c2a105651c9e0b7814487530a840f34301868a0f04180415987521c72095c2a302ad039e073815902550ed60ee83730e520c02165c2cb03190ad60ae82b487270b941c940e385c2038a1d9c01d0769069e00583b2815f02bc04240b98172069a0fbc15903ed19562068383805200ac1c1413981de04e21f2c3eb04960f92193c32705e5000e02e80018002000a18dc2e705ba0b8c34c4153812e09dc1358654820f03740a98106816f02dc03742b385b20c6a158c2b100ae0aca162c2db04d20b14178431b86360bfa391c16503e50dc606e810681c70a8c13f401f81c6007a1a4c3710e390c36186834882d70b7c0b587128e3f0bbc16683a48e2f0d340c8470d809a010406d46ff85b20bfa0c5c1d90e4500e61a6818a800b09a413a4001800a000401c46fb81220912084c2e105461c32001c003021116be38b81f0834f057c0d3438584060b521a7c0a100dd0cde1c282f4858b0e9c1c08274858709ac13a418f831e0ccc13b82c305920cda0c7c34f075a063c16282f086ef09ac1bb828489770a7c1368284848f00d40188246886f1bdc1804425856e0a621d0c1dd03cd0d761d3834d07710bae17583a0839304840e48287068a0d7218cc26b04ed067e18c819e87770bcc18cc31907610ede01a80310491086600e80dd04310ed60a980ab06550ece06e80f482af0b84180406780ce02c402c413b82ae04ec072812886e30dc41d243ab84d61bf21d1c6fb05e10e7615e839b862a0eb21ccc3850de50c7e134826d0b5d0be617c831e824b051c06f812f02490e4e0ee8726812f09a413b406f80de025a1c6c2a106010dde13a837707210e2e0ec81c68713094c122437d86fa10da1c2c36503e10e0e0bc81c8805b00b4015828886fb092c212432787520e42144c26b051100e601c8327004901ce039809686f701bc056809f012d056e09780df02b50c7618e8024861702f412e413384e204ca168c17f032d06ce0bc81c281a70dac069416182c20ada0a0c29b027d04f60a082fb0279056e0a3815b024906ae0d582d10365007e00e83988007007c001420f829e0c2a012c0190049041e00e8106824b00ac0924039803e083a013c02700710cbe1d5832e86f30eac1c5435587560d521bbc3ab07050d0e1db834286130e8c184436b87661cba10cc3b304310da61b5836886a30dac1a8435f86fa0dea1a2c39b07250cd61cd838c86670e6c1c242cd87760b32188c3bb071109461af8250861f0de419a42f9876a0be2186c3b506650b361ce82cc84a30ddc12840078622001a184c30f000d0be6186800684330c2400341fb806a0862087c023021d04ae019812a825300cc09441f780661bfa042c0210109025e0188096826709bc004405b87360d1201bc1fb05f207da007c02700b604cc0078036867b001c38f833c8213007408444af895e076c25d433182da0162193c3310639069e0d381ea807f00fc19383b3063a0092397c327007d0e661cc8108873f0edc1cf82cc86830de41a0472d86ca07ca091c02b02451cae0ec81ee8e530ef41adc3b706b50d961d483648e3f0de418843a987560ea2196c32d007d1c6e0bc818c86b307bc38d83588e2b1c7c0c5430385c6095418143b982f2062a1bfc2d902d50dce0be81dd03890dc61dd83b90e450cfe0bc83708653049401f8329067d0cee1d1833a86e3062c38a81c486730eec1ac4337831605ae38f82f082b70cfc0ad816a86271bdc1bf430b805600740718371024a0ce41da833e80070cdc19e830b06260c741b9800286570cac01f4003800600921b8c0e30211056e1da83488007000c107403d805e00f20a1c143028a00cc0ad80e502550cc61d9837086530ed419440d38662034a37cc3bd071f0edc1c74399867a00fc189832c868f05a401f834707660c9a1abc3c1057a0c5618a839883cf0b6437c41e583ce014c0f2431986320d5a38ac71506b11c9e38c831b86360ee2392c2db05dd1c8e16c83028e231c441ac472185e6063438fc3a7069b0edc1a6431b86360e94179471d85b20bca38dc31b06c11c6617283028e2f0d841a9c3bb06a51c561dd834a8e2705dc0c643a18106067a197c3a105990c5e18b832e8e230eec1d2437587760dd2387c167019a07ca1b6c209000e0db41d983088e1b0bfc15d870b87720eec1ca4709837a1c1e0e581968e0b011c02a80d88e07012c02880088e03073c17e46ff81ce04a237ec2f104ee1bee1d38381876e0e0237cc2f106020e9437bc3bb07711bd616e82f28de70b7c17946f182ca0b02377c17d03ae070a09ac1650269) (q (ReplayFast.packedGroup 6 0x84437c422d853e0aea028c71d074e0d6c028419f83ba05f4041819e841708b4055836a829b01840a641c5838a082c0ed81dd08d9098e15882b7046a0a5a12bc30f064105360a6832a817702ec122401f8056007a0c6c18d0bf6075c2dc42418b6618a40eb85f2847b08f42c681dd0b8908f60ed81d90b0508be0c681db03b2161210cc2190a06143c0ee852684331d9428681d70a39082e0e2847308f907160e2846a83d3177429041c588ce11a20dfc3690e5506e615b8294836f012c0248035006610920dac24b049e12fa0b0c23502c105a6087811a828f09ac178812f874e03841d240b7849202dc12140df80f6093c229405d80ba051c06f800b025e05a418680f4834707740be81c2834306e4168419b804212920c6c6310b8e07742c741758dde075c1ac4155839e028a083c211048502ce0be81c480e313a422b80d1099d007603880b28037006c00e81a081b70a9c12b82fe80ff0a8c1d0405f85420e8c21b821b057501460ee83730692013e0488388809b08b405582628083078c01b40178396005a01fc2170485008e1a883b8804304ac1898096802f06dc168400d803200fa001c28f056900060468041009e1bd41d286f700020fd412a83ef0e660fc2000c041009e003400b80010006023437a83a50dee090412a873300420ffa001c08d00a2013412e83fd03761c3422182dd0046095420b800307a9008637a83a50dee0e9c1a6802300420c0c0ea81b502ea0632000c17700fe0104046804f04aa1bd41d286f700a2013412e802100020f5439983d680031bd41d286f70606077c12a82b3075e0d7c18b835305ba020c0d086a30d8e08f4117800100be033c132407f8482023200bc08d0dea0e9437b8051009a097403f8017048101fe0468051009a097412086f5074a1bdc011802104aa0c0c37486d903aa08f40d583fc802f008c12a80170605013e13d808c808302340f4844907e6103c38d834b0dee11043998444802f066c36c400d801a013c0aa827900a2013412e841b011a005c36a80d107b1005e027870c801b013c0aa827900a2013412e841b011a0104011800d07b2036c06886ca801b013c0aa8279057e0144026825d0892106c1f983c7011a0104010801707b2036c06886a50d6a1b3410c808300fe06fc1de81a3069a110436886d30322082c0068106857f0554217427982aa07a40464155809e09e4209804f04f205540468255083909e6046815504c2023416b82f307620da40f8824b057e09e421842bf811a055412a842a820b0414140427983b210120aac279009a0afc027804101b60b5c04682b300a2013412e80230006105c151841880070d24159815501a21b2c36a86a50e5a08bc11e8002857f09e402783cb069207641e4427985ae0bcc1d3834d07ea1c6c208404f811a09041768279009e008c010873d03aa0d2215cc24d04960f6a13ec179038909e6046827904f7092c20f4279811a0954120c24b085508f613e82b2833700840cd86c084330b5c17f827d0881013e02781bb05d9013e0468051009e0134222825d089207a422082b705461bb20f4c44904aa10ba046c42d011a10d2081c2d3059e06c2046c08d07f610ec16e82f1074e0e04219809701d607a408183e883d3013c0268023004206e40bf81ab0e1207a2081c43b05e20e9c13483a5081203861a6817905960b32046c08d01060f3a046c2b9011a05f4204408d886a090410580e104fa09ec15c8103079e10ec16e82ef075e0c5c1d68315074e0e041cf823d01160864046805d057e10e2046c3c5002e023210cc3c5002e017c046c08d05f2003413c8432811b002c10c831c80bf017c031808c85730cf421a424188760b7417783a506ea0eb419a80210d7e090408c82c70d7a1b1421c82b904fd0cf61fd843b05ba0bbc1d28375074e0d34070843f067a06e41f483bb059609021ddc3fb0876038421f833d0376105413e81e703b2102219ec02300421afc0d5827d0ec10386010802308760b7435b802300420f3c35d86a1009a010435c81ff001a03841f481bd00f6105406d83dd018e1aca070c3cf0042008c350843b078a01340208017067a0fec0dd841501b61acc3988721019a03840bd82f985f2009219ec17707760682083c0dd067a041a057c06d015d19ae0e882fc88cf076423345218ebe18e218dc31b0cd5147e28f824b0a411d960ed81d90a011d8e04a82448ec307540f340b3816602123a6c74d04911d7e30281d70b7d1d760ec81f0833f0b640cf871c8bbb1d743af41858bce09542ee418383060614004475f8b9607742ca447383ae11ca3aec1db03b216221aec35d0e391d6e0ec812a8cd70b6c335471f83b6079a21bc26b05090e56077818e84c7052c032834682b3056418141f382ca1bc413181f285bf0b7c38f4301886e0e52143c30104d60a1a3acc34d05960e7a1b3c1650de20d9c0f7475781de025a023c04704b90d9e18a83668eab0a84322475384aa1cca3a8c16505790e6e304839b0e491d3e0bb82df03391d36119825c8e970b6416f82db0b711d26136829f050d1bfe12585688ac7092c2b146fd82ca07ba33ac2050011198612586608cbb092c32e464d84961962325c2a10dfd19161ce871c8c130a8c15d44f1825e0af201cc0ef05b21c7437e83a7059200e226cc4f1049a092c26c44f18c8e093c27544ef8496) (ReplayFast.packedGroup 6 0x2da022c07b0089013613780550e060ada022c077037a019c02281cb018a0134042c1e3016a032a026c085035604440268036810b0b3c0578085006e07e4029816302760322062c045037a019c0ca80c503c6021408981b0818b031405781ae80cf01ec03340cb8e9a0912033c2ed076e011407c8277032a0b5410180b6809b0dec0588244808b06f438380170302013408d807b0089013603d816d076e0134382837b00ce0912026c1bd0e0e005c0e5816d02de060409482d3019607e4120804c819705b40b180c985ee01c426c831309ba1d5426f40c5835a044401b404582be011408740c18bde1a2c24d85b1033e19a205fc217040901160228036817b0a6c0e6408984ae069a038c263052501561498295006a04ca022c04500a60362026c245017a0c2c02b81ea805b0c44178400d85421d541d4864b009a0aea003c00d000e16a4125859c800f001c006834a800f01ec02a800d0e960bbc1d68315074e0e9419e80070306153c27d83370aa1001e096800d06e61d2c17783a707020b0c18c801104d600341c7834d00e203b409782cb0e7205ec1b2802d07f2165c1038221000e10dc1448341055e048a038c00d0e960bbc1d68315074e0e3c2a582970aa10156006874b0b1e164418f82ef074e0e042c682c3075a0c541c7858f0b160a5c2c9400d801a01ec044807104ce015419c408980e200343a5807b01120bbc1d78317075a0cd41d3838f070202fc1368105041a07ec06084650ae203440a740c186320b0c01680110182030e231824b08c102fe0b580550665022617782f904da07ec2b5824b0ab501c6006874b05de0e9c1a6807b0e260c12006c74b00e2031404480c906b20bbc1d68335041a04141d78317074e0e3c1c08319058600b400880c3017e0bbc1d68335041a04141d783170019030e061844e81931324127860681130314038874b05de0ebc18b80c901121d2c17783ad066a083408283af062e0e9c1c7838106320b0c016801101820334229824b08a1032611984e104961352062c0c506ea1342062c0c905c61cec06584c0817f093423a400d8106053c04580bf018a0032061c0830996053c04580cf01860032066c24f049a1202060c083029e022c06080cd0019083613682ad041a09fa119c24f049a18ea082c26d055e0412065c14f049a1242064c4e5049a198a038c23300e2133c23b814f0192186a038c23300e2053c065845682d705ac2be42f98ade015433341fb874e0d341d282cb0e81006600c82f883070e5413585070a020b74070405585ea0e9c1a6826b030500f605b81fb00aa01bc01e437789a6093c309427b83b209ea1bac24d0c390dae0b2872a85d70774175408981120daa1b9c5a70496166a11ac2a104690dae246824d08a90226041836b09ce1334068808886d7093430c87270111004e0218012845f092c242418d845e06320e4c26d039102d605a806e86cb092c2bf435f8a5e092c29c434b869612cc12584b486b3182c12784cc86af093c27743518ca6093c27b434b849a093c2cb40938126177a19ec5a50496166219cc5590496155a199c57304961582198c24b0aed08ce31e824f09c5032e126848e80e301c406380cb091d0556279824f0c9d024e12585ce807b091411980b6802703540e78093002600f40aa40478086011a16fc5690573092c2bd427780fa09da083c253020d099e1338618826b01e409a427780ee0022133c24b0c15089e0ee86f706721c6412986fb0165088e107874e814f0a8421b401f83ba05f416c871f0de61cec1d383a507620e4c053835b06a60da411881a3033a1cac030801e837f05940df412f84d204ba10fc0c70e45086e099829c83af075c111821f04361aaa111c6e5044e1ab20ebc6af0dd6088c373418385960b7a0b8c1d701a216bc17540a382e2060a000c0010145060e0008330826b00040c140678002019a02cc00100b10026000800880b7016c199813504ee04741338292807f000401f800884130b54099c001026507fe14d82fc80db01b4042408d83fe0822000c08d000201ec15c4337853e1d4210ec21d06ed0cae0ea81aa852f0a7c14b82ba86430e041c782c3044212ea189c32109b6093432442ab86560c4c262429784360a1209ec2ab052d00be017813c84f309e40f8432b895e0c4e18984d303ba12c2028c55500a21532194c1b50b9a093425e43218496093c276431d83ae02ca189c1d903ae12e2171c3130c3a13ac0638490848302d4039423d847a090213ec1d904f908d61718744800708d4001431b85b20c6a189c31301920344268431388b211e2186c75d04f30d9438e414f810609e206bc1cf02e2035c0fe40b18162053a182c5630ae90bae0be82ea86070e741784301818e1bd41b2875c825f0b6c097872482631b7435881310dbd0aae180869505561a6a180c2a105461a4214bc6990d3e0a7c34e40878d9e1b0c04386a6814b029c052834882bb0a5c148815d056d0bce18082ba85a300ac194415f82be043a15ac2a305690b360be839e858f03bc38b426183b21c741a483b104c20da43ae42bf83b20c0a15ac3570609028e03c86748027004c051412182421d22147c1d7018e0e6213dc0c7066d09e617a8089062e0eba0e8c1d101f60682132c5450a6e08e42964249892a092c243414f8e0a097200fc14f003d070604881c10492))) (q (ReplayFast.packedGroup 6 0xbdc04f81fc803f000c06b82f7003d00fe32686788027137403c8051002605bc01e80cb012a04cc02f807902660a6c0d581e100e2049c01f401380f2004c06580950266017402fc10d0009017602881ab03c2075403c8013019602540998053005e000c020834f00ba0bdc0fa801f80e2007c08d405d839e035c0fe805902c6085412181d704a60ad432b40538cba19ea028c01d0176032a01fc07900ea04cc002402f8cc219fa013c11d03ee0cac0e3401f802a007a008c12700210096019802e803f0394080401b803e0a42006c003001900463b1803e801b003400885690bb2017417a40118496003415c82f5074e0d3438d85e8801b00440f68027025a1c740068025074a0b64125835300a605dc028801b0806174438e83a50dee0b6406d873705460e6c39a80ab060608ec0ef834680a715fc097859a80230034012824b00210096013812d004a15942cf85d500a31c741d28353074e0d6c16c81dd028e019a012c24b001b1c741d283530dee0eb418a83a706b6009c09681ed00a60094028859708461084006806b0b9901460138053004a014438e83a506a60e9c1ad812d00be16a42f1806b83ba019e09782230365017e1db805500ce03f407b805e80cf015414d83b702de073c05e813f0076049c02fc0750266061c17682d4804b1c7401283a480a71c741d286f7075a0c54013812d03da15dc1f383eb001a15dc2a6871d074a0d4c1d3835b05b215540ee817d00cd014638e83ad062a0e9c1c782d900bd009e013804f809e1bfc1ca835e809f013c2bd402780a2009c1ca871d074a092c03540278e3a0e94013824b00a501ae28882270a09014638e83a500a20e5428982270a11019e0d1807f041e0672021c04304f9018e2b681590ae101761d3805b869a1c6a02ac00309560ca41bf84de80a7089c2a9404f872a14e2026c0030955000603a8000807f091c01f4045815a0912021c04f031501061bd80ca807b035402040278a96092c2a640258b561794113867c802315a42a5855300fe1582001c07b0005002e328824b0ce5001605f80088007137400181d10009000e00180f901d6001403d804502fe002c03582d705de0e9c1d683a5071e0c5437b80250086017400880530bde13d413d849a802313cc2f584990602199a005c3b7000603e403d806704ed000e001800500f605fc02280b7042200f41c282d705de0e9c1d683a5071e0c5437b84c700160d440aa80530e7e1a12005c313016e084426f80a709b1000e022800502fe068403b82fb00fa013418d82ef036e01ec03380b704ee000c02a811d0626131c26b83a707020eb4005809700b60d5c294400b804e137c0058011061a06d4288401181a20042013c0f107620da41d68315074e0d0c0b286f10e4607cc09b8063013a08a40138251064901ae03982d480bb18942e285230c42048431140538eb60a8c3a8851480871a0c34585f30a7a0484343402585de0eac1d383b107020da404b86930d1e17d429f836b0c55007e11b815c8023031c253400b88b609342264005808a0044003813d03d2001434d86950d1218d42dd869f0c020b840ab8287077a0d6c0e0831c800b01140218011000e07a40f2813d05620624002812d01f61b5c00f800b0c71007e0228011000e010c09e81e503d20ac400280fb0dae04b40c4801f0017046408b86e10db61aa40b3800b0112009200fc045031218cc317862705c20a1c08c86e100ba1aa2002c0070009004600f807b09b900160c48005094218d42dd86010cf605c4336400583d20044302869908961a342a484470c7216fc134816506ce0ba40ba81ef023e0d8c1c0835b059a025c00280b3040203c4112806b06d900460f480af00a6026c05a82e1054604ac1348021077a0efc1e082f307020de418a8005050209fc3a88011044a037404680f5061e0dba05ac5b70a820594395822706c1026e2fc851b054604ac385875080a7014c2f8809b0a7502be31786270b2a14942e582a3025600840be83bd07820d6c18a84f10385026e0df83c2803f011400f829b060e19aa00fc74b008a007c057809b0946180c31b85bd051e01ec27c409b808a1d2c00f80af050602d406480c10e4a1d0c13c83a707620d6c1b4807b03de01840ad80c503460e2c04d84b6818b11c406384c2816b164c2e4847b033e185a057c04505e20eb41d283b1062a1bdc1b480af00f60ddc05a8219038a087c15540b583de07c40b2845f018e12a2057c0450c1204ac11e82c5044a02ba00fc74b031a031405a801e818b1d2c39780c4816b033417883b106d202d2066c5c708ee163c0cf8614819307640ed8586803f17dc2da801f0c59031631885430d2e063437e40b583de0594285801f0a2d020e33784a5010616fa021c04503ca0314021819305f601f403b82ed05aa0136138804c8007000c131810b01d102be05781dd03b61702057c57f03b2162a039c273016d0136099804d00660152021c07b0085015e33b824b0cad01361588133051a0a2c024804c80a717c434486270d1a1d6c34040478942127c0cd849c8087011c03b8043076e03ec022830701fe0bb417e821b05a9011e0ca804380860114183866b053602d2021c19700a6010c023807280a7065c0228181015e014c02b825d00e701cc12240c58562001c0f4813d0dc502d600384dc815f05cc0b44067842e) (q (ReplayFast.packedGroup 6 0x1240048747077e0d54002800f001a0024024800b076e012c0008037000e0bac01d400d8096000c009802f009200141348027000e05e400687330eb20ef2006c049005e0a8c005800d0066094c12a8245012200a40008024800f001c0268108801b00bc002829b001601240258003001a008402180ef0eae0e1c0118006801b0a8c08482bb04aa00341cb82c70031003601582550019001e0038239003500de14f8321072e08b4112821c8043006401082390071005e0bc8177002d00d601b801a805b00b4125803c801700d4125803e800b0014005404d800a0612009c0050025012e00280528093001402b402f800a00ba023c00501050116002813c808700141324041800a168a01fc0050cc900f6002861e807700142d04039800a159a01ac0050c8100b600286108057001429b4025800a16b200fc0050cdd006e00285d6802f00142c44011800a16ea006c0050a61002601f8005800a0bd41d3834d000600d2002c00500060bd41d3834d0496024c38d855e800b0bd41d3834d000600141258034800b0014004800d05ea0e9c1c08011002e03ac0a9401782de00940004011800a002414d80330035002602a82f5003e0e9437b83a7071e00140e98009060e07fc00880170c19007e002801f005a196a00fc07b0ad209ac2ec82f5074e0e9407082dd0c85002600484270c1e006e000800c8013197c38e83a50dee0e9c1ad805500f6002200bc63f0c8e0afc2e940098baa010c010400580720024002401185421ca408384368013006c00b801100720034004812f0a39005e01c8041002d006e008800d000600e427f800909f9004601c851f05ea0e9437b83a7069a000c015835f05b2006c0ec8261071a004400c401b800e092c00f401187be006c008402b8a6a151c1308518803f14441638552803703b438e83b106d20e9437b83a706b609f4388830d03161cac00d80a902a2018411882d0802f19c401c8532802b00543ad401180760062004c2a304d2066417a801f0e6e00443a181e7075a002419a83150676038c304822b00ca005c1d9400180060002014c2e50769005e01e8017074e0bd200bc04506b6005c014802b00060f841c583f6808b0d6c0224017807a0bd402380170096000c024404b874e0d6c1c1803d001a1032024c03d001a0fb200bc047074e0d6c00b80458706011200bc3a7070201241f2801701d6025c1be4049874e0d6c001865507d9011e02483a706b6000c023404985ea00f2023c3e307061002022c0070496100a01ec43d049610a201cc00300ee00e438e83ad074a0c5437b803d00f6006402280670041011601e803900f60cca01ec039009900d601e8018806700cc01a8049009606e2020c24b0a5100f638d800680770ee4003402785b6009a01bc24b000d00662b985710af215dc00c855d044a0e6c2bd4019858a15e2003c0030aaa00642c080070bbe179c00680550e2a144c016c1d3060e07fa003c5df0032001c2f340198bce179401685c30bbe000c2aa818f01e603b42e6846f080e102c2ed82dd0dea1c841d383ad075e0ec4164817b07020c5418b836904ea1c3c10382250bc20c2400c82bb0582022c04782a501020532016c3290bca06ec2f482d9007600f40f3809f03aa00b401b403d80760e24159403b85461782016c163060500461518644801f0924007822f0926003e0168497005a003c248848b0dea0e9437b864b04a6090c1088327091d003e0168497001e11bc1ae80c301be1202007c02d091a125c141848b0dea0e9437b83ad062a0e9c1a182dd07a20f34075803b03ce0bfc15d82bd04a6096c12c816302960194105832d00aa0c8c1a0809900f600440078125018604e422d403b89161bd41d8836907a20f3415382a908de00ec23a830d0e56018405280d30132015201dc3d3001a005c000402d85ea0e9437b824b08fe12243a98482804f0b84173866e80430cc42b2401f85b600b4140401b83b2079a00ac05b0779004614d81d3028a050401d80108027159c1258578801305241b84007801a001a002c535049614aa000c1bb000a00040b7801503c607d4051806d020601bc380800902760a7410a8243046e0a62004c001000a06ec00a81f502de07540f1806f0e0201d403c806d0206028c065809101420a7410a805d048604d40048253036203a416b801305e20d241d3835b004e075c2ec40138376004a00ac1bb00a1001608a80018376011408d80eb007a078c0f0806d002a040c03781cf00ea010402f80cb01220d3c000801b01ee00140a1401b86360bc41d3834d0702078c065809103aa06ec00f802103220c6403184ac8003046c07581d5008e01a402c804f0002006c0eb80f7027a01aa027c161042a04f40434045807a02e40d481a5021a078c0ea81bb008a017c03981cf00f201d40048209070a039c1588113027e032c121834f04a601c409e8349009e12b203bc39505bd01c6043813100e101ce042803c80df01bc0654045807a078c020403d837600dc039803d008901ce0dd8041006d01c622e81e708bd0086182833f0bda17d42fe80210bfd014602881aa80d7159c2eb86570a5a19640bc81c880cf182412f873280bf0bdc17d81fc808b02c4022401b8036090a02ec2130409007e03c81e30196025409981e100ba085410b80590012043400f405d83c6032c0e782430036) (ReplayFast.packedGroup 2 0x600040168035009200bc00a804a8007000c00940018006004c006804505620024024800504a60914018800104da094c1218211050a0d141e08391048a00740138017065e001c37c804d03ba004401282350081001e00f8047047e1b22002c02f001a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11111 : (runProg 5 (evenMask 217) (s11111,get4 s11111 0) p11111).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1.H3 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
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
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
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
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h64 h84 h93 h100 h102 h106 h108 h109 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u116 (R u108 (R u100 Z1852 100) 108) 116)
  have u98 := (R u116 (R u108 (R u100 Z1858 100) 108) 116)
  have u104 := (R u116 (R u108 (R u100 Z1861 100) 108) 116)
  have u68 := (R u116 (R u108 (R u100 Z1864 100) 108) 116)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have u74 := (R (R (R u106 (R (R Z2187 u98 98) u105 105) 106) u110 110) u122 122)
  have u10 := (R u74 Z440 74)
  have good : Claims4 f s11111 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u1 Z1668 1),(R Z4371 u93 93),(R (R (R Z5584 u93 93) u120 120) u124 124)⟩,⟨Z500,(R Z2635 u52 52),(R (R (R Z4852 u76 76) u102 102) u112 112),(R (R (R Z5855 u114 114) u115 115) u124 124)⟩,⟨(R Z915 u114 114),(R (R Z3233 u61 61) u64 64),(R Z5208 u93 93),(R Z915 u114 114)⟩,⟨(R u121 Z1270 121),Z3776,(R (R Z5424 u93 93) u112 112),(R u121 Z1270 121)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u46 Z1929 46),(R (R Z4525 u102 102) u112 112),(R (R Z5638 u114 114) u115 115)⟩,⟨(R u74 Z683 74),Z2827,(R (R (R Z4901 u76 76) u120 120) u124 124),(R Z6751 u68 68)⟩,⟨Z1032,Z3357,(R Z5240 u112 112),Z1032⟩,⟨(R Z1365 u28 28),Z3837,(R (R Z5462 u102 102) u124 124),(R Z1365 u28 28)⟩⟩,⟨⟨(R u71 Z319 71),(R Z2213 u44 44),(R (R Z4702 u115 115) u124 124),(R (R (R Z5723 u102 102) u107 107) u124 124)⟩,⟨Z764,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4975 u93 93),(R Z7254 u28 28)⟩,⟨Z1125,Z3524,(R (R Z5305 u115 115) u124 124),Z1125⟩,⟨Z1461,Z3884,(R (R Z5510 u93 93) u102 102),Z1461⟩⟩,⟨⟨(R u7 Z342 7),(R u46 Z2458 46),(R (R Z4788 u76 76) u102 102),(R (R (R Z5752 u102 102) u124 124) u127 127)⟩,⟨(R u1 Z819 1),(R u57 Z3029 57),(R (R Z5022 u107 107) u112 112),Z7704⟩,⟨(R u71 Z1175 71),Z3614,(R (R Z5368 u102 102) u115 115),(R u71 Z1175 71)⟩,⟨Z1584,(R Z4259 u93 93),(R (R (R Z5567 u93 93) u112 112) u115 115),Z1584⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z1734 u36 36) u42 42),(R (R Z4394 u93 93) u112 112),(R (R Z5601 u102 102) u112 112)⟩,⟨(R (R (R Z569 u10 10) u28 28) u44 44),(R (R Z2744 u54 54) u61 61),(R (R (R Z4858 u76 76) u102 102) u127 127),(R (R (R Z5860 u114 114) u120 120) u124 124)⟩,⟨(R Z940 u20 20),Z3317,(R Z5215 u112 112),(R Z940 u20 20)⟩,⟨Z1288,Z3784,(R (R Z5429 u93 93) u124 124),Z1288⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u46 Z1939 46),(R (R Z4547 u102 102) u124 124),(R (R Z5642 u114 114) u127 127)⟩,⟨(R u7 Z720 7),Z2834,(R Z4936 u127 127),(R Z6855 u68 68)⟩,⟨(R Z1070 u93 93),Z3384,(R (R Z5263 u102 102) u115 115),(R Z1070 u93 93)⟩,⟨Z1385,Z3860,(R Z5490 u112 112),Z1385⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R Z4730 u124 124) u127 127),(R (R (R Z5735 u102 102) u112 112) u120 120)⟩,⟨Z771,(R u57 Z2946 57),(R Z4982 u107 107),(R Z7277 u99 99)⟩,⟨(R u7 Z1135 7),Z3546,(R (R Z5312 u124 124) u127 127),(R u7 Z1135 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z3994 u76 76) u93 93),(R (R Z5518 u93 93) u120 120),(R (R Z1472 u30 30) u61 61)⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R u57 Z2509 57),(R Z4800 u76 76),(R (R (R Z5804 u107 107) u114 114) u120 120)⟩,⟨Z859,(R u57 Z3033 57),(R (R Z5037 u112 112) u115 115),(R (R Z7751 u28 28) u99 99)⟩,⟨(R Z1203 u20 20),Z3619,(R (R Z5372 u102 102) u127 127),(R Z1203 u20 20)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z4286 u112 112),(R (R (R Z5571 u93 93) u112 112) u127 127),(R (R Z1603 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1871,(R (R Z4418 u93 93) u127 127),(R (R Z5606 u102 102) u124 124)⟩,⟨Z599,(R Z2766 u125 125),(R (R Z4885 u76 76) u112 112),(R (R Z5864 u115 115) u124 124)⟩,⟨(R u84 Z997 84),Z3325,(R (R Z5224 u93 93) u102 102),(R u84 Z997 84)⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),Z3805,Z5439,(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R u7 Z1997 7),(R (R Z4618 u107 107) u127 127),(R (R Z5646 u115 115) u127 127)⟩,⟨(R u71 Z740 71),(R (R (R Z2872 u115 115) u120 120) u127 127),Z4953,(R Z7000 u28 28)⟩,⟨Z1079,Z3469,(R (R Z5283 u107 107) u124 124),Z1079⟩,⟨Z1391,Z3864,(R (R Z5496 u114 114) u120 120),Z1391⟩⟩,⟨⟨(R u71 Z329 71),(R u46 (R (R Z2370 u42 42) u45 45) 46),(R (R Z4740 u76 76) u102 102),(R (R (R Z5741 u102 102) u114 114) u124 124)⟩,⟨Z777,(R u121 Z2957 121),Z4987,Z7458⟩,⟨(R u7 Z1145 7),Z3570,(R Z5324 u120 120),(R u7 Z1145 7)⟩,⟨(R u126 Z1544 126),(R (R Z4023 u76 76) u112 112),(R (R (R Z5537 u93 93) u102 102) u115 115),(R u126 Z1544 126)⟩⟩,⟨⟨(R u65 Z424 65),(R u121 Z2551 121),(R (R (R Z4823 u76 76) u93 93) u120 120),(R (R (R Z5838 u112 112) u114 114) u115 115)⟩,⟨Z883,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z5041 u112 112) u127 127),Z883⟩,⟨(R u84 Z1225 84),Z3642,(R (R Z5397 u112 112) u114 114),(R u84 Z1225 84)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z4302 u120 120),(R (R (R Z5575 u93 93) u114 114) u124 124),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1920 u102 102),(R Z4458 u120 120),(R (R Z5632 u112 112) u114 114)⟩,⟨Z652,(R Z2771 u125 125),(R (R (R Z4889 u76 76) u114 114) u115 115),(R (R (R Z5868 u115 115) u124 124) u127 127)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z3339,(R (R Z5232 u93 93) u120 120),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1341,Z3829,(R (R Z5458 u102 102) u114 114),Z1341⟩⟩,⟨⟨Z269,Z2044,(R (R Z4662 u112 112) u120 120),(R (R Z5652 u124 124) u127 127)⟩,⟨(R u71 Z748 71),Z2888,(R Z4965 u127 127),(R Z7219 u98 98)⟩,⟨(R (R Z1101 u30 30) u54 54),Z3500,(R (R Z5297 u112 112) u127 127),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u84 Z1422 84),Z3880,(R (R Z5502 u115 115) u127 127),(R u84 Z1422 84)⟩⟩,⟨⟨(R u71 Z333 71),Z2418,(R Z4747 u76 76),(R (R Z5748 u102 102) u124 124)⟩,⟨(R (R Z806 u76 76) u112 112),(R u57 Z3019 57),(R Z5008 u102 102),(R Z7594 u28 28)⟩,⟨(R u71 Z1167 71),Z3589,(R Z5345 u112 112),(R u71 Z1167 71)⟩,⟨Z1557,(R (R Z4042 u76 76) u124 124),(R (R (R Z5541 u93 93) u102 102) u127 127),Z1557⟩⟩,⟨⟨(R u106 (R u74 Z484 74) 106),(R (R Z2584 u52 52) u58 58),(R Z4834 u76 76),(R (R Z5848 u112 112) u124 124)⟩,⟨(R u84 Z892 84),(R u126 Z3203 126),(R (R Z5055 u120 120) u127 127),(R u84 Z892 84)⟩,⟨(R u57 Z1242 57),Z3756,(R (R Z5401 u112 112) u124 124),(R u57 Z1242 57)⟩,⟨Z1655,(R Z4341 u112 112),(R (R (R Z5579 u93 93) u115 115) u124 124),Z1655⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u65 Z1704 65),(R (R Z4379 u93 93) u102 102),(R (R (R Z5585 u93 93) u120 120) u127 127)⟩,⟨Z503,Z2719,(R (R (R Z4854 u76 76) u102 102) u115 115),(R (R (R Z5856 u114 114) u115 115) u127 127)⟩,⟨Z932,(R (R Z3234 u61 61) u64 64),Z5209,Z932⟩,⟨(R u121 Z1276 121),Z3778,(R (R Z5425 u93 93) u114 114),(R u121 Z1276 121)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1931,(R (R Z4527 u102 102) u112 112),(R Z5639 u114 114)⟩,⟨(R Z702 u110 110),Z2830,(R (R (R Z4902 u76 76) u120 120) u127 127),(R Z6761 u68 68)⟩,⟨Z1044,Z3372,(R Z5241 u114 114),Z1044⟩,⟨Z1374,Z3854,(R (R Z5479 u107 107) u124 124),Z1374⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R Z4706 u115 115) u127 127),(R (R (R Z5724 u102 102) u107 107) u127 127)⟩,⟨Z765,(R u57 Z2939 57),(R (R Z4976 u93 93) u120 120),(R Z7256 u28 28)⟩,⟨Z1126,Z3528,(R (R Z5306 u115 115) u127 127),Z1126⟩,⟨(R (R Z1469 u30 30) u61 61),Z3886,(R (R Z5514 u93 93) u112 112),(R (R Z1469 u30 30) u61 61)⟩⟩,⟨⟨(R u7 Z343 7),(R u46 Z2469 46),(R (R Z4792 u76 76) u112 112),(R (R Z5798 u107 107) u112 112)⟩,⟨(R u1 Z823 1),(R u57 Z3030 57),(R (R Z5024 u107 107) u115 115),(R Z7740 u28 28)⟩,⟨Z1182,Z3615,(R Z5369 u102 102),Z1182⟩,⟨Z1585,Z4263,(R (R Z5568 u93 93) u112 112),Z1585⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1779,(R (R Z4395 u93 93) u112 112),(R (R Z5602 u102 102) u114 114)⟩,⟨(R (R (R Z570 u10 10) u28 28) u44 44),Z2746,(R (R (R Z4869 u76 76) u107 107) u112 112),(R (R (R Z5861 u114 114) u120 120) u127 127)⟩,⟨(R u84 Z944 84),Z3318,(R Z5217 u115 115),(R u84 Z944 84)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z3787,(R Z5432 u102 102),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u7 Z1984 7),(R (R Z4550 u102 102) u127 127),(R Z5643 u115 115)⟩,⟨(R u7 Z725 7),Z2836,(R Z4941 u102 102),(R (R Z6993 u28 28) u98 98)⟩,⟨(R Z1075 u93 93),Z3385,(R (R Z5265 u102 102) u120 120),(R Z1075 u93 93)⟩,⟨Z1388,Z3861,(R (R Z5491 u112 112) u120 120),Z1388⟩⟩,⟨⟨(R u71 Z326 71),(R u62 (R u46 Z2362 46) 62),(R (R Z4731 u124 124) u127 127),(R (R (R Z5736 u102 102) u112 112) u124 124)⟩,⟨Z774,(R u57 Z2947 57),(R Z4984 u112 112),Z7420⟩,⟨(R u7 Z1137 7),Z3563,(R Z5316 u102 102),(R u7 Z1137 7)⟩,⟨(R u126 Z1539 126),(R Z3998 u76 76),(R (R Z5519 u93 93) u124 124),(R u126 Z1539 126)⟩⟩,⟨⟨(R u1 Z405 1),(R u57 Z2512 57),(R (R Z4812 u76 76) u127 127),(R (R (R Z5810 u107 107) u115 115) u127 127)⟩,⟨Z864,(R u57 Z3034 57),(R Z5038 u112 112),(R (R Z7754 u28 28) u104 104)⟩,⟨(R Z1205 u20 20),Z3620,(R (R Z5383 u107 107) u112 112),(R Z1205 u20 20)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z4287 u112 112),(R (R (R Z5572 u93 93) u114 114) u115 115),(R (R Z1605 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z1909,(R Z4434 u107 107),(R (R Z5607 u102 102) u127 127)⟩,⟨(R u109 Z629 109),(R Z2767 u125 125),(R (R (R Z4886 u76 76) u112 112) u120 120),(R (R Z5865 u115 115) u127 127)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z3326,(R (R Z5228 u93 93) u112 112),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u74 Z1320 74),Z3806,(R Z5440 u120 120),(R u74 Z1320 74)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R u71 Z2018 71),(R (R Z4650 u112 112) u114 114),(R Z5648 u124 124)⟩,⟨(R u71 Z742 71),(R (R (R Z2873 u115 115) u120 120) u127 127),(R Z4955 u102 102),Z7189⟩,⟨Z1088,Z3489,(R (R Z5293 u112 112) u115 115),Z1088⟩,⟨Z1392,Z3866,(R (R Z5498 u114 114) u127 127),Z1392⟩⟩,⟨⟨(R u71 Z330 71),Z2401,(R (R Z4744 u76 76) u112 112),(R (R (R Z5742 u102 102) u114 114) u127 127)⟩,⟨Z780,(R u121 Z2962 121),(R Z4990 u127 127),(R Z7465 u98 98)⟩,⟨(R u7 Z1146 7),Z3572,(R (R Z5329 u93 93) u102 102),(R u7 Z1146 7)⟩,⟨(R u126 Z1546 126),(R (R Z4024 u76 76) u112 112),(R (R Z5538 u93 93) u102 102),(R u126 Z1546 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z2556 u114 114) u115 115),(R (R (R Z4825 u76 76) u93 93) u127 127),(R (R (R Z5841 u112 112) u114 114) u124 124)⟩,⟨Z884,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z5042 u114 114) u115 115),Z884⟩,⟨(R Z1232 u120 120),Z3649,(R (R Z5398 u112 112) u115 115),(R Z1232 u120 120)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z4306 u124 124),(R (R (R Z5576 u93 93) u114 114) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1925,(R Z4462 u124 124),(R (R Z5633 u112 112) u115 115)⟩,⟨(R u46 Z656 46),(R u126 Z2807 126),(R (R (R Z4891 u76 76) u114 114) u120 120),(R (R Z5869 u120 120) u124 124)⟩,⟨(R u84 (R Z1017 u68 68) 84),Z3341,(R (R Z5233 u93 93) u124 124),(R u84 (R Z1017 u68 68) 84)⟩,⟨Z1358,Z3830,(R (R Z5459 u102 102) u115 115),Z1358⟩⟩,⟨⟨Z290,Z2050,(R (R Z4666 u112 112) u124 124),(R (R (R Z5718 u102 102) u107 107) u112 112)⟩,⟨(R u71 Z749 71),(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4966 u93 93),(R Z7220 u99 99)⟩,⟨Z1103,Z3501,(R (R Z5301 u114 114) u124 124),Z1103⟩,⟨(R u84 Z1425 84),Z3881,(R (R Z5506 u120 120) u124 124),(R u84 Z1425 84)⟩⟩,⟨⟨(R u7 Z337 7),Z2420,(R (R Z4777 u76 76) u112 112),(R (R Z5749 u102 102) u127 127)⟩,⟨(R (R Z809 u76 76) u112 112),(R u57 Z3020 57),(R (R Z5009 u102 102) u120 120),Z7604⟩,⟨(R u71 Z1169 71),Z3591,(R (R Z5364 u102 102) u107 107),(R u71 Z1169 71)⟩,⟨Z1560,(R Z4078 u102 102),(R (R (R Z5552 u93 93) u107 107) u112 112),Z1560⟩⟩,⟨⟨(R u106 (R u74 Z485 74) 106),Z2629,(R (R Z4835 u76 76) u120 120),(R (R (R Z5850 u112 112) u120 120) u124 124)⟩,⟨(R u84 Z901 84),(R u126 Z3208 126),Z5193,(R u84 Z901 84)⟩,⟨(R u57 Z1245 57),Z3762,(R (R Z5402 u112 112) u127 127),(R u57 Z1245 57)⟩,⟨Z1657,(R Z4342 u112 112),(R (R (R Z5580 u93 93) u115 115) u127 127),Z1657⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z1706 u98 98) u99 99) u105 105),(R (R Z4386 u93 93) u107 107),(R (R (R Z5586 u93 93) u124 124) u127 127)⟩,⟨(R (R Z541 u76 76) u107 107),(R (R Z2740 u54 54) u61 61),(R (R (R Z4856 u76 76) u102 102) u120 120),(R (R Z5857 u114 114) u120 120)⟩,⟨Z935,(R (R Z3235 u61 61) u64 64),(R Z5211 u102 102),Z935⟩,⟨(R u121 Z1277 121),Z3780,(R (R Z5426 u93 93) u115 115),(R u121 Z1277 121)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R u46 Z1935 46),(R (R Z4535 u102 102) u115 115),(R (R Z5640 u114 114) u120 120)⟩,⟨(R u7 Z713 7),Z2831,(R (R (R Z4903 u76 76) u124 124) u127 127),(R Z6790 u68 68)⟩,⟨Z1046,Z3380,(R Z5245 u124 124),Z1046⟩,⟨Z1378,Z3858,(R (R Z5488 u112 112) u114 114),Z1378⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R Z4722 u120 120) u124 124),(R (R (R Z5732 u102 102) u112 112) u114 114)⟩,⟨Z769,(R u57 Z2941 57),(R (R Z4978 u93 93) u127 127),(R (R Z7273 u99 99) u104 104)⟩,⟨Z1128,Z3531,(R (R Z5310 u120 120) u124 124),Z1128⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z3947 u112 112),(R (R Z5515 u93 93) u114 114),(R (R Z1470 u30 30) u61 61)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z2479 u44 44) u64 64),(R (R Z4793 u76 76) u114 114),(R (R (R Z5800 u107 107) u112 112) u124 124)⟩,⟨(R u65 Z843 65),(R u57 Z3031 57),(R Z5025 u107 107),(R (R Z7742 u28 28) u98 98)⟩,⟨Z1197,Z3616,(R (R Z5370 u102 102) u120 120),Z1197⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z4271 u102 102),(R (R (R Z5569 u93 93) u112 112) u120 120),(R (R Z1601 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1782,(R (R Z4399 u93 93) u114 114),(R Z5604 u102 102)⟩,⟨(R (R Z571 u28 28) u44 44),Z2758,(R (R (R Z4883 u76 76) u112 112) u114 114),(R (R (R Z5862 u114 114) u124 124) u127 127)⟩,⟨(R u84 Z945 84),Z3319,(R Z5221 u127 127),(R u84 Z945 84)⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),Z3789,(R Z5437 u114 114),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u7 Z1986 7),(R (R Z4594 u107 107) u112 112),(R (R Z5644 u115 115) u120 120)⟩,⟨(R u71 Z733 71),Z2837,(R Z4945 u112 112),(R Z6995 u28 28)⟩,⟨Z1076,Z3388,(R (R Z5266 u102 102) u124 124),Z1076⟩,⟨Z1389,Z3862,(R (R Z5492 u112 112) u124 124),Z1389⟩⟩,⟨⟨(R u71 Z327 71),(R u62 (R u46 Z2364 46) 62),(R Z4734 u76 76),(R (R (R Z5737 u102 102) u112 112) u127 127)⟩,⟨Z775,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4985 u114 114),(R Z7450 u28 28)⟩,⟨(R u7 Z1139 7),Z3564,(R Z5320 u112 112),(R u7 Z1139 7)⟩,⟨(R u126 Z1541 126),(R (R Z4021 u76 76) u112 112),(R (R (R Z5535 u93 93) u102 102) u112 112),(R u126 Z1541 126)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R u57 Z2518 57),(R (R Z4813 u76 76) u93 93),(R (R (R Z5814 u107 107) u120 120) u124 124)⟩,⟨Z873,(R (R (R (R Z3069 u107 107) u115 115) u124 124) u127 127),(R (R Z5039 u112 112) u120 120),(R Z7767 u28 28)⟩,⟨(R u84 Z1213 84),Z3632,(R (R Z5384 u107 107) u114 114),(R u84 Z1213 84)⟩,⟨Z1606,(R Z4291 u114 114),(R (R Z5573 u93 93) u114 114),Z1606⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R u109 Z1911 109),(R Z4442 u112 112),(R (R Z5620 u107 107) u115 115)⟩,⟨(R u109 Z632 109),(R Z2769 u125 125),(R (R (R Z4887 u76 76) u112 112) u124 124),(R (R (R Z5866 u115 115) u120 120) u124 124)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z3335,(R (R Z5229 u93 93) u114 114),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u74 Z1322 74),Z3826,(R Z5441 u124 124),(R u74 Z1322 74)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R u71 Z2019 71),(R (R Z4654 u112 112) u115 115),(R (R Z5650 u120 120) u124 124)⟩,⟨(R u71 Z745 71),(R (R Z2875 u120 120) u127 127),(R Z4959 u112 112),Z7199⟩,⟨(R (R Z1098 u30 30) u54 54),Z3495,(R (R Z5295 u112 112) u120 120),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1393,Z3868,(R (R Z5500 u115 115) u120 120),Z1393⟩⟩,⟨⟨(R u71 Z331 71),Z2407,(R (R Z4745 u76 76) u114 114),(R (R Z5743 u102 102) u115 115)⟩,⟨Z787,(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R (R Z5003 u102 102) u107 107),(R Z7471 u99 99)⟩,⟨(R u7 Z1149 7),Z3575,(R (R Z5333 u93 93) u112 112),(R u7 Z1149 7)⟩,⟨Z1553,(R (R Z4030 u76 76) u115 115),(R (R (R Z5539 u93 93) u102 102) u120 120),Z1553⟩⟩,⟨⟨(R u106 (R u74 Z473 74) 106),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z4831 u76 76) u112 112),(R (R (R Z5842 u112 112) u114 114) u127 127)⟩,⟨(R Z885 u20 20),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R Z5044 u114 114) u120 120),(R Z885 u20 20)⟩,⟨Z1235,Z3716,(R Z5399 u112 112),Z1235⟩,⟨Z1641,(R Z4310 u127 127),(R (R Z5577 u93 93) u115 115),Z1641⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u46 Z1926 46),(R Z4466 u127 127),(R Z5634 u112 112)⟩,⟨(R u46 Z667 46),(R (R (R Z2821 u102 102) u114 114) u120 120),(R (R (R Z4892 u76 76) u114 114) u124 124),(R (R Z5871 u124 124) u127 127)⟩,⟨Z1023,Z3351,(R (R Z5234 u93 93) u127 127),Z1023⟩,⟨(R Z1363 u28 28),Z3833,(R Z5460 u102 102),(R Z1363 u28 28)⟩⟩,⟨⟨(R Z296 u102 102),(R u57 Z2099 57),(R (R Z4667 u112 112) u124 124),(R (R (R Z5720 u102 102) u107 107) u115 115)⟩,⟨(R u71 Z751 71),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z4968 u93 93) u102 102),(R Z7241 u99 99)⟩,⟨Z1123,Z3505,(R (R Z5302 u114 114) u127 127),Z1123⟩,⟨(R u84 Z1431 84),Z3882,(R (R Z5507 u120 120) u127 127),(R u84 Z1431 84)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R Z4782 u76 76) u124 124),(R (R (R Z5750 u102 102) u120 120) u124 124)⟩,⟨(R u1 Z814 1),(R u57 Z3021 57),(R (R Z5010 u102 102) u124 124),(R Z7651 u28 28)⟩,⟨(R u71 Z1171 71),Z3594,(R (R Z5366 u102 102) u112 112),(R u71 Z1171 71)⟩,⟨Z1566,(R Z4094 u112 112),(R (R (R Z5557 u93 93) u107 107) u124 124),Z1566⟩⟩,⟨⟨(R u106 (R u74 Z486 74) 106),Z2632,(R (R Z4837 u76 76) u127 127),(R (R (R Z5851 u112 112) u120 120) u127 127)⟩,⟨(R u84 Z902 84),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z5203 u115 115),(R u84 Z902 84)⟩,⟨(R u57 Z1248 57),Z3763,(R (R Z5403 u114 114) u115 115),(R u57 Z1248 57)⟩,⟨Z1658,(R Z4350 u115 115),(R (R Z5581 u93 93) u120 120),Z1658⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z1718,(R (R Z4393 u93 93) u112 112),(R (R Z5599 u102 102) u107 107)⟩,⟨Z551,(R (R Z2741 u54 54) u61 61),(R (R (R Z4857 u76 76) u102 102) u124 124),(R (R Z5859 u114 114) u127 127)⟩,⟨(R Z938 u20 20),(R (R (R (R Z3315 u112 112) u120 120) u124 124) u127 127),(R Z5213 u107 107),(R Z938 u20 20)⟩,⟨(R Z1282 u93 93),Z3783,(R (R Z5428 u93 93) u120 120),(R Z1282 u93 93)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z1937,(R (R Z4544 u102 102) u120 120),(R (R Z5641 u114 114) u124 124)⟩,⟨(R u7 Z714 7),Z2833,(R Z4930 u112 112),(R (R Z6847 u28 28) u68 68)⟩,⟨Z1056,Z3382,(R Z5246 u127 127),Z1056⟩,⟨Z1384,Z3859,(R (R Z5489 u112 112) u115 115),Z1384⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R Z4729 u124 124) u127 127),(R (R Z5734 u102 102) u112 112)⟩,⟨Z770,(R u57 Z2945 57),(R Z4980 u102 102),(R Z7275 u99 99)⟩,⟨(R u7 Z1132 7),Z3545,(R (R Z5311 u120 120) u127 127),(R u7 Z1132 7)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z3967 u124 124),(R (R Z5516 u93 93) u115 115),(R (R Z1471 u30 30) u61 61)⟩⟩,⟨⟨(R u71 Z368 71),Z2507,(R (R Z4799 u76 76) u93 93),(R (R (R Z5802 u107 107) u114 114) u115 115)⟩,⟨(R u65 Z849 65),(R u57 Z3032 57),(R (R Z5036 u112 112) u114 114),(R (R (R Z7743 u28 28) u98 98) u104 104)⟩,⟨Z1202,Z3617,(R (R Z5371 u102 102) u124 124),Z1202⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z4285 u112 112),(R (R (R Z5570 u93 93) u112 112) u124 124),(R (R Z1602 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z1788 u36 36),(R (R Z4414 u93 93) u124 124),(R (R Z5605 u102 102) u120 120)⟩,⟨(R (R (R Z572 u10 10) u28 28) u44 44),Z2761,(R (R (R Z4884 u76 76) u112 112) u115 115),(R (R Z5863 u115 115) u120 120)⟩,⟨(R Z969 u115 115),Z3321,(R Z5222 u93 93),(R Z969 u115 115)⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),Z3803,(R Z5438 u115 115),(R (R (R Z1312 u10 10) u28 28) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R u7 Z1996 7),(R (R Z4614 u107 107) u124 124),(R (R Z5645 u115 115) u124 124)⟩,⟨(R u71 Z736 71),Z2838,(R Z4952 u93 93),(R (R Z6996 u28 28) u104 104)⟩,⟨Z1077,Z3437,(R (R Z5267 u102 102) u127 127),Z1077⟩,⟨Z1390,Z3863,(R Z5495 u114 114),Z1390⟩⟩,⟨⟨(R u71 Z328 71),(R u62 (R u46 Z2368 46) 62),(R Z4738 u76 76),(R (R (R Z5738 u102 102) u114 114) u115 115)⟩,⟨Z776,(R u121 Z2955 121),(R Z4986 u115 115),(R Z7452 u28 28)⟩,⟨(R u7 Z1141 7),Z3568,(R Z5322 u115 115),(R u7 Z1141 7)⟩,⟨(R u126 Z1542 126),(R (R Z4022 u76 76) u112 112),(R (R (R Z5536 u93 93) u102 102) u114 114),(R u126 Z1542 126)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R u121 Z2550 121),(R (R (R Z4819 u76 76) u93 93) u112 112),(R (R (R Z5816 u107 107) u124 124) u127 127)⟩,⟨Z882,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R Z5040 u112 112) u124 124),Z882⟩,⟨(R u84 Z1219 84),Z3639,(R (R Z5385 u107 107) u115 115),(R u84 Z1219 84)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z4294 u115 115),(R (R (R Z5574 u93 93) u114 114) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩⟩⟩,⟨⟨⟨Z88,(R u109 Z1914 109),(R Z4450 u115 115),(R (R Z5622 u107 107) u120 120)⟩,⟨(R Z646 u93 93),(R Z2770 u125 125),(R (R (R Z4888 u76 76) u112 112) u127 127),(R (R (R Z5867 u115 115) u120 120) u127 127)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z3337,(R (R Z5230 u93 93) u115 115),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R Z1336 u122 122),Z3827,(R (R Z5457 u102 102) u112 112),(R Z1336 u122 122)⟩⟩,⟨⟨Z268,(R u71 Z2023 71),(R (R Z4655 u112 112) u115 115),(R (R Z5651 u120 120) u127 127)⟩,⟨(R u71 Z746 71),(R (R (R Z2876 u115 115) u120 120) u127 127),(R Z4963 u120 120),(R Z7217 u28 28)⟩,⟨(R (R Z1100 u30 30) u54 54),Z3498,(R (R Z5296 u112 112) u124 124),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1421,Z3875,(R (R Z5501 u115 115) u124 124),Z1421⟩⟩,⟨⟨(R u71 Z332 71),Z2409,(R (R Z4746 u76 76) u115 115),(R (R (R Z5745 u102 102) u115 115) u124 124)⟩,⟨Z798,Z3018,(R (R Z5006 u102 102) u114 114),Z7538⟩,⟨(R u71 Z1158 71),Z3579,(R Z5341 u102 102),(R u71 Z1158 71)⟩,⟨Z1554,(R (R Z4038 u76 76) u120 120),(R (R (R Z5540 u93 93) u102 102) u124 124),Z1554⟩⟩,⟨⟨(R u106 (R u74 Z476 74) 106),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z4833 u76 76) u115 115),(R (R (R Z5845 u112 112) u115 115) u124 124)⟩,⟨(R u84 Z891 84),(R u126 Z3201 126),(R (R Z5046 u114 114) u127 127),(R u84 Z891 84)⟩,⟨(R u57 Z1239 57),Z3749,(R (R Z5400 u112 112) u120 120),(R u57 Z1239 57)⟩,⟨Z1653,(R Z4311 u127 127),(R (R (R Z5578 u93 93) u115 115) u120 120),Z1653⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1928,(R (R Z4518 u102 102) u107 107),(R (R Z5636 u112 112) u124 124)⟩,⟨(R u74 Z679 74),Z2826,(R (R (R Z4896 u76 76) u115 115) u124 124),(R (R (R Z5872 u120 120) u124 124) u127 127)⟩,⟨Z1028,Z3352,(R Z5236 u102 102),Z1028⟩,⟨(R Z1364 u28 28),Z3835,(R (R Z5461 u102 102) u120 120),(R Z1364 u28 28)⟩⟩,⟨⟨(R u7 Z317 7),Z2200,(R (R Z4670 u112 112) u127 127),(R (R Z5721 u102 102) u107 107)⟩,⟨Z759,(R (R Z2903 u52 52) u64 64),(R (R Z4972 u93 93) u112 112),(R (R Z7250 u28 28) u99 99)⟩,⟨Z1124,Z3519,(R Z5303 u115 115),Z1124⟩,⟨(R (R Z1443 u76 76) u124 124),Z3883,(R (R Z5508 u124 124) u127 127),(R (R Z1443 u76 76) u124 124)⟩⟩,⟨⟨(R u7 Z341 7),(R u46 Z2456 46),(R (R Z4783 u76 76) u127 127),(R (R (R Z5751 u102 102) u120 120) u127 127)⟩,⟨(R u1 Z817 1),(R u57 Z3022 57),(R (R Z5011 u102 102) u127 127),(R Z7696 u28 28)⟩,⟨(R u71 Z1172 71),Z3613,(R (R Z5367 u102 102) u114 114),(R u71 Z1172 71)⟩,⟨Z1571,(R Z4225 u112 112),(R (R (R Z5566 u93 93) u112 112) u114 114),Z1571⟩⟩,⟨⟨Z497,(R Z2634 u52 52),(R (R (R Z4850 u76 76) u102 102) u107 107),(R (R (R Z5852 u112 112) u124 124) u127 127)⟩,⟨(R u84 Z904 84),(R (R Z3232 u61 61) u64 64),(R Z5207 u127 127),(R u84 Z904 84)⟩,⟨(R u121 Z1265 121),Z3775,(R (R Z5420 u93 93) u102 102),(R u121 Z1265 121)⟩,⟨(R u1 Z1663 1),(R Z4358 u120 120),(R (R Z5583 u93 93) u127 127),(R u1 Z1663 1)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11111 ok11111)
