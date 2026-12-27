import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s35853 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9328754712) (lf 738675004505620506) (lf 90117)) (node (lf 56628540137507) (lf 8412490002516081475612) (lf 56628540137507) (lf 56628540137507)) (node (lf 57729796874311) (lf 136353803845708) (lf 57729796874311) (lf 57729796874311)) (node (lf 15973843176) (lf 7453178234893030866952) (lf 15973843176) (lf 15973843176))) (node (node (lf 79174032212100) (lf 123157383012404) (lf 8191183122324250886182) (lf 79174032212100)) (node (lf 8707709974640019669132) (lf 819749695282135084) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430134467) (lf 1130512367248523272) (lf 14430134467) (lf 14430134467)) (node (lf 3187075) (lf 6051198665889813790732) (lf 3187075) (lf 3187075))) (node (node (lf 12013707411) (lf 136353670062164) (lf 882806687403638840) (lf 12013707411)) (node (lf 101717107957927) (lf 963869282075738164) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832853149) (lf 1130511268944838682) (lf 14832853149) (lf 14832853149)) (node (lf 3457325) (lf 7305739392490930634764) (lf 3457325) (lf 3457325))) (node (node (lf 981870491076804746) (lf 1026919677798285336) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 4228341815) (lf 1117010367546572854) (lf 4228341815) (lf 4228341815)) (node (lf 127008828350631) (lf 1130525565012131902) (lf 127008828350631) (lf 127008828350631)) (node (lf 3359063) (lf 8781532965983954173972) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1204359) (lf 774704907143184412) (lf 7453313352777456877594) (lf 1204359)) (node (lf 12416508041) (lf 7822239228152575868956) (lf 12416508041) (lf 12416508041)) (node (lf 99740291233317385788735498) (lf 1053965472334954580) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023635) (lf 8191102041038283653128) (lf 2023635) (lf 2023635))) (node (node (lf 81000834017446539126980612) (lf 123157517262902) (lf 1071947978161913894) (lf 81000834017446539126980612)) (node (lf 16040452263) (lf 954857684640268332) (lf 16040452263) (lf 16040452263)) (node (lf 52232641372183) (lf 137998104920076) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195149) (lf 6272568601973985820684) (lf 3195149) (lf 3195149))) (node (node (lf 83418980840614172431630340) (lf 126458870415371) (lf 7305793463174249873470) (lf 83418980840614172431630340)) (node (lf 9076626847213796245654) (lf 8486457135990288580660) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610177982670) (lf 134701180911652) (lf 122610177982670) (lf 122610177982670)) (node (lf 3408183) (lf 891789697402585100) (lf 3408183) (lf 3408183))) (node (node (lf 12684861589) (lf 1026922976333217816) (lf 12684861589) (lf 12684861589)) (node (lf 13624713411) (lf 981886979388571706) (lf 13624713411) (lf 13624713411)) (node (lf 15638257893) (lf 134705073340496) (lf 15638257893) (lf 15638257893)) (node (lf 3457381) (lf 738672805482364950) (lf 3457381) (lf 3457381)))) (node (node (node (lf 2483134469) (lf 1026906486276390940) (lf 909817289648767012) (lf 2483134469)) (node (lf 90067113590792198824411146) (lf 123155771916316) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695823) (lf 1026943874973335642) (lf 1695823) (lf 1695823)) (node (lf 974903) (lf 1071931485487235080) (lf 974903) (lf 974903))) (node (node (lf 385055) (lf 136351925198906) (lf 8781532978078582079530) (lf 385055)) (node (lf 12550840499) (lf 1008923975818592300) (lf 12550840499) (lf 12550840499)) (node (lf 135804116066455) (lf 137998641790996) (lf 135804116066455) (lf 135804116066455)) (node (lf 3277079) (lf 6272631652368769122316) (lf 3277079) (lf 3277079))) (node (node (lf 47830836387863) (lf 136355146186763) (lf 1044943972181082182) (lf 47830836387863)) (node (lf 16711622837) (lf 1117018063993864244) (lf 16711622837) (lf 16711622837)) (node (lf 8634112179769926238370) (lf 1130534359494672422) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3350935) (lf 6272586620770541846548) (lf 3350935) (lf 3350935))) (node (node (lf 1335331) (lf 15033008152) (lf 1335331) (lf 1335331)) (node (lf 97926681079912863791333380) (lf 119852807848008) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13355938164155175485482) (lf 8190984947447971807240) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3309935) (lf 828744798566744086) (lf 3309935) (lf 3309935)))) (node (node (node (lf 73735) (lf 981879286095626284) (lf 7453250308979743342630) (lf 73735)) (node (lf 26941055131661) (lf 136354475507740) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040845519) (lf 1130480481410842632) (lf 16040845519) (lf 16040845519)) (node (lf 2056429) (lf 8191237149027105013768) (lf 2056429) (lf 2056429))) (node (node (lf 3288473613) (lf 117653516156939) (lf 909831583300042800) (lf 3288473613)) (node (lf 103916265447573) (lf 6863008549512073887796) (lf 103916265447573) (lf 103916265447573)) (node (lf 1558297154224209946) (lf 137998776008726) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195173) (lf 8191102043237306908684) (lf 3195173) (lf 3195173))) (node (node (lf 1261021641035644936) (lf 94563100622872) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 9224227824150619963546) (lf 1053942375476953142) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892455) (lf 138002265882672) (lf 1892455) (lf 1892455)) (node (lf 3375437) (lf 909808493555744788) (lf 3375437) (lf 3375437))) (node (node (lf 1351717) (lf 123159932780568) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 125359358771272) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941677) (lf 6272568599774962565128) (lf 1941677) (lf 1941677)) (node (lf 9059893259) (lf 7453367393773962166294) (lf 9059893259) (lf 9059893259))))) (node (node (node (node (lf 155659) (lf 117656804573208) (lf 7231871359099246788634) (lf 155659)) (node (lf 10847144912193109417990) (lf 6715425576528734748700) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535120437257) (lf 126458870415436) (lf 44535120437257) (lf 44535120437257)) (node (lf 1933544) (lf 6789140484234552836104) (lf 1933544) (lf 1933544))) (node (node (lf 352267) (lf 136351522545716) (lf 8191210143922015158310) (lf 352267)) (node (lf 3288719399) (lf 1008906383632285740) (lf 3288719399) (lf 3288719399)) (node (lf 1744981) (lf 137997836746760) (lf 1744981) (lf 1744981)) (node (lf 3293443) (lf 6789068428839538032652) (lf 3293443) (lf 3293443))) (node (node (lf 14161207443) (lf 123159664746582) (lf 891813886658396216) (lf 14161207443)) (node (lf 101717107859607) (lf 136351522029620) (lf 101717107859607) (lf 101717107859607)) (node (lf 1826911) (lf 137999044706330) (lf 1826911) (lf 1826911)) (node (lf 3211569) (lf 8560117989505461846028) (lf 3211569) (lf 3211569))) (node (node (lf 1286173) (lf 100060390408216) (lf 1286173) (lf 1286173)) (node (lf 12819292335) (lf 1035951071812173878) (lf 12819292335) (lf 12819292335)) (node (lf 135805189808295) (lf 134703328395332) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391835) (lf 8560181044298291658772) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1335435) (lf 819740897712504843) (lf 7305793443383040573466) (lf 1335435)) (node (lf 15637880997) (lf 8633895967397272535068) (lf 15637880997) (lf 15637880997)) (node (lf 981897982089117834) (lf 1117019165652992084) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2056371) (lf 7010528434717234380808) (lf 2056371) (lf 2056371))) (node (node (lf 6346382602072256233604) (lf 136351656099851) (lf 7010591503803715354666) (lf 6346382602072256233604)) (node (lf 167129056133164) (lf 136350985158700) (lf 167129056133164) (lf 167129056133164)) (node (lf 14967038163) (lf 1130514566540247052) (lf 14967038163) (lf 14967038163)) (node (lf 3162383) (lf 7305586270103599759372) (lf 3162383) (lf 3162383))) (node (node (lf 117108525670533) (lf 16644833419) (lf 8560181067388035842110) (lf 117108525670533)) (node (lf 31339772813337) (lf 8486466143189543338036) (lf 31339772813337) (lf 31339772813337)) (node (lf 6913040483) (lf 1130496976098770982) (lf 6913040483) (lf 6913040483)) (node (lf 3277113) (lf 8781559983183671934988) (lf 3277113) (lf 3277113))) (node (node (lf 8117414155484147122316) (lf 5100863512) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14161600707) (lf 1008923976758116410) (lf 14161600707) (lf 14161600707)) (node (lf 16712016103) (lf 5460866824533992112136) (lf 16712016103) (lf 16712016103)) (node (lf 3408231) (lf 7231871356900223533078) (lf 3408231) (lf 3408231)))) (node (node (node (lf 4630814725) (lf 136349911056395) (lf 8560118002699601379364) (lf 4630814725)) (node (lf 102816082665643) (lf 8412670146501176623132) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449747535) (lf 1117018066544001114) (lf 7449747535) (lf 7449747535)) (node (lf 16712130791) (lf 7453313342881852227592) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187979) (lf 116557292929096) (lf 909820588586516522) (lf 1187979)) (node (lf 12282388643) (lf 1117010366875484204) (lf 12282388643) (lf 12282388643)) (node (lf 16711950551) (lf 1103489670777962516) (lf 16711950551) (lf 16711950551)) (node (lf 3490073) (lf 7231862344203410636812) (lf 3490073) (lf 3490073))) (node (node (lf 84023517546404981246148614) (lf 85766739034136) (lf 999910174259544138) (lf 84023517546404981246148614)) (node (lf 1414164371814629418) (lf 837769591081353270) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1603338648727339044) (lf 1130512369530224682) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3162439) (lf 6272631656766815633428) (lf 3162439) (lf 3162439))) (node (node (lf 3422871587) (lf 16643620888) (lf 3422871587) (lf 3422871587)) (node (lf 125357547602052) (lf 16643620936) (lf 125357547602052) (lf 125357547602052)) (node (lf 131407411962027) (lf 6272559592575707807752) (lf 131407411962027) (lf 131407411962027)) (node (lf 3391859) (lf 82468741185558) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1122439) (lf 1053936880133685292) (lf 828753594659766310) (lf 1122439)) (node (lf 1351104630041640972) (lf 1117021360918183964) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 12396576851988690042896) (lf 1130485978969063432) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007261) (lf 891787498379329544) (lf 2007261) (lf 2007261))) (node (node (lf 5436219409) (lf 126450682920971) (lf 909835981346619440) (lf 5436219409)) (node (lf 9002857884217955877012) (lf 1008906384169156660) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510733373595) (lf 1130512368188047382) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227943) (lf 7231889365801174908940) (lf 3227943) (lf 3227943))) (node (node (lf 1269787) (lf 123156845395992) (lf 1269787) (lf 1269787)) (node (lf 12685107381) (lf 981884780365316150) (lf 12685107381) (lf 12685107381)) (node (lf 57731273252903) (lf 138004279394352) (lf 57731273252903) (lf 57731273252903)) (node (lf 3539277) (lf 7453313349478921994260) (lf 3539277) (lf 3539277))) (node (node (lf 10773348927598900822020) (lf 125359358771224) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 118211393151171) (lf 1053967664244621384) (lf 118211393151171) (lf 118211393151171)) (node (lf 7449927759) (lf 7231799291609604079624) (lf 7449927759) (lf 7449927759)) (node (lf 16644136967) (lf 7453376400973216923670) (lf 16644136967) (lf 16644136967))))) (node (node (node (node (lf 548883) (lf 15032582155) (lf 8781397861293667696666) (lf 548883)) (node (lf 12282355879) (lf 7896017197248293535772) (lf 12282355879) (lf 12282355879)) (node (lf 12101532526851584983048) (lf 1053967664244621388) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1666396739890462770) (lf 6272640657369000624136) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1400971) (lf 100064618414134) (lf 7453376409769309945894) (lf 1400971)) (node (lf 4228243499) (lf 1116992774689177644) (lf 4228243499) (lf 4228243499)) (node (lf 186922681532436) (lf 1130485979237498892) (lf 186922681532436) (lf 186922681532436)) (node (lf 3514795) (lf 7453151215494289850380) (lf 3514795) (lf 3514795))) (node (node (lf 1220629) (lf 123159932780555) (lf 909828285167910968) (lf 1220629)) (node (lf 100617327796375) (lf 1026919677798481972) (lf 100617327796375) (lf 100617327796375)) (node (lf 12913148743045081579550) (lf 1103475378200330276) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3326257) (lf 8191210129628363997196) (lf 3326257) (lf 3326257))) (node (node (lf 1279038238836817932) (lf 981884780365135896) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1564857) (lf 8634112154473037873206) (lf 1564857) (lf 1564857)) (node (lf 9076843046387410583718) (lf 1130514570432561222) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3539291) (lf 6272586621870053474326) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1597603) (lf 85770967253020) (lf 8781559990880253329434) (lf 1597603)) (node (lf 127555698213028) (lf 85767007830044) (lf 127555698213028) (lf 127555698213028)) (node (lf 8634058124478159274122) (lf 1026943874704900182) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9224480056518695862450) (lf 765686708812726280) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 774704907278172292) (lf 954865384912748602) (lf 8191183124523274141738) (lf 774704907278172292)) (node (lf 167129056116752) (lf 1026915279751970860) (lf 167129056116752) (lf 167129056116752)) (node (lf 16577716439) (lf 1130534357749841932) (lf 16577716439) (lf 16577716439)) (node (lf 3293455) (lf 6051225687487578062860) (lf 3293455) (lf 3293455))) (node (node (lf 954848892909928580) (lf 136354743484427) (lf 8191246189211708604484) (lf 954848892909928580)) (node (lf 171527639564312) (lf 8634058110177997701172) (lf 171527639564312) (lf 171527639564312)) (node (lf 15772459235) (lf 1130507971215212582) (lf 15772459235) (lf 15772459235)) (node (lf 3440955) (lf 6272568606372032331796) (lf 3440955) (lf 3440955))) (node (node (lf 4228112407) (lf 15032975384) (lf 4228112407) (lf 4228112407)) (node (lf 8338874188302428700867) (lf 8486484160886587736122) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2040041) (lf 6124949611188743929864) (lf 2040041) (lf 2040041)) (node (lf 3342697) (lf 8191102048734865047574) (lf 3342697) (lf 3342697)))) (node (node (node (lf 13221568645) (lf 837764092583575563) (lf 8191237164420267802660) (lf 13221568645)) (node (lf 102816082649251) (lf 8043744272225569259548) (lf 102816082649251) (lf 102816082649251)) (node (lf 6375989319) (lf 1053967672163516516) (lf 6375989319) (lf 6375989319)) (node (lf 16577781943) (lf 8781478916191355863048) (lf 16577781943) (lf 16577781943))) (node (node (lf 1433739) (lf 125351037042699) (lf 1071950177185169450) (lf 1433739)) (node (lf 1482805) (lf 1035951071141085228) (lf 1482805) (lf 1482805)) (node (lf 16644833494) (lf 1130525562193559572) (lf 16644833494) (lf 16644833494)) (node (lf 3277083) (lf 8781388846397831544844) (lf 3277083) (lf 3277083))) (node (node (lf 100065692762246) (lf 981870486713761816) (lf 100065692762246) (lf 100065692762246)) (node (lf 105016045559979) (lf 8486340043499488362550) (lf 105016045559979) (lf 105016045559979)) (node (lf 125909316706469) (lf 1130525563669954602) (lf 125909316706469) (lf 125909316706469)) (node (lf 3293511) (lf 6789149498030877360148) (lf 3293511) (lf 3293511))) (node (node (lf 12013838499) (lf 1026937269984591896) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 136353669611592) (lf 1630279) (lf 1630279)) (node (lf 9224444023324234498218) (lf 7231790284410349322248) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3539315) (lf 7305739397988488773654) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1122313) (lf 98965106786356) (lf 91264834207782) (lf 1122313)) (node (lf 130303739125925) (lf 7822230229749414133804) (lf 130303739125925) (lf 130303739125925)) (node (lf 5839167571) (lf 1130496974085505032) (lf 5839167571) (lf 5839167571)) (node (lf 1810621) (lf 909801896888844296) (lf 1810621) (lf 1810621))) (node (node (lf 1204243) (lf 16644104268) (lf 111056043720752) (lf 1204243)) (node (lf 34638441930775) (lf 7822257255745224917044) (lf 34638441930775) (lf 34638441930775)) (node (lf 120410684874907) (lf 1130525562327777302) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162411) (lf 8560054939110678544396) (lf 3162411) (lf 3162411))) (node (node (lf 50031738740763) (lf 136350984929304) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548461) (lf 1053942375476985910) (lf 1548461) (lf 1548461)) (node (lf 108203214755541699262988326) (lf 1130512370469748792) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3293521) (lf 8781478922788425629716) (lf 3293521) (lf 3293521))) (node (node (lf 12148121765) (lf 1053967664244621336) (lf 12148121765) (lf 12148121765)) (node (lf 963883583311200390) (lf 136355146186824) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040943823) (lf 8191029983444245594120) (lf 16040943823) (lf 16040943823)) (node (lf 94567328481304) (lf 909809593470238742) (lf 94567328481304) (lf 94567328481304))))) (node (node (node (node (lf 1138821) (lf 128652189450264) (lf 7453250302382673575962) (lf 1138821)) (node (lf 8486322024707295297670) (lf 8633886960198017777692) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829979639883) (lf 8043744303011894837332) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007251) (lf 7231871349203642138632) (lf 2007251) (lf 2007251))) (node (node (lf 42334217707533) (lf 954863185889493046) (lf 909818389563260966) (lf 42334217707533)) (node (lf 11745452199) (lf 8043618180232095678508) (lf 11745452199) (lf 11745452199)) (node (lf 14832803989) (lf 1130494775330652172) (lf 14832803989) (lf 14832803989)) (node (lf 3260681) (lf 8781316788803793485836) (lf 3260681) (lf 3260681))) (node (node (lf 46732801155093) (lf 136354072313867) (lf 1044936275599687736) (lf 46732801155093)) (node (lf 135801968320663) (lf 7896161325630509187124) (lf 135801968320663) (lf 135801968320663)) (node (lf 1008928926708973774) (lf 1103483074781839396) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3473717) (lf 8191237151226128269324) (lf 3473717) (lf 3473717))) (node (node (lf 12684861595) (lf 102259413696536) (lf 12684861595) (lf 12684861595)) (node (lf 4765294659) (lf 963872580610621498) (lf 4765294659) (lf 4765294659)) (node (lf 57731273498697) (lf 1130534361642156102) (lf 57731273498697) (lf 57731273498697)) (node (lf 3514795) (lf 7453178242589612261398) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409359877) (lf 954848892238331932) (lf 7453232293481722200100) (lf 1409359877)) (node (lf 1400875) (lf 1053928081825792028) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 1117018066275565654) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007221) (lf 882780298319101960) (lf 2007221) (lf 2007221))) (node (node (lf 647185) (lf 1026922976333217803) (lf 8781505956480817807402) (lf 647185)) (node (lf 3557187619) (lf 1008922876306948140) (lf 3557187619) (lf 3557187619)) (node (lf 16577650839) (lf 1130494775867523092) (lf 16577650839) (lf 16577650839)) (node (lf 3277077) (lf 7010456379322219577356) (lf 3277077) (lf 3277077))) (node (node (lf 954862087519248516) (lf 136354877988966) (lf 1044942872669454404) (lf 954862087519248516)) (node (lf 1515703) (lf 1053965470187470900) (lf 1515703) (lf 1515703)) (node (lf 15504007363) (lf 1130514568285077542) (lf 15504007363) (lf 15504007363)) (node (lf 3211583) (lf 7305586274501646270484) (lf 3211583) (lf 3211583))) (node (node (lf 15100780689) (lf 16643588120) (lf 15100780689) (lf 15100780689)) (node (lf 46734412161093) (lf 1117018064396517434) (lf 46734412161093) (lf 46734412161093)) (node (lf 1630363545429098570) (lf 7231754255613330292744) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3506539) (lf 7231889371298733047830) (lf 3506539) (lf 3506539)))) (node (node (node (lf 11074183301) (lf 954857684640038923) (lf 8560181053094384680996) (lf 11074183301)) (node (lf 8633913990596238000266) (lf 1117012564825030684) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14966972619) (lf 136355147153514) (lf 14966972619) (lf 14966972619)) (node (lf 1121531563521933496) (lf 8781505937789120135176) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1695919) (lf 128652189450312) (lf 101160438923312) (lf 1695919)) (node (lf 11363446580124630417428) (lf 8634103141776224976940) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 52232909840411) (lf 1130488178931875862) (lf 52232909840411) (lf 52232909840411)) (node (lf 3473693) (lf 7231871351402665394188) (lf 3473693) (lf 3473693))) (node (node (lf 13745439023113) (lf 136349911056408) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015911211163) (lf 963870381587365942) (lf 105015911211163) (lf 105015911211163)) (node (lf 9003074085041039229124) (lf 138001057775664) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3162443) (lf 765693303735009300) (lf 3162443) (lf 3162443))) (node (node (lf 15235080355) (lf 981902372551442456) (lf 15235080355) (lf 15235080355)) (node (lf 56630151028807) (lf 1053959967663112264) (lf 56630151028807) (lf 56630151028807)) (node (lf 1941739) (lf 8191020976244990836744) (lf 1941739) (lf 1941739)) (node (lf 3219847) (lf 7305766419586253045782) (lf 3219847) (lf 3219847)))) (node (node (node (lf 79791760533807327459983364) (lf 954862082686615563) (lf 7231952430489609371686) (lf 79791760533807327459983364)) (node (lf 846771849111306380) (lf 8486313016404165951532) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14698586323) (lf 1130507969201946632) (lf 14698586323) (lf 14698586323)) (node (lf 778303) (lf 1071931485487497224) (lf 778303) (lf 778303))) (node (node (lf 3422773267) (lf 1026937269984591883) (lf 7453340390867895566392) (lf 3422773267)) (node (lf 93696104730989123407855654) (lf 8633913994989921583156) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224362949183415074970) (lf 1130496975293464602) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3309867) (lf 76971183046668) (lf 3309867) (lf 3309867))) (node (node (lf 85232590957989897410068490) (lf 954862082686615576) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12684992669) (lf 1117009268034928694) (lf 12684992669) (lf 12684992669)) (node (lf 135805324288199) (lf 1130512370872401982) (lf 135805324288199) (lf 135805324288199)) (node (lf 3424597) (lf 7305793440084505690132) (lf 3424597) (lf 3424597))) (node (node (lf 15369412773) (lf 6641602571436743295004) (lf 15369412773) (lf 15369412773)) (node (lf 8486466157489704943750) (lf 1053958868151468108) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407411994831) (lf 6272586614173472079880) (lf 131407411994831) (lf 131407411994831)) (node (lf 102263641554968) (lf 1071939182068891670) (lf 102263641554968) (lf 102263641554968)))))) (node (node (node (node (node (lf 155653) (lf 116557292929048) (lf 7453223280784909303834) (lf 155653)) (node (lf 10846928735012479320070) (lf 8486276978811053899804) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535120453641) (lf 123159932780620) (lf 44535120453641) (lf 44535120453641)) (node (lf 15973843176) (lf 693629114774667272) (lf 15973843176) (lf 15973843176))) (node (node (lf 1138699) (lf 1026919677798285323) (lf 8560118003799113007142) (lf 1138699)) (node (lf 1062952877763625100) (lf 7822239236948668891180) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14430134419) (lf 1103492968507588616) (lf 14430134419) (lf 14430134419)) (node (lf 3195139) (lf 6124985642184786214924) (lf 3195139) (lf 3195139))) (node (node (lf 14161191059) (lf 981902375571374166) (lf 8560172056890246201400) (lf 14161191059)) (node (lf 101717107957911) (lf 123157382496308) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101305045) (lf 1130512368456482842) (lf 15101305045) (lf 15101305045)) (node (lf 3506477) (lf 7453313345080875483148) (lf 3506477) (lf 3506477))) (node (node (lf 981886983818403978) (lf 1035926877187244056) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 11732412989545260630046) (lf 1008926175512969270) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 135805726941383) (lf 1130534361105285182) (lf 135805726941383) (lf 135805726941383)) (node (lf 3408215) (lf 7453376399873705295892) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1335431) (lf 810733703893778460) (lf 828746999200677914) (lf 1335431)) (node (lf 15637880999) (lf 7896026204447548293148) (lf 15637880999) (lf 15637880999)) (node (lf 120410416439491) (lf 136354475966548) (lf 120410416439491) (lf 120410416439491)) (node (lf 2023603) (lf 8781397851398063046664) (lf 2023603) (lf 2023603))) (node (node (lf 81000834017453136196747268) (lf 1035927979182309430) (lf 8781650069469870669862) (lf 81000834017453136196747268)) (node (lf 16040583343) (lf 963864884029227052) (lf 16040583343) (lf 16040583343)) (node (lf 12618104422856248672326) (lf 1103483073171226636) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3244301) (lf 675616913140924428) (lf 3244301) (lf 3244301))) (node (node (lf 99516339626131) (lf 128657893703691) (lf 7453367415764194721854) (lf 99516339626131)) (node (lf 9076653869361651826838) (lf 8634031088580233429044) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843423) (lf 1103503965503078436) (lf 1843423) (lf 1843423)) (node (lf 3506487) (lf 909804095912099852) (lf 3506487) (lf 3506487))) (node (node (lf 14832345237) (lf 1035930175722176536) (lf 14832345237) (lf 14832345237)) (node (lf 14161584323) (lf 136351924715578) (lf 14161584323) (lf 14161584323)) (node (lf 136904835916005) (lf 138003608223824) (lf 136904835916005) (lf 136904835916005)) (node (lf 3506533) (lf 7305649325995941199894) (lf 3506533) (lf 3506533)))) (node (node (node (lf 4630618117) (lf 1035913683047514123) (lf 7305739405685070168100) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 1026906483658948636) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465227) (lf 1035951074228093018) (lf 5436465227) (lf 5436465227)) (node (lf 7986798679) (lf 7010591485112017682440) (lf 7986798679) (lf 7986798679))) (node (node (lf 647199) (lf 136351924568075) (lf 7453376411968333201450) (lf 647199)) (node (lf 12148170915) (lf 8412679162496524402732) (lf 12148170915) (lf 12148170915)) (node (lf 9076798001593970114710) (lf 1103483073708097556) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293463) (lf 738667307924226060) (lf 3293463) (lf 3293463))) (node (node (lf 47832447000599) (lf 136355146457194) (lf 1071965570347958342) (lf 47832447000599)) (node (lf 2039993) (lf 8634112153373526245428) (lf 2039993) (lf 2039993)) (node (lf 1876069) (lf 134701583302698) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 693635709696950292) (lf 3547567) (lf 3547567))) (node (node (lf 2617548835) (lf 125351037075480) (lf 2617548835) (lf 2617548835)) (node (lf 125908377182403) (lf 15033008200) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407546245291) (lf 5534689829625983565832) (lf 131407546245291) (lf 131407546245291)) (node (lf 3342703) (lf 882787994900496406) (lf 3342703) (lf 3342703)))) (node (node (node (lf 188423) (lf 1035922479140667403) (lf 765703201487142950) (lf 188423)) (node (lf 24741897609229) (lf 8634103132980131954716) (lf 24741897609229) (lf 24741897609229)) (node (lf 1071978770998051014) (lf 1103463281693196296) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2056413) (lf 8560172030501967134728) (lf 2056413) (lf 2056413))) (node (node (lf 5435957261) (lf 117657073008716) (lf 891820483057057840) (lf 5435957261)) (node (lf 101716973625493) (lf 819754093060210740) (lf 101716973625493) (lf 101716973625493)) (node (lf 1558295504352788506) (lf 1130504671606538262) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227941) (lf 8781397853597086302220) (lf 3227941) (lf 3227941))) (node (node (lf 1261038683667218452) (lf 954857684640038936) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 9224218816401005428890) (lf 136351656247350) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 61029942616135) (lf 16442327088) (lf 61029942616135) (lf 61029942616135)) (node (lf 3440973) (lf 7010591491709087449108) (lf 3440973) (lf 3440973))) (node (node (lf 55528894341157) (lf 1026940568519524376) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821732469624815622) (lf 128657893703752) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676909) (lf 675614714117668872) (lf 15906676909) (lf 15906676909)) (node (lf 100064618266635) (lf 882787995705966614) (lf 100064618266635) (lf 100064618266635))))) (node (node (node (node (lf 286731) (lf 117653515730955) (lf 7453232287984164061210) (lf 286731)) (node (lf 88859811120685952352403462) (lf 810733699665920028) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259970569) (lf 128657893703756) (lf 57729259970569) (lf 57729259970569)) (node (lf 811091) (lf 7305649318299359805448) (lf 811091) (lf 811091))) (node (node (lf 614411) (lf 136351521865739) (lf 7305793449980110340134) (lf 614411)) (node (lf 4228259887) (lf 8412535047308448284716) (lf 4228259887) (lf 4228259887)) (node (lf 186922681647172) (lf 1130525561388253192) (lf 186922681647172) (lf 186922681647172)) (node (lf 3318163) (lf 7010429357724455305228) (lf 3318163) (lf 3318163))) (node (node (lf 12013756563) (lf 1035945568885194763) (lf 8191246182614638837816) (lf 12013756563)) (node (lf 135802102669479) (lf 954862082686812212) (lf 135802102669479) (lf 135802102669479)) (node (lf 6376087639) (lf 1130525562596212762) (lf 6376087639) (lf 6376087639)) (node (lf 3244337) (lf 8781478918390379118604) (lf 3244337) (lf 3244337))) (node (node (lf 15944730714125) (lf 100060658843672) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015844192430) (lf 1053965470321688630) (lf 105015844192430) (lf 105015844192430)) (node (lf 9076870068535266394310) (lf 138001863278660) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3440987) (lf 909808493958610964) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1597579) (lf 819740903416971292) (lf 882790194729222170) (lf 1597579)) (node (lf 15637717129) (lf 1116992773615435804) (lf 15637717129) (lf 15637717129)) (node (lf 1053955576127045770) (lf 1117021364676280404) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1859795) (lf 7231889363602151653384) (lf 1859795) (lf 1859795))) (node (node (lf 702640716170477700) (lf 136351656796214) (lf 7305739408983605051434) (lf 702640716170477700)) (node (lf 1369121227842879504) (lf 954857684640301100) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14430134471) (lf 137998105182220) (lf 14430134471) (lf 14430134471)) (node (lf 3211535) (lf 7453160222693544607756) (lf 3211535) (lf 3211535))) (node (node (lf 117110136348821) (lf 1035953265466703883) (lf 8191264200311683235902) (lf 117110136348821)) (node (lf 1405154423445291032) (lf 8634040095779488186420) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 7181475939) (lf 137999849750566) (lf 7181475939) (lf 7181475939)) (node (lf 3326265) (lf 1044912086343876620) (lf 3326265) (lf 3326265))) (node (node (lf 2080595991) (lf 116553870278680) (lf 2080595991) (lf 2080595991)) (node (lf 15235342531) (lf 8486466146488078221370) (lf 15235342531) (lf 15235342531)) (node (lf 16712016101) (lf 5534653800828964536328) (lf 16712016101) (lf 16712016101)) (node (lf 3424615) (lf 7305658333195195957270) (lf 3424615) (lf 3424615)))) (node (node (node (lf 9463472261) (lf 136349911965724) (lf 7453340379872779288612) (lf 9463472261)) (node (lf 129204361732267) (lf 8486457122796149047324) (lf 129204361732267) (lf 129204361732267)) (node (lf 5302214727) (lf 1117019166055645274) (lf 5302214727) (lf 5302214727)) (node (lf 16712130775) (lf 828737103596027912) (lf 16712130775) (lf 16712130775))) (node (node (lf 1187975) (lf 117656804573256) (lf 8191264189316566958122) (lf 1187975)) (node (lf 12282388627) (lf 1008926174841880620) (lf 12282388627) (lf 12282388627)) (node (lf 16711950549) (lf 1130512368053829652) (lf 16711950549) (lf 16711950549)) (node (lf 3162395) (lf 7305649320498383061004) (lf 3162395) (lf 3162395))) (node (node (lf 84023517546408279848181766) (lf 85767007469592) (lf 1071967769371213898) (lf 84023517546408279848181766)) (node (lf 1414164371814629402) (lf 7896044233139708969014) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1603336999258325028) (lf 1103492970789290026) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3211591) (lf 738671705970737172) (lf 3211591) (lf 3211591))) (node (node (lf 6644097059) (lf 963886874261880856) (lf 6644097059) (lf 6644097059)) (node (lf 1026937276495052932) (lf 123159530078280) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131407411765419) (lf 666607514862911496) (lf 131407411765419) (lf 131407411765419)) (node (lf 3424627) (lf 1071939182068629526) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1237127) (lf 136350985674796) (lf 882796790993518630) (lf 1237127)) (node (lf 1351106279510409228) (lf 6715425585324827770924) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1513254010252525584) (lf 1130488177992351752) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 2007229) (lf 8191246156226359771144) (lf 2007229) (lf 2007229))) (node (node (lf 9731940489) (lf 126453166161996) (lf 108857020432432) (lf 9731940489)) (node (lf 9002857885867424645268) (lf 8486322028001467220020) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610245066955) (lf 1130514567211335702) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260711) (lf 7305676342096147333132) (lf 3260711) (lf 3260711))) (node (node (lf 32437673631771) (lf 1026915279751708696) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685107373) (lf 123157516746806) (lf 12685107373) (lf 12685107373)) (node (lf 61029808136231) (lf 1130507972423172152) (lf 61029808136231) (lf 61029808136231)) (node (lf 3178833) (lf 828743700665794580) (lf 3178833) (lf 3178833))) (node (node (lf 11611185315) (lf 126458870415384) (lf 11611185315) (lf 11611185315)) (node (lf 127007486173379) (lf 136354743484488) (lf 127007486173379) (lf 127007486173379)) (node (lf 7449927727) (lf 7305586267904576503816) (lf 7449927727) (lf 7449927727)) (node (lf 85770966892568) (lf 891795194960723990) (lf 85770966892568) (lf 85770966892568))))) (node (node (node (node (lf 548899) (lf 125353386082328) (lf 765696602269892634) (lf 548899)) (node (lf 15503581351) (lf 1008905283046899740) (lf 15503581351) (lf 15503581351)) (node (lf 1663051) (lf 136354743484492) (lf 1663051) (lf 1663051)) (node (lf 2023669) (lf 747672308155727880) (lf 2023669) (lf 2023669))) (node (node (lf 1663115) (lf 100060390408203) (lf 891803991053746214) (lf 1663115)) (node (lf 4228243495) (lf 837764093523214380) (lf 4228243495) (lf 4228243495)) (node (lf 14295916741) (lf 1130488178260787212) (lf 14295916741) (lf 14295916741)) (node (lf 3178761) (lf 666609716033650700) (lf 3178761) (lf 3178761))) (node (node (lf 29139004497941) (lf 123159933182042) (lf 8191264197013148352568) (lf 29139004497941)) (node (lf 105015642742935) (lf 1035926877187440692) (lf 105015642742935) (lf 105015642742935)) (node (lf 123710025195735) (lf 1130496975964553252) (lf 123710025195735) (lf 123710025195735)) (node (lf 3375413) (lf 7305793435686459179020) (lf 3375413) (lf 3375413))) (node (node (lf 156132597465100) (lf 1026920777309929496) (lf 156132597465100) (lf 156132597465100)) (node (lf 1548473) (lf 1117019163639726134) (lf 1548473) (lf 1548473)) (node (lf 9076870068535266164902) (lf 134703462613062) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3277151) (lf 6789095455934860443670) (lf 3277151) (lf 3277151)))) (node (node (node (lf 7158066364012550996100) (lf 85771235688476) (lf 1071941381092147226) (lf 7158066364012550996100)) (node (lf 127554490237064) (lf 954848888547246108) (lf 127554490237064) (lf 127554490237064)) (node (lf 44535388921925) (lf 1035951073959657558) (lf 44535388921925) (lf 44535388921925)) (node (lf 2040053) (lf 8191120055436793167880) (lf 2040053) (lf 2040053))) (node (node (lf 139275) (lf 963872584167505978) (lf 8560118005998136262698) (lf 139275)) (node (lf 1466419) (lf 1035922479140929580) (lf 1466419) (lf 1466419)) (node (lf 14967038103) (lf 1130485979774369812) (lf 14967038103) (lf 14967038103)) (node (lf 3326223) (lf 6125012663782550487052) (lf 3326223) (lf 3326223))) (node (node (lf 954862087519248530) (lf 136354743804004) (lf 8560181070686570725444) (lf 954862087519248530)) (node (lf 12416639157) (lf 1117012566435643444) (lf 12416639157) (lf 12416639157)) (node (lf 15369789635) (lf 1103489671985922086) (lf 15369789635) (lf 15369789635)) (node (lf 3473723) (lf 6789077440436839301140) (lf 3473723) (lf 3473723))) (node (node (lf 6375596055) (lf 125351037042712) (lf 6375596055) (lf 6375596055)) (node (lf 1613893) (lf 8634058113476532584506) (lf 1613893) (lf 1613893)) (node (lf 1925227) (lf 6272523563778688778248) (lf 1925227) (lf 1925227)) (node (lf 3359083) (lf 765694403246637078) (lf 3359083) (lf 3359083)))) (node (node (node (lf 10000375941) (lf 94562832187403) (lf 8781532974780047196196) (lf 10000375941)) (node (lf 6862972516324592599178) (lf 1008923974744850460) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449731143) (lf 136354744500324) (lf 7449731143) (lf 7449731143)) (node (lf 16577650871) (lf 7305766411889671651336) (lf 16577650871) (lf 16577650871))) (node (node (lf 1695883) (lf 126452897726536) (lf 882806686598234160) (lf 1695883)) (node (lf 31339638464533) (lf 1053965469650599980) (lf 31339638464533) (lf 31339638464533)) (node (lf 16644833492) (lf 1103509461987557396) (lf 16644833492) (lf 16644833492)) (node (lf 3293467) (lf 6272640659568023879692) (lf 3293467) (lf 3293467))) (node (node (lf 117657878806662) (lf 1026906483658555416) (lf 117657878806662) (lf 117657878806662)) (node (lf 105016045559963) (lf 1116994974383554614) (lf 105016045559963) (lf 105016045559963)) (node (lf 130307766132933) (lf 1130531061228175402) (lf 130307766132933) (lf 130307766132933)) (node (lf 3342663) (lf 7453232284685629177876) (lf 3342663) (lf 3342663))) (node (node (lf 15235063971) (lf 1035944469373550616) (lf 15235063971) (lf 15235063971)) (node (lf 43435608825923) (lf 981902372551442504) (lf 43435608825923) (lf 43435608825923)) (node (lf 9224444023324234301610) (lf 7305577260705321746440) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3252619) (lf 828744800177422358) (lf 3252619) (lf 3252619)))) (node (node (node (lf 40133852209157) (lf 98960878764043) (lf 999890383049981990) (lf 40133852209157)) (node (lf 130303739125901) (lf 7896017206044386557996) (lf 130303739125901) (lf 130303739125901)) (node (lf 6107603027) (lf 137997836484616) (lf 6107603027) (lf 6107603027)) (node (lf 1126034063100707004) (lf 8191264170624869285896) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 1543675923) (lf 16643620875) (lf 999910174259494960) (lf 1543675923)) (node (lf 31339772698647) (lf 7896044232040197341236) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956933029675210) (lf 1130534358420930582) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195179) (lf 8781415867995595816972) (lf 3195179) (lf 3195179))) (node (node (lf 50031738707987) (lf 819754091852234776) (lf 50031738707987) (lf 50031738707987)) (node (lf 1548445) (lf 136351656280118) (lf 1548445) (lf 1548445)) (node (lf 128108608643271) (lf 1130514569493037112) (lf 128108608643271) (lf 128108608643271)) (node (lf 3342673) (lf 7231979442191768993812) (lf 3342673) (lf 3342673))) (node (node (lf 11611185285) (lf 136354743484440) (lf 11611185285) (lf 11611185285)) (node (lf 1035941177349128326) (lf 123159530078284) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040943791) (lf 8559964864919107715080) (lf 16040943791) (lf 16040943791)) (node (lf 98965106622488) (lf 8191264178321450680342) (lf 98965106622488) (lf 98965106622488))))) (node (node (node (node (lf 1204357) (lf 16643194887) (lf 765696604417376282) (lf 1204357)) (node (lf 12416508069) (lf 1116991674103791644) (lf 12416508069) (lf 12416508069)) (node (lf 58829979607107) (lf 1008926177526235220) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007219) (lf 7305658325498614562824) (lf 2007219) (lf 2007219))) (node (node (lf 42334217805837) (lf 981884783653765174) (lf 8191264187117543702566) (lf 42334217805837)) (node (lf 12819226795) (lf 8633913990591875072044) (lf 12819226795) (lf 12819226795)) (node (lf 14295802005) (lf 1103475376589717516) (lf 14295802005) (lf 14295802005)) (node (lf 3293449) (lf 5682272791614206427148) (lf 3293449) (lf 3293449))) (node (node (lf 46732801187861) (lf 136354072715354) (lf 1071957873766563896) (lf 46732801187861)) (node (lf 7010591510958326464662) (lf 8043735278220454035508) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123160269373654) (lf 1130507971080994852) (lf 123160269373654) (lf 123160269373654)) (node (lf 3506485) (lf 8560172032700990390284) (lf 3506485) (lf 3506485))) (node (node (lf 14832345243) (lf 954865381221548056) (lf 14832345243) (lf 14832345243)) (node (lf 5033730115) (lf 981886979388538938) (lf 5033730115) (lf 5033730115)) (node (lf 1621353597059760200) (lf 138002265931850) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3375461) (lf 693636811356061718) (lf 3375461) (lf 3375461)))) (node (node (node (lf 2483101701) (lf 963856091224653852) (lf 6789167521225479897124) (lf 2483101701)) (node (lf 58827026571307) (lf 136349911416860) (lf 58827026571307) (lf 58827026571307)) (node (lf 1495239061920104516) (lf 8634112172065223917654) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2023543) (lf 891787497708060680) (lf 2023543) (lf 2023543))) (node (node (lf 253963) (lf 1035930175722176523) (lf 7305793452179133595690) (lf 253963)) (node (lf 3959873587) (lf 8412670155297269645356) (lf 3959873587) (lf 3959873587)) (node (lf 122609976631495) (lf 1103475377126588436) (lf 122609976631495) (lf 122609976631495)) (node (lf 3162391) (lf 7305604284502109274124) (lf 3162391) (lf 3162391))) (node (node (lf 1237015) (lf 136354877718539) (lf 909835981749305414) (lf 1237015)) (node (lf 16711622839) (lf 136354475704372) (lf 16711622839) (lf 16711622839)) (node (lf 15504007331) (lf 134701315129382) (lf 15504007331) (lf 15504007331)) (node (lf 3244351) (lf 7453160227091591118868) (lf 3244351) (lf 3244351))) (node (node (lf 1843357) (lf 116553870311448) (lf 1843357) (lf 1843357)) (node (lf 55530505183301) (lf 1117019163908161594) (lf 55530505183301) (lf 55530505183301)) (node (lf 1630363545429098538) (lf 7305541231908302716936) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3539307) (lf 7305676347593705472022) (lf 3539307) (lf 3539307)))) (node (node (node (lf 13221666949) (lf 954857688331354156) (lf 765703199339659302) (lf 13221666949)) (node (lf 8633913991695749628042) (lf 1026943870812586012) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16040714443) (lf 1117019166726733924) (lf 16040714443) (lf 16040714443)) (node (lf 2056427) (lf 7305793433487435923464) (lf 2056427) (lf 2056427))) (node (node (lf 927837190414745734) (lf 16644104264) (lf 999900278654697520) (lf 927837190414745734)) (node (lf 1387137825643986964) (lf 1117018063456993324) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 50033349713947) (lf 1130493676490096662) (lf 50033349713947) (lf 50033349713947)) (node (lf 3490077) (lf 7305658327697637818380) (lf 3490077) (lf 3490077))) (node (node (lf 31337759301653) (lf 810742494416699416) (lf 31337759301653) (lf 31337759301653)) (node (lf 102816351084699) (lf 123157516714038) (lf 102816351084699) (lf 102816351084699)) (node (lf 9003074085041039229092) (lf 138001460478000) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195211) (lf 6789167512429386874900) (lf 3195211) (lf 3195211))) (node (node (lf 12013887651) (lf 123159664312344) (lf 12013887651) (lf 12013887651)) (node (lf 56630687899719) (lf 136353803845704) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906726117) (lf 8559955857719852957704) (lf 15906726117) (lf 15906726117)) (node (lf 3416479) (lf 7453340372176197894166) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9740205138888510980100) (lf 954862086377865268) (lf 7305739406784581795878) (lf 9740205138888510980100)) (node (lf 1062952877763674276) (lf 8633886968994110799916) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14295916739) (lf 1103489669972656136) (lf 14295916739) (lf 14295916739)) (node (lf 7449862207) (lf 8560289124092278980616) (lf 7449862207) (lf 7449862207))) (node (node (lf 5570256915) (lf 1035944469373550603) (lf 8191210153817619808312) (lf 5570256915)) (node (lf 93696104730989123407855638) (lf 1116994974249336884) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956382669815962) (lf 137999044444186) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3375405) (lf 999876089398820876) (lf 3375405) (lf 3375405))) (node (node (lf 120409073885339) (lf 963869282075574296) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564735) (lf 8043744286519220420662) (lf 1564735) (lf 1564735)) (node (lf 128108608413863) (lf 1130514569895690302) (lf 128108608413863) (lf 128108608413863)) (node (lf 3473749) (lf 7453367392674450538516) (lf 3473749) (lf 3473749))) (node (node (lf 125906229436549) (lf 774704902646890524) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120453701) (lf 136353669611596) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407411994799) (lf 6789095448238279049224) (lf 131407411994799) (lf 131407411994799)) (node (lf 102263909990424) (lf 8560289131788860375062) (lf 102263909990424) (lf 102263909990424)))))) (node (node (node (node (node (lf 286725) (lf 116553869885451) (lf 6272640667264605274138) (lf 286725)) (node (lf 10847144907794593103878) (lf 8633850931400998748188) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729259986953) (lf 136354072313932) (lf 57729259986953) (lf 57729259986953)) (node (lf 1949932) (lf 6272631650169745866760) (lf 1949932) (lf 1949932))) (node (node (lf 106507) (lf 1035926877187244043) (lf 8781478932684030279718) (lf 106507)) (node (lf 1433647) (lf 7896026213243641315372) (lf 1433647) (lf 1433647)) (node (lf 14698569923) (lf 1130514566271811592) (lf 14698569923) (lf 14698569923)) (node (lf 3227907) (lf 6272559594774731063308) (lf 3227907) (lf 3227907))) (node (node (lf 10403111059) (lf 981902375839809622) (lf 8781532985775163473976) (lf 10403111059)) (node (lf 105015777091751) (lf 1026919677798449204) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101304989) (lf 1103492969715548186) (lf 15101304989) (lf 15101304989)) (node (lf 3522861) (lf 828739302619283468) (lf 3522861) (lf 3522861))) (node (node (lf 8043618171440365453450) (lf 1053941275965161496) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819325111) (lf 1117012566569861174) (lf 12819325111) (lf 12819325111)) (node (lf 135805726941351) (lf 1103490773510832196) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490135) (lf 891794095449096212) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1597575) (lf 810733698323546123) (lf 8191183115727181119514) (lf 1597575)) (node (lf 15637733513) (lf 8412535038512355262492) (lf 15637733513) (lf 15637733513)) (node (lf 129207314800843) (lf 8634103163766457532500) (lf 129207314800843) (lf 129207314800843)) (node (lf 2056419) (lf 765686706665242632) (lf 2056419) (lf 2056419))) (node (node (lf 95117487743109) (lf 1053942377691824182) (lf 828755793683021866) (lf 95117487743109)) (node (lf 1071961176664260774) (lf 123156845625388) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12618104422856248672278) (lf 1130507969470382092) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3293453) (lf 6789077436038792790028) (lf 3293453) (lf 3293453))) (node (node (lf 117110136283283) (lf 16644833415) (lf 7453376422963449479230) (lf 117110136283283)) (node (lf 9076653868811560468630) (lf 1117009267900710964) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843421) (lf 1130525563267301412) (lf 1843421) (lf 1843421)) (node (lf 3178809) (lf 8191264172823892541452) (lf 3178809) (lf 3178809))) (node (node (lf 12684861581) (lf 1053944574500093976) (lf 12684861581) (lf 12684861581)) (node (lf 15235326147) (lf 1117009268303364154) (lf 15235326147) (lf 15235326147)) (node (lf 16712016103) (lf 138004279394384) (lf 16712016103) (lf 16712016103)) (node (lf 3539301) (lf 6272640665065582018582) (lf 3539301) (lf 3539301)))) (node (node (node (lf 2483200005) (lf 1053928084040663068) (lf 7453313358275015016484) (lf 2483200005)) (node (lf 90068884532267570048622602) (lf 136349911449628) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5436465223) (lf 1053965472737607770) (lf 5436465223) (lf 5436465223)) (node (lf 7986798647) (lf 7231952413996934955016) (lf 7986798647) (lf 7986798647))) (node (node (lf 647215) (lf 136351925231674) (lf 891806190077001770) (lf 647215)) (node (lf 12148170899) (lf 8486466138791496826924) (lf 12148170899) (lf 12148170899)) (node (lf 15101255893) (lf 1130504671472320532) (lf 15101255893) (lf 15101255893)) (node (lf 3326231) (lf 6789140486433576091660) (lf 3326231) (lf 3326231))) (node (node (lf 84022336846697872777953286) (lf 774704900767711256) (lf 8560289158177139441734) (lf 84022336846697872777953286)) (node (lf 1531963) (lf 1117019163505508404) (lf 1531963) (lf 1531963)) (node (lf 57731139018789) (lf 138000118186026) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195205) (lf 6789095454835348815892) (lf 3195205) (lf 3195205))) (node (node (lf 2885984291) (lf 126450682920984) (lf 2885984291) (lf 2885984291)) (node (lf 125358554259650) (lf 126450682921032) (lf 125358554259650) (lf 125358554259650)) (node (lf 130307900137643) (lf 5682263782215928414216) (lf 130307900137643) (lf 130307900137643)) (node (lf 3482023) (lf 891795194289455126) (lf 3482023) (lf 3482023)))) (node (node (node (lf 319495) (lf 1035922481624170540) (lf 8191120071929467584550) (lf 319495)) (node (lf 26941055082509) (lf 1117018062383251484) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535523156041) (lf 1130484879457419272) (lf 44535523156041) (lf 44535523156041)) (node (lf 2056381) (lf 8781532959386884407304) (lf 2056381) (lf 2056381))) (node (node (lf 3288473609) (lf 119856096297036) (lf 909834881834975280) (lf 3288473609)) (node (lf 9002857885867424759972) (lf 7822239241346715402292) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610379350219) (lf 1130507970141470742) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162407) (lf 6789167508031340363788) (lf 3162407) (lf 3162407))) (node (node (lf 10330428896601853558792) (lf 963864884028997656) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9224227823600260169882) (lf 954863182198439990) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 61029942616103) (lf 16844980272) (lf 61029942616103) (lf 61029942616103)) (node (lf 3457357) (lf 7231952420594004721684) (lf 3457357) (lf 3457357))) (node (node (lf 10773132750418740527108) (lf 1053962166686400536) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 98531217821735768226848774) (lf 16644833352) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1957999) (lf 6789077433839769534472) (lf 1957999) (lf 1957999)) (node (lf 9060286475) (lf 8191237156723686408214) (lf 9060286475) (lf 9060286475))))) (node (node (node (node (lf 548875) (lf 119856096296984) (lf 747682205907861530) (lf 548875)) (node (lf 12282290339) (lf 810733699934355484) (lf 12282290339) (lf 12282290339)) (node (lf 57729796874249) (lf 16644833356) (lf 57729796874249) (lf 57729796874249)) (node (lf 811059) (lf 7453223270889304653832) (lf 811059) (lf 811059))) (node (node (lf 1155211) (lf 136351522578484) (lf 882796791798988838) (lf 1155211)) (node (lf 7449485359) (lf 8486322023603420708908) (lf 7449485359) (lf 7449485359)) (node (lf 186922681647124) (lf 1103463281961631756) (lf 186922681647124) (lf 186922681647124)) (node (lf 3350935) (lf 7231790286609372577804) (lf 3350935) (lf 3350935))) (node (node (lf 14161240211) (lf 1053959969877868630) (lf 8560181064089500958776) (lf 14161240211)) (node (lf 105015642841255) (lf 963869282075770932) (lf 105015642841255) (lf 105015642841255)) (node (lf 6376087631) (lf 1130534358689366042) (lf 6376087631) (lf 6376087631)) (node (lf 3260721) (lf 7231979437793722482700) (lf 3260721) (lf 3260721))) (node (node (lf 156132597514260) (lf 954863182198259736) (lf 156132597514260) (lf 156132597514260)) (node (lf 12819341497) (lf 136354475720758) (lf 12819341497) (lf 12819341497)) (node (lf 9076870068535266394278) (lf 1103503967650562116) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3473755) (lf 999880487445594132) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1335443) (lf 837755296490422283) (lf 7453376403172240179226) (lf 1335443)) (node (lf 15637880969) (lf 1008908581581832220) (lf 15637880969) (lf 15637880969)) (node (lf 1053962173398212746) (lf 8412697199984778100822) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1859763) (lf 7305676339897124077576) (lf 1859763) (lf 1859763))) (node (node (lf 774698310208405636) (lf 102263910105146) (lf 7453313361573549899818) (lf 774698310208405636)) (node (lf 1369121227842879504) (lf 981879282807177260) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14430134423) (lf 1103503963892465676) (lf 14430134423) (lf 14430134423)) (node (lf 3244303) (lf 675616915288408076) (lf 3244303) (lf 3244303))) (node (node (lf 117110136283269) (lf 1053967664244621323) (lf 7453376426261984362564) (lf 117110136283269)) (node (lf 171527639580724) (lf 1117010367412355124) (lf 171527639580724) (lf 171527639580724)) (node (lf 7181492323) (lf 1103483074916057126) (lf 7181492323) (lf 7181492323)) (node (lf 3359035) (lf 5682272796012252938260) (lf 3359035) (lf 3359035))) (node (node (lf 4228112411) (lf 117653516124184) (lf 4228112411) (lf 4228112411)) (node (lf 14161633475) (lf 1117010367815008314) (lf 14161633475) (lf 14161633475)) (node (lf 1908965) (lf 5682227753418909384712) (lf 1908965) (lf 1908965)) (node (lf 3457383) (lf 7453232285785140805654) (lf 3457383) (lf 3457383)))) (node (node (node (lf 10000343173) (lf 810742494416699403) (lf 7305793448880598712356) (lf 10000343173)) (node (lf 102815948431523) (lf 8634031075386093895708) (lf 102815948431523) (lf 102815948431523)) (node (lf 6375989323) (lf 1117021365078933594) (lf 6375989323) (lf 6375989323)) (node (lf 16712130743) (lf 8191183105831576469512) (lf 16712130743) (lf 16712130743))) (node (node (lf 1433745) (lf 119856096297032) (lf 8560199070791429079082) (lf 1433745)) (node (lf 12550824099) (lf 1117012565898772524) (lf 12550824099) (lf 12550824099)) (node (lf 15034138836) (lf 1130514567077117972) (lf 15034138836) (lf 15034138836)) (node (lf 3195163) (lf 7453223273088327909388) (lf 3195163) (lf 3195163))) (node (node (lf 84023517546408279781031942) (lf 954848888546885656) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1414164371814563866) (lf 8043618185729653817398) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1603338648727093284) (lf 1130514568553513002) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3227975) (lf 6789140490831622602772) (lf 3227975) (lf 3227975))) (node (node (lf 11208532131) (lf 981901273039798296) (lf 11208532131) (lf 11208532131)) (node (lf 1026937276495052932) (lf 1026937269984591944) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 129207851638955) (lf 6789068426640514777096) (lf 129207851638955) (lf 129207851638955)) (node (lf 3473779) (lf 7010591492808599076886) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1368199) (lf 136350984929291) (lf 891803990382477350) (lf 1368199)) (node (lf 103915460059301) (lf 810742495758942252) (lf 103915460059301) (lf 103915460059301)) (node (lf 1513254010252492816) (lf 1130493675550572552) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1941725) (lf 8560181037701221892104) (lf 1941725) (lf 1941725))) (node (node (lf 1187981) (lf 128649974611979) (lf 999907975236206640) (lf 1187981)) (node (lf 1499191) (lf 8633895980591412068404) (lf 1499191) (lf 1499191)) (node (lf 122610245066907) (lf 134700241387542) (lf 122610245066907) (lf 122610245066907)) (node (lf 3309863) (lf 7453250294686092181516) (lf 3309863) (lf 3309863))) (node (node (lf 50031738724379) (lf 1035922479140667416) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107357) (lf 1026920777310109750) (lf 12685107357) (lf 12685107357)) (node (lf 108203214782563847118798918) (lf 1103489673193881656) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211601) (lf 8191183112428646236180) (lf 3211601) (lf 3211601))) (node (node (lf 12148056227) (lf 128657893703704) (lf 12148056227) (lf 12148056227)) (node (lf 127008023044291) (lf 1053968763756265544) (lf 127008023044291) (lf 127008023044291)) (node (lf 13503516619794991923246) (lf 7453160220494521352200) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 85763786211339) (lf 8191246163922941165590) (lf 85763786211339) (lf 85763786211339))))) (node (node (node (node (lf 77978150488493595035746308) (lf 126452897726488) (lf 7231889373497756303386) (lf 77978150488493595035746308)) (node (lf 15503646887) (lf 8412526031313100505116) (lf 15503646887) (lf 15503646887)) (node (lf 58829174317131) (lf 136354877718604) (lf 58829174317131) (lf 58829174317131)) (node (lf 2056437) (lf 6789149491433807593480) (lf 2056437) (lf 2056437))) (node (node (lf 1155085) (lf 100064886882358) (lf 8191246172719034187814) (lf 1155085)) (node (lf 7449468967) (lf 837764093791649836) (lf 7449468967) (lf 7449468967)) (node (lf 14295916693) (lf 1103472078054785036) (lf 14295916693) (lf 14295916693)) (node (lf 3211529) (lf 8191020978444014092300) (lf 3211529) (lf 3211529))) (node (node (lf 46731190542357) (lf 1035947767908483083) (lf 8781560007372927746104) (lf 46731190542357)) (node (lf 135802505322663) (lf 1053941275965358132) (lf 135802505322663) (lf 135802505322663)) (node (lf 123710025195727) (lf 134701180649508) (lf 123710025195727) (lf 123710025195727)) (node (lf 3391797) (lf 7453367388276404027404) (lf 3391797) (lf 3391797))) (node (node (lf 10537361557) (lf 1035927976698888216) (lf 10537361557) (lf 10537361557)) (node (lf 12752224440) (lf 1117021362663014454) (lf 12752224440) (lf 12752224440)) (node (lf 9076870067985174806694) (lf 138001997496390) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3318163) (lf 7231817313704694988822) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1089541) (lf 954848891969896476) (lf 6789149506826970382372) (lf 1089541)) (node (lf 127555698213000) (lf 123155771883548) (lf 127555698213000) (lf 127555698213000)) (node (lf 44535388921869) (lf 1053965472469172310) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007269) (lf 8781415865796572561416) (lf 2007269) (lf 2007269))) (node (node (lf 253969) (lf 981886982677020730) (lf 8781478934883053535274) (lf 253969)) (node (lf 3691421747) (lf 1053936877918847020) (lf 3691421747) (lf 3691421747)) (node (lf 16577650887) (lf 1130488178797658132) (lf 16577650887) (lf 16577650887)) (node (lf 3195157) (lf 6272586616372495335436) (lf 3195157) (lf 3195157))) (node (node (lf 954862087049461892) (lf 1053968763756265483) (lf 8781541999571487998020) (lf 954862087049461892)) (node (lf 12416639157) (lf 1026943872423198772) (lf 12416639157) (lf 12416639157)) (node (lf 15369789603) (lf 1130511269750145062) (lf 15369789603) (lf 15369789603)) (node (lf 3506491) (lf 7010438369321756573716) (lf 3506491) (lf 3506491))) (node (node (lf 6375858207) (lf 126450682888216) (lf 6375858207) (lf 6375858207)) (node (lf 46734412128323) (lf 1117012566838296634) (lf 46734412128323) (lf 46734412128323)) (node (lf 61030076604459) (lf 630578717843881992) (lf 61030076604459) (lf 61030076604459)) (node (lf 3441003) (lf 6789167513528898502678) (lf 3441003) (lf 3441003)))) (node (node (node (lf 11074117765) (lf 94567328710700) (lf 891802891542118436) (lf 11074117765)) (node (lf 8633859947400709554314) (lf 1117010365801742364) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449862223) (lf 1053968771675144294) (lf 7449862223) (lf 7449862223)) (node (lf 1117028512710705334) (lf 7453340364479616499720) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1433735) (lf 126450682888203) (lf 891813885987192880) (lf 1433735)) (node (lf 1387139475112869924) (lf 136354475638828) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1794139) (lf 1130531059751780372) (lf 1794139) (lf 1794139)) (node (lf 3375389) (lf 747674507178983436) (lf 3375389) (lf 3375389))) (node (node (lf 963870385950048390) (lf 1035913683047514136) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015911276715) (lf 100060658991158) (lf 105015911276715) (lf 105015911276715)) (node (lf 130307766132901) (lf 1130534359763107882) (lf 130307766132901) (lf 130307766132901)) (node (lf 3408201) (lf 747678907372978196) (lf 3408201) (lf 3408201))) (node (node (lf 11476983971) (lf 1053958868151468056) (lf 11476983971) (lf 11476983971)) (node (lf 56629748359235) (lf 1026938369496236104) (lf 56629748359235) (lf 56629748359235)) (node (lf 9224435015574619766954) (lf 7453151213295266594824) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3449251) (lf 8191183113528157863958) (lf 3449251) (lf 3449251)))) (node (node (node (lf 40133852274697) (lf 98961147199499) (lf 1071947978161651750) (lf 40133852274697)) (node (lf 103915460010125) (lf 1008905284120641580) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107619411) (lf 1103483072902791176) (lf 6107619411) (lf 6107619411)) (node (lf 909407) (lf 999873890375827464) (lf 909407) (lf 909407))) (node (node (lf 1812111379) (lf 16644137036) (lf 1071967769371164720) (lf 1812111379)) (node (lf 34638307680279) (lf 1008908583192444980) (lf 34638307680279) (lf 34638307680279)) (node (lf 9224371956933029675162) (lf 1130493676758532122) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244331) (lf 828739301008605196) (lf 3244331) (lf 3244331))) (node (node (lf 85231410240267290920763402) (lf 98960878764056) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12685058221) (lf 1008922876978036790) (lf 12685058221) (lf 12685058221)) (node (lf 131407277777095) (lf 134702523088952) (lf 131407277777095) (lf 131407277777095)) (node (lf 3375445) (lf 7453340371076686266388) (lf 3375445) (lf 3375445))) (node (node (lf 15369347237) (lf 136354877718552) (lf 15369347237) (lf 15369347237)) (node (lf 1035945575395639430) (lf 1026937269984591948) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911055) (lf 8781325793804024987656) (lf 16040911055) (lf 16040911055)) (node (lf 98965375057944) (lf 999881586957221910) (lf 98965375057944) (lf 98965375057944))))) (node (node (node (node (lf 1335429) (lf 16644104216) (lf 909811792090628122) (lf 1335429)) (node (lf 11208532105) (lf 819740898920677404) (lf 11208532105) (lf 11208532105)) (node (lf 99739700883462732043010058) (lf 1117012568583127124) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056439) (lf 7453232278088559411208) (lf 2056439) (lf 2056439))) (node (node (lf 80999653353768227677749252) (lf 123157517230134) (lf 8781559997477323096102) (lf 80999653353768227677749252)) (node (lf 16040452267) (lf 1116994973712465964) (lf 16040452267) (lf 16040452267)) (node (lf 9003002017000365523092) (lf 1130496974353940492) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3326217) (lf 6051207673089068548108) (lf 3326217) (lf 3326217))) (node (node (lf 83417800140907063963435012) (lf 125359359058020) (lf 8560289150480558047288) (lf 83417800140907063963435012)) (node (lf 9076653869361651925158) (lf 1008922876843819060) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123160269373646) (lf 1103489671851704356) (lf 123160269373646) (lf 123160269373646)) (node (lf 3522869) (lf 8781532961585907662860) (lf 3522869) (lf 3522869))) (node (node (lf 86322065875085) (lf 963872580610506776) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033746499) (lf 1026922976333332538) (lf 5033746499) (lf 5033746499)) (node (lf 1621353597059760200) (lf 1130525565817438282) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3391845) (lf 8191048005539336503318) (lf 3391845) (lf 3391845)))) (node (node (node (lf 4630585349) (lf 963856091493089308) (lf 7453250307880231714852) (lf 4630585349)) (node (lf 58827831877675) (lf 954848888547278876) (lf 58827831877675) (lf 58827831877675)) (node (lf 1495239061920104460) (lf 1117019165787209814) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 974951) (lf 909801896485978120) (lf 974951) (lf 974951))) (node (node (lf 385035) (lf 1035930178205564986) (lf 7453367404769078444074) (lf 385035)) (node (lf 3959840787) (lf 8634031084182186917932) (lf 3959840787) (lf 3959840787)) (node (lf 122609976533143) (lf 1130496974890811412) (lf 122609976533143) (lf 122609976533143)) (node (lf 3211543) (lf 7453178237092054122508) (lf 3211543) (lf 3211543))) (node (node (lf 30238247673875) (lf 136354878021734) (lf 8781560015069509140550) (lf 30238247673875)) (node (lf 1515701) (lf 8486529193584326639668) (lf 1515701) (lf 1515701)) (node (lf 15772442819) (lf 137999850012710) (lf 15772442819) (lf 15772442819)) (node (lf 3277119) (lf 675621313334919188) (lf 3277119) (lf 3277119))) (node (node (lf 1843345) (lf 117653516156952) (lf 1843345) (lf 1843345)) (node (lf 55531042054213) (lf 1117021362931449914) (lf 55531042054213) (lf 55531042054213)) (node (lf 1630363545428901930) (lf 7453115184498247565320) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3244399) (lf 7453250300183650320406) (lf 3244399) (lf 3244399)))) (node (node (node (lf 13221798021) (lf 963864884028997639) (lf 6789167522324991524902) (lf 13221798021)) (node (lf 1417261) (lf 1035951070067343388) (lf 1417261) (lf 1417261)) (node (lf 14966972615) (lf 1117021365750022244) (lf 14966972615) (lf 14966972615)) (node (lf 2056411) (lf 7453367386077380771848) (lf 2056411) (lf 2056411))) (node (node (lf 1187857) (lf 16644137032) (lf 1044936275599491120) (lf 1187857)) (node (lf 1387139475112755220) (lf 1117019162968637484) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1558297154224275530) (lf 1130494776001740822) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3522845) (lf 7453232280287582666764) (lf 3522845) (lf 3522845))) (node (node (lf 31337759301641) (lf 819749693805658136) (lf 31337759301641) (lf 31337759301641)) (node (lf 9224227824150620029098) (lf 1026920777310076982) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9003074083391570215076) (lf 134703328297008) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244363) (lf 7453250299084138692628) (lf 3244363) (lf 3244363))) (node (node (lf 15235113123) (lf 1053959967663112216) (lf 15235113123) (lf 15235113123)) (node (lf 56630151012419) (lf 123159932780616) (lf 56630151012419) (lf 56630151012419)) (node (lf 15906726061) (lf 5682272789415183171592) (lf 15906726061) (lf 15906726061)) (node (lf 3359103) (lf 8191210135125922136086) (lf 3359103) (lf 3359103)))) (node (node (node (lf 9740205143287027277830) (lf 963869285364187188) (lf 7453313359374526644262) (lf 9740205143287027277830)) (node (lf 1062944631225090188) (lf 1116991675177533484) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14295916691) (lf 1130511267736879112) (lf 14295916691) (lf 14295916691)) (node (lf 1720439936224313406) (lf 5534689831825006821388) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 10134659219) (lf 1053958870366240852) (lf 7305793459875714990136) (lf 10134659219)) (node (lf 93696104703966975552176150) (lf 98961147363380) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 15101305051) (lf 1130504671874973722) (lf 15101305051) (lf 15101305051)) (node (lf 3391789) (lf 1071933684510490636) (lf 3391789) (lf 3391789))) (node (node (lf 120409073868947) (lf 981883680853491736) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638576148527) (lf 1008923976489680950) (lf 34638576148527) (lf 34638576148527)) (node (lf 131407143526599) (lf 134702925742142) (lf 131407143526599) (lf 131407143526599)) (node (lf 3490133) (lf 882786896194338836) (lf 3490133) (lf 3490133))) (node (node (lf 8412526040113556504708) (lf 7822194192156302082076) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259987013) (lf 123159664312396) (lf 57729259987013) (lf 57729259987013)) (node (lf 1076488969238724782) (lf 7231817306008113594376) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 9060286488) (lf 8781650060673777647638) (lf 9060286488) (lf 9060286488)))))) (node (node (node (node (node (lf 548869) (lf 116557561364504) (lf 6789149501329412243482) (lf 548869)) (node (lf 10847144912192639614982) (lf 1116987276057215004) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729796874309) (lf 125359358771276) (lf 57729796874309) (lf 57729796874309)) (node (lf 1949928) (lf 738665108900970504) (lf 1949928) (lf 1949928))) (node (node (lf 221195) (lf 1053941275965161483) (lf 7453340380972290916390) (lf 221195)) (node (lf 3288719403) (lf 8043600165833586163756) (lf 3288719403) (lf 3288719403)) (node (lf 14698569875) (lf 134699301863432) (lf 14698569875) (lf 14698569875)) (node (lf 3252619) (lf 666609713886167052) (lf 3252619) (lf 3252619))) (node (node (lf 12013723795) (lf 123159664312331) (lf 7453376419664914595896) (lf 12013723795)) (node (lf 105015777091735) (lf 1053941275965325364) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832803997) (lf 1130514567479771162) (lf 14832803997) (lf 14832803997)) (node (lf 3178801) (lf 8191183108030599725068) (lf 3178801) (lf 3178801))) (node (node (lf 981886983751221386) (lf 136351521865752) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12819325103) (lf 1026943872557416502) (lf 12819325103) (lf 12819325103)) (node (lf 131407143297191) (lf 1130512371275055172) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359067) (lf 8191246162823429537812) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1204363) (lf 810733704162213916) (lf 7453340374375221149722) (lf 1204363)) (node (lf 12416491657) (lf 8486322014807327686684) (lf 12416491657) (lf 12416491657)) (node (lf 129207314768067) (lf 1117018066141347924) (lf 129207314768067) (lf 129207314768067)) (node (lf 2056403) (lf 6789167505832317108232) (lf 2056403) (lf 2056403))) (node (node (lf 95118293049477) (lf 136351656763446) (lf 909820588183650346) (lf 95118293049477)) (node (lf 1369121227842879504) (lf 1026915279751938092) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 12618104419007622332438) (lf 1103492968776024076) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3326221) (lf 7231799293808627335180) (lf 3326221) (lf 3326221))) (node (node (lf 99516339626117) (lf 16644833291) (lf 891817185193279550) (lf 99516339626117)) (node (lf 1515577) (lf 1008923976355463220) (lf 1515577) (lf 1515577)) (node (lf 1859683) (lf 1130534359360454692) (lf 1859683) (lf 1859683)) (node (lf 3227961) (lf 8560199054298754662412) (lf 3227961) (lf 3227961))) (node (node (lf 14832345229) (lf 136351924568088) (lf 14832345229) (lf 14832345229)) (node (lf 13624729795) (lf 8043744288718243676218) (lf 13624729795) (lf 13624729795)) (node (lf 1908967) (lf 138004682096720) (lf 1908967) (lf 1908967)) (node (lf 3359079) (lf 6789149499130388987926) (lf 3359079) (lf 3359079)))) (node (node (node (lf 4630683653) (lf 136349911932956) (lf 828752496758816804) (lf 4630683653)) (node (lf 90068884532267569981440010) (lf 1008922875233206300) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6376005711) (lf 136354476015706) (lf 6376005711) (lf 6376005711)) (node (lf 7986667575) (lf 7305739390291907379208) (lf 7986667575) (lf 7986667575))) (node (node (lf 81605370723245044590002182) (lf 9328754760) (lf 8560181056392919564330) (lf 81605370723245044590002182)) (node (lf 12550856883) (lf 8634040091381441675308) (lf 12550856883) (lf 12550856883)) (node (lf 16711868629) (lf 1130507970007253012) (lf 16711868629) (lf 16711868629)) (node (lf 3408153) (lf 7010501415318493364236) (lf 3408153) (lf 3408153))) (node (node (lf 84023517438318590189256710) (lf 819740897712504856) (lf 8781650087062056714310) (lf 84023517438318590189256710)) (node (lf 34638576050203) (lf 1117021362528796724) (lf 34638576050203) (lf 34638576050203)) (node (lf 1603338648727339076) (lf 1130507971483648042) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3227973) (lf 7453178241490100633620) (lf 3227973) (lf 3227973))) (node (node (lf 2886000675) (lf 128649974611992) (lf 2886000675) (lf 2886000675)) (node (lf 116561454579844) (lf 128649974612040) (lf 116561454579844) (lf 116561454579844)) (node (lf 131407411962059) (lf 6124985639985762959368) (lf 131407411962059) (lf 131407411962059)) (node (lf 3359091) (lf 909809593067372566) (lf 3359091) (lf 3359091)))) (node (node (node (lf 581639) (lf 1053936877918584843) (lf 8781415882289246978086) (lf 581639)) (node (lf 1351106279510458404) (lf 1117019161894895644) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 12396576851988690042896) (lf 1103464381204840456) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007277) (lf 7453376393276635529224) (lf 2007277) (lf 2007277))) (node (node (lf 5435957257) (lf 125351037075467) (lf 107757508788272) (lf 5435957257)) (node (lf 9002857885867424759956) (lf 7896026217641687826484) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610379350171) (lf 1103489670912180246) (lf 122610379350171) (lf 122610379350171)) (node (lf 3211559) (lf 7010528436916257636364) (lf 3211559) (lf 3211559))) (node (node (lf 1261038683667218440) (lf 981879282806915096) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1548475) (lf 963870381587398710) (lf 1548475) (lf 1548475)) (node (lf 65427989127207) (lf 138003608223792) (lf 65427989127207) (lf 65427989127207)) (node (lf 3490125) (lf 7305739396888977145876) (lf 3490125) (lf 3490125))) (node (node (lf 10773348923200854310916) (lf 136354072313880) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98531217821735768159698950) (lf 1035953265466703944) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449960551) (lf 7010438362724686807048) (lf 7449960551) (lf 7449960551)) (node (lf 117656804573195) (lf 8560172038198548529174) (lf 117656804573195) (lf 117656804573195))))) (node (node (node (node (lf 286739) (lf 15033491480) (lf 8191102050933888303130) (lf 286739)) (node (lf 15503515811) (lf 7822230220953321111580) (lf 15503515811) (lf 15503515811)) (node (lf 12101532530700077023300) (lf 1035953265466703948) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 679987) (lf 8191093033839028895752) (lf 679987) (lf 679987))) (node (node (lf 1269899) (lf 837769595577647158) (lf 8191237165519779430438) (lf 1269899)) (node (lf 3154468903) (lf 8633895976193365557292) (lf 3154468903) (lf 3154468903)) (node (lf 1531270608053633044) (lf 1130484879725854732) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3416479) (lf 7305577262904345001996) (lf 3416479) (lf 3416479))) (node (node (lf 7748434236364146507923) (lf 136353804279894) (lf 8781541992974418231352) (lf 7748434236364146507923)) (node (lf 105015642841239) (lf 123157382529076) (lf 105015642841239) (lf 105015642841239)) (node (lf 6376054815) (lf 1130494776941264932) (lf 6376054815) (lf 6376054815)) (node (lf 3309873) (lf 7453340366678639755276) (lf 3309873) (lf 3309873))) (node (node (lf 156132597514252) (lf 963870381587218456) (lf 156132597514252) (lf 156132597514252)) (node (lf 1564861) (lf 1117018064128081974) (lf 1564861) (lf 1564861)) (node (lf 8781695141208057757862) (lf 1130525565414785092) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3490139) (lf 1044916484390387732) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1597587) (lf 837755301926486044) (lf 8191264180520473935898) (lf 1597587)) (node (lf 101166211170440) (lf 1116994972638724124) (lf 101166211170440) (lf 101166211170440)) (node (lf 1053962173196812426) (lf 8634058128869695373398) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1728691) (lf 7453250292487068925960) (lf 1728691) (lf 1728691))) (node (node (lf 774704907479523466) (lf 954865381221548043) (lf 828755795293700138) (lf 774704907479523466)) (node (lf 167129056133136) (lf 123156845658156) (lf 167129056133136) (lf 167129056133136)) (node (lf 14967038151) (lf 1130525561656688652) (lf 14967038151) (lf 14967038151)) (node (lf 3260687) (lf 8191029985643268849676) (lf 3260687) (lf 3260687))) (node (node (lf 810733704834072708) (lf 136354743771236) (lf 891820483728162884) (lf 810733704834072708)) (node (lf 171527639580696) (lf 1008926175378751540) (lf 171527639580696) (lf 171527639580696)) (node (lf 15504023779) (lf 1130504672680280102) (lf 15504023779) (lf 15504023779)) (node (lf 3391803) (lf 6124994653782087483412) (lf 3391803) (lf 3391803))) (node (node (lf 6375596059) (lf 119852807815192) (lf 6375596059) (lf 6375596059)) (node (lf 15235375299) (lf 1008926175781404730) (lf 15235375299) (lf 15235375299)) (node (lf 16712016101) (lf 6051162634893771505672) (lf 16712016101) (lf 16712016101)) (node (lf 3309929) (lf 747680006884605974) (lf 3309929) (lf 3309929)))) (node (node (node (lf 11074084997) (lf 819749699509993516) (lf 882795692287361060) (lf 11074084997)) (node (lf 129205167038635) (lf 1117009266290098204) (lf 129205167038635) (lf 129205167038635)) (node (lf 7449731147) (lf 1035953273654001764) (lf 7449731147) (lf 7449731147)) (node (lf 16577781975) (lf 8560117987306438590472) (lf 16577781975) (lf 16577781975))) (node (node (lf 1695889) (lf 15033491528) (lf 8781559999676346351658) (lf 1695889)) (node (lf 12550824083) (lf 1026943871886327852) (lf 12550824083) (lf 12550824083)) (node (lf 16644751572) (lf 137998642053140) (lf 16644751572) (lf 16644751572)) (node (lf 3244315) (lf 8191093036038052151308) (lf 3244315) (lf 3244315))) (node (node (lf 118209782145171) (lf 963856087935844376) (lf 118209782145171) (lf 118209782145171)) (node (lf 1414162721943142426) (lf 1008908583326662710) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 128108474425509) (lf 138000118448170) (lf 128108474425509) (lf 128108474425509)) (node (lf 3260743) (lf 7453223277486374420500) (lf 3260743) (lf 3260743))) (node (node (lf 11476967587) (lf 123159530078232) (lf 11476967587) (lf 11476967587)) (node (lf 125358554259588) (lf 1053958868151468104) (lf 125358554259588) (lf 125358554259588)) (node (lf 9224444023324234498250) (lf 7010429355525432049672) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3506547) (lf 7231952421693516349462) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1630343) (lf 136350985707564) (lf 909818389160394790) (lf 1630343)) (node (lf 95119232770189) (lf 810742496027377708) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 1130494775062216712) (lf 1728595) (lf 1728595)) (node (lf 1941693) (lf 8781541966586139164680) (lf 1941693) (lf 1941693))) (node (node (lf 1187977) (lf 128652189450316) (lf 1044943972181000240) (lf 1187977)) (node (lf 34638441930791) (lf 1116992775226048564) (lf 34638441930791) (lf 34638441930791)) (node (lf 122610245001371) (lf 137998776270870) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326247) (lf 765688907835981836) (lf 3326247) (lf 3326247))) (node (node (lf 50029859659795) (lf 1053936877918584856) (lf 50029859659795) (lf 50029859659795)) (node (lf 1548469) (lf 1035927976699068470) (lf 1548469) (lf 1548469)) (node (lf 108203214782563847118798886) (lf 1103490772705525816) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244369) (lf 8560117993903508357140) (lf 3244369) (lf 3244369))) (node (node (lf 125906229436579) (lf 16644833304) (lf 125906229436579) (lf 125906229436579)) (node (lf 127008023109831) (lf 136354877718600) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943847) (lf 675614716265152520) (lf 16040943847) (lf 16040943847)) (node (lf 85771235328024) (lf 8560181045397803286550) (lf 85771235328024) (lf 85771235328024))))) (node (node (node (node (lf 1106053) (lf 126450682494987) (lf 7305676349792728727578) (lf 1106053)) (node (lf 127005875298467) (lf 8486313007608072929308) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829979623499) (lf 136355146186828) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007267) (lf 7010510420318724866056) (lf 2007267) (lf 2007267))) (node (node (lf 42333143965709) (lf 954863182198259723) (lf 8560181054193896308774) (lf 42333143965709)) (node (lf 7449600047) (lf 7896044227642150830124) (lf 7449600047) (lf 7449600047)) (node (lf 14832804037) (lf 1130493675819008012) (lf 14832804037) (lf 14832804037)) (node (lf 3227913) (lf 8559955859918876213260) (lf 3227913) (lf 3227913))) (node (node (lf 29138736029701) (lf 1053962168901124186) (lf 999900278654894136) (lf 29138736029701)) (node (lf 135802505322647) (lf 136351522062388) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245099727) (lf 137999715532836) (lf 122610245099727) (lf 122610245099727)) (node (lf 3424565) (lf 882782498147827724) (lf 3424565) (lf 3424565))) (node (node (lf 10537361549) (lf 136351656099864) (lf 10537361549) (lf 10537361549)) (node (lf 1597507) (lf 102259682246714) (lf 1597507) (lf 1597507)) (node (lf 1908841) (lf 1130525565549002822) (lf 1908841) (lf 1908841)) (node (lf 3342687) (lf 7305604289999667413014) (lf 3342687) (lf 3342687)))) (node (node (node (lf 872488965) (lf 954848888546885643) (lf 7231871364596804927524) (lf 872488965)) (node (lf 127555698196616) (lf 1026906483658915868) (lf 127555698196616) (lf 127555698196616)) (node (lf 42336231399437) (lf 136354475982934) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007253) (lf 828737101985349640) (lf 2007253) (lf 2007253))) (node (node (lf 385041) (lf 123157785698362) (lf 7453340383171314171946) (lf 385041)) (node (lf 3959857203) (lf 136350985191468) (lf 3959857203) (lf 3959857203)) (node (lf 14430036119) (lf 1103472078591655956) (lf 14430036119) (lf 14430036119)) (node (lf 3227925) (lf 6789095450437302304780) (lf 3227925) (lf 3227925))) (node (node (lf 7822230220957683957892) (lf 1053968765970890854) (lf 999906875724660804) (lf 7822230220957683957892)) (node (lf 136901614297269) (lf 1035951071677956148) (lf 136901614297269) (lf 136901614297269)) (node (lf 15772475619) (lf 1130512369261789222) (lf 15772475619) (lf 15772475619)) (node (lf 3522875) (lf 7231799298206673846292) (lf 3522875) (lf 3522875))) (node (node (lf 1286289) (lf 128649974579224) (lf 1286289) (lf 1286289)) (node (lf 55531042021443) (lf 136354475753530) (lf 55531042021443) (lf 55531042021443)) (node (lf 58830516477995) (lf 6789032397843495747592) (lf 58830516477995) (lf 58830516477995)) (node (lf 3457387) (lf 7010528442413815775254) (lf 3457387) (lf 3457387)))) (node (node (node (lf 13221601413) (lf 94563100622859) (lf 8191246171619522560036) (lf 13221601413)) (node (lf 8633913991695816810634) (lf 1008926173768138780) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 13893198023) (lf 136354878718054) (lf 13893198023) (lf 13893198023)) (node (lf 16712016057) (lf 8191210127429340741640) (lf 16712016057) (lf 16712016057))) (node (node (lf 1695879) (lf 128649974579211) (lf 909828284765110320) (lf 1695879)) (node (lf 1387139475112869908) (lf 8486529189186280128556) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 52232909905947) (lf 1130534358286712852) (lf 52232909905947) (lf 52232909905947)) (node (lf 3440925) (lf 6789149493632830849036) (lf 3440925) (lf 3440925))) (node (node (lf 117659959222406) (lf 1053928081825431576) (lf 117659959222406) (lf 117659959222406)) (node (lf 105015911276699) (lf 954863182198407222) (lf 105015911276699) (lf 105015911276699)) (node (lf 128108474179749) (lf 134702522892336) (lf 128108474179749) (lf 128108474179749)) (node (lf 3457353) (lf 8191102047635353419796) (lf 3457353) (lf 3457353))) (node (node (lf 12013854883) (lf 136353669611544) (lf 12013854883) (lf 12013854883)) (node (lf 47834058006599) (lf 1035945568885194824) (lf 47834058006599) (lf 47834058006599)) (node (lf 9224444022773874507946) (lf 666607517010395144) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3187075) (lf 8560117995003019984918) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9739988966106397196292) (lf 954862086109429812) (lf 7010591501604692099110) (lf 9739988966106397196292)) (node (lf 130303739076749) (lf 8412526040109193527340) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430150867) (lf 1130504670667014152) (lf 14430150867) (lf 14430150867)) (node (lf 909375) (lf 1044909887320621064) (lf 909375) (lf 909375))) (node (node (lf 1812127763) (lf 981901276328181844) (lf 7305766438277950718008) (lf 1812127763)) (node (lf 34638307581975) (lf 8486340042399976734772) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224371956933029609626) (lf 1130494776270176282) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260715) (lf 909804095509233676) (lf 3260715) (lf 3260715))) (node (node (lf 85232590831888008332066826) (lf 98961147199512) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12685058205) (lf 8412670160794827784246) (lf 12685058205) (lf 12685058205)) (node (lf 131407277777063) (lf 1130525564609478712) (lf 131407277777063) (lf 131407277777063)) (node (lf 3391829) (lf 855765298430066708) (lf 3391829) (lf 3391829))) (node (node (lf 12148056197) (lf 136355146186776) (lf 12148056197) (lf 12148056197)) (node (lf 1035945575865442438) (lf 1035944469373550668) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16040911023) (lf 6125012661583527231496) (lf 16040911023) (lf 16040911023)) (node (lf 100064886702104) (lf 1044917583902015510) (lf 100064886702104) (lf 100064886702104))))) (node (node (node (node (lf 1597573) (lf 16644136984) (lf 7305739400187512029210) (lf 1597573)) (node (lf 15637733541) (lf 819740899189112860) (lf 15637733541) (lf 15637733541)) (node (lf 99740291179273090748661770) (lf 1026943874570682452) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023651) (lf 747672310303211528) (lf 2023651) (lf 2023651))) (node (node (lf 81000833945388945089052676) (lf 123157516566539) (lf 999890383050244134) (lf 81000833945388945089052676)) (node (lf 12819226791) (lf 94563100852268) (lf 12819226791) (lf 12819226791)) (node (lf 1761367) (lf 134699570036748) (lf 1761367) (lf 1761367)) (node (lf 3178765) (lf 6124994649384040972300) (lf 3178765) (lf 3178765))) (node (node (lf 83418980732527781374738436) (lf 125359358771211) (lf 8781650079365475319864) (lf 83418980732527781374738436)) (node (lf 9076653869361651925142) (lf 8412670159695316156468) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123160269340878) (lf 1130514568150859812) (lf 123160269340878) (lf 123160269340878)) (node (lf 3359031) (lf 7453376395475658784780) (lf 3359031) (lf 3359031))) (node (node (lf 10537312397) (lf 123157785034776) (lf 10537312397) (lf 10537312397)) (node (lf 13356277955) (lf 136351924682810) (lf 13356277955) (lf 13356277955)) (node (lf 197919140266056) (lf 1130534361910591562) (lf 197919140266056) (lf 197919140266056)) (node (lf 3424613) (lf 6272631657866327261206) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1409392645) (lf 123155771523083) (lf 828752495148138532) (lf 1409392645)) (node (lf 58827831894059) (lf 963856087936237596) (lf 58827831894059) (lf 58827831894059)) (node (lf 1495237412451287052) (lf 1117021364810498134) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 974935) (lf 74772159791112) (lf 974935) (lf 974935))) (node (node (lf 647179) (lf 1053944576715079738) (lf 882798990822244394) (lf 647179)) (node (lf 12282405043) (lf 1117009267363840044) (lf 12282405043) (lf 12282405043)) (node (lf 135804653068439) (lf 134700106907668) (lf 135804653068439) (lf 135804653068439)) (node (lf 3227927) (lf 8781343810401557757964) (lf 3227927) (lf 3227927))) (node (node (lf 30238650343447) (lf 136355146424426) (lf 999907975236288582) (lf 30238650343447)) (node (lf 16711622837) (lf 8634103146174271488052) (lf 16711622837) (lf 16711622837)) (node (lf 15772442787) (lf 1130525563401519142) (lf 15772442787) (lf 15772442787)) (node (lf 3309887) (lf 8559964871516177481748) (lf 3309887) (lf 3309887))) (node (node (lf 15033663632) (lf 119852807847960) (lf 15033663632) (lf 15033663632)) (node (lf 55531042086981) (lf 116553870311496) (lf 55531042086981) (lf 55531042086981)) (node (lf 1630361895557480490) (lf 630578719991365640) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3285391) (lf 765694405394120726) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1105927) (lf 963864887586111532) (lf 7010528451209908797478) (lf 1105927)) (node (lf 26941055131685) (lf 1053965468576858140) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714439) (lf 1117021365884239974) (lf 16040714439) (lf 16040714439)) (node (lf 2056379) (lf 882780299124572168) (lf 2056379) (lf 2056379))) (node (node (lf 1140957193) (lf 117656804573260) (lf 1071957873766367280) (lf 1140957193)) (node (lf 99517816152213) (lf 1117021361991925804) (lf 99517816152213) (lf 99517816152213)) (node (lf 1558297154224275482) (lf 1130496975025029142) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178789) (lf 747674509326467084) (lf 3178789) (lf 3178789))) (node (node (lf 31337759285257) (lf 94562832187416) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227824150620029082) (lf 1035927976699035702) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9003074085041038983332) (lf 138001997414448) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3342667) (lf 828743699055116308) (lf 3342667) (lf 3342667))) (node (node (lf 8338730055520019054755) (lf 136353803845656) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98530627489893313900199942) (lf 136354072313928) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941733) (lf 6124994647185017716744) (lf 1941733) (lf 1941733)) (node (lf 3383707) (lf 7305793441184017317910) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9731907717) (lf 963869282075574283) (lf 828753596270444582) (lf 9731907717)) (node (lf 1062952877763674252) (lf 819749695013699628) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14698602707) (lf 1103490769484300296) (lf 14698602707) (lf 14698602707)) (node (lf 3162371) (lf 5682263784414951669772) (lf 3162371) (lf 3162371))) (node (node (lf 10403094675) (lf 136353669611531) (lf 7453367412465659838520) (lf 10403094675)) (node (lf 105015777091763) (lf 954862082686779444) (lf 105015777091763) (lf 105015777091763)) (node (lf 14832853205) (lf 1130507970409906202) (lf 14832853205) (lf 14832853205)) (node (lf 3440941) (lf 7231952416195958210572) (lf 3440941) (lf 3440941))) (node (node (lf 837755303000948874) (lf 123157382332440) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 34638576148511) (lf 8634040096878999814198) (lf 34638576148511) (lf 34638576148511)) (node (lf 131407143526567) (lf 138001460625470) (lf 131407143526567) (lf 131407143526567)) (node (lf 3539285) (lf 8191237155624174780436) (lf 3539285) (lf 3539285))) (node (node (lf 1368103) (lf 1008900885000323100) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 1026938369496236108) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040960233) (lf 7305604282303086018568) (lf 16040960233) (lf 16040960233)) (node (lf 9060319256) (lf 6272631660065350516762) (lf 9060319256) (lf 9060319256)))))))
set_option maxRecDepth 524288 in
private def p35853 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c3c3ca87711a6e4bfc6375301835e34fa97fcd3d088a4bf6201846ca4db118428e4cdba42e0a8c32d865f07160bb410a83130bfa478422f8461043e08949258cdb05621c2c3e986850d7e48fc14392fca47f018c6a88d4924da06cc91f52fd80c60a8c32d85fd08c2117c22d808925ea494c0d991e51b2e322c6928d9d01e2071401d92fb873a005266dd24b19be0a1c1548cef19d21c2c66d8c690806019c3e9803b0d2e01ea96ec451089a4b7297cc0eb25314bde07f91e48f7b197c3de52d580d64b5297ac65b0bfa11048f952d5860e054292cc2b725a917a692c80650d5e1bac06385e904154b8e06392190de51bc63eb86f0992f4b8c64b8c9ca5e7197432d8d4d232e3522978c0910536197c32d825704ba48da977c0c725db49748fc52eb8fa61ba2974ccdf197a31c4973c15902894b9607280e118c14b8e13282611a254b863e98696a58b019496252df8b6a34e296ecd39232e34da96dc063018e497c0a652d98cba127c25085211a7d4b5e07480c6a5ab0b548eb834aa5a71f7c39647bd86720e2a343c6e90d0e1ef42f652d1838e4b2a967c28d25694b3601f9264a597090c964c6f324c60aaa64bc25f192d4b1e026916aa58b00e403b52c38cbe18a430e839106420e2a960cd390ad6364295fc7d90d414af617691f8a577197432d8cf71a0e15ac8cb8d02a5731aa437880c702e2091a95bcd9524f6368a902c611240a1e6a95ac0c70d521a0634092b38e0e0aba958c05501514a76035804b25394abe0448065038e4a0c956c24325571b9c954c7d90de5497692e86e8a54f0194941527b88ba49ea952c0e901c232aa951c0c7013e1aa43eb869ea543015c056529f8806353a94ec0eb01014a6e13282aaa533023402580a8a52f012c02681a8a49f113c2298d908d1b1d4c063868d0d651a2e37286ed0d021a2c3498751249d4a5635680c6a527031c35486ad0d021a1c349874d249f493c03d5291818e0f84356928f8fa61d32946c26f04ad4a2e3729282a51301940338d36a50f0814942c1c104b54a0e0e38204a50301ac040527f81ce359293ec39d09420f9a93dc65d24e549e6016825aa4ef019432f865b040647e40e08d450536096a93ac1bb0a3949ce25e8520a4e335848cb8d5ea3eb023c8fa526fa32e365a936c0f101ee479467c526b9a06465c683526980c603940ae80c70d521ab434086870d261afc933c07700060512932c09d054e1a84931c7d90e11496e92d80c6a4c31f4c35f525f8d7e49763e986aca4b71abc92cd1830289495e15692558d161c3a929d2511a1606cc66c5251835606bc678524f800e0f82926c087011233e2925c0e901ca3222924c5e714f147be046819f23dd491e39292458fae1aea921c0772483031c8f8d1f10d2548fe250814ca47b0a34157523b8f7e1b4291cc65f0cb6075412d5237851201948f9523584ba0a9a904d2090dc948ce0d58144a463065c90a522f8072057c03b522d85da48ae1539191040548a63eb86e4a44f1f6436652258cca198432f865b04fe0a0c048829b2447073c12d52218886369a90fc7d70e914876063921b8d9a48663ec86aaa42f19843025201818e480435852158cbe1974909c08f030547ae314861d00d601b419091eaa42303f40a8520f8d821efc375520d828a01dc905c6bb24131f5c34952078fb21ad2902c7df0f8d480e32f865b23f702448fd5177812645da900c20323ff1a2c37651fd8dda031c34586b0a3eb197c32e91f4a3f70a6c12b51f9838e080a8fbc5230a3947d60828186a3e70a9c063870723e31f5c35451ef80a602a28f6cd99232e367a8f5c65f01aa0e2a8f4c0cd0715479e24d8134a3cb197c32e91e3811e061a8f0c6610c11475e8eb872ca3bf075c0ec8630a3bb05b40c647158fb61c528edc63923b5128e32183db0945476e15f82e6a3b345ec019471f8fbe1c7a8ebc7df0e254756239848ca3a7050c17d47cb8f9618428e8c72105f5473e36b87798faa1de23c3c7870fbe1b523c4c1430d1f137c3c4868f0f061292364c6330b621962348c6910d91473632b8606a397169430351c98b6218228e3c4df069647163c787990e69470e2d88600a3831dd48dfc7df0f0d46f625191bb8eea1e063ef8780a3730b5c8dbc71b0d221df424651b585ae46ce36b87178faa1c5a8d8c47509bd46be2648520a35b17fc33951ab805a00bc2a051a986e619ca8d3c29b04a5469614c8254a34711c424551a1803600bc1e3519f86be463c04881cf05360952136c1cf04da094a8cec4bd0976043a8cdc503037d466616f8101025d458e1d39162a32f024c22b83a70861465631c833d06de0b928c9c0fd025d464637287d70e0d0d8e32f836b06c5463e32f8362a31b0dc4339518b819e06fa8c4c06f07e6193c1f8518781de02028c2c74f23071efc36051818ae615e4318517f86d20b04172517d81a6035c019517b83a2074c318517980de115c1f8517788b210c28bac2e3025d45ce32b84d2a2e3118406d516f888611aa8b6c0ef037d45ae077916980d202028b3c0fd0261459623387490fae1daa8b1c09308ae10a28b0cc8509b2322a8afc06f073e0fca0f7c1fb03de00ca8aec29d04ad456e0ea8252a2b3105c2de479d8fb61e728abc41709c545562c3914e8fbb1f7c3ee5153821a06028a8c47b08fa00ca8a7c1d5053208628a6c47509b9) (ReplayFast.packedGroup 6 0xa2c6a3526b8cba196c226845124d54d6e1578d609ad335a42ba8d5e9b07360c14a82971a61360e6a082931b0549be9378d9ca3fb47f410253598d0208229abc7db0f931f243085355a58636029a4c06126914d4e1a38382a6a3110c8f9534f895e35e29a6c39f07e14d2e030807ca69300ec03b53478ac217f29a2c28919f54d0e1458d44a6830a441438d5aa67f161c2fe4c99806e00e464c818519714b7632e865b25b94cf614b8d54a6774c8c33086030b0e35246af8d7905224ce607282aea41b018493387950dda080c00780052419499e030869b0d86499a92ed25d04111cf63df873ca66f356c17b8ce0a66b49843675219802a031c90c8682a447196c32f8d171a8a0244911533381fa4cc603584b302a54cb60d6808726591d1e3e98746a65f1d043a9532d870605d4995c73f26531e5436953278d56031a90dc347018e486c0ba53259a8a0d1c6ad532381224ab298fc06101be4c7a990c15919894c7e04e8079263b4b84351531581ee0512988c08904814ab632d865f25591cbe3ed872ea61b1efc37b530b8ee61d04353530784860274968c6f90f2a1a92956c1d50532096a942d28502260464526528593aa046c4ab51f1818e47c403c46b18d62031a91cccff23ea3392671ccd925ee32ca66dcce323ea33f23bbc7db0eed1ef615b82d68d6b0adc1a542bd857a1ef435a8cda9ab3198432d8a9b8bfa21a62d386088d6b21a435a81839ab6197432d865f030e060c918802d01fe06246528cc7010a038401f809d0d421f6438482a7050a0a1c12d8d468d6b47d443486650cba198432d865f0d6a2a6c1ca8187246200b413f828304b608a414e86028d6b18a430e86b499b70af43de8cff24722a6c67d828b0cca19841ca8cdb19f249346ac827b19ee089c0e38c6b048603949644cdb99b60a7490b523999b61ef4314861d04220ce418e51eb838e35ae95691f899b71ef415e8d6b19b633da6b5c8690cca48e498b8d5999fe19943308a9b04f633d610d83949537196c32f8cf51535336e15e88690f7a19941ca834319b521a633286610cb60244046827f10d1336e67d87bd19fe0a2c15e8d5919b61b943eb8707054e03a46844d59a642196c32f8bbc99b7019432d865f23f2080c9428cf88f7b0af43de8cfb19b633dc14480650ee2489404692172612196c32f839123d603b41c580db05da116c6838d09011603a496882a719f21c2c12d87d303821ba41014cdb8ee2489404693092472336a3ded3090cca18a430e86610cb6197c04791f5263e4bdc8f287bd005a0c8412d923119b609fc4b78ce11982056c6ac4cf587022a3a396c7d30dd247e215ec2bd0e5a4c3c32d865f06862ef265ac1c7048e1bcc4d2c7d90e120aba396c25d24061cb467c8cfb04be098467a8c9300aa0e4432d865f19fa32d44d2472da6120974901865b0cbe47d497b93050f7a33846608d5902b6269215ec25d0c52187415e92030e5a35ac8fa931f260a0c849838d4504c6478410f8d16996b4c0465a815f22d631aa6b5c25d057a480c67c9311057a33d412e920319f233ec1308c93011a4c52396c3910579185615b82d4857b4c2c6ad8d6b261633fc8fa8ce504ba4bfc6a382bd0e5a1f7c389825f04c232940c28cc701e6185415b82d5064e4c3a6b5d30b057a1cb43ef871304ba199417682bb26424c7c97f8d471ad634c41ca821b261a346a6b5c2ed263e097497f8d4723ea33941798d6b261b097c6ad52ff811e196c32f931c9ad735ac047825d0cb6197c68d82d5044e31e46ad92ff194a09846a381cf04b14bfe0728aed23ea33940c28cc701e6056496292ff26194c7e32f931ea6430bb4985865f19fe4c7e984838aa63b096401691e4857b4c2c15e531b853a181298cd1f90d031a04372531786720e5298ac0ed26270154056531184be33ea985c38106f64c2a987c66507294c2e33283950cb60ce41a18b948d6b0ce418f42bd86960d3415e82bb056e185611c86150d6a4c2c63592991926098467d5299809603ac8b446b584ba33fc63c930f194a03ac0cb92988c2b197432f861519fe023c8fa8ce5030e48c407f8ca5198e037c0ac8aed00c201dc34a87d90d6a4c34652930f84c2356a986c08f0cba197c0c28cc7023a06240c14185811e197432f818495db023c32e865f006e00e46528cc7030b03fc0ce81848c2b08e4985865b15da097467d82610c2a324a576c339067a2bb230ac6650c2a18a432d8cfd260232d4173815f13094c2e98486650c2a18a432d92f723ea4c143de82e7198233846ac815b13094c261519216a60f48c46505305a3ea18a430e865f242e0a8c3de838b064248c48f0821f192d4c0e15d838106954c0607691eea5ff1ad43ec8694a53f33e42da8d06a2c345846354cab959a142c56447718cbe485c151838b24060e4466d9217054647ac314861d0cb60bb4190877108be17f42ba8235046203bc02780808ee3344c3b880dd01c203a46a980d3249632ac02580ac9aa7189430e865b0bfa169c2c84d13850e0a246944771a51247d492686250c3a0a9c38587d30dc61ba43b88d1323f234bc67b8d530b2203bc1158d0f038a0204963803519720b4c0f24d538cb617f497a84612601344e9448d291a92082410185690386354c1158d128ee30a9c38587d30dd21a5c944877123f2080c6388d49000a4a7c03d4771854e)) (q (ReplayFast.packedGroup 6 0x21c03080c70d5a1f4c3a6865d073a4e1436f80d90a42127c1ef84031a791b7e04886ab0fb21a0c35487d70dbe1a4c04380610cb6197c12b825b04ba007401681c1039e343c01d801503ca01ec07a82d107fe32e48f38d34a70b0e740488061018e1ab43e9874d0cba196c32f856b07ce127c29080d904b607048fe53838cba4d8622e9343895e1482910c297010e06b403080c70d5a1f4c3a6865d1a9a34a49108d4924f611749a18cdea44315ac4348d4e9a4f05bc9438d9f2442355404892ad1a820dec6c181ad010e018432e80c70d521ab43eb87d30d261d346938d9924f6117467993438a4203dc17b849f25b5349e1ce8d27251b100c6d34d278122018432e865b0cbe0f7c03d849f006e00ec2908cb11a4e03649465287835a021c0308461250e4c8c150933f1a924dfc9b0874d0fa61ab49a180c6a50f19742308521268e4a1c257937ea7030bdc906537fa6f636442218d94a6f7112c2228d9aa68f0a2c1498d2aa50f11840d6808700c2196c06386ad0fa61d34374936126f63524943829d268d4dee32e84610a42127c0d6808724f64de469492ef19bd4de6330865b053a17f42ba8608a50f018432d865f1a6e3524048829d250d4d8632e84610a42127c030865b26fe0e741f383df0ac2100c9c085fca5df03dc17b92daa5434e54218527f81ca49fa949c037014105be90b865d0cb64e0c0b74d8fa5c21bd26b9c31304693566072844b252505be6b98d9d010e01846d180e7088605bc14282a31ace36040d692b482df05bc6ac4869888601841ce88689a4b0184434c40307c105ce2fe866110d105be6b98d9d1b46039c030865f01a6033c22f8d97073a100c9508d8107160bb40b78d5102e6030492883131a7e4c646b34173880635cc6ce80e702e6021c0308d250886363a692c2871acd05be32f838b05da368c073808700c2196c956825b1a7e07040e78d25007601ec34987d70cfe00540b792eea54335cc22f8d970806033c069844301ce05cc0438061035a4d846a882911b1f031c35486ab0fae1f643b586f308d2105c2198435048a363c657825d25414d86030865b0cbe4ab412d8d3f039e0a4c9ba8d24a6ab039406f8ca09aef03942288569252535ce6b9828501b2034426c81af010e197432d842d1aed48de3eb876b08d135de0308d9b1ac2039c22392b49ae735646b98d7709b206bc043865f0882117c22d8d911af64e3c6cd838b26f6039c17680f709424b6c1438d609aef13640d780870cba196c6bb923725f7024c21652379af6366c6a680e7088e02449568d3925e235826bbc0870cb6197c069844108b6366c91b8d4c9ae74e1c6b9829126aa13640d78173010e018432d937b1b3603dc0738447018e1aa435586ad0fae1f643e986930ed61b3437986e902ea35dc2fe856126c2364499f8d3905ee071c1054d779b36039c06980cf08be364420192fb1aee09029aac1731ae60a449c384d9035e021c030865b1b36039c22380c70d521ab43eb87d30ed61ba49aa85fd0ac24d846c8933f250634e29b0c44701ce4bf29aac08709b2366c07381af00c2111c06386ad0fa61d3435587d90de61b3435487d70ed61a4c03580d3019e117c6c8840325f609046bb817501e200441ef849f02a54bee03093609aef062412e80af1b36111c654809b08cd35ce26c81af010e35cc9c6938525e535ce32d865f1b3635342238091255a096c9bf81c1271505ce0b8817326f235cc6bb82a325f636026bbccf10cbe4bec6c0838b05da4d541c893231ace35dc6a880e502ba0a1c9cbd2670e1f1e5438782aea72b009406d4d738cba196c9c18d72a70f116c6ac4d73a70e13649bc8171010e197c9bd8d7b1b360a8c1c5844705da4b0c1c893231ac235cc6a69393850e49a29bcc17302e2197c9bc92fb1b020a8c1c583131a7e0a8c32f838b05da018432e865b1b46039c97793831b394bbe6d1808708864e4c9778d50a727368c221808725e2359a97dc0870cb6197c1a38d5101224ab414e938d04b634fc6ce81c1039e0a4c692803b1b46018432d80e7088647f406385610d5617f43ec845f0d064bec6cb5379a70e13640b880870cba196c9bc9383271f366c2239392a6f34e549c384d902e24e3c9bc8447271a366a9cac17109b24e1c228938f010e197432d93832727018432f8d7b1b360a8c073838b05da0c4c69c92ef851e4bba9c7c65d0cb64e0c9c7539181da036a9c7c0870cb6197c6a68d7b1b36024414d9237a55a095c0738d3904ba48dc6b0538789b205c4043865b0cbe0d1c9c3937901224ab414e825b03824e2c9c6c65f0122196c14e825b0062197422d8430a717018432d8d911b3634e422f80e7088e0a4c2fe93898ac247f29c3c34702e24e1622884d9010e197432d937f2707024c22d842ca7030a746a7537f80c2196c32f8d4d1b360244956829d01ce096c2018d39039e0a4c68f9375818e00ec9ba537d89b2359a359c6b3018d4dee67884d919d547b632e865b23d94de697984d91aa14dde06393758d521f5c349807aa6e705640a3537180c200d403d529f857a4a7c686533d85224cf29b7d2e10edd4cfe32d933e88370a441a38011002605e420d8246a52710140309292a6db097c153536b89424b6a927d24f1b32112c6cf53698d52031a9b3c28726cb1a5c3e993638e160aba9b0c00500f54d7e95a935da682) (q (ReplayFast.packedGroup 6 0x346a3a4d3570f5116de11f80f905162e9a07dc08700c2118422f92c11a6e35e414992b481f317940b7808700c21974330865b0cbe356c6af81ad232e117c9bc8d611b3235149928d2b268e071c5d9935b018e16dc5d886ab0c1218f43ec85970ada1b343d481790fb603ec07c87c8847f1984302823f080605bc32e86610cb61d2415185fd0c1216945ef4749847e1d4c32e8749035a4b04290849f267d1d263a48c2f268e0a246984c2f8e922e9e043806125691d269cc8d5a847f1984302874901b2197c230823f25824e14928423f88b611843a4932301b2100c1e8816f00c2197430e865b0cbe189c97e838b05da0c4c261923f1a1e0a1c9ba8c2f047e2e9a9bacd670942338291fc3d11aa2353466f839d247e1284362932f07bd4bf6201808700c24e2c97e533b831202aa97ec7492646100c04380611a8e3514145933a8e93198430280d900c2197c2308749018206bc9608d3f1ace0e2c17692772632354293bc0d901a6196c32f825b04ae070412e922a8e93118406c808700c2197c9ba838b05da1d2469f8d670512031c97692768e931d2411c8d0f1a26488e1478d2a9a1f021c03080c70d521f5c3b592fc8e93197c06c937508b6034c201808700c2196c9c4825b04ae00b40e7825d24ee1d241448d0f007601ec34b87d30e160ac23a4c0d901ae01846b09223073a00ec03d86930fae1d241ef849f0942054c67052778cb60364069865f2712095c12e8061018e1ab43e986e923e6036432f838b05da034c93b8d2aa71301846a28d2905124ad29bac0d901a6100c04380610cb6197c9c7938904b6073c9cc8d311ab6346c1449374a733100c0438061268e4cea9c7c403010e01849c5d3412677031c99d86a8a713033c04380611a8a351c14580c70d521f5c349870700f60aac01b803904ba32748f78cbca70f117c6ca537188c2368a9acc65d0cbe2eba9a7cd790cf2365a960c1ad035e3602946c00500ed497692e80c6a4df0a3c8fc4d8b8e961d6e3ec875a9ad3197432d8447088649ba658c061018e1aa43eb869300f600148fe416fa4fe4b04658816f242d0f8e063925f028d05be1f192c10cc2196c0b782850bfa18242cb85751ad20a2469b416fa5820f8c0b7841b80c2198432d865f05460e2c2fe82ed0c1215842cb85751ad24d6469b416f87c605bc32e92c10a42106c9a743e3a5820f8c658d2170ea7198432d8cb087c7485c9b8865d2582196c9c5938908960f8c1ff928d012610c41d08d8a87c74b049b8816f0cba148424f841b07c60a8c6bf43e3a716018432d85fd0ac235949c3875307c54e2e69e82891ac94e269b8816f0cba4b04290849f0836018432d8d7f054617f42b093871aca0f9c3a9c753055e1d043885387872e0e749c18d9a9a4f031c35486ad0fae1f4c349874d1a4e0f7a9b8c65d02de4b04290849f0836485c99fc403088a01849b882a3267e0f7c1cb839d270635ea9c2c31307154dc6222865b0bfa15849b853838cba196c9bdc09308614dc61f2933f8e924cee3eb876b08d94b060b78461242d106e93f841aa3cf198432d8449196247b2216c0930cba196c22c843107420e5c01780250522021c0308d3d1b16071c01e83ff00f61a4c3eb867f0dca00548fc80f705da0544677441b8cba05bc216841a8dbf1024233441b82de197420d84410a424dec36f84af1b213666150933e8dbf05bc20d937b088619742208521095e365220dc67708361b7c1488087035a018406386a90fae1c1c1bd816f0cba4b04290849f1b324cec8f3937125de364493d8ceaa677196c15085fd0aee4cea6ccc65d258214842578d98a6e319740b792c10a42127c36f8291010e06b403080c70d561f6437986a90fae1dac1a3850923ce071c123841725de45bc9b0d2b719dd4d6e0309388a5df06b404392eea58311742308d98a51b100c6cd441b8836179490b524f80c2349e003807a883705bc330865b1a4e106c6cf846119630a842fe85770c11106e36f8291010e06b403080c70d5a1f4c3a686ab0fb21bcc366816f0cba106c65880d90542148424f928d07bd349e36f8291010e06b403080c70d521f5c383935b0dbe0a4404381ad00c2031c35687d30e9a1aac3ec86f30d9a1aa43eb876b0e0e0d1c0b7841b25820abc6b24cb18dbe0a4404381ad00c2031c35687d30e9a1aac3ec86f30d9a1aa43eb876b0d260d1c0b7865d0cb6197c20d924f0806349c1ef8417086a127c9b888bf048a148412e80cf08c202b465852c180c219742018d2707be105c24f82470a42071c2308d40a49f018432e865b249e148424f83e70ac217f46d3524f88c2369a693c40308cd1b7e0b78d270dbd488620992f31a6b11146a74d278cba10b622c80930cb610b236fc16f250e1b7c9c1924e8dbf349c14b81ad02de021c030865d018e1aa43eb876b0dbe4c8c69a93611a9134d699192fd1a9d1b7e693816f24421b7c0b781ad010e34d48f3c65d26c234da69ac29700c2031c32e8d3501aa036429084af01221ab43e986e90d521f5c383829700c2196c32f8d5f23ce097412c802d0382080c17682f702a233a28f3c297055534d6048865d0cb6197c12b825d26c21aa43eb8707052e0a9c6af46df81220a5c04381ad00c2031c35687d30dd21d3432d865f07a21b7c69c92c1040a08240e0801305da0bdc12d83e719d6035424f81568dbf) (ReplayFast.packedGroup 6 0x4e349c1802f074247946808cfb1a06493401e83ff01ca01ec34987d70d52031c2228d0882e7485c0b9875302e633940b9842d0e9a023c8fa8ccf0cba197c0c380ff19960a74078934700c23264290849f174e34a466e8cb91a7202240ac81470d761b043eb87bf0d261abc64980c6974f05cc32e842d0e9a023c8fa8ccf0cbe061c01080ff005e4d1c5d383f319792e9e0b9865d1932148424f842d0e9a023c8fa8ccf0cbe061c07f8ccb053a03c49a380610ac22e9c9418089038e1bb49ad87950d361b0c6498ceb05ee0532649c443192532660b9842d0e9a023c8fa8ccf0cba197c0c380ff19960a749a38061199a34a464c8cdd197234fc044815925ba490a666c173085a1d3404791f5199e197432f8187004203fc665829d005e4d1c5d38cbd07e633340e3808900c215849ad9283089a1bb46788cd10f2a0bdc0ac926699974d1c330865b0bfa18242ba8d3719ca32f66748cef19952e9e65e8cef19bd1d369a380f90cba341c681934301f2022c67d80e500c22d34685926b256910b60b9875302e62e9c8fa8ce5199e197432f808f030e03fc9a3842d053a1d3469c8ccd99d63334677c2f702b24832672c0f90cba47dc5a64ccfa4624d523a6c39d0896022c9a3865d0cbe023c0c380ff01e247d403080c70d521aac35687d70fb21f4c34986830d7e1ba43a68ccf19ba32e496c9372999f197432f808f030e03fc07891f500c2071c00a803919660bdc8fc474d8cba197c047818701fe47d465e8cdf0e9a34a25d3c17301f2341c07c8cfb0cba47dc07c844b01160a2c0728061169a4ad2216c3d11aa505ce07c80610cba196c32f80d301b21104230845f24fe2d340b991f5030e00b407f825b19ae10b46c88ce91996022c01c8159248510b632f80d90cb6034c32e8173030e00b412d8cd701fe47d407c8461169a035c2168ccf0ac215dc5d34cd7a6824d746a24ba7974e36946a78d9b1aca02246ac4ccf8c52187433082190c12088c18f442d8cbe036432d80d30cba05cc0c3802d04b603fc07891f501f211845a6927f088201849a38cd70112031c35487d70d26324c2168d3919d61d346664c93a4fe34f46778ccf0e9b0564962442d873a11049a380f908c22d3493f80610cbe036432d80d30cba05cc0c3802d04b647d407880ff19ae022406386ad0fa61d3490a82bd08062e9c67283df0ac24dd497a823d03764d620b9c0f908c22d3493f845f0882033c06c80d300c233ec6838d091a060a2c045842d02e610cc21a85611a02324c02b80ad04ba4bd26a4c0f9253d33ce04492da99af110406c80d300c201c46878d2919be022c17b80c724be4ba25d3c40301ce110406c80d300c205cc6878ceb199a022401c815923e117a632f80d90cb6034c32e8187005a096c07f80f123ea03e415e8d5508b217a40d88cf319d616d466f45e9a67a039c22080f9057a01842f48d490112031c35687d30d7e2e9c030856b19e6335c17b92e68bd3039c22080d901a601840b98d9f1a72343c6758ccd038e02242f44d5587a2197c32d80d30cba061c017842f08c517a617b81590bd135266aa856b1a51350607c8d0d0cf6342a69ac2931a51346e0ac807699cb03e42308b4d08b61104069865d0cbe33946838d9d1a7247d40c38ceb01e20bdc9b54d13a43e1a4a687c0f90cba196c32f8d071a9a49e40c34ce581f20af420b842c969b06c40da8cf123ea342a216c08b0806018411fc0c7246e1aa20b9c06101161a34434416fa44e1d2a07cd27f242e08fc07c865b08820a8c0b940f99a1e339411f844101f205bc32e86290c3a196c32f8d7f0ea60d1c69e842d1b2a465c6cd844d26c24adc17b8325169910b611f84410ea603e422584511b3610b46d14ce599ca343e11f80f90cba196c6d38453089e36548cb8d9a99cb08fc3e48d471a6a4bcc209844d250e35423e4c441271a4de49bf423f847e485a20dc06124ed08fe11f841b01f2197c151838b0f920a1c67282ed010e34f4189875319de4e1c9b880f703564daa672c41b0f920a1c11f8c2f8cbe2ece151838b05da2ec603093188f9308fc151841b01f2197c1c582ed00c2196c6a78091255a480c12d8d3d04ba0704144922a847f08fc99180f90f92021c030935f08352e9e96f8d40847f03e411f87c9010e01846c180c70d521f5c38382af083508fe07c87c9047d2e6e14592b48f9306b46bf423f847e4d045d3841a8f5308a41ca423f883603e432d865f1a7a353c6bf829301220a7412b81ad04ba08fa20dcd6501f305bc32e86290c3a196c32f80f9088203142228449088635a48f691e708361f248cb927b1af634e43d492868f931124222844323da11040b7865d0cb6197c6bc8d91012610c49c6922107420d1c6c3840917351ea61928ceb068e0bdc5a645b78cba196c93840f98cc203e4302423f810e01848f940f9847e021c0b4865f01f20a8c1c582ed01f616dc9918753060a0c4c230845f1ae2494c67493931a9116de07d85b70836344c14493791a6d16de32f82a307160bb4043806108c2117c69b8d97051206bc97880c725da352207dcd5f08be4de46cc841b2446351207cc23f01f21d4c230845f269d03e611f80f90cba03ec2db81ad03564b046bc927319c916de11f80f901f6021c030865b0b6e35e469893790512351c0e3935b0bfa034406691f304ba098412f8ca52626)))) (q (q (ReplayFast.packedGroup 6 0x462c28f90c9093e12bc977844521852d3633c90ca95db06b40438e2f1bda0d1c9a980f7265605e2556c51d0a3e11fc27c4a99852601940438fbd1d560d1c8fc82612556091254aca9520160bdc7cc4a95810e06b43af8a87a0de41847d68edd05160d1c07b826102f209143e4d30d0da11d7e043829305ee3f1c6f68fbd1d5603941a381c704c24b24123473f8f2a1cfa0b9c29300ca06b40b993528ddb4ca437647538ce20e5239dd08721c239547ed90f905120394350c15d0bd306ac20dc2f3241910663a0875e830f1a7c0c1c7d70d95028e3328395030e47d407c80a3190a35ec6b08ceb0442089c9a380631a72347c17b81c304061bb43ca86a524624854654818901f70214070826500820272051c169057a47d404786650c521874330808b0836088411383250bd248c490a82830312065497f80fb0d42028c64b81bb0306022c32e81b1254a47cc220844d0832147469f82f7150d028e07d86610cca0a0c2f486290c3a0c94045865d1a5633046508d171a8a4cdc02282630386080c54386ed082e1e5435280a28d4333846488cb3192e0384966441b81f231e40459215032a062491891f501f231cc63492e518c231941458063036200fc39d809d0d421f64355841b19111cee07c825d04c24bfc63845e980c6019466e418781f219940c385e90e7631aa2f4c18701f219942f4873b18f117a60c386650e761f241a381872646199490b875319ea03e463986650cba198432f8c6d04f617a2549c06d061205423a9c0f90ea645823e4c187264603e43328c710e7708841ca443188024a42216d2e3048d061e33081870c0a19742164187830e341c0458cff19ee4d1c6848cff169a33ec0328d0b08621aa43eb87070d8303a415746b9812245720c3c1870cca0e5407c8c790cc208b430446af84be47ca356c29d0bf9061e0c392168bd3097c54c424180ca08120c3c6610cca196c0c38091053a197c12b825b039e0a0c0768023268e06b404387c901b6117c94491e10bd2090432f829d0cb6024412b825d249647ca2f4c0f918e60906116930e830f4d1c0d6808701f2061c6428d391a9a01940e3834725320902218c0e9088e031a120cd4d1ac21994330865f04fe32a413080e104821bcc3ec86ab018e366c54a8465152508ee35780c6830f061c32e823b085b11848fb441b88864b5a11dd2990cca1974330865f04fe08ec1a3842d083635946d1826109b22a62216c6650cc209fc32e865f194232bc26c8a99192e089c987441b8cba197c21a8a95174209849be423b8cca198413f865d0c52187432f8d45193a35446a784d9086a2ab45d08c970702089c18e8b68830f4d1c0d6808701f231bc6448c7118e601940748443068e071c06386ab0fb21b34379824104ba098412f8c6118da023402a930101da319405480f5031205d20b9c72d0e7503ee07d8291051e34c207dcd351a8d03e607d85e901f103ee0b980f92646061c9189225047603e40b99217030e023c14f806d242a197c1c581b701b6118418980fb19c206cc6b3418782e603e432f829f07160c4c99180fb24a61d4c6a440f982e6197432d865f085a024c07c91f5030e00bc21880d9258503e6216809301f602d4060817301f2197432d865f19ee33ec3568cf905360e2c12d82ed0062106c21846ad81f233ec67b921701f602d40608c2f02e510b62168aed02e516de3df86b8885b03ec05a80c102e603e4030865b0cbe33dc67d842d0122480c14d825b04ba0e2c0e0922c885b03e407d80b5018205cc32f8d49176633e207dc0fb0bd203ec049865d0cb6197c2168187005e10c406c86c0885b03ec07c8cf719f60a24216921681f749fc0b985b70cbe0a7c1c5831326461ab45d3921525ee062490b9231244a324c07d823ba60a1dc207dc0bd02e603e415e8cc11a8a328407d8d650072056411d8403263d324e670828719bd2e9e07c8cf9050e33ea356c1730b6e197c14f806d00c219745d3808f242a061c97b80f1036e036c22086ad018e02240458d0e8d5b05cc32f829f07160c1417680610d521ab43eb87d30d261afc649814502ba4c82649c1730cbe0a7c1c58313060a03e40308ce3245e336a5d3c1730b6e197c14f838b06260c14176932301f2341c6a4924d19fa336467d92690882112c6cc8d028b6f49fc0b985b7050a2e9c8fa92c2974f03e49a28cf68b6f05cc2db8aeda6121b068fa92c302e516de07c8cfb1a0e33dc2db84431a1116de07c8d07011605cc030865f018e4bc43568d4919f21f4c15186e9257a0e2a0b9c0f90cba196c32f817319fe023c0c3802f0b6e10bc6bd45b781f205cc91c8cff0cba197c047818701fe331c0ac8ccf15da022c2db8d312646335c90b86c10e9a06cc6c0875388c21d4a3a6c06124851b06220844b1b3235e22dbc08b01f205cc91c8cff0cba197c047818701fe331c0ac92150312333c57692c50d2a1f643508d7f2462329421a809e82e705cc2db85e9a42e116c3a945b782e603e42db8b4d08b233922dbd3470cb619740b991970126104c07c865f0bd216dc6818d3701ca47d40c380ff197917a60b99347085a196c32e80930cbe1b040c3802f086217a422c8da70cf6368a360d347085a104c07c80611a1a33ec67b92bb08a603943609383074234041ff8cb10d16002c10246c188b23502216c65b0cba465c07c806108b6) (ReplayFast.packedGroup 6 0x157a2aec6350ab9127631b849c8ba7196c2e945d78cb6175a2e7c65b0b9d0b9e31c82e685d718e417542e58c720b9232cc6330cb10d9632f836486c3197c1b0435d8cbe0d72637c08f22a50606047818082ff023c0bf44fb8cba13ea1fac06f07e90fde03783f687e301bc1f84c6d8c7245fa635c3a722f131a6028916a98cb01b48a74c6181f2322a617c0f919092e9e07c8c8096d303e463e4a9581f231da3e4c0f918e51cee07c8c708df303e463746f381f231b2374c0f918d11afe07c8c648d5703e463046a981f231aa34bc04b07f3067c35d43dd84ea19ca0a8c287018f0224965407d80fa054484390b7038e409c04390e105121dac7ba80c71e1e0384130803f03164c1a063c76b1eea409c94e8e5521c242dc035815707ba00e407280f5038e021c1448065096e12cc89280c722550f760d784b32255054603e83f90d2e054480e906f214e3bdc04381ad05260d1c0e382470df21e54369873b0ebd05460a88b68818f114406391fd0d521aac3eb87d90d261a0c03d83d500290546145808902a2402c7008a951d7905463b5828b00d606b41a387c902a20a2c0448347038e091c37987d90d561bd43e986e90d0a01940d6802f01e21afc5d380e5018e4a0c2208561185e062c01c801507ba0fcc78f4c2f8ac211047488037002a0f741f98f82974f37540c58dbc8f93022476e8f5304c203d40c582450f9205d23b5c06b24211a5e03e8697203a41bc8538293038e01ac0a8801b01e21daa34bc3f900fa1a5c5b4d01916d238ba5d0c53d00652da6830806b02a203f47ae803902ae01940d680870516039425b84b32186432c22880c70d521f5c349807b08064322380c7c50e012bb625b90c28d9b4d94962469787f201f434b86cc8e7303949624697838e03b4044828b011a01ac0a88157003600bc07880fd0ed638047a380e500721ce434b824304ba02b254cc5d90c111a5e0e3806501121bd437987d30fb21a1434b86e90d56005403d9283018e0f542b0844107e640b24d2c37104f51dae076808d26761afa366c3f900fa3874805806b02a203c400d8347035a0394044828b0d7606240ba89a50d9902ae04680aa8ebf01ac0a8473b810e03c407e817503163d821fcc3f900f91ce60da84b3205d1afe04481ad068e2bb40ba420581120812286d2630de50fe60358151003601ac8c3407d80fa0fe484390e1204e42dc94c8f0f0512021c0e3826104861bcc3ec87090d7d0206034808087f30fe480e906f214e3f1c04381ad068e0a4c0e382f70e72091a1fcc28b25320fe42868fbd1dda0bdc372903d0e5b013c8b546e581c21b3e03281c304ca48aa286c28b0112071c2868f991d560d1c12386f30fb21c2413086bf81c20aaa286c2f7038e0224032828b0a1a3af41308d6a8a1b0bdc0e3808900ca0a2c1a3872c87f30a2c830900b1dba02241a380e104c2081696482448103012c040407d8ebe143484390e1204e42dc72a8fdb0512021c39d81c701ca01f40ac8f7501da1afa03ec07d040a3dd41fc80530d77023407680aa87f308140cf8f74840b03dc0d580e5038e021c144806500724b1434987d70cfe1aec37292b9002a051c1028441072e0f7424f912500de019436783f90d2615843eb928a8d9f01dc01e934d22451b2e3b5846a80fb03940e38087051203b403e81591eea1afe8f7825d259501f607b81ab01ca071c043828900ca1b2c95782430ac21bd437986f90fa61f643ca86970d7e1aac36992c5269201dc03e8147018e05dc7ba904b006a0f5c220818922ea4494010802f07e51b2e07680e5010e023412e825f2602412c7ba8055258a02a434981890fae1b2c0bb450d8ebe2a6483790611c3a402c7d68089068e06b407b86cf02f205d40c48089051603b4368850d150e426a286c6f30fb21aac28646d1811202341238245038a097495890388d9f03941a3808905161b3c36887d30f7e1a5c37b8247048a001412e80612602346c7a94b4d835a0394030834705164c5435d87d70d26018404492670f2a1be4946824695331d7c1498a9905ee3e647e38ded1f7a021c072834719692a6614980651532380480e90191f32039404481c7036247e490686e902b21f4c7a386f5260209741214a99852601940438ba7035a0a4c8538fbd1c5e039490680ed02b23d740cf8b4d150f148c0df475f97422a1c3af906f20c238748058edd051602241a380e504c2091437987d90e120a2c156450d81ca0184145850d018d1d7e17b875f1f312a1e5d08a9917422a1c04381ad16d241bc8308edd05160d1c13082450e731bcc3ec873926a52da60d6808700ca0a4c5b48e3d214e3f1c77b8347038e03dc06f8037048e1bd437987d30fb21a1435f86e90d5600540a6820b018e0e5c1ee849f0ac211048748bb380de0fe25b4c29300ca021c5b48ba7868e071c396c2470e5a1bd25b4c293035a3ef471780e5241a05647ae8293035a021c5d38b6921952e9e149850d0a164bba5d0d08721c2409c85b8e551e1e0a240438a95838e039413092ca950f2a545438a99a016407475e901900ca0a4c042826123d52a1e54a8087035a2a1c0d6808705262a648538fc7068e071c07b817915db1f241234a99852606b40438aed01ca05cc54c920d02b23d745a68b699742148c5b48aac97430194220845d08c24974861856b219d2da629182930346)) (q (ReplayFast.packedGroup 6 0x3306016810705ce07f265ec2f31912483c6424cb9838e05423c2c7850f9932d69b2807699670a1c04482a7192e1c2c00292e100ed32be2ab839f079532a60e2803b0486363c03b4ca584c20a1c0448c93000a325a37bc5dd04fd119602081c5013a4b44121416b8dee3b740708261050e05ac7a9818b007e324a0b5cedd258e05ac70e4245a4ae1a6a0b5c03700c20384130828701120a9c649870b0e121c1c97092bf255201ec050824502d61d64232909887bb482c03b43a3874a0e8c318427784ee0f7264cc1a7193132860768c998ce6320602a827701591cf603b920b19091bde94c8e1d0da21bdc64e8f528def41f401c815f01ca4d9c03b46f5850e0aba368c39100290f4e38f871286470a1c12f81c5018d08160d082770ce5068607680ac80fb0a1c12f8045038a0b4c12181e50dc61bd200ac0a300fa0bb410280150da1060e14480e1008209946494015814601f410283232032060c77680e105120bb437b8681014642dc77680151c5e0f4c856803701c2352c14482ed040608240e081c3207a3204649825d0e7a3d7407e805902a6194c18e82df18ee07f40d081a3046a1554339473d81c206b4043828900ca057c39e92410e7132060c4818b1eba03f463b8c9902a50f4e01b80e1035a021c144806519021b9c8ff92bf0d361ac403d8ca1207a0f4c04f84652191328607092290e0e0a2494d4c8185120bb410480e1035a021c1448065256a1cf601b80e105124d94652807a87a706240c583d31eb91bde07786e587ae40f4367c04f22d10f5e07082890d9d005685b831b1f7a0bb404381ad01ee1b94717803701c20a2490681591eba00541048bb10dd647fc39e91830d36053403d849f099a134424d8657217a102c866401585da038414481ad010e03dc3728e2f006e00540e1903d0ac208a486685650ad2433c861845f26c649840a6849f07ed005603282030dd647fc8c1869b0d620534220849f00f600541eb839707e2430a372c289044e1b9481e43d381fa3202191c205038e0a240c180a300fa0bb41918ebd04c2090c37a92eb19110c8e0e382890646091c121834704c23c3a0c1c205014601f417686d125320814051807d0dee4064717828901ca328485b81ad010e0bb464e8f5d01ea0f4c0e1903d00aa1aec0c4818302be0ce4856473d8a461cf48654ca5888215841ec90c3096e0fda0c1c03901ea039485b81ad010e0a2404a80650e721a4c34a869b03061d64903925502ee047c2398ca50df609a41534ca5a37e137439ec44721910f4e64e8f5d00720394144806504061b9c8ff869b0d62110403d8683072e0f4c39e90c287f3039439c80771eba00d41fc4ca1a16e06b41768fbd241a05647ae8c9d80a60fe237bc2052532028c37b807c9933194c18e46f7838e0a2417680ed0dee322437392a90486097412f904b00aa02b239ec4b707e11bde17681c705123224373922925521c1c123834726723802368d0e1203a429c1488347038e091c191c6f525d6080a18dc31b0c460c8a102d00b210e4184837834705221b4476e826101c20812368d08720c2028c03e82ed201606b41a386d10dee067c7a946f7a0160d1c0d68c990da303b414886d10dee1cf41c14c99a01603d4148834703124cb264bc2872595324e0429264992301948fe4bb180ca49723efc04d22d11f6e0458d588fb30a246bb47d785122ec2345c0670d151b7e07386de8fab0a4c97747d3889a49f23e8c085263d1f3e283919a8f97197c8cf47c5888a34923e1c08525251f0614792ae8f7f03e48b0407b80c201ea03bc06100ed01e6030807882eb021c0ba420380ca080a050c0850141090e044824282ef021c0bb4179810e05e21f0c06707c10276042809c883f022c20f43df80ce0f7a1f3c06707cd0f9603383e4840f0194103420b80ca082a104c06504110536031814c828f018c0a3414980c605220a5c063029505160318144883b022c20e409f810a027a123c089048d10860458420848b022412247ab8faa1f2a3cfc7d50f551e663ea879e8dfb1f6c37e46858fa61a12393c7d30e4d1b8e3e986e28d6f1f4c35b47598fae4da233fc7d70cfd1d0e3eb87588e6f1d0c39b471d8e861c72382c7430e091b763a186dc8f1f1e643c747858f321e123bec7990ef91d9e3cc87668db71e6436d47b78f8a1eda3d6c7c50f591d963e287648eaf1f143ab47a18f8a1e82344c7df0d111ece3ef87b28f4f1f7c3d347418e821f0a3d8c7410f611e5e3a087968ee71d043b947958f2a1f023d7c7950f5d1e4e3df87928e531efc39446838fb21a0a3a2c7d90e891b863ec86e08c231f4430847cd8f9e18423e3c7cd0c211a263e38610802b1a2400a46858d0a0052341c683002919fe33f801499170d1c0d6829107053226032926e990b03dc031923299030b8c02c812e98fb02448d24c798122469a63bc059233109b6048826c8853024c21440b1811a02c2056c08d0159156e31a855a85d318e41744c7380da4552215c093085510be049842e8ba3196c2e8421980da086212dc09104b5094e048825284ab024412a42578122095a638c09122b50966048825886bf197c1af44f58cba13d22eac65b0ba913de32e84f689f3197427c44f38cba13ca1f9c06f07e5055e03581568153023405440af811a02ba0aac06b02a9054e03581528ab318d42ac455f8c6a) (q (ReplayFast.packedGroup 6 0xdc03b41e9868e06b40ba416b826204e408082e4818f14dc2ea408187320f7a03ec5f101b50056368807d20de407485390d700ca0a3c0438015010238f40ae815f1f8e3d8464e876b01fa3bdc176933102a6037c64490f3096e47fc0d78cc721d10206040929902d5020685392991dee41bc14780c722d5005603e901d20de1b4486b8015010238f48538cbd1f8e07a407390f088cb1a1c95341e9838e021c147806503d23bdc01b80770d261a5491486f1257e481c644824305da098c3b590411ec203d40c5867f023e027c1cb8489076a439402e83c683d301ac0e3828f00ca023407681e90ac2119487986970aaa43d42b590e888cb03b40468087035e1194220845519951196993875925521a4c121807704ba00e49808f6083d30a3c3e092a704ba47fc980869b1ec200e403b41cb896e05460a9802f07e1020603e8151010205ae77b80e321e1054603e90a720de4074077828f01023bdc8b480c7809a013c7b0904103161192040c07d214e1b4486b906f203a32f494e8fc680fb1b4400a816b00ca0a2403e8d4b1a9a406485680870102031c71780e502ba057c7de8f5d193a1dac07e8eed05da0c5c1878153266200dc25684b7219618c486181af08a21f643588759219a47fc349820300f6070c1ff903d217a01642a7849b07460f2a063d2991dda03bc85680c71f7a1b9407782ed02431d7c00d9168818f056c9638f5c810305ac368807d215a406414480150242037407080e51dda38bc046804b018e02040348c8503961b0c8ff8203038640f411590cd0aca15a48678cd1218504860b586d100fa40640a881211dda1b340d790cb215a38bc14485e91f7a07a400d933083d342b4717803700ee1a5490392bf0d2648a414485e91f7a07a410181c1001e070c81e873926663d7239cce2f006e062c08e809d05a209740fe85ad04691b368568e2f006e01dc34982890bd23ef404380650eb21b3400d873902a51b360328289010e42b4717803700ee1a4c3ac8441245217a47de81e90412158439c8153005e2ecc36647398e72432c2288aec8e7312f4366d0c3088a43220f4ce2f006e01dc34d92550d2a481c85682ed0ebe1dac0788f5d0316047416981e92079048603e816b20321b440a8812087f30c5c1878630840b0a242b285ec824342b471781211a9a352c1fc8c9d0d761a547ae8189034a069c90380f500720474169820520791a5e15191708aab117467d43b78a6217520f4c2d105da48d42aa4121810e019401a805300aa015c03b8f5d207a42f434a80f503860b4c90386e10d0604841db81e882a31b4403e90ad20320544776916b006a01340278f5d207a03d40c5826505a6159e04e811d0d6e1a8a0e5c2f3190a483c10441c98bb217520a8c0ef002a05ac368807d20320a2402580c702a206ac04041518d2e3d7407a804b011a03bc043806506f605441018209000a072c0e481c3207a1b349939207244e1aec1158189219a05dc0ba811f0ace0d242398c968d9b01a422080db054608ac86785652199054607786eb2306051404040c7809603bc85682f301034a047de407d82d6071c0a886d1018e3af4810807d01da32747a3815f0102380213ac2890d9901f60638ebd193a031c75e816b0da201f47008ca92006015407681c705123d1c39c86930de2335c121407d81da40846828d0700961a5c7a3807d200609d464c4cfb897a0fda64ccc990d7533d61cf84af08ba0fc266eccdd19111196131846499e30adc1a44cef8872027a0b5d00b02d64182675c40d194133a61cf83c699c700c41e44ce18c6619ca66dc66f0c113366250814c9997036c15190f4992f1cdc3084c2f8966055a13ec39f1765031e0638c2f02d6005413e80e5038e019414380891966325c1c88f0302ba3aac3b580fd05da054c9988c89096e3c948ff8ccb1e3d325e0e38cb3194e039407c8ca91d9a01641c88cd90ed603f418b830f05da054c64491ff0d3601dc01e8f15074612b424d86310aa20f2a13ec015018e30bc0b581c719663a4413e82ed191247fc34d8739192e05641838eaa84fb05ac0e38c2f002a32cc063827d0722325a659c0e519b5325e748815f1e0509f600a816b0722039403881c701120e3c64b827d04ba098466c875f0036041c173855499434d9403d45558ebe00b40fe82350b5e15542a785d513ed031e61780e502d6071c044801519660e4465080e5038e338c0af80c7208a01540768ce099cb45ec0fe4ce381ca0c8c7a7805501da03940e38ce18112335c64b4ccda5c201ea659cccd00aa03b46598cd784ba02b2659c0e5196533361c88071045d32a6072828704be32a265cc6890e2530be0b58015185e32e20a8c26101c2054265cccb901d203847914cb9838e32e466d8dbc99733384666822b050e32e41308f271e061a040e3820319ae0bcc7554ce1844e3332617cce1185d1b2e3ac86ca99c303a473880dd0101337e2ee827a99bb1bac394832a99af03bc03481c719ad336e130815099b33c0c65e8eaa99af080c95382ed0aca15a43af8f291e3e009c668c2a3199f117c06d4ccd838e09f60448323192e0984766427984fa19bc13c4ca1a602097464b40c7838e0a1c12f80c6985f05ac94c8c2e84eb01540768275190706940544c2f81da32e412e825f1c1a015405481a5034e320c6178ca0999706bc663c4510d61) (ReplayFast.packedGroup 6 0x13f468790bd09ed2256046808f112a3ada895ceb71d360bcc75951258f9a1df424551238efa1f3288ac5df0ce5441e2f78602812f0d0c04b50f98a9243d63d087188fd30dc43f450f3856a044c16b50d7856a0b5a44ac09b1129400627e81be90f714ac2a448278a5608f42dd4807882e13721bfc093011e13fc1bf47f5904e21ec3fa811b100d21ee08a811310f5209e3f78827023220e220ac64723a5025e4628097082a212c0b6891b200213f44945001918a025c20a884b02da246c4558093011e435c27b84f9121e142423784791202129440f4f478e361df443144a58c8e050c08a84a52376123220ac8ab057602340488373082a43cc437441586e60c9c049808d004e0064047833d103e22341c880a31e8e06a4088813505ae18dc38c86730f6e10542ef85d9126623d44a1852b047a105c2df4f478a0e1404480891b1e8711cc7a0c11923710df638e877e812f025c425833d111a3d041be886f01260234048808f1e86078c49983b7128608f475a826520253d0e0468091011e3ac47ff826120013d0619e888d11560aec19380930032024401481e10c2a1c4c969834f1e8221bc0fe823d076e250a7a0c3730fd3023404890f2882b246c1bfc47909f10df6046809104f1025e04b8189011a009c00c8091011e0cf440f812f111a044c73f8f4304c23d0204bc8ab057621bc87a837d06fe21bc046809104f2207c437837103121fa4049808d0106009c00c8091011e07c413f812f111a1774089894311ea39fc7a38f43012e10548f950f5864e0234048834b0e621c5c13c81e10c2a0cf444650f38bc209fa872c7b70e6543863d085469b3318e46cc50d78126023c23f84f8a19f00dc03c931d0f854336013875e85f70f4c17d50cb80ae02b2864c1db03ba18c2861c63103ba463a85ec5230a3d42de045844d0eb1429e14981b5252907960e181e4a10f0d640bf50679ed610247b2506188be0fda825c1cf04a5411623f8d82a07314ac2a55031886a10cc746502f81da3a4a816c037086a027a7dec2611f79409e1469066a03b0a1c1448ed29fb7016409a4fbd813a4b449884fad8b0e08627ccd36f08d13e0e048829b01b53dd607280769ec31a0c34a4f5d9bea16d46f643e380c60f8a7a9c0f3031606ac0ba9335028d3d3e13081c72621359602e80329ab314e432886308a1b0a1c153850d2621090e14381c504be090a49dc4530ac60f8249ac10502a924ae257892188ba0fda48ac4571e9d242e15f837705cd23ee1ac8c788db31b640c848e9834619ca46ac385058e0d7245dc5290a91218e238848c8f4f1e9c3cd48438a0619ca40bc47f09e904e607f817e826704e400d81328b7b218c3dd86dd0b7a210c0438085032224842de88431276132c47d8115102d218e2de88431276021c0428d5910c623ec49086090b56235449584c9077a205c4858115234622168e7819090c724ec26589208b7b248449d8863122a021c0458505099623ec2de8d4c90c723a449d808701160214044866f06f20ddc1b68863110a22ec15b834f0e661c043db826903c2078c49585ab1aca156c49a85270b7d23a6280865d127618cc04580850ce6177c6ac892b0f7223a43b3843f077623527a7c3a707e53be62a38e578f321ed26c3c5df0c110f3e6c3843e878b0f1400f83ce9c1b0e841e34dd58c3e156a6b2c5ab1ac9369e38e82d4887b1d9421e4da58582463a6d1c4790939367e32984c29b3b194c18f4d9b8ef212426ccc36f0ce5365e1b782e68df71ecc37d4d95a3ae1ef21b1c24f06c5364629885ce9b1f14046c14d878f661d826c1c17b09e93606043808b1a9a11cc3c58779091935fe3a2876c8a6714d429980329af711e427945bd8b7a1e326bcc36b0ce535de1c786729ae3046c0c84d6b8e0a09a26b4c6170b9d1b5696986d49acf093c2e84d658a62156a6b0c2b7069d357e3dd86dd031d356e0e782549a9f022c0448d548b7b16f4319893a8b7b1edc6ac85bd1a9e218a6acc08b0112177c2ec892b126a355629585be8b7b0224042870104d21edc2de4d538b5635461a186588b7b022c04486050c1217942de89350cb619cc49d85ab06de24ac0f188849a9f1784045808906e2181433985e50cb616f449a4d4d88e6138a6a5c29b06b20e2a36cc7650db135260328751251e47fc94a800b0481351e04693908e930e7c1f8456f8e9215ba6a2c0570155350695f874a9a37039c06f80e51df1344e1f084ed9a2601ea25dc45d0976346c27681b90a3134fe69f8de7036a37c269fc1b10366395a69ec06309421f4c8c2814c9a7300f4072840b00f534de29b85ce9a6b3ca42b58f1e9a63012c0554d2b820a1d7a694c51708fe13ca692c10502fd347e8b68d0f02a5346e2768c6e9a2f0bc40a24d0f88fe13f428984f29a1703fc0ca817e9a13038c021843901410ede2ed83b69a0b05fc909810d09e534060438065052606b49004ba18a7e2e822bec57d0b0618c267fc5410c6133f6283867299f70eac1d4863099974cbc1ef4cc781120a4490d4cbd86ee0b92216c08905220d1c2164ca9a412090264cc7ab0f16137264bc56b0bd93216904820295db0afc17247d9a06215ac81647c188ba2eca39cc449088a4454883857507e51b9601b8409087201e4368d31d013d1b3634e86878ee611b233fc5d90ce517a603580da8aab14a42a5454f81be))))) (q (q (q (ReplayFast.packedGroup 6 0x6240c18f16a47f0a4c9c0523987fe44e27c7c4051f1d164e0378f848b1f164c30f858ea46f442491ac3ff220148ce00683e699af335c1555231a156098486a5121871a1342814d1210faa40a2917c635222948b61448e3aa457070c8545223804a005c2ef83c8a443126c2694d8b9b161072905c0d7004a482a90dc39d083948661c98672a423078c2a6520d8aa60f22905c5d908551f863f083e2a41347d47234e7b80de01a472384011c9d344e00980051a253716037806b00d237cc2008dea871b0d0c46987fd0b620e3432c8dc51cf548062ef85588e8b00f403c83c10e8a1a528fec5290a8d47e623884a2a3ef10247ef51f58806102487e480d8812056440651ef80de47bc20184091ef147be03780691ba60fec6e848d38b62234a8f6c13f027a48628a2c693243e0f7a469c8d3221719347fdc33b0cb1234e46983431ff539ee03780691cf645142068e6a9ff70e3403486591b8a3fec73dc403080239ea7fdc06f00d601a48858e6b02ba3fb27d8c4032215234e037806d00d622448f691ef067e19643248dc511a63ec47f685691ff547be44891ed10e20ca48f751f18bc619ca8f7c06b1aa20d0c6e28fd4a3db050c465864b1aa1479e08c8490866f193419b9152997332e416a4ff5a1ea151a6e2c0d70c96147a1c6d1e71fe905ce03580691b8601b46e380d50042008c1b8836706e60e34129817f1b9e37246e282f702e547ae105920f0299479e06b851f096245fa8ddc15f02b23f4a7fac3431fe9469e24c867285c30b848d2c373025d3fd67fa880ea33f19cc8cdc0cb06e606fa7fad11700d601a47fa5199899a461e325917f86861b228bcce4d1faa05647b64ff59fea057473a51758c9a1962411c71505ad1fae41187eaa2e314043395161823244ac8aec37d0f79456e1638324a2ab20543fe83db1011454e036806b057e0c828a7c52f0b211e163218785094544ae08c8862a20b1a643a7840307be001c03c50fb8b9617342c550a98512324220dc15d08351a2e3458240a113096c12a82c720bf0dac1af4f2d896e054a0c3c0e3035e062c26c8cef030e3cb27eec1c31f9f0a541204fbd88ce3336666876e9f6f45f41f94f9d88be0fca7cdc5f90a6e162a79dc29f27093cc61d084289e5b03d40c581769e0f0a3407092949d7313640bc4e9b850e3ef2706c1ab01ee05326d3c06303661ac248bc48112270ebc318490d851e082a482c1b1029911962b585b508c923de3db85b891df1edc3c648d58f661c4a43bc36711a920d641a887712a6046452448778226046c4e848359302285408a8b1e8fd71fac401811b0fe5208e43b8823023220d243bc115022621da472c06b02a6009c06d48e38a5614b460748418136210245ac65f06ce19ca459c4770c1b194c31842d9877a12443bd877f0f421c742a5860d05b122c61de889b8a56151a447c47f09e6245426148618ece1e8a42fc55b0ab20174706485b858a0494174484f8a561e6c422c7b30b7121060c991cf091d20f602b80b0818f024c04880c69073441472883ff221d20be82e907d0b6a4212415c52b0a9220866d387a4903307c413c48018fd21fba3f8cca900f51fbe3f787f111891fee8598f0904c243723fbc5b520e91fc63f788b7111e433404980270032023c0dd84c9105e22cc26588b102621fec2388115028612947968f3b0a12136429284f711691fbe86687f7105606ec74d84c90fde217c4108093004e006404784cb0262216c3f88471022a050c2528f2d1e76142426c852509ee21823f7c097099206ec8668801107a2064422823d0192009c00c8091099604c43f7916902863cc47da815f1bc12066264883d0192024c0158027003202441db8841099620e409887ef106645a41e58143077a3cdc6f4880d82be3f3a400c097109e1324866880d09aa05b4047808d2256026c04884cb0a46226c40c88ef11c6200411e81431f212066064801922d2024c0158091011e16cc1db80150796238c40081431225203604b884f099206ec0498091011e0e0475c823d002a2064265809301220edc866808d005600641e588f709fa2414472880d0286228247ec0930122187c0e448f7a19a02340138019026223f448288f711ca203404d8115028639f247ec093011e148c27b48198992024c0478917121a0dfc27e84f709f223f4284846f094a206275cc84f219a0344048838b1d713b9e08a88629d73417c7db82f321513a6e41581bb0fee025c437884b219a0344049808d0122023c47a809b1d7208f44a183b71dce3a6c48d4ee7926623d4068808d005600641bf8901079a0e2c1df83811e193ae686680d1011a02447728ea105e20e2c7734e9b82da3a6c75b82f107163ae2415c82b1251343e1b782e49213192c364482b812e20ac364864b1211244e046808f1142239446384d91bba3e6c2048f949143228475684331d4d228621a84371fc5213e06880290432213c44cc6490cb120ae24f87f7012e433406980d1005220ac28c88990c9208641c588a1070243ec7ee82f3211122862858912913740947ce82f3201d226604b86c8912b3c1c75782f31dc1213e06880290b520862415c097093e1b240698093011e188428f84fa8fef22844558097219a226c2658899037620ac0b6884f0192009c00c808f112a1fdc0989169022a37140ae8f2c9137034c049808f1136) (ReplayFast.packedGroup 6 0x141c0b94797828203e432b879702b220723cbc06f00d647dc7f545c5867a1faa2e1c5c30812102c8a045c3a25e103489943538912047a0a0c06f00d203e4723814100de01a40358deb01e6170c734806900de01ac6f583911ca606c40368e1b1c760a2417b835301d2171496d87d5010a37fc0cb8dba8b8b466c034806f18fe2e9c06b8447088639ac733851d09ca482c33945c380d201bc0358deb01e606ec1a9c06d00de01a470d806b1bd6032c0108a871cd60e440d98e3b1ca639a414480e905ee111c3ea92db1bfe1f8c3f38f5502fd0b8e01f818b023d0666010819906a605fa100c025002e140c1e3414180d201bc734820101f201ac6f580f31c8e31fc5d382e30286050429285231cd60e4c33985e1088e01b403780691c361e5c91687ff00da01bc0348e1b01aa017c011823b252a48ec9758c891c5a094c12a83450b8a170c7338e6f1d7219ec6ff83591ca51ffe06a806f00d2008c044808b1c5a399c2e282548f2f032c0378069002e038c0568dba85c7080440e84cb05c5061e023818685c7200c0378069004a005c3ff83c70772396a100c06900de391c24f834309a105ce23b849c81f303e40b9806f00d240ac0b980f9040201bc03482e11cb639a42038e6c85c332cc89042019bb2142403580f900d205cc63182e101960e4469f81bf033e06540c4919b00de01b432b917309a21254261862306be08a417184510f2e38ac3138201244138ae6df83fb1b711e5e71c83fb1c7d189e042805f0512038489891f285c701bc03680691c3638ec6dd81831c150b8607c81731bb201bc035806900be0b8c82a82e11cb637ac6e981b31cd232742238dbb010a038c21c8e3b05121b2a170d0290f2e01a431390591ba20b846598e2b1cbd41661fe839907f6189c22890290f2e01a402f8c631f0a39dc0d984a105c232746df8e3f20b24cbc1f3856b0bfe39e282cc08505120384359505581f205cc827c06f00d240ae7238e4507f6392a2c9c2890b2540a601080170a0614140988c629f0b01ac0348de91eef0fec6f74cb388024942631c06923de375a313c50901ae01bc0358069004a0084313861d0cba1ba49c191e5098612843df89028f2f01a401080170c7218dc09a8c628b270a3c71242e381f205cc037806d00d209c670d8e1904030fec70f40f980de01b410087970812424c13887970816102410080f902e601bc8848f8524e2450432b82e323490b86170867285c7008400b84990262141426942718f2e102c204820100de3ddc2c98cb3038e070c138822920a909c606a806f002e008c863905904e20b8c12a85db03f93dde3cb84091eed32ce3cb840b0812080403791410f2e1024100806f21d61e5c204820119653e3e13280a099670354065806f002e008c2ec85e10bfe482c12a80ad2276450c8628cb31e411e5e10080f902e6376403790fd1ef23614897840d22661e5c17085250ce601bc036908b01aa032c00b80230bb217842ff920b21c609540569135225a42ec78981c7196716d4659479780de44bc20691330cae111c07384d1093e01bc036908b00d63f7c06581bf0722065481446bf8a5e15621eac5110f2e1b12100c6bf07aa08042d39154840305cc1ff840300d608047f14f8d85da2ec2100c07507aa1afc7c6865708060ffc6ec845102e601b40d984a10fce08a4846904f21ce070c1004f8d88063dde0b9806f246d0f5620183ff02e63df435f840307fe05cc880915b08060ffc0b9806d211a440424f8021002e1314098813505c6413c0e18dd908060ffc0b9806b1fc606cc880865700da42342288195033e40ac68d90e7010e080610083d521511afe202840307fe44e40b9c025002e49fc7c683c709363ddc0b984031f1d05ce0348025002e0f1c24d86bf092e399491181730ce5080614480e500be49e494a8073251e47b41f3800f04024b6a7c6c06f25063e347c2528b8386080a943c19701554a0e24d925ea4ff01bc034925f093649f66e68f6708063daa93dc62f0c46130a93cc0e505121d641f18693000601da93bc0d7004a4e0c939c391014549c66c984091b0949be0e38c90a4d7078c16e90f50a99499e14792a6a4cb06c49c042e18042005c17052418bc219ca89fc371050544c606a80690046097412991311b5e097c6d9513184c209947024e65804a005c31b8635079537668988dd900d2009400b913f071a39d41fd92411cc10e36291838c9c57398c222806924ca38ac14785ff241639942328e5ca4cb035401185e10bb20952931ce71086e36fa89fd13100d201bc1c685231cd544c61c6806f226210241ff8523227d44c61c68dd90a4644c292fc025002e0f1a898c025002e44c42019241226d44c60378025002e44c4920c49b078d456e1149241209d448673183fb1ced3d56329915a871b0e344924dd980de01a401280171bb2374c7c291ef081a3d547c44f8d80de01a46e9840d1f1247bc7bbc025002e3d562d683c89bb337647c6840300da01ac79e8f6b1eaa0e4419c8f7705ee22727c6cdd90806148c7c64dd9a2423764264838c9bb301a46ec8523124944860348dd90a46448292ec74f251e460c94a8009028d469601080170ce636648d252538bca165c301525187fa397a926c52f0ab548860368069244238628f6c28900be1ac48ff820323da2072920c0cb00da42340df819f21ce)) (q (ReplayFast.packedGroup 6 0x21c045808910a2065c80c4851815a007412a825905360a7405780ad00aa014c42c90cb0c0e214424e862f032e0d7a42cc0870116065c80148518116021404485a70b7a14b442c83cf0b7d067642687d90cda239c06792fb085600c400f83a1075a13d42f088d70162067424e884d0162177c0fe885091cf19b42f090cb015e02b400e801f00aa239c217842b01b209544284ca98cde19b4496c17b11f313d4317918e90a31bec04380890bbe214442c81971ffd216642c88d1077223e242cc1e310b12146043808b010a022421f90150ec21da40bd92d30e0a23b442848678df6022c042808910cd23b604380891ac1239e00f80531b4610ba46bc0cd019e0954018842a8fb3213437d808b010a02243ec886790ce177c49681e304d21c0c3b3843f0776235a3ecc8e70fb2022404580851dda178407680850112022c77680872032065c05747d991ce17843cb88ed019a095400e803101d7073c067808b010a03ac0a080ef0466169c2ff85bd07e634d2075c0cf010e022c07580b1032e402c11985a70bfe16f41f987d891db17843cb88e70bbe002c05e808b010a23b40a08ef71bb2073c69f81fd04aa3c9c027805d053a36f478a8f291a7215946544dd9810634fc11980690c0e37162308d6b853a036a69fc0850116169c2ff85bd0bce3ca2476c66f0cda02bc056801d04b2095406c829b032e0d7c31784f924e9239e2f0866f0166000405e8087010a022422c842b25f600c400f83a1075e0e9c27788e71d6a405480b80ad01d6406c8098df907f63282473c087010a1e5c12c8255019a0a6c14e80ad06be3afc75d8eb30c4622e62b585950b79219e2f08866910f09a421f87050ed121661df885890a3021404488b910a2220e0f1826890eb05ec41d46fb8bbe1bec47348579a9e078c6b587ba8df71784042808910ae17640f188ed04d21bec6a74873858e0c72426c5d9110e177c4418d4f0f721d9c045808510ea10fc2f0884d01121eec38288730a8a09a2439c5df110617644438d4f0f6a1e6429588750a8e0eec4394c8381da320a698c759001a0f7a689c62f06411a2e689868a921b071c4864cd7877e40e263ec6530ca20fd263ac4030b85318e6148903877e305246fc1c30526080a469c0eb1a6121f656783bf157120ee23c84f48fff14ec01947e7873610cc20e47e387160d9c8c747e18aea3e723cbc1d518f91b8e0af80768da7012420385450781195e08292d48c4f066c80081808b8b14141bc92408aa700e47ba42e3839a0862100c24f04f505de02b80a881f301448b440758ad63f3a02fc06b00d203e4374807500be009400b82010b8a154c63381771bde371417191728aa701ac03486e9004a005c1ff8403080a154c0bb8ff705c60f1a2e2c2012335154e0358e6519cd0b8635186e303cd080602f80f902ee01d41008e65244601ac03486e9243105de0358f8507fe100c7f140f980be05dc17083ff080603e42918553226d03e617080f902b2203a2a9c0f905c2056402f84a11012132440e438d8c32184c261435387f639d2170c0f900be01d40bb835302220b8426281bb0b890b861708069099e140c24e84790a460e341fd8e610942240c1fd80d7019601a4012801711be10a472e843509b238ac9438dfc871b148c06b8069004a008473a8e5f0942240c46f84291ce2136421b8e031c56065c0c0435385c213441a982e109a50d4e08880cb08ee127428381be85c301a432b82e085c7125c906867284eb11cc245417780ea488c732925f092e05da136c5a10c1107a60f0854c82ef49dc90c417586a209b20a0c08501163b7203ac0f900ea01a402f806b0282379420191ba828303e403a805f00d205648278141093e1284726852311a613420a0c06900ea03e40ac8e4b1cf6009400b8175078e0f2424b8553028105d6034807501f2056463a8e4b02ea017c222806d1c2a080429181bb1c9a05dc0d98db703d222d43138e3683d30444337925f05d6131441d811310f905d600b802500ea03e40ac81e91cf50506034807501f2056463a8a95233d01d602f80f900d601a403a8de501e6392c22281410366128471b806900d637940368e15051203a43f0414180ea01a41c68e4c80eb01d4072805f0806436203ac0f9007201dc02f84050806446434a817501f2017c201806b1fa603cc7329207007200940108017078e0f2403a8489092e154c782811f05c606240a0902283d3155c1e441e5a23e444c2da90b0830706cc250814682eb017c1ff84032201050645a817e80bf017c0a0806f21a905060a080f900d601bc02f8fd102b24424073806d04ea41ea03ac0cb004a005c05583c703120d4a02fc79701f20504037806b0fc608a43f3815900ea3fac7e28fa307223f6402f8ea902ee05d40cb80f51f2d017e035806f00da05647d580390196017c0428265030606240898a8703ca3fb43718447214d05d6035806f00da3eac1448feb0196005c0bb81750da6495466b41778196005c055417580d601bc0368fab0512035c06a805f004606240cb8f97010e06b40f4817702ea3eec26a83451e62094c7f4825d26a11f9e07c81410fc6195c40e47e38fc605641c887e300de01b43f39097228243bc894828901ce49923f3c06f00da103484990eb224e0a2407292648fc701bc0358feb081a3fba3cbc14100de1e5c2e1417389a2) (q (ReplayFast.packedGroup 6 0x197c2098189026e0f3c08d902920aa13f448e8c0b077e2b4c0f1809b110d41561b3865f19c222d456f9055182d416638e82daa053046c11c841320b213f4274904f123a35543da87170f3242fc1df9028a17f2dac55781e3214f0ad416d491d8126301c48e8acf01363a5433c86751d163a641c3909788b6036a82cc239116a416430c8d5509ea1eec0b486dd031941661b3865f19c222d456d8c1320ab026c64643cf879e2d1c67084fd16710f3e20983cf19c213f459a8d550f721d9c58783bf087e026c53a43cf94fa2d041e78b16a09f0d9c163838506bd41163288872a05705a40c643cf81360efc1e78d54a053226c80dc5970c11395e29583bf1aaa078c72b854aa033405c21580312636095280bc45b23852166016802f10b1404e4339013202b0ebc1d085ad0ab1404e215917d03ba073c1e3855c9ceb165c3034a9b80aa02aa124ce7504922a6a1e9c2f907a6435a801d0f505b52a6e1b58a9aa0031e8c3d2871d0efa3f3e7e782da95373a6c13d827f00aa02ac0668a9a9f9f183c2474ef38efa1242126ccd710c210fa124c24d239209247798c22849b47241264f81875e1502126c24d1ee716b4304424d9cea093474d842b005e007c1d0813718ba2d1c60b8a69077e046c6648fcf18b10936124824d1de7024c74d81bd272a10aa126c24d049239d474d842b005e007c09b8b3b1de6046c5304ef388560e8411c841318a630342958d55077e1ed47bf86790cea3dcc7c083550d5a0d641d6865f09ea3bcc3348b8d056a19043d58471186e193c48b4fff9d3610aa7ecc52f0b42156a7e7c4fd1af13ef6243817d09e93eee2d28ef09dd716947754fad941a28441df91a29f47193c2c54d598cbe0b1c6ac4f97874e115c2154e758a0205ec73a4f8f82d2138254dca9b0c091e1e3c38d4c9af3197c6bc4edd8bce3b727c2c50b09b93dd63cc903891a3024c019812f11a1380e00f83a11c053d5619c831a9e631ed43cc889a9c07380c24e4f29a38a0d3a793c67509b93c96017801f02693c8e3db8d5481af009406b4f1f890200ca06bc0d726f53c568eb8cf09e1f123c783c77d0f453bde307848c9de70e1484446bf8b461afa76ec50b1db93bc63248d509dd719242c54edd87b6451a769d0671b993afe24186309d7311cc6a691c109153ace241814f1b3d08fe074823e8f0f1e1c6b84e9b88b618126b0cd6123ae18522e0c52d0bce170273dc3bd234539d627a86190cba35e2732c71d21ad38ae15a8dfd8f561ed26ecc5ad0abd36460ea829904b5360e0f982829a7f039c7de4465850e1192663c1ad198d10b60d6842c998303f46604c9381c2324a69ec0e7220934d60708e9a9a2f02147834d0d80ca429a683c1b31a7932960708ca48faf03943eb46e380721b8a100c5dd0401340e0208f8e996710146594cf9835e3ae2459c637116533be0718cee894b11c42524cf78362345a372c0e30dc91f4e03387d28fa300dc3e8487589fe21d23f3c4430fcd31c60828f2c91730a847d648538a0241123e1c0df0f851876043865b0cba022c68391971a06022467c932319ee4e3468686250c3a22e2428c65b01aa01ac012865d01ae4dec03692c3014521362ed8d9082eb0a6c0ba47d9853231c20ced0c5217e0ffc71841418bc217640758141019e02bc0568ca9003e10ba0a0c5e10bb203ac97d842b1952007c05840eb91ae219c05640b38bb202ca05ec05503f902ce0ce8087010a022c4288ebd01123bb43ec8f250bc21e5c0a080b301b2095c1ac8f0f017a022c04285ff0bea117c79385bd0ad23c7a059c7d9033a214442680b3010a02240458eed0bc21e5c0668255003a03aa426c5e1010e02140458ebd01123bb4792803104aa23ec14e8f0f017b19ec79440b3810a022c79180b3017a3c7a05fc255053a181a05ec06f1a7e181c05dc5a707e502ce042808901163bb42f087970282177c42680b3001a02fc05d80bd07a2214c76681cf04aa07f414e804f1a6a36f46a487c490a70f440a085df0bc2022c04288531b7a01a469f8d350b7a169c2c74d3f810a022c0448eed010635aa473d2fb085611e4468c3a1093921462ef884d0fb217840ce866d016600340058001010a022442888e711a2116c22b8eef1de63bac69f8ec11bfa36cc201807b0d26487c914893b00ea3bc410f8ed29a7f02140448eef010e3ad44298db31bb23b9416981951d09214e201885291a3067404480850cda21343ec85e110a2239c2ef842b0062007c1d083a703fa3ba47758ec1010a02244688eee91cf021c042879711ce036422d845704aa095c01881dd085e05ec27a8eb31d7e3aec31088b891cf4bec2158031075a360c12c485190a221340ce808501123bbc69f801f0856116c22b8eeb11ce36cc027804d1d823a141698dd91dc934fe0ce808501123bbc42685e1010e3ad469f845b08ae3bac4738db31bfa3b046ec8ee505a63a14701c0ff025d37f611586069bb308b430348e78166000420188e700f534fe04280891dde177c426842b00620e841d381fd1dd23bac76088d187f6214e46881e310a5239e05980bf0d99219e00e801f10b3095406c842a90a321342f0886710b20a74428485984aa00c4215845b10a3181c043808b010a02242d385b10b7a14b42df87bb0dba063c42446fb8ad61a2a0cec84d033a03b443385e10df619bc33685df015e) (ReplayFast.packedGroup 6 0x291c50185610b4a04cc7478e951d2e11442cdc3e10b361ebc3a84a038bbe280c5f38b5d0a5a18f472b82b50f6a13243d5847117a9280e2ef8be091c7177c5f5424d90ce1da412485e101d6177c1268a430a56078c5208a45148e28c450f83bd056a190481c879b0d1211c42648a3e849b1da443382490bc2177c209811b11c6078c47c83bd049a3eec5e449fb88e21a22126c5e113f6291c5aa8bc5056a093472b49fb982a395c65687b491c7046c2098c071826291c5b682b50c8227ec47185a50c92196424683271cca1dfa471c8e31abe303a4fdc47109922ffa47cc11b200240e2433c76904921784075886711f23eec50348f991f227ec1df852b04921784075876910ce19b47de920b0cce104c08d84f11406366c3da85b90bca472a501c11b0bc2449a500d05521ad23de33a88f693f709242f080eb0ed2219c7dd8ab691f309242f080eb0ed2219c3368fbd0bbe482c3338ab11402046c56d8acf09e2132454583c5154e2b0c0aa813312d60ee40a18f3690cf178420988670a5623e41df8a9f1406395c3da87990a8e16644fd4a9f877e104c08d8a15077e14ac2a385971b361ed42dc8a6f8bca181a523c2c710ee0e14326833b0f2e0c7250acef30f4523e62f08ab31cae1ed43cc8a47153d219e2ef85e11562280456b811b1cae1ed43bc8aa7077212423b4c2490bc203ac0a0841314de219c3b48fbb14351da620982490cda19bc2f081410bbe03ac5378867142a2c441df809b087e1d843b487b30dba355411c88f902d2063a588c4130282219c7dd8b16942b3eec5a0486790ce14ac50a83bf1622285c72b87b50f721e643bc87670a8e40a42cb8d510c963eb2588c3bf0a56026c21f87630ec21e643d98cd71aaa16e453bc25f0cea3bea50ac8671626395c3da8799148e2bf2433c5df16222cf450a8e5701361ee43b3901889e3194432f8093209e21dc2788867219235640194a6f849217842ef841314ee29bc1df8ca91ff63bc453e4ca98bc2177c53b852b249229e42dc87b50f32151c2cc8a6c81d719b40758ca8a0532c5c1df843f0136286a80cc43f07722c127fdc5a514f9232602f88c89def0ad416a4dfda1ea0b726afcdfd1cad348e328832099c304644a448738f2e21ca656c7170ef23bdc16d4a478b3222c24ffc2631aa924b632685b11ff524762f38b3691af20842a54861887e21842a543cf877e026c877424d8f6a1c5c16d4249879e247432f824d148e0934124865f18560d9c67084fd1841092612682490c6a4054215845b10b240a46114249849a0f3c124865f0826235c43b8367125a14ac4ff81e3195a338427e84e916ea463c15a86231a461ed485f4d238e2e1e6416a8549064e165c32c4cad8cbe0d9c4ff90190136247461184fd11f219cc0b48d5f0b7219d46568d23214f0154058501997f643f45f949ff957e43f455c492d984e43f460f48d7964a18cc8148b1c849b0f3c48e824d11ae29a4319902914bd235e80c8249079e247412688d70cbe104c496836713fe429c29581e319ae1e6c3d990bf8b72179430250a794b643f453249ff948243f4522492d8cbe281c88289fe923b14041b6892c849b093448e8635202a10ac22d8859116a13f462c491d84920f3c12690bf0236197c209891d225a026c43b8367225e078c1df90ef087e13f43b18b8b0e2e429a897cc5d21fa3142896c65f15be2b4c882c36721fb13f4670491d9816247460b4913875a244a85fcb47167224763199028849b4064126487d9cae2b7242cc5ab0c01093648e811b079e3e5c124841310fa216433884fd09d20d848c7837b0566188c31682c7217e026c1268c53170e190489482d70e321c4c3db871f1cae0be462781ff0b4a164285fcc07217e078c38c87a120720ef45e14859923a21f4209811b0cbe216404d824d21de0ee41b38ce117d521661e78f970cbe104c87e852b03c621dc1b388b519c2184c30b8b73056a0b6c38c87a10f6e152472b85b90b2e216460a50fd8cbe43f460950c78e361b6c0c9487d84920f3c48e811b218e441433884fd09d2463c159862315aa21f4567852b22520b5c38c87a10a8e165c6a85129864e1b22882c249079e2474863811b0cbe44141df887706ce3384893ca91056a447c890d05505ad447e1948970a20b197c56d90fd86ce3382877c11b087e1d8c3b487790dba123c6b8846f02d213d2863cab70c6640a4557424d83c60efc12650559de61c6a48ec91d2033405480c842aa05313f445a501988b6404e2d686009caf14b42f385b8923b09242098e5709fa2cd4587852b077e247453a4e578492197c209836719c22d0458b8a7d0a560efc48ec09b087e1d8c3b087990f66151c92985b8910f026c21f48598bca162a075c85910ce03ac1b6817b026a06a21e7c3cf123a197c4438a4786ce293c67084fd148d24761e7824910b2404c48e8e57203230aa72bc2390cbe104c72b8d550f761c141b3902919c213f455c81e304d2026c5f95029957e2fec80dc1e3013609a272bd019184d247612483cf20322c921e7c24910b2404c11c865f08260d9c1e78887123a29a467084fd14bd247644383670cbe235c48e8ce109fa296c2958d550f6a1e6452083bf2036151a48eca4514ca395c50348d786ce197c50d8ce109fa284a443c50102f622d430c84f4879f0d9c12488592026219c07588d70472)))) (q (q (ReplayFast.packedGroup 6 0x310c8a68c3291af0ad438b8a0505ae078c19489688f3f2f846188c4f1dba31022d0c0eb09fe21d40a0847909ea380c215845b239603ac23c84ff09ea050426388751c0610ac22d8859202e17840b48413148e235c51c84ff08f213c447b8a350b4227ac51f8ad08b43395c3cf8aa50b422b0246bcc0714b62b3c3cf88d6947f026c50f4a3996062cdc2d08b26946b294c52e85a1146923de5fe8c090b422f0a46bce57189d13c65c48b7d0b422d6a0a0c0eb0282035c2788165885e00c4017801f075a0592278cb3b02824bec22d83cf028210bc1d783ad00624bec22d80d9232e03ac209824904aa235c2838c5315aa21dc0f184f10a562e3450182b5140a1ed246bc141085e007c124803103fa4bec06780ad08b6314c6068a6115aa026c0f188f690fb194429d86308f3b142c61b44f191ae193c268443b86be188c46b435fa31e0d7c14d825482cb140c0dd88d0828303ac31b841308f213fc43a84f502d222d42f081410bbe05945a08a1b162e29f4295809b0f3e35542dc843b07762c2221dca7710c10596075887502ca298431b84ff116a177c43a8a650a56178450381e3148a482c7de841314760eec262854b12b229543d285a10e3a299c2788a2b056a0ca416a416581d613fc7de8a390f3a18dc27f88b50bc22adc295920b08262aa41dd887d09e22a4456a84c5223e25c456481130286435c38c871b0f421d943488547087610340b2487d877614ac56e887d0b323be23cec0eb09fe3ef423c84f5147205a40f1852b0c6e13fc45a920b0bc211e42098a3f09e21e7404d886107762d8c50f89b88f3b14ac27f847916e60ad43208a050f6a16e46068677098a2724600832902861e748e84a058e2e1e6416d8a050a9528fe2958a3f01361e7c4308e5714830eec5f74a3f9792305460685a1098a300251cc47909fe13d431b88b50bbe482c2f081691f7a104c56d8c1301361e7c72b8c5b09e22e3c4f98a1f856a044c19491b503211e7e3dd87b90dba1d9c50f45a18c7e14ac2f38e5707b616643da879f0ad915662ef852f0b42156251bc64f0c611e7627f84790f3928a66fe90388f3b1e7438a9039140a0b7250fc09b087e0644502c3b302221272501ce5718ad280627f847913ff01744e8c059093909262ef901481d70924075919725f610bc06c845b0062007c1d683af1dd610f410c8859079e07f448ec5b1068608c242cc5df10b110f6319865f058e1934318424981d609242ef843c8493092407592fb085e033c22d8031003e0f3c0fe80ad164a309c5fd8abf03c6308c0dd8a4f013623de76786751da10f3e2f08604876b0efc47c4249849206ec0759197076a4bec21783af08b623dc775866f0bc2177c00f803103fa45ac01780d904aa0f3c48e4957843208ba48ec219239a08ba47bc3b501d64bec12485e101b210bc0188255075a00bc3379197037621dc0c0875f231e188c26184ce91c70e4474448678eca1edc66b89ff087d09261da85e101d64bec06c842f0062007c2ef81fd07420ebc22d919710ce3bac1248b3918a2302c52383bf15a6315410c81e3206e414c2b5904c849303ac1da842f075e4bec22d919710ce3bac2f080d90062095400f85df03fa0e840a084130492238c523876903c623dc1df90530cea414247bcc091786179c1de905291c731046278a4708e614b431e8e571c562e1a124c2490f362cd453a8b0f123a0efc66b90c104c63c72433cc59076a178407592fb01b210bc01882550bbe2cec43b8c53181a2b546238b8d0a560efc0f18473056a190443348d78b4e162a433d2052071211608c848c84931ecc12447c7842a41123b4cacb15122b3c23982b50c8214ac3e387ab0f6e1e2c79385b88ec3026c0c9443da02a3a6c9bd43cf858e06048c743b581d6093674d92fa8493395c59b40eb849a09242ef81410bc203ac1da83cf157a2fe45268c2501360f145e78133250a0eec74643cf876a09242f080eb049a177c1e78a3d13fa29240f1852b149e291c5108a33129a0ad41dd832911ad0f3e1da82490bc203ac1268f970282104c1e7852b087a078c3b0809b10c20eec5e88a4716ae04cc4d5811306520d0c7444761887a078c29585e117f6291c5b2813313762efc15a811306520b5c38c87a10f6e40e42a485b907fa19d47c3443d8a56177c2f08aab157e0f145508a4707762a0c0998963056a044c19482d71efe23dc38c43cf8bbe17845fa8abb184e026c5238b77078a2f3409989d1106a0ad41948e8d1d1e0b5c1fd843d0e310ed612485e101d609342ef8141082629c45858b23141e2c7c04d852b078a2bfc1dd843f1e321d8433a884485b308e46aa424d8492177c0a085e1082603ac12683b514c6286450281e314d2291c942895714520b6451c43b58bc219b41da811b0ed2219c0f183cf182e291c4e38b71178e0b6619482d890cf177c3368c11013643bc1dc8be88ed3046c2ef85e1156a2b641df8adf148e2a3c4b7832914010ed62ef85e1162a2cfc53d809b077e0f140998985022a3a32126c2490bc203ac209876910ce09341da852b03c60efc66b88f90f361e8c3d287b30efa1c742dc85e51f9e046472b8959239625521dac24d0ed209242f080eb0bbe0ed45328a47144a28dc15a83b912a620d41949120876b09343b48867049217840758f97028219b4209811b013643bc1da83b911c6) (ReplayFast.packedGroup 6 0x8e29582e90046141c347816506da2b5462381e30f1a11dc60684170f3a281415a84f117191e763c587b50b7e16e411c86751f1e463a3c6c68f02ca2b540f182e90046311c2958c3708ea1e345c686470ffd1e360b282e90046311c61b847510ee413c11c81690f3a137c606878d082e3c8a3ffc2b50c221c7416a832913dd1f3632786310a721ffa3b4c53b041e1642011c0230ed11e4e0f091948d1f05941b682e90d1e2cea3c4c385262d008e1b68a3f02f61f2c1af918f0f2e008a3b4c47914851a3e095833d05cd146e0f681f700650ba60b2826d18a605941b6868f05d2316456a8b3b0a56078c28d862f0c5a0b341638b8d0ed230345268cd702f6140427c879b08263e5c3d98a030b72179421d451b82ca2b541748b3b03c63164295868f0a3629343b48b8d209e05a43c44769856a1904308871d05b604644f7451b82ca2b540f18c590a5624a41b6817b209e463c3e5835f181a2e343cb802319ae0ad43208c3713f61e6a21fc095087d008e1b6817b231e07744298517036e008a174c1650d1e0db462c8ad50a5630341df8769188e105c17481690a36296a3c4cc0d14b62b4466b476985820db40bd87cb23291a3e0b28c228a371e2c3c6879910cd0ba61608a4d18b2463c3e5823905d216fc08887b50ef2292213acf3116790686323878882cb09d4263827504da2cfc3258165148e2cd45c38c1f13d20ad489481a11e862ac213ac165148e09b41b68275155a2f0c49a851b18a22e1c61889e91882035c0a1850b11ee301a13ac165148e09b46288b871862307c3208471180e09d459a8ab51882105c28584dd0f161de489589e884eb11c40b28a4704da2e1c1b68aa113d205a40bd81431882142c347416584ea131c13a8aad148e0db45e189350a361da461a8b39171627b443a8c450286142c0b2476984ea2f0c28d836d148e24d455685070a56035c3c98abb0ed211bc307847515822ff40f18417140a1ed472b8fbb18651da63b48b6b16fa105c28584dd0f1a1edc7dd8e5717111da629582b50c821f343c7882106521da40f18aaf15820d0c2858417222520864ed89c1082e3e123c9cacb17062cbc4f081e3056a0ca416a87190f422ddc81c4769856a0ca43208cb884eb291c59f81a104ea2b4c6108c0b16722e2c4f68875188a078c23983bf056a046416a82d986fa123a13ac26d167e0684523836d15620b643c9847304ea20845b54275882e09d40f1876890430ad44e083291e811e4e5f98ab916ea273c0f18329056a20843c94ab19562306a54fca9f0e252aee587841715752f1e9028cd697872ab40d0479399ae1e4a13ac3bf19ae09d43d14b27a1ea40e213ac77d04e92ab61b682c102560cfc17341a18c660db432f817b0a022ad4325885308fe145c5568b27059e068258ed123091d0b662958b0f163a2ba41df84730c82449415982d88f2740e41dd8bca8a2308ec3c9851096ef300c1dd8bdc96e3024c9504b5b877a44925abc2b50652046416b4ab586da05ec521862f06be11e42808ab4834310ac00f84c703412cfe1b682c1067e2a840ca82e6926b24d40aa802d059e0d7a59ec52b0b752c9e32f90c306bd290e280817b1b1e290c27c4b1f8e0a1e92589c1e310552c4638a86c69607116c489937a91df23bc2dc489b891e3c1c44d4ad98b3222ea56bc1e31ded0b6620b83bf04ea3ae43bd81690f6e0b648c74ad1a37e1e6a567ccfb17652af61df82751e0e153229ac1c71a6909b629a826c95632ac46014abb95d22c9c4bf81430a163fca55ac01d005a0682550c2c1067e2a82558cb83165e27841948ab095670ad423991b895632e0c59789e117ba0ad408c83b9224114d631a836d0bbe22d40cd8534955704648904aa588b24bea550c7cb05c92a7e8df84de834304d40d04a89834229de02b81a894c7188c32c479f8c7a2f5a29ac5df0b5614d43118d5084db09b4280879e94a7116421548598772468a2afc5df1fb1122e2ef855e84db294c42c8a4d188e31646068be50772177c20b848b0ef61edc1368a0294bf1d943bd4a5d823226e252dcc0d149a311c8ab8c58834306840d44a5390b2308a29ac5350f96156a29ac62d0a6a0d7a526cc4708e6308a524c48f1845290e22c851e8ffb017c3fe487180be21c2128c9eb06b9008e01181df04a2036a51fc08f00520d7a51cc08f01220d8251ac0cf0a3127ae16682cf006525a6047808d035123de20b8ff291af277420b89bc90eb27b41948b8a90e7236c453881d0652017a42cc5070f3f0db431a865f22291b662d188988b5316442c685a188be0fc2278c38510ee194c19c8872849316a444c416586863f52075c3a1085d035e07584f101ae05940a08b3909e24bec22d83cf09e210bc1d7801f00624bec22d9197028203ac12481fd188a31645698c51098e3bac0f18c3518aa2f8c28583db20ad13c607584f1099603ac31b84ff087a11e427a816910ea05045a38a6915be18dc27f88b50bbe31742098bf113ee305c1dd811301361b6421f44f181d613fc23c84f502d221d40a0863709e210f45238b3914be302c5698b8b147e27b2278c14118b110f62f08d78828303ac0a084cb0282168497d845b087a19b48e1443d8b4203ac0a0842f25f6465c1d684c7075e10f422d8eeb10b20e8420990170bc21e7c51c852b093a044427888d70f161ed42dc8e570cea)) (q (ReplayFast.packedGroup 6 0x2c248aac11b1475454e3338608a29b261c0f189f2a297293c08c8a1aa28f084411a513b81d24b3a89ccf9d098544de15b823d069d44d619e8394a2670d9c1ca4cfd8c6e0de467e5131895e31aa47bc8f7006544be31b8321155a22cc0a9512d86f60d22671c01d19c544a60fa85e30ab52d0e23f83ac95ef01848944a7994f22bdc11e8b42a253018c0338deaa24f039437a5125848a4d2288ac6370cba13fc33951138cda19c413f5105a34611c48de50fd87020aec1a4480788ea201a5e1c537178543be283849ca18717bc69b50c186e60e524bec62112f91da632787691df600ca37dc4530df542fe06f807aa14b0a7412d509d8672085411850918776151a82bd0572122158c84e50578ad2159489e4ca583163292170c93310de078c4464041808209941708cb8992700dc6495055805a04ba829c02b0791414607b8146a09b432412950459cd613647335041850e47ca153c261050e0a9a81ec3a5079140ee2ab8a62a06f432463c5029806e01e280cc5e11552026c5e45017813625c280ac4031e71404e0bf8fdf80363f7a1a5c2bb0695400e2d386069ff702240438eb49e4311242298f208aa31544531450d838a097c2864fdf805e0f227e7c089050e1aba7dec52f0b46156a7d6c10502a53e3e02691928f63115c1d38bb28b3b15947ee86ef0f6216727c3cd4907c23e160068f7f802632427b9c3a114a53d862ef90129e870dc41ca4f37a53208ba4d2c5e113493cc607e8154904704644114f2786ce20841ca4f238236435a78ec33904693756221846894c701740fe4341868207e453182e50cde375277dc53907da164277cc12b12153bce31584f509f20ebc5294ef188b210a2772d18b1582181a2c6c5370b1937566ea865895db0dbc0fc8aec9dbb0ccc8ed4aed86662bb2768c0e9088e47ca6acc52b0f421edc6ac85489d9f01743ff4ecd889a111c22a914a9d7f03a42344eb980c24dda732c57b22bd38ae3b987108da710cc3694e0385e632226fec0910532036a6cdc44b073a0f7a0eec25704a607742e74cd98366336241dc4ff10751d563bb87549b1f07f4119474781ca01ea1e0c747078135e629b8d029acf46cc0c64d5f8a0e46a2492c66f0729233e036806b0c5a187c190489d857e4652407c80f124922067b0807a901f203c2d8806d00d222744408341046922764678327065245d444e4d59967a078411c827a9a7b17843014d358ca2454a681c5dd1acd233e02f88ce99df0a74864908899af111469e46c1851a1b025e1c5d9178508061b582009973038468148d589fa23525bac36916e932b607e81529953018c92d48e986e623a239cc4430e713156031925c98a30bbc46f4c4f800a004c225840509da0f7a622c409007a01e2621c6eb0d3201dc0028240986f016c8d08130986b0dd40f882e4986711d4618c16d09bd309608d87bc98430dd43394c1f8cde181260dc05b078d304616282e6981747748d987bc981311cc08a848d239e4772603c08f012613e2601c14f06412ffe22684d924352ff632882150b512fe611e8cf097c714045f14bf58c5a187c18f485386e6214a2c2c5850c612fce239848e97c734a406d4bdd8ca216425e7c5df1ee507ee24083b0824707ec0914267847a099a46ac513102d1dc646a85ba8d571f243b886aa9797197c1b68852978717bc2e84b8b8c9e3afa2c7c7d90b1d2e26766904104c240f25b8d0a52076099477247ff81262dc22c7c58f0ffe31aa306c47f0c192e1e11e83488ee3480c3b882610e752df60218cee96ef073c12c4b7585820b9a5b8c3a100652dae1d08e9b08512cfe0798146966b0a8c1c54b2f8536096a593ca5b14f92c7e9c180a2875b0eb42144ad3893a1314310862f08fa45440e68ad182a60c82565c62b09f11e7631f879c82470ddc0914ac1854617f255dc2bf0c192ae671f90e707fe43aa55acf9d0c0d07be52984f8824707bc51f8122956319444fd86308247048c1734aaf807201e2556c321154304243184a5b95f608f45a34a4d8802103472344a9895212c48bd4a498ca63afa523c5d50be6094a521c123006528fe16182c5006527ee16489fa8973280c30244ad897212b43184a03819a033c2fe49fb859600ca4f6c5fd0c0d27a6032927893b72ef42f38bba939f04ac17549c18ca6120c1658630894711d428584a292fb18bc18e493592fa142c4bd48f78202040c31848778bba196c339487585960c72433c2b7056a2d3a216c1c70859214e282867290430e1c06d47ff8c9e16323dacfe31bd2100c7ef479d8c7a30f23c6cadd03c62d123b1c39f07e916e629585b88d1f116c5b84675846a1b3c11844f180be236a270c6510b1910fe28d82e482cb0efc0b2443b8a26214a135cb1f04d50ba631f864117010b363ad876c834311d40d0426d8376008a0b2c3bd1791008e011826d02ca314a011c16500463162159cb2705a9008e17485070a56008c16382c1056618bc0b2836d15aa24a44928b3b171a078c50287630f161ed432087ff181a10ec6238475082e30dc2dc8a030bca19d416684e1093a05a41d9843f035110ee0b2802305822cec31782e90a0e2b54159852b03c628143da8925125205ec6c78a4309f2145c20984f10b72280c2f282cc859f078c8019038859b0b3c166862d06da04a401983ed032a10ea278c50711cd008e011816518b1) (q (ReplayFast.packedGroup 6 0x17642f986028f3f18fc3cf491b9b320dcc099490f88060fec73148fd88ee28da477c12b11dd23d68db82da91df0ddc46ec50712d122fe23981150919137611e8093011a0244047809b1dda3ad420b816d117d0d9604680910ded0cd620b88ef09b9020e04189371251026613182611e95020e04180d30056026426483f0813323d43f4886f012202645e189430106024c0468019005206ec425809b066a246c20b8eed194e08f4462836906ca140c45a85df05c207f45c44365911a212c049808d004e0064480813702363a4219ac0d30056023c46a83f0818f17740634099810600ac00c8029004e3eda041c083066a0d945768099208a24f219ac881010502662cb809900e2020c19a888186d2023404888190fdd0cd619a813d842a08d2041c09900e2165c04187e9027a02643f48083067201c406980d1003200a42cb823703fa0edc487413d803200a43288215229e363a041c099126e223445580610126023404180270032207c3af832911ba212c097811311fa0e4409e8f331ece3a247b480f7110123760c48099126e2234455881f0652023404888fd0722237485590d51e020a1c1308c9291bb026449b840511b904f60308093011a020c0478f9320423adc80f813d1103050c1ce80df006e10146278880926f165c49b45c38b2e10142e1493781a20244047910b1aa223f431187e2921f17f47b048eba4623c0204cc099117b165c6c348a5811a0244326c64d114a36bc12f8db4914b09841318e068133032400c91690131219600c80c922d110c612f8e86883b3a042a28e8c879b147c27e84f886cb165c8854099813210741b2892d12790d9604c83650b3224b446e4365925a24ca04cc41d079a165c1b280990ad2354449e409981a2034c048808f013217f4451862d0fc623f204cc0d1005208640498e1d089602346d8808f1bee02447088067121a388c2b189370ba6175c2ee862d10ca23ac3f18431013602646638e168fa73d746f04431811e37dc01380f70ebe377a1b2c61f0c46034401482190122023c3f183650862228c3e988a49147024c04881c88fa724dc45f85690702385a218d0cd01a200a410c80d3012216cc2fe84310fa624342b488a3070222f2486ce110b6a388a3e9ce290b6a3962218c0d1005208640498e551bda387482b82f7114510760688091011e1f4c20e86230ca21f8a20ec973121a107409d87d3079a0344048808f086218ac31684c30fc624b429b80931236250c48784a11ce6105c47a443192e6243420e813b0fa60f3406880190052165c2c884310c5e0c34261838b0fd20da47dd82e103fa243c2508e0e8863165c04885910fa60344047843092e71f4c4b98fbb125125ce06880930122023c2cb84fd09f21884315862f0b2210c610a87e2883b15841e68093011a00ac00c841d086236ac6f6890d09aa0dfc4b983cb1bd125ce1ce844b07fa10dc6c583e0921b0f34069802b003214742908ba7098a0f2c65988dc88631f4c2cb84b301a6024c013808f02aa147c290831309fa2b2c5ee441d8fa6024c048808f0b2e10746fc8e2f1bc238cc26c8d72883b1f4c049808d011e165c2188d73083a36f46d684d91b8110763e983cd0126009c047841d1c0239cc22881af0ebe1584049808305da0c4c70e828f12e62ec220ec5970fa635cc1e68027083a105c48681550ca20c1c1898bdd0a6e19644a1490d921a35ce013875f0126023c328830706262f7431584fb0cb2246a486c39d08961584013808f093e24341f3441d879a158420e87d30ac20f34013808f1ae624363a891ff121a1d7a6b9c39d08961584013859707ce127c0aa83071ae524361768313121a37dc26c8e20883b0e742258027083a1d7494783e7180f127c0a94431879a37c421882871bc510c60498ded073a023c6ee808d1b56158404181af08a237bc03380e308612e9e06991af0a3925ce0708e3c8fa7025c3e948fd91fa20023e9c59712e619443e9497391fa3d0c3f748fd8122023c1b047d3842a1644316831c812f02440478339012e0d861b3836086d3024404783691b4905be3e9816f19f119366d98e0504ca38921e6c5970c9a3eec6e98e47079a19b44b943cd91fa38b4603891b011e37fc06989290a42193c8e5808d01220f3431682c10b22086c705827905c10f3663f8ba70c6214dc1e64e2d81a2024404786210c5618bc2c88e67011e37fc0488e2d1ca60d948e24e67860a1f8a6e9c64d1f76023c6ff808d1b76009c00c8e670cde24a48e691cb0376246c425837f031604c46e951cd811e02448c782c7058222ac4468329103d472e462816d0376212a47ec08f1bfe024c47e51c5868e2312733c64d1f7625ce06383cd9286024c733893311ea0f3446e83bb1cb519364b9904506861932822c9330b3223721e6c02b003223d41e6841706fe246a737c47f09f523f627b9045123519362cb865901a6034401488fd0c9a17f410c8e6f0aca386a4b9c93d01a200a42cb892d0432228c70d834301a2024404786591c8e188c3f182ef1ca5216e1b7885a876f024404983b6928f25cc4c6811b128d470e0dd84d2a3830c4c33a51bd88be17a28ddc6330c6e133a8dcc0f30366051a8dac4ef0a31469607380e51ac546860798148a33f05ec827519ba40a151a8bac44522ca366a8b9c1b1167d456e0738c44a2af18cc31b863917a2) (ReplayFast.packedGroup 6 0x11441f08751251e47fc3b792671d0a0a741038e7d0bd2116c7498e911d0e03a452542079d06048474b856918d23a341fe83990a323a5422883e10ea247fc9338e850e9e460c154820705e63a241138e811eba3a1a103c207001e3362154cc691d323a340908e971d061cb415484071d250aa6740841d0b3904864728e8f02420aa474548e591ca314474c8f4b8fc2007c8b54c5184563a047a58e8b045a3a2462892eb0e163a1c340c6c11d250aa611282a91d0504863408e991b5e3a0c1158e811d0e04846808e929b5f08741128e811d2e3f74747859b9d26166c6d74fdd80d203bc041829f01b63ede22f8e749e973d2c0904f8b83620a2c7c58da901ca05749cb4f8b81de146436791691d2a006400f8f8a9f4303a47494f8b80de0c9c33d8e9908be3e743f080db042608c27bec45f01de01a40488d6a855308ac740822d1d123144975870b1d0e0a4c3408e9905523a147aec29d012203bc0348e931a02036a154c22b1d02097c154412181de01a40908e8f0d023a6415180db003245a2090c06901de3e0c742822b1d023a1c14781c3045a07fc09082030dce4aa412185b31d6a3a642da8f971d213d2e472845700d203bc75a8e991d0e0a541158e81038607fc7488e9301d231a4818822d0242080c3778eb78ee645ba75ac2a30fc2117c01580da99a3020c2b485651d1e334474c412185da03bc7418e8905e6048473e4ea3868e05e274ece990cf63952105c1b100c60bdc733929525b64bac007820a9ccf002400591ea9cc703a4142829f05363a0c7428d8f1d02499c8c8936c9cb3082c9078e0c9cab12bc74a4e539cfa0c4c7454e33850e4db2550c107154138be143825f224937c649d8da89a57127c2508df0999f06cc0d78d2a87cb38146d44149853e323c646802d021605243188a490c9e08620a4c0f1005e00b409d808f093e0a7c0368c8f191a187c2bf821905da0c141f28e891d0a333c0a486c324aa3e74759869701ba1bd47434ccf9cfa05746d4851901de333c26143e5861a0a7c0ea835904b617243068a4923c5052e90f924507ca0bb418983051cfa3a240ae814a87cb31cc6328e8f0ac215dc1f28e2d880a3a5a714c5cb1c470f342904e179d12086c7404ded8b66096a581c2a103aa172c581908904aa37b48524e0f81120a4494a4e0b8172030c2228443088e11247478e911d2a3a643d88cb11d0d381e1448e869acb0e8c6b2468d80da323c646934900ee3a0401a81cd007a00cc1d18e8c8a3331a474685231c163a3c0778e9307f611141cc806700d245ac367801900363a04998859b1cfa3a5c340822d044a3a647438e891d061a5c28c80e91c0e0bcc7458f5507be224c0d8868c9c1724ac2578fbb09a1381e14488e49a03070c14480e908c2116c74a8e91011611140338ca11a021d4494791ff252a080c0d981af05da34ae73e8d2b1cfd34061ce8d0107c215a474b4e0599423a1c074803b00f61a743b984411bf137fe077902f1b52328401d8e009be3055473e4d7f9d0e37c474946819d261a047434d01873a112c6cd83e10a323a642b588e5844a3a0a28cc49f1afe14644728e7c8a33127c07784a11d2a31a42918a870a3213342838da291cb03bc7d6815711ca39fc17682a3053a0a847438e8b1d0a3a0c74980e9038e34026bfc49f08c23a542508e7d02a61b4e00d916a8b370e646508445010637fc2a28e8701d2166c2b48e830542381422d8e91149635fc3694e0581de01a406d4e0181ce01ea6ffce990d0e3a1a6fcc0e908d937c634386811d2d328620183fb1b5e36a2340c681194137b6274843c9bab31ac7474dd380ca1acc6488419002610826d9c08924dd36be6348e8c9b5b15ac229928f25d60f846d2c01300e9363e3438e970e82362e1158da88e8303a414a84030df513962228e92840b159493386ef0e8208142da84e51d210816102865788923a4a0bac28900ca3244358922b23e607040e387951d02097474285ed02ea23ec63c85b306aa0d7a272c56501860a2474986871d1e01bc22b83a722c6195c74584e51f063a1493386ef0e8217b42d9842a8caf06d40d68e9509de39fa272ce930d0e3a3c1d3806f0106323c64686571cfe06ac0d78e7d1d2a12f427584e50f62054c0ab801b156214dc779465783fe13bc74a81b31cfa03bc2cb865704691fc6000800b0fe132c62b0845d00de161c2ba8e831d2e0a2404185f701b63a4c0778da9081a32c48988e909963022c2218cb0994332846d446878d82100407484450d0e1c4249dce87051a03a42018ca11d2e1c3c3a8869b249e24ea650c28d01d2100c37d8e83043e3a0401d8ca08d030a34074822504563a0c740856b0d023f726b9c4031d2533363af810502ae39fc0d78cc789663a521bccd950d690d461a8837918f1329e29184c299270b948ed8059026112d623b9138895712d4255863094e30b8c11b49fd93fa098c12f8ea293fb3a741308fa093f31304318495b93f636724a2c94512b627f408c89f892b7044c08a8a70928b258c4a2811b12b50cd623a8334989f40c47be4bdd97ba3e2c21b8e9297bb10e42198e90974f039c6668a4a95db037c8674acb80a604da3b6c433149616d43b6875b083d292e2198dd488d34c2c234458d8bde163251bc3e318aa285e00883de92e725545258119142d25a631685c90fc524de085817e9253)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x71c2208065020a39fc0438109016e10b4747845d08ae117c74a84fb1d223a640d784d90b6a1acc648841d083215941cd8e970b5e3132216ce9305223a0c1c181451d0a11041e68e8b00ca041473f8087016e03c42168e9908c2116c74a8e91035e08ec358923b23fe33e4644834505da0e2a216c1c70882041473f80b7003601d42b586ef1b664cbc0d785211d2a0e7422c8e90828b11041488e83020a39fc05b8145035e3a54230845d02423a647478e931b5215ac650868a828b11041488e8300ca041473f8087016e006c11d86b1252a1acc91d91ff251e10640a28e99085a115c7478e930ad63694290c0cf0f8a4a046d4442d820a39fc04380b708820a447418065047648ec3598419028a3a6494a928f019e03c400d802d1d22107412d834519f23a5422e8e8f1d2615ac43491691b5110767488e990882021c05b80650d66106435887950b6621341cd84d91d2a117464b8e8e87371104017801b08420e6c1e48e8c828b1104078802d08be118422d8e8f1d2a3a4426c8cf9073a05121e6c2911d0601940828e7f010e041c05b80f1005a0dec0d6841d0706161491d83cd0882117c230845b0d663a3c74a8e910832136467c839d068e15fc21043cd8b0a48ec20e8383020a39fc0d6837b05223a0c0438109020e02dc0168c8f191a10b42b0857d1d1e13047428577079a16cc2e58e951d22114426c8dd2898306b405b80f1005e071c1a38db324ce05e422586e709aa3a44954937b0b66091a1e6c5770b92172c318864f079a1482216c585247610741c181051cfe06b41bd82911d06042408380f1005e00b437084c1085a3a44386857722ee3a1426a8ea2885b00bc20e84c10b123a3c1c181051cfe021c05b81ad05223a0c032810702121b843598419073a17f40328c8f191a16cc21084d50a4218c42e4842c8a4312fc29044c1883a0e0c0828e7f010e02dc0d682911d060194017810702121b8435984190b0a48ec1bd80f1005a323c6468e950e7a3a4426c8cf9068e3a142bb85c90b6618c4210839d1d1e1304218473d9cfe10ac386c0650b66172c216c42d1d091b866478c8d0dc23a54228844d1d1e3a440ecc43103b227e2370c58909ca3a3a2c4c4bd0861161605b83830e1a239220ec383083915fe2d985771d09107674c81051cfe06b41488e8300ca021c05b857f0b0a4a54947841d093e12dc747856b1efe0f9a20ec41d0b0a00bc3e08e8f02ae0a44741856b020a39fc04380b7035a3e322c2c107020a1154229844f1d2a3a3c748919d0f6115fe2bf864f0ca2055a2bfc5611d32041473f81ad06f60a447418109020e02dc0168c8f191a18c429b85771d0a195c6d9457784b6417c12a429185220e0e7c58e92852315dc7478067020a39fc14883131d1606b40838109191e323418c863105da021c05b82071d323a4c22286b10e7e06b405b802d19160e0c74283450b924292103ce93040e37c22bbc29106263a2c0838109191e323418c8631029e00bc2c0843117663a6422e841d8cf63a52148c109020e00b46478c8d04320a4474783e18b0216243184291991a323c0848107005a08642438d7f1d3105be49d8e92828b10841a28dec816f0a140b786e11d3200b470380b70bde086205bc2cb05da1b8474c82911d1e05bc70380c1016e03c46478c8d1d0e0a1c1458e851d1617241898315060a18c473e8e89021a39fc668815d028a1cf48c1803b0d323a049a5821f1c590a46703841d05960a44745831307c239f401785870862120c0a4810e85230b2c0b78e07005e323c646829705223a6474285870b922924218441d9c0e00b445c83e082df05bc1f0c6e11d3105362bb814c82df381c14280f1005a05bc22f846108b63a4c7478e951d220f8410c82ed1942107473e84a119b215de8c28d9a883b00b4703828507c208646478c8d020a042418c83131d1633bc84443e182de117c747845b1d220e742308e951d26381c06280f1005e006c0108027191e32342b085771d2e10041f0874b244e10741a289eb19f2121c0868e7e883b05bc2b0845b1d22118474a845f1d1e381c14280f1005a096c74282911d160e2c79d82ed1a0e39f20b7c285005a05bc12d841c82df009c14280211c0e00bc00d8c8f191a27ac0b785fd090f15fc2c2416f805e0d14703828501e20424243810d090639f49bd8e7f1d2217f42b085871d1e05bc2908e949c5338a4243852083b3116c2e3842a83af42a46478c8d03ae076425550a980620fd2844c2911d09415e2b085870f8a3a3a822c4ab07e91abe04486ae98ab31541ef5021803e45a27eec77308cd3e2e0738cd09efb0fec0404e079c0e3a0a7aed0c904b536be48a8e9099a304846d44c518a061272525ce8f0ac20fda472c2af1d0d1b861468e86840b01bc04180db1f060a7c7428e831d0e02240e38cd101ca0814854459d81ce3ae22cdc4a11d2a156e23090bc8a33161c218c45f1765107674282871d0d0aa6221839b083d081e1128e870d0e3a5a0f3c5df0ab504860908e9703ce081c747821d0b363a02103c0ef02423a5c04181e7040e181c15091bc840f39f40f38daf1d1608847448e8705e23e2a0f3c1211d2e03bc74182a918d2081c7478f7d22d61b3c742801f006a3a0420e81c71f3a158493386e70dc210c40f342078a323a546348e8d05523a0c0908e97010603bc2b483fd0732) (ReplayFast.packedGroup 6 0x32840b78e9903963a541488461028e39fc0178d9b1d2213bc214416f9d0e02e4747810d1d06048411d8da882930a440868e8301723a3c0828e7d016e0e0c0a48e990ad6082c7458e871cc63a4a0a4c291021a3a0c0828e7d016e03c4151829d1d163a140d882f719e504360908da9021a0a8474c80b902de3a3a086c1cb1d2a051c73f810d0216041473e80b701e20084013802d191e32341c1829102f23a64243825b08c2086406d82ed25b606c47458149037a147a178c93b1d1d0a466688e9303963a5424f80b91d1e08862ad893b1d31081e22c91b48397051c73f822105220bb401682071d060a7c10c8c8d191e0434085848703950a461038e8304420a7c0828e7d036602e474784a1028e39fc086810b016e03c40168c8f191a3364362932f07064b6c044808b001a3a1474883e706b215846c882190b9a0c54318422187063a2c05c8e8f01e2041473e822119b249841038e830366128403180b725b6383c742829904b619ec74c4221840e3a0c0828e7d036602e474784a1016e0bb41788e871d123e84110821b062e36a4740803b00f61a741488eb9265e158491943178446088474b84051b51081e1038e8684b7051c73f802f005a02240458e8504b63a42103c20719a10bbe2e590a4840f3e840828e7d036602e474784a1028e39fc05b802f005a081c2b58e9905de02240458e851d220a7412dc45b0b96096c0be937a85df041473e80b70366106c74480b91d1e128407882ef25b5081e6a48f8507cd076624f859a83973a640bcc0b9040e3a3a0a3ce931d0e0e0c0828e7d0356021c05c8e8f00c602dc22292b48173041473e8063016e323c64681d90172051c74185871d3205e473f808703560e0c3589255247a3a1a0bcc10b021a0f820a3c1051cfa072c0bc40b999a205e417681051cfa00b405c815d0cae3a2474c88b9062d02e605c80c3088207642b081051cfa02dc078802f07e2127c0a3918318863a0c2c386571d31076601781d907e50c5e74182ef85ee0e447454291816e319474280891d7107660bc82ed020a39f401680d904323a0c0e5c2f705e6238c7454179820a39f405b80f1005e05e4220845d08ae3a547488e930366022c7c592db093e0fd40bc845d1d2a041473e844103663a4c7c580b708ae3a4404580630d661dcc35891ff019e006c2b091691b52072c74b857b04123a0a0e5c40d08d905e6749802f07e239547c5802f07e615841f88483093e041473e80b701e2323c64681b3088e4b6c0438e671cfe3a0c08583e082eb399474b4145828a01ea0b8c747028b0014101410985ee080a082c0b701e200bc6478c8d020a041c0848e7f010e05140b881751d320a8c14e82a11d0e3a2c7428e831f420d1c032829102f23a3c2c48e9503b23a4467c844d243905e60a281751d320a847418179053a3a140e380b71d0e09042b48e9705463a2c64482ef1d12041473f83471f4208a42868e8082f305140ba8e9905423a0c03281051cfe0a8c745829d1d0a0d1c0e38e871f4205c406c8087016e03c401786e725d64aa49139295048e05e422585b303950a460a281751d320a84741829d1d0a071c7438fa105463a2c06c81051cfe042408380b7191e32342b0857d1d1e1304376824082eb05d474341cb89aa4dec748417583963a3c0ba8e83028a03640178213096e2eca0e5c1cb1b5201840828e7f1f4205c404380b708a61ac492a86808397041473f814502ea3a0c14f8e8b05323a141a38fa10a1a087474041759f4205d474a845502e201940828e7f010e02dc94a928f0d6247fc0e58e8f0ad601d45d8801305da0f9c24f81568397051406c81ca82eb195c7d08171020a39fc04380b7028a036401781751d1e15ac5d882ed185d05c60a280d9019a041473f8109020e00bc0108027018606bc0d68e951d161a5c090829f1d3236a47438e8302e23a3c11dc7411d2505c66478c8d040a12f474b9181176505160828e7f005e051418b8e8f02e206bc74a8175897a0fc20b8c0270042051406d902f02e23a64743844901ba0f3474582911d06041473f808702ea0c5c747823b1d22158425b87b0862f05c474c80270042051406d82911d0602dc06e8121205e328437d8da8847705c474c844f004e00840a280db01ba0f3474582911d0601940828e7f010e041c05b80f1062e3a3c11d814f233a0e2c74a8345035e487467c423b862e3a3c0b88e99089e104c0138021028a036c06e83cd1d160a4474181051cfe042405b80f1005e2ecc2b0823b1c463a5218bc1711d320a44741856b083905c60138021028a036c06e83cd1d160a447418065020a39fc0438109020e02dc0178c8f191a10842d9842d1d2210c418b86e10c6217244b48e8505da053c0e38c890dce4bac954875b252a091c0b88418862f05146468c8f020a041c08483cd1d1610842168e91004e008406d80dd1cfe02dc078831707360e2c1a28e87055e1c249138cf91d2a12fc7144431991a323c082810702120f347458421085a3a442b0857d083a3a3a216c5c70b960e6c3184421828a0f347458109020e00bc6478c8d158215842be8e8f083a10ac748441d804e00840a280db01ba0a4474180b7089604848178ca10d1636a211dc065010e06bc5d8823b05da48ec1c5834519f110662d98537084210c41ce8e8e87370c5c3f1414585223a0c1c181451d0a)) (q (ReplayFast.packedGroup 6 0x1a4c0bc8175021a3a320bcd02f00e905d60038e7d036204846d4806100ea03743ac869305da033c06580c9016e323c6468e8724d23a24180830b01863a0401d8dff1d720526747840d02e9030e0e68d6481730bb40038e7d1d1606c403a80dd019e04846d4902f1d0e02e40618e8d0e923a3c201819b0002002c6428746818700f408684091d721a4c0059229040502e603a80071cfa07fc74581b101ba02dc24f86530faa082c1928e7f0ac218bc163817f23c6140405c84af111d02e60908da900ea40bc0038e7d01ba3a3c6cf8403033613bc0a440078172071c0cc80070d2648a490f8e8701863a0c14480b9093e02dc2598e9508a20f7c0098179040506660908d731b51001e05b875f1d0e030c74180b9093e0bb46638289024236a403a8451205e32841c18171000e332c37740c39d0e02e424f807501ba04846d48061016e1d7c1898e8b0516030c74781990d264cc474a8451047e40bc6508d2700020e0a0ccc0c31d1e04846d48e87016e1d7c1898e8b051602e424f807501ba018490f81991d2e10149988e9508a208fc6984199824236a405b875f06263a2c14583110172194c03a80dd00c2323c646821f1d024cc474a8451047e3f3c85b8e851d2219ec5818e98818712dc05cc0b702a501d605b80751d1e066405c845d1d2a06cc73e81d702a502e603a8e8f024236a474380b91d0606641048e7d03623a2c06181ab1cfe023c03781b31d2a1a5c74c82051d2e3e0c74282891f4208ec349869b24524954701936d1d1208a4740420983ae3a4c03a8e8f1d0e02e47418289024236a405b815505da08ec34992290406082400285610f6209f474883171d1908ee0eb8e9300ea3a3c0908da9021a1d2474641d7833201d474781d71cfa06cc72a41d780ea071e25b8e8e83333a4c06180751d1e3a1c05c8e83051204846d48fa103323a3401e84091d721fc404585611b5d066603a8e8f073e0664742809100ea3a3c03781c71f06036c1f88e8b053a3a720e3c1211b5201847438fa101723a0c14480751d1e115c748845d1d2a42dc95941999d26030c03a8e8f1d0e02e47418289024236a47d08061011236cc94a856125c20434746839f1f3a44ec74c410d807a102470040c381863a542238e928187195c74c80c300ea3a3c7438fa1095e32c483040759d260f4474380b91d060a240908da91f421d0403a8403088a3a6434585691d2e04347428091053a036c0358e7d03321f940cdc0610eb24a5475c8d270d264bac002934b0286080a0ccc1b103323a2a086c0b91d0604846d48e87051211147d084030d1615a474b87411d320f4403a80b7021a3a2c15181c7033239f42f4808f1cfe06bc9988e9483330a8c05b8c8f191a06ac0d98e7f1d2a023c06d85ff033219cc0cd84e70301071e05c8e83038e022422281211b52100c74382891f42018405b8759252a349c34992eb093e4d2c101814303ad043605c8e83038e022422281211b52100c74382891f42018405b810d252a349c975849f04060bdc0ebc1531cf9043622281211b52100c74380b91d060a2405b81b11cfa043410186ef24521a4c3a3800702a6127c665410d836239f41768ccc817304846d4810d05423a6474982f11d26043414c8e85050a036474381211b5202e47328e8d007a10240eb40b9821a3a1c74982991d0a3e840908da91d2e103411d82131d02245405c423b807601ec34d92551c6502e60e68e87024236a408682991d0a0a8474c80d901a201b405b8e910b6a02e469c8e8d00ba00cc1cf83a51d1e175c202856304262fb20ebcfa1024236a410f807b1d021a6c12f9256821b3a4c0368e871f4204846d48061021a3a5c041840d01b611040eb8fb71d1e1a1c74c825b08c2116c10c8e951d220bb411f808b029a39f41898b9b1d150536250814d1b36000c997869d0705075e0908da91d2e3a1c7d080b703ae3a3c2c3845d08ae0fbc74c8e951d2208541078155079a08ea0ebc561024236a47438fa10d0e3a6422d85f91d2221a43a89255224e0ac4742825d0f2d04360868e8f1d0e087c74081211b5200ec1c1869b24aa3e847198e8500da04846d48e051bf9043674381211b5202dc2bd81cb1d2a111c0868e9903ae0a3410c822305da08fc74489151d22022c9348290821b15ec22f810c879b06cc73e439b807a0c5a1c1c4031c010c5e2048ba685233cb473e41458d9a3802086c06f01b600ac1f940759d1e3a0c0868e8103860a4474c807525d61c2c360410d8512019c7c58441016e363c74c845b08c23a4474a808b073a32840868f870d621d6494a856923fe1a4c9478e9707be34ac17681451b15043605b81b31cfa04840868da91b361d4499791ff0d3a05e40a242919a020f9212dce9908c23a540338f8b088207340ea8e811d0a0a1c357823f199d08ee206823a847f06cc0da8e5284770184045828d088208fc75c9031006a0e7c8be41cb99ea072c2578e8d0f6200f45d38e908397103474b857b125505e6176875e82df14c42ae414981163a420a3c39f0fc1043605b8c06820b177414140b980da1a6c92a808301b60a8474386811d3102de05c8e8f09ca008401381cb1d2a05240b78e9908c2036c817814902de3a6412d83830522043474180b91d1e041473e8063016e04846508da91d0e349c0a38751265e47fc34e8171027e4d2a0a3c0b91d1e) (q (ReplayFast.packedGroup 6 0x16bc1a0468d8a062b4a345c4590a391a1e1658aac8d031764523446588821ce2229c45308c919fe00d8cc08caf18e455d460d8cba18322f9c2c910f905062d981408bb70e7c1d4849c87ab0f5459f45cd8b9e175422f8d6a8b3f03b46a2459b81da4a1a2c5c05923b116260d590508b0b0a742e58d5a8aff1884689457da41244222bbc5e119f90af615e8b388abb19248a7821b2499156e15d84148a1b143473d4421842a3d5215ec98508422d1c0dd855b0cda132c50c8b471646045415e84c908e22caa2adcb470c660d9c32f85250ce510860dd8b4715f2132c50c8b47162a2c1c5918115077212443ba91bf084213245954421943211c415e84fd08422cc215ecb15160e0ee415e8a19168e18cc2a3884114f5151e2f0918c8a4318dc42142bd9432197c32e82bd15f205b4598450da1c21dea276c5290b3215b21aec42d18ca0d72274c11b0921139e08d818c89cb152487a84ba898342d4785826121bd12fe2d69128879b126c1e643af875e27f475044bd82860a6225dc2b705b510c6117842d853e0862210c50b186105be2ed816e83932e840e4441d838e15048d5801d025d106629486430c21075622c81d487cb397c21a8e5c87a322847f043cd80b63c941e543af812a27f47cf82651f650e9667d83f086932bf41df8afe866725cc19981150236260a199c9d302262c82192c0ed015d0c5e1ff8316863f0e0c222914480ab016402a81a8862f13b46cd431182063c7a185c5bb21ca0d22180c6ad15820d7217bc3710bc24452178c0ff03010ac602980aa8533044c19481631622435a148c5ab221509f667d83f484d738dc86c840921a5096e135854884830ebc217423f8bc2360a11dc47708f62ff2110c5d921862f0c8b190fa8417196c33f42098bde35e203ec5f300f908161df854684070dbc44e80591db907a629c83ed0b15076602781fc83af0ccc1ca41d587424dea0e5c5e10c11071e017801f025d06d6049806d0542425a0ccc09308b2036a0bcc1791e7a3f4c0af8dee82f305e46eb815d1ed505e60ad81591c9505d6310862f063d052e31a91f0829308f45b8412186e60d9c0bf410d810a0a1c13091f2820b1764426903d0b9d030e1478db281730adc0f19137047a220c0c582da816f18e4610407783fe0be203ac23d21f901ce1d981e8806b177412785d4801f18b430f831c8017178c0fa8fd88013111c0da8758800f0a8c06d400586de3b72001c0570ffd00060008e8705163a2c1438e85051a3a641448e83018a03040038e7d024236a40018e8f000a1a4c0ec814a800b01d481781211b523a1c0018e8f080600041448e83000e39f406e934b1bfe057470b400380020a2c74582871d0a0a3474c82891d06031406080071cfa01d406e80cf019204846d480b7191e32342c38c73060a0c3418a8e89159e057424f868d02961a4a000c07500021394747902f1c16111c72a40018012001c73e81211b520014001800b0d364954349921f000e39f40d98e95035639fc00480011d063a1c05b800f061a0c5401a8e8f00e63a0403b8e8503aa0d6484388fb1b220d44082407780ea0374719407380ea40bc06580c9024236a405b8c8f191a030c746840907320f7c24f8220806b01d481780071cfa06cc74a81ab1cfe04846d48c8f191a072c25d83e0801f01d4817800300161a6c3d780071cfa06ac73f800900023a0c74380dd019a04846d480b7001e3a147178e8105c6087c2b08e97081a167a007c1b7210d000e00480011d06003c74380071cfa01d406e81211b5201849218035000600f401d8ca91d1a3a041768148801f02dc6478c8d0112022c0438e851d2239fc0ea835911f636448f185dd09d235da000c009024236a40038e7d000200160ae88e2800301d406e8e8726ca01d406e81211b5201dc00580010009002e03a80071cfa40bc0d98e9501ba04846d48c4526963a346508cf51d1d001674380071cfa01d406e80cf024236a40308759252a490c4f4869325d6001424f934b04820f6c52540099d0e01d406e81211b5201840038e7d1d1606c4004929525d649843ac8693019e0434746800b1d060bdc91f8bb102e204240bc856100e6003c1c189051d1e127c13e400b8172001c73e8e8b036204846d4806100ea037400487590d260434746800b006a00ec7408149839a01d406680cb019204846d480b70432158401987ff073e3a4410f8e8f0fb63a5a005c0071cfa3a2c0d881211b52018403a80dd00121d64349810d1d1a490c0ae8e89205e086c0a48e8080133a2c0038e7d00ea032c0908da9016e0224045800900163a1474881751d02073c7678e8d021a1a4c922922902123a0c10d8e8902ba33da086c075024236a4086902e82eb022c7488009000e39f4745807502ea3a0c17b88df0dd648a48c18693120a37fc24f8dd482eb01d405c902f024236a40448e850002001c73e80dd18ca05d40ae8e89044633ac74b4175824236a4006807501ba4d24349869b243e495482b86c11d3102e6745807501723a0c0ba81991d1a40bc05b80891d0a07540458e9100ea032c7678e81010e39fc004800105da001c73e80cf02921a4c9228905093e1d247478cd91d2a066e2918206829304846d4807501ba033c03d8dff029106667438075205e01d406e9365024204346d44175800e39f40d8807501ba04846d480610eb2) (ReplayFast.packedGroup 6 0x11cc16c87bc956347a40df4aa18a4620ea54fc36f2269216e0f08d5510b6104c39e45fb9e6e44fa1bac33d06e917e62fc85fb01b5291e2fc8f9b08ae34da3aac7551a6d28fe11e8a3e90070b5441587190b2e1edc4018d3c948718dc6af4a3f882e11d40b68f2909c500862bb86370a0e0db401049fb82da2a7a3d9c79b0f662cf24fcc4770f9927ae0ae815b1bb5256e8868f09223a44647eb80d5220524fe1e8806b02ba24be4978939927210d42198efe927343fc21c8f0280d701ac9318433087236f2497cf05222210dc880491ba3c606a2478c49d11b711dc26848d19eea1cc2435c86b0641233e4678b08847718ac11d48cf83c62aa2465c81d19c1232689589b28d6f06f406d4017802e1ada460c017148d162e00b858a83d7005c0f545cd802e17320e4c0170391066600b81988623005c18847cd802e1f3203ec01700f9229e00b8eb48007005c0014891802e3592003c017000d223e00b895a9113005c5584533802e14ca3b4c0170ed1094600b8250910b005c7934873802e2f8a3ffc0170ffd1a3600b868c8247005c0914821802e2082438c017147d21ae00b89fa8a37005c28d4869802e27aa428c01711a1211e00b8f82907b005c6a34697802e1a5a06dc01701b500ce00b80329063005c8a845c58a0a0db42e2820b04d9207608d811512e920561df89a88eab31ac2ca464397922f6c5f78a3b0c8614a43aa48138c720ddc105480f9a0a13da404cfbb17cd200e2f285b88ffb104c35647f9917e045444247db82320ca43ed47eb8fd621ea3f9c05719051fae4fc87a48caf02c441e80530939159e5e8816517d513c6209888689c318c421fc01717410f968aa8bd0866f005c21f42178cde246a06ac4a111c5032e00b8127148501be10b84e080db2a840a9406b87ca36e2034c3ff2119017e14a8566804b37346fd8db71c8a39240c38e4c8043082c0114017901e017c010801705da13c402f832701aa032c03687fd06de0e540dd88310cea0e2c478884710d6169c2d68b75013624e449781110a7e2c440c94021864e01ba00bc05f064e005c03788a6802f13c402f832700da01ac18d8385066e005c40e87f30ff21324885829109960adc40485a51026200c31f847110d2205200bc337179e13c402f81bb064e01ac036857f00d200940108017025e14940bc83c923de12743f5433780d6017c193806d06360e14467857f09e2214401080170c720dbc19b8d350cae00144608939111e04c44788499016e48bc105886b125e24fc2cc83bb0bce08f413a483180da01a457c450d877a14a428647fd90e62222278c05f064e236c037c0cb00da16c433a405f89e2461c3fe8b151192017c46583430042005c03783371122050c2668831037604c2418c05f00d63ccc0dd8115106101be464805f1196032c037806b0042005c09a8871101e04640dd8a8715a52c56265880e96231e6436b4b0789fe368a581c4d50851223e1bb8851099e134409590ef24461482289c513111d2be60f8822e95a73ccc7b384a11ed92b3e095837721de2aee31782e6816f178405b4a7780b629da556c79b0f4a4b4c382871d017129ee23c8c6e949718c41ad904c8e1b1c3473b92392281292614d87508763104c1d8470d98ea1c347364a47811e036a51bc4492275286650c8f0501d23bd250cc0e101c643624fcc70504cd261604d800089d3112422a844f22910df6274811b06f9003651b800d18a913ae042808b1d790eb62758459075925ce52c850b14a925a6044808501163bb2226c9691fd211347f6496988a2112c7f948a19f663f2c2da8fc687a322841e88eab08723fc249dc4450892110c89e492b889211b2487d0590831242e01a845b1a05241624d813291fb23f4721815b1b9d23f60ac815d1ec523de79a8fcd02be379a472c36b049e1bda471c6e71a82342235bc0911b890d5e1ab89368b6f2f145fb83bd181d159e06f86fa8aa7035c357451580d2013447b40998132000208eca91223e29f2085c4fd0a2a13da04ec36f013903d601f80e104c203d40c58566813b0b9c16291db0ebe02741b782eb03e216da04ec09d06de0baa04ec1f121b22dd404e81cf18f20dbc1ca409d9e0a3dac2a98b7505a242bc04e818b204605fc0858d96813b09840708f6b007e3f4c079809d0d461adc08e872d02f116de853855391c606247b582d11c9600e44728fd302f203cc08e85b70d32154c86c48e586ee0b9c162890b0ebd238e1bb872d05d50dd61ba81f105d5237e044828725291d5608d8471077e2c72207d1a30eaa103a43ec53f0a52481229fc5990a5242420efc53f03bd21a62948b5a909b169c88348438032414a420c45b0851205e013812e826f00bc00f8136821f18b4315814f021d139e61291b309cd1fc602e8cae8fcb49546d347e3810e1364226851083d707ac0f980328fb745748ea47d58faa452c08a811316491f564eb89590236261a13ccd9104f11f167ef849c8f8307d46ec437d86fa0b6a3d7c4b31a4a205a3a8c6230c3618a43178f5c8e7b05fc27c473985123d3a084c29302111c36200890e8ddf18dc47e42a781c20a9a376c4491d7d1bae225921a8dcf11147be41e98c9e07a2355d2250d5515460e985508dc3037c81446cd806e42fa359c64f1df51ac62f0913e8d5f13fc6bd42f1832a0bc2356c5d9218516be0428ffa8683)))) (q (q (ReplayFast.packedGroup 6 0x3843f24c9393be142c4f34c919eee37aa456c4d1049216c44564399a12a423c84f909b214641941cc80e70ed91ff63fe88548c8721c43214abb95761272647c503231932367108409211d175e4108c79000e175a642c26111c5035606a8e128e833d9c7af87411ee1320e0ae815f1e5d31d601e8ea6957b177489f49f193e215942b4910e93e341ec2b1908493cb3eec0b548cda0f6100c83f43539cc20d4c73547938f262db242ac36f119a215419e88d9a58e0baa466c72d10ab2154267833f113222b688585d290ab16c426742c39a1e0b0c0b54833a086100c82345b7a016402480890050eda403226ec8d9118e22b442a883309ba2332195c4091e090a5666e832b0e521a642a78ee908123bba147c28f052a38d22b5ce391c7e38ec7208db5087215ac2db40d59c3236c47108e1f1c36377c708826101a927767ab9073201e3b8407a90648527039465a4271851e0a5414990b880d301a413849d593ba142c4f249c793aa27c44f28abd138d15e62bc83a487d703340df431d87d6036a07ec36f057e194418e82bf0ca203f2350ce79214240cc7fc8d1b0d41213e427887a8b6b39042da8e2480d301a42048403211501a6034909298e73b7c2048ed898ab00e401b8000988b36e46df83fb1b751fde82d87f720dd243671c83fb1c751c364868e1c8b87170c386443182ba1ed4162c40907fe3faa0b5c4310729040e0b5836f0c7202a409882c5020646ac31886ab07290cc619386e30d321ca41988bed02f1310e61a8c4302b637841538de297db057c0ae90148dc70c9c68d8bed0dc6057480a8178988737241538dca986b36ac0ad8000986330c4204840d1e3530c6795840b1e2d30be0ce8ab9054e36fa610ce791ce216d47184bed9a36153c37180008a7730e42858c48825b1b3c8b4812d05d51016202853a8afb15f45f692351c95303e88d91110b6a42ba29dce4f2232100c88645398c5a14e429d86438c860b9a603c3db047a42aa5fec115142b0ef450a88b097ef08f455f4beda3ea0fec722451f8a3e0dd606c838a85f73ec488b427985ca0b9c02c916682d70dbc1ba82fb03e209e40b54be788f207bc1d084f88467178410a85a704660a0a134c1e104d1182e305848e85030244046828097c70dc488a48ef8cba45c20f7c47903de20ea2f1c23921f901ce039837682472b3c47783c3024507d600581f50bc62f12465c399063d207640e88cb1415122e2d6848a978b09ec1418c651e6d24ae074892a842f199410b406f8a7601ba524c32921e51f062f187c089d7021c275435586aa29225d9c1a3093204ca19dc33b07290536201814c8edb110c3b6410d81c204325b2c2bf192528e61b488848abb168c2ae431f88060c7a18bc03d062d05c614481708df7480c81b4251852a1bea093ca3904a1048e091812682ab3cc40aa82c51b2d1ff617d87fc90331784290427980a6013413c822e8ffb0dd419e81f106ee04b43fe86bb04f11ff661a81f1045e4a648b48819019a1d423d5c7ab085604e43fe4b25877a0eec4dd49f9a5320a0a4e7c3950b4e2c923c9c3bd16c901ce0398ace86ef0ddc4e7455b86d20b045ba812513f10756051919703aa130a28dc6430a360baa23ec3810ab511ee293862d0f26152219bc33d06de18bc23e847b066d2ec60fa82368043197c0104ba7814a08fa5d0c3710bc227ea538ca7104692e6e0898c0a8ba708dc11a82e305420a7c2e94b5b86ae04e41734b478bbe18d48d440cb824e07dc0f680ca824f0ddc65e82eb024e21c2065c377019621c41734b3f8c16152a4fdc9fb04f52ce608d9120949b03b413f49f98c6e27e2119d2990465170e2e18cb31cb6101c7344405949a392c2029108966304cc0004b2b89fa1cf2592c38b164703341098674963b20842fa8606962b08741138320801f003c0364af994a6035a4fdca9b04fd27062cb81ca8b8b197c2e248f5a3562702467c4fd0ce5216e1b38788900711dc26147fd907611643d545d3924a180a0eec1dd0ba51f36583901310751f1e66d83948f5711e427f80ff8e7a03fc27c40fd81fa0c823ccc0cf0a390c1e026849c81fb0afc183815301fa0b9a321c12d0c851cc6118872d0279186623c86188d0f27ec3de4643824a00ca30cc6370cba28046724617870a0ce43e346138d0e2b42240c471023623d220cc4810f990f961608367232a0cf40fb87cb16ea03fc09842fb85820cf461a41ff96c62b4c5f28a3b173e0aec1c0864117d607fc1f28bdf05ee13144dc8aa917b6050c20c8b0906520bec56b4419973e07fc51d83e517be0bdc55484790cba140c31b836f1b32082c80c8bf1047a43f439987010f6e216c13443e585760e040b684c517b6142c23a91c683ff28ec15d838117a21eac5ef873116120f940ff8aa9119e0b6c38992d3260633c40b48239047a23545f88bc30c8507fe3988b0903fe0be619489b883ff1eac5ef84fd06e219742f086730c2e184c30c873116120aec1c086411e461c4c38e87dd0e3e4b4c17c930319e207fc0b4823911aa13d427c89a517b6142420981e108e2106433e880317de17943aa8bf08e631eac5ef84fd0cba0aec1c0863906de02dc1058bc915522fc411e852b21fa0c2c39885e50f3239d410247ab857619040b6847326061cc439a87ab0f1e14a429587fd1a992b4e0dd8be48ffb2fbc3fe8bf085b3) (ReplayFast.packedGroup 6 0x5c61b7862905ce0b940f893010d562a7a0b0c63902c2016416f81ed083215cc2c0823482c308dc2bd822e824b0dbc16140c588721e4a002c015230e001205bcb43074e02dc8c486fa816f3e5c5e18914801b15f403482c5033900161b7833d072a005424f863907d6462c0df883d019203742698477001a0bb444e800504060afc3298385116645ec088849b1a16049424c85390a6610fc77982410a820eac05b85fd018a47ec28e84eb072e165c10f8d9f02760584030819d02e20e642db81af04a20a4c22a8a371dc50a4e83a906f20b61db48354251a11a426418b909282e30a4c1288289055e1c2c97092eb02e1094612890e3073643a2128c251063e00dc77e429385260a2415787d70e1643446d690c4852743c4873831721d50676034819d0806102485d87d721c506760ce87d7157105860358c1308f61e8c3488161139100361b7833d072a0fac006864316ea0e2a147c4031fa1061e6e18de30fa636ac6ee8ca51bc100361b7833d07d60e54006838a81eb1ca483e409d98aa0b4404e82f302ba0a5204ec09d04d6419c144880d0525035603083d101aa03d41cd84431f723a9c7ca8fc31fca06bc08640f582f210c44b040d59fe210247f04025804a027202fc6991c3e371c6fb8e1d1b62061c70c400d86de0cf4377801509a606fc06e80c923160fac41e863905a20d141608b7518da016409284990ab602dc10585fd05c61f2c6ad82f103da146c371800d122e1a84034828f0afa0bcc07a400d872e127c258832d16c6035419f805f06a6115444a8ed71db640747718f210366057400644558d9a1a6c92a82af054e409a1a9c28905e60abc38592e10e8e1b3401e8efe80bf017c76a906d20e200dc18f405f85e6437c86a805f1de90cfe19f83531f5e3e947d58fa9190a3a7a1a9c289055e1c2c97087470d9a31d219fcfc31f923f1401e831e81ab03542c9833f055e1c2c384928f25520d4c1798db70e72389a1a9cde91bd61b9c6f7433f9bc60bcc71b432d80d20a3c2be82f3065a31142c98353010a0cfc22a8da70e1e2432377c76b18221d7a371c4af1f2e1aba321c49b186d12ae2b984aa825b04b46f944538bfa181220ccb8b083200ca218cead1f7e09847e4433f88a2111c734433797ba313c7bd41e58cb614dc3774155805e0f2a062c20b13d9005619b801502aa079419f85b101890cde00a8155067e2b3c0f2c1bb0999055600a81bb09a1005619e8014825b3fdc2048fe6802b21541b7801501de04b200ac85506de005432d85d90a4218242d884d0818b0dbc32c862309360b9a00ac015018a08ba07ec42301b503d65b9893f132d031600a836f18da22741ca80a9853e0e2a00aca9f03ee1ff41b788ad037a02a4355885501fa0da419b8487046a14842ff85b102aa07b432180c5073e2bdc1d0802f0fca07e4168849b0a462dd43e6846303fe05fc06d82850e8203d404e8a1903ca005419884531c9a37ec7238de5086212843f1445398aa1cac201829313aa43b2198c8cd1c2907960f28453192503d6371801501ea112c22184e9228503d638682f3066237bc6e18ddd1bc636ac6f0871101e91c3657b87250e2227544ee46e38e1a0bcc45086e30fa51c3638687f70dc7346c9b286e28e83265c0bc893b0e222e54229c82f0e5638dc7238e511c92114c713472b88061d040ac8fd08e232bdc4b48bed188630d4383871101c61dcc3ac846b086210d47394487953e07b41b78639085a273c1608486818b22b442a836f153e07dc3fe81bd01521aac29080fd06d207b4321833703f2140c31c8abb05be132c2918487046a17fc2d380c503fe195451c863119f63e0423140c58c7203f40f68a9f10aa1ff41b4833703ee0dbc45681bd01521aac2818abb05be121c11a85a7099607e40628f810caa18c2062c63901fa07b454f88550ffa0da419b81f706de22b40de80a90d56140c55d82df090e08d42d384cb0caa0312394d07920fe1b2e1cd8e148a9f153c365815d05e625644e48971013631ca365c3d1148a2e8c55b8c05047a05b47c840c586de2154456850315760b7c3fe80fd06d20cdc29186af05e21f2c31c81ed153e07dc0de80a90d56121c11a85a70a4217fc2cb84cb0c861f940fc815503c20b4467d80690afa0a3c17980c4890f087c21684870c0d0b16179828f8f6a0b1464840fd90aa001424d81f9115a1ff4002930110aa049426581bd01fa054c14782350c0e41840da85c30d431a845e4428f915a21541b78a9f0ffa001498086ab0a42148c1c28b5b107604940a981ed0fca03f426582ed03c20b442cb85ff043e0a3c5e486a108261b2c5f847259f5e403483190711dbe06ac08646cb97de2fac2f3884e8d4324fc4dc428f8b5e031463592fb15ee15f40348441065a31141a9828f08aa038c21887590d961c1c21c82af1c7110c60d781b31bb90cb62188294818b0cb422080c509d20fdc41c893b0d411a66646909e8a9f3084035870d051e153c07482af0b6b38ac235454f8b6a38f2196c32d13ee24fc60b432d865a303c49c81e51802142c602432d865a1c9439587270e5248a43b9870b0d32153c610806b182611ac5d18ab701d21faa2a7cd1b0a9e0a54644893f02ba11ac7df454f98e61fdc2a782a702ba3e9207ec21501f90da61b487ee8fcb095412c80cd01b228e222acc451cf238fc6178def08aa)) (q (ReplayFast.packedGroup 6 0xc34489842e821f1794936845f109e367c2cb91c0801b06dc1b983950712036c28382f71a523e5c006406f800a0f942d384230a7217d403781d880bf09fc14181cf0659005642d801503de196c31b8005064e0bb4268849f0ca611dc0ef805f071213a42ec814f06e221dc3e7918b107a03bc5d3860522262af408785c905de44bc1fc8c77092e30341e8833700d64684923832e829f0e242ec800500d22cec5308c0d15aa07743cc8d9f01ba194c32d85b305da0c3c189814f07f20b94293807f1e3a165c12341dd8bb2036c03e8e9b03b9017e19381ef0b66001417684e90bb23d0c0df80dd04b5005619381ef06be13fc2d9863700be0e24268801501b6082c06e800505da19bc1b8825b8c12165c59d8a61181a2b54123852918ad091e04d81e30a92096c3d287050e3a406c14386f50e161c2439392a9065e044c16d84bb0572091a02fc32703de13448998327037e03bc27f801507d620f400285b305da017c3d7834b063636745008937157a1f6459d8a61181a2b540f1864d075e026c0ae8ec11d863ac45a68ec686bf11e432d86370ca2085430b85370be6017c2188a01045e18dc21241298a0e04a453b90ee83df18dc28383730415003632980050c320dcc8cf863708460e540db838901b6003428b81ef06be342c2a08ce3160d077e32d82c9041a45ec86481de8acf18ac31786128ab70ef458541038b32040a22ac1e308a9153e554859915b914e62d3813c8837039c2f5841a89d3194410a84e88a670c34117451b976a2ccc5fc8c4c89d70af45a28a5b09d514562ec8513862e181227cc05903f913ae2f3827489d3169c2c644318cb610c2087c653106218dc6bb830d222a22cc17292131766043a1a9c0a706a50b1630b8b2f05890c7618e81ea858b0854328842110ea054a063c5dd018e17e416244e1843e36444d2448f805a0b241068ad0890f4c743664485890a3e4c0d99024890b06ac0d78fd4890703a40728e4a88ff3d0c1b1c2290395000e6718fdf000500d61608363006a00bc0c0447b8fd20f3c7a185f1037a001a22acaad10f5114e6718a62866b142c19a443f877e123a218c5371111109e2ec884c82c32c940b044258a2a014458344238b4e427220cc1c707ea10bc23143e58b4e072a006c02b0019017e23c805e87ab13fc5f341ef89fe07ba10bc671042d0ec60028ce487574bfc525414d836605321cdc1bd150d00d601a890b08510e667a1918b01da211a075c479062203ac1a043778c6e0dda1c1c5230d5d0dde32d85dd191d0dbe87a921086d302bc3038a9914050d7e306847f061e130a190c65309fa1ebc19043538a0e006c094891a86970dfc3d7888e86830c44583433f883200cc31783ed09850cf61f5918b08a50cb61c28b2e864313f4289431f86e623ba18bc1bd00f90c460e387aa85e3297c44342eb897202ba173c1b307a90b9632d84e085c730e46248c5d100e304a152c3a305490b7e4f3841713910b1629b875485871ecc43d42bf98de0d7a152d17b19fd0a8e0b689e6852b2b2404d8c0085271a44391427982da1fe207fc0ff14a604e427a410387b6040a075c0eb1fbe2caa07ac0f50acd056e0ad8c5c84a311dc3e24241957e2fec04d8a4e840b152c81c852918bd080e00e821883f3338c1d18540807700ec1c141f781323d220f8c2a50bd107b6451815317e906765f88bc9082e2f7a0c3c3bf1e1e0812035c33700d605641e84171875e0564326409da0c21802034c915013a00c40344161935620544d9415b977208f456d40eb81d63dcc3e6412b88e630aa092c8fd11ed048e0bd8501090a109c27c41038a5215b43d3854881fb30ac5fb8ba480d314f403440f581ea309c1dc83bd182503d61dd83bd17f5035627f805f0e7a108c47340cb8c56228c41840c58cba233a05bc4cd1212134a04ec3f31f3a245406c81dc80e7169c5e185370d5a17bc2c740698bb21a042e7405f805e13fc213873c804b40e42dc83b3076100562128d28801b03f44394005867a0014396800506de2362002c0050376003400a865322fe0034002833d1df2134a006c005037622040128005067a0dbc06581f100620ddc0064025804a0d04002833d004a048c269402586d2001419e836f072a06dc02f8375000e181c19e8015000a017c8c3802480bf2dd401181a3102500962cb836f067a00141ca837b004a134c1b78507159e2a240b48c5300e61e6c9698b8d06962eda012c0050256134a006c9e509a50016002833d02e10016002833d002a0dbc006889d0ca60afc2628b6504f200bc2418321194e087c10a8ab4801b0dbc19e80050dde06f44408015024a2a6c0fc81f103da07dc01282e70622121c0b0800d098a0f942ec807d0c0900361b78005067a1bbc00a839509920e2c1ba8c7903fe0a8c30285d90c86001419e81bd002a0b442628131020600bc8c4800d00d23114543856b01c20cb2012c015067a001409281f703da07c40fc836f037a18e454d81e10dde22041ca84c90c5e188c31682c105be0d5c4388487194e1bec1c5837503fe131446a839f0cea02dc15185970bae2a1c02f802501ea027406a405f80be265c4e3854f09d23b347fe82f30d31017e0bc819d030e017c61a82f302b603146e8419d81aa027464141618c9e0582092c8811a1e188c317836f05d604943b5816182c2329a002c33d000a) (q (ReplayFast.packedGroup 6 0x2bba148c971047a269a13ec25b059a1f9a12dc44308661b7a123d245243e12842288a170305055600d815484630fdc1fa80cf2041053e0a783f4842b37ec8118403203d08467808db708063c120f9c06100ce391a0bacf8f009a071c435414d85f63932087cb770461031e0078291099e003c2d680c70bbe336c29040fd8cda1822063c29109a1030e3b98df8815b45344b8406b8c42159a007c06b042a0cdc4968339037a043c19c800f00d619442478215066e06f44968561045e02b406382c503e609741c480db088206ec1c2800d05da133c2928523237620c413b8a1901d6484c2d780fd1a461214165831d10a22bdc06190b1215e42ac71390ad029a3ed2061c0c3208241a207eccad02a63f7c34640ad867206f433a81fd2076006c02c80fc80d70cdc4968339037a01ac056810fa58e45a4028801b01fb054c2bf8c51099d02b619b800f071206f406d892d067201ac33a838f070a08bc0dd84cf0a4a148c8dd85210416151c2ff80eb08a602b42bf8419093902b633f815280d7003c19b81bd125a01ac94c872d258e45a40288225003e0fd41c28f3b03760ce400684cf0a462c1c08786b115321f641a5815b0a9e03f404c81e30159043e86e90491e1209944ad406b801e0e1479d8315061a08341c78337037a06ec1c4892d0672003426785250a4646ec13e820b0a8e0c9407591fb1432484c0878237080a181c22981fd0d1e01645e4806b1371003e49684cf0c6e0cdc0de83390a4605d41088651042a003c2104175a58e45a4634801b02e9084619b85030c6e0ce47a181bb037a24b40068395124a0d9c28a8cdb0c0a091c35c906124260bac50c810f063632b412d410f86720034108821f01b611041a5810f067640fc86d8ef504c632aa087c319021d0cee57b848506750d2e8588b7119550cee7e7810d1d890cde49684d0860f13f42794165a2d203e4183400d800a003209cc371025329344fd40958ca604a2006cbcf125a04e419b800d1682178419383710376072c7a1885b13e606f4532837b1772044c04a8164866f0cdc09c85ad03950cde496833685e321641dc82f082eb054c0ba8c5084f324843d883f5075213ca09ccbcf001a0cec09c84c9037629945a084c5184e046c56d885b1826026c13c84230266429c0004279899200345dc8c2714ca0c844f98279189104e65e7885b125a0034193833b0376299461c8adb16822fac1a58c5b0272309c238811b091a1dec3ba87650f0247e428484a3189213f44078c1301ea13c209cc92d001a2fac61c83270696316c1ed885b17720cec0dd8a6515b62d044f98113064a304c04d8001038e04e41fa8ebb02da2a846244353a5f2429c11b434b842a169c32884230a7219d4247807f03f90cee4968bcf066f0034629432f8b461962196c1fd14c62742177d0010a990ae6534811b18550a1e614811b14cd09fe55f811b140d08ee000809904ca3d620a7c1c70bb501be0468019012200a4170886f03fa07da006c005001a24b4047904f118a207c03789430fd214ac44680830a860b8443784e508aa044408c884b12020dcc46e406f80de040e1b8836480df0014446881f0106032400c80290a860b8443781fd1146149c272916902be2292006c005064e0034496885b037601bc3ea810306e23d0c0e585e106ee06f40b24103864e00340dd892d000a01bc3ea84c50a2a03f41698205015b02b4496814f0476044c5338a3b14aa29a43ce85e7020508ee4fa89b90b3208ea12dc31b12fa1f140a9423b93ee11544ac4205940e044c4b8406f864e00340dd885b00de0dc47a181cb0bc206f423d816589c2017c54d85fa80df0c9c006806f0a2a03f6002892d14fa216c584814f168a166458b83bb09d501be193800d0376216c496806f153a28bc0f18515177a02b45d288f9077a2e7a056c85b125a13145d6892d10b618fc5cf814f13b6040c5dd406f864e003442d892d0a8608ec056837b0712096c14384bb0e321c4c3d092d319e203f40b2806f0d6d05960b2820484b70dec15b885b125a096c25d87190e261e8496986b5029e06ec002854304fe03ac0b6851b1599096e0dd84c5125a216c002854303c2108c075825a815b24b40de80ad050e12ec38c87a1057208542d386748573150c07a8204850f24b40f081e308462aa42a78abf142a2b7a056c3950cca0adc496885b037600142a184c5015a091c12d84bb0e321c6c3d086db04fe47746258ad917bd09fe5338ad91475096e0f1878d15522b246558acd0a5211d43c24247800a03aa11dc515001907be1c481bd03b902562ee81ef09760784141827b012a08e40c986d519e107be389871b25a61b6c67881930472025437b41d994ba2c22006c00d125a134a094c2cb18050036496800c821f01b48d58152802b0e141b3833a801b216c00a8327001a00142a18129029e3b942cb810f167631645308ad508aa2eda0a7c2150b4e1cc2094c395124a1994056833c821f178419e40ad8c6e19441f285a7084614e411d804f076100360db8373072a0e2406d854309a2003424f854300de11041b98395036e02b42bb83530396178490b922522d21384453824d24da065c63086f90f921aa492592890f7e18740d782890a2102b623b86530c6e00142a191fb167631646068ad5188e078c20b810f242e23d48f1812922d202b41d8822f1712) (ReplayFast.packedGroup 6 0x3746968d2f087204c480381230dca2bb40c5825d04ca3d4481a810100b2162c1d883970a861d12091c0cd019e20f476b80ef1c2a0324834803d018618b4311862f1a5a34bc0368fa702b2148c7a88a3502020d5c12e826504c240d482e81d10b1631dc129812306390d5e83f8439079d04c606680cf107a3b5c83f843920d203bc70a803d03621f0c34f87430a4628d410384d5026106c6061862d0c4618bc0668d2d04ba09840d841318fce41f201ec0ef093e04c483c907f1c2a12bc83d803d119504c683f8131088a33d483d41b187564172098c49f018641fc0d884af096641ec7d3813101de385466b91830b12401c0db8356826303bc0618e1502b23d44080805b093606dc09841b1a0ee41a414580ed1dae03bc70a8037010a0d5406e84b31f4e06c475c40c381de03b476b83a520f63854061907f088a0d541e840c381da385476b835506b2030c0768ed720fe10d483e843920f20e8411d90071ee60eb406783a520f641a42228067217a34b469784b1096618c47d385c70356345c84243a5818634bc69680cf083212bc49083a50b06181a20cc4af0af224821e8c0dd1f321b321e7c355090e1f0a01dce15007640d21acd2e10d99030e212807ba0fe4204223835501ba03bc70a9069006e01ec061869c86ab41fc1aa9083081a10621aac3cf019e0d542ba80ef06b10d561e780cf1a5a34bc1e8842120f2457c3a48561095612dc7d3906906aa10960768ed686ab41fc842828d210206cc031844901ba02146d3867b0f2a41dc2f685b306aa043482e4421a0fe102420cc0ef1c290f4683f83cf019e33d4257907907e2102400f916b1c290f3e077833086b3385483f83310812457c83c434599aa334c33942d5856e078c43d823d10561e6c19392d3225a0e5202fc05f07290a1e40e89ab1466044c57f418d88420f3c62b83451776063420c835904720f442f88c5f0842178474d85e505aa00145a2865f06e214840858c29050e312c8ea877b0f6e456460a441987a2033c21082d517410f4649e8421068a2eec0c6837110422b0412780ed0ded063600284211e8606344fa85e1168a0d145dd865f06e22e4c0e58605179e165c11485e518b62fbc10089a518be08e46ac82750e320ef45248c2919fa299a1a2cbcf068a00145a283d1189630a40c68b930fb627d21a2c421068a0ddc62b43d188420d142ee837107a2445461443d187a20b5462d848918c60a1c20c877f092110661a2818d17260aec210871d0e6e0b6c20c90fc868b0f4462f8345185210840e58c5b17de06345c9859711621e9438e8b5713e90d160c683450842178417b824d18ae18dc64780a306ea2b0490b442198ae0b545338005168a2f3c62d878d0842317c2128c29120623e2212cbcf18b6108462f852b000a1e3456e82d514ce305404d84251896105c5208860884b2b7416a8a67182a140c5e78c5b0842317c29580050f1a06345c98b45056a131423c8c3d0cae281437f8655203618644fa8157028627f2210c005179e316c3c6818d17262d1415a82d5085e2eec21284c5084110be1b38005179e316c3c6818d17262d1415a82d5084a18dc281820a884b30a41438c6305b6400438d854b0efa182a210cc3d13ea299c1948a490e261c7c23e440b86ce48ba16ac1bb18ad063662b81bb14ce30540c68add01360b5438d86db0326299c0028b45022627d216ac18d15ba216c5dd8005168a0adc00682d503c6102a0c6c85b177600145a28a67001a27d408987bd0e361b6c0c6816902da312c17b8c2922c230f446a8c56883308e41b881e119bd102e5e78c5a87f320f435843d1800a2d121e5c00516110bbe15a8b8e85c3046c177423b89de3bc2096c12d0476377c2b28df4847710342058fe283ef124c1e541ef82e207b611d81f6825f007482a4103917200c428c406f867211ec037885b03de07b2037c0050032009c01581bb076e04bc081892d11460f243158c510fea01ba0f6c2e10672001432d80c7004e07b2170c515000a00a419c8f43076e00640fe8027099206ec00684c50fea04bc1708f4c85f3003417c8b62875f3c543de43a988ea142c64c43858a5e168c324821b0b5101de03b8005160101de03b8bcf17a90d461c0830a866f08f43b887bc80ef2f6c03b81e3066d01de1c2835f06a22e6415b86150e321c4c3d0871f00ed0cde1b68aa280ef0cdc3cf8bd71176165c1a1892d072a174c5ac80ef06f601dc33a438586be0d445cc82b7066e1e7c5eb85290cde19c41b88aa303c6185438c87130f421f749698689117611bc2cb892d0c062d642f28381260619f40b484d70a1213d45e9435186a20d7e0068b59065226b21a8c35117b20cdc1c28aa317b60d7c5ac82b51626165c1b383431aa2174c31180ef06bb45ac00e835d0ce90e165ed836d8b62072a1afc92d17b50d465ed834b8bb2472219dc5370d5a31ac77543379f762f6a18ccc5500f10bee5158a910ec22dca175c0ed153506e6144928a817f2a644f64055817e16b40e781b906a223ec0dd80bf05d601542838229016d06e605f81b9053a412c1b687a8837306ec18e85d90c0902fe0e783370a0a0bec1b681b9017e02442ec820b063201f46b4433795320c760118b76863317642e5860085f7073c129892916ed0bae0e7800503f907d61b8832703e90b160f182c4859b078c2aa42c5800a))))) (q (q (q (ReplayFast.packedGroup 6 0x30420f875d0d0a07146a5905c818300f4047869700060302078c07b1ea203cc001907d073a112c009803d0e961d3c3ad9183083e46840c1858922e60bb4840900720ee023c34b80c19a9620ba040ce1500b20cc403d8f510072000c83e907b0896004c83f80e71f3201e202ccfa720fe000c83e843508663b5c83c80570b3e166c0d39007035601ec7a8800320fa41ec225806718d23854198803900b1001e0088eb70d89000e83f811f0102004c0019079000e38548ad92e101ce018408f80f11f4e3eb48038087018206bc8408459217903062228093007a4a5414280db08b60302078c445023e03c4009800320f2001c70a915b0d26491497080e700c200f40c190810a46081c0cc9007050a021c0d5929481e301ec7a880f101e6040208fc00320f2004c08f869322b6001c70a411f893e000c83c921f248a1b9c83d84af00224202003c00725323b5a06fc4b32101001e0019079000e127c06f907b20fe038c21c86e7088a0fec8b240df81be038c83f40df800e12dc7d384af2102115c24f807b1ea201040c5900720fe111c098400780f63d44003900703160102003cfad1f4e066c840807b1ea203cc0019079002641fc003808198d641ea003c3fb088a060c25086c5265e0202001c07b1ea2004c0018ed7000e31ac83d907f0082038c0c5900718d2385419883190d263eb47d3824703364202020d07f00f63d4401f80df026e047c83d804118d241e2020c4450081047e03d8f51007e004c25784b721023e9c00880f30d7a4afc9038b7d023e41e4244805119d104de83f80e300f63d4401f813720f631ac83e84350886054404f4137a0fe01ec7a8803f088a04dc83c804188720fec020413798d2037e83f80e300f63d4401f80131c2a1b9483c81370dc2037c34e84350ee641f40038c6b20f611142364137a0fe004c70a86e520f2038c198840d026e0e7c841907d08ca40b421a81518d4e1dcc23541458ec61694268401180f63d44009849f096e46e47d34003979e000a003c13720fe001c6348e14800f127c1d0907b028a038c009807b1ea200fc03c84450d26487c1ef801102a23e9c259908100ce0214049803d02e6116c06d8007050a002483b4173a10a004c03d8f51007e038c03c869d0ee624ac83441518026335c8c185890306401c11d9080828b31a41984137a2624204635916309aa41fc24f807b1ea2004c22384b705ce3e9a098c08500f63d44009803d01e606cc1f182851181048e21a83c700ae3b5a05ad15b26de096a03dc07b016a41e424d839f183502d683f807b007a1f7c70a80b5088e110c840913120f901ee01e87df1c2a41ec83f8331088a02d483c849b016a41e4073807b002600f46a28c1b1dae0e84370907d0d3a10d47ee40b580f6004c05a915b26de1b7a03dc1bb00f5037e37080df0da1030e23080da818342141469068816b00f421c82b11dad01ee05b907f093641e403d8013136101ee01e84090fbe3852029c8d713b1013e00280c702ad004e009907e807705cc2694037816e1b2431090ee8027004c027803d0a4a06fa009c04f00260c940278053016a03046978d2d0026234c01b907b04ba09dc83482450075014e0278013064a34bc6968013009e234c70a80e7006e41ec222806704ee4634029903480b3385407380871a5a34bc02c8d7720ee41a4145859c80b300f464090352196014e13990691f9e4172027c013033e3d440278e15007200dc198907b01ce11140a2404fa532004a01bc013253200da021c053033e00148c94037802600dc64e8f50806f38540ac8fa7096e00dc83c8fad200e31ac0a8907d08ba420426c827c806f004c6968d2f073e32747a881591f4e12dc02d8cf502ae3eb40358c6b0ec631f4840900709f641f48c084d92106103432c8bde8027004c83c8c69006d01060718469013d00de0099079046a08bc2ab805d1c2a010c0028ed71a5a34bc1e68f5102b23e9c020907b088a00dc21a8059079100de01b8d3e80830e7c02d84b703ee0102021c03d1a5a34bc33a80f91c2a0cc4117839f0fe2124c24d8f5102b23e9c02d84b70081004e76b80e3007a10e400983fb0812101c83d8e15210608ac8b49035003e41a41328cb90fc21a948429255051a0aaa009c0131c2a41a476b835908721a8c3ae876f0f8632e4376825d04c240d4842905d039e161414e825520fa16cc1544041a3020fd2009ced70872010c03d801f009e40d406190830a8a41a465c80410d46004c1e0410182a63e9a061c43901c641a465c86a70ee61bb484287e120f61114233407b807a45a2036c03d01f241e47d6849f18e208ac83d9299206a41a476b826511c5016e0838f2c807b03b476b803d00f501661d0907c807b00f4061862d0c4634b469780ef1c2a016483c805b00da3e9c0ac85231ea2126c266405b80b241e406480cf019a41a441e8ed701de385406186230c5e0d5483f8d2d1a5e1b8434986f1024610d483e83a10476294c80385b302621f440c58f510202016c019858b03b640d4121905c8263030c06680c904ba0994130903520ba074402e886904a5048e1aa86e10d2a4afc01b80c30c4618bc06e80cd019234b46978aed1972027c12e8261036240d40c4905d200e074402e83b104a6062c43483c3058204dc7a840598192033c0669069107a3b5c0778e150186188c317835520fe) (ReplayFast.packedGroup 6 0x16c6c389f3013626e41dd806b037a45a436780511d9101ae002823708a630c46dc405b800a002c6c380ac80970c9c0dd8353000a026c00584cb02660004025897905a6016a025c005064e026c32c86490c761884264800b0096078419386590c3e06ec00284cb02661924264800b001a000408d8287066625ec1dc85d303ce0f6c11883c51e25016e19386590c76188432484cb0992001404d800b0376003402589cb1356274c1ed85d306d2055c1188ea91d960bcc10e8eda8097012c4bd897513060ee417883db0826441428483071269012e15a848106fa0ee41af400b800a002c264800d0096223419488aa8097012c00584c9000a13140dd92990082011400680590136072c08e404b80161324002805d064e06f40dd800d00b6012c7a18235046e0734216821301b60fbc26283c50b85017617c8b0880b7002c2648327000a06f40dd8bb10097003408e8045015e016404d804a80b3003458b832916e5012e26280418faa2cc2005c00500960104005832900b20f9453e40598082133c00580410652012c0dd804500b22bec15d8afb162e2cb421382bd147e2ccc5e780ea80b301040058329111a012c1938367037a2c741ca400b809606ec0208045001a2e04577811300b2140c02d8b8f001604745b9809b064a000402e865f081501762138aef16a60adc5b98b95062228fc5c2405b8a0600340dd83e5023a109c5ca8b73064a14ac04d8001038e016c23c80ff0736154a02dcb73172a2e045c28a6f0669016602084ce8097010426781bb00820114002800d00962bbc0898b81031a140c5b1814f07b601647c485991b0e2e3a02cc00d064e174c0de87de80970104194800516120ca40208005165a050c0c681bb008a0f6c2678503029e001400683270396174c08e929902ae2c5c04d8ea8808b01141948005143501160068a2a808306ec00683270996226400281330082011450e8a271446288450483db023201647c48599179e2892022c041064e132c0028899001a0114029804a80b30034193876304620fdc1fa906101b200c40ab821902f204b40ae89eb080e3742025c327039606ec0028133001a174c94c823100962a045428a83151a0ee41ed8c691ef1014e08a811315c9012e000809b16ce2dbc1ed8f890b3222f45b6404583760014099800d064e0a1c0e58a7f0ba64a644c28b54808306ec19384cb000a04cc44c800d065201041438a0b0396174c5369299130a2bf2020c3290376132c002804114222c6408a8327000a06ec50884cb0266226400681cb0ba629cc94c8985161901060dd83270996226400286590652188c006814300822c8450783db008a2c6c28581a102d205b45788367231e06f463285d30d9e2472022c327000a22642658b21037604cc00684fd04f2055c79c8fef02be16646f588350e5a31a42454041828606ec19384cb000a04cc44c800d00820f6c19981571e7e100479e404188e2050c0dd8327000a196431d8329094e1e0c3bb8ee710b2283201ec0290122006404981fd0bba175200bc031003e07f2009c6490d7e3ef4197855d00ba33a2008d1991845001e29685e7047a0aec1a84003a0fe000c83e800720f200f43654007802e0e7c003849f07e21174840907f0b421d8c01e8e15000641f40098d2d1a5e004402d8fad02ae01ac803918109f61364841840d135d004600b845d210200f470a907f01ce4214220807b1ea200e4001907d0116004c7d381b320d20a343a6400780f63d4401e8e150072005c009907f01ce001c67a908107ba0042003c007002e05140204007807a385483f80e7000641f400b804508ba420402980070095014e83f800320fa005c02081470026011422e839f086a048c76b84c50d5e015c08280528097004c4de4045802e01041cf83f122be13143f8855f0789010611a803d800601ec7a88013007a31a48b5929900363b5c4978005008225dc0c4818b0236401c4dd8a7b0c4e059200bc017009606240208ed7034a069c0cb8331252e45aa00bd07f002e03a48344017800641f4022907b1b364cbc34e804b0312010476b808d20fe005c03d8f51002600f46978aaf1c2a013c02c843301f241e202cc017000641f4022907b1b36012c0c480411dae1d2c3ad8197200e2ffc06f404ba0fe011400b907b000641f403d8f510096234c76b804101c610d48ba818b0802401c0369082809741fc001907d20f6112c70a8331000641f403d8f51002600e407380b500f241e434e877308ce10d42cf8ed6808b127c00b8d2f02a6009c0274017a0f600f47d38081002e12848408a8703124a640208ed6802f020402c807b1ea2000c83e907b008a1af43ad92bf0dd6135400b908109b2401c0258189013d012e3698180802f41ec001907d073a112c7d3805901e20f9c02286bd0eb6107c29685b30dd61354361873f0ac2020401e80c1002e4174079810120ee012c80381812426006c0178367024d012e2f2800320fa01ec7a8801309b60d1c6458f530c8a0bd476b856f00962704058410188c22b02079c1bb24d9027e0cb8ed720d200fc070809e818341ec001907d073a112c7d3805901e20f9c02286bd0eb6107c2f39084808b000c83e907b1f4e0164078839d08960f9c040807b1ea203cc033808b002600f48d081830b1245cc1769081200e41dc047869713e2420c1159035008a)) (q (ReplayFast.packedGroup 6 0xf6019847721de0dc42ee86bb050500e60b98a4480670254316800500660edc01e4033812a18b416482cb034a028426282c7006600e406a819f0c5a0b241658033095e1a2c0fd40a18bba0dc423b850721de02840d44039834a025416582c9058e18b42ee837108ee20ec01c850721de246c050c7ff04de175201cc09500720c0c1878f428073025416482cb0066131431685dd0cb6194c23b863709860544263839f074e0fa42e685d501ba09bc01c80cd017e087c0af4039801a097418682ff22da000c5f2892f1da609ac01c8289055a1c2495f80a11dfe0cac6db41a5812a0b2c16385dd0cb633f40bf419f86e218dc24b8876812b196c0cf8095098a17741b88339157a337c67e8398812b0ce404a821f0395067e32d88b30a7a0dc40cf836503d5067e0cc85dd0ca60dc423b863705020b9455e80a500ae1f3c24e419b97be00945848b9f173628ea0ccc3710c6e126443b4197953a281c53e827f18162b320cac093011a24bc2be88c6810704cc04187f51edd063e6618cc50ce5062e1028a7c82cf050c0b3829305f9060e1b78ad680a7251c0298a21023228220c0c5e7158d05ce4e48b17180a2e6c5d1415f84520c6a0aec02516122e7c5cd8bde82632aa42cc8ada82470ad41e940e9934e2f3c4d08fbb01d2268c4cd80250b320ef48fe87a30efa468c8c3899c81d3269c2658104813b00941b6809d0bb225844b7852b125a257426482b512ca191c091885901d1048e3ba868908e203a62658962813b16c4012836d006e13244b28fbb12da02742cc83db06864432012c9b9004a0db44af4025979e001406f89b1025a26e40f184c9137226c42658025136e26e45e780e9136a01dc00280df0246262415a85d90cb618cc4d88853025a26ac1438471121d048e01289b70bb2196c4dc86331362214c4a4800501be00542658999099226ac15b813081a74bec3df4025979e26e41b6895f13723eec4da85e70c7a0d0c00280df025a078c29581230b6624b42d8917f1312174c310861f0c960ad456b8007046201dc38c871313321e843db8689004a395c2388af901a626c41c189aa8247048c4dc40d588f2035201fc637191d00e601c803e82a3193c19f41458c5e0afa06ac02f01a901a62ec8068822f11cc8918bf28027168c2ef8559022e0f0c0094137979e04b60968b9d026e2f340028b0517d600545ae814516ae26ca0a2cbeb000a2c1409b8bcd0e361df45f084c9119201da09bcbe109962faa096c12d17d504c62408076825b24b45ae836d154e04b41a58be8825b001c404411f86da047a093c8331c11047e59d85b115322cec08f81238b6200da08fc11f166e3eec59d411f8ac20af459d8a75161e047c08280231426026c2f383670b6245fc1a183530c46462c1808f0a823f0af459d8a75125a001c574404783c614ac15b823d0c2a358415987190e26011c38087b725a6220c13385bb0b7e33c4070818b086e0a5c22781ad2545047615b81e30c2a1c6438987b725a6209c33b8b8681e303c4005410b86e21e22082cbb7125a2edc0028af50b620d0c6a8864b133e041408541178db20e14926410b97522d3c0a190c1053228b2082c867133e04145a78ba9028622dc1bd8157082a1c8438a882314920044516851f1faa47a41ba850b175e20ec0ca884701b63ccc7da829f1f82065c08b80030a6a3a92082c00d06522d3a07fc29514a900fe01f80471b7103ce4b88a7d02322afa078c00d06522e32036c06d1521039e1b8887681c70b7416d800d056a265a06fc0e712f225dc5e7898101c6260c06f897b12ea39ec783853e81d317bc19d40e792fe132c4c340e39f76261a06fc97f0992261a069c9af136e105c4d440d1882a01da060c86323ce0ee403b40b590b62e52058c9d7098a277a04fc2df13ed02461088215031649f2040c0d101a617f203dcf5b1ebe0c8c7a640799392405c4ac406d858a2e3a02cc66b0c36463a005c00500b22d0403585ad001501660028b3b001601742d3818d00f20d9c19381bb008a22341ca81bd10420034036811d00b202bc29f809b077601043d186370a061b6c3b3820b031e221c15e81690826105c0858b3280f301e4002888d0bb2144c59d4079801a00145778afb07020aec03682bd164e14ac18585e7031a169c01b406d80d6002c2cb806d037606f45d0406d864e3d0c002806d16820dc4006823905360e2c12782bd0bc20f940c68bc50bce0784161406d801a07d201bc05b009600dc4f7832900d7001459d405b809600345c68037801a012c19388990ba645b463492c7006d012e00683270016012c4cb84c909961964324898f1312263431d899507b611c402d91052346143c3bd87750eae1eb43c084a71b0e264c2cc852909da103c208841b0ae1016e1dc898a8097002c0dd804b064e25644a486590c922554264894f07b618ec30f8621099625344a5885907721dec88287a10a12142c29f895100b6254a025c00b064e012c03584c90996196432486210c3e18ec4d489c5137a26ec03680790766480203cc00b13520f6c4dd91050a12142c2ef89bf10be0c1a036c9c30b321432035c04b00162722025c1cb00160c9c02589710992132c32c864912ca257c4b186210c3e18ec4b6885907b60ee43bd91050f421424285853f12ce25ac02dc4fd0bbe217c279404b801606ec19383530096) (q (ReplayFast.packedGroup 6 0x6ec0d1805b80b6017631b84d280b716b40ff804d152a169c6bb85e100b602a4117405b952a005c27c845303a60744822857c806704bc0b58b2f006613e2026c5a70b5a0e547a18373025e13e411782190542307a021ca950b4e01340218395124a23a410b8057018e131419e40578032205a026c6370099010e54a85a70b5a010c02b8d770bc213e4014802d03a6074406388b31fb5015e33681a30266181450187ce80873274117830d062a169c2d68043009b470c0994043841a2a5424d84950c623e040218039925e15f45e4401b807a08ac94c86b101de45a400e825901f24b1c00385ad0016006c0ff8039008a013453e8ab715b608141dd8f64809b002c5b881ed0226296a022ca69140e05245174039a58e016a00dc2250456169c2d6916b003a006c00f8051009a150402280d900ae116c230807f0036219401c865d018e39bc439817e80734a64028892f009a00e402dc1bb0075015e02b89250c09015e4329217018e4a641768003071e015c18784ad1946355c1eb8d1880af194c94c857f0c0a19b402b8915125e34a448d803880af329c01d916c808b08ac94c86b122d6007412c807f10ca089402280570712036a02bc1f1063501162d3916b00a2007c00d9299044a17fc7ff892f15820e5418d83731a3e00e201ec03d00b601143968422808b00f402b86031646011202bc03d0bee015a02dc03d046a04f410980578c1201161c58924807b072c01e82370ba608d41068045003202047b081fc808b181c01e85d300162a5406380fd046a451c3e3830d06260c5410682370396001c50181b50bfa0404694845f071a3acc4018405179e224426980bd125e06ec5df8b97146230245e0403d800e06343969299039600f4003800b179e01140988b7102b616645cf823d17e1011600590dd1e1242cc3fd82a70e124afc8248adb197203ec53e8aa90312044c1dd8f6f0c86440a003c00b125a092436485b106da18ec32585d3007a01c4118929902ae001c02282b500ae050c7eb8fc11fa23ed475282a70e164bac02d856902cd016e15a926702cd015e94c8231007a01dc02d8ac51756015c61d405b80ee055c94c8231007a016c54b8181070201748878b3521ed017642e83d900ba437478490b31fae04fc086405d8b322f3c561405ba5321fec47585630ad213040018a030542080c8b44045a53208c401e805b008a2a145a58b7f0ff623ac11e856916e20874001405ba5322d445c88a8d16be015e11e87fb11d610048574045a53200f40228b61151e0f6c4754045a53200f40228a7f07b644342cc8bcf1515011629687fb11d6019c1ed8563169204dc4498047066d001e00582bd000e2b8c5708aeb14d6301c5734007857a002c00381431f823f447da8ea514f209841ed8a6c807b1e5c0874007965229cc0038af2801700dc01e8329001500f602d85b100b600f42d3818c807b00f402d85ad00ae00345c7852901e206ec022811300ba00345c7805b0b2e0c9c1ca8f4306ce01b402f405d80ae016c19380f103760114089805d001a2e3c294859700c6197c1b38095103211ec5bc8bfd172902560dd800d171e016c2cb806d05f62c4445d4063801a2e3c02d859716a602541b88062812b00341ba91e916a606ec5c788470066018e03684e480bf13945a9405780b6002e2d8800a807b16c402d40338bc204a2015c03d005615dc00683390e5a2a52015c02b001a00142628033067245b454a4033807a025402b80330ca611dc31b88b3054a107401e803306e211dc24e866d00bd00ae03186370056151a031c371006600f4336850700bf0ce4175805e8057003401e84770cc627fc0318033014200ac01780a5152a086c006803d08ee198c4ff806300660284015802f014a2a5411486b2814b08ac10e8768814311dc05580a5098a0282052c65d0c4a194c00680cf0d9e2a54052830506120752055c6630c4a194c0068477098a127405080cf0fbe2a5410d80a584521642050c65d0c4a194c0068b1f27061474759880306260284115859080c700f402b8653001a0fb41f78b1f096e2c541c88a94807b00f41b88232807b0dc402b803d012a00cc2f0827b05064a64031800d06722a52031c65308ee18dc45990c90a82007c1d190ef097202aa024c6530c6e07e4459403d8bc200f2021ccfb23be0f842a0403d80860dc401e404380860dc44fc849b098a00cc176849f0de62da4374804900c602941cb8283030a18743548e0d01ee1af434181c3038a1be4991873a814b003454a865d08ee029405f917724e502fe32984b5242d0296374800d152a197432982ed093e158405284c3232e028c18292f70df21aa40e187c905123962052c65d0c4a194c257917701460c14936859481432a5496a80a280870dc40218282812b0dc404a87c1092e052a04ac625097d015e2628629058e00cc2f08cfd07d61d4409c4033833200ca01ec637234d00ce2ee8371222a00f42ee80950c5a00cc8b185cf08be007c32987e104420fca01ec5dd012a18b4019801f08ee028406a824b098e0b1c01e8019000a003405f80a511a6015c0cd81510b9e194c006857d0606030c2614151801a3bc493d83030af903562e888410ba902fe0198371047d02862ee8be2807b177432d8cfc8067177432d8cfd012a0b2416585dd006600f431687ff0baa131455e83390731) (ReplayFast.packedGroup 6 0x3b9c43f4019810e02146b88191022a037a00bc02b0032005c4a080071a9e1eec3dc8737003621b41b88033005a230c47f865f007d006e014801a802f006c0138849006a21b4042808905a202cc01c8367118623b439987010eca220c498801704d205ba01cc03510da00e432d80271092001c043808b010a19cc062850312321e1c47f4039810a022431c86670c6e19ac31a888b11fe24c40168703110500d60138849000e0214044837106ee177447f802d0e6a00cc461824f006a031431c80591936222c0be8acb023632ea01ac8f31092021c0458085123235343c886dd1ae2222c01a82010a4e14c40f08931077e2182019c371010e0224476834d069e222c1bd82bb03ae22a2016c0271092001c043808b010a1b6c3c78d711a9a222c48c8639018900ae5e78930805302140448856804f06ec003401b800a222a009cd9511d9001e00389271222006c4838475010e022c00284e3023e1e4439b88ed0026041200dc005098e006c08f4013802a001444f811f0026241c263801b8022204408c8d808027021c28581a11021001e4938811000e001400a863301660c7c0438085023e227c50f883e800f0d2c0038005010e022c0428089023e0414491883f11da1ccc39a87b70db617046a78d710b7a247c00884c70025006600280b2802f0ecc045888711e5001e319800506e602cc47740038016000c0038bcf0036072c54c8607004606fc8b68353140608d411b8fbb041e161c53180170afa2be400c401b8016000c0038bcf10b616c42d3805d09a613440108477037e462c8b680ed0036009c0168031025e1d7c05d8b0702f215f421489391791009e1b38021037e03b48b6918b0b6201742d38bcf10b605ac013866d09fe0cf44728017017610a401c4027887a0cb200dc36710b6125c671843d065a05aa00cc92f1791001e001800706ce06f442d82490d9216c42e9862306b9001e005800310b60d9c0de81bb072a0dec00381cb0c0e0d4c00c81330faa020c7b78f6b110a17d422d845f031a174c7b48f6718d218f4818856916e6048c58b40198c0e0d9c0de8395070e216c33a84c5020600644329169110a00742fa82188033181c0e581bd179e216c2e982370bea114c0ca8884800f002c001865f10b60d9c00381bd03762f3c2d380190cda17842ff80af0036009c09787df09f205aa013cbcf06ce002c262814f004e148c06b8463110a210c0ca402781f245a40b28b07003a051200dca1902661f541e28f5f1ed63dc40008f650d82112421c85b48033148430281330faa149466191ac800f06ec2ec8a990a4216c409987d50a4a063a001c003000e01bc004c8010a29001e0018a990016001c001834b00122f3c00d805d01ce134c213806907d600ac019808f00520064013808d0126219406581fd007500ce0048003084e002c003801b0696017407380690cb6031c3298bcf09a611dc0ef802b03ba0944005805d01ce11dc32b832d093a082c2ec85b3019a037412981210066014403d803b16d61ebc0b8818a80771cf40cd8091024e281c50d81e314c900ce42881c880570d2c00d805d01ce134c21380690cb6015c063865309362f942be822502e9006e1a584270cb645b40df80c9018e134c0158069092e15f45f2400980060d2c26980090ea647a43e740098006001c1a58a990b5a45b402e842701ce0024066801b025e13e44ab401b8012000c1a58007153216b4269916d084e017407388db093a033402740098016000c1a580071532134c8b6842700ba039c03488db03e6200402d849d02ee462c1f58a87156223042f49179090a049402f828b0036412c2d78a1902f20024959401b845e31942d781ef1da205e2003c0030cb6176452181bb016d000e0058007007a16b42d3801b0066000c01d81bb09a60dcc1ca81bb00162a54283857709a223c42298533009100ee001800b000e00f400d8043009a134423b80330b4e00ec24e866d067900ee2d685a7006600ec54a88f502fe0fac01582572316457c41e845307aa066c0488044809b010c0058007007a169c00d8033000600ec54a84c50a06148c063814f0a8e023c046837f09ba053404889728087002c003803d0b4e006c0198003007616b40218f5f00163734072806109a60bb454a85250a46133c2a38f6b1eda127c47a832102fe065c7a2804d1e66058c25b86c724fa1bf438a872f025a28ec5cf8bf101722c22026c087088e06cc7068a3724c23dc446f86b91eb5010e00387d4807718dc661805d03761f52001c00b000e00f400d80330076000c31b87d51985000e01d8007007a16b40ff88010016006c0198a950b4e000c0de804300be149429184830a8e05e48bc8447009a13140a7857d02ee0844042804f050a0abc92a8da7051e3792027cce308a6255a026c7d5078a3b4a021ca95009e1d7c8d581070959000e01d83eb0016001c01e801b0066169c2d684d309a211dc021867106e20e3c24e87f3000608bc67182188007462c23b849d22be0fac12b800b152a087c00b832d0aa2000c01681c103a212a40bf84ad090a10ac2d785fd024a09c4026805f9ebe3f040ac8e36809b07cc02680e101ca36da026c2af0e161c1c975875902121132021cab1072900ee0058007007a006c0198a950b4e16b40dd837309a600ec2bb8ce308a605aa019c5a70b5a010c026838f0066)))) (q (q (ReplayFast.packedGroup 6 0x2cb40898a548023004400f8034802300444f04035988e00460dd80108063001c2e2402787760052008c011004d00ae7a38c24802324b4008402780220076002803b002d00465e7801d0022009c6248011170a0ad4015402f877a0052015cc1d000a00541de804880530efc59f843e804f001c5e7801d0022001452c8b85189200a42f08027005a140c21e8017176a044c0018381075e08e44d282290c1100a60138011159a078c5c282b514b200140148c4d002e002c159801507763012014c0070a06176421388b5002a06345da85990a5200e427240278022311a00ec0051666004600280110052037a008c0110992132c00a8005003a2dec5288c1913b20ad4005804516720ef4616401d8022007400f895113220ad4022848113c6078c04e401f800a00a200ec0110996001401489cc80230054002801d098e192c08f8a57170600444f082b500162ce41de8026803b007400f40279aa6310200fc0050052276200ec005023e295c5c184bd13c1001e023801f000e19ac31986370cce18e40778227258e45a44329299003a01441168283005603cc013829d00fa0952015c6670cd60a0c33486350c660d1465b8cbf199200042a2826515b5007e015800722a6007c7a58d6e803f001c00a8d7507f631a46b64007800e148c31b863309a5001e00f91bb000e319c25b8c7f190e00bc63d83fb002900be31a86370789007e8dd80070cce18148a986350c6e00bc018801508120f1400f4031a2a612dc6c980151b4211440158d751ac6469431a863707fe36240aa8a9325aa1d7c69d8d7d05da010c97581b90452348200fc4b7003d00be676838d002a051c2048ce6803f36146c4840318f5001e8dd86370c6a18cc07a86670c0a454c09d838d0fc2007c0178031028e127c2d38d8918f635746c68447036600d40038d3304460a8410c800d1ad900d631b863902b204d46644027804e327c64a825f193500ae31c800b0c66005a012c63f0702474a00ac005002a00a401240158056216c1e5803516c6190400a8bdf056a00dc5e884730d121dd44228024806b00d45e7812d005614ac2948bf10412063201bc02b006a0dac2f0865f0a422f9201acbcf025a2aa45b18641002a2f7c0028b09056a078c01a8bf10a562f240ce83a900ee00dc5e884c517c900de2958473178d00d65e7812d0bb2109c0c6852917ca00ac32f836716c6001458482b5179e190400a8bdf0a422f4407a81d9022d00ae01a8005001a00545f2815d037628ea00ac3cb00562aa4026804f025a078c01b8be502f6015407a83c50b8a005402c40558c6e171201bc02b1552013c0968037173e07fc02a8be4809f0134280865d168d01365e78a3b009a00340158aa9025a2f940278b9f00ab04740378bf0809f216c026c02b155204b40f18b6303fe2f2404d82f91dee1c6438987010e3e406c5f28239002e0ad450f816906c223541bd80d080570f2c56982d10bc219745e78be509fa463417b91570055012600b802d1555011e3338604808b16ac6c34007800e27a2021c0071a1900fe00391f2807b001401dc339000500e60898016806f003401acbcf03fd00ce1a483bb0ab500b6005801680530d0c0014027804e098c1328d42804f34441308d14803731345348bbd186630fa00ccc2718922d045598b8e802f27bc004cbcf000a00240dd8029003201e404f89c913ee27cc056852b002e218200cc02913ce06ec4ac801b003217842818637007e22d490a80e902da1aa4469913e8033009c01489e713ae11cc0dd80050faa27244ac800913ee037c29583bf087e061c00c877f0b2e03a438e803702163c8c4cb40298376001432e84fd179e00a405682f70a8e1f54015c133078a03d46644029979e27cc00280df037625644e4800913ee0ed44eb802d01d5009e5e789f2803311cc44d801905b1006e014801b179e0784004800501be009c3cd87a525a61c7401580e90c2a0c9c7a181bb06f625643ea86b501d60a8a015c02900360dc4002865f037620643ea402983c2001406f80270f4a1c740714027979e27cc00489f703c200a481c401b801227dc5e789f303c2001406f8971005603a414882b70036038c16787190e021edc4418d55086e272200dc02b01d225c45e789f3001227dc00280df1036009c00d89588057001406f8971179e00244fb89f30a56078440d802b004e1f544e48079002e218404f802d8a46154a015c00501be2f3c42d8997056a00244b889f313ee0b3c014c0171391006e003801b08a9009e003837304da03a416a801b808e00662cb8036801327bc5e789f3000a2724213818d00de00944cb853f0f364b4c00481e1015a08044d285e301d100265e789f31392001400c89e7084e0634012863d0a52037c0378997056a16641dd919b0bb2002400280df06ce44544eb847105c2277c21d8958803301bc5e7800501be265c32082b5084e06344e489f3004a21f423984750161005e1dd89b8802b015468e4013962e286c04d8a7c800f001c00b80050996021c042801910f2201400581bb106e044c00988af002a287c44b4019800a132400c801b0376209200dc4c9000a006400d81bb0fd9006e26480050032002c08c801300361dfc38e8b57037620b400a88288037046426480c110c6238200cc0190dae1c5c3bc801b02361234307847105ae002c405401b81be) (ReplayFast.packedGroup 6 0x3e0138c0c800700c40108005005a005c00d80310046003c00485d9084e000c035818d00220efc606401182320112007c0310017006c56a40038086308a000c003000a004c00b800b006600ec0dd8047005e001c000803d003e016c0078011008205a401f80488023014c014814102d20042007c013002e06ec0238001001e00f400f80050016000c00a871b0db61df401b804f23ce2f3c07a401f8006004c01d81bb000a011c00b800b005e001c000800f0072005438d877d0e264b4c38e804d117e013c26282e9003e11d4308852b00a900e6001804906f6000c86b80290e3205a43db836104722f3c00486771679003e00080130376011c002803b002e002c001800f007a015c389871b0e3e1b6c0c98053056a105407f84c515660902007c013002e00f40008013005e001c0dd8047000a00ec00b800b00062f3c004804921ae1c6c36d877d006e016401c81e3001e2afa02ccbcf001203d45144049979e00245b9806d0091015e52482dd179e01b2020c019008100be03780050076004c00b800b005e00060dd80330026001400040539522026c5b9404b804e49aa023c03b000a004c00b800b0006281c50d8a45008e001c5e7800903c601260138a28808f001450d800b00de00ba01dc013003500de019800320560062019c1bb073500be5e780090006109c0c680250a5200bc55b8a91004e3fd486b402f83c643e4023401f97022b2403a8bac802b013416b400f801e1242009c4c909963eec1a1800500062f3c0dd892d0b6204cc02585d31ede0f141188f65002a3d9a001c013037600143ea83431f7624b41998053179e000c02c85b1106a037c4a2804b0076007c0c1402b91a201d200fc02f0066015c01381131479004e0dd84cb002e000c19c80130056400a009c4cb179e002400b80050092009c262801f0036062c01a8503031a009400991fd00be17643cd8aef006e1c7c23e8afa80932c5c0898a44805717dc2fa81bd0722025c06d40138996001c0028017006a004c089803d14560ad45e7805900120094589818a8027001426580170222131400f803d0996006c003818d0bce14b400b84c50a062bbc0a18b1700260c9419a802b093a1d8c02481571d51017e0898183145501761a185d2808b011c87a82cc804b063401d80088003011400d8b17064a000401380548003005c00d8013004a19e478c890518d200046e08bcf02b23f7c0a98eae808b006c00984c50081009600d8b17002601742818017098a0c945968bcf0012009c0018393072201147888f0d0a163f7c249801902fe035c012405d802601061928040802b0ff400a401189ee004202dc4fd0021000e002800280b30db400d40578a86058202acbcf0011013e5bc83811749013615b82b516a501261ed801480732c5c0f18ab68037006c0de85e10c0a17945e7800d01ea072c2cb801b037600241b887e913f608e413a8317000d006e269800d85ee00141b885e1001a140c40c8045002e000c1c8824d014500360068005002e0e44001400d801a0fac23f918b07f1001e62c8005057a006c5de8007002206ec534802d0072302a00dc01b1856001c0088473000a0af405a82b5002e00d47a0401b8cbe006c1b8881918b100fe6b390d6805329240898d66800f006c1b885e1000e316200dc03f177a2b7c00282bd179e00240f1804900360044014804d0c2a1c643808a69182e0c9480d801706820c440898453013100a601f8bbd15be001415e8bcf0012078c024804d0c2a1c6c3be87190f4230ac15c8029182d006e00282bd15be2f3c00481e3007e2ef402686150e2646fc0248c5914d213540b692590cf2006c26f84c502550136002802c809306ec62c403f800a00fc1368a68807f216c5ca8adf057a2f3c004802d002e305c56b81130136431a01dc599002900ae23c8010801b00342bb402589e6004200cc83b0021003e1dc8014801b0064330837313f20064330837304f64c8c14180a704ba1f2400686f900ca0a2432e865b0722166c05186a925f62a9492592c1001d006600c822b23c100661b1800d952a003432e80110cb6197c0dd8373072a1aac1ba80a70b361474069400f888200fa004cc530376013c0048bb914ca003c613811b003200440b6847300ae012433c86868033314c532800f184e00245dc804f05a2006461c88d5005a05a42734019809e0b440168a65009e003c613811b001200ac5dc400f8032003c0084019809e0b4401680091772299400b81130f7a1c4c8df8c5302da0de42628679236230e2007c04f05a200b40048bb914ca005c08987bd0e261c7c62982b7126619742628c39004a003c5c740098076314c00b80051682015453281130012216c01a84c5003100261b3865f1872013442d8b8f18a6002429d80450bb214842828c2714ca12944f9404d802e00145a0803b0a760b8c3c5871700aa299442d8a49171d00ee629800980b213f401d847900aa195c56d8a651826026c02a800500122d04026800080b3309c02b8017000a03d45a08aab10b60bba02bc03513e5013602680558376314a004c13314ca00245a08055171e131425e8c3880ab04cc32e8933098a003a028c3730089013e0028b40809b299408989f28093046c1bc404783c60b72003c00701890116003820a8087001c5e5403b800e10f201bc007116900d6002800a803f)) (q (ReplayFast.packedGroup 3 0x148858899036e03e42e940058b62000e002800300021342002c00109a5000e2638017006a13145e7800900260044006800f0006001400a8007167629840058113145100562638bcf00260034012864f0b2e079429b80730bde2f0c2ec86ad148e3e8c0f4835b160612bc00c4003802e003c01a8025000a2b54004800300e6001c5c6801503c62cea00ad0390f4a1c7456b802b15f5003e007800880172cec0f1800a8027001400984c7179e002400b8035002200542838003098a2b540288b3b000e01345894015898e005c01a8bcf00121314530801502262cea00acad51676012c6064013898e0032008c4c70039) (q (ReplayFast.packedGroup 1 0x2da002c0030b62000c00284cb07d63eec1a1910b22da29c2002c0030686000c2838007000a1964310849d1132442c0db87df00b9001e00183430006) (ReplayFast.packedGroup 0 0xc1a180050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35853 : (runProg 6 (evenMask 217) (s35853,get4 s35853 0) p35853).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4217 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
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
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  intro h63 h64 h76 h79 h80 h84 h96 h100 h102 h104 h108 h120 h127
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u88 := (R u120 (R u96 (R u84 Z1226 84) 96) 120)
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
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
  have u128 := (R u64 Z3264 64)
  have u60 := (R u64 (R u63 (R u62 Z3265 62) 63) 64)
  have u48 := (R u64 (R u63 (R u62 Z3267 62) 63) 64)
  have good : Claims4 f s35853 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4008 u76 76) u102 102),(R Z7309 u88 88),(R u1 Z4 1)⟩,⟨Z932,Z4931,Z932,Z932⟩,⟨Z1824,(R (R Z5723 u60 60) u102 102),Z1824,Z1824⟩,⟨(R (R u120 (R Z2925 u104 104) 120) u128 128),Z6773,(R (R u120 (R Z2925 u104 104) 120) u128 128),(R (R u120 (R Z2925 u104 104) 120) u128 128)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R Z4286 u48 48),Z7594,(R (R Z189 u76 76) u100 100)⟩,⟨Z1127,(R Z5211 u102 102),Z1127,Z1127⟩,⟨(R u121 Z2123 121),Z6004,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3318,Z6887,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z421 65),(R Z4584 u60 60),(R Z7743 u104 104),(R u65 Z421 65)⟩,⟨Z1369,(R Z5354 u100 100),Z1369,Z1369⟩,⟨(R u126 Z2384 126),Z6264,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3531,Z6994,Z3531,Z3531⟩⟩,⟨⟨(R Z647 u79 79),(R Z4793 u76 76),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u63 Z1566 63),(R Z5479 u60 60),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2655,Z6592,Z2655,Z2655⟩,⟨Z3716,Z7151,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4056,Z7356,(R u65 Z25 65)⟩,⟨(R u84 Z1004 84),Z4956,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1897,(R Z5770 u48 48),Z1897,Z1897⟩,⟨(R u121 Z2956 121),Z6815,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z270,(R Z4344 u48 48),(R Z7626 u104 104),Z270⟩,⟨(R u71 Z1174 71),(R Z5248 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2207,(R Z6060 u88 88),Z2207,Z2207⟩,⟨Z3373,Z6905,Z3373,Z3373⟩⟩,⟨⟨Z464,(R Z4655 u48 48),Z7769,Z464⟩,⟨Z1391,Z5377,Z1391,Z1391⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z6382 u104 104),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3574,(R Z7017 u104 104),Z3574,Z3574⟩⟩,⟨⟨(R u80 Z690 80),(R Z4820 u76 76),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R u65 Z1692 65),(R Z5534 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 Z2693 120),(R Z6678 u104 104),(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3780,(R Z7204 u88 88),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4100,(R Z7516 u88 88),(R u1 Z41 1)⟩,⟨Z1044,(R (R Z5005 u48 48) u102 102),Z1044,Z1044⟩,⟨Z1977,(R Z5817 u48 48),Z1977,Z1977⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6838 u88 88),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4414 u60 60),Z7666,(R u7 Z314 7)⟩,⟨(R u121 Z1268 121),(R Z5278 u48 48),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2235,(R Z6128 u88 88),Z2235,Z2235⟩,⟨Z3427,Z6947,Z3427,Z3427⟩⟩,⟨⟨Z500,(R Z4715 u60 60),(R Z7825 u104 104),Z500⟩,⟨(R u84 Z1435 84),(R Z5406 u60 60),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2556,Z6448,Z2556,Z2556⟩,⟨Z3613,Z7056,Z3613,Z3613⟩⟩,⟨⟨Z811,(R (R (R Z4852 u48 48) u76 76) u102 102),Z811,Z811⟩,⟨Z1735,(R (R Z5655 u100 100) u102 102),Z1735,Z1735⟩,⟨(R Z2745 u61 61),Z6728,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3824,(R Z7238 u88 88),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4224,Z7572,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1079,(R (R Z5040 u48 48) u60 60),Z1079,Z1079⟩,⟨(R u71 Z2023 71),Z5956,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3197 126),Z6860,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4519 u102 102),(R Z7699 u88 88),(R u7 Z337 7)⟩,⟨Z1326,Z5313,Z1326,Z1326⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6192 u88 88),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3489,Z6968,Z3489,Z3489⟩⟩,⟨⟨(R (R Z568 u16 16) u44 44),(R (R Z4773 u76 76) u102 102),(R (R Z568 u16 16) u44 44),(R (R Z568 u16 16) u44 44)⟩,⟨Z1497,(R Z5450 u100 100),Z1497,Z1497⟩,⟨Z2613,(R Z6512 u88 88),Z2613,Z2613⟩,⟨Z3671,(R Z7122 u88 88),Z3671,Z3671⟩⟩,⟨⟨Z864,(R (R Z4876 u48 48) u76 76),Z864,Z864⟩,⟨Z1788,(R (R Z5687 u48 48) u100 100),Z1788,Z1788⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6752,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨(R Z3895 u76 76),Z7266,(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4014 u76 76),Z7324,(R u1 Z12 1)⟩,⟨(R Z942 u20 20),Z4937,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1831,(R (R Z5733 u48 48) u102 102),Z1831,Z1831⟩,⟨(R (R u120 (R (R Z2930 u88 88) u104 104) 120) u128 128),Z6796,(R (R u120 (R (R Z2930 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2930 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4306 u60 60),Z7602,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5215 u48 48),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2136,(R Z6012 u104 104),Z2136,Z2136⟩,⟨Z3325,Z6891,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z428 65),(R Z4596 u48 48),(R Z7749 u104 104),(R u65 Z428 65)⟩,⟨Z1375,(R (R Z5361 u60 60) u100 100),Z1375,Z1375⟩,⟨Z2401,(R Z6276 u104 104),Z2401,Z2401⟩,⟨Z3546,Z6999,Z3546,Z3546⟩⟩,⟨⟨Z652,(R (R Z4801 u76 76) u100 100),Z652,Z652⟩,⟨(R u96 Z1584 96),(R Z5489 u48 48),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2659,(R Z6610 u104 104),Z2659,Z2659⟩,⟨Z3735,Z7156,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4063,Z7370,(R u65 Z29 65)⟩,⟨(R u84 Z1011 84),Z4962,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R Z1919 u102 102),(R Z5781 u60 60),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u121 Z2960 121),Z6820,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z294,(R Z4363 u60 60),Z7643,Z294⟩,⟨(R (R (R Z1204 u20 20) u32 32) u56 56),(R (R Z5256 u60 60) u100 100),(R (R (R Z1204 u20 20) u32 32) u56 56),(R (R (R Z1204 u20 20) u32 32) u56 56)⟩,⟨(R u108 Z2216 108),Z6080,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3382,Z6910,Z3382,Z3382⟩⟩,⟨⟨Z484,(R (R Z4668 u48 48) u60 60),Z7780,Z484⟩,⟨Z1397,Z5385,Z1397,Z1397⟩,⟨(R u57 Z2509 57),Z6404,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3585,Z7026,Z3585,Z3585⟩⟩,⟨⟨Z703,(R (R (R Z4838 u76 76) u100 100) u102 102),Z703,Z703⟩,⟨(R u65 Z1700 65),(R Z5552 u48 48),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u84 Z2701 84),Z6713,(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨Z3786,Z7219,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4115 u60 60),Z7529,(R u1 Z45 1)⟩,⟨Z1051,Z5015,Z1051,Z1051⟩,⟨(R u7 Z1987 7),(R Z5826 u60 60),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3046 121),Z6842,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4474 u100 100),(R Z7673 u104 104),(R u71 Z318 71)⟩,⟨(R u121 Z1276 121),(R Z5283 u60 60),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2274 108),Z6138,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3437,Z6951,Z3437,Z3437⟩⟩,⟨⟨Z517,(R (R Z4739 u76 76) u100 100),(R Z7834 u104 104),Z517⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5419 u100 100),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6468,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3642,Z7083,Z3642,Z3642⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4857 u60 60) u76 76) u102 102),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R (R Z5661 u60 60) u100 100) u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2758,Z6736,Z2758,Z2758⟩,⟨Z3835,(R (R Z7243 u88 88) u104 104),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4240,(R Z7578 u88 88),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5052 u60 60),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z2053 u56 56),Z5964,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 Z3205 126),(R Z6864 u104 104),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4535 u102 102),(R Z7712 u88 88),(R u7 Z344 7)⟩,⟨Z1339,(R Z5320 u48 48),Z1339,Z1339⟩,⟨Z2330,Z6208,Z2330,Z2330⟩,⟨Z3501,Z6974,Z3501,Z3501⟩⟩,⟨⟨Z599,(R (R Z4777 u48 48) u76 76),Z599,Z599⟩,⟨(R u126 Z1533 126),(R Z5456 u102 102),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2623,(R Z6528 u88 88),Z2623,Z2623⟩,⟨Z3679,Z7131,Z3679,Z3679⟩⟩,⟨⟨(R Z888 u20 20),(R (R Z4883 u48 48) u76 76),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1802,(R Z5694 u100 100),Z1802,Z1802⟩,⟨(R u63 Z2842 63),Z6756,(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨(R Z3966 u60 60),Z7272,(R Z3966 u60 60),(R Z3966 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4023 u48 48) u76 76),Z7331,(R u1 Z16 1)⟩,⟨(R u84 Z948 84),Z4943,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1842 u44 44),(R Z5739 u102 102),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6806,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4322 u100 100),Z7612,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5220 u60 60),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6036,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3337,Z6895,Z3337,Z3337⟩⟩,⟨⟨Z440,(R Z4623 u48 48),(R Z7754 u104 104),Z440⟩,⟨Z1381,(R Z5367 u102 102),Z1381,Z1381⟩,⟨(R Z2423 u48 48),Z6354,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3551,Z7006,Z3551,Z3551⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4805 u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u96 (R u80 Z1638 80) 96),Z5499,(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨Z2663,Z6632,Z2663,Z2663⟩,⟨Z3741,Z7176,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4074 u100 100),Z7387,(R u65 Z33 65)⟩,⟨(R (R u84 Z1018 84) u88 88),(R (R Z4991 u100 100) u102 102),(R (R u84 Z1018 84) u88 88),(R (R u84 Z1018 84) u88 88)⟩,⟨Z1923,(R Z5796 u48 48),Z1923,Z1923⟩,⟨(R u121 Z2964 121),(R Z6824 u104 104),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z298 u102 102),Z4384,Z7649,(R Z298 u102 102)⟩,⟨(R (R (R Z1208 u20 20) u32 32) u56 56),(R Z5262 u102 102),(R (R (R Z1208 u20 20) u32 32) u56 56),(R (R (R Z1208 u20 20) u32 32) u56 56)⟩,⟨(R u108 Z2221 108),Z6100,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3388,Z6918,Z3388,Z3388⟩⟩,⟨⟨(R Z488 u76 76),(R Z4687 u60 60),Z7800,(R Z488 u76 76)⟩,⟨(R (R (R Z1420 u20 20) u32 32) u60 60),Z5393,(R (R (R Z1420 u20 20) u32 32) u60 60),(R (R (R Z1420 u20 20) u32 32) u60 60)⟩,⟨(R u121 Z2538 121),Z6416,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3593,Z7041,Z3593,Z3593⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4842 u48 48) u76 76) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1706,Z5561,Z1706,Z1706⟩,⟨(R u120 (R u84 Z2710 84) 120),Z6718,(R u120 (R u84 Z2710 84) 120),(R u120 (R u84 Z2710 84) 120)⟩,⟨Z3800,Z7224,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4199,Z7543,(R u65 Z65 65)⟩,⟨Z1060,Z5021,Z1060,Z1060⟩,⟨(R u7 Z1995 7),(R Z5839 u48 48),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3059 121),Z6847,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4491 u100 100),(R Z7681 u104 104),(R u71 Z325 71)⟩,⟨Z1288,(R Z5293 u48 48),Z1288,Z1288⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z6160,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3446,Z6958,Z3446,Z3446⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z4743 u76 76),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1475,Z5426,Z1475,Z1475⟩,⟨Z2596,Z6484,Z2596,Z2596⟩,⟨Z3649,Z7097,Z3649,Z3649⟩⟩,⟨⟨(R u65 Z845 65),(R Z4862 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,(R (R Z5670 u60 60) u100 100),Z1765,Z1765⟩,⟨Z2767,Z6740,Z2767,Z2767⟩,⟨Z3841,Z7250,Z3841,Z3841⟩⟩⟩,⟨⟨⟨Z141,(R Z4266 u100 100),(R (R Z7583 u88 88) u104 104),Z141⟩,⟨Z1109,Z5198,Z1109,Z1109⟩,⟨(R u57 Z2086 57),Z5984,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3209 126),(R Z6869 u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z387,(R (R Z4546 u60 60) u102 102),(R (R Z7718 u88 88) u104 104),Z387⟩,⟨Z1347,Z5330,Z1347,Z1347⟩,⟨Z2339,Z6224,Z2339,Z2339⟩,⟨Z3517,Z6980,Z3517,Z3517⟩⟩,⟨⟨Z615,(R (R Z4782 u60 60) u76 76),Z615,Z615⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z5460 u102 102),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2637,Z6544,Z2637,Z2637⟩,⟨Z3694,Z7136,Z3694,Z3694⟩⟩,⟨⟨(R u84 Z901 84),(R Z4890 u76 76),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1813 u100 100),(R (R Z5703 u60 60) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u120 Z2854 120),Z6761,(R u120 Z2854 120),(R u120 Z2854 120)⟩,⟨(R Z3984 u76 76),(R Z7278 u104 104),(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4036 u76 76),Z7337,(R u65 Z20 65)⟩,⟨Z969,Z4948,Z969,Z969⟩,⟨Z1885,Z5753,Z1885,Z1885⟩,⟨(R u121 Z2952 121),Z6810,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z263,Z4332,(R Z7618 u104 104),Z263⟩,⟨(R u71 Z1167 71),Z5227,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 Z2175 108),Z6052,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3355,Z6900,Z3355,Z3355⟩⟩,⟨⟨Z456,(R Z4643 u60 60),(R Z7761 u104 104),Z456⟩,⟨Z1387,Z5373,Z1387,Z1387⟩,⟨(R Z2449 u79 79),Z6362,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3568,Z7013,Z3568,Z3568⟩⟩,⟨⟨(R u80 Z681 80),(R (R Z4814 u76 76) u100 100),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R u1 Z1663 1),(R Z5523 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2669,Z6652,Z2669,Z2669⟩,⟨Z3763,Z7182,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4084,Z7495,(R u1 Z37 1)⟩,⟨Z1023,(R Z4998 u100 100),Z1023,Z1023⟩,⟨Z1937,(R Z5805 u60 60),Z1937,Z1937⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6831 u88 88),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4399,Z7659,(R u7 Z306 7)⟩,⟨(R u57 Z1244 57),(R Z5270 u48 48),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 Z2225 108),Z6120,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3417,Z6923,Z3417,Z3417⟩⟩,⟨⟨(R Z492 u76 76),(R Z4702 u60 60),(R Z7810 u104 104),(R Z492 u76 76)⟩,⟨(R u96 (R u84 Z1425 84) 96),(R Z5399 u48 48),(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨(R u121 Z2547 121),Z6428,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3608,Z7046,Z3608,Z3608⟩⟩,⟨⟨(R u80 Z799 80),(R (R (R Z4847 u60 60) u76 76) u100 100),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1723,(R Z5575 u60 60),Z1723,Z1723⟩,⟨(R (R Z2740 u54 54) u61 61),Z6723,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3808,Z7230,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4215,Z7550,(R u65 Z69 65)⟩,⟨Z1074,(R Z5034 u60 60),Z1074,Z1074⟩,⟨(R u71 Z2018 71),(R (R Z5848 u48 48) u60 60),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3119 u128 128),Z6855,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4500 u100 100),(R (R Z7692 u88 88) u104 104),(R u71 Z332 71)⟩,⟨(R Z1312 u58 58),Z5299,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2310,Z6172,Z2310,Z2310⟩,⟨Z3455,Z6963,Z3455,Z3455⟩⟩,⟨⟨Z548,(R (R Z4749 u60 60) u76 76),Z548,Z548⟩,⟨Z1487,(R Z5445 u100 100),Z1487,Z1487⟩,⟨Z2607,(R Z6496 u88 88),Z2607,Z2607⟩,⟨Z3661,(R Z7107 u88 88),Z3661,Z3661⟩⟩,⟨⟨(R u65 Z853 65),(R Z4868 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1771,(R Z5676 u100 100),Z1771,Z1771⟩,⟨(R u126 (R u120 Z2800 120) 126),Z6745,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,⟨Z3868,Z7258,Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z163,Z4275,Z7589,Z163⟩,⟨(R Z1123 u88 88),Z5203,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u121 Z2115 121),Z5996,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u64 (R u63 Z3221 63) 64),(R Z6877 u104 104),(R u64 (R u63 Z3221 63) 64),(R u64 (R u63 Z3221 63) 64)⟩⟩,⟨⟨(R u1 Z404 1),Z4567,Z7735,(R u1 Z404 1)⟩,⟨Z1363,Z5336,Z1363,Z1363⟩,⟨Z2346,Z6248,Z2346,Z2346⟩,⟨Z3524,(R (R Z6987 u88 88) u104 104),Z3524,Z3524⟩⟩,⟨⟨Z625,(R Z4789 u76 76),Z625,Z625⟩,⟨(R u126 Z1546 126),(R Z5471 u60 60),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2647,Z6576,Z2647,Z2647⟩,⟨Z3710,Z7145,Z3710,Z3710⟩⟩,⟨⟨(R u84 Z905 84),Z4921,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1817,(R Z5713 u102 102),Z1817,Z1817⟩,⟨Z2863,Z6767,Z2863,Z2863⟩,⟨(R Z3994 u76 76),(R Z7286 u104 104),(R Z3994 u76 76),(R Z3994 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4010 u76 76),Z7314,(R u1 Z5 1)⟩,⟨(R Z938 u20 20),Z4932,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1825,(R (R Z5725 u48 48) u102 102),Z1825,Z1825⟩,⟨(R (R u120 (R Z2926 u88 88) 120) u128 128),(R Z6774 u104 104),(R (R u120 (R Z2926 u88 88) 120) u128 128),(R (R u120 (R Z2926 u88 88) 120) u128 128)⟩⟩,⟨⟨Z194,Z4291,Z7595,Z194⟩,⟨(R Z1128 u88 88),Z5212,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R u121 Z2125 121),Z6006,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3319,Z6888,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z422 65),Z4590,Z7746,(R u65 Z422 65)⟩,⟨Z1370,(R (R Z5356 u48 48) u100 100),Z1370,Z1370⟩,⟨(R u126 Z2386 126),Z6268,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3533,Z6995,Z3533,Z3533⟩⟩,⟨⟨(R Z649 u79 79),(R Z4794 u76 76),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R Z1574 u32 32),(R Z5481 u48 48),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2656,Z6600,Z2656,Z2656⟩,⟨Z3718,Z7152,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4058,(R Z7357 u104 104),(R u65 Z26 65)⟩,⟨(R u84 Z1005 84),Z4957,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1908,(R (R Z5772 u48 48) u60 60),Z1908,Z1908⟩,⟨(R u121 Z2957 121),Z6817,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z272,Z4352,Z7631,Z272⟩,⟨(R u71 Z1175 71),(R Z5249 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2210 u44 44),Z6062,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3375,(R Z6906 u88 88),Z3375,Z3375⟩⟩,⟨⟨Z472,(R Z4659 u48 48),Z7770,Z472⟩,⟨Z1392,Z5378,Z1392,Z1392⟩,⟨(R u108 (R u80 Z2487 80) 108),Z6390,(R u108 (R u80 Z2487 80) 108),(R u108 (R u80 Z2487 80) 108)⟩,⟨Z3578,(R Z7022 u104 104),Z3578,Z3578⟩⟩,⟨⟨(R u80 Z691 80),(R Z4821 u76 76),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u65 Z1694 65),(R (R Z5540 u60 60) u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2694,(R Z6680 u104 104),Z2694,Z2694⟩,⟨Z3782,Z7208,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4103,Z7524,(R u1 Z42 1)⟩,⟨Z1046,(R Z5006 u102 102),Z1046,Z1046⟩,⟨(R u7 Z1981 7),(R Z5818 u48 48),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3032 57),Z6839,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4415 u60 60),Z7667,(R u7 Z315 7)⟩,⟨(R u121 Z1270 121),Z5279,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2241,Z6130,Z2241,Z2241⟩,⟨Z3428,(R Z6948 u88 88),Z3428,Z3428⟩⟩,⟨⟨Z503,(R Z4716 u60 60),(R Z7826 u104 104),Z503⟩,⟨(R u96 (R u84 Z1438 84) 96),Z5408,(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨Z2560,(R Z6450 u88 88),Z2560,Z2560⟩,⟨Z3620,(R Z7057 u88 88),Z3620,Z3620⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4853 u76 76) u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1746,(R (R (R Z5656 u48 48) u100 100) u102 102),Z1746,Z1746⟩,⟨Z2749,Z6731,Z2749,Z2749⟩,⟨Z3825,(R Z7240 u88 88),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4235,(R Z7573 u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1082,Z5043,Z1082,Z1082⟩,⟨(R Z2024 u104 104),Z5958,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 Z3198 126),Z6861,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4520 u102 102),(R Z7705 u88 88),(R u7 Z338 7)⟩,⟨Z1328,(R Z5315 u100 100),Z1328,Z1328⟩,⟨(R (R Z2320 u46 46) u61 61),Z6196,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3491,Z6970,Z3491,Z3491⟩⟩,⟨⟨(R (R Z569 u16 16) u44 44),(R Z4774 u76 76),(R (R Z569 u16 16) u44 44),(R (R Z569 u16 16) u44 44)⟩,⟨Z1498,(R (R Z5452 u60 60) u100 100),Z1498,Z1498⟩,⟨Z2619,(R (R Z6514 u88 88) u104 104),Z2619,Z2619⟩,⟨Z3674,Z7128,Z3674,Z3674⟩⟩,⟨⟨Z882,(R Z4877 u76 76),Z882,Z882⟩,⟨Z1789,(R (R Z5689 u48 48) u100 100),Z1789,Z1789⟩,⟨(R u126 Z2816 126),(R Z6753 u88 88),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3915,(R Z7267 u104 104),Z3915,Z3915⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4015 u76 76),Z7326,(R u1 Z13 1)⟩,⟨Z943,(R Z4940 u100 100),Z943,Z943⟩,⟨Z1834,(R (R Z5734 u48 48) u102 102),Z1834,Z1834⟩,⟨(R u57 Z2945 57),Z6799,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4307 u60 60),Z7605,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),Z5216,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6020,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3326,Z6892,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z430 65),Z4603,Z7751,(R u65 Z430 65)⟩,⟨Z1376,(R Z5363 u102 102),Z1376,Z1376⟩,⟨(R u63 Z2413 63),Z6284,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3547,Z7000,Z3547,Z3547⟩⟩,⟨⟨Z657,(R (R Z4802 u76 76) u102 102),Z657,Z657⟩,⟨(R (R Z1605 u79 79) u127 127),(R Z5490 u48 48),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨Z2660,(R Z6612 u104 104),Z2660,Z2660⟩,⟨Z3737,(R Z7158 u104 104),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4064,(R Z7372 u104 104),(R u65 Z30 65)⟩,⟨(R u84 Z1012 84),(R Z4964 u60 60),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z1920 u102 102),(R Z5784 u60 60),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u121 Z2961 121),Z6821,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4364 u60 60),Z7645,(R Z295 u102 102)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5258 u102 102),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u108 Z2217 108),(R Z6084 u104 104),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3384,Z6911,Z3384,Z3384⟩⟩,⟨⟨Z485,Z4675,Z7784,Z485⟩,⟨(R (R Z1415 u20 20) u32 32),Z5386,(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨(R u57 Z2512 57),(R Z6408 u88 88),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3587,(R Z7029 u104 104),Z3587,Z3587⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4839 u76 76) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1701 65),Z5554,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u120 Z2703 120),Z6714,(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3787,Z7220,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4116 u60 60),Z7533,(R u65 Z62 65)⟩,⟨Z1053,Z5016,Z1053,Z1053⟩,⟨(R u7 Z1990 7),(R Z5830 u60 60),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3047 121),(R Z6843 u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4478 u100 100),Z7675,(R u71 Z319 71)⟩,⟨(R u121 Z1277 121),(R Z5285 u48 48),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2280 108),Z6144,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3441,Z6952,Z3441,Z3441⟩⟩,⟨⟨Z518,(R (R Z4740 u76 76) u102 102),(R Z7836 u104 104),Z518⟩,⟨(R (R Z1470 u30 30) u61 61),Z5422,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6470,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3644,(R Z7084 u88 88),Z3644,Z3644⟩⟩,⟨⟨(R u1 Z827 1),(R Z4859 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1762 u100 100),(R (R Z5665 u48 48) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2761,(R Z6737 u88 88),Z2761,Z2761⟩,⟨Z3837,(R Z7247 u88 88),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4246 u60 60),(R Z7580 u88 88),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5193,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z2054 u48 48) u56 56),Z5968,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u126 Z3206 126),Z6866,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4536 u102 102),(R (R Z7713 u88 88) u104 104),(R u71 Z361 71)⟩,⟨Z1340,Z5322,Z1340,Z1340⟩,⟨Z2332,Z6212,Z2332,Z2332⟩,⟨Z3503,Z6975,Z3503,Z3503⟩⟩,⟨⟨Z602,(R Z4778 u76 76),Z602,Z602⟩,⟨(R u126 Z1535 126),(R (R Z5457 u48 48) u102 102),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2632,Z6536,Z2632,Z2632⟩,⟨Z3689,(R Z7132 u104 104),Z3689,Z3689⟩⟩,⟨⟨(R u84 Z891 84),(R (R Z4884 u48 48) u76 76),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1803,(R (R Z5696 u60 60) u100 100),Z1803,Z1803⟩,⟨(R u63 Z2843 63),Z6757,(R u63 Z2843 63),(R u63 Z2843 63)⟩,⟨(R Z3974 u76 76),(R Z7273 u104 104),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4026 u76 76),(R Z7332 u88 88),(R u1 Z17 1)⟩,⟨(R u84 Z950 84),(R Z4945 u48 48),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1871,(R (R Z5741 u60 60) u102 102),Z1871,Z1871⟩,⟨(R u121 Z2949 121),(R Z6807 u88 88),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4323 u100 100),(R Z7613 u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5223 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 Z2164 108),Z6040,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3351,(R Z6896 u104 104),Z3351,Z3351⟩⟩,⟨⟨Z452,(R Z4624 u48 48),Z7756,Z452⟩,⟨Z1384,(R Z5368 u102 102),Z1384,Z1384⟩,⟨Z2428,Z6356,Z2428,Z2428⟩,⟨Z3563,Z7009,Z3563,Z3563⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z4807 u76 76),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u96 (R u80 Z1644 80) 96),(R Z5501 u60 60),(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨Z2664,(R Z6634 u104 104),Z2664,Z2664⟩,⟨Z3754,Z7178,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4076 u100 100),(R Z7391 u104 104),(R u65 Z34 65)⟩,⟨(R (R u84 Z1019 84) u88 88),(R Z4992 u100 100),(R (R u84 Z1019 84) u88 88),(R (R u84 Z1019 84) u88 88)⟩,⟨Z1925,(R Z5797 u48 48),Z1925,Z1925⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6826,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z302 7),Z4388,Z7650,(R u7 Z302 7)⟩,⟨Z1235,(R Z5263 u102 102),Z1235,Z1235⟩,⟨(R u108 Z2222 108),Z6104,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3390,Z6919,Z3390,Z3390⟩⟩,⟨⟨(R Z489 u76 76),(R Z4688 u60 60),Z7801,(R Z489 u76 76)⟩,⟨(R u96 Z1421 96),(R Z5395 u60 60),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u121 Z2541 121),Z6418,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3594,Z7043,Z3594,Z3594⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4843 u76 76) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1712,Z5562,Z1712,Z1712⟩,⟨Z2719,Z6719,Z2719,Z2719⟩,⟨Z3801,(R Z7227 u88 88),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4207 u100 100),Z7545,(R u65 Z66 65)⟩,⟨Z1070,(R Z5022 u48 48),Z1070,Z1070⟩,⟨(R u7 Z1996 7),(R (R Z5841 u48 48) u60 60),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3060 121),Z6849,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4494 u100 100),(R Z7689 u88 88),(R u71 Z326 71)⟩,⟨Z1302,(R Z5294 u48 48),Z1302,Z1302⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z6162,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3447,Z6959,Z3447,Z3447⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z4745 u76 76),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1476,(R Z5429 u60 60),Z1476,Z1476⟩,⟨Z2598,Z6488,Z2598,Z2598⟩,⟨Z3651,Z7101,Z3651,Z3651⟩⟩,⟨⟨(R u65 Z847 65),(R Z4863 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1766,(R Z5672 u100 100),Z1766,Z1766⟩,⟨Z2769,Z6741,Z2769,Z2769⟩,⟨Z3854,(R Z7252 u104 104),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z156,(R Z4267 u100 100),(R Z7585 u88 88),Z156⟩,⟨Z1112,Z5199,Z1112,Z1112⟩,⟨(R u57 Z2089 57),(R Z5988 u88 88),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6871,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4547 u60 60) u102 102),(R Z7720 u88 88),(R u1 Z389 1)⟩,⟨Z1349,Z5331,Z1349,Z1349⟩,⟨Z2342,Z6232,Z2342,Z2342⟩,⟨Z3519,Z6981,Z3519,Z3519⟩⟩,⟨⟨Z618,(R Z4784 u76 76),Z618,Z618⟩,⟨(R u126 (R u96 Z1542 96) 126),(R (R Z5462 u60 60) u102 102),(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨Z2642,Z6548,Z2642,Z2642⟩,⟨Z3696,Z7137,Z3696,Z3696⟩⟩,⟨⟨(R u84 Z902 84),(R (R Z4892 u60 60) u76 76),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1814 u100 100),(R (R Z5710 u48 48) u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u120 Z2855 120),Z6762,(R u120 Z2855 120),(R u120 Z2855 120)⟩,⟨(R Z3986 u76 76),Z7280,(R Z3986 u76 76),(R Z3986 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4041 u60 60) u76 76),(R Z7338 u104 104),(R u65 Z21 65)⟩,⟨(R u84 Z998 84),(R Z4950 u60 60),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1888,(R Z5761 u48 48),Z1888,Z1888⟩,⟨(R u121 Z2953 121),Z6811,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z267,Z4340,Z7620,Z267⟩,⟨(R u71 Z1169 71),Z5231,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 Z2177 108),Z6054,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3357,Z6901,Z3357,Z3357⟩⟩,⟨⟨Z459,(R Z4644 u60 60),(R Z7762 u104 104),Z459⟩,⟨Z1388,Z5374,Z1388,Z1388⟩,⟨(R (R Z2450 u79 79) u127 127),Z6368,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3569,Z7014,Z3569,Z3569⟩⟩,⟨⟨(R u80 Z682 80),(R Z4816 u76 76),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u1 Z1666 1),(R Z5524 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2687 u56 56) u60 60),(R Z6656 u104 104),(R (R Z2687 u56 56) u60 60),(R (R Z2687 u56 56) u60 60)⟩,⟨Z3775,(R Z7183 u104 104),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4086,Z7502,(R u1 Z38 1)⟩,⟨Z1027,(R (R Z5000 u60 60) u100 100),Z1027,Z1027⟩,⟨(R (R Z1945 u46 46) u54 54),Z5807,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z3018,(R Z6832 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z308 7),Z4403,Z7660,(R u7 Z308 7)⟩,⟨(R u57 Z1248 57),Z5271,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2226,Z6122,Z2226,Z2226⟩,⟨Z3422,Z6925,Z3422,Z3422⟩⟩,⟨⟨Z493,(R Z4703 u60 60),(R Z7818 u104 104),Z493⟩,⟨(R u96 Z1427 96),(R (R Z5401 u48 48) u60 60),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u121 Z2548 121),(R Z6430 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3609,Z7047,Z3609,Z3609⟩⟩,⟨⟨(R u96 (R u80 Z800 80) 96),(R (R Z4849 u76 76) u102 102),(R u96 (R u80 Z800 80) 96),(R u96 (R u80 Z800 80) 96)⟩,⟨Z1724,(R Z5579 u60 60),Z1724,Z1724⟩,⟨(R (R Z2741 u54 54) u61 61),Z6724,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3809,Z7231,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4216,(R Z7567 u88 88),(R u65 Z70 65)⟩,⟨Z1075,(R Z5036 u48 48),Z1075,Z1075⟩,⟨(R u71 Z2019 71),(R Z5855 u60 60),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6856,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z4506 u60 60) u100 100),(R Z7694 u88 88),(R (R u71 Z333 71) u79 79)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5301 u60 60),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2313,Z6180,Z2313,Z2313⟩,⟨Z3456,Z6964,Z3456,Z3456⟩⟩,⟨⟨Z549,(R Z4768 u76 76),Z549,Z549⟩,⟨Z1490,(R (R Z5447 u48 48) u100 100),Z1490,Z1490⟩,⟨Z2608,(R Z6500 u88 88),Z2608,Z2608⟩,⟨Z3663,Z7108,Z3663,Z3663⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4869 u48 48) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1773,(R (R Z5678 u60 60) u100 100),Z1773,Z1773⟩,⟨(R u126 Z2803 126),Z6746,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3875,Z7259,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4276,Z7590,(R Z164 u20 20)⟩,⟨(R Z1124 u88 88),Z5204,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R u121 Z2117 121),Z5998,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u63 Z3231 63),Z6881,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u1 Z405 1),Z4571,Z7738,(R u1 Z405 1)⟩,⟨Z1364,(R Z5338 u60 60),Z1364,Z1364⟩,⟨Z2347,(R Z6252 u88 88),Z2347,Z2347⟩,⟨Z3527,(R Z6989 u88 88),Z3527,Z3527⟩⟩,⟨⟨Z635,(R Z4790 u76 76),Z635,Z635⟩,⟨Z1553,Z5473,Z1553,Z1553⟩,⟨Z2649,Z6580,Z2649,Z2649⟩,⟨Z3712,Z7146,Z3712,Z3712⟩⟩,⟨⟨Z910,(R Z4925 u100 100),Z910,Z910⟩,⟨Z1819,(R (R Z5715 u60 60) u102 102),Z1819,Z1819⟩,⟨Z2864,Z6769,Z2864,Z2864⟩,⟨(R Z3996 u76 76),Z7290,(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4011 u76 76),Z7320,(R u1 Z6 1)⟩,⟨(R Z940 u20 20),Z4933,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1828,(R (R Z5730 u60 60) u102 102),Z1828,Z1828⟩,⟨(R (R u120 (R (R Z2928 u88 88) u104 104) 120) u128 128),Z6794,(R (R u120 (R (R Z2928 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2928 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4295,Z7596,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1129,Z5213,Z1129,Z1129⟩,⟨(R u121 Z2126 121),Z6008,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3321,Z6889,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z424 65),Z4592,Z7747,(R u65 Z424 65)⟩,⟨Z1372,(R Z5357 u100 100),Z1372,Z1372⟩,⟨(R u126 Z2390 126),Z6270,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3534,(R Z6996 u104 104),Z3534,Z3534⟩⟩,⟨⟨Z650,(R Z4795 u76 76),Z650,Z650⟩,⟨(R u96 Z1580 96),(R Z5486 u60 60),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2657,Z6602,Z2657,Z2657⟩,⟨Z3722,(R Z7153 u104 104),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4059,Z7359,(R u65 Z27 65)⟩,⟨(R u84 Z1006 84),Z4960,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1911,Z5775,Z1911,Z1911⟩,⟨(R u121 Z2958 121),(R Z6818 u88 88),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z285,Z4356,(R Z7633 u88 88),Z285⟩,⟨(R Z1177 u88 88),(R (R Z5251 u48 48) u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2212 u44 44),Z6068,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3378,Z6907,Z3378,Z3378⟩⟩,⟨⟨Z476,(R (R Z4666 u48 48) u60 60),Z7776,Z476⟩,⟨Z1393,(R Z5380 u60 60),Z1393,Z1393⟩,⟨(R u108 (R u80 Z2493 80) 108),Z6392,(R u108 (R u80 Z2493 80) 108),(R u108 (R u80 Z2493 80) 108)⟩,⟨Z3581,Z7024,Z3581,Z3581⟩⟩,⟨⟨(R u80 Z692 80),(R Z4822 u76 76),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u65 Z1695 65),(R Z5549 u60 60),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u120 Z2697 120),(R Z6684 u104 104),(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3783,Z7215,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4108,Z7525,(R u1 Z43 1)⟩,⟨Z1047,(R (R Z5010 u60 60) u102 102),Z1047,Z1047⟩,⟨(R u7 Z1984 7),(R Z5819 u48 48),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3033 57),Z6840,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4416 u60 60),(R Z7668 u104 104),(R u7 Z316 7)⟩,⟨(R u121 Z1271 121),Z5280,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2269 108),Z6132,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3430,Z6949,Z3430,Z3430⟩⟩,⟨⟨Z514,(R Z4734 u76 76),Z7830,Z514⟩,⟨Z1447,(R Z5410 u60 60),Z1447,Z1447⟩,⟨Z2576,(R Z6452 u88 88),Z2576,Z2576⟩,⟨Z3633,Z7058,Z3633,Z3633⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4854 u76 76) u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5658 u100 100) u102 102),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2755,Z6732,Z2755,Z2755⟩,⟨Z3830,(R Z7241 u88 88),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4236,Z7575,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1088,(R Z5045 u60 60),Z1088,Z1088⟩,⟨Z2031,Z5960,Z2031,Z2031⟩,⟨(R u126 Z3199 126),Z6862,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4524 u102 102),(R Z7706 u88 88),(R u7 Z340 7)⟩,⟨Z1336,Z5317,Z1336,Z1336⟩,⟨Z2323,Z6200,Z2323,Z2323⟩,⟨Z3498,Z6972,Z3498,Z3498⟩⟩,⟨⟨(R Z570 u44 44),(R Z4775 u76 76),(R Z570 u44 44),(R Z570 u44 44)⟩,⟨Z1499,(R Z5454 u102 102),Z1499,Z1499⟩,⟨Z2620,(R (R Z6516 u88 88) u104 104),Z2620,Z2620⟩,⟨Z3675,Z7129,Z3675,Z3675⟩⟩,⟨⟨(R Z885 u20 20),(R Z4879 u76 76),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1790,(R (R (R Z5691 u48 48) u60 60) u100 100),Z1790,Z1790⟩,⟨Z2825,Z6754,Z2825,Z2825⟩,⟨(R Z3927 u100 100),Z7269,(R Z3927 u100 100),(R Z3927 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4020 u76 76),(R Z7327 u104 104),(R u1 Z14 1)⟩,⟨(R u84 Z945 84),(R Z4941 u102 102),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1837,(R (R (R Z5736 u48 48) u60 60) u102 102),Z1837,Z1837⟩,⟨(R u57 Z2946 57),Z6800,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4308 u60 60),(R Z7607 u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1139 7),Z5217,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6030,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3328,Z6893,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z431 65),Z4608,Z7752,(R u65 Z431 65)⟩,⟨Z1378,(R Z5364 u102 102),Z1378,Z1378⟩,⟨(R u63 Z2415 63),Z6292,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3548,Z7001,Z3548,Z3548⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z4803 u76 76),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u96 Z1633 96),(R (R Z5492 u48 48) u60 60),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2661,Z6618,Z2661,Z2661⟩,⟨Z3738,(R Z7164 u104 104),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4067,Z7377,(R u65 Z31 65)⟩,⟨(R u84 Z1016 84),(R Z4972 u48 48),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1921 u102 102),Z5790,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u121 Z2962 121),Z6822,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4376 u100 100),Z7646,(R Z296 u102 102)⟩,⟨(R (R Z1206 u32 32) u56 56),(R Z5260 u102 102),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u108 Z2219 108),Z6090,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3385,(R Z6912 u104 104),Z3385,Z3385⟩⟩,⟨⟨Z486,Z4679,Z7797,Z486⟩,⟨(R (R (R Z1416 u20 20) u32 32) u60 60),(R Z5388 u60 60),(R (R (R Z1416 u20 20) u32 32) u60 60),(R (R (R Z1416 u20 20) u32 32) u60 60)⟩,⟨(R u57 Z2518 57),Z6410,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3589,Z7037,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4840 u76 76) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1703 65),(R Z5557 u60 60),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u120 (R u84 Z2705 84) 120),Z6715,(R u120 (R u84 Z2705 84) 120),(R u120 (R u84 Z2705 84) 120)⟩,⟨Z3789,Z7221,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4191,Z7539,(R u65 Z63 65)⟩,⟨Z1054,Z5017,Z1054,Z1054⟩,⟨(R u7 Z1992 7),(R Z5833 u60 60),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3048 121),Z6845,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4484 u100 100),Z7676,(R u71 Z321 71)⟩,⟨(R u121 Z1279 121),(R Z5290 u60 60),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6148,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3443,Z6953,Z3443,Z3443⟩⟩,⟨⟨Z519,(R Z4741 u76 76),Z519,Z519⟩,⟨(R (R Z1471 u30 30) u61 61),Z5423,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6472,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3645,Z7085,Z3645,Z3645⟩⟩,⟨⟨(R u65 Z840 65),(R Z4860 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1763 u102 102),(R Z5666 u100 100),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2764,Z6738,Z2764,Z2764⟩,⟨Z3839,Z7248,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4247 u60 60),(R Z7581 u88 88),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1107,(R Z5196 u100 100),Z1107,Z1107⟩,⟨(R (R Z2055 u48 48) u56 56),Z5976,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u126 Z3207 126),Z6867,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4539 u102 102),(R Z7715 u88 88),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1341,Z5323,Z1341,Z1341⟩,⟨Z2334,(R Z6214 u104 104),Z2334,Z2334⟩,⟨Z3505,Z6976,Z3505,Z3505⟩⟩,⟨⟨Z609,(R Z4779 u76 76),Z609,Z609⟩,⟨(R u126 Z1536 126),(R Z5458 u102 102),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2634,Z6538,Z2634,Z2634⟩,⟨Z3690,Z7134,Z3690,Z3690⟩⟩,⟨⟨(R u84 Z892 84),(R (R Z4885 u48 48) u76 76),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1805,(R Z5698 u100 100),Z1805,Z1805⟩,⟨(R Z2848 u56 56),Z6758,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨(R Z3975 u76 76),Z7275,(R Z3975 u76 76),(R Z3975 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4030 u76 76),Z7335,(R u1 Z18 1)⟩,⟨(R u84 Z952 84),Z4946,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1874,(R (R Z5745 u60 60) u102 102),Z1874,Z1874⟩,⟨(R u121 Z2950 121),Z6808,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z247,(R Z4328 u102 102),Z7615,Z247⟩,⟨(R u7 Z1148 7),(R Z5224 u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 Z2166 108),Z6046,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3352,Z6898,Z3352,Z3352⟩⟩,⟨⟨Z453,Z4631,Z7758,Z453⟩,⟨Z1385,(R Z5369 u102 102),Z1385,Z1385⟩,⟨Z2429,(R Z6358 u88 88),Z2429,Z2429⟩,⟨Z3564,Z7010,Z3564,Z3564⟩⟩,⟨⟨(R u80 Z679 80),(R Z4808 u76 76),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R (R u96 (R Z1654 u88 88) 96) u128 128),(R Z5504 u60 60),(R (R u96 (R Z1654 u88 88) 96) u128 128),(R (R u96 (R Z1654 u88 88) 96) u128 128)⟩,⟨Z2665,(R Z6636 u104 104),Z2665,Z2665⟩,⟨Z3756,Z7180,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z35,Z4082,Z7491,Z35⟩,⟨(R (R u84 Z1021 84) u88 88),(R (R Z4995 u48 48) u100 100),(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨Z1928,(R Z5798 u48 48),Z1928,Z1928⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6828,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4392,Z7651,(R u7 Z304 7)⟩,⟨(R u57 Z1239 57),(R Z5264 u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2223 108),Z6108,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3413,Z6920,Z3413,Z3413⟩⟩,⟨⟨(R Z490 u76 76),Z4695,Z7802,(R Z490 u76 76)⟩,⟨(R u84 Z1422 84),(R Z5397 u48 48),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 Z2542 121),Z6420,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3595,Z7044,Z3595,Z3595⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4844 u76 76) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1717,(R Z5564 u60 60),Z1717,Z1717⟩,⟨Z2735,(R Z6720 u88 88),Z2735,Z2735⟩,⟨Z3805,Z7228,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4208 u100 100),(R Z7547 u104 104),(R u65 Z67 65)⟩,⟨Z1072,(R Z5027 u60 60),Z1072,Z1072⟩,⟨(R u7 Z1997 7),(R Z5843 u48 48),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3069 u127 127),Z6850,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4495 u100 100),(R Z7690 u88 88),(R u71 Z328 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5296 u48 48) u60 60),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2295,Z6164,Z2295,Z2295⟩,⟨Z3451,(R Z6960 u88 88),Z3451,Z3451⟩⟩,⟨⟨(R Z543 u76 76),(R Z4746 u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1484,(R (R Z5443 u100 100) u102 102),Z1484,Z1484⟩,⟨Z2599,Z6492,Z2599,Z2599⟩,⟨Z3653,(R Z7102 u104 104),Z3653,Z3653⟩⟩,⟨⟨(R u65 Z849 65),(R Z4864 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1768,(R Z5674 u100 100),Z1768,Z1768⟩,⟨Z2770,Z6742,Z2770,Z2770⟩,⟨Z3861,Z7254,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z159,(R Z4271 u102 102),(R Z7587 u88 88),Z159⟩,⟨Z1119,(R Z5201 u48 48),Z1119,Z1119⟩,⟨(R u57 Z2095 57),Z5990,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u64 (R u63 Z3219 63) 64),(R Z6875 u104 104),(R u64 (R u63 Z3219 63) 64),(R u64 (R u63 Z3219 63) 64)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4548 u60 60) u102 102),(R Z7722 u88 88),(R u1 Z392 1)⟩,⟨Z1353,(R Z5333 u48 48),Z1353,Z1353⟩,⟨Z2344,Z6240,Z2344,Z2344⟩,⟨Z3521,(R Z6982 u88 88),Z3521,Z3521⟩⟩,⟨⟨Z620,(R (R Z4787 u76 76) u100 100),Z620,Z620⟩,⟨(R u126 Z1544 126),(R Z5466 u48 48),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2645,(R Z6550 u104 104),Z2645,Z2645⟩,⟨Z3707,Z7139,Z3707,Z3707⟩⟩,⟨⟨(R u84 Z903 84),(R (R Z4896 u60 60) u76 76),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1815 u100 100),(R Z5711 u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u120 Z2857 120),Z6763,(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨(R Z3988 u76 76),(R Z7284 u104 104),(R Z3988 u76 76),(R Z3988 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4042 u60 60) u76 76),(R Z7347 u88 88),(R u65 Z22 65)⟩,⟨(R u84 Z999 84),(R Z4954 u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1893,(R Z5766 u60 60),Z1893,Z1893⟩,⟨(R u121 Z2954 121),Z6812,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z268,(R Z4342 u48 48),Z7622,Z268⟩,⟨(R u71 Z1171 71),(R Z5233 u60 60),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2187,Z6056,Z2187,Z2187⟩,⟨Z3359,Z6903,Z3359,Z3359⟩⟩,⟨⟨Z461,(R Z4650 u48 48),Z7766,Z461⟩,⟨Z1389,(R Z5375 u48 48),Z1389,Z1389⟩,⟨(R (R Z2451 u79 79) u127 127),Z6370,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3570,Z7015,Z3570,Z3570⟩⟩,⟨⟨Z683,(R Z4817 u76 76),Z683,Z683⟩,⟨(R u1 Z1672 1),(R Z5526 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2689 u20 20) u56 56),Z6664,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,⟨Z3776,Z7185,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4088,Z7506,(R u1 Z39 1)⟩,⟨Z1032,(R Z5002 u102 102),Z1032,Z1032⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5809 u60 60),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6833 u88 88),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z309 7),Z4404,Z7661,(R u7 Z309 7)⟩,⟨(R u57 Z1254 57),Z5273,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2233,Z6124,Z2233,Z2233⟩,⟨Z3424,Z6926,Z3424,Z3424⟩⟩,⟨⟨Z496,(R Z4704 u60 60),Z7822,Z496⟩,⟨(R u96 (R u84 Z1431 84) 96),Z5403,(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨(R u121 Z2550 121),(R Z6432 u104 104),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3610,(R Z7048 u104 104),Z3610,Z3610⟩⟩,⟨⟨(R u96 (R u80 Z804 80) 96),(R (R Z4850 u76 76) u102 102),(R u96 (R u80 Z804 80) 96),(R u96 (R u80 Z804 80) 96)⟩,⟨Z1726,(R Z5582 u60 60),Z1726,Z1726⟩,⟨(R (R Z2743 u54 54) u61 61),Z6725,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3821,Z7232,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4217,Z7568,(R u65 Z71 65)⟩,⟨Z1076,(R Z5037 u48 48),Z1076,Z1076⟩,⟨(R u71 Z2021 71),(R Z5858 u60 60),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6857,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z334,(R (R Z4508 u60 60) u100 100),(R Z7695 u88 88),Z334⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5305 u60 60),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6184,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3458,Z6965,Z3458,Z3458⟩⟩,⟨⟨Z554,(R Z4769 u76 76),Z554,Z554⟩,⟨Z1495,(R Z5448 u100 100),Z1495,Z1495⟩,⟨Z2611,(R Z6502 u88 88),Z2611,Z2611⟩,⟨Z3665,Z7112,Z3665,Z3665⟩⟩,⟨⟨(R u65 Z856 65),(R Z4872 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1777,(R (R Z5680 u48 48) u100 100),Z1777,Z1777⟩,⟨(R u126 Z2807 126),Z6748,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3880,Z7262,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4278,Z7591,(R Z166 u20 20)⟩,⟨(R Z1125 u88 88),(R Z5206 u60 60),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u121 Z2119 121),Z6000,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z6884,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u65 Z415 65),Z4576,Z7741,(R u65 Z415 65)⟩,⟨Z1365,(R (R Z5352 u100 100) u102 102),Z1365,Z1365⟩,⟨(R u126 Z2377 126),Z6256,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3528,(R Z6991 u88 88),Z3528,Z3528⟩⟩,⟨⟨Z644,(R Z4791 u76 76),Z644,Z644⟩,⟨Z1564,(R Z5474 u48 48),Z1564,Z1564⟩,⟨Z2651,(R Z6582 u104 104),Z2651,Z2651⟩,⟨Z3713,(R Z7147 u104 104),Z3713,Z3713⟩⟩,⟨⟨Z915,Z4927,Z915,Z915⟩,⟨Z1821,(R (R Z5718 u48 48) u102 102),Z1821,Z1821⟩,⟨(R Z2877 u127 127),Z6771,(R Z2877 u127 127),(R Z2877 u127 127)⟩,⟨(R (R Z4002 u76 76) u100 100),Z7291,(R (R Z4002 u76 76) u100 100),(R (R Z4002 u76 76) u100 100)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4012 u76 76),Z7322,(R u1 Z7 1)⟩,⟨(R Z941 u20 20),(R Z4935 u60 60),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1830,(R (R Z5732 u48 48) u102 102),Z1830,Z1830⟩,⟨(R (R u120 (R (R Z2929 u88 88) u104 104) 120) u128 128),(R Z6795 u88 88),(R (R u120 (R (R Z2929 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2929 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4299,Z7599,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),Z5214,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2128 121),(R Z6010 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3322,(R Z6890 u88 88),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z427 65),(R Z4595 u48 48),Z7748,(R u65 Z427 65)⟩,⟨Z1373,(R Z5359 u100 100),Z1373,Z1373⟩,⟨(R u126 Z2393 126),Z6272,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3545,Z6998,Z3545,Z3545⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4797 u60 60) u76 76),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u96 Z1581 96),(R Z5488 u48 48),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2658,Z6604,Z2658,Z2658⟩,⟨Z3733,Z7155,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4060,Z7364,(R u65 Z28 65)⟩,⟨(R u84 Z1010 84),Z4961,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1914,(R Z5777 u60 60),Z1914,Z1914⟩,⟨(R u121 Z2959 121),Z6819,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z290,(R Z4362 u60 60),(R Z7637 u88 88),Z290⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z5252 u100 100),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R Z2213 u44 44),Z6078,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3380,Z6909,Z3380,Z3380⟩⟩,⟨⟨Z483,(R (R Z4667 u48 48) u60 60),(R Z7777 u104 104),Z483⟩,⟨Z1394,(R Z5383 u48 48),Z1394,Z1394⟩,⟨Z2507,Z6400,Z2507,Z2507⟩,⟨Z3583,Z7025,Z3583,Z3583⟩⟩,⟨⟨(R u80 Z693 80),(R (R Z4824 u60 60) u76 76),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u65 Z1698 65),Z5551,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 (R u84 Z2699 84) 120),(R Z6688 u104 104),(R u120 (R u84 Z2699 84) 120),(R u120 (R u84 Z2699 84) 120)⟩,⟨Z3784,Z7217,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4114 u60 60),(R Z7526 u104 104),(R u1 Z44 1)⟩,⟨Z1049,(R Z5014 u48 48),Z1049,Z1049⟩,⟨(R u7 Z1986 7),(R (R Z5821 u48 48) u60 60),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3034 57),Z6841,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4472 u100 100) u102 102),Z7671,(R u7 Z317 7)⟩,⟨(R u121 Z1274 121),Z5281,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 Z2271 108),Z6136,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3433,Z6950,Z3433,Z3433⟩⟩,⟨⟨Z515,(R Z4736 u76 76),Z7831,Z515⟩,⟨Z1461,(R Z5413 u60 60),Z1461,Z1461⟩,⟨(R (R Z2581 u54 54) u58 58),Z6460,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3635,Z7062,Z3635,Z3635⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4855 u76 76) u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5659 u100 100) u102 102),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2757,Z6735,Z2757,Z2757⟩,⟨Z3833,(R Z7242 u88 88),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4239,Z7577,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5049 u60 60),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2052 u48 48),Z5962,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u126 Z3204 126),Z6863,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4531 u102 102),(R (R Z7707 u88 88) u104 104),(R u7 Z341 7)⟩,⟨Z1337,Z5318,Z1337,Z1337⟩,⟨Z2325,Z6202,Z2325,Z2325⟩,⟨Z3500,Z6973,Z3500,Z3500⟩⟩,⟨⟨(R (R Z571 u16 16) u44 44),(R Z4776 u76 76),(R (R Z571 u16 16) u44 44),(R (R Z571 u16 16) u44 44)⟩,⟨(R u126 (R u96 Z1530 96) 126),(R Z5455 u102 102),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2622,(R Z6524 u88 88),Z2622,Z2622⟩,⟨Z3677,Z7130,Z3677,Z3677⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z4881 u60 60) u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1791,(R Z5693 u100 100),Z1791,Z1791⟩,⟨(R u63 Z2836 63),Z6755,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3939,Z7270,Z3939,Z3939⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4022 u48 48) u76 76),Z7329,(R u1 Z15 1)⟩,⟨(R u84 Z947 84),Z4942,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1839 u44 44),(R Z5738 u102 102),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u57 Z2947 57),Z6803,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4316,Z7609,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),Z5218,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6032,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3331,Z6894,Z3331,Z3331⟩⟩,⟨⟨Z436,(R Z4616 u60 60),Z7753,Z436⟩,⟨Z1379,(R (R Z5366 u48 48) u102 102),Z1379,Z1379⟩,⟨(R u63 Z2420 63),Z6352,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3550,Z7003,Z3550,Z3550⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z4804 u76 76),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u96 (R u80 Z1635 80) 96),(R Z5497 u60 60),(R u96 (R u80 Z1635 80) 96),(R u96 (R u80 Z1635 80) 96)⟩,⟨Z2662,Z6620,Z2662,Z2662⟩,⟨Z3739,(R Z7165 u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4068,Z7385,(R u65 Z32 65)⟩,⟨(R (R u84 Z1017 84) u88 88),(R Z4977 u60 60),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨(R Z1922 u102 102),Z5792,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u121 Z2963 121),Z6823,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z297 u102 102),Z4383,(R Z7647 u104 104),(R Z297 u102 102)⟩,⟨(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R Z5261 u48 48) u102 102),(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R (R Z1207 u20 20) u32 32) u56 56)⟩,⟨(R u108 Z2220 108),Z6092,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3386,Z6914,Z3386,Z3386⟩⟩,⟨⟨(R Z487 u76 76),(R Z4686 u60 60),(R Z7798 u104 104),(R Z487 u76 76)⟩,⟨(R (R (R Z1419 u20 20) u32 32) u60 60),(R Z5390 u48 48),(R (R (R Z1419 u20 20) u32 32) u60 60),(R (R (R Z1419 u20 20) u32 32) u60 60)⟩,⟨(R u121 Z2535 121),Z6412,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3591,Z7040,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4841 u76 76) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1704 65),(R Z5559 u48 48),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u84 Z2707 84),Z6717,(R u84 Z2707 84),(R u84 Z2707 84)⟩,⟨Z3799,(R Z7222 u104 104),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4196,(R Z7541 u104 104),(R u65 Z64 65)⟩,⟨Z1058,(R Z5019 u60 60),Z1058,Z1058⟩,⟨(R u7 Z1993 7),(R Z5838 u48 48),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3058 121),Z6846,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4486 u48 48) u100 100),Z7677,(R u71 Z322 71)⟩,⟨(R u121 Z1280 121),(R Z5292 u48 48),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z6152 u104 104),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3445,Z6956,Z3445,Z3445⟩⟩,⟨⟨Z535,(R Z4742 u76 76),Z535,Z535⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5424 u48 48),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2590,(R Z6476 u104 104),Z2590,Z2590⟩,⟨Z3647,Z7089,Z3647,Z3647⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4861 u48 48) u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1764 u100 100) u102 102),(R Z5668 u100 100),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨Z2766,Z6739,Z2766,Z2766⟩,⟨Z3840,Z7249,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4248 u60 60),(R Z7582 u88 88),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1108,(R Z5197 u102 102),Z1108,Z1108⟩,⟨Z2083,Z5980,Z2083,Z2083⟩,⟨(R u126 Z3208 126),Z6868,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4540 u102 102),(R Z7716 u88 88),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1346,(R Z5325 u60 60),Z1346,Z1346⟩,⟨Z2336,(R Z6216 u104 104),Z2336,Z2336⟩,⟨Z3506,(R Z6977 u104 104),Z3506,Z3506⟩⟩,⟨⟨Z612,(R Z4780 u76 76),Z612,Z612⟩,⟨(R u126 (R u96 Z1539 96) 126),(R Z5459 u102 102),(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨Z2635,Z6542,Z2635,Z2635⟩,⟨Z3691,Z7135,Z3691,Z3691⟩⟩,⟨⟨Z899,(R (R (R Z4887 u48 48) u60 60) u76 76),Z899,Z899⟩,⟨Z1808,(R (R Z5700 u60 60) u100 100),Z1808,Z1808⟩,⟨(R u120 Z2852 120),(R Z6759 u104 104),(R u120 Z2852 120),(R u120 Z2852 120)⟩,⟨(R Z3976 u76 76),Z7276,(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4031 u76 76),Z7336,(R u65 Z19 65)⟩,⟨Z958,Z4947,Z958,Z958⟩,⟨Z1879,(R (R Z5748 u60 60) u102 102),Z1879,Z1879⟩,⟨(R u121 Z2951 121),Z6809,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z262,Z4331,Z7616,Z262⟩,⟨(R u7 Z1149 7),Z5226,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 Z2173 108),Z6048,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3353,Z6899,Z3353,Z3353⟩⟩,⟨⟨Z454,Z4636,(R Z7760 u104 104),Z454⟩,⟨Z1386,(R (R Z5371 u60 60) u102 102),Z1386,Z1386⟩,⟨Z2438,(R Z6360 u88 88),Z2438,Z2438⟩,⟨Z3566,(R Z7011 u104 104),Z3566,Z3566⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z4811 u60 60) u76 76),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1659,(R (R Z5521 u100 100) u102 102),Z1659,Z1659⟩,⟨Z2666,Z6644,Z2666,Z2666⟩,⟨Z3757,Z7181,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4083,Z7493,(R u1 Z36 1)⟩,⟨(R (R u84 Z1022 84) u88 88),(R Z4996 u100 100),(R (R u84 Z1022 84) u88 88),(R (R u84 Z1022 84) u88 88)⟩,⟨Z1931,(R (R Z5800 u48 48) u60 60),Z1931,Z1931⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6829 u88 88),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4396 u48 48),Z7654,(R u7 Z305 7)⟩,⟨(R u57 Z1242 57),(R (R Z5266 u60 60) u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2224 108),Z6114,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3415,Z6922,Z3415,Z3415⟩⟩,⟨⟨Z491,Z4696,(R Z7809 u104 104),Z491⟩,⟨Z1424,(R Z5398 u48 48),Z1424,Z1424⟩,⟨(R u121 Z2544 121),Z6424,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3596,Z7045,Z3596,Z3596⟩⟩,⟨⟨(R u96 (R u80 Z798 80) 96),(R (R Z4845 u76 76) u100 100),(R u96 (R u80 Z798 80) 96),(R u96 (R u80 Z798 80) 96)⟩,⟨Z1720,(R (R Z5570 u48 48) u60 60),Z1720,Z1720⟩,⟨Z2738,Z6721,Z2738,Z2738⟩,⟨Z3806,Z7229,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4211 u102 102),Z7549,(R u65 Z68 65)⟩,⟨Z1073,(R Z5029 u48 48),Z1073,Z1073⟩,⟨(R u71 Z2016 71),(R (R Z5845 u48 48) u60 60),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u108 Z3117 108),Z6853,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4499 u100 100),(R Z7691 u88 88),(R u71 Z329 71)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5298,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2308,Z6168,Z2308,Z2308⟩,⟨Z3454,Z6961,Z3454,Z3454⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R Z4747 u76 76),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨Z1485,(R Z5444 u100 100),Z1485,Z1485⟩,⟨Z2602,(R Z6494 u88 88),Z2602,Z2602⟩,⟨Z3656,Z7104,Z3656,Z3656⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4866 u60 60) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1770,(R Z5675 u100 100),Z1770,Z1770⟩,⟨Z2771,(R Z6743 u104 104),Z2771,Z2771⟩,⟨Z3866,Z7255,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4274,Z7588,(R Z162 u20 20)⟩,⟨Z1121,Z5202,Z1121,Z1121⟩,⟨(R u121 Z2112 121),Z5992,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u64 (R u63 Z3220 63) 64),(R Z6876 u104 104),(R u64 (R u63 Z3220 63) 64),(R u64 (R u63 Z3220 63) 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4560,Z7734,(R u1 Z398 1)⟩,⟨Z1358,Z5335,Z1358,Z1358⟩,⟨Z2345,Z6244,Z2345,Z2345⟩,⟨Z3522,(R Z6986 u88 88),Z3522,Z3522⟩⟩,⟨⟨Z621,(R (R Z4788 u76 76) u102 102),Z621,Z621⟩,⟨(R u126 Z1545 126),Z5467,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2646,Z6560,Z2646,Z2646⟩,⟨Z3708,(R Z7140 u104 104),Z3708,Z3708⟩⟩,⟨⟨(R u84 Z904 84),(R (R Z4899 u60 60) u76 76),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1816 u100 100),(R Z5712 u102 102),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u120 Z2858 120),Z6766,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨(R Z3992 u76 76),(R Z7285 u104 104),(R Z3992 u76 76),(R Z3992 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4044 u60 60) u76 76),Z7355,(R u65 Z23 65)⟩,⟨(R u84 Z1000 84),(R Z4955 u102 102),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1894,(R Z5768 u48 48),Z1894,Z1894⟩,⟨(R u121 Z2955 121),(R Z6813 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z269,(R Z4343 u48 48),(R Z7624 u104 104),Z269⟩,⟨(R u71 Z1172 71),(R (R Z5247 u100 100) u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2189,(R Z6058 u88 88),Z2189,Z2189⟩,⟨Z3372,Z6904,Z3372,Z3372⟩⟩,⟨⟨Z462,(R Z4651 u48 48),Z7767,Z462⟩,⟨Z1390,Z5376,Z1390,Z1390⟩,⟨(R (R Z2452 u79 79) u127 127),Z6380,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3572,Z7016,Z3572,Z3572⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z4819 u48 48) u76 76),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u65 Z1689 65),(R (R Z5530 u60 60) u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2691 u20 20) u56 56) u60 60),Z6672,(R (R (R Z2691 u20 20) u56 56) u60 60),(R (R (R Z2691 u20 20) u56 56) u60 60)⟩,⟨Z3778,Z7203,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4095 u48 48),(R Z7512 u88 88),(R u1 Z40 1)⟩,⟨Z1038,(R Z5003 u102 102),Z1038,Z1038⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5812 u60 60),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R Z6834 u88 88) u104 104),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z310 7),Z4408,(R Z7662 u104 104),(R u7 Z310 7)⟩,⟨(R u121 Z1265 121),(R Z5275 u60 60),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2234,(R Z6126 u88 88),Z2234,Z2234⟩,⟨Z3425,Z6931,Z3425,Z3425⟩⟩,⟨⟨Z499,(R Z4714 u60 60),(R Z7824 u104 104),Z499⟩,⟨(R u96 Z1433 96),Z5404,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u121 Z2551 121),Z6440,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3611,Z7051,Z3611,Z3611⟩⟩,⟨⟨(R u80 (R (R Z806 u76 76) u79 79) 80),(R (R Z4851 u76 76) u102 102),(R u80 (R (R Z806 u76 76) u79 79) 80),(R u80 (R (R Z806 u76 76) u79 79) 80)⟩,⟨Z1729,(R (R Z5653 u100 100) u102 102),Z1729,Z1729⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6726 u104 104),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3823,(R Z7233 u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z88,Z4220,Z7569,Z88⟩,⟨Z1077,(R Z5038 u48 48),Z1077,Z1077⟩,⟨(R u71 Z2022 71),(R Z5864 u60 60),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6858 u104 104),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4518 u102 102),(R Z7696 u88 88),(R u7 Z335 7)⟩,⟨Z1322,(R Z5308 u60 60),Z1322,Z1322⟩,⟨(R (R Z2318 u46 46) u61 61),Z6188,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3488,(R Z6966 u104 104),Z3488,Z3488⟩⟩,⟨⟨Z560,(R (R Z4772 u76 76) u100 100),Z560,Z560⟩,⟨Z1496,(R Z5449 u100 100),Z1496,Z1496⟩,⟨Z2612,(R Z6508 u88 88),Z2612,Z2612⟩,⟨Z3670,(R Z7118 u88 88),Z3670,Z3670⟩⟩,⟨⟨Z859,(R (R Z4874 u60 60) u76 76),Z859,Z859⟩,⟨Z1787,(R (R Z5685 u60 60) u100 100),Z1787,Z1787⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6751,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3881,Z7265,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4279,(R Z7592 u104 104),(R u84 Z179 84)⟩,⟨(R Z1126 u88 88),(R Z5210 u100 100),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u121 Z2121 121),Z6002,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3317,Z6885,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z418 65),(R Z4583 u60 60),Z7742,(R u65 Z418 65)⟩,⟨Z1368,(R Z5353 u100 100),Z1368,Z1368⟩,⟨(R u126 Z2380 126),Z6260,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3530,Z6993,Z3530,Z3530⟩⟩,⟨⟨(R Z646 u79 79),(R (R Z4792 u48 48) u76 76),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1565,Z5477,Z1565,Z1565⟩,⟨Z2652,(R Z6584 u104 104),Z2652,Z2652⟩,⟨Z3715,Z7149,Z3715,Z3715⟩⟩,⟨⟨Z917,(R Z4930 u48 48),Z917,Z917⟩,⟨Z1822,(R Z5719 u102 102),Z1822,Z1822⟩,⟨(R u120 Z2905 120),Z6772,(R u120 Z2905 120),(R u120 Z2905 120)⟩,⟨(R (R Z4006 u76 76) u102 102),Z7308,(R (R Z4006 u76 76) u102 102),(R (R Z4006 u76 76) u102 102)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35853 ok35853)
