import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s39921 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424615) (lf 891817185193279550) (lf 57349)) (node (lf 15235113123) (lf 123151745466408) (lf 15235113123) (lf 15235113123)) (node (lf 13490495625) (lf 8634058121173113978952) (lf 13490495625) (lf 13490495625)) (node (lf 58830516477995) (lf 138001997742150) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 40134926082057) (lf 9060401192) (lf 40134926082057) (lf 40134926082057)) (node (lf 1351139264859242508) (lf 123157785346106) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 981901281160872082) (lf 1130491476527284232) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 7986667575) (lf 7969903241739952013320) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812127763) (lf 136348502523990) (lf 1812127763) (lf 1812127763)) (node (lf 16644513974) (lf 837769592020877366) (lf 16644513974) (lf 16644513974)) (node (lf 51133398212635) (lf 1130493676490096662) (lf 51133398212635) (lf 51133398212635)) (node (lf 3178765) (lf 7305658332095684329492) (lf 3178765) (lf 3178765))) (node (node (lf 2214813717) (lf 1053952271081603096) (lf 2214813717) (lf 2214813717)) (node (lf 13624713411) (lf 9371900854828492554298) (lf 13624713411) (lf 13624713411)) (node (lf 12986944727638820388896) (lf 134701180911652) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3375425) (lf 7305793446681575456800) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335429) (lf 3391859) (lf 1335429) (lf 1335429)) (node (lf 125355869642884) (lf 123156845821996) (lf 125355869642884) (lf 125355869642884)) (node (lf 129207314800843) (lf 1117009263874195540) (lf 129207314800843) (lf 129207314800843)) (node (lf 69826438324271) (lf 6051198663690790535176) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1400971) (lf 704519) (lf 1400971) (lf 1400971)) (node (lf 7449600047) (lf 116561655005256) (lf 7449600047) (lf 7449600047)) (node (lf 9003002018649834291348) (lf 666609718516678668) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1121531563521802424) (lf 7969660049559096819724) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14228299922) (lf 1117015861950873696) (lf 14228299922) (lf 14228299922)) (node (lf 103916399648923) (lf 900819986804178998) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956933029609626) (lf 134700241633302) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3424537) (lf 891794097462362132) (lf 3424537) (lf 3424537))) (node (node (lf 2080595991) (lf 1144034160575987736) (lf 2080595991) (lf 2080595991)) (node (lf 13490495683) (lf 9371999934020294885434) (lf 13490495683) (lf 13490495683)) (node (lf 15369789603) (lf 1130525563401519142) (lf 15369789603) (lf 15369789603)) (node (lf 3424585) (lf 999900283352629284) (lf 3424585) (lf 3424585)))) (node (node (node (lf 4630585349) (lf 3441021) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981531652230) (lf 1035922479140831276) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5302214727) (lf 1053967664244621398) (lf 5302214727) (lf 5302214727)) (node (lf 111830139851395718072385586) (lf 7305604282303086018568) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 81605370723245044590002182) (lf 16643981323) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550824099) (lf 139652204838996) (lf 12550824099) (lf 12550824099)) (node (lf 66526426882133) (lf 1103490769752735756) (lf 66526426882133) (lf 66526426882133)) (node (lf 2007229) (lf 828752500785184780) (lf 2007229) (lf 2007229))) (node (node (lf 100066162565254) (lf 12214255640) (lf 100066162565254) (lf 100066162565254)) (node (lf 69823350956087) (lf 8412697182392592056374) (lf 69823350956087) (lf 69823350956087)) (node (lf 1826911) (lf 137999044952090) (lf 1826911) (lf 1826911)) (node (lf 3227943) (lf 999900282413105174) (lf 3227943) (lf 3227943))) (node (node (lf 8191210140627843104918) (lf 15301640232) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 56630687899719) (lf 123151745466432) (lf 56630687899719) (lf 56630687899719)) (node (lf 1099004218327990436) (lf 134703463465030) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3539285) (lf 909828290939273254) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13221798021) (lf 9060024344) (lf 13221798021) (lf 13221798021)) (node (lf 129204227498147) (lf 12214337590) (lf 129204227498147) (lf 129204227498147)) (node (lf 1513262256791027728) (lf 9371981940512506298464) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 991349) (lf 855785093397463048) (lf 991349) (lf 991349))) (node (node (lf 1187857) (lf 9060401216) (lf 1187857) (lf 1187857)) (node (lf 135802505339063) (lf 128657893703776) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526963769369) (lf 138001058529300) (lf 66526963769369) (lf 66526963769369)) (node (lf 3195139) (lf 6051225691885624573972) (lf 3195139) (lf 3195139))) (node (node (lf 1269787) (lf 981884780365135896) (lf 1269787) (lf 1269787)) (node (lf 1144019321196298414) (lf 102260353269818) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 140202699612367) (lf 134700912476192) (lf 140202699612367) (lf 140202699612367)) (node (lf 3277107) (lf 828752502127362080) (lf 3277107) (lf 3277107))) (node (node (lf 15033704592) (lf 1144016568389681192) (lf 15033704592) (lf 15033704592)) (node (lf 48933703852103) (lf 954873077937373256) (lf 48933703852103) (lf 48933703852103)) (node (lf 15504023753) (lf 138001460625470) (lf 15504023753) (lf 15504023753)) (node (lf 3318163) (lf 104465953325118) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548869) (lf 3391851) (lf 999903578263633982) (lf 548869)) (node (lf 24741763391493) (lf 1144034160575987752) (lf 24741763391493) (lf 24741763391493)) (node (lf 58829979639883) (lf 8486511190180933402696) (lf 58829979639883) (lf 58829979639883)) (node (lf 109412288176132714901618730) (lf 138003608223824) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 79791760605869320014209030) (lf 136348502523944) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 95119232770189) (lf 136351925076026) (lf 95119232770189) (lf 95119232770189)) (node (lf 102762974726248130400632900) (lf 134702523547656) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114783975) (lf 5534689831825006821388) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013707411) (lf 1035947770123173978) (lf 12013707411) (lf 12013707411)) (node (lf 2031801) (lf 8633913996089433210934) (lf 2031801) (lf 2031801)) (node (lf 104576584825608357357961290) (lf 134702523662358) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3162383) (lf 882806691967041556) (lf 3162383) (lf 3162383))) (node (node (lf 2214764557) (lf 1008922871206674456) (lf 2214764557) (lf 2214764557)) (node (lf 14161600707) (lf 1144016568389910586) (lf 14161600707) (lf 14161600707)) (node (lf 123709890961569) (lf 1130496976098770982) (lf 123709890961569) (lf 123709890961569)) (node (lf 3506497) (lf 891800692518862880) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597575) (lf 3375481) (lf 1597575) (lf 1597575)) (node (lf 30239724199971) (lf 136350985551916) (lf 30239724199971) (lf 30239724199971)) (node (lf 14832722061) (lf 8486511196778003169364) (lf 14832722061) (lf 14832722061)) (node (lf 13503584176538449985582) (lf 7305577260705321746440) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 9731940485) (lf 15033491552) (lf 9731940485) (lf 9731940485)) (node (lf 11745452199) (lf 125357748158536) (lf 11745452199) (lf 11745452199)) (node (lf 52232641470535) (lf 1130485979237498892) (lf 52232641470535) (lf 52232641470535)) (node (lf 1007707) (lf 6051225687487578062860) (lf 1007707) (lf 1007707))) (node (node (lf 1237015) (lf 1117018060974129252) (lf 1237015) (lf 1237015)) (node (lf 105015911211163) (lf 9150485880549023481910) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510321755) (lf 1130494776270176282) (lf 6510321755) (lf 6510321755)) (node (lf 3277083) (lf 6125039690877872898070) (lf 3277083) (lf 3277083))) (node (node (lf 6375596055) (lf 1144037459110920216) (lf 6375596055) (lf 6375596055)) (node (lf 125908377182403) (lf 1008916274136809536) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772442787) (lf 134702523826218) (lf 15772442787) (lf 15772442787)) (node (lf 3244363) (lf 7969876235535350530084) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2483200005) (lf 3359103) (lf 2483200005) (lf 2483200005)) (node (lf 1333088032240467976) (lf 8265042159511796252716) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 7449731143) (lf 1144050653250650198) (lf 7449731143) (lf 7449731143)) (node (lf 2007219) (lf 7305631303900850290696) (lf 2007219) (lf 2007219))) (node (node (lf 1433745) (lf 17046683659) (lf 1433745) (lf 1433745)) (node (lf 34638307680279) (lf 15435874390) (lf 34638307680279) (lf 34638307680279)) (node (lf 53332287348761) (lf 137998105182220) (lf 53332287348761) (lf 53332287348761)) (node (lf 69826975227967) (lf 101164465651724) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 48929945346069) (lf 14227767320) (lf 48929945346069) (lf 48929945346069)) (node (lf 96111964126363120197550110) (lf 8412724203990356328502) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 69825498701903) (lf 747685507328426016) (lf 69825498701903) (lf 69825498701903)) (node (lf 3408169) (lf 6051252716781923729434) (lf 3408169) (lf 3408169))) (node (node (lf 4362346521) (lf 17046683688) (lf 4362346521) (lf 4362346521)) (node (lf 98531217821735768226848774) (lf 139646433148992) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61029808136231) (lf 16443179088) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473751) (lf 101166210727974) (lf 3473751) (lf 3473751)))) (node (node (node (lf 188423) (lf 9060220952) (lf 188423) (lf 188423)) (node (lf 129205167022243) (lf 119858981978166) (lf 129205167022243) (lf 129205167022243)) (node (lf 5704933443) (lf 9372063010803357253738) (lf 5704933443) (lf 5704933443)) (node (lf 2007269) (lf 101164197216264) (lf 2007269) (lf 2007269))) (node (node (lf 2214731785) (lf 981894675969933319) (lf 2214731785) (lf 2214731785)) (node (lf 100617327796375) (lf 128658162139236) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709622493385) (lf 1130514567077117972) (lf 123709622493385) (lf 123709622493385)) (node (lf 3318163) (lf 7969687075554907602964) (lf 3318163) (lf 3318163))) (node (node (lf 50029859659795) (lf 981886979388424216) (lf 50029859659795) (lf 50029859659795)) (node (lf 9371806279240076607646) (lf 1035930175722225722) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1144037465621479582) (lf 1130522264463933472) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3473719) (lf 828753601639006240) (lf 3473719) (lf 3473719))) (node (node (lf 3422855203) (lf 125351036977192) (lf 3422855203) (lf 3422855203)) (node (lf 44535120437257) (lf 9150539933640156676168) (lf 44535120437257) (lf 44535120437257)) (node (lf 2040037) (lf 1103490773510832196) (lf 2040037) (lf 2040037)) (node (lf 3440993) (lf 909835988728627270) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 548875) (lf 3162479) (lf 999906875724660804) (lf 548875)) (node (lf 88255274378863047984037892) (lf 1144050653250650152) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12175328519692063694858) (lf 8634103157169387765832) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 137454725709994) (lf 5460866824533992112136) (lf 137454725709994) (lf 137454725709994))) (node (node (lf 109960827576454) (lf 12214255627) (lf 109960827576454) (lf 109960827576454)) (node (lf 103915460010125) (lf 704576) (lf 103915460010125) (lf 103915460010125)) (node (lf 119311307530437) (lf 1103490769484300296) (lf 119311307530437) (lf 119311307530437)) (node (lf 2039929) (lf 6124985642184786214924) (lf 2039929) (lf 2039929))) (node (node (lf 14161207443) (lf 1053962168901124186) (lf 14161207443) (lf 14161207443)) (node (lf 11585104751532957909034) (lf 100061330014262) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 104576584825607806998102042) (lf 1103489670912180246) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3293455) (lf 999900282278887444) (lf 3293455) (lf 3293455))) (node (node (lf 1279072873855795212) (lf 119852807929880) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 8338874188302428700867) (lf 9371927876426256826426) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709823844512) (lf 1130507971215212582) (lf 123709823844512) (lf 123709823844512)) (node (lf 3195205) (lf 8191327234213792120864) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335443) (lf 3473785) (lf 1335443) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 8264961094718503436332) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14765605004) (lf 9372062998708729348180) (lf 14765605004) (lf 14765605004)) (node (lf 974947) (lf 8191020976244990836744) (lf 974947) (lf 974947))) (node (node (lf 139275) (lf 15301640203) (lf 139275) (lf 139275)) (node (lf 1417361) (lf 139651399532616) (lf 1417361) (lf 1417361)) (node (lf 65427317907479) (lf 1130491476795719692) (lf 65427317907479) (lf 65427317907479)) (node (lf 2056411) (lf 7969687071156861091852) (lf 2056411) (lf 2056411))) (node (node (lf 84023517438318590189256710) (lf 1144042956669141003) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9224227824150619963546) (lf 9150539923744552026166) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 794717) (lf 1130507970409906202) (lf 794717) (lf 794717)) (node (lf 3490077) (lf 828752501456273430) (lf 3490077) (lf 3490077))) (node (node (lf 12819112095) (lf 94563771711528) (lf 12819112095) (lf 12819112095)) (node (lf 15369674949) (lf 1117002666804314176) (lf 15369674949) (lf 15369674949)) (node (lf 13134604257418382426180) (lf 1130512369530224682) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3211601) (lf 972867685371740196) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10000343173) (lf 3473791) (lf 10000343173) (lf 10000343173)) (node (lf 58826892337187) (lf 954857684774584364) (lf 58826892337187) (lf 58826892337187)) (node (lf 14966972615) (lf 9371954915616207143002) (lf 14966972615) (lf 14966972615)) (node (lf 2023603) (lf 828752500516749320) (lf 2023603) (lf 2023603))) (node (node (lf 1695883) (lf 102260353220619) (lf 1695883) (lf 1695883)) (node (lf 65425170161687) (lf 123159932829786) (lf 65425170161687) (lf 65425170161687)) (node (lf 53332287332425) (lf 1130485979774369812) (lf 53332287332425) (lf 53332287332425)) (node (lf 14093884496544902398014) (lf 7969885229540465754124) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 18143619751945) (lf 15301640216) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015911309487) (lf 8486529194683838267446) (lf 105015911309487) (lf 105015911309487)) (node (lf 105784551419033653416149022) (lf 138001058627616) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195179) (lf 7969714100451206758426) (lf 3195179) (lf 3195179))) (node (node (lf 6510092321) (lf 100061329932328) (lf 6510092321) (lf 6510092321)) (node (lf 8486430125394151096454) (lf 1144034160575987776) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15504007367) (lf 134705074077790) (lf 15504007367) (lf 15504007367)) (node (lf 3277145) (lf 891803991053746214) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1237127) (lf 123154362794008) (lf 1237127) (lf 1237127)) (node (lf 8633913990596238000266) (lf 128655075131446) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5839151123) (lf 134704670924888) (lf 5839151123) (lf 5839151123)) (node (lf 8121147495) (lf 7305766411889671651336) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805715085) (lf 1053952271081603079) (lf 10805715085) (lf 10805715085)) (node (lf 135801968320663) (lf 136354877866086) (lf 135801968320663) (lf 135801968320663)) (node (lf 1117015867454554312) (lf 137998642053140) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3547567) (lf 7305631310497920057364) (lf 3547567) (lf 3547567))) (node (node (lf 120407194820755) (lf 128649974513688) (lf 120407194820755) (lf 120407194820755)) (node (lf 21475368992) (lf 900822185827434554) (lf 21475368992) (lf 21475368992)) (node (lf 1843297) (lf 1130496975964553252) (lf 1843297) (lf 1843297)) (node (lf 3440955) (lf 7305676353091263610912) (lf 3440955) (lf 3440955))) (node (node (lf 11208532131) (lf 1008916274136809512) (lf 11208532131) (lf 11208532131)) (node (lf 119310502125765) (lf 1026930672914841672) (lf 119310502125765) (lf 119310502125765)) (node (lf 136354878750920) (lf 1130525565414785092) (lf 136354878750920) (lf 136354878750920)) (node (lf 3375461) (lf 108864000081990) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309935) (lf 8191327255104513048646) (lf 77978150488493595035746308)) (node (lf 125355869642914) (lf 109962706092076) (lf 125355869642914) (lf 125355869642914)) (node (lf 15772278987) (lf 1008922871206690900) (lf 15772278987) (lf 15772278987)) (node (lf 7315693613) (lf 7969624018563054534664) (lf 7315693613) (lf 7315693613))) (node (node (lf 352267) (lf 13422878792) (lf 352267) (lf 352267)) (node (lf 4228243499) (lf 15435874368) (lf 4228243499) (lf 4228243499)) (node (lf 119311307415701) (lf 1103500665089097736) (lf 119311307415701) (lf 119311307415701)) (node (lf 206716307144792) (lf 7231790286609372577804) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1220629) (lf 1026943867054456843) (lf 1220629) (lf 1220629)) (node (lf 105016045559987) (lf 1035927976698970166) (lf 105016045559987) (lf 105016045559987)) (node (lf 122610245066907) (lf 1130514567211335702) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227927) (lf 7453376399873705295892) (lf 3227927) (lf 3227927))) (node (node (lf 2214846491) (lf 136347495612440) (lf 2214846491) (lf 2214846491)) (node (lf 11953868501719538221060) (lf 9371972912422530613306) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7181492323) (lf 1130512369261789222) (lf 7181492323) (lf 7181492323)) (node (lf 3227975) (lf 882806693040783396) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (node (lf 127005875364007) (lf 837764094462738476) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436465227) (lf 1026943867054456918) (lf 5436465227) (lf 5436465227)) (node (lf 1007667) (lf 675614716265152520) (lf 1007667) (lf 1007667))) (node (node (lf 385035) (lf 15704580202) (lf 385035) (lf 385035)) (node (lf 11289668611578869858322) (lf 125358553464916) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 103367511432038939215052822) (lf 134702523580428) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1711434936395595868) (lf 7305631306099873546252) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 100615985488019) (lf 109955994943512) (lf 100615985488019) (lf 100615985488019)) (node (lf 12685099180) (lf 1026920777310191670) (lf 12685099180) (lf 12685099180)) (node (lf 1810651) (lf 1130514567479771162) (lf 1810651) (lf 1810651)) (node (lf 3227941) (lf 855785094336987158) (lf 3227941) (lf 3227941))) (node (node (lf 14966579355) (lf 14227767336) (lf 14966579355) (lf 14966579355)) (node (lf 8412670170696942895236) (lf 1035944469373550656) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13134604257418382180388) (lf 134701583810602) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3391829) (lf 7969759143044550311974) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074117765) (lf 9060401163) (lf 11074117765) (lf 11074117765)) (node (lf 90068884532267570048622602) (lf 8412724198492798189612) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12396644407632502259728) (lf 9371981937213971415130) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1859795) (lf 828753600028393480) (lf 1859795) (lf 1859795))) (node (node (lf 1433759) (lf 1053944574500093963) (lf 1433759) (lf 1433759)) (node (lf 11437512780695877238806) (lf 136354072559706) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 48933972287513) (lf 1130491477332590612) (lf 48933972287513) (lf 48933972287513)) (node (lf 1148555360443547838) (lf 7231799298206673846292) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10330573015638421454868) (lf 17046683672) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 140200551866527) (lf 9150639002936354357302) (lf 140200551866527) (lf 140200551866527)) (node (lf 140202833862875) (lf 1130511269347491872) (lf 140202833862875) (lf 140202833862875)) (node (lf 3326251) (lf 101165405175834) (lf 3326251) (lf 3326251))) (node (node (lf 123156108132496) (lf 954865381221548072) (lf 123156108132496) (lf 123156108132496)) (node (lf 1646665) (lf 1144037459110920256) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 16845832302) (lf 15503777959) (lf 15503777959)) (node (lf 3473755) (lf 891806190077001770) (lf 3473755) (lf 3473755)))) (node (node (node (lf 22541129293829) (lf 1105960) (lf 22541129293829) (lf 22541129293829)) (node (lf 59926403915789) (lf 109963645616186) (lf 59926403915789) (lf 59926403915789)) (node (lf 14295916739) (lf 666607519896076296) (lf 14295916739) (lf 14295916739)) (node (lf 8523800663) (lf 882780299124572168) (lf 8523800663) (lf 8523800663))) (node (node (lf 1319057) (lf 1035944471588290644) (lf 1319057) (lf 1319057)) (node (lf 9076626847213796245654) (lf 139654620758136) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136354476007624) (lf 137998642298900) (lf 136354476007624) (lf 136354476007624)) (node (lf 3227913) (lf 828752501322055700) (lf 3227913) (lf 3227913))) (node (node (lf 981871590588432522) (lf 109956934729752) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 5033746499) (lf 9150485882748046737466) (lf 5033746499) (lf 5033746499)) (node (lf 53332689952801) (lf 1130511269615927332) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244351) (lf 101165807829024) (lf 3244351) (lf 3244351))) (node (node (lf 11476983971) (lf 1008922871206674472) (lf 11476983971) (lf 11476983971)) (node (lf 119310502125705) (lf 1144024264971305032) (lf 119310502125705) (lf 119310502125705)) (node (lf 59930564976683) (lf 134703462613062) (lf 59930564976683) (lf 59930564976683)) (node (lf 3506533) (lf 12348932176) (lf 3506533) (lf 3506533)))))) (node (node (node (node (node (lf 90117) (lf 3457383) (lf 7969885257028256448574) (lf 90117)) (node (lf 1351717) (lf 125351037157416) (lf 1351717) (lf 1351717)) (node (lf 14564270217) (lf 9150566955237920948296) (lf 14564270217) (lf 14564270217)) (node (lf 109412288176133265261609034) (lf 138002265931850) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 79790579942186610048679940) (lf 123154362794024) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11611234469) (lf 125356808634426) (lf 11611234469) (lf 11611234469)) (node (lf 1744981) (lf 1130493675550572552) (lf 1744981) (lf 1744981)) (node (lf 17114800375) (lf 972852292208951304) (lf 17114800375) (lf 17114800375))) (node (node (lf 3422740499) (lf 139646433148939) (lf 3422740499) (lf 3422740499)) (node (lf 16644513974) (lf 8043618185729653817398) (lf 16644513974) (lf 16644513974)) (node (lf 52232909905947) (lf 1103473178237517846) (lf 52232909905947) (lf 52232909905947)) (node (lf 3244301) (lf 747678907372978196) (lf 3244301) (lf 3244301))) (node (node (lf 2214813709) (lf 1117002666804314136) (lf 2214813709) (lf 2214813709)) (node (lf 14161584323) (lf 981886979388653626) (lf 14161584323) (lf 14161584323)) (node (lf 123710025212121) (lf 137999715794980) (lf 123710025212121) (lf 123710025212121)) (node (lf 3408193) (lf 882793493264105504) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597573) (lf 3424627) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 125355869110316) (lf 1368103) (lf 1368103)) (node (lf 8634058124478159274122) (lf 1144030862041071700) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69826438291535) (lf 6124985639985762959368) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1663115) (lf 1106006) (lf 1663115) (lf 1663115)) (node (lf 1433771) (lf 13422477384) (lf 1433771) (lf 1433771)) (node (lf 52232775721031) (lf 1103463281961631756) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056315) (lf 8191020978444014092300) (lf 2056315) (lf 2056315))) (node (node (lf 116558232961156) (lf 1144037459715145824) (lf 116558232961156) (lf 116558232961156)) (node (lf 103916399583387) (lf 8043681236124437119030) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224362949183415074970) (lf 137998776516630) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3490073) (lf 972858889278717972) (lf 3490073) (lf 3490073))) (node (node (lf 4228112411) (lf 1026943867054456856) (lf 4228112411) (lf 4228112411)) (node (lf 117111478853827) (lf 9372062984415078187066) (lf 117111478853827) (lf 117111478853827)) (node (lf 15772475619) (lf 134701315375142) (lf 15772475619) (lf 15772475619)) (node (lf 3457353) (lf 101166076510244) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1409392645) (lf 3473789) (lf 1409392645) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 7822320301741961707564) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6375989323) (lf 1144039658134208598) (lf 6375989323) (lf 6375989323)) (node (lf 2023669) (lf 7969687068957837836296) (lf 2023669) (lf 2023669))) (node (node (lf 1187979) (lf 16644137080) (lf 1187979) (lf 1187979)) (node (lf 12550824083) (lf 14630469718) (lf 12550824083) (lf 12550824083)) (node (lf 48934106603545) (lf 1130512367516958732) (lf 48934106603545) (lf 48934106603545)) (node (lf 1810621) (lf 7305649320498383061004) (lf 1810621) (lf 1810621))) (node (node (lf 819742003734659206) (lf 12482723864) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 69823350956079) (lf 8486484158687564480566) (lf 69823350956079) (lf 69823350956079)) (node (lf 53332690034775) (lf 1103472079396962336) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260711) (lf 882787995705966614) (lf 3260711) (lf 3260711))) (node (node (lf 1318945) (lf 15435874344) (lf 1318945) (lf 1318945)) (node (lf 56630687883331) (lf 125351037157440) (lf 56630687883331) (lf 56630687883331)) (node (lf 1892455) (lf 108864000188486) (lf 1892455) (lf 1892455)) (node (lf 3359063) (lf 101166210482214) (lf 3359063) (lf 3359063)))) (node (node (node (lf 7231862348606289805445) (lf 1105944) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 129205167038635) (lf 109963377180726) (lf 129205167038635) (lf 129205167038635)) (node (lf 1728595) (lf 9371999954911015813216) (lf 1728595) (lf 1728595)) (node (lf 958565) (lf 882806691161735176) (lf 958565) (lf 958565))) (node (node (lf 1140957193) (lf 125353654517824) (lf 1140957193) (lf 1140957193)) (node (lf 101717107859607) (lf 136354475212896) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426767385) (lf 1130507970007253012) (lf 66526426767385) (lf 66526426767385)) (node (lf 3227907) (lf 828747003763834900) (lf 3227907) (lf 3227907))) (node (node (lf 3959644179) (lf 1026920777309929496) (lf 3959644179) (lf 3959644179)) (node (lf 1144019321196298398) (lf 981886979388473402) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 140202699612319) (lf 137999447359520) (lf 140202699612319) (lf 140202699612319)) (node (lf 3359031) (lf 7305649331493499338784) (lf 3359031) (lf 3359031))) (node (node (lf 1335331) (lf 116553870213160) (lf 1335331) (lf 1335331)) (node (lf 44535120453641) (lf 8265096218100487585864) (lf 44535120453641) (lf 44535120453641)) (node (lf 2040039) (lf 1130525565012131902) (lf 2040039) (lf 2040039)) (node (lf 3342687) (lf 891820490707484740) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 548871) (lf 3441003) (lf 891820483728162884) (lf 548871)) (node (lf 55528357437477) (lf 1026943867054456872) (lf 55528357437477) (lf 55528357437477)) (node (lf 58829979607107) (lf 8634085142770878251080) (lf 58829979607107) (lf 58829979607107)) (node (lf 129207851638955) (lf 16845226064) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 79174032212100) (lf 11543085063) (lf 79174032212100) (lf 79174032212100)) (node (lf 12684992677) (lf 139650460008506) (lf 12684992677) (lf 12684992677)) (node (lf 102762974726248130400632852) (lf 138001058430984) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114783927) (lf 5682263784414951669772) (lf 17114783927) (lf 17114783927))) (node (node (lf 14161191059) (lf 1035947770391609434) (lf 14161191059) (lf 14161191059)) (node (lf 1531963) (lf 9150422830154240180278) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357961242) (lf 101165137092630) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3211535) (lf 891813891221798932) (lf 3211535) (lf 3211535))) (node (node (lf 6241394709) (lf 1026937269984591896) (lf 6241394709) (lf 6241394709)) (node (lf 15235342531) (lf 8265123232001670463546) (lf 15235342531) (lf 15235342531)) (node (lf 123709958095064) (lf 134702523793446) (lf 123709958095064) (lf 123709958095064)) (node (lf 3522881) (lf 7969885240535582031904) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1204363) (lf 3408249) (lf 1204363) (lf 1204363)) (node (lf 56628540203047) (lf 139649520484396) (lf 56628540203047) (lf 56628540203047)) (node (lf 14832672909) (lf 9150593983432754987092) (lf 14832672909) (lf 14832672909)) (node (lf 13503584176538181550126) (lf 7453151213295266594824) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 11611021453) (lf 15033171979) (lf 11611021453) (lf 11611021453)) (node (lf 12819226795) (lf 126457259802696) (lf 12819226795) (lf 12819226795)) (node (lf 52232641470487) (lf 1103466580496564236) (lf 52232641470487) (lf 52232641470487)) (node (lf 1007675) (lf 828747003226963980) (lf 1007675) (lf 1007675))) (node (node (lf 47832447000599) (lf 1144039658134208523) (lf 47832447000599) (lf 47832447000599)) (node (lf 102816351084699) (lf 954863182332723254) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241869909) (lf 1130496975293464602) (lf 6241869909) (lf 6241869909)) (node (lf 3375389) (lf 828750302432985110) (lf 3375389) (lf 3375389))) (node (node (lf 6375858207) (lf 1144040757645852696) (lf 6375858207) (lf 6375858207)) (node (lf 14295834821) (lf 1026930672914726976) (lf 14295834821) (lf 14295834821)) (node (lf 8634112179769926238370) (lf 138001058709546) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3293515) (lf 891802891542118436) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4630683653) (lf 3383707) (lf 4630683653) (lf 4630683653)) (node (lf 162730472685576) (lf 8412616112101741101100) (lf 162730472685576) (lf 162730472685576)) (node (lf 7449862223) (lf 8412724223781565628506) (lf 7449862223) (lf 7449862223)) (node (lf 2056439) (lf 720650712538939400) (lf 2056439) (lf 2056439))) (node (node (lf 1695889) (lf 100059853537291) (lf 1695889) (lf 1695889)) (node (lf 30239992635415) (lf 15704342614) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426882121) (lf 1103503963892465676) (lf 66526426882121) (lf 66526426882121)) (node (lf 69826438225983) (lf 972878683977744396) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 18143619768329) (lf 704536) (lf 18143619768329) (lf 18143619768329)) (node (lf 96114251527134608856825886) (lf 8486511180285328752694) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 69825498701855) (lf 1130494776672829472) (lf 69825498701855) (lf 69825498701855)) (node (lf 3457321) (lf 828750302701420570) (lf 3457321) (lf 3457321))) (node (node (lf 6509830169) (lf 837769590141796392) (lf 6509830169) (lf 6509830169)) (node (lf 98531217821735768159698950) (lf 1026940568519524416) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13208400242012121219142) (lf 16845832272) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3490135) (lf 7305793449980110340134) (lf 3490135) (lf 3490135)))) (node (node (node (lf 319495) (lf 109960223064088) (lf 319495) (lf 319495)) (node (lf 6862972516324592599178) (lf 123157516910646) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5704933395) (lf 138000118751274) (lf 5704933395) (lf 5704933395)) (node (lf 2007253) (lf 972878683709308936) (lf 2007253) (lf 2007253))) (node (node (lf 5435957257) (lf 981894675969933323) (lf 5435957257) (lf 5435957257)) (node (lf 105015642742935) (lf 136354743648356) (lf 105015642742935) (lf 105015642742935)) (node (lf 136904298930389) (lf 81371712847892) (lf 136904298930389) (lf 136904298930389)) (node (lf 3350935) (lf 8191048004439824875540) (lf 3350935) (lf 3350935))) (node (node (lf 50031738740763) (lf 1035930175722176536) (lf 50031738740763) (lf 50031738740763)) (node (lf 21475369022) (lf 1053944574500143162) (lf 21475369022) (lf 21475369022)) (node (lf 9371954918371161129118) (lf 1103503965234642976) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3522871) (lf 7305658338692754096160) (lf 3522871) (lf 3522871))) (node (node (lf 2886000675) (lf 136347495432232) (lf 2886000675) (lf 2886000675)) (node (lf 48933166948361) (lf 9371900862525073948744) (lf 48933166948361) (lf 48933166948361)) (node (lf 1876169) (lf 1130512371275055172) (lf 1876169) (lf 1876169)) (node (lf 3490145) (lf 108863999836230) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 286739) (lf 3211631) (lf 8191327254005001420868) (lf 286739)) (node (lf 125905692565667) (lf 100067101294636) (lf 125905692565667) (lf 125905692565667)) (node (lf 99740291233317385788735498) (lf 9150611991234194735176) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1126029114627145898) (lf 5682227753418909384712) (lf 1126029114627145898) (lf 1126029114627145898))) (node (node (lf 109960827576452) (lf 12482723851) (lf 109960827576452) (lf 109960827576452)) (node (lf 846771849111306380) (lf 14630469696) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 119311307530389) (lf 1130512367248523272) (lf 119311307530389) (lf 119311307530389)) (node (lf 1693419988264583256) (lf 6272559594774731063308) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12013756563) (lf 1144034161180262490) (lf 12013756563) (lf 12013756563)) (node (lf 11585104751532957909018) (lf 981884780365217846) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 122610379350171) (lf 1130511268676403222) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326223) (lf 101165002768404) (lf 3326223) (lf 3326223))) (node (node (lf 1279072873453092876) (lf 123151745466392) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 1613893) (lf 8634085135074296856634) (lf 1613893) (lf 1613893)) (node (lf 1859683) (lf 1103489671985922086) (lf 1859683) (lf 1859683)) (node (lf 3227973) (lf 828753601907441700) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597587) (lf 3506553) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952419553286) (lf 8412535047308448284716) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 120959836651660) (lf 1026940568519524438) (lf 120959836651660) (lf 120959836651660)) (node (lf 974931) (lf 666607519023661064) (lf 974931) (lf 974931))) (node (node (lf 139271) (lf 15436144742) (lf 139271) (lf 139271)) (node (lf 11678351504) (lf 14227783764) (lf 11678351504) (lf 11678351504)) (node (lf 65426780905495) (lf 1130493675819008012) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056379) (lf 8191048000041778364428) (lf 2056379) (lf 2056379))) (node (node (lf 84023517546404981246148614) (lf 327704) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9224218816401005428890) (lf 9371900852629469298742) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 761941) (lf 1130511268944838682) (lf 761941) (lf 761941)) (node (lf 3522845) (lf 7969732112650693017622) (lf 3522845) (lf 3522845))) (node (node (lf 14966595743) (lf 12482723880) (lf 14966595743) (lf 14966595743)) (node (lf 14295801989) (lf 1144024264971190336) (lf 14295801989) (lf 14295801989)) (node (lf 13134604257418382426148) (lf 1130514568553513002) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3244369) (lf 999889283538616356) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11074084997) (lf 3506559) (lf 11074084997) (lf 11074084997)) (node (lf 58827831877675) (lf 8043735273822407524396) (lf 58827831877675) (lf 58827831877675)) (node (lf 122059683872966) (lf 8486529214475047567450) (lf 122059683872966) (lf 122059683872966)) (node (lf 2056419) (lf 7305649318299359805448) (lf 2056419) (lf 2056419))) (node (node (lf 1302663) (lf 981886982677020730) (lf 1302663) (lf 1302663)) (node (lf 65424633159703) (lf 125358956118106) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526963769429) (lf 1130488178797658132) (lf 66526963769429) (lf 66526963769429)) (node (lf 140204310257855) (lf 972854491232206860) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 48930482233365) (lf 15435874328) (lf 48930482233365) (lf 48930482233365)) (node (lf 105015911309471) (lf 8634103147273783115830) (lf 105015911309471) (lf 105015911309471)) (node (lf 105785658228184424664121374) (lf 1103486373048336416) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244331) (lf 828752501724708890) (lf 3244331) (lf 3244331))) (node (node (lf 53330676293657) (lf 981884780365135912) (lf 53330676293657) (lf 53330676293657)) (node (lf 1035937878814244998) (lf 1026943867054456896) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15504007335) (lf 122058139721822) (lf 15504007335) (lf 15504007335)) (node (lf 3359067) (lf 7969885243834116915238) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1368199) (lf 125353386082328) (lf 1368199) (lf 1368199)) (node (lf 8633913991695749628042) (lf 136351656640566) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6107586627) (lf 16845283438) (lf 6107586627) (lf 6107586627)) (node (lf 8121147479) (lf 855758701360300040) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187981) (lf 1053952273028038728) (lf 1187981) (lf 1187981)) (node (lf 7010591510958326464662) (lf 139653412798566) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123159866671304) (lf 1103500665894404116) (lf 123159866671304) (lf 123159866671304)) (node (lf 3383707) (lf 720657309608706068) (lf 3383707) (lf 3383707))) (node (node (lf 120409073901723) (lf 136347495432216) (lf 120409073901723) (lf 120409073901723)) (node (lf 1597507) (lf 8043681238323460374586) (lf 1597507) (lf 1597507)) (node (lf 53332690051105) (lf 134702523777060) (lf 53332690051105) (lf 53332690051105)) (node (lf 3473723) (lf 855785095008075808) (lf 3473723) (lf 3473723))) (node (node (lf 11476967587) (lf 1117002666804314152) (lf 11476967587) (lf 11476967587)) (node (lf 13490512069) (lf 1035937872303800392) (lf 13490512069) (lf 13490512069)) (node (lf 1925227) (lf 134703328641092) (lf 1925227) (lf 1925227)) (node (lf 3391845) (lf 111063023091786) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1106053) (lf 3342703) (lf 972886378545872966) (lf 1106053)) (node (lf 1026915284114751620) (lf 116559775957036) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14698504387) (lf 1026937269984608340) (lf 14698504387) (lf 14698504387)) (node (lf 69826438324327) (lf 5534689829625983565832) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 614411) (lf 13422911560) (lf 614411) (lf 614411)) (node (lf 7449468971) (lf 15704342592) (lf 7449468971) (lf 7449468971)) (node (lf 9003002018649834406084) (lf 1130522262853320712) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712130777) (lf 7305577262904345001996) (lf 16712130777) (lf 16712130777))) (node (node (lf 5704458261) (lf 1035951068658057312) (lf 5704458261) (lf 5704458261)) (node (lf 105016045559979) (lf 1053942375476887606) (lf 105016045559979) (lf 105016045559979)) (node (lf 122610245001371) (lf 134700241387542) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277079) (lf 891794095449096212) (lf 3277079) (lf 3277079))) (node (node (lf 2214846487) (lf 139646433148952) (lf 2214846487) (lf 2214846487)) (node (lf 11953940559313576148996) (lf 8634112156672061128762) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15504023779) (lf 1130514568285077542) (lf 15504023779) (lf 15504023779)) (node (lf 3260743) (lf 891813892295540772) (lf 3260743) (lf 3260743)))) (node (node (node (lf 872488965) (lf 3375485) (lf 872488965) (lf 872488965)) (node (lf 819750800901554310) (lf 9371783753541599313964) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5436465223) (lf 1053965465221333078) (lf 5436465223) (lf 5436465223)) (node (lf 811091) (lf 7969669054559328321544) (lf 811091) (lf 811091))) (node (node (lf 385055) (lf 15704342539) (lf 385055) (lf 385055)) (node (lf 12550856883) (lf 126458065109076) (lf 12550856883) (lf 12550856883)) (node (lf 1777753) (lf 1130507969470382092) (lf 1777753) (lf 1777753)) (node (lf 2056413) (lf 720652911562194956) (lf 2056413) (lf 2056413))) (node (node (lf 819742003734659206) (lf 123151745089560) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1564735) (lf 1035927976699150390) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 137999044706330) (lf 15101305045) (lf 15101305045)) (node (lf 3309861) (lf 891813891356016662) (lf 3309861) (lf 3309861))) (node (node (lf 12819095703) (lf 704552) (lf 12819095703) (lf 12819095703)) (node (lf 1630279) (lf 1053958868151468096) (lf 1630279) (lf 1630279)) (node (lf 15369789637) (lf 138000118693930) (lf 15369789637) (lf 15369789637)) (node (lf 3424597) (lf 855785095410728998) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221601413) (lf 125353386082315) (lf 13221601413) (lf 13221601413)) (node (lf 90068884532267569981440010) (lf 8486529189186280128556) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1513254010252492816) (lf 9371999951612480929882) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1859763) (lf 7969741112153366380552) (lf 1859763) (lf 1859763))) (node (node (lf 1695903) (lf 1053944576715079738) (lf 1695903) (lf 1695903)) (node (lf 101717107957927) (lf 139652607492186) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426865689) (lf 1130493676355878932) (lf 66526426865689) (lf 66526426865689)) (node (lf 140204511576254) (lf 7305586274501646270484) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 10330573011789929414664) (lf 900819985864507416) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 140200551833775) (lf 9371999931821271629878) (lf 140200551833775) (lf 140200551833775)) (node (lf 123710025195679) (lf 1103490771094913056) (lf 123710025195679) (lf 123710025195679)) (node (lf 3391789) (lf 7305793443383040573466) (lf 3391789) (lf 3391789))) (node (node (lf 15033704606) (lf 981886979388424232) (lf 15033704606) (lf 15033704606)) (node (lf 44535120453701) (lf 1144039658134208576) (lf 44535120453701) (lf 44535120453701)) (node (lf 1108012517094375590) (lf 1130511271360757822) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3490139) (lf 7969885246033140170794) (lf 3490139) (lf 3490139)))) (node (node (node (lf 22541666230281) (lf 327691) (lf 22541666230281) (lf 22541666230281)) (node (lf 1351104630041640972) (lf 116560715481146) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14295916691) (lf 1130484879457419272) (lf 14295916691) (lf 14295916691)) (node (lf 8523800631) (lf 7969876220142187741192) (lf 8523800631) (lf 8523800631))) (node (node (lf 1204243) (lf 123154362794070) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651826838) (lf 837769590544482358) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1117015867454554312) (lf 1130488178931875862) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3260681) (lf 7305649324896429572116) (lf 3260681) (lf 3260681))) (node (node (lf 981886983952621706) (lf 981894675969933336) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 5570617411) (lf 954865381355978810) (lf 5570617411) (lf 5570617411)) (node (lf 53332287299617) (lf 1103490771363348516) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277119) (lf 972878685319921696) (lf 3277119) (lf 3277119))) (node (node (lf 12013854883) (lf 1117009263874179112) (lf 12013854883) (lf 12013854883)) (node (lf 13490512009) (lf 8265123239698251857992) (lf 13490512009) (lf 13490512009)) (node (lf 61030076801099) (lf 138001997496390) (lf 61030076801099) (lf 61030076801099)) (node (lf 3539301) (lf 999917876880851032) (lf 3539301) (lf 3539301)))))) (node (node (node (node (node (lf 155653) (lf 3539303) (lf 972881979022901310) (lf 155653)) (node (lf 24741763391523) (lf 136347495612456) (lf 24741763391523) (lf 24741763391523)) (node (lf 972888033719779464) (lf 9371927884122838220872) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 109412288176133265261609002) (lf 1130525565817438282) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 79791760533807327459983364) (lf 126453166161960) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12684992683) (lf 126456320278586) (lf 12684992683) (lf 12684992683)) (node (lf 51133264076869) (lf 1130494775062216712) (lf 51133264076869) (lf 51133264076869)) (node (lf 16712130791) (lf 8191327221019652587528) (lf 16712130791) (lf 16712130791))) (node (node (lf 10134659219) (lf 1008926172627337306) (lf 10134659219) (lf 10134659219)) (node (lf 16644513974) (lf 8264979114614571089974) (lf 16644513974) (lf 16644513974)) (node (lf 52232909840411) (lf 1130494776001740822) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293453) (lf 7969741118750436147220) (lf 3293453) (lf 3293453))) (node (node (lf 6241394715) (lf 1144024264971190296) (lf 6241394715) (lf 6241394715)) (node (lf 15235326147) (lf 1026922976333447226) (lf 15235326147) (lf 15235326147)) (node (lf 123710025212065) (lf 1130525563267301412) (lf 123710025212065) (lf 123710025212065)) (node (lf 3440961) (lf 7969876233336327274528) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1204359) (lf 3473779) (lf 1204359) (lf 1204359)) (node (lf 56628003282983) (lf 126455380754476) (lf 56628003282983) (lf 56628003282983)) (node (lf 14832722117) (lf 8265123246295321624660) (lf 14832722117) (lf 14832722117)) (node (lf 69826438291503) (lf 828743704423596040) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1155085) (lf 704523) (lf 1155085) (lf 1155085)) (node (lf 1433767) (lf 119860189937736) (lf 1433767) (lf 1433767)) (node (lf 52232775720983) (lf 666609718919331852) (lf 52232775720983) (lf 52232775720983)) (node (lf 1040507) (lf 666609718046916620) (lf 1040507) (lf 1040507))) (node (node (lf 116558232961156) (lf 1144037459110920203) (lf 116558232961156) (lf 116558232961156)) (node (lf 105015911276715) (lf 8265042165009354391606) (lf 105015911276715) (lf 105015911276715)) (node (lf 9224371956382669815962) (lf 1130491477735243802) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3522841) (lf 999880487445594132) (lf 3522841) (lf 3522841))) (node (node (lf 6375596059) (lf 1053965465221333016) (lf 6375596059) (lf 6375596059)) (node (lf 14295802051) (lf 109956934729792) (lf 14295802051) (lf 14295802051)) (node (lf 15504007331) (lf 91267720396838) (lf 15504007331) (lf 15504007331)) (node (lf 3162443) (lf 7305793448880598712356) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2483134469) (lf 3506557) (lf 2483134469) (lf 2483134469)) (node (lf 22542605918217) (lf 900814489246040108) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449731147) (lf 1144040757645852758) (lf 7449731147) (lf 7449731147)) (node (lf 2007267) (lf 6125039683181291503624) (lf 2007267) (lf 2007267))) (node (node (lf 1187975) (lf 17046683655) (lf 1187975) (lf 1187975)) (node (lf 1499191) (lf 15033172054) (lf 1499191) (lf 1499191)) (node (lf 53332287348809) (lf 1130514566540247052) (lf 53332287348809) (lf 53332287348809)) (node (lf 137455329837244) (lf 828753600296828940) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 18143619768341) (lf 524312) (lf 18143619768341) (lf 18143619768341)) (node (lf 69823350956063) (lf 9150566945342316298294) (lf 69823350956063) (lf 69823350956063)) (node (lf 69825498701915) (lf 1130493677161185312) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309863) (lf 7969885235038023893014) (lf 3309863) (lf 3309863))) (node (node (lf 4362346527) (lf 15704342568) (lf 4362346527) (lf 4362346527)) (node (lf 98530627489893313900199942) (lf 128649974693952) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61029808365639) (lf 138001998348358) (lf 61029808365639) (lf 61029808365639)) (node (lf 3408215) (lf 972878685722574886) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1105927) (lf 1138712) (lf 1105927) (lf 1105927)) (node (lf 102816082649251) (lf 116560447045686) (lf 102816082649251) (lf 102816082649251)) (node (lf 5839167571) (lf 9371999957110039068772) (lf 5839167571) (lf 5839167571)) (node (lf 958549) (lf 891813890416492552) (lf 958549) (lf 958549))) (node (node (lf 2214731789) (lf 126452897726528) (lf 2214731789) (lf 2214731789)) (node (lf 135802102669479) (lf 139653010145376) (lf 135802102669479) (lf 135802102669479)) (node (lf 103971162662587912732344344) (lf 1103489670777962516) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3252619) (lf 7305604288900155785236) (lf 3252619) (lf 3252619))) (node (node (lf 6107127827) (lf 1116992771199516696) (lf 6107127827) (lf 6107127827)) (node (lf 1144019321196232862) (lf 1008908577555349562) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1144037465621479630) (lf 1103500666699710496) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3408183) (lf 7969732118148251156512) (lf 3408183) (lf 3408183))) (node (node (lf 2617548835) (lf 119852807749672) (lf 2617548835) (lf 2617548835)) (node (lf 48933166964745) (lf 8412670170690432434248) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892553) (lf 134702925987902) (lf 1892553) (lf 1892553)) (node (lf 3375457) (lf 107764488208452) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 155659) (lf 3457387) (lf 7969885260326791331908) (lf 155659)) (node (lf 55528357404677) (lf 1117015860944044072) (lf 55528357404677) (lf 55528357404677)) (node (lf 12175256455500754599946) (lf 9150593976835685220424) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 137454725906634) (lf 138003205701720) (lf 137454725906634) (lf 137454725906634))) (node (node (lf 900799099506311300) (lf 11543085067) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11611185293) (lf 13422362688) (lf 11611185293) (lf 11611185293)) (node (lf 102762974708232082422267924) (lf 1130507969201946632) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16577781943) (lf 5903624713299868942348) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403111059) (lf 1053962166686400519) (lf 10403111059) (lf 10403111059)) (node (lf 34638576115739) (lf 9371783759039157452854) (lf 34638576115739) (lf 34638576115739)) (node (lf 104576584825608357357895706) (lf 138001058545686) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3244303) (lf 101165002522644) (lf 3244303) (lf 3244303))) (node (node (lf 6241394701) (lf 1053958868151468056) (lf 6241394701) (lf 6241394701)) (node (lf 14161633475) (lf 8486484160886587736122) (lf 14161633475) (lf 14161633475)) (node (lf 1013431976714764448) (lf 138001058676774) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3547567) (lf 8191246169420499304480) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335435) (lf 3424633) (lf 1335435) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 7822239236948668891180) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14765605060) (lf 8486529211176512684116) (lf 14765605060) (lf 14765605060)) (node (lf 110621361574202983892762670) (lf 666607517010395144) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 11610988677) (lf 15033524320) (lf 11610988677) (lf 11610988677)) (node (lf 12819226791) (lf 128656283091016) (lf 12819226791) (lf 12819226791)) (node (lf 47834326425623) (lf 1130488178260787212) (lf 47834326425623) (lf 47834326425623)) (node (lf 2089211) (lf 7305604284502109274124) (lf 2089211) (lf 2089211))) (node (node (lf 47830836371475) (lf 1117019160485757030) (lf 47830836371475) (lf 47830836371475)) (node (lf 9224227824150620029098) (lf 8265096208204882935862) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 761947) (lf 134702523695130) (lf 761947) (lf 761947)) (node (lf 3391773) (lf 7305631311597431685142) (lf 3391773) (lf 3391773))) (node (node (lf 10805829787) (lf 1144042956669141016) (lf 10805829787) (lf 10805829787)) (node (lf 15369576645) (lf 1035937872303685696) (lf 15369576645) (lf 15369576645)) (node (lf 1876069) (lf 1130507971483648042) (lf 1876069) (lf 1876069)) (node (lf 3342667) (lf 7969885242734605287460) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630814725) (lf 3408255) (lf 4630814725) (lf 4630814725)) (node (lf 162730472669192) (lf 8633977040986658373676) (lf 162730472669192) (lf 162730472669192)) (node (lf 13893198023) (lf 8634085152666482901082) (lf 13893198023) (lf 13893198023)) (node (lf 2023651) (lf 7969714090555602108424) (lf 2023651) (lf 2023651))) (node (node (lf 1302667) (lf 1008906381149601846) (lf 1302667) (lf 1302667)) (node (lf 34638307581975) (lf 16643981398) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106505241) (lf 1130525561656688652) (lf 48934106505241) (lf 48934106505241)) (node (lf 14093884496544902529118) (lf 7969876222341210996748) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 48930482233367) (lf 14630469656) (lf 48930482233367) (lf 48930482233367)) (node (lf 96114251527134608588390430) (lf 9150593966940080570422) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 52232909938767) (lf 1130496975696117792) (lf 52232909938767) (lf 52232909938767)) (node (lf 3522857) (lf 7305631313796454940698) (lf 3522857) (lf 3522857))) (node (node (lf 4362346513) (lf 900819985864507432) (lf 4362346513) (lf 4362346513)) (node (lf 127007486189767) (lf 1035947767908483136) (lf 127007486189767) (lf 127007486189767)) (node (lf 13208400242012121219110) (lf 134704671424600) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3178841) (lf 882796791798988838) (lf 3178841) (lf 3178841)))) (node (node (node (lf 581639) (lf 116553869885451) (lf 581639) (lf 581639)) (node (lf 8633859947400709554314) (lf 125356540198966) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6107619411) (lf 138002266234954) (lf 6107619411) (lf 6107619411)) (node (lf 2023543) (lf 999900281473581064) (lf 2023543) (lf 2023543))) (node (node (lf 5436088337) (lf 981894679258415176) (lf 5436088337) (lf 5436088337)) (node (lf 135802505322663) (lf 139653278580836) (lf 135802505322663) (lf 135802505322663)) (node (lf 136903762026697) (lf 134700107169812) (lf 136903762026697) (lf 136903762026697)) (node (lf 3449251) (lf 6051252713483388846100) (lf 3449251) (lf 3449251))) (node (node (lf 85232590957989897410068490) (lf 1053944574500093976) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 175926223028256) (lf 1116994970222854202) (lf 175926223028256) (lf 175926223028256)) (node (lf 1144037465621381278) (lf 1130525562998865952) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3359035) (lf 747685504442744864) (lf 3359035) (lf 3359035))) (node (node (lf 3422871587) (lf 109956934729768) (lf 3422871587) (lf 3422871587)) (node (lf 48933703852041) (lf 981894675970048072) (lf 48933703852041) (lf 48933703852041)) (node (lf 16711983305) (lf 1103500669115629636) (lf 16711983305) (lf 16711983305)) (node (lf 3514795) (lf 972886383511928902) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548883) (lf 3244399) (lf 999906876798517316) (lf 548883)) (node (lf 125905692565637) (lf 102266124582956) (lf 125905692565637) (lf 125905692565637)) (node (lf 13893198019) (lf 9371999941716876279880) (lf 13893198019) (lf 13893198019)) (node (lf 7315742821) (lf 5903588682303826657288) (lf 7315742821) (lf 7315742821))) (node (node (lf 106507) (lf 1105984) (lf 106507) (lf 106507)) (node (lf 1433647) (lf 15033172032) (lf 1433647) (lf 1433647)) (node (lf 117112149942421) (lf 1130514566271811592) (lf 117112149942421) (lf 117112149942421)) (node (lf 206716307161204) (lf 828743704692031500) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 14161240211) (lf 1144034161448697946) (lf 14161240211) (lf 14161240211)) (node (lf 11585104751532957843482) (lf 1008906378532094006) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 121510733373595) (lf 1103490770423824406) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162391) (lf 7305793440084505690132) (lf 3162391) (lf 3162391))) (node (node (lf 1279072873855746060) (lf 125351037157400) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 55531042021443) (lf 9371954898024021098554) (lf 55531042021443) (lf 55531042021443)) (node (lf 6913040483) (lf 1130511269750145062) (lf 6913040483) (lf 6913040483)) (node (lf 3162439) (lf 828755800930730020) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597603) (lf 3539321) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 8633895976193365557292) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14765555852) (lf 1053962166686400598) (lf 14765555852) (lf 14765555852)) (node (lf 1007715) (lf 5903633718300100444168) (lf 1007715) (lf 1007715))) (node (node (lf 385041) (lf 15435874315) (lf 385041) (lf 385041)) (node (lf 1466419) (lf 119860995244116) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151174) (lf 1130494775330652172) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1007725) (lf 6051252709085342334988) (lf 1007725) (lf 1007725))) (node (node (lf 84023517546408279848181766) (lf 102258474024984) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9224227823600260169882) (lf 981884780365398070) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101305051) (lf 1103490770692259866) (lf 15101305051) (lf 15101305051)) (node (lf 3178785) (lf 828753600967917590) (lf 3178785) (lf 3178785))) (node (node (lf 10671579287) (lf 524328) (lf 10671579287) (lf 10671579287)) (node (lf 15369543813) (lf 116554004594752) (lf 15369543813) (lf 15369543813)) (node (lf 13134604253569890156580) (lf 138000118448170) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3342673) (lf 8191327236412815376420) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13221568645) (lf 3539327) (lf 13221568645) (lf 13221568645)) (node (lf 90067113590792198824411146) (lf 1026915279752052780) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 53331750412361) (lf 9371972930014716657754) (lf 53331750412361) (lf 53331750412361)) (node (lf 2056403) (lf 738665111048454152) (lf 2056403) (lf 2056403))) (node (node (lf 1433735) (lf 1026922976333217803) (lf 1433735) (lf 1433735)) (node (lf 11437512784544503578662) (lf 126458467762266) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332287332377) (lf 1103469879568367636) (lf 53332287332377) (lf 53332287332377)) (node (lf 140204511772894) (lf 5903633724897170210836) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 48929945329673) (lf 15704342552) (lf 48929945329673) (lf 48929945329673)) (node (lf 140200551866551) (lf 8634112154473037873206) (lf 140200551866551) (lf 140200551866551)) (node (lf 105785658223678075989245982) (lf 1130507970812559392) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3260715) (lf 828753601236353050) (lf 3260715) (lf 3260715))) (node (node (lf 87046201075363972919787536) (lf 1035927976698888232) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1035941177416278150) (lf 1053965465221333056) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16577781959) (lf 138003608961118) (lf 16577781959) (lf 16577781959)) (node (lf 3391835) (lf 972868784883367974) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1630343) (lf 126452897726488) (lf 1630343) (lf 1630343)) (node (lf 1417261) (lf 139650191573046) (lf 1417261) (lf 1417261)) (node (lf 6107586579) (lf 1130480481410842632) (lf 6107586579) (lf 6107586579)) (node (lf 8121147447) (lf 7969849198544423469064) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805715081) (lf 116554004594699) (lf 10805715081) (lf 10805715081)) (node (lf 9076653869361651925158) (lf 136355146301546) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136354476007636) (lf 1103503964429336596) (lf 136354476007636) (lf 136354476007636)) (node (lf 3178761) (lf 7969714097152671875092) (lf 3178761) (lf 3178761))) (node (node (lf 120409073868947) (lf 139646432968728) (lf 120409073868947) (lf 120409073868947)) (node (lf 4765294659) (lf 8486403096093294919738) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018385) (lf 1130507971080994852) (lf 53332690018385) (lf 53332690018385)) (node (lf 3506491) (lf 882806692772347936) (lf 3506491) (lf 3506491))) (node (node (lf 12013838499) (lf 1144024264971190312) (lf 12013838499) (lf 12013838499)) (node (lf 110514274869385) (lf 1053952271081717832) (lf 110514274869385) (lf 110514274869385)) (node (lf 61030211084363) (lf 138001863524420) (lf 61030211084363) (lf 61030211084363)) (node (lf 3424613) (lf 118759604551760) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 999917870841004112) (lf 1138821)) (node (lf 125355399856260) (lf 11543429164) (lf 125355399856260) (lf 125355399856260)) (node (lf 15772246211) (lf 1035944469373567060) (lf 15772246211) (lf 15772246211)) (node (lf 61030076833871) (lf 5682263782215928414216) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1155211) (lf 14228185172) (lf 1155211) (lf 1155211)) (node (lf 4228243495) (lf 16643981376) (lf 4228243495) (lf 4228243495)) (node (lf 9003002018649834406036) (lf 1130525561388253192) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712130745) (lf 7453151215494289850380) (lf 16712130745) (lf 16712130745))) (node (node (lf 10000416900) (lf 1053965467167572064) (lf 10000416900) (lf 10000416900)) (node (lf 105016045559963) (lf 1116992771199598646) (lf 105016045559963) (lf 105016045559963)) (node (lf 9224371956933029675210) (lf 137998776270870) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293463) (lf 7969885233938512265236) (lf 3293463) (lf 3293463))) (node (node (lf 4228128799) (lf 1008926169741606936) (lf 4228128799) (lf 4228128799)) (node (lf 11953940565910645915652) (lf 9371981919621785370682) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15772459235) (lf 91267720151078) (lf 15772459235) (lf 15772459235)) (node (lf 3293511) (lf 101166076264484) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1409359877) (lf 3391869) (lf 1409359877) (lf 1409359877)) (node (lf 1035923583015338118) (lf 900814488306450476) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6376005711) (lf 1117015860944044118) (lf 6376005711) (lf 6376005711)) (node (lf 811059) (lf 5903651732698609958920) (lf 811059) (lf 811059))) (node (node (lf 647199) (lf 15704612970) (lf 647199) (lf 647199)) (node (lf 12282388643) (lf 128657088397396) (lf 12282388643) (lf 12282388643)) (node (lf 53332287348821) (lf 1103489670241091596) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056381) (lf 7969714092754625363980) (lf 2056381) (lf 2056381))) (node (node (lf 86871553228934) (lf 11543085080) (lf 86871553228934) (lf 86871553228934)) (node (lf 35738356244535) (lf 1116992771199778870) (lf 35738356244535) (lf 35738356244535)) (node (lf 1843421) (lf 1130522264061280282) (lf 1843421) (lf 1843421)) (node (lf 3162407) (lf 101165136740374) (lf 3162407) (lf 3162407))) (node (node (lf 14966579351) (lf 14630469672) (lf 14966579351) (lf 14966579351)) (node (lf 47833655337027) (lf 1144030862041055296) (lf 47833655337027) (lf 47833655337027)) (node (lf 15369789605) (lf 134702926594110) (lf 15369789605) (lf 15369789605)) (node (lf 3473749) (lf 882806693175001126) (lf 3473749) (lf 3473749)))) (node (node (node (lf 11074183301) (lf 126452897726475) (lf 11074183301) (lf 11074183301)) (node (lf 102816082665643) (lf 9371972904725949218860) (lf 102816082665643) (lf 102816082665643)) (node (lf 1513262256791076880) (lf 9371972933313251541088) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1728691) (lf 828755799051681800) (lf 1728691) (lf 1728691))) (node (node (lf 1695919) (lf 1144016569262653498) (lf 1695919) (lf 1695919)) (node (lf 105015777091751) (lf 125359358771296) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769417) (lf 1130496974890811412) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162371) (lf 675621313334919188) (lf 3162371) (lf 3162371))) (node (node (lf 10330573015638421454856) (lf 954863182198259736) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 140200551833759) (lf 9372062982216054931510) (lf 140200551833759) (lf 140200551833759)) (node (lf 140202833862863) (lf 1130512368859136032) (lf 140202833862863) (lf 140202833862863)) (node (lf 3457325) (lf 891797393983979546) (lf 3457325) (lf 3457325))) (node (node (lf 123156108132496) (lf 1053944574500093992) (lf 123156108132496) (lf 123156108132496)) (node (lf 48933166964805) (lf 1144042956669141056) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892581) (lf 1130512370872401982) (lf 1892581) (lf 1892581)) (node (lf 3539291) (lf 882809992917844030) (lf 3539291) (lf 3539291)))) (node (node (node (lf 40133852274697) (lf 109960223064104) (lf 40133852274697) (lf 40133852274697)) (node (lf 1351139264859291684) (lf 12482953274) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 14698569923) (lf 1130485978969063432) (lf 14698569923) (lf 14698569923)) (node (lf 7986798679) (lf 891787498379329544) (lf 7986798679) (lf 7986798679))) (node (node (lf 1543675923) (lf 123151745466379) (lf 1543675923) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 7379535399074901999670) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 1103469879702585366) (lf 1794139) (lf 1794139)) (node (lf 3293449) (lf 738671708118220820) (lf 3293449) (lf 3293449))) (node (node (lf 981886983751221386) (lf 1008916274136809496) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 6644359235) (lf 8412670162993851039802) (lf 6644359235) (lf 6644359235)) (node (lf 12986944728738600517712) (lf 1130512369127571492) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3309887) (lf 999900283084193824) (lf 3309887) (lf 3309887))) (node (node (lf 15235080355) (lf 1144030862041055272) (lf 15235080355) (lf 15235080355)) (node (lf 14564270277) (lf 8412697192288196706376) (lf 14564270277) (lf 14564270277)) (node (lf 61030076801067) (lf 1130525565549002822) (lf 61030076801067) (lf 61030076801067)) (node (lf 3359079) (lf 118759604731992) (lf 3359079) (lf 3359079)))))) (node (node (node (node (node (lf 286725) (lf 3359083) (lf 8191327250706466537534) (lf 286725)) (node (lf 55528088969251) (lf 1026940568519524392) (lf 55528088969251) (lf 55528088969251)) (node (lf 1663051) (lf 8412724213885960978504) (lf 1663051) (lf 1663051)) (node (lf 109412288167125515646877738) (lf 138002266177610) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 79791760605864921497911300) (lf 128652189450280) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11611234445) (lf 128655343566906) (lf 11611234445) (lf 11611234445)) (node (lf 48933972254741) (lf 1130496974085505032) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130743) (lf 972852293685411848) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403094675) (lf 1026940568519524363) (lf 10403094675) (lf 10403094675)) (node (lf 16644513974) (lf 8486340043499488362550) (lf 16644513974) (lf 16644513974)) (node (lf 50033349713947) (lf 1130496975025029142) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326221) (lf 855785094202769428) (lf 3326221) (lf 3326221))) (node (node (lf 1812111373) (lf 116554004594712) (lf 1812111373) (lf 1812111373)) (node (lf 13624729795) (lf 1053944574500323386) (lf 13624729795) (lf 13624729795)) (node (lf 123710025179297) (lf 137999716040740) (lf 123710025179297) (lf 123710025179297)) (node (lf 3473729) (lf 8191237162221244547104) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (node (lf 56628540153895) (lf 128654404042796) (lf 56628540153895) (lf 56628540153895)) (node (lf 13624713357) (lf 9371927890719907987540) (lf 13624713357) (lf 13624713357)) (node (lf 13503516619794991923246) (lf 7231790284410349322248) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 9887652990688889487364) (lf 14630469643) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1564847) (lf 123158724870216) (lf 1564847) (lf 1564847)) (node (lf 48934106488855) (lf 1130484879725854732) (lf 48934106488855) (lf 48934106488855)) (node (lf 1007723) (lf 5903651734897633214476) (lf 1007723) (lf 1007723))) (node (node (lf 14228299908) (lf 1053967664244621323) (lf 14228299908) (lf 14228299908)) (node (lf 105015911276699) (lf 8486403093894271664182) (lf 105015911276699) (lf 105015911276699)) (node (lf 1810525) (lf 1130493676758532122) (lf 1810525) (lf 1810525)) (node (lf 3195163) (lf 81371243085844) (lf 3195163) (lf 3195163))) (node (node (lf 4228112407) (lf 1117015860944044056) (lf 4228112407) (lf 4228112407)) (node (lf 15369543875) (lf 981894675969933376) (lf 15369543875) (lf 15369543875)) (node (lf 15772442819) (lf 137999850258470) (lf 15772442819) (lf 15772442819)) (node (lf 3195211) (lf 882795692287361060) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630618117) (lf 3539325) (lf 4630618117) (lf 4630618117)) (node (lf 162730472685604) (lf 8043681230626878980140) (lf 162730472685604) (lf 162730472685604)) (node (lf 6375989319) (lf 1144042956669141078) (lf 6375989319) (lf 6375989319)) (node (lf 2007251) (lf 828750301493461000) (lf 2007251) (lf 2007251))) (node (node (lf 1302673) (lf 17046757502) (lf 1302673) (lf 1302673)) (node (lf 34638307680295) (lf 15301640278) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526963769431) (lf 134699570298892) (lf 66526963769431) (lf 66526963769431)) (node (lf 2089087) (lf 7305658327697637818380) (lf 2089087) (lf 2089087))) (node (node (lf 13745439023113) (lf 13422362648) (lf 13745439023113) (lf 13745439023113)) (node (lf 69823216705591) (lf 9371927874227233570870) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701911) (lf 1103473178908606496) (lf 69825498701911) (lf 69825498701911)) (node (lf 3375401) (lf 972859988790345750) (lf 3375401) (lf 3375401))) (node (node (lf 6509830175) (lf 16643981352) (lf 6509830175) (lf 6509830175)) (node (lf 98531217785703672605851654) (lf 136347495612480) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 65428391780423) (lf 138002266783818) (lf 65428391780423) (lf 65428391780423)) (node (lf 3424599) (lf 999900283486847014) (lf 3424599) (lf 3424599)))) (node (node (node (lf 73735) (lf 102258473893899) (lf 73735) (lf 73735)) (node (lf 129205167055019) (lf 12214517814) (lf 129205167055019) (lf 129205167055019)) (node (lf 6107603027) (lf 9372063008604333998182) (lf 6107603027) (lf 6107603027)) (node (lf 2040053) (lf 909828288926007304) (lf 2040053) (lf 2040053))) (node (node (lf 5435957261) (lf 109960223178824) (lf 5435957261) (lf 5435957261)) (node (lf 135802102669463) (lf 126459138850916) (lf 135802102669463) (lf 135802102669463)) (node (lf 103972048137830297449857048) (lf 1130512368053829652) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3260675) (lf 693635711844433940) (lf 3260675) (lf 3260675))) (node (node (lf 6107389979) (lf 102258876825624) (lf 6107389979) (lf 6107389979)) (node (lf 1144019320927797406) (lf 1026922976333267002) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1008928926708908190) (lf 972865488697360416) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3424567) (lf 8191093047033168429088) (lf 3424567) (lf 3424567))) (node (node (lf 2885984291) (lf 123151745286184) (lf 2885984291) (lf 2885984291)) (node (lf 48933703852101) (lf 8634031099575349706824) (lf 48933703852101) (lf 48933703852101)) (node (lf 16711999689) (lf 138001460871230) (lf 16711999689) (lf 16711999689)) (node (lf 3408225) (lf 972885284000301124) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 286731) (lf 3506539) (lf 972885277557784644) (lf 286731)) (node (lf 10773096719422698307588) (lf 1144040757645852712) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12175328513094792527882) (lf 9371954905720602493000) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 137454725906602) (lf 138003608354910) (lf 137454725906602) (lf 137454725906602))) (node (node (lf 900799099506311300) (lf 1026915279751708683) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12684992653) (lf 14227767360) (lf 12684992653) (lf 12684992653)) (node (lf 102762974726248130400518164) (lf 1130511267736879112) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1144050661371723958) (lf 6051198665889813790732) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 12013723795) (lf 1053962166686400523) (lf 12013723795) (lf 12013723795)) (node (lf 34638576050203) (lf 954863182198341686) (lf 34638576050203) (lf 34638576050203)) (node (lf 104576584816600607743361050) (lf 1130507970141470742) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3260687) (lf 972878684514615316) (lf 3260687) (lf 3260687))) (node (node (lf 1279072873855795220) (lf 1117009263874179096) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 15235375299) (lf 8634058113476532584506) (lf 15235375299) (lf 15235375299)) (node (lf 123709958095008) (lf 855775196920397862) (lf 123709958095008) (lf 123709958095008)) (node (lf 3178821) (lf 972865486348484640) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597579) (lf 3449251) (lf 1597579) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 8043600165833586163756) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13557596300) (lf 8634103163766457532500) (lf 13557596300) (lf 13557596300)) (node (lf 1007735) (lf 7969660047360073564168) (lf 1007735) (lf 1007735))) (node (node (lf 774698310208405636) (lf 15301927012) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1433773) (lf 136352864600136) (lf 1433773) (lf 1433773)) (node (lf 52232641372183) (lf 1103469879031496716) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056427) (lf 693631313797922828) (lf 2056427) (lf 2056427))) (node (node (lf 84022336846697872777953286) (lf 1144040757645852683) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9224227824150620029082) (lf 8486457137089800208438) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510321749) (lf 138001058578458) (lf 6510321749) (lf 6510321749)) (node (lf 3473693) (lf 7969714098252183502870) (lf 3473693) (lf 3473693))) (node (node (lf 10805829783) (lf 11543085096) (lf 10805829783) (lf 10805829783)) (node (lf 13490495621) (lf 1053952271081603136) (lf 13490495621) (lf 13490495621)) (node (lf 59930162274341) (lf 1130511270018580522) (lf 59930162274341) (lf 59930162274341)) (node (lf 3178833) (lf 8191246171619522560036) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9463472261) (lf 3441023) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 9150485875051465343020) (lf 1400875) (lf 1400875)) (node (lf 14966972619) (lf 9150593986731289870426) (lf 14966972619) (lf 14966972619)) (node (lf 2023635) (lf 6125057697579801018376) (lf 2023635) (lf 2023635))) (node (node (lf 1433739) (lf 1144014369366392843) (lf 1433739) (lf 1433739)) (node (lf 65425170161703) (lf 17046683734) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526426882073) (lf 137998105427980) (lf 66526426882073) (lf 66526426882073)) (node (lf 14093884496544902529086) (lf 891789697402585100) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 48929945346057) (lf 15033171992) (lf 48929945346057) (lf 48929945346057)) (node (lf 96114251522628260181950494) (lf 9371954895824997842998) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 69825364451415) (lf 134702523744288) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162411) (lf 720660608143589402) (lf 3162411) (lf 3162411))) (node (node (lf 6509830161) (lf 954863182198259752) (lf 6509830161) (lf 6509830161)) (node (lf 927851487757353094) (lf 1053962166686400576) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 13208400238163494748198) (lf 138003206307928) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3227993) (lf 7969876236634862157862) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1122439) (lf 9060401176) (lf 1122439) (lf 1122439)) (node (lf 8633913991695816810634) (lf 126456051843126) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 5839151171) (lf 16845283408) (lf 5839151171) (lf 5839151171)) (node (lf 8523817079) (lf 101164197462024) (lf 8523817079) (lf 8523817079))) (node (node (lf 9731940489) (lf 1008916276754251848) (lf 9731940489) (lf 9731940489)) (node (lf 135802505322647) (lf 128658296356966) (lf 135802505322647) (lf 135802505322647)) (node (lf 136904298930377) (lf 81372115501076) (lf 136904298930377) (lf 136904298930377)) (node (lf 3514795) (lf 828750302298767380) (lf 3514795) (lf 3514795))) (node (node (lf 102815008776339) (lf 1144016568389681176) (lf 102815008776339) (lf 102815008776339)) (node (lf 175926223028256) (lf 1144016568389730362) (lf 175926223028256) (lf 175926223028256)) (node (lf 1144036915530023070) (lf 137999447605280) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3391803) (lf 7969741125347505913888) (lf 3391803) (lf 3391803))) (node (node (lf 6644097059) (lf 981894675969933352) (lf 6644097059) (lf 6644097059)) (node (lf 12101460469257547055112) (lf 1008916274136924232) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 2040009) (lf 1130522266879852612) (lf 2040009) (lf 2040009)) (node (lf 3539297) (lf 999907981276201030) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 548899) (lf 3285391) (lf 972886377069412422) (lf 548899)) (node (lf 94569074278532) (lf 11543248940) (lf 94569074278532) (lf 94569074278532)) (node (lf 14698537163) (lf 9372062992111659581512) (lf 14698537163) (lf 14698537163)) (node (lf 7315742765) (lf 7305541231908302716936) (lf 7315742765) (lf 7315742765))) (node (node (lf 221195) (lf 524299) (lf 221195) (lf 221195)) (node (lf 3154468903) (lf 15301640256) (lf 3154468903) (lf 3154468903)) (node (lf 121510599237781) (lf 137997836746760) (lf 121510599237781) (lf 121510599237781)) (node (lf 1693419988264583256) (lf 7010429357724455305228) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 7748434236364146507923) (lf 1026943869403299936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104749883086422042) (lf 1026920777310011446) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122610245066955) (lf 1130512368188047382) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211543) (lf 882786896194338836) (lf 3211543) (lf 3211543))) (node (node (lf 1302559) (lf 128649974693912) (lf 1302559) (lf 1302559)) (node (lf 55531042054213) (lf 8634103149472806371386) (lf 55531042054213) (lf 55531042054213)) (node (lf 7181475939) (lf 891803993939427366) (lf 7181475939) (lf 7181475939)) (node (lf 3211591) (lf 855785095276511268) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005875298467) (lf 837764092986343468) (lf 127005875298467) (lf 127005875298467)) (node (lf 1695823) (lf 1144034160575987798) (lf 1695823) (lf 1695823)) (node (lf 1007699) (lf 828744803935240200) (lf 1007699) (lf 1007699))) (node (node (lf 647185) (lf 15704342535) (lf 647185) (lf 647185)) (node (lf 3959873587) (lf 123159530176596) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151126) (lf 1130496974353940492) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 893021) (lf 828750301761896460) (lf 893021) (lf 893021))) (node (node (lf 84023517546408279781031942) (lf 4295295000) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12685107373) (lf 1008906378532274230) (lf 12685107373) (lf 12685107373)) (node (lf 14832853205) (lf 1130512368456482842) (lf 14832853205) (lf 14832853205)) (node (lf 3178789) (lf 7969741119849947774998) (lf 3178789) (lf 3178789))) (node (node (lf 12819095707) (lf 13422362664) (lf 12819095707) (lf 12819095707)) (node (lf 125908377182341) (lf 981901273039798336) (lf 125908377182341) (lf 125908377182341)) (node (lf 107598678076771388835266596) (lf 1130525563669954602) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3375445) (lf 828755801064947750) (lf 3375445) (lf 3375445)))) (node (node (node (lf 10000375941) (lf 9059893259) (lf 10000375941) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 8486484153190006341676) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53331750363153) (lf 8634112174264247173210) (lf 53331750363153) (lf 53331750363153)) (node (lf 2056371) (lf 7969732104954111623176) (lf 2056371) (lf 2056371))) (node (node (lf 1695879) (lf 1053944574500093959) (lf 1695879) (lf 1695879)) (node (lf 11437512784544503578646) (lf 128657491050586) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426865737) (lf 720657312494387220) (lf 66526426865737) (lf 66526426865737)) (node (lf 140204511772862) (lf 828744804740546580) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 48930482233353) (lf 16643981336) (lf 48930482233353) (lf 48930482233353)) (node (lf 140200551866543) (lf 9371981917422762115126) (lf 140200551866543) (lf 140200551866543)) (node (lf 123710025195727) (lf 1103489671583268896) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309867) (lf 891813891624452122) (lf 3309867) (lf 3309867))) (node (node (lf 10805821584) (lf 1144014369366392872) (lf 10805821584) (lf 10805821584)) (node (lf 1035941177349128326) (lf 1117015860944044096) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577781927) (lf 16443179118) (lf 16577781927) (lf 16577781927)) (node (lf 3440987) (lf 8191327237512327004198) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1122313) (lf 136348502523928) (lf 1122313) (lf 1122313)) (node (lf 24741897609229) (lf 12482773050) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698586323) (lf 666607519493423112) (lf 14698586323) (lf 14698586323)) (node (lf 8523800679) (lf 7305793433487435923464) (lf 8523800679) (lf 8523800679))) (node (node (lf 1187977) (lf 1026937269984591883) (lf 1187977) (lf 1187977)) (node (lf 9076653869361651925142) (lf 139653681234026) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136354006204616) (lf 1130525562193559572) (lf 136354006204616) (lf 136354006204616)) (node (lf 3211529) (lf 8191075026037589147668) (lf 3211529) (lf 3211529))) (node (node (lf 837756402512576650) (lf 954873077803057176) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 5033730115) (lf 8633977048683239768122) (lf 5033730115) (lf 5033730115)) (node (lf 53332690018337) (lf 1103489671851704356) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522875) (lf 891813892027105312) (lf 3522875) (lf 3522875))) (node (node (lf 15235063971) (lf 116554004594728) (lf 15235063971) (lf 15235063971)) (node (lf 14564270279) (lf 1117002666804428872) (lf 14564270279) (lf 14564270279)) (node (lf 61030211084331) (lf 1130514570432561222) (lf 61030211084331) (lf 61030211084331)) (node (lf 3457381) (lf 122058139484240) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1204357) (lf 3359091) (lf 118754638495824) (lf 1204357)) (node (lf 1026915284114751620) (lf 119858310889516) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15772377291) (lf 1053958868151484500) (lf 15772377291) (lf 15772377291)) (node (lf 69826438324303) (lf 5903624711100845686792) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1269899) (lf 14227767307) (lf 1269899) (lf 1269899)) (node (lf 7449468967) (lf 17046683712) (lf 7449468967) (lf 7449468967)) (node (lf 9003002017000365523092) (lf 137997836992520) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16711884985) (lf 666609716033650700) (lf 16711884985) (lf 16711884985))) (node (node (lf 116558232961156) (lf 1053965465221333003) (lf 116558232961156) (lf 116558232961156)) (node (lf 103916399648939) (lf 7822320307239519846454) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956933029675162) (lf 1130525562327777302) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326231) (lf 8191246162823429537812) (lf 3326231) (lf 3326231))) (node (node (lf 6375612447) (lf 1053962166686400536) (lf 6375612447) (lf 6375612447)) (node (lf 11953940565910847266820) (lf 9150639005135377612858) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 15369789635) (lf 137999850012710) (lf 15369789635) (lf 15369789635)) (node (lf 3342663) (lf 972878685588357156) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483101701) (lf 3416479) (lf 2483101701) (lf 2483101701)) (node (lf 1035927981061849222) (lf 1026915279751872556) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449747535) (lf 1144037459110920278) (lf 7449747535) (lf 7449747535)) (node (lf 679987) (lf 828747002958528520) (lf 679987) (lf 679987))) (node (node (lf 647215) (lf 16644104312) (lf 647215) (lf 647215)) (node (lf 12282388627) (lf 136353669906516) (lf 12282388627) (lf 12282388627)) (node (lf 48934106603593) (lf 1130511268005314572) (lf 48934106603593) (lf 48934106603593)) (node (lf 2007261) (lf 6125057699778824273932) (lf 2007261) (lf 2007261))) (node (node (lf 100065692762246) (lf 1035922479140667416) (lf 100065692762246) (lf 100065692762246)) (node (lf 69823350956091) (lf 1144014369366655030) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810645) (lf 1130525562596212762) (lf 1810645) (lf 1810645)) (node (lf 3211559) (lf 972878684648833046) (lf 3211559) (lf 3211559))) (node (node (lf 14966841503) (lf 15033172008) (lf 14966841503) (lf 14966841503)) (node (lf 47834058006599) (lf 119852807929920) (lf 47834058006599) (lf 47834058006599)) (node (lf 15369543845) (lf 138001461477438) (lf 15369543845) (lf 15369543845)) (node (lf 3490133) (lf 891813892429758502) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13221666949) (lf 128651921014795) (lf 13221666949) (lf 13221666949)) (node (lf 102815948431523) (lf 102266795671606) (lf 102815948431523) (lf 102815948431523)) (node (lf 12396644407632502259728) (lf 9150621011627589025888) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 9224480056518695862450) (lf 765686710825992200) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7600842271574581133446) (lf 109960223064128) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015777091735) (lf 126458870415456) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287234073) (lf 134702523645972) (lf 53332287234073) (lf 53332287234073)) (node (lf 3187075) (lf 7969669061156398088212) (lf 3187075) (lf 3187075))) (node (node (lf 10330573015638421438472) (lf 100061329932312) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 860289795624386718) (lf 954865381221597242) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 140202833862815) (lf 1130514567882424352) (lf 140202833862815) (lf 140202833862815)) (node (lf 3522861) (lf 7969885237237047148570) (lf 3522861) (lf 3522861))) (node (node (lf 123156108132496) (lf 1116994970222805032) (lf 123156108132496) (lf 123156108132496)) (node (lf 40136939708425) (lf 1144050653250650176) (lf 40136939708425) (lf 40136939708425)) (node (lf 16711999717) (lf 1130514569895690302) (lf 16711999717) (lf 16711999717)) (node (lf 3277151) (lf 891817192172601406) (lf 3277151) (lf 3277151)))) (node (node (node (lf 40134926016521) (lf 116557292929064) (lf 40134926016521) (lf 40134926016521)) (node (lf 1351139264859291660) (lf 119859250413626) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 14698569875) (lf 1130488177992351752) (lf 14698569875) (lf 14698569875)) (node (lf 7986798647) (lf 7969885227341442498568) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812111379) (lf 125351037157387) (lf 1812111379) (lf 1812111379)) (node (lf 1515702) (lf 7822257256844736544822) (lf 1515702) (lf 1515702)) (node (lf 52233044189211) (lf 1130491477466808342) (lf 52233044189211) (lf 52233044189211)) (node (lf 3326217) (lf 828753600833699860) (lf 3326217) (lf 3326217))) (node (node (lf 8043618172539877081226) (lf 1026930672914726936) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 13356277955) (lf 8486457139288823463994) (lf 13356277955) (lf 13356277955)) (node (lf 12986944728738600517664) (lf 1130514568150859812) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3350935) (lf 7305766425083811184672) (lf 3350935) (lf 3350935))) (node (node (lf 12013887651) (lf 119852807929896) (lf 12013887651) (lf 12013887651)) (node (lf 119310502109321) (lf 8486484168583169130568) (lf 119310502109321) (lf 119310502109321)) (node (lf 61030076604459) (lf 134703462858822) (lf 61030076604459) (lf 61030076604459)) (node (lf 3408231) (lf 7969876249829001691198) (lf 3408231) (lf 3408231)))))))
set_option maxRecDepth 524288 in
private def p39921 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x366c8448d98a36310fc6cf51af80d203048b48136a35b212c3b651ab870210d28d4c6b10d5e469e8448dfaa34b15bc6db51a38336068469251a180a241f28cfcd9b0b9237da8cec6b10d5e34a469c85c9211234da824c6410d72412440f474f8e121d3c060816b04b51bce37986d0a337198437990d8a33337ec8c98e08a32f1cfc8cac8390ea1459e8b38740a30701ac8c1519388a245fa8c8c709106e1c028b0c09d009e02ba36fc03b0dd2021c11786f5002e1b7c3ca83c68e7b11142248df68dd71e7c06086eb0e251ba639e87450dbe1ba437a879d22c11b96372918f8e1a03028c6c0c10e121c3436f86e50dea1e648b0d161010d462e4138798a3131d143f0879ca30f01ac0368d98a30b078c139518383d608ba8c0c379095e0f2a8bfc6b10d5a15ba8bec5c9078d45ee0188272a2f317fc1bc85050825441604f9104a2ef42246fe51758e3204ba897c0fb020244bc6955173820245928b8c083000a04ba8b7c051011545b68b480c0a2cb4594060516b904e1c628b4c71922cf209c38651658e1e458e83c812ea2c300241e3515f812e0264695515d8c3628928adc09d21f9456641b8714a2af01cc045515580d200fc074814b22a7020c8a8c0c12207440c37a514f895e04da394c8170e5135e66bc8c8307be35f28a3c6b30d5e07e41394221844244046ec51458b860f2a880c6b30d5a0b741b04221a29e361c8a391451b4e08841229150844308846d386b30d5a0a9c8a983652202451c1438dbb052e026403586b30d5a06fc70790fb01821c343728741220e0b141b05153a28e44dc6b7914501d2454664f804f20c1453e8a3828d2201448e891873ca29b0684097514b906e1cf28a3cccf226e35bc88d81b7228d452641c8726a28f060c6a051458d661ab48a1c0c701920d928a0c6b10d5e1ab484484271c0237d4705837507b644ec707913f889e15ba89ec8370f2944ee21d806d034a0304384870d0dbe1b943d7879908b2150c1e2513990721c2a89bc1b1223543fe87f8183013a333a87bc6570c9601c403982f921ed44d635986ad226706c41b2513181de022a897c1b721cd44b602c80aea2571c6c894c8170e85449e0978083224b1c54891c8370de94406880911aa2431acc357910d8142443288fc0ed1c1541b6051906ca23b1ba43a25101818e03340db81b12201446e35986ad22330a9c1b25117809e022a88ac84d101320fc404511385be04ea888c74501821ba438851058d661ac4882510d855609ba110d10d1a820684691910f1bb1086610c80210441443e35986ad05be0d82886c19722171acc3589109813e05ea1ffc3ff20a9441e0f5822ca20b04340bf5103906e1c22880cd411ade43fe0c0818319f2333c87ec057015d43ee35886af088e110c87cce012112381a87bc6b30d5a034c06a8368a1eb07c411d50f38932048a878c66f0d9e40de81b9020a1df01d41bf83d2a1db008c01a8216a1d71b3c379c8490de620ee41d86b8a1d303d404550e78d661ac4872c09f02fd40e6228856e86c719bc81c436186c603641b050e381b60d923b5c66b075614fc24d46f18de21daa870c1fb03fa197a34bc48b0f7e1a5c377c6ef1065437e33586c4a1bb14c40e5857ea1b719c481050d98cde4302857d0af0ed91bb641686ed0f0a0daa86bc6df0f5e116a86ac67d078212d2869c5310afd43460df8365219f03742b650c3897a430a866c67b0da1432e379878106d943263c0876390961d8a863c7b9107e1f9a862c1d106d9430e29781d10afd430635286d0a17f14e4362501b898a0f0480d50bd82560b5a85dc22705a9208e41186408f7720bc3dd47d38fa6212c39550b98d5a1a0c36b47238dde1c8a85bc4cd1cfd42d60408e648f6f1edc859c84b0fa542c63e990af909620a2856c0f9056542ae25a90a98f6e1f0e42587c2a14f197c852c031006616aa851c2ab04d54286154826ca13f14fc1d8842ca13b119c23a839900321e3c41b86dca13714e420f842ca13315f484bc82d105e1fa284ac665097e1194244509383ea07cc842509188a24192847c06f211b03dc045508b82120472844c0a3089a0e1c2115087820a0472199c6b3066e0cca842c6b30665420e06380cb0acd420606580db03b141fe03a83cea0fb01bc07a808ca0f71e6c83cc8170e3541de1e890758ba2175432f50738d721fd4417884083ef07d40fb865ea0e301d422683cea0df028c3578c9d20db113c211506b81ea41a60d781d6a0cf14f421850658366159a831c0f5035e0762830c06f0115417e07a806f07fe023282ec53d0869078606280d303b9076e0f080c703b5416e33386830d41416606c81dca0af1ab435786b31741415603780f7011d414e03790518802023a827c8370f5d15a664a8505193915962b480db0ac9413635c836b107a20fc3c1504b8a121ae43e99049909620ea823c1f904d5411633086950b66410e41587f3907e1fca820c27d0d721d7440e8842a07f1954323903d8a7a1b1281dc5290a1540e634a86cf206f20a481ac84b109140ce3308673099e1a5a818c11502f140be33086750d2d40b623c847b006d40ae35582b7067a0c42814c1f90552090a813c5290d52150c236850897832f0426384cb17512f065d284dd178140968128b2109ba2cda812c4c709962c925e3cbc717ae13145d85023844e091a810c6610d25) (ReplayFast.packedGroup 6 0x358a92fc197019a019c35886b30296318e631812ea3ab05845ea81b724be0b348ea824524c735d4930c2711b5a036c06c80cd0d761ac435792151bce17fc6ef91aba356108a92fd10524b232a406686b10d66496e92d817ca4bb09d4159525ba20a06b467f81070312334292cd1050372347c92a81b71a1e0a740d68cff01d2065c03380d924b2030438488370dea4764668803d02a2020c122912d1a01496604c80951a0e495e91d8ca8a4ab1ac43578443088e34648448d16a3ab06b40db80d9019a019c35886af0d660b348eb8d5501d2052c04186f5106e1c2438a91d5052e36b4929d22704e547560db81ad1aaa052c07481b91bc6065c03386b10d5e475467180fd026212bc6ee90891bbe026c22180c0a3ab03348ea5251852e07ac04c870f0e86030411a861d21f6383a89cc019018244e4370524f8fc21d5a926c10524891df63be8349069a0c3c925c6cb1a811df63be87e10e220304924c44b21f5490e9218d4084e307cc138524780e204fa922c071037a04f2921c30f1b7548fe0388105247d1e4e4138792a48301c491fc1af02791e7e3bf879ea47b0a5491d8d890536369a91dc09d0d5e1acc143826ea4734644060523780b20a2491ac1f3042d48ce41c92318e160302827c0c108be413c384522f81d2476c6a5522d8142334a915d21306e148a607982b284e31abc35980a1050609c2623c147188d489e018817c99b700ec01e8cdb225a329a912c1831969488e0c18ca8a44346d4381521f820204ba90ec30f04a94866294846d0a86142a908c54318b947fe35686b323fd483e03990f4a3ff06dc88c51fd813209528fac74b1061479e33091f482f7027c35886b3054a0acc063817aa28f027c35886b323fd34f619f836a97ab16348ed8bd49a5f0a8c1394cd38d5e1acc9074c6381f605f23b7c83f0edd311e0a88cfe97ab16343578955220a2f540a8814b23b233425ead10519fe051c4d6d1d919b1267e037805121d116369088cd30b1a01bc028908c8b1b163463f496d8f320f1a2c6cb6b0b1a267c4b689ad0cae192c17a8b5b8d3e0c224d6cb6b05c634ba4b6d1e7133e25b403d8d3100ce33ec5ad814b054a349407c82b304ea26b40eb4bc58f6a1dfc38349ad99f6069c35686af0d6603340d991471a7e34ac8af8299135a34dc2578bc5170e0cfc62349ad80e62dac16286b10d5e422469c844301821c2c38687111072209c3f087510f4e1c6440c825703c6005c009823d082604dc2e1854f0c5a35024cfc99f00ce2dac16286b10d5a1abc3599137054e34941b2921901d2065c0dd81bf19f634fc0a580850dea20dc38a87a5026a04bc257800d002a34dc8448d390886104c2a789ac933f479c35686b3010225b41538365037e267c69f496d9a6218a635686af0d6625b22c6cd3d0b1a18a41f68d3a97270dfc1e7458d9a7a1aec35686af0d6644dc1538d2506ca06ec0df8cfb1a7e16348fe46299a7a484466991e71a622e4c3148d2916b609140828d2700ba0472314c06716d60a9490c921b0c5202140a78d2f05c633ea5c9cd3d0d761ab435786b301f234ec69285910af62e4c631833f17a918a637c88270f661bd441b88111a763504150843f0c52117c36585710af634fc69281b303b9486e0758d3aa43300ec01f8cad242f349c90ac0f3051a0aca896c09d01e60a348965213905a1e124b6c9ad12da0cfc4b8521196d61ab435786b3150e2bdc54d89551a5e0cfc1848d3105be33ec0a4869f1a79483e0fc82a904e548364aa811b1579482e2b88564a413347c3658d22a40f0a9411d52058d2a480e35c882b107e20f23a5c81d0e95440e06091030109480604591ff803e05f28fec4a50aee30ea8fdc69f060947e606380d322dd432e0388105027d2dae8658b1b16d51a5e330846709b614ac34b46ef8dde1efa87ac2a521e9432e35990cb0d5e2a1a8fbc6ad0d660d82865c6af219629c28fac66f0d2947ce2ec8240a3df21343eac83f0fa9432e86586a323e643348f7884ca3e71ac43578ad723e3153c56551ef907e1dbc8e950cb8d5e1ab457b499f8d621ab435789ad133e153c4cb476da1961db2416c82f105947b638880c0a3d734c48828d0ea3d31f2c3f688528f7320fc3dc51e78d5e27128f2c4231bbd478e1398dac96371abc3598b1b23c6415a5b5c6af0d662c6c5b54bdd80d61abc3599107045a46146954b5b9a5234c432b864b0d5e1acc67d82fd059a2c2458dc6ad0d5e2c6c19e834717b92c6e35686af16b60cfc58d51e386822c22368c6790a8e1b428f0cddf088a379a8eec09f0d5e1acc8ee51df836e0da28eec27104de00c406c90e6a3b706b48855105836a44128ecc09f23ab1ac435991d4a3af027c35886b3007a338c8eac10702f9474e15b834706254746078915aa39f212c42490d8a29f34ac2ff8d388ad315a463f512f80d236dc6d8912f0352453a8d9c447088646ca8e6c6ad0d6606ec16f8368a2c303bc8b051cb818e033487e51b7a36e472c65381811959472e0c4818319a5444e03881bb2225468e8d18cfb033233fa8e4c1971a9a06640cd8d2b220a341a8b1d163238f01ac38787430182188c11a51c584ae470e06091390ea1470635886af1b6642246d851bf83d6172411a51bd904e1d028ddcd0719ba321c8dcc147025d46de6588cd9030e34928dac8270df105060388140a367)) (q (ReplayFast.packedGroup 6 0x1c3441b88270f5e1c643a08459243e02044e948cf9a7e06cc692454d859a49dc14e86b31726153419f8b628a9b088c0cb80d9019a019c35886ad0d5e233c63184af0a86153469b8b4f21122f44060870d104e419c3a088fd17b9318e3568b3e97a3088c90d4b93a4ee059c5b7c6ad0d662c345b1c54f16011c5630e81290446036c06c80cd0d62195c32586ad0d5e1acc6948d4b226a06cc17e8d911b421c5458985051b3642242118d99006a12bc1398d89061e2c041a08b8896271ac435686b324ee0cf41a08b908e2b18746a581b31b42036409491351b22195c32582fd044634a406d80cd0d621abc35987151b1209cc01a84231b3614143a1c6b10d5a1acc5898bd1068e2d8a38ac61d1a9606cc6d080d9226a36441118d290d621ab4359830f16de2d8c2a78b608c3b18743a1871492cf09d48e54743858a47da36ec067048a00fc041461d8e861b7430e47438dba088c3a1814b032e03640338d291b22487c5c98719196a209c3bc923b1b120a6418783488dbb088c3a1814b01b21acc36e8d291b222e4c65a923b1b120c3c4b34b938446060c69447438d5a1acc38a82c506c21d0c36ec2cd135a2cdc36e803b007e32ec8968d748dbb088c6988101012e070c09481c1029603a406d80d3019a019c35d86b10d5a1abc04286f5106e1b7400c8373084615946ef859106ee0de46ed8ddd07e20f3a59bc0d9019a1abc35981e303d6478a4d6cde107b2036c06983e307d237745c98dda8e871acc3568715058a0d840a58d91067a0d044b74715829603a4111819700ce18746948097243e1c6c40b870f0e2a030491e92248e2b46c46d3461d8446036c06686bb0d621abc4d6861d17aa1c5469382711a8246ac8a74715829603a41118197048a1bf414f8d408c3b019c0a58197243e1c6c40b8715106e1bd44d680e9166e187437e8083053e00fc623461d81d2019c12287430c3a0a7c623474381b2033435786b303c609cc0c18cb68c3b1c3c04b819701821d0c35886ad0d5e1acc11a8c470c3a471c62d81671741311e6dd82711b0d2cde033814b032e487c38d88170eaa1d0c387809701d2031c06c81eb052e030411a82b304ea095c12a92510c3a0c3c0df8de6935b052c0748197018e036403389ad012e487c38d88170e1e1d0c3aa8b37048a48ec159921504ea35c40f5829704ae030411a861d1b0d2cde0a580e9032e036437e8297053e48ec6dd49ad829603a4111819701b223f437e8297247634aa47ec22301b2091490b422381b2033435886af0d6606e411188fd1b2a368247ecc63035a06e49168b3711fa49244d648fd8d76026404d8d4d238212bc2c78db50af223f24d6d22d035a06dc0cb8067135a36b46a680e92366311c06051b3a45a4762623cc63035a48b46a691b324a526b663181ad220a4964623814b1359496692c91b318c606dc0cb80cd00ce1ac4359817d01f604bc38d88170e1e030492fc29924b70a6c6f35259835a499a59bd22d2366318c0d681b9036e065c0338de31ada36dc074809905322cdc06092538e1a209c38c925e966f06e406d80cd0d621abc359922f166e3812917c4451c1d46ce8d981b9058a088c6d0922d1b6e05845ea80db01b2034c06686b10d5e08ec01a84231c1e47562ff8e04a367088c06c80cd0d621abc35991d51b2b36549298d889b2b088c8d981b71b2248bc0b08bd5032e019c04c829901821c3441387991b2a489e6cd85ff1b4d365611191b318c6036c06680670d621abc84484231b320dcc1c084af078a0f7c6ca51b38d621abc8d951d9854236ea6bcc0db019a019c03b86b10d5e35fc84484231afa0dcc1c084af1af20f128a2c0db01b2034c06686b10d5e377c84484231bba00d41b984af228a090a8eac2c501b2034c06686b10d66489c11d518587be0f1a8b8c5c30479459e2bc845ea24f1b2c3154c63a20a088c682922d1a0e05845ea80db019a1ac435786b31a4617fc68c8b37884600cc0be4223a20a033435886b30446496492d8ca893a7036406686af0d66441c11691851a991bf603386fd0fc21d141168013000e449a111d1d5035a06e40cb80d9019a019c35786b324c6318c14e89d3044635b40a586fd0fc21d14883822d230a36da37ec0670dfa1c748b849d3a4c6318c14e91d5035a065c06c806701d2038c65891d9247633646a6814701fa441c895812e8447498c8ea9105036e195c325822305fa1ab44e98b3713ad08ce8b38232966f475488281b70cae192c11182fd035a06e435d854f0a8a163c59b49d3a4c6475488281b70cae192c11182fd0d62274a631d1d5036e06b40cb80cd00ce1ac435991d71aaa03a40a580830dea20dc38a8c62a4c705845ea81b7048a498c06c81ad048a499c8ea9105036e195c325822305fa05845ea81b9032e019c936809903d6494440b926f0bfe49d493992151b0949be0d6926f1add49de35886ad0d662d1c19f8b02a4eb019c0d6824524ce05845ea80db032e06e48ea9105036e195c325822305fa49b4928881703d6026406686bb0d621abc2ff927323563812939c29d23aa06b40cb80670d621abc22580c10e1a209c3a082350b9249bc938cd5f21123572937c71b24bd49b635d86ad24d249bc35d86ad1b0a361c9368d82a4df09c46db8dbb1b6a49b62c786cb0af22d3a935c8170ef549a66a682711a89499e074926581d6) (q (ReplayFast.packedGroup 6 0x6bc0cb80d901a6033403386af0d66025c060870d104e1d0446589cb1a9635349348273048a00c44e982c5027d272e225861d032e019c04b80c10e1a209c3cc88cb13961c3c40b87df0e1220dc37a834d0376036457d8bcf0d962dbc2828db32476060c6624bcf81b236b491d818319752dbe30e81970aa615e46da80d9247609c40e581830dba32ca57dcd89247648924f2c6b10d5a36b46d986cb0a0a31624e5c0db01b2033403386b10d5e1acc2038423006a0dcc1c082731b5e36244b691c091971874465496d8b924612465c0cd01b61ac4357834d037606bc225819700ce025c060870b10721e9c38788170ef6232c211837321121c34413879912da352c6b18d5d07c645f24b6c361069a06bc35d858f0d5e1ac40dd844b032e019c04b80c10e1620e43d3870f102e1dec46590890e1220dc3d786ad0d6625b4365830f069607445ca496d9bc237742bc88fd87c61162465c0970896065c1678ddf0a0a1df62ff8410859f1ac435186ad0d5e1acc365830f17220d3c5d085050a0613fc2fe85f71b3631b4163c2cf058e4122204c6b10d5e1acc2048d548e2b17fc5c7461d869a06bc93344099abe0c3c2ff8505171d0d361b0834d0446065c06c80cd00ce1abc3598cfb1a0a347c04b861d24aa10246838273006a07cc68082451a460a7c38a854d01c6495a38ac0db01a6170c2e483d71a2d1536888822e88130d34691834d1a0a0a5c1b08d1f24aa088c67d8097032e036403386b10d5a1abc2048d190a0a17fc62d86cb1a1e44d467f80e901821c2c41c87a70821102630e822319f6025c06d80cd00ce1ac435790890846345c019802306e60e042e48d1300820f7c1e387950f2e20dc41c878f0dc20e6400c848301fe047c6684361869a088c32b864b0d5a1abc35981bf037a0bf46878cfb1a0a0d841228d0104e2341c1878d230812089c586861b161110261a681bd1a0a0d841118cfb037e343c1228d0104e2341c187861d012e0a740d98cff01d2065c03386ad0d661c54204854d17391c5669186b10ca6192c35786b304b62e6c3a885db107242243858d19088a03022a6c1bd069a34141b08d23044633ec0df8d0f048a34041388d07012e0a740d98cff01d2065c06d80cd00ce1ac435785ff0c3e3464060908908461c3468e8d1706e6209c1f1896c88131ac4329864b0d5e348c2ed85ff211234621b0c34d037a34140df8d0f036633fc32b864b05fa0d8458d8b131a4618741118cfb012e0a74074819700ce15343a287e10e220304204843f089246a468c454d853a1ab4359822d067a0d044f04361869a06f4682861d044633ec04b81bf1a1e0a740d98cff01d2065c03386b10d5e15341178d230b92345c8448d19088a030438588390ea20d84683830f0bfe096a30ec0d9019a1abc35981e303d609cc683454d837a0d340d98cff01d2088c67d80971a0a06fc687829d032e019c3a287e10e2203043a088270ef21d4c1b08d0703d60c3c1a5825b0c3e348a1b0c223037a33ec0d98cff01b248ec911434d8cae192c094861d0e2a0d842a6833b05fa0b343be88cb0699233e35886af088a112493848cb8d661d0c0b38afa869b0a74111819701b203344678bdd0e82209c3bc924b06991df6166829d0446065c033824511fa233c69382712436232c3be8d2a91fb0914166829d032e1ab4359809711fa499c93481eb061e2c341a4877b102e471c6b748fd859a06cc5e888fd02ce1d0a47ec6b10d662dbc581454d8e2a187411180d913ae23f42a68d31012e272c12291289397153430e871501b2275c47e83611bce088c6988097166e065c06c80670d621abc14f844b139608bc3a287e10e221e740608c6301c6377c65d850524762f3c2ff8dac93971ac435785c91bba42246ef850513c9153606c861d13ae23f438a8223226a34944e582231a4a040404b8197048a35449348d6923ed0d8630e822301b215344eb83611a6244d469249d7836606fc6aa43618202025c2a687150c3a065c06c86ad0d6623f44eb8245225244d41b08d5124d235a61629267052e35bc22591af094a2d6c6b45129832e031c06c8067166e35d41598271242a498413a8dad1976379c14b80e3089647124ebc0d90c3a153447e871501b6033435d86b10d5e1acc4e589d7166e025c0cb80db01a6019c35886af1bc203ac21e80c10e121c2c38688371072209c37a87a70e8208bc2e18de70b9237748448ddf0a0a10341b980091b2b0f441ec808698c7036c06686b10d5e42242118ddd06e612bc22383ca904320fc410864093af0a5c6d68273247600d421184309397040438a861d01b2019c35d86ad0d6644d41b082c51396275c14b8d4d247610c24ebc0670202272c6af8443012e065c4e987450fc21c4493280c09397065c06d80d9019a1ac435786b32112108c6ae8035095e09cc09b8d4d0e360a5c894910691fb378c89a8d6c8a9b1c5430e81290446195c325833b059a0bf493b8b1b0a9a233c47e8bd10d5a1acc4eb833f13952f4604b829d032e031c06c8067048a36141598271242a09d46db8ccd1c1e38240f5830f01c610fc8e1825491fb0b3414e88fc972709d412a48fd8366025c47e8d5d1ac6065c03386b10d5a03ac1f1843b01821c2441b85650f5e2d8e2b8845e91fb06cc04b819700ce1ac435686af2112357c2b284090ae2358c07580c10e12) (ReplayFast.packedGroup 6 0x108c87d83811bb5058e47e8223027e48b48af80670d621abc0b3816319b2070c0d781b11be2343c6d68de7095e0a6c61a85ff069933665ee81bf17ba08840dd813f245a1ac435686af197e0a6c6838db7095e30d43108c36997f2f740dd813f2202413c111922d22be065c03380c10e1a209c38c8d511a1a46cc2578dd497bb23f48278223027e48b48af819700ce36b46f38d55053606040c180c119c632ec385912d239620e46ba82750dc21d445ee48fda09e088c09f922d22be065c033912901821c2c3878839102e1c9c3ef8c6f11fa06bc0d98cbf0aab457c35886ad0d6615545c8816d020248222aad243061e341c6db86cb095e155265fc223027e48b48af904f032e019c89480c118de23f40d981af0e1e205c3bd870d104e1e6438588390ea2034c0b38cdb197e336466e8cff1ab209d412a8cf103ce34026acc0db018e033435d86b10d5e02bc011805b084610b267fc6ad0d6645dc6678d13195133769169129225a43d48bb8ccf058a1b2c1a74cd98d5a1acc052818722ee33e46898cd0997f034c06c80c7032e04fc111922d22be413c8948067018231bc47e81af0366336c8c2870d104e1e6438588390ea20cec06d80cd0d761ac43578cd919ba47646788275239632fc8d8843099e3088c09f922d22be095412c81e71b0e36142ff8d7899bb034c06c813f0676088c916915f209e065c0339129018231bc47e81af19b2031c35e80a505260aca66dc6ad0d6636ec6838d131b6d336632b864b03e243d411e82f70bc60c22637d04f027e088c06d80d901a6033435886af22ea108c87d83811a65259e6a6818119b923f647e8223027e48b48af904f032e019c89480c10e1620e43a8872712ce0c3c0b6801304aa09d48c64967844604fc916915f209e065c033912901821c2441b87af0dea36d46a683e3030632dc8968d71007e11640e5808491fb088c09f922d22be413c0cb80672252030438588390ea2059c8d58d5911fa001c01f8cdb1ae232cc4b3825491fb088c09f922d22be413c0cb80672252030438488370dea1aec67885710b1e06f447e8c6f1ac633fc66c83e3028e0212637c52d02ca088c09f922d22be413c0cb80672252030438688270e3206048f18cd108da31ba47ec6bb19e2163c0de8571027e48b4111915f2252413c0cb806701821c2c41c875102ce1c3441391ab1ab214b40b287190e1220dc3d791d9238e12b463788fd1ac531be111813f245a457c827819700ce44a4060870d104e1c6438488370e6a1bd4351814b243e02140ea82c507c62c6c7058db518de47962fb85fd05a133c635886ad0aca33c28f1c181236633428e3c223027e48b48af819723b246cc6588d4d238e35128eccd07195234048e3d1cb1727079c5c951b380ce052c0984d59830635346a281e704ee0952678c22302ce0cec0e08d590302060c8d986ad0d6633c467c8cf70af21b2c5ca51b3820a047409f922d2252413c111915f032e031c06c80d300be015c65b9185197d356609f922d22520cec827822322be065c06d80c701b2034c06686b10d5e35bc6a68d6d230a10246ac91b18702108a8d5c13f0446036406981f1225a08f48db805d0bba08728c6c0c701b20aca8c2c06701821c3441387990e1620e43a883df06ea0f1c2e1823d03c645f692e8254a2ef33dc0c38ccca2eb04fc9168223228b2f5489ad14f1a81104e2ff8412a2530a648ec50fb8e1a209c3cc8373006a019c1ef9171078d413e224843b1c1538362bc904e8f2b435c3ca4df193ae378c0d88d6c9bb3482c22f4d95a36a1eca6b4c5ff081d102e14c830f002a005c0b6840b04b5349601a823a9a2712bc3658b88919f019c8c644b1888a1ac435788cf0896344a168c2d105924122255c6cb020214142fd85f502da154c2aa830d0a6212c425590489a2711240d98afa99f742247024c63802e103a1a6c197069a030438688270f321ac43578ddf228a42241628ddd095e46ba5eec13f245a36b4111915f01b6033403386b10d5e00fc0f3801904ae0dcc2ff91e497a3209c8ba4bcf8296487a39ec73d1c0211047034b6f9bc606f468749d38e12030230ec30f17150d3635886af0886111c6ef90891bb904fe1a681bb027e0d861b0829f054236421b0cda7053a379a09fc61d069a06bc0dd83610446065c06c80cd00ce1abc359813f1b4e35046b78de71c1e43ec04b80c10e121c3441b88270dea1d044e98dbb04e6078c0f98d87048a1b741168157058a37648fd8e0c93a7088c6a08097032e019c87d80c10e1620e43a880c7061e07ac4e5c25504ea43fa09fc61d069a06ec1b082230d621abc09f8da11bc634fc4e58db7061e274c222844915f745dc70249d3939636dc0f582231a7e025c0cb80db019a019c35886af01821c2c3868839104e1d443cc825b0bfe381484484231bfa0dcc1c085c9230a37c24e5c2231a7e025c0cb80db01b2034c06680670d621abc3598273006a078c0f984231b0a3814122803f088a153406085c30b921c246fe8837119504fe225861d0446065c06d80cd00ce1ac4357813f17aa34a44e5915f1a56453c06085ff2112108c386919d1a6e0dcc1c088271a661e648c249cb8446065c06d80d901a6033403386af0d6609cc91d8271006a078c6568d27012a00ec12280c10a9a1c242e185c9106e34dc465c6f51b2904fe225861d069a)))) (q (q (ReplayFast.packedGroup 6 0x69404b806701d610f40ea80c11bd61c241f490d698df10f40758b9380ce0f8c22f85430791268603381e3002e07ac1e391711b35102635d84308447032c0688181030633a487e8cc483ab025c07583e32275058e0608245007e1c348da8086827f088c0b180eb1a76058c07586b10d5e1acc0ea81b1036610248d489a1027e2e4c6f18e051c1e0c3c38a4b93827e26840b180eb081246a40ea81b10d621ab435786b317262e3c5c88c6f0d9632fa637c16318b703ac7054b9383aa06c40b180eb027e0c3c6f0413f827e058c07589ada45a36d24d0c40902c603ac8d48e0303aa14140b180eb0366382239ace0f095e348a255c6b10d5a36b46838db71b7612bc3658c36881307540d981af0362058c075813f245a36d468e8de1061e382c70486ad0d66344a0ead26702c7088c35886af02c6075469b908922e907560b18223027e48b48af819700ce075420481af036206cc1a58c6f01821c2c3878839102e1c9c3a887a70fbe1abc3588735211212ac3008b93020205b41878cd08c03348c3008de689571ac435186ad0d5e31ac6d691c11a0e36dc6dd86cb0956316a39acd171b623774300c101061e05b2204cca9037e07540b186b10d5a1abc35984090c02268484491e1061e2e445c7861f0e692686700873d087e46a2300c409027e058c65481bf069606f40ea8223245a457c0cb80c700ce1ac435780c10e121c2c41b88390dea1c9c3a887a7134218048448b93020205b41878d551bbe26b40a58413001202125c9cd0f1a32102c20946019bba0c3c5c94409827e058c65481bf069606f49168601081132a609f922d19520d2c110829b19bb44046d54ca9827e058c63781d5044648b48af819700ce03046549101037608846788cdd1aa21abc3589089044604fc916915f032e019c060870b10721e9c38488370dea0754686814b19fe104c6e34cff81b6034c033837300120f3c1ec808499e3058c6e24cdd827e48b46d54ca98e1e205c3ef870b10721e9c3a8872722be32a266dc40d238132a60cb80c70d621abc38989a11952377466cd08919a31df46ef4ca98d621ab435786b3061e2e4c5c88b8f211231ce36591d4934335bc6f390ff061e09d40b6801304a91c4e35886ad1b5a35346db8dbb0d96154c0e589a089631c4c06041d582c6088c09f922d22be065c06d80d901a6033403386b10d5e07540d781b1036623f41a5871b18de0304385870f1072205c39387510f4e1dec25890890df22c6c18786a30a5a0b447028c6d0a061b2c82b91e5069d2c6e68f85051a311be6707850517b912c6916871b061e1ac43578e011bfa14143658df7069e108c1628d248697497c91691291b5907561a581bd03aa1be42588d6e8df304fc91681630c0202fc0b281670446457c06d80d300ce06040c18735087e11148d48d1919d233146fb814b225a472c6bf8275007e079c12a8753104e1b8c37c8019010a0dcc4ebc3d9079d1cd65ee84391c1518068e084451b7507561a581bf027e48b40ea85f9a25233fa0eac34b037a059c0b18223027e48b48af819700ce1ac435780c10e121c2c38688371072209c37a87350e4e1d443d3871908122e4c84481d51ade275c6af82d1881635a20eac1650a5a059c0de81bf02c6088c09f922d22be065c03386b10d461ab40c081831952052c8d9921f08da0b142b2857103aa17e430085f70bfa17fc6ef8c6d05a118060a58223027e48b48af806704b62c6c00389ad010917e616286a318e6379c5ee8b1b0c0217e41684ca999a232a489691d8972735740c0818319ce330c89691cb172635f2204c223027e48b48af819700ce030438688270e32058c06c80d31b623534683814b243e0b148f9434b844604fc916915f02c631bc0cb80670e360d2c0e082210536030438588390ea21ac4357816719b210246fe4cd982ce088c09f922d22be058c637819700ce1c6c1a581c104420a6c060870d104e1c643cc870b10721d4435886af0a0a33648448d5f1a3206040c18ce9198a44b48e5827519e133660b28167032e1aec35686b31aba345c8d985430a9e163c5ca434b82c60d2c637c6b10d5e49246fe922f19f50d2e09f922d02c61c6c0dd88fd05320c3c111915f032e019c35886af01821c2c3878839102e1d443bd834b1bfa383c204cd6d211206040c18e0519ee33342ff91cb04ea09621a5c8fd05320c3c35886af0a0a2f74365834b18de3574844840898df1ab435981c912dd2f7635886af21f123f635886af1bba378c84485051bbd1c6e8e085051b6d058e111813f245a457c0cb8067209e058c6a08d2b18de0a6c060416391fa04fc91686b10d5e1acc0b1871b171e2f740df8dad1bce336c65fc5ff1bbd2f763588d5902c61abc359871b171e1ab45c88cdd04460704110861b171a33642f2810116e60f8c68e471b9ab23374827816517ba06fc38d8cbe9ab3337447e813f245a1ac435781c3036237c46d68de719b6343c2578ddf0bfe141461a4cffa4b636b238dc13f245a088c0cb80db019a019c35886af0382088414d8d4d1a0e36dc2578505236636cc38d8423102e0dcc1c0879b078a0f7c6d74cdd91fa413c111813f245a457c0cb8067025206ec5b78dad1bce0a6c060870b10721e9c66d91791bbd336e111813f245a457c827819700ce23f46f38dad0536030406d80d901a6033435886af069b) (q (ReplayFast.packedGroup 6 0x68c6f548cb83aa36dc15188ca9bb71abc35890891bb637f26f5c6af0d6242246fe80a30546058c6edc3e31c11140e0ea85031a2703ac7044ccd9b42383c329864b0d5e1acc6fe8ca98bb631be2e48b9a973b0a8c91d450383aa38142818b879bc61dee09f911a8c43025c09f80670d5a1abc35980a119a60aac6d0827306d20a7c0f181f3058a3614122822d0e8a1f8438880c1033244dc6b6450383aa383c222809700ce068c15080c10e1620e439387510f4e140c91682d11b6d140e0ea8e0f088a025c0d180670542030438588390ea236842818db70bfe0c3c0f5825a8a0707547078445012e068c03382a10182028438488370e02075404b86af0d660a8c91d826f199a09d466742c782ca00620eac2c703aa1884281904f2492025c0d281d5058e188428186e50536019c0608709106e1ebc1528167170e1abc35890890d761ab43598deb0ef6344a5c3cde113c344046e5496f81821c2441b87af0ef70f8c22d4503834a025c18782a50a0603ac70586cb0d5a1acc4f0807b12dd140e14c924900ce030438887e110321c3c40b877b00e6140c365834f058a2e1c3154503a492019c060870f102e1dec38488370f5e01cc35786b1211238047058503069e0b144b68b878b8609024b6c06711bb030438688270f321c2441b87af18dd18860ea82c70c4223744b680eb054e37824b6c2c703aa188446e80a30d621abc06e842307020dcc14a9249034a025c03380c10e1a209c3cc82a70dca019c47e8d9112da376a46ec0a30d621abc06e842307020dcc14a864b2112194c2ed9249034a025c03386ad0d660c3c46e80c101d646a470586cb173a17246cf48dd852a192c32985db034a1ab4359870f102e1dec46e86cb069e2e7465489e1044e367a46ec70f102e1dec38688270f32192c32985db2492019c6d38e011bea23741ef854f078918863108b87209f03a40758de1226e358a5c3d249012e06940ea86210dca0a6c03380c10e1a209c3a08709106e1ebc32586af0d620b1c84486530bb61aec35686b3170e37ac0b38b9d209e344e6ee91371aba163c689504f87c617248b38d91226e352a6f5c6af0d62422409f86ad0d66140c6f3c3651bb92e1e5c38dfa9b8b04fc35686b31af30d946c84d59858a0da25c3c29b027e019c35686b31b3e37840f585c906d20b1411a46218c961abc35882c72112194c2ed81d5034a025c35686b3061e0a645c386cb173a18840758d588c431b2c924806701821c243878837102e1ebc3bd8621069d35a61c08c5b81e610d2310c6cb0d5a1acc357864b0d62422432985db173a492431085c918b6367a310c6ad0d6618846cc4c5b8d5a1acc1f18d6908bd2e1e62d8da70532192c35786b12112194c2ed924900ce0304384870f106e205c3d7877b0d5e1ac48448e0124922374705850387c6140a46ec6ad0d662e741a78621844e2782281c54508b107563579249034a025c09f86ad0d66140c37281d5245a1c6c6d682ad06d2232c16282eb1a0e040425791af02ce2e1c3108b8883ab075415181d50a061b94163813f0d5a1acc46588dd06ca0d8246ec6b10d5e028c359827303e609bc13a90892492069404b806701821c2441b870111b935666cf85c91bf51b961108de683ab140c35786b1058e422492481a5012e019c6dd8d891b5a0a7c0ea88cb0dca35620eacdbb1b120a7c38d82c701461ac435780dd08460dcc0ea4d598e3204fc35686b306d20b148978d07239a36aa281c503054635626b4c5431711356616380a30d621abc28180dd08460dcc14a871b03ab07546da45039196140c916871b19ff48b46da83e32492025c0d28067225232fa465c0e301d636d491d8cc88a070cec1b086af0d620b1c84480a32492069404b80670d66030438488370e02140c465826f04e609d40f988dda4762374667c03b014d23766648cb5198632cc1f185c9048a233a465c6cb2492025c0d2833b06c2019c06087110fc2206438d8d890b9218aa281c0a3012e04fc35786b31b7609bc139827503e6361c8a0803f014e333a27fc0c10e221f8440c862a859f381c329864b0d5a1acc27f42c78a0a49240d2809700ce380c07582c7052a030438788170ef60a8c6d982cf054e377a167c2a50a0a0b3c70344ff8bb6467c5ce42c78a0a380c0758e0709fe140c92481a5012e04fc03386ad0d6633fc4658db305360304385870d0e1e20e441388170ea21c643bd82c700e623746ef8369058a0bac89b8b1b179e357a46ece070d5a1acc18786cb11ba037c07c8d259c061aec35686b30b1e357c689c57917290b1e09f86ad0d660b1c2fec3651bbd0b1e6cd81eb053631b40d280970d460c3c365825504b60d3c30b85fd058d232e03386af0d66028466982731b36009c01a81e303e60a7c6bf80c1048a00fc384854d106e170c465919e99ff141470180eb1c0e49240d28097027e019c35686b301ae114c1dd8cff1b660a6c060870f102e1dec689836511f9344e2828e070536069418786cb069e0b148f982cf834a0a6c1674cff81ae03442828e072492069404b813f00ce1ab435786b319a609cc6cd803103c607cc14f8d7f0182091438688270e8208b4162813b06d22c6c1668dde99e346d43a94cc58872019c1bc8cc499a3019c662c3e3078d32fe06090d70e11058e03386af0d66334c1398da103e60a740b18d849953) (ReplayFast.packedGroup 6 0x1c443f088190e1a209c3a080d706e6005400b816d07a6170c11a83470c55330e38588390ea21c9c0d1809717ba2e1c2058cc296ef068c21b8da11b4e1b2c2a985710af22ddc6a54cdd8e1220dc3d7843708b5330e38588390f4e10dc0ea8097081a2f7265ad2690396117a504c1d50d621ab43598dfd1b3238043658b91061e36c41388d7d048a2822658cdb1173a09bc6618b9f84ea029a2fec1a3012e019c004840b010e36c412282711af9058e0ea809700ce1ac4329864b0d5a0eec21d83e302c60d842ed8b9f1bc6364437281a50b92030462c87090e1a20dc41387af0f32117c2a385fc973f0d8421d809700ce068c4b74b639b122e7465a47358d96316230ec6bb0b1e075435886b31c1e35bc5c385790c3917f61dd83c507920dcc1bc85fd233e381a0b1c3e308760eec0ea809700ce1ac4329864b0d5a058c6f18d91034a1b941b085db0b92030462c87090e1a20dc41387af0f32117c2a383c88aab1e5c41c87a70819088e65d8b9d1b59058e1f1843b012e04fc03381a306c20304384870b106e20e43d78727173e058c1118b6316ed088e06b81d5027e088a0b1c0970346019c060870f102e1f7c38588390e4e037406881d502c21abc35985550e6a058c1388273095e34040f190571a092e7e38688270f321c2c41c87270e1220dc3d786f50346032c1f1843b03aa025c09f8067078a0f240048015010a05b41878459170e15c40e585c903b2352a5cbc57116ef032c0ef4967973a10c2424c0d7044704f40d180dd01a2025c35786b3006203ec082827302da0c3c4b341d58446413c0ea42c7818245a409841d583aa1ac4356813f058e15ba3a7c1610d5a1acc0cc91a31aaa1a4e17583688c5344dc6f045fd8d621abc2e3c0a308450b1e09f86ad01ba1acc11181d508a2379c09f86ad01ba1acc11182c706ca3782163c22303aa113c2fe82c71bbe44046e342c78c5217f411181d50dca0b1c14d83e3086e037406b8541012e019c35686af0d660de42ff8ba116ee32c45cd85c70bd617bc5cb823d173e198c0f190d904b61d3c4248753106e212c41387af10521e6422f8693098e0f12658c6b30d5e0f8c2f28b768c5310dc04b822303aa1b94163829b00ce05ac0608709106e1ebc66945fd84460754163844f01ba04fc35686b30c5217f40ea864b08a2194c2ed82230dca037409f86ad0d5e1acc2ff8b9b0b9235e2314c22303aa1b94163829b089e10dc06e8097027e019c35686b302d6030438688270f321d046e281eb0b92331411a8d591bbd0b1e11182c7245a33746d642c784460754372844f086e037404b813f00ce18a486b82c7173a36b46c49137053e344c8e486ea858f088c65d82c7226e066465850d78d76029421846298d5a1acc2fe42c784460754372844f086e32dc65a829f058d088e0ea813f044603ac3148cc8a0970b346edc5ff161133262a0919896eb11446fd462983aa088c07480e301d6332404e89dd061e038409f80770d62194c32586ad0d660eec314856b1bde32a470585db1ac6367c21385870b92376c2028b749bdf01cc15280de8c53075422786289953380c70585ff195127766648b9d1b6918a611180eb01c61abc3598e0b1c0633245ce8db5061e17fc4ee807b0c510b4639387510f4e0b42654c3bb0ca6192c35786b31952367a6edc3e507be37ba111c6b103aa1ab409f913f044532ce1f48458988f028c35886af08460e0401482a501be2da6079905c8447075409f86b10d5a088c21b856e8447311c14c81a303aa025c09f80670d621ab4060870b10721c9c3a887a704462da41688cb296d3088c0ea813f0d621ab44d0c5f70add140e0d180970a0517de2288e008447075409f86b10d5a088c2b742558ea2025c00b837b04b614b42fb904a8447311c14c80970346019c060870b10721c9c3a887a71bb60b445b480730e1a209c3cc830f01ba380c1f189a104aa09d41f180970346019c0608709106e1ebc1118d5f16c642025b4cddb0776311c14c80970346019c060870d104e1d0438588390f4e1d44393830f0ca6192c35985db05a2366c167919f03d608d41a08b6885a3068c04b82d09bb7311c14c80970346019c0608709106e1ebc0ea8e0b19a71ac435690f4988f075462386b10d5a04fc89f4c4783aa04fc6698c470542068c0ea8097027e019c35886ad01821c2441b87af21ae48b46ed90f9a45a1ac435690f8a1f704fc8bf50f99b6a43d61f18dd8a1af311c15081a303aa0b1c6f54cb3a07237da163c0a1012e019c06081d5027e1abc35982a304e22e74137827304ea078c16391930e1220dc3808097199e330a163c09700ce030438588390dc232cc01f90571b360de4163505780ce1724122854c99671c2c41c86e1012e019c6bf8cb306f200ec1634deb8542025c0d1806701821c344138799027e1ac43568db31b12344c6edd0391b61344e2e48cc51b69311e0ea813f188e334e8c9873c988f36ec0508cd306760d840d1809700ce03045c3c70d104e1d046dd80a119a6369c19d8361027e019c35786b3188e0a8c12281e504e608b40138031058a0b3409d8d228c430b3437e450382020b348d741d583aa140c3108b871197344c04b81a30d5e1ac48448ddb1c1e37f4224829b00ce030438488370f5e116c704462183aa383c35786b10a0642246fe8449012e36dc46586211bc6))) (q (ReplayFast.packedGroup 6 0x1d3c89b856f0aa90d2e1a58163027e1ab4152840a869703fc0b1813f069a0d2c38a8de32326377238ad22d03aa04fc35886ad0ade187635886af0d6637f46db8e0f21120c3c38a8e048697025c0338163069a0d2c060870b10721e9c91681d50d621abc30e8908869b03fc0b1922d03aa025c09f80670d621ab41a685f901821c2c41c87a711a636b43728de3082615ac6238dde91a71c2c41c87a702c648b409f86b10d5a15bc465c1d5012e383c6db88cb082638121a6c0ff02c60a94916807303aa025c03386b10d5e17e4060870b10721e9c30e8dad0dca104c6ef80a30699187607f8163054a48b403981d502c204fc35886ad0d66187407c80df11a6245436592428c3b1c3c40b87df0a82058c91681d50d621ab4359861d0d962e442a9830f0af23532485c09d014610c207fc163054a48b409f86ad0d6603fc19d913706d244043a782c505d6088404b80671b560a6c060870d104e1c64686921f02963542209c37908251cde35886ad0d662e445c58547170503fe07f8737034615542288ddc8e6f03fc0b1922d0bf2075404b80670d621abc060870b10721e9c39b89099b5a377466c86e48e6f058c91685f9012e019c060870f102e1f7c07f80cb03aa04fc35886ad0d5e1acc66187370e820c3c5c78b910bfe186c5c685d91bfa113c6fb47419b6e11446d84737a45a1ac435686b30d962e442a9830f0ae215e40ec8d4c81ff058c09f80ff0346068439b8d0e81ff058c91685f903aa025c03380c101fe1c2c41c87a70e82378c2278ddf06f210323a0c163245a17e404b806701821c2c41c87510e4e03fc06582a503aa047c187816d002645f208fd22d1b6e1c2441b87af21f103fe1f1816303aa025c09f806701821c34413879901fe1b9408f87378e6e36fa08fc6b10d5a1abc68784af186a0f2430d8c3681ff025c03380c10e1620e439383e30196058c152807303aa1ac435686b30e820c3c5c8918516e605b43658df501f603fc67c805f0756047a3a0ccff02c51cde03982e3240e00c40a14555834606946f141638ef6058a205c6b306c908ce11980c0841f0a5c883416382c6083c6f043cf8dca364435886530c961abc35983bb0b92176c484890b18ae2e3406f82a31b5a0abc1298a56841f075409f86b10d5a083c21b856f086e1ac435792491c1e11242228cfb1225083e107816321f6075435886530c961ab435984511c162dd46cf85db0b922e3462c833f1799083e0b18d9f02c6083c1b081d50d621ab435786b308160eec84483cf0aaa0c3c5c78c7317211556704807503aa04fc35886ad0d9624542aa80df054636d22aac0f913ba060c6b143cf8346025c03380c10e1620e43d387510e4e07545c383cf17b9102e0b181d5027e1ac4329864b0d5a1acc2ed89131c1617244848b8d18b20c3c3658b9f1b6d083e0d1816303aa025c03386b10d5a1abc35980d101ba0d840608709106e1cdc7048d9f1c161b2c5c8830f1b6a2774138827304de00ec6c181e304ea091410743cf881610320b1c163079e10dc87d43cf879e36440b1813f0d621ab42aa856e8e231ebc22f455583aa025c228844f1bba1b946ef85c906f21554662470190721e9a1e7c3cf0c0310ec21f843917b90f3e0b1813f0d621ab41e7856e8bfb028415180de879f068c0b1809700ce11441b080c10e1220dc3d783cf19a636621e7c0970346019c060870b10721e9c38488370e02113c22880dd01a2075435786b3079e0f8c2fb8df7082210342ff800919610f3e04b81a300ce030438588390f4e1d443938709106e1bd4325865308a2176c22780d703aa0f3c6fb85fd08190f3e04b81a300ce030438588390e4e075409f86b10d660f3c187816d171a03ec08085c9027a348a1e7c0970346019c060870d104e1e645c38deb0b9209c44678cc5048a35fa0b1c1d5012e019c35886af02c61c4430083cf1bc636446ee81a500ea42246ef836101821c24385883710721bd43d3840d06e6275c50446018d621abc21e843915f50f3e0d1871102c6075404b813f00ce1ac435686b306c2030438788170fbe244c03a83cf1b42369c3658b91122a154c18785791b12352c15180f901bd0f3e35786b12112025c0d1806701821c2c41c87a703aa1ab43598cb5079e1d041878b9116ee068c04b81d50e1620e4393830f02da03ec03a813f027a18023a0c70b10721e9c0ea80970e810f3e1ec807506e60f3a65ac6af0d62422438588390f4e075404b86ad0d6632d466d830f172234045bbc41316ed340609f8cdd0c39336e03a870b10721e9c0ea8097027e2e7c66d4cb58e1620e43938709106e1ebc37a81a303aa025c09f806700120054042808702da09141878cb519bb03e40eb49138d621ab43598dfd1c021b2c5c88913061e36c45cfc2a30d5e1acc050826f0efb0ac406f471182c6075404b80670d621abc06880dd086e1c446f18ddd034a42246ef83610dca0304384870b106e20e438087a7081a00245cf877d1b592e7e35786b3173a09bc5cf8cba94131abc358908900ce1aec0048087048a35d489684308e2310dc0b181d5012e019c35886ad0d5e1acc0d1836101821c2c41c87a71412422466187110e820c3c2098b9116ef1b2c70247418d7610344b391c08e23058c03381d5086e025c0d183610182330c504813f0e1620e4393870f102e1f7c5bb8cdd07b2) (q (ReplayFast.packedGroup 6 0x18060738cb70bef013c89844ab89560a6414b8d9089571d3c6d6442387b202420bfc505109103fe3bd80fe82c715bc702413f91ba348a07fc0ff17aa04fc03386b10d5e1acc0b18d3123d61b9404f817f23ae00cc0838ce3028e12ac04c829b0bfe377c84484231bba10dc22787151bc2378c1f181a9220512ae0b18601054636b20b1c13f0d761ac435781630bee48b488584ab0146108c6b48dee8bef058c07f813f0d621abc35985f70c3a028c84484231a6e00cc0bf461d8bee058c09f910b01fe04fc69b84ab00ea2e7a2fbc163027e1ac4356856f0c96194c1dd85db06c2058c07f813f00ce1ac435686af0ad617dc20380a3084600cc1b9838121ce34cc6a08d3f233a0f7c22486cb078e24bc3cc88270e1a1c5406045f7827e17dc885861c8bef03fc2b58361027e442c07583bb0e7a03fc6a08d291a72172420544ab81fe45120b1c0ff17aa1ac435784ab0c5215ac2fb922d22521b7c7058db50bfe058a36fc0d7245a187488286b10d66034409f817f006203ec3148437240e0b1438a8e091a3a36d42578099235d187607f8d3a8bef03fc25586290ad60374068813f0d621abc35983610bee34ec882817f006203ec0838273234e1c5430e462981ba034407f8bd5027e1ac435786b31c16113c69d8e0302fe17fc01882731b6917de32586530776176c25580ff0d5a382c69d8d9f1c12172488286cb1a3a12bc62244ab886e037406b80d101fe04fc03386b10d5e1acc07584ab0bee15ac314922d22521b7c882817f006203ec083823d0e32101c84491c11a2e339c04c81470182481c38682c517a11c662ec84528c5303fc25585f70ad60d8438c45f781ba034407f8bd5027e17dc8c9844f0c5217fc6fb471981d610dc06e80d1027e019c35886af0d661b7c882817f006203ec08382730c3a101c84491c11b32345c6738099059a051c8b2461d886e03fc5ea80670c3a0264060870d104e1c6439a85ff1b3634644698ce88e6b019c6918cf911a6369a30ec43701ba034403380770c3a3624683809b059a03048b491ba8dbf03ac21b80dd01a203fc5ea80670d621abc3598d371a8242248a78d3904e22e74137809b1a4e32b413a80c1007e464405344ab81ba035c06880ff17aa04fc35886af0d661b7c882817f0062041c13991290e6a08f42e184ab089e24241f180eb086e037406880670816187468c8ce9013200f40a3910289571b7c882873501ae1ac435980d1027e05fc01880dd047a481c16285c30d5e09cc89483e301d610dc07f80670ad612ac07f856b0d66037435780d10d6204fc36f817f006209cc894810701f64414075843700ce232c04c80c10e121c3441b88270f5e1e6438c8b931a3e46e467b48cb8d66037435780d10d6204fc36f817f006209cc89480eb086e03fc2b591050d5a36ec6db8d070d9612bc481896c8e6b1acc06e86af01a21ac409f817f006209cc08380fb220a03fc5ea86570c960bf439a844f119624260d38d231a3223762ff8d06919744a4075843701fe2f5403388cb0e860264060870d104e1c6491380670b92348c67c88d3859a46e2465c3bb0c96194c2ed80eb086e037406880670d5a102c7038d9b0c3a346467481eb0132232a39ad1050cae192c17e86b301ba1abc06886b1027e05fc01882732252041c07d83e301d610dc07f80670ad6234c39a84ab8956026465f48d381fe15ac1dd864b0ca6176c89480670d5a383c6db8da11a3e33dc04c85c903d6232e166814722c62d5a39ad12901d6019c39a8743013225ba3a1cdbb0b92362239ac3bb0c96194c2ed912901d6019c39a809911b91cd63568dbb1b12341c36582cd16ad1b7e1f180eb086e03fc5ea80671a820a8436f922d22be453c22787428dbf03fc6a082a107c60eec075843717aa1ac4329864b0d5a176c69485c90dbe453c2278d3f11961cd236fc0ff00ce09c45ce8d27195a091436f48cb81fe350469485c90776192c32985db054203ac21b80670d5a15ac69f86cb125e23723a7c29d1b111d0e2b58cbe8e2b03fc09f80eb221634ea375d13d0de9180607f813f0d621abc3598d311b5a027c300462981fe04fc35886af0d6634dc3008db08c3b03fc09f86b10d5e1acc69c8db30c0345ec0bf456b834e06ac68f91051a7d102e033809b0dd6331207fc77b01fd07566c886e50d62194c32586af0bb637742e48c5681ff03fc07580e303aa1ac43598de113ba0c3c4ed80ff03aa1ac4359807b12d10da6589874284431ac43578afa82c737ec8448e02823f1b2c2e48c5881ff04fc0b1922d01fe10dc300822124920da43728445023d0da692481d5027e332430e42218c0210dc2208447023f1ac43568e091c06311c2b540ff82c60a9409f80ff023e068c314874e823f03fc0b182a5245a025c09f80670d5a1acc08f913706d20b1417582211b6a0a6c060870d104e1c640338d63179e347208fc11f01fe058c91681d5069a378438a8db50696382a1a6cb751b6a382c6f0861d06971ac435686b3061e1b2c5c8411f81fe058c4f080ff02c648b404b8067023e17e40608de10696234a08fc0ff02c648b404b8067069a17e40608de10e1620e43d380ff02c648b40ea8097023e232c2278e0b0826380a1a6c0ff1bc20d2e07f81d50d621ab4359834b061e2e443658e0a869703fc4d6816281ff058c152813f0d621ab407f834b0346) (ReplayFast.packedGroup 6 0x1d143f0860123d905ae359808d01b21abc066830d04e609bc13a8b9d04e2047c04b819702d50c3604686570c96022c17e811f061a102606380d30812013c364416b8df205aa167c0ff193e15a464e8c810696321c5ce818318e90956282834b059d088e365857918a1058e2c885648117023435780d9018e034c06686b3035e058c5ce82730042022c07f8c75030632020eac5791715058e04681bd0d7606bc2c780c701a612ac07f8569193a321c1878736823f025c0468197230e1cf41b0811f1bbe36443728ddd166e0de42e481631a1e04040ea85ff1b5a088c1388d75008a006437088390e161e5c060918101ca37c20eac64b1b221b946ee85c90ca6176c35786b311a5058e3728129035e2dbc6aa850503aa17fc0c18222823f192c04686530bb6195c35686b3023e366c703919f02c60bf468c82cd160e2d5c19f8b1882c7380c35d86ad035e06f46af858f1c0a15e43658c60823f02341b0864b0ca6176c39e9187012e065c32b811f05fa09540d98409014a2e7428381630bf616345b145fb859a17ec1878d0682c71abc3598163061e376a186c0ff190e0c3c18645078c96194c2ed873d012e03fc35d86b3193e369c6918e0b1c0235bc92182cd020203b458391af07822bf4200842c84ab047c35d825512ce1b7a08fc08d01b2033435786b3035e06f408f870d0a0e1b7e36f8db68df303dc01380210d930fec047450786d209ca0b5c0ff193e1114642806b02d50da607b8220823f192c32985db01fe1ac43568c85193e324c2b4811f19390236046834d973a1022110c0270042022a0b5c0ff190a325c6418c75053a0114073813fa472029a046c6530c961abc359808d0846068c2aa8ddf1b2236b437291930bfe176c6ee81d50b9205ac5cd408da2be03fc35886ad011a108c1108507027e32346ef86e50bfe0da41a6856f079f0eec47e83ce869b11441a6436981ee075a09fc6570c960bf435886ad0d660c3c09f8d9b1a32381c1668b0d0d9640e4702413f861e0eec32b864b05fa1ac435786b30d920da437c8b8f027e17fc1668da68df30eec36486b10d5a15bc37c43698cae192c17e845106d21be62828b1b059a3682364c30f0d621ab435786b316062c2428285ff1342383a283c2210846192c32986af0d66176c28388dd1bbd141e32586530bb608842118657011a0bf4359830f0a0e366c68c8e07233e0b3458345078442108c32b864b011a0bf412a850722fd17ee35786b3059a345c691813f18dd141e1878507061916366cf87411a95141e06580d70a031aec255c431085a013c828430d81fe1abc3598c8518fa412c64f4255861e195c32582fd06d214143938e0e8443108c32b864b011a0bf435886ad1b5a36cc6c48d071b760b340b183bb20721ac43568db70e361b2c5a341639b7631ac35886530c961a8c35686af0d6636c42ed8743160e2d0c5ab8b55061a141c28086c90bf617d4824408d811a108c38c8715011a108c12a816323260eec25582211bbe23f437285ff079f378c6aa86bb0d621abc2c78de10af23132110d1930776108c8af830f079e16343a782208b1b0c3c8c983bb0d621abc35984450bfe235c5c7850505a235b441c870b018203b48cc43cfa3260eec37c82cf9c1e1aec2c641638e3241ac32586530bb61c6407b86af0d66058c6ef8d911bba1b941e785c90bfe232a0b1c6b10d5a0c3c39a8e07059e1b2c0b147358d621ab42b7870d861e1ab435786b30e1a17fc5d086cb19991c3635d8e0f0a0a16362c787351c15108e89a858c84ab023438c8715011a1c6421b80cb00e212ac8af86b10ca6192c35186b3069a15048c991870bb621246ef8c6d1b3637dc3008e07061e17240608b8d0e161c3441c882704aa1e6421183c69093192c329915f011a0d348c985db0a8212ac35786b3109223766c88ddd0dca17242ff88d383aa232e0b38b9a90930c3c4248ca923312126187864b0ca6176c8c384370d5e1acc42485ff05a22e6c41c870b018203b46a585c91ab9212621b80cb1b4e35bc0f580ed01821c2c41c875113950d3622983bb069a377c3bdce051c0e0c3c3a7c6cb1a490d3635d858f086e12ac1a68de31b42383c6b68e0900d61d06076923305a10d3635886af0a0a0d3439a8d550dca15e42ff8c4c8e6b1ac4359830f06962e2c2bc8d6e8e4f17fc666471981fe1ac4329864b0d5e1acc6428c8d192a327c18785ff171e15a48c985db18de324a389c71302751c56038813d0e27007c87446019c0603b46af417f81fe32040768c96811b01c4255915f01fe321c6d98d2b1b1201ac6dd844502fe023430086b10d5a1c3c40b87df234a03fc6438db31b7611146958dad0d9614142a9857120c5023607f8c871b6636ec2228d8900d601c4255808d0c0303043008db48dbf36ec329864b1b62176c3a189e4811b03fc6438dbb088a362403580f71b5a01c4386870f104e205c3cc87df0dbe1d041bc8743078e0f64046801f02791b7e22286cb0a0a2e5c2a9417f9b6636ec2228d8900d634ac255915f1a9a05fc36f86b10d5a15bc38788170fbe36ec2228db70a0a1c4a0bfcd4d1b6636ec2228d8900d612ac0bf86df818218a60768db482ff36ec2228d8900d603fc64380f70e1a209c3cc817f0e820de43a18db5078e0f641ed8daf01270154049417f8e1620e4393817f1b59187606f802b0279))))) (q (q (q (ReplayFast.packedGroup 6 0x1cc63f68730901b20744064803903a200a3d1c81d0f451fde40e87f68dcf212c37348079096201a3fec84b0ff91dfe3bf881a8fc71dfc3f147b58efe1ed23f0c7e110311cee3f0873a8573205c15c47df902e1f7a3e8c8170fa11b8641c86e08f2320e43c846b9908e1ae2409c8450d711eb641e86b88f4f210c35c476190821ae2320c8250c811b9e40f864085731d8415c40198dce0062371c6e300311b863708018841f01ac1074799820201a48a6477b80e6481a3aec6a924311b4635286d08eaf028485047518142428a3a7c05d211508ee039823a8c1f1abc307424380e6090a11fc073047d08f6039823c848301cc1204273814209ca135c0a104d509b6050826c84df028413747458142411a36dc6ad0db51b5e35686d6865f1acc19746d58d5a1b5236cc6ad0db11276335849c8a3f1ac428f45218d621482291c6b10a451476358851c87a301d41e8414380e2050a048c06f012102be04e80ae827b01c409e45c18cd21702250c66b0941126e335849a893f19ac24f46118d5e1842309c6af0c251836357860c811f01bc04746a18cce1a8219ac6b306690cc63598330865b1acc1964743813e40c20bcc09f02f105de04f817682fb027c0be45258d6214921e9c07507a50f5603a83d48183101c06043cf81420f3a2b5c1a30ad51d061c390708e7b014c82a473780aa417a39ac07320511c9e07f8c9e8e3703fc64d471981fe325a389c0ff19291c3e07f8c928e1b03fc647470b81fe321a384c0ff19091b7e07f8c828d9303fc640465781fe31f2314c0ff18f5187e07f8c748c0303fc63f45fb81fe3232280c0710a0117e62d380368bef20743ae458d835e050209dc071035e04ea2aac071035e1c4a280c04f21d112ae0d981d6892f1ebc22e442380ae04721ebc1b3069b161c0ec422380ea0f5a0eac497024d058e2c381b30ad9030604591ff02c6022c06081d5226e03dc87b84aa83ab022c87b85f682f71dfc3d6416384e203061a686b301160a9c3568365018e034c28080c101161acc15386ad06ca06fc0639137221e468c0b1809b01fe321464e8c8708860a5c0f582b304ea095c111875081830d34359808b054e1ab41b280c701820acc06991170d7a05ac14940c181fe05ea05bc0fd028a04ba045c08b23b602dc04580c101fe32348a38073211905ee64385ff193d030605b80730116030407b81d4818302dc04580ff192a327c07f922d190e17fc2228299220a31f40348c81033a026c0bf80c10e1620e43a887a702f609d46318256879f1abc3598d2e816f022c8ed80b684e303fc64540b7811602dc07f827119190d2e2bd845885a3041c01b40b78116441432b864b05fa02dc138c0f700de075604f86b10d6648020b1c06900d6341205bc16116d603fc6428c95190201ac14e809b033a327c22285ff190e47741388b9d04ea320c63a80e5008a04fa045c08b245a108c0ea808b016e03fc64680f502c509660d9858a83ab02dc045922d0bf2075412c80f9054a01cc1688021047a17940484259861e48b48af80ff192a327c1a581b32326324c1bc80ff193e17fc22280f9054a0acc13a82590eae1f843d5840e861b06bc06f41d5811602dc91680ff0d76321c0ea80ff245a321c168c0f922ad0b3e21c84451c15095606380cb0add07560278055086502de05b808b01fe323407b816380e6140205bc1d5016e0b3c07f8c9501ee022c703922d1b66068c2fc82a522be380c300843f0182058c12a42cf80d201b468c858d1bed095607b82a50e1620e43a8925d2439058e9168db301fe325403981e303ce08f46bf8053061902de0ea808b245a457c12a82cf079e02dc07b922d0bf20a9403986bb0d621ab42aa85ff05a220e440986270b8608f4010808f0806058a2aad11f1add0f3e91686291a990b3e045922d22be075412a80f7034617e403982cf061e0f3c2aa84510d920fec2ec802307a1155635786b30e7a030403688d70bfe38021e7c30f01ee0a94039870b10721d44159827504b248740f181e7047a0c3402985ff1b0d0b3e91685f9054a01cc6dd8db5088a0b3c6d886f90bb208f2167c0f70d621ab403680c10e1220dc3d78dd9245a01cc1ec83db011e01546d74255834648b42fc80ff0d5e1acc64f8c87088a17fc18788d705a2088e41c870b02fe03020eac08b245a457c03980ff0d621abc2aa81d5191a377c6d68d551bc603dc22185050dca17e42ff890d079e377420987a710721c2c06080e5222e32ea0eac08b245a07543bd8db283ab022c1678555245a457c0b58255044635b4076843903a9095670482551b69075635d858f22521abc35981d50446383c6db830f0bfe079c46b91c304b5088e35d858f0d621ab428282551b76088c6a641d58d621acc6b88d851a8a0c3c28281d48b1b06f48c9456980de014c047450781e2075a1a5c0ff190e15a41a58c9c895745bc8db4409809e0c362f2808e823f1c3c060408d809e01bc898408b8d5e1acc04680cd01b2065c0458d311a7234a404d806b053a108c6a08271173a09bc2228d27195a09d4022813f01ce34ea045c08d0116047c07f8409191905ae029908e8117047c04680d9019a03fc32b864b0d5e1acc1b0816b192a366c04582fd1a320b341868db30df209ca186cd9b00d6381c04b81970d5a1abc359830f03d62c3458486cb0c3e186c70282350366) (q (ReplayFast.packedGroup 6 0xb5c8108de78de220d26f1c5450a15378601d8085244220926efc18903023aba687cd0f0911377676081831ea5376e0c38ebc9bb30aa40fc823c9b8f44940974dc5854a36d26dfc6310c7612d20ffc1ff0402197a6ddd027098e150c6dbc7d50fce15fa6dac1f104792e2e1bf8b8a9b6717241e44db18136110c3f64daf9b5e15d42bd8f869b5f404c2bc8f849b5b06dc19481769b5719dc3674da781f206c406f4da181f2367e0d980de9b370a8c1418d9983e609aa6bcc1b11af136468e788289b13410c34a45b78b2e16da6c3cd6d01be027c8424c5198a20f126c2cea1029e3a226c1d1ef0a1535fe17f86a09afb01740914d79854e0d7a6bac2a7056535c66ca845a9adf1fac4094d6d81420aac06f4d6981fa04047454d638dc21bda163c069058d33c667891fc9abf01846aec5bf04393566346865e9aab0374065823d0042023a6a8c1b5021a050a68bc44d1a2d35360cd916d0269352e0db832905560d7a319c52f0afa1f9c3f487b9105a122c31990209a8b40d43664d3f8b2a16ca69dc465097a122a699c7fd0fe134c62bf8d2f8fd6214a693c53b0935049e08381768243049c00f81209a4b0eac2504d2388ee1daa68fc2ab06cd347623b849a9a3313ac6824d17870e0f42689c7f51015343e3df88129a1b1514683c5290afd341629b84770939324e30a8c928a23153c2884d0188ee127a67fc33f062933ee35786c499f3167467bc41f0c1933a623b83b1093d339e2a384c70afd32b63378cac8f771eec2444ce38f4e336e406860699b30ec42e04cd384c60cca668c59d0c19333e19d832e999b14e420f851c999315142864cc38f7e20cc8104cbb8cde408265bc3930b6132d623b851c8efb0abc3be4cb3866e1b1263fc52b18fd32c6909836c995b12ec8104ca9863a1b1264fc4c11919327640687a699370cec1b64c9784c6183a64ac2630659324e04d80991901323e416880a991b480c8104c8b8a62025c04a8c8783a20642642c75d19071f5c41690209903165c3034c7f88ce143a63ec2ab0652477a63dc06b0f3a462c88e918f001e08ba63ac09d01e2037a639c01f042d31be361842c98db14e42914c6b86fe0fc483f46418b9a200c320434f861e0d3a631c5c707024172630c05d04391bae1e386eb010d31662d1860c98af01041ef83c718a31bac0424c47813e15742ac80df186f00940bc4c35836a04340bb4bdd8a321d0a5eac0f717a301548294bcf834e0b340974bcd820e06b40bb404781ce011c0534bc7963202ba5e0c1bb027917e62d485f8973b0d945ce835e973f03e45a34b9d8d161b521c5c38b0712197a5cdc53d08592e5e15390ac9727119c2844b9183ca1b74891822c971f015c8434b8d87f2023a5c5c3f307a12e1e079915a970701c40dd80de96ef00c408e4b75858a050222fc3ed010a1bfc3da845e96e743241b54b6fa226007c8304b6b83760a9c16f835e96c714a43b04b55887e32fa186c07106192d1e06c81d6968703e44844b37a49e1c144124b1b837e0d7a58cc28f0d892c4e1b382bb21092c362d1861296130dd41e24b07827a00cc83f4b0387060ee257ec45104452bee22883d494af16743094a0986fe2796228907e93c300d410e49dd87e641fa4edc2910d89275e1bf907e88c3365423049d38cce1b124e5c4af026d26b6161811c9343170c111496f8a7e1b1210fc1f7043d25b68da808692d301640788291015d259e2df83b8925f06ec0a0491586fe0ee2489c6b90f160db21c1c3850706197a486c083224a1e62484c1b103ad240e028906091fb04148fc813c91bb041409e48d787ee0f52469c14b0f310bee1ec84f885e70bcc32882fa919746241e3484b8896449a09fc095027d1536035854c846701ac11946f38d4a1bca424c4732139211e03a90768817110420546e980da1ba2422c19b22a9210e04c921c908303ac659483f887a459a209c09b0825140e14e8502907b01b48df48398d4a466a1b1c6a506c520de5e08bc6816f066c05b440980de1022417c19b2365209e21d8cd0904b025466748238d56474a40fc6a521e1207635290cc90371ac4837408780ce021a041c0670105021603380848113019c04446098d4e1822303c6a70c0d181635386048c071a9c30145118d521442286c6a90a19142635485088b6b198c2da45b78cc616da116c06b0459029e04a80a684af026412b416d812e05b21e3c06d078d103e04d840e878b01b41e243cb80da0f2a1e4c06d079108c60358230846b01ac11a422f80d608ba09bc069026d04c60348130826701a4099413580d204d2097c069025d103604d840c8823026c208448d8cca1232247c665091d122e332848a84b7026412d46958cc21a52366c6a50d990c4635583108a1f1aa4287450b8d52142a40cc6a920750c5e3558316862b1aac18a43138d560c4a34cc6610d31122633284888d9f1a9436745b98cc616e22d8c6630b6116ce33185b2902f01c48b74811905e208a400c82f10011f1e41787c68f4320bc3d04767905e1d9a390c82f0e411fd641787f48f5b20fc3d6475b907e1d6a396c83f0e591b8e41386e28f9f209c3e74739904e1ce23f6c83713a51e9641b88108f1b20dc3d2478b8f1a1e2a3bbc78d0eed1d7e3c6875e8e9b1e343a647338f1a1cca392c78d0e491fae3f687ea8fb71fb43ed47cb8fda1f2a3dfc7ed0f7d) (ReplayFast.packedGroup 6 0x31e40398e2318ee07940f781ed1c421fc441485bf0b6a4084494437b846a0b1418341ed83de07b437342cb80de31e40398e2300e2386c63b806510b22404165806f1c650b2e2e4829f231e462c1e5801506fa0dec8d782d3059640843738828a29f053448ec4a710dd245e2c388899c5e0f8471646338726164c2dd85a3122e247430a85b085f701bc2b8863310d6222470982fb1c5d38563cd918b20f2463c0068130911315c48a748798b2e18542d9463390f2076470a83e522aa38541f283df0c6607644358073004e403c44485bf18c12226444914d9f6209147ea4e1590d638540ec8075202d18ce0ec863300ea3c6a319c1d907be0f9478b8633076245dc8a68efca2ef01cc781824510d622248aac69922ee20ca319c3e507b20f7c78b80731e0621ac43f8efd048a18ca8a7c86b1c293d367f5896787be3f9243fc0290036259a319c8890c6621fa756c5bf229930de61b8f4d030e3ae261bc18903023ab20ecc0d3018a076461b83ed07b221ac27c919f10c5451e03a80711e5a051c7784f3388562c6271ec66f0d99387614782b2986f21ac61b8e1589ba13144804c3780ea217403788791cfd24b619f90d890bb0f6c1f183e107b201bc42e88751cf523e61bc840c90bb0f644358e1d09e22172477c0d3186d2176014801b07b238741dc85dd07c60f8422a845710d6468c477806f00e6396c0388e3b0d8e455447c885d125a385434c819b10661fac3754e1d87c2035c06988792346159c7098d049c2b01cc0378e5b00ca3a1c8aa829f09fd384e012801b023921f643e8e1f1c22060c70e487d90fa38540c38e3c90fb06240c08e1290f30f6443ac4f910d7034c062806f10f221f434f886b07b23ccc0ef914707c60f6c731849911ca21d28a3c69f00ea01cc7df915710c217a48a6914e9e670f6403a806f0052006c79991471cc93cce1ec806f0052006c1f183db1e6546464708e6490d717bc435887d0d3e034c06280250036077c472812309da2262375c52f0afd001e00b80070dd54606020808507361e4437b45b98c3216e28b4c46521a9451e1f183e90bd20ee47f14f33a332398a713c0751c4e0f8c1f48f149c4f01d40378e2907b6389a472c07100de4602470c3e307d23f8a43ec8e511c2464c43e8f330bde21aa799c0d3018a077c00d8027232209148a38f3291cb23848c980d3018a01bc0ef8e4d0bde45a2470d19310f2034c062807500e6006c01381df11c20f8c8cf8fd323362182470c3d900ea01bc73f88e110eb178c43a48e181a603140ef806f1c9a01d473f88e1078223942f1891a91cb074c2f188e4a34701d40378e8507c640628cfc07500e20f8c7a2814b1f1546762328488a33717a4122821d1f5921f62f7887ca33317a41dc4c5786ea315a8aac07500de3a1c2e48e7e90f321e443148ef81ae034c2b648798bd2034c06281df22aa01bc00d8027043a23bc8c98f331d06091443c4f3380e201bc7998e5702963d928c9c5ef11cd23be8c888ef11454646039807100de396c79b814b1edd23be26488a891cf464447788fb09be239a477c4c9099a23ba8c8c87110d6131443751899cd6053471b51819dae4604712807100de46160a28e36a30301c476b806f1c8d3b5e8c0814b02a23b5a8c0ceef028e3caa09bc235225604da8bfc0250036048a8bec6b1217d45ee0a38f3ca2f3052c7be4d459a8a1f928bbc7eb22eb14c42be5171868220748b7c36b22db1e2c42a516991de21ac0e988dea2cf052c0a88edc91c323ec0e988e0a2ab1a7c8aa516385060aca8aac5ef0bc645528afc0811c8d455e03a807100de3cec732814b1eed455606980c500ea3fac0ef915510eb21d443583c110dd4556038806f1e7a39a40a58f78a29f01d40378e65048a3e6a8a6c01b004e08728a3c5e9043945162018090a2834184010823a8dd31bec3cd83e3078a0024042422f8dd208ba89dc27304da0aec89ac337065d44c60da813ca25f0dd41ee83c4a2530794893c29f045d448e22c896d92da1eca881c04f22050ffe02a83fea23f17646da4693855a1a4a872c68b0dad146628c90e4a237438411d47ab881e189c3f087aaa22f14140b6511380d206a48f6510f81e202ba885c0210239441e14b8234a20703bc047510184ae1d643bf8626a05340a431350ff99621a6287ecc7518c543ee3d3880d0c0543e64a8811b15711876038861ca1ef01cc11e802d01bd43d641587f30b6143c628587d38fa60642874c6890da9439e0289054a1af13b43b550cd872e43262cb85b0a17b06c46b650a9883e10ca851c5290a8a1422850c61904160a0284ec34106d92c3605180a1161942363fd874d048d421e7db8fc10bfe3f2283bc66109ba14c464648db8146028430d861111b541c6299811b1c0d41be19d905f8d121b5a2dcc20b0b7119061138640a0af35bc2bf50538bde13ca828c53d1215413e3df8488a097159c36d4ee39dde3b8c0c18e94a08f027400e80a1005a0874149503b89d2126a818c5350d8940a63f091ec9d7b3bb40c18e8e9c1f19a43624e0b88ce122a701c0a3013e14dc7014e098d0242f2703c4650986122a702c5330d0204ac261811b096e42a42454e0388ee148a700c09d01420a4a6fec7a70fee16c26fdc2931bef0074016821c993b32743024df5814602843084deb8cea37aa6f8c76f0ec90b5e6f382d69bd7))) (q (ReplayFast.packedGroup 6 0x34c16282cd1cea0d7c0f0853d01aa0314159833704511f8e039806f1cb60a7c74346338fd61e221dfc64f0cba0bf2169c06f03de05144448e4c845301bc71140b783de01bc05b822905a6051c0a48e6a85a708a41bd807100de38dc1f28f3e845307bc05b806f06f601c41148e3707c645ea114c1ef023202dc472837b01a603140378147114612bc1a68e6c816f01bc11480711c6e0dec3f180b7045201bc1bd8e6907b6398c63b84bb00e6396403a80711cda161c42e886b12420b4c46682f3067631e449186d31cde0be42e4865b0bb6246a169c86b124201bc73680711c6e01cc72c8075059a0b4c7308c792042248c41586d30fe639bc2e4891b0c66176a05bc22900de39a41bd843b03de01c471b80fd00e6396406a80d3018a01947238857033603b40ec8871077e45ac5e780b70262398416284af1cda06041b38c471c7d0efe03780711c6e066c0398e5900ca00948c7829d052e060473088811cb908a611480e306f60f8c0378271018a01d400d8f4d1b923b242158bc684530dec1f1807500e608a47a68fc30dba3ab47ce42298dea45641bd83e303de01c41148c771e7a03f40f08587122e3fda114c1ef00e2215c37a91590dee0dec1f1803d00e601947bc8f3d1f8602dc0cd80fd02620ef41df82290dc1245e0d488ef895e04c2114c2290fd90dee444837a90e721cc1f683eb201521ce80683e9202d0dee1bd81ef10e623bc03a8d5b00de1c3c715842b1f020fa47c448ef80ea3ae407180711e5a01cc7b58119228e035406980c5004a30dc0bb830b122e3dfc0d3829d0c4209147b182b304ea0a0c4778f70922f009406981770616035406280751b5a3dc492e88ef80e601d47b581eb052e038c59b91fc83b315c40ec487386f607bc0a880e901a6031403a8073004a006c0c4818110e63f447678f5d015e05dc13a830b225a0a1c7d58fd90dba079414b8cf090e707bc069802506f60fa448b8179031223bc03a806f0e1e21cc66090be9a6b14e4218487391de0dec43980d3004a05e429c807500de1c3c2138df90d8921ce069802502f214e403a806f0e1e0f6421688730d89245e0c0807500de1c3c69a8c371db63d6a477c1ef00ea01bc38786c10d8636c42c788ef1c5630da477c8ef122e146c8334db19c2607bc03a8db1186d384e1bd8075122e384c76781d900e601d476380d5018a220c159824505163b0a709c18903dd245e06980c5004a006c48b80ae9b6303540628e1c83b315e40ec4c91813207ac37049298d8e0d9a473c0d3004a0c740bb488981a621d606281d686f7034c06281d700de01d41bd81ef1c9221d4037807519221c3c81e487580ea01bc0c48e1701a6031403a806f004a006c0c08929015d0df632c849e86f701bc03a83d911ce21d473f41ef83de0dec709837c910336b471f437d80de389c71641ef86fa0fa40f780751c263c6a1bec1ef06f601d47098f1483df0df404083e307be07bc1bd807111023d0a1bec1ef06f60f7c1be87e3895e21ba2a8c5510fc61c7a1bec0711c263b621bdc889004a006c879837d00de18a40f7837b088e0f6443980711b623b740d48e291d3e3b6e2158e2b81aa031458c82b29c5300ec07180731e0603540628065056609d4793829f027d36c60378e2c86fb0dec1f18ee500de22240f780711c3612bc2238e2900de0df434f80711c3606a40328edb1c3e03b422e87af1b621fb47158095084e384276dc4bb038621bc480815f0e4a20d434c4e2986f601bc1f181ef01a603142b8857903be387a1bdc1ef00ea0dec78d8e290ae215e40f08ef09c5301d40378e291e0201c476d81a9087a03ac0328f1910b13c760f2822c9e0301cc03a8f01053e3c8278cc075012a026c74d84271e310dee1bd88889e2f1bbc34c4efd9c4a3c2c1f18f0c9dcb2224772837b1e193b96772806f11120f8c1bd8e249dcb222403a837b1e1539067208e6507d63f8a720c3e507ba398a719c6732041388e38d8c990d89222670980751112388c78e83ed1e35388e1f283e31e45222603a806f111238a2440c4af110131de03a8c771c460f94718c3e31fe9388e7f68e0b87da3faa6fccdf91bdb0fa46f44d6383d61532677c8731bd933ae14b9182972309145c84c799b22479a63bc07500de399473583e11cd124a67208917866e05da439c029003619ac33483b890b31fb424b40c181821c4a256c52b1c1507be70981ee88df3de41f18f7686f712648bf42fb8bba0ee20f7c37b03de01d40378e2905f612b21bdc1ef00ea01bc7148f1b07da0fa40758e2707b201bc03a8e2900e23b6c78f8f1d0b0e3bc40a58f0b0d3e01cc780887709ee215c03283b110de21cc3399021105620a43f987c31b7e12d42da846f08e200fc0f28d630db90b2e7728ef103063a6a0f7c1ef05f60b2c1ef83e306f63c5a256c8710102220a1bdc37b1d5a3bf21bdc0731e06091444142cb83de0f941f180711e4a3c34791869f0b0e3bcc074916719d633bc0398f031e1a01c476e806510de215c43b83c1095a12cc1df9021105207b41bd829f1e4d07be0378e3107b207bc43588e709f238ba0f7c06f00e6388c0388e1b1c4a019448b8e1f0336453c7178e2d1c4e10ec1ed80ed0d3e0b2c1e084ad096607bc1be837b012a026c70884271c550df603780731c460a7c719437b833647b488e837a83df01bc7178e250d3e) (q (ReplayFast.packedGroup 6 0x17bc34d869d011e3dc4866c665219a3bdc8cd51aba1661f928d4cef715a62b7457591a5158d469e55b8abf156646960e88dba8d2f2b444a7811b0d2d468e5478a95198225128cfc0230439466e56e8cc112a1336e7908cdb151d466663f90b1a1621a528c9c6d92307190c362517fa02245fa66dca93152e31fc2cb8cdb0fb145fe8c18f711dee2b4c54b8aed22fe2b728c1cabd15ae2a6c5708af722ff119c0e885451db145ee77b8adca2ef192489a4d139a26181a6c8cd91204144c61e085ca8f771eec29c851f0c8e44c28bac5990c3618228b3c5470afd455665d9021229f19cc567514d872e42528a3c7bf106632ea898c5390d6236b2893c3ad0b81445e29c851f0c8e1ac46595107875e10d287ac8510d9d43ce5728cc112b143c65718cc112ad43365708cc112a942a65708abd15362bd45388edd03a240ee658902ea06f08542e047bb9ea21eea80ec82d23cd3d4680e8539082e3d4280ec5390b1e0ac480dc17303ad40463308665157d3d467a8858f035a05dc01285fc9fb306b406f4f838f5a3d3641591e68f771eec29c86b11f063d34203824f19c53e0e3dd8417014622a46764d4d80d235327c0c6a51de13c9e35c87a70eee2034793489980ca2262480c4d3097a24027bfc54715953dc655c8abd1eb7198c77b4cd583a2063a3ddc7bb1ea23d6c66a4f6b89a212f45514f5d83f20aa41394f5b8042007c13980d902ed3d4606480c704e600c40bb4f4d8cd236b614286c49ad71a0c36c4d53820e049266ac417050e14e43dd86b1050a33526a3c4c7130d330626a8cc099fb06b40ee4cf583e6087266ac0a30d8a09d41518dad186a09cc013803103f2037c0928197035a33547a88043031235846b58d5319fa351c073843d00d20a7409f47bb850e14e420b86b1049e028c19b86c50f7633b61588f4c99ab33d4676857919a93d466638ccb0af232ba3ddc407086a0e4c3348667113a22bc76d8edd1172228c2cb860708ca1eec4054ce395ba3c7c6718ae09e9b09740b980de9e8f186c80d4dad855636b40db802501bd3d0e55c8abd1e3e338e3318ce29def1a9c671c6150b2e338a778c66f191936be90186988aef12ec2bb85750af636bc2438ef68aef3bc480885771f053cb6337867514e93c9e303863d0b2e0c5c5414f25950e33fc57b4f2395d6185457a4f219536185454b4f1f8d561a9c543437b8cca22e445f86a706f6323278dd02f14e93c661808dcc9e2b13442698aae9e071a943538af6991f2a7454d8a97153e32ec2cb8c8f0c0d3c064168cba9de3121c79285771de53b962638c8c9dbb134c26a895685a707441694edb915e185445c4ed98a5a43c2763c0eb22451eae22287aa8dd303ac3744ec381ea02421a7c299069d102e075840a992301ac6484eb9834a445a740c6152199381629c90a89b6711246d94da7854e369a6d8c4651c0914462368510999314a466448438532210a41fc0ed107d104e2208412907b0a6c41e43638cc20d8a6a0c53b207534ee0fd8db098ef018463b49238872248a69cc1b903dd233607988cc8b6f18542db469383761a4a69bc10d226134ae1a0881c96df14bc69d482581ee2dba204c0ef0811206e071882481ff03fc40d4d29812e1abc358809b1a72422469b80991a5648b46948d410ca6192c740417d8d621acc0be80330d5e442406d85c7036e022a28cc1b90a31239e2e988e697bb06e45ee474585521d12758c381093d001e2e480069d5b147c32e90849d0317242ed88b49cbb11446354e438ca20cb271cc6ef206538b6274858a9c5707c411d4e2985760bd2713c4eb0d41388e19d90e49c3b082c30c8d3e8e931fcc3a44e138062007c10e4df981e638726edc2a5048136c616d823e9adf07c411f4d5b8cba0be2117d1250109001e003822e99e307ac88342298452376c7a84cef9c9a38640c48e2e99833b5c7354c998a76127228cc1150a3131de14185bf03e6086a623c535178f11dc28f41278372049a59bc0e7087e04fa494c65f0706169401b47e38cde1f8a491c37708191d5e0fc8756924303d48a2491d835e141a48dc5a7083a183247dc0a300e20bc417490e10cbe0e3c01b48e78c9a1914329865921c22396152823c919b0a1c441c05b015d220626184c9099e30aa43fc0f7228921c60489055019621be011907e8e7319c42ca90f50d290dee26984c111f502de2e4912680cb01c41bd8065016e1ce41f283e31e8d1ce6038806f1c760f8471c47038e061ce410848618a7e127a42ec3d909ed215e295846709111f8e81b86cc80cb019405bcb5b016d1c6e376869885a735bc2c041ef8a3605e20ecc2170b810356494862a80e7120432f406587b207641bd806507c60f941ef853d00e633bc0f7814701fe03542c886c510c242b4145914c845306240c08eb083b3076403281ef028e21ac43b41d986f601941f183e507be403c0398fd503de04641ec80d701a6076425784b3203a40842b388331a0a1fac43f8fb1048a45d444141d983de01940a3886e80cb07bc032837b02922472032c2d300ca01bc7268e8303b221c40f0c53d0b210196169837b03de01bc74183db087639ec3f181e10a7a215c38d8065034e08a473a406581fa01bc0329165012a026c70c84271d011c6e0378c990e36039c7158e18845301bc0f0853d0342390c473822890af01bc0398e5b01aa) (ReplayFast.packedGroup 6 0x163c64781ad21f9203e7a89116825322ac42d832919da04a412784070db617742f488b5114e40446dd889f101e2322676cdeb115704a46768097012a10a47578eb303b63a9c2bc88aa9bd7216c80a83290252025c04a824f080e33b421286db22fe422420385e30bde37aa676c85b191e46e242fc0c72011216e19b86b30a72383c88b84170252093c051840719da216c7ad885ea30f20ac3ea9026a2f714fc3358cb38d6632ca87ac54f0de542c635487ad109a1b42758c0a3006e0474758509781b60d9a80ec57f212e4082144c28908690b46051849b093a0e041685015835a0774804c179019600cc2e34c338a8e30ca7a3c01f00463d0e0bc80db0b8d3c9e01183811e4b127c78fc10702393bae330866315d536b629f83ab1b5a041c24f4ee58d6214fc3358cb291bf13747c0406580ca237a479c06511e536b629f83ab023a127a677c3b30869338e3398ee48c6718cc1b840d7a1b62bca014c02901ad32060e1836c8fb348ac81047bb8c2a32023bbc3091ae518a633d83410d9d17ee01980230245035e06b85c686c31a9c2cc867110423d1a094c12904bf1eec1b0825e8ad71a242ed4361854617ac3bb86691eba422413a8273004200c401a820103e604942e385c10196036c2128427011e0a1436283650c521c64393918706c217ec30f856b00862cda3bbc77704e60aac36d47778d5a19a410081f30b8210946d646098db21a2c538425f9eba093c2038f430cca097c78f8cef19c63bdc5418ad315da059c63f87d90fba20343bb9175062a0c5c4118ae7067618f415a8a6d0d1a182417e86cb186a048487c8eea99c72a1c56b8ce302ce1f743bb8f251e413c7e3328f1f107642cc6718ef71e4e2a0c0b38ad299c72a1c6718ad699df199478f90e919de3bdc5418aeb15a62b9c0b384670b3219c463f87d70fba20443bb82b7062a388c5364cef950e2bd456b8aef02ce19c48cc4ce382ce31fa12fc2a31f0e101c1278f430cca09cc01080350b8e032c06d85e30bde0a1c1dc836520ba405467181dd04be3bdc6778a8315a62b9c19f85450c364022766d01d109d04fe1a1813e901f19dc30d9175101e203419d90f4901f119c35385990cee45d4405880f10221f6c15a8ecd18fd42a60da810d02f1404e2698c8c9b7736ec5704fff86760d5481d8a709f071a947c14f7189822b2a7a3c82b0d2936ee54d81d11b753b360b091349a271a7c7234cef95da2b046898ab08aef29ac4a78ac5156e2b44572854f1b6104a63dd9089049e101c09480cb01b610dc647853d085210941418fff202615da439c1d106e115de0ee90b123363dc42e085eb0bba196c32688e709e215dc5608ab715762a847a38ab28aef21cc5688ae5158a2b8c5538adf097e153c2bb48738c823c5434d833b06823b3489a8179003e041c086808f05fa33bc53183df10e53dc68088f7122f63bdc5698aed21522baa8d4c4672145466e5498a8f152a2a748548a9ea1632af456b8ae115ea2bdc854c467214619bc8585013849e1b5436d864d0d160cec2e09011215246a48d94fff81b6032c0ee9089049e101c2f185ef0bd23e1c6f54f85891212d41ed857c9bd73dc4332901504be37ac6898ad315da2b745638ae70a8a07441e08f8c9d9b3ffc8098fcf1d9a3e1480781ab053a01ac072857910b143367b584bf158940565498a9b152e2a545468a9f153215141cb861b20293e1e34186d4991f036c06583370d66320c6478f6783ae163a689c6150b2e344c7404c8f880e323a3dbc4670f6e31fa647c287086a1acc19b89d3049e383c80883931ee23d9c64791b09ecf2b5c5708af515ee119c26990a30f6f1edc2444deb9dee2aa2641d1830da9207e3c590c48d373c54320869b155e2b347a38af08d3719bc810881f1056186c3ea8ac9204e2b52320cadb159e469457c45778c361f8a12fcad715c22ba457b8aad0a8a07441cb8f868383151463c41298f76028c2e38029071e0e04641828705061df463185c123721afc320828304be09741278407202204a41ac8f670aed04a62e38033004604941c0825f04ba093c203913522760ad432886d90252070c8cd4129838204a46f546418b8e0e341c791b707020a0c2e082b10066008c092802904be0974359824f0146101c7b885770c820c945c1865f0bde1a7434d808f217a4332320cf0304be0974127913522760ad433285e31dee19944e08ad315da2b9c53684670b3219dc30d86408aef101c1278f710cca171c0198023024a0e0401480a315ae2a6c5708af70aee119c2a28da7214644ec3ed8a7110a634aa8dbc683236d46e62e38381050e10d28dbc6b30cbe0c9436c51938d660d648c94f67a366404412791a88aef3c0c55e8ad715362b845748af70aee15140e890571ece16bc7c351b39dee2a5a8bbc3370d66163c36290bd22ed466e8088dbb2362466c7b851b1a3522a528cdcdbb191f3b748d48f21191d36ee56b8ae115ea36ec5654deba02237ac7b891a91e422a542bb8c8e9bd72af454d8ae115ea29c457b8577068237aa641c7bb0b8e00cc1c0838f0d66093c0b0832b02f2031c0da81ad050e0a0c63185c12336320a66dc37124261a52641c033004604941c0838f071a101c80884350d7e197c3368c832352336a641cabd15ae2b8457a8c7f0aee320a8cdc5c70066008c092838f071a093c20386670cbe)))) (q (q (ReplayFast.packedGroup 6 0x46c441d90b3234e4692320ca9f0c822b928d2c53315a62bb423391a50a1146c651191a783b237ac2e351a58a9e2b1a8d1c0210ef5466e2a386cca33313dc2c5519382e60d6428f864f0db1177e2ef85391ea11ff63fe8828a263165433890449ea31acc36d86d50c9e190c654851e9447185430b8a229e431a9c29986651ea22a7454a8f211532134c3d6882b21b53d462998f510cca1a9c29986170f5a20ac3c1913110e62b8a898c6950d3219c47c2c4d315bd3d463538a291446289450986151d65177e29c8f850bd63d442ef50778b32186c89845df9f0a17a42ef4ced86760daa2efcf850bbe33b42f58a1b1e062af45608ab7157e2a8430b866f20ed3e162ef853919da101c7c2919314362af45608ab922ee185c43c87f10bc6201c1c78abaa327162c25d8ac114362af455c8abf197620ac3f9887922ef082c4dc4f858bbe101c5608f85157a2ae455b86630a620dec30d85e315753e1667685df1582286c55c8ab7157e404430c85311f02131c55947cb8fd61f2c3df867908ca151c7c24f51a2ee162a2efc5390bbe162c7a8917f8bd645de2f484f6a1eb0aec7bfc68d05f11bae3c583708bbf33b43758f510a6619942038f031efe2a7c50b8a9b153a185c3d3880d071e177c54c4f7f9e0633b43758f510bd614cc33284071efe404c87a8ae10c2e1e9c406915d871e177456f50f59ed6074487a8aad138a25541b880810236445e3c2872102bd43d678185330cca185c82b85470bd22b32809c5e914513dfe2f48af89ecf130426b8bee8dd733b47a885eb0a6619947818f671efe445c3758ae1154e185c87a46eb99da445c0e890130bba1baa809c6172025445e2998a2109a6074488b4f7f9e0619945158ae515ee185c2698761105a436c2ee8af29ecf14cc3328a9f142e2a6c54a86171ecd1bae57084d315de436c41987eb1efe1baa809c66f0cca404a88bca1d0a8e15fc78087e8968f03e45a382b29a1f199468750138a5e404a7a8cced1ea143f63e0872502bd3d467818f51144e2ba430c85330cca1ae43c58a9b06e243ee0e48954a1eb135c7c050f18f821c940ac4f519e063d448788a9696272c4c54f50f19e0614cc20386150cca0dec3b087f5153e186c54c85e51d022a3280ac4db12a13d462038f51202a1854299866521630dec3b087f521e242c2879c1d10392253a878c5e50cca231c74090f1041626da878ca290bde2862858d03f2162186c57885ef1d022aaa858caf31c3a272281fd15d1455405630a85330cca14e41bd87610fea035c81f90b10b1612ec2f28f81202942c657286150cca33047c0503f8cca14cc30a87610fea40242f290159d022ac206bc6650a6618543b0882d202a406c2c584bb1f02035a80dcae50c362b7a80ac6650a661d8441684d301ae402629986651ecf134c7c04f518a66199451186170d723d1e3c589511de307241b84edb87264322759c67f0cc64812757c6710d29076601a802303b137ae06e8dbb81960aca1c7c5990c36180a0ecc38f07020762676c1290a62354c0948527066e0ac46768ab69aa714cc0944ced8b1e40fc80d851e998313045624b138c362a62480c78b03a20cdc64d832c90eb186c1bd469b8a6a32ca34bc47f02ea147a2bbc35508531a2c36c436f8a8e415a12fcaeb1eb62bd2094c3370252101c12f908906de21d429e84290526085434d869701b633b46f583590376171c01981250bba17a42f585768d2f04a419b825f06de21d429e84290526085434d8213055e0ac433480290d66028c203877d03ba105401b85e90bd616f4161873d06661d0c6a9810d0cbe19b4480836705c21a5a480c6b30cbe19b41aa83010d2f13c448091a321e21a5c660894d234a252a34dd089080e0cb41988e4305760b0c80a8d5302f217742f485eb036a15de180873d09e224046dd919b21e615dc34d8cc10682250243ac87506df04a412f833706de10a414982af1c263abc7598b1301b606dc2e39093233d2c4e0bc8b129d670cb419882c11e8e0872757c3371c860d640bc86d50ca24212721ce430db10dbe094825f066e0dbc2c78cb31bd61924199885f03ad3ab630a87ac9d4f05842864839956a2ae45478a65156e2afc55e8ac10a8a18541a088389bd706b40d8833099db0aec1a9832c86df0dbc19b812919da06dc6f54ced866e33b4196436f866e04a41b78deba10a33b63248cb286df1acc19b89d30252097c20381611e8e05e4161832d19060cec1b78900903f207c35c4901956a469c547436f8252101c3328dbb06de2b745728ae315a22b1430a866f21e90dbe018821d0526029467681d1190e24041b74ced8cca2a4c5488a9f1e4242c2647c32d036e05e212fc53904be21d63348cb284bf04a419b85391d5a05cc20b80a310ea097a480c72d0f05231e35385970c2a22ce83985b290eb163c43a877c84bf0cdc29c81291d5a05cc20b80a304be22743be425f814604a420b83370a723ab40b9825f11521df212fc6b3066e14e44e9901104be3c0c45988c71db622fc4808ef0916704a419b80a3082e14e44078eac915718547c0485b953e3c847c08a9c901f05cc3be425f8d660cdc29c89d3082e028c8c990e90efa03147b3825e86f71a9c2cb861521f5097e44e8edb117e22cc338837a8253097c42d8129101e00a429e8c8f22ee02ac631485b8252203c014853d04ba) (q (ReplayFast.packedGroup 6 0x6423b85370572147a2dbc1cb12e90ae66568f2482cb151c15c40438032010c0b280190a7e19ac65985b715c6010c3538a290c2e2b642948407234e3bac41d90b3204e2b32457c68d1157169432f488b8a6214b462745b78cc2010c35380190cd614fc0b285b71966469c42f8a230f5a20ac36a866d0d291cbe32c864f0e5d16de00c917b0b6d1906842832f055609b22dbc019008605943538407234e288c42f888b1eb6093c455864108f216dc2e3883781ba425a320c40700320594330885f0ec220b445784bb0ed620dc320902506824132457c6611f023c6a320c85f0c8122ae20380190086059442f86a7234e288c4458f5b049e165c45584790b6e171c1a88dba9157198442f87610fea14fc45584bb196e126a455c85f0cc23234337914e9117198442f883b21662b4c43acadd204e2b1a42fc5310a5a2b420b2c53f0cd6059242dc6710ce63112397c2370bb51a6e3308c8c82cb32cc0b245b78cba11e423d8f43066916060e88cda84bf196c196418f89761a620b2c53f02c9019682190208087010c0c7801908ee14dc28f81610146101c20b83b1093e177408c88bf153a2bc4407825f14523acc571861719aa1cbc406838f1ea22be2021c18f0032010c23b85370762126c25d85dd093e147c20b86b70146101c2c0825f0a622b7c032882b10120e3c45745818cd61a6c40785311151010e0c7801900861a9c33088130e620ec423b8537093e046428f81610b01019686d8ade8087063c00c83b10bba11dc29b849f0232126c25d851f02c2185c02180651482436c415872d0b03064c052843480cb006423b85370a3e36b420b8173014601943be40438086063a13bc6b319521b6212fc58f027f474482e404380320ec42ee84770a6e127c08c849b0976147c0b088751ea2185c515888b144a40fc86d882b00861cb45108193014a4172021c66f03a220ac41488330e5a40d43f58c8719aa38f43678581008604fa0c7c01910ea216c23b85370a3e05cc0b0840714523b6c7598aeb153a3c8c77586a715c61d84409825f03a21fd4398818f0322046413b849f072616da42dc87510b6006429b86b70a62217c455801908ee14dc28f8dad0b1611dc29b849b07262a9c86487f710623d445728cbb09962b12455c4770a6e147c0b98edb0a6e288445588af9ea22b92455c4bb0b2e32ec41587f30b66082c4df485f952e2b74457858f106a070c37542518c2a094209fc43d0a96039c09f485b90ea288c00c866108ee14dc28f81730d2e217c54b8dad151a216c54a858b097622ac4a2813d15221d0454f90e90aee2a645308303078204ac79d485b8cc23d4426e885a9b5b0eac6d68cad893e015c21a485f8cc211dc29b851f02e61a9c3b0882d0fea217c4578f51195a3b6e66e858e995b14dc23b8ae5195a3b6c24d48af92a240cc563485f8cc21a9c40987310ec21fd441684770a6e147c0b086970cd6028c66a8119093a127c25d8393076640bc86486b3115e29b486d82bb10be2b9a759c53115c5333e2988a9490eb3b9400c485f8d1a24a2379c1d12139177e29b847700c2017424f41298a8a1f5c4278cc921b20584667401980322af437985e90de6178c00c85df156a14b40948deb15722aec42f8663080e21d45604c4d8cce1acc15d86870cbd3096296853118491bb63768694985331346144ea7a13232ea6c4c603222a38f2641c2bb0669320630a8d89219131362638c1c8de7006455f8a8f0de6313400c90e915763abc41a878b0db60cec29e8c810b1d313600c8abf15821bcc29e858f0b16070c25d8019151e48ac65d46f380322afc2ef8ab5080e2adc37990e915763abc41587d51073409c55946f38bbe006455a8ab70a52101c56085450de604a450d86170bba0ae455d46f380322adc2ef8ab51582151455f866f0a5240443538407157218543798ef71072204c19d824f05761f6c753833485730e3c88a8a3e8033177c00c904900323e1c15c8019189a14f42c7858b038612ec36d8af51ffe2a6a626c5df003243a42bb82b91906313475951b18c321eb28d4c65106693ace56b8ae9144e2bd45778a710d52186475942b98bbe0ae400c853d19060592827c3971d02413c3fc42b98032177c15c90499906469a15cc0191f0e0ae242fc5c7070200d401480a30db61b541ab83590ca209b406f885f210a03cc790c6c30869320e35983372092320a15cc5df00320ae4094857721d23c828c3d187204141ce83990c8a34b08ec2ed4c4d8a5614bc62650b189a20e5c24450498a4e04a2809c53d196540263fa87849aa701841dc4a3f8c3619dc36648c58a9e30e21cac20b20890ae6295852f15a100662ef8d53234e00642ef8d530a6619942038ad71e062bdc5748a2708ce186441d90b323e214220b2c58f1bd6171c0b28c6284a3185c51f420d8236256200cc533003204a410691a50d4e199420390b0841b185c8098a2282cb008c88740d78a7a162a00cc6a70a6619942ef830b080e469430a81290ec21fd4740801901ae14cc33290090bca2a9c29e858b09763e0206bc5e51561006629986150d4e199441d880721660dec81f8019071e2b548d48adf0a7a035a00cc5330cca3bdc12886150d4e20ec85987610fea02642cb8adb118a2bcc2338c7f0ce23acc8248165118e432415c820d072a00628d2c6a70a6619942ef84070252) (ReplayFast.packedGroup 6 0x1ab47074c258a663092864c61521912e863528ba09a3b14dc68e484b8542212a8b2c06922c938560348e1498a3172446580b6905f0fa402080848dd3052c37483e320f220bc00a800518a146c633191b0a42f14d490b52258a7a163a911c051011d48862af858e996332c434a521f8a7a487635686c4a437105c28e52198aba1b5290bc5590b1d434e0e890d2a417151440e52098c1e1d142ed5207813a028c21952038c363ff2624c64f0ca2045a618cc49182e12fc6185137867e29e2656d13701152c7e58f8caca0b308f41794bdf819241625d1cba317bd48061a08a5ea3ff0a4c2e082af0b42167413951fd85260abc1394d1f8362347a8fdc25304f946162a090c09daf3b5c72391851c4947e61e08c48a3ef15bc2c74ba18d561a9c5d051f38d562a2a1d4c3a908f2127a8f8c6af1c1d3b7e0518edea3df06fc19740cf8186033c15951eb81f2077a290c56d0a4147a6151860e989f00c462751e5854609aa8f1c05520a9450e8a18d7498e700c46394edf870200da71dce3b1dea38bc0a58edea3c303f40984e3ba3be38ec0a88f2ea3bf05140a38e4c978317fc12b4b2d85f22f0417a4b1f965a137458f51bf8cba196c8df4ba397460cf45ae51dd867e0db25b6c41b085924d6187893488df11bc7234b1f963e2c942698b2885af19bc16b8cba93f727cc4fd84d114192c2e3468ca90cbd201e5858b6c8fe3201c3f851db85f24766088865e99530af48ec43618cc20d82521ca431951476615f803696db2db41a38b1ca3af3f147cf82451cd547560dd836496272c4c54d502588da153c86a4b01867e0d045804cad995a2cc24cec33f0621264e812899d0a9e264a5afc05f02452c3e5af8347161d2c2e1a0833f1615474e3b3884ea3931a1c8e341098212042c32f51c7857e0bd262fca0d044e317a7b8c33f1365313e1848c4e90b71a548f3885a9d9b3b3471e44858cde198c64084851f0526367b8898ca37347248e384d909862fda528d1b920cd261e26b84e3130d263660f84cf1319290e52184d709822912521ca510996290a8e7c3972035473625f84d912954726610898f099a2fa28e3c983097e26628e1c99f0809470606480c706cd46fe1c882c08c07165c30149ff88ca27fa8ddc12b1e7d45de1a0836a977f119c2328bbea13345dc50d4f159e2a20ea7ffc67921321b32140cfff050146e62278c62a36f45b436751b38e021ec28d3c3570dad268e61c84cf134545ce26384e11329338e3308ce2a2df0eac2165115874a127a84cd1e9096d0e562cb86150729425e0768cbe9b2319bc6c84f018da23c04427507382563caa642c4c7190941262038508a0871d6c3c147bb9012101c3dd4d838cf211b42a78d83218134c669890c09b6f14a42648db7204d056608c81589a8b35142bf50258a8a151c4c8501b8d4e41ca7ffc75f0ff53e3611385cc9f03113c2b34f6782560572390c7210f093d6e1c58222918f198c4634f5180ae048a642c67319093d0e26c8aa69e7715047c34f278222491a792c78306e13c8e0a2857e8dd7074c37586b89e37101c1c9842c9e2b42cc2854ef78a820cec6b54ee585ba0cb2520ca410a45347e8428d1f065d3b6e018803509013ac6065856c9bc71eb442686cc98d31a943538c68998719cc6619094993f19cc64f4daf8ca21b5a6d6c54121d1356684c902099b7119c40c4cd58cd2166c6ac4cb788ce378a656cb4d09a22ca2246cf17091932a65578ae309a22afa596cb2d09ae2c923dbc52b0f6d3236160832c985730ac78a8807131e22046104c2b98563d9c6464c2b983230ac2658be2991b303425f8c3c96af19bc33a867116ad313e09e82f2987713145664c33889e3e1a52dc6a90d4e2b5a52cc6750ce6299a520c44f0ad926964d2894709922a8a4d2c4df098a252a4bac97515b6150c56749758a8e151456149299252253c2678ac492531384263894a91e719846d748df865e0cc405082c0901f027c0508330900f138426384dd12f11fc63f884cf09c62fba3f8c97d0996264a160c2c1058600da3ebc2a304d91a5e03491728d0b45bc36744238a9e38f210bc547098e1f8a0fbc1f7042d0c8615d8355065d05ce2a390dc808712d43e387d680530bac19a40198032010c01441659876133c4d24043803214dc02184770a3e05cc76d404382ca006429b84770a3e0584021866b0d6617a44e98cb3063a35ac54d8ae1144e2ba47818af703a214c430c866310261cc419081191a0a12ec1b78aca82cb006429b8f5102c90c862988cd482cb010c00c84770a6e147c6d688f3082e1a5c051816515c2203c5138af715d22bd47758aad0c3214c446f416588ee14dc1d8849f084610d2021c0190086059415cc53b09d6162a0b2c01902ca00a213bc46d0a1109462a28c32805300a4335853f04a2171c01a803300460e3475841658086006433584770a6e147c0b2868304ed09466598dea82cb006429b804308ee147c79386970cd61acc05190d70d8a32cc19085e902ca185430b825110d6297452c81d10fe21a1432f85a5006e0ecc15c47f194b2292c68b8a5b14aa151c1e081db1f19059600c84770a6e147c33580430d661b1419090d70d2e028c0b2868505720ecc44c892882cb010c2f486a7080e25d41c981650cc6165c86487f10fee201c3d386030a62406a0b2caed15ba2b9c0b28ac692eb))) (q (ReplayFast.packedGroup 6 0x19ac05d82750f4a35f46f08ca3007a021437f87b5199606046554d21858a20f2665c83f08b6332c21b81b90c8d345621c8d709a07340c688c28d0eef199c3bb4d0387264aea3d2c66b02a235f497546dd8612353a323c6690d820ac43be85fd013a37ea05dc0bb0cd6048205dc025005600c432186490cce191c15882af06121b743d281171a1202ec06f81b705ee36f411d8941059a362a05dc6490c8e1e9408b86dd25ce199c18486691c2635cc9748dc901d603ec019801f006219ac15792ef077202ea3d2c66706124bac0868d03035e1e92681cd2d0302353a3d2c2b103ad1b76973866706124bac158814702a234248348d4e817710dc33486670be2340c05d86f524fa1b7441783e31b2617646f440bb8cce19a42f885c3086e1afc8ac87a51a22345405d844d085902ee2e186450c864694162812f017606a40d3862b1b224a841f18dec9a2b170c6f98da318ae17646ff4d11a29645641228bcf046244a467582c51bca352c6dc4d038b8634846888d15105e176437a8d032296091489452efa5ce00fc21b83d925db35c40424f198cce3c62975c6670612337a974c2b109761afc76e92b38b2212ac2c5445f81d6117a76ed2b31db94b9e00f82b125d14ace333866b256612f42638abea567199c97392b2a5d3418497052e789822b8a972cbc508b54b8e6ec8dc505254b8633383091911245602d891497931afc334866b00c210c41c083b8977b0b1c70a8b89802a0f12582c333036e0cb249dc1b90a26442249bc93b126d279e19f8341160924ee0e581c913cd24de49d81d1126d2e06089817696672ccc5c0833d17792cfe5c48b3f067a2f2296fc46d09694b7607b8090a5b7008401a83b889171194260848a9d6f08a475b52d98a7e0ec4903509da13a34aa290c0d1019a028c04f8520a5af1b0c2184f49853245921bdc66306f5207e298881e9dc3051c7834ebd9d7a3b8275aceb51e92061c776450b88da142a61bc0a1013e0aec19942cb986e0b2a169c53105a54b5605180a10c254b4e24c83b8a5a3462c1e352cf8f3e4a12692c4ed1a494b36142860ea59713e468e437d8a7e0ec41be48ab8d5a1a24455526f8ce60192636c03308fa31b4937851c80cb019486452c9866e0a1c1539085036e037a963c03702ea237a81bc4170aae147252bc0a10146295a1dbc3b7206d4b162d0821319b146de19f91b723b94b0e6ec88e70c1d4b0629887aca57f0f8c6bd4d1b8832183268acd1b1a2a34440758c569dbb199c3358edd15654af628d9064a5771afc21a413381fa04ca118c1e5048a08c295cc43b08b53b7676e8ac4a56f26fc56e820b1441278603089e107714ad61058a1aa56719ac55b52a58cd6252c95292b189b62aca957c1bf1ad94ab689e878ea557069c8f052a98b2a37f2953c0eb105d4a963338acca547191430752a18cce2aba80dc615203532c633a8cb0922b19a43358914a53f136c4ca48a38096228a94ec26304d2086a7c6c67f1f194136355904ca5370e3428b85c6a3b70bd417c81bb23b604f2093cc6d024e147272ace5507ca3eaa94cc53f0762126a94bc3470cea490c6f391e6a52b113c62c51ef837247ba949c5390a39490e1139242a52319ac35885370d8938f62a28e3ca51f14d40bc528d8cde3202945ce8109ae0192943c05f093542ae8ce846521550cc61318331065a196c0898d390c253d2e2d1860e9d574a1c7a58eaaa513041c085851ea50f062475540078892001a942c19d01da12c2919c67f044e48ca941c53f094142768b6909ca503199429987ac9dd3008c0474eb79d423ba40c18ef49d573adc0c08eaa9e97061c7a5527f84162baa39dca6d0416284a382c73b0e0949f601f8084a31346240ab814b1e7d49ee0808130a4f3042408e50df8a76437a135c1ff04d549de27e81788ea307fc3a8527582fa1802939c03b010949c615b8312a4df06e40bb526d837a0502767c43f08923b3a934c94f1296151c4ac42a983f20aa411d526781ea077a932c44d070e088a931c011002e15322dbd2630b6e2f62931c1d1039226a21a5c3e106954986225843f0af9497e225862ca4bb107c636525b8a6a156428f4d078a86341a377c6ef1c65496621c845aa4af14c482b4f01898e3c02716c53b1c59123e299811b091d451e23284c1228e122a366c6710c361b3287ed0fd091d495639287c0a49f14fc21a485190062142917c52d0f593d6e260922f197534ee69d82231eb600d4172823ea2af06a425291e09e5f111c8974bc78876129c89749cb81ea1642137c44106f20f12100c26f04d6080430648bf821a34e2454c1a91395228e1ba83dd112b121c1cc48778b3a183a435c537178d21a645188a910d2218c43580c501a6077c038889503a622fc43b8f2a917f074c257915710ef0dc43c2882d20661a7c45f486b9152132406980c5112a077c0e9807500e23cbc2578f8a90d322a4435925510ee131c7198833249e21a292ac8a9099221ac45f8673112a074c3ec52538b46325a8bcd16d23b93d067a091791cd94946419924f8fd6434a925c4070c19492629c851e8ebb059c3ae5243856e0b52373c5c505921b9a91ec52f09a6407291dce590b92399291cc3fd093d48ce15b833d05a948be41587b92339325619b8c9486fb0df42e0522d992e098c12f434f83460d3a301c6150c0545be29f916ea44f) (q (ReplayFast.packedGroup 6 0x8ec0f88e8f0042090406390611c22211422485d91d35339670880e91d2e065c06c806719ca0b1471582a904823a3c74985d91d363a942248299236a49f41f18e9e99cb38440748e9701b6329c6518e951d4a234c74d85d91a75234e0cb82a10892234c2578ea303723a2c6b4809722c9234e70a8d4d013222ae0088e930796170c6ec45a59c2203a406c81f1223e36d474d85c31d4a112462b8d5f1d3108de4698e8a825b0b1411d402783f23a4c04c81f11d1e3a2467282ad095e3a8c0df81e30b86328c01382371d3a04b474f4237819608dc0fc81fb055a06fc2d28d5d11560d9a6aec60f2535009e7478e89095e3a8c0f1802d004e008406f844f1d3e3a7409690611c2104b61bc806d007e33142058797025a1b82672c1f91b463a4a65eccbd1d250bae36e87b50e3d00e6473843b054a03ac1f182eb19ca00e401f80411d1e3a640f88d5c85d701b46538ca30dea46d489e83c70b86376411e82411d2607ec17582f10cbe3a5c14c81ab03463a8c5ee8e8a99cb0f8c075843b00da0a946728d371d16025c6d485c3078e3a948c58db905d63a5c15081a3231d36e611d8031248d36a61528dc50482355c747404d809a0dd4076843b00da1ecc3da918b178e44bc1e38e890946170c7518dd9037a3a4c04c81e705361b8c25880fb1b52050a490cdb91d3624847524db987f63b0a09bc1a700d20b34007918f235e46f40098234801f003400781369b53066c0ce8e8905d63a5a6c9c10f23b135de74f8d8101ee384474f80f91d1a35dc74880c91b523a6c6c9823c9b5303e474680f71c22052c0cd809900ce3a7c07083e324fa1bd43f68da385363a926c9c0350196088a6c0c439087635ee74e92651d3535de04c8297048a2d0c4224d71829634426b1c43d1c1935561fd85d91aaa0f426b0c06f01ee037a14cc0990532463a6abc2451d2a0b8c748434b9d2a0b8c744405580aa355c7518bd51d3203dc076843910fe4184750801f06961ecc8c58bc7248a3a226abc0ed087215e422c87b3231609bc251887f1d41350e69b8e8a80ab0f6c74c805507b24152688c1431d112d0e21f8ea49243350c7448bd51d32112468889211d4244bc3ce911d01ea05ac04890611d1e00845a182a50bca08f25a1ce91053e17240f28235059a2d0c74b4d43835e3372696c3751d313446688906b1d11344607a84a7095e3a841eb8ea29a07007c83e4ce581d6021a665c3e307c20f6c7088ea10e6e3a62507c2e31d290e368d1808e86d30a6c88040b586d23a94751844b05460acc1418ccb016a3a3c74881e50be60a7c3138815237a08d416282ff1d290da615182b305060a1466580b51d223a3c32c864f04e60e3406d844d089e3a9474d85db1d461b542e483651d2e1b2c507824506d238421c6c38d194e328c85f85c69997098c00c8cc7889e4a6a05acdd91d3e176405a4cbd855232e616e8e94816b0a8c6ec8ea5087e3d742f985c305660a146538ca31d361b142128e9906ea0f6c1e3879d23161f843d98627016a116a657c3f5012532ae04c8d6299230b14628ce931a963a2a5e4c3e3000d2e8e21f8e9e907b17cc31346219d123614310413b88763a7a03cc4490b9207ac04c829f00d631441e387970f3a462c88e883d058a01e4465918e80f303a403c8e8d192203ec09d48cb832e0502412d2dd07b22f5474c83fb1d363b3c2e4837511962f5474c80f701320a7c03585c9107a11241ba82c50aaa3a3474a88251d2e02441ec83c7259e3a7a5b2cb651cf60f8c8074b6587b60f7c7414b3789c613744c449fd9d563b8a4ecc9fd067e276258acf7b1c8e053c7954807900e2e8a582cb15068e2d924b6c14f02aa055c76a4777866e2c12323c93d0236286a10ec0eb12da496205dc21d25c21ddc35f866701760c046a78647166e3c62323c66701760c043bb8d4f0aaa342403792a5094e12946e08dd10366191a05dc66706121ddc35f8d4f0176373459bc73710bb023421a40bb8eee353c03780bb254a49043bb8d4f0c86192468482f7094e12940d88dc11ba2191e22886468eef217410e877725c121760e186bf0cce0c246e685911db91dde35f808d07fe10d2383c19b094e04d236ec43b0695125e14f8b36843b199c184821c88c302647a4421d8dba0a1c04e821d0176199c33582af08c23d449758da92482342424b8edd09ea373224bc7070ae2051c01f86bf1b9203ac24b8dcd0b16117c6d0843b00ea3702383c571028e00fc21b8dc901d6117c6e6849780ce15c42c38dd1087a125c6e881a901321fb414d8dd688c31c1c35f85910cd602ec36e8f510cce353c975821d0e0e15c46e4885d02a203a4230927c8e0f3b746e686670cd613d236ec6670cd60ac418486dd02424baa36eccb90312061c6a78d2d035a075a10ecd110eee1b746888bc9195634443bb86691bee087405d86bf05620abc13a843501d6199c3358de110361c1c1848b5f25d61ed40a3845b1a1210dc1864cab8cce0c246e44bc98cce0c2465c491586ee49642ff87a58f621c04207421d855e087407480e31a864854657421d9a0608741ec87a5051a35dc6c08915257d1e961ec86bf0dba36041f184310e8235ea36ec3d90d7e2f2421a421d81760abc13a821d1b02358490a87a51bc2331a10ecd03017619ac6888777043a355c65e81891afa339210ec6670dba19a4030821d004e) (ReplayFast.packedGroup 6 0x88462b83c702961e7c74a8e89007249b469b8e9105be3a2c14f8e97012e4a1214ec015124203e41a68404845f088474e822b887211620f8c0e902ae0212043c0870377067c7468135802a3372043c3e304421124036829b0132047c3f684b120f21bd43cf8135037617247488dc51bb63a3c162803f010e36a474484af171222a20ddc0990536112409a806d044247b488e84b10f3e0f8c00a88cf07923a246d48e911a42050209ac06d044212c43cf83e3002a329c2e188cf07923a2409e8141057e04446ab8cd51c263a3a098cdd9047a3a4c0f1829b178102e670a83c4802b02e4708801507b207c474d80db018e0d2a05cc0151d3e07c474d80db07da0fa43158ea0802b3a7c5a18e9f032e08ac746822f1c22005474b81bb036e06fc7448d691d4602e409a8ea1094a04c42a9871e826b08bc17540b983e23a6c0a68ea107f24b7200ace9f044204d41178e11017208ac74680151d2201ac0cb829d069e3a240de8d631d450d3e00a8e9100d63a7c11080b9032e0a748c791bd03e23a6c1668235002621bc8b281b5829a3a8205cce9f044207c474d80151d22036c04d809701723a747458387036a06dc0dc8e891d2e3a8c09b84a520fe0fe4750422f84563a3474f8221002a3a441a780970006003474581b5036e3a2474b814b045e2f3a2a9c7b5107d0d3e7528e9f044207c474d80151d2201ac0cb80db069e0a7c8c791b5105e3a6411bc37f13b908ae74f8221002a3a440cb8921035e06b40d88e111d123a2c6b48e97012e0a74166893522c9088607580ed044104d62e181f11d3604d470883fb03e23a6c06d83d4826b170c0f88e9b1d3e0054748806b032e04d411b8d171d3a026c65f4135802a3a4414e822b044a3a5c37c871d026908de2e181f11d36036c11b855317163a622a9c5531d3e0054748806b032e010441785a50dea089c8ac87ed012e0034745812f036a3a2211bc1f107ee3a6a0f8ce9f002a3a44035819703e23a240dd81b5037a06bc74b8e8b1d463a3414e809701da08dc70883e31ac51c1e0428009078d08de11b87988a070f6c58442379d3e07c474481b51d16025c0cb80151d2201ac0d78e8d01da06ec74b829d037a3a8c1ec8d6283e33a7c21d80151d22065c0f88ea1046e3a340768503095e3a8c0df81b91d2e3a2c6b4829d059a025c8b2814b05d70bac70845039d3e08dc746843b01da1ba470881f11d420bae0639144846f3a7c21d80151d2224840d681b3036238447458ea31d2e03ac257850283e33a7c21d80151d22129c0f88e8d124206b40d88e111d163a5c075850283e33a7c07682eb029a0054748870703e208da3ccc0c701211c7689280888df306c40dd8e8d02963a22315cc6b1d3116962a980151d2201ac0cb9153012e3a2c0da81b70b4918860ff82728b4b188474b4237859a3a5a110ce8d124238420f8c197037606dc0df8e891ad223bc7514135836206ec0db8e8d046e3a2200ac01501b234ec74a4015802a3a2406389211d1a234c11082c51d4a3a2406380d903e23a6c3ef85c3047a008401a8135011d07c606c86f90107176411e40159d4a3a24708834f01063a340d88e9703663a8c0d68e8b01b2005411e823b0b860b1475287990e3a1f8442540159d1a06c474b81ad1d1600540fd81f90c563a4a041cea51c22052c5d18083007e16947474083829600540f880e9032e235c041800d1b8d235e1a78067002a065c07481f1121a454c74582a1036e3a5a437c0db018e0fe41a5c86f011d088606380d92281005606380d911ae00548a082210695235e1108e89018e036449a8e1120c20084507823a8443235c1108e11126a005246bc0c701b208ec01088d720c2384449ac34f1d49235e06c823b0042031c8308014844308842e189211d1a031c2ec8ea51d361f7c469c14d0122100c75047df818e2f4474c82c512423a3474f844906ea03b41ed88d3078e3a5c3cd81b7037e41e46b488a91d45088606380d9044208f209ac9211d1a100c5e88d551d423a6474d8e9f0e0e41ec5e34015832e036470880151b6a37641208e8f1d260b146ab8ea501320a6c7448e9505ba339474f8e8d1b0203ac0d68d6922c900567088067032e170c2ec8ea51d36112400a8e89037606d40de81af1d2e3a2c7518e8d05421b2c04b80e909fd005675285d91d36112470887df002a3a8c0df81b302691f7e74a85e3060104d66728e8c802b3a6c2578ea50b86065c16281350e3e1e7c1e483cb00fe004400a916505420a6c65e8e968c570cd449a434f869e154e7508d8502ae06bc746434f8aa60d3c746455381b2052c7448e950aa634ec748455381b62e8c0a58e891d2a1a7c46b8e9b01d2065c03381bb1d2e0a840da8e8b012e047c3ef91ed0fc2463c8c581bd1d461b2c315925f0be6154c1ec83fd1a5a0f1a2a9cea31d16065c06d84f909ee15c462385530a0a3a742e3838108f2218246bc3f718d641fc27c84f70712211629d849e8c57170c2e488d71d350d3e5d18067035e06b40d981b11d123a2c7518e97069e3a4442282a10d96025c0cb80db0962140c3bf84af0c563a6c2e188d69a770b8c6dc434f82963a34034834f108b03ac74f43c9895e0f221a7c1b11d2e0a840d98ea30d96112c0d68e8b012e065c06c811f096249ac3bf862b0b8609046ec82c5069e3a4a0f8c2c505523a4c14d809901b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e6407d8ca1194a0b1415f811708c60b9c8f684b122ca46bc119911d0f3e12cc11a801703ca07b41e38747010209320dac2a50f4a00c40da82ad197208ea0dac2e70b86174c10d80031d363a9422480b702c2312474481a1012e01a43cc80fb0066007c012802b0062329c65184b1235e1e7c25784a71d463a843bd887f1d3e0afc58582f71c2240b434f8cc509ee3a741fe80628007000c05b8e89004a00ac1188e91059a3a5c0da81a903363a8c74684511b4d06d605b8e89000608c474882cd1d2e068c0da85c3058a01a43cc8033003e00940158015194e328c1538e9f06ce0d7c11086c70d120b042e8865f1d4a0454745809709fd08c62ec81b483bf032c83f41b58066088c05b8e890f3203ec019843708a211347518e9d1d3e06a404d822103be0b1c1e981b51d11077e74f8221016e3a24034843708a23a8c0d48799089a3a7404d87ed0dea000c019812b094a0f4c75083f107f23a644178e10800702dc74480690f3200cc001843708a211347518e9d1d3e06a404d822109621ed40ef83d307b249620efc00308a23a8c05b8e89086e06a474f822101f61e642268e9d013646bc2528ea122ca01a48f6911d0196007c2e183cd011e38440a58e951d1a176434f8e9109f213dc67882310b1211ec7498e8f18ee127a001c1a3000506d60da8e1107ee36120dac92107f206d47464003816e3a2403487990066000c15282a705463a4474b8e93034e02640ef82e7231d096e8958cf0800702dc744879901f600cc012802b002a329c65180df1ac2038407c8e111d1a052c0cd812f22ca41e404b80030df63a2c0428113022a0f64423421b854a00c409641dfa37a268467841a397463a9205bc0b71d4905b60ef8e8c816f068c10d810d1d16025c088810f0f32329c65182a502da02dc12d90751d35096e748806b08920b9c91840b782da1cfc10d82a51d2201ac0868e8b054e3a5c1518e93061e07ac08783350346025c3cc859b2462096c74d85c9016e2094708807b12d5096e10d80dd0066088a0b6c10d1d16086c1538e9705463a4c18782a51d2207ac0d180dd0f3203ec01991952292096c0b685f30bfe13f42e38e9c8347086c06e810d1d160094015819903463a346d38e968817332c0038e10843700ac01280150822037c070821b1d2e1d5c748806b021a3a2c04b8111021e1e640198ca71946102c74d884707b20fcc1fd83f71d323a7c7088ea10082369c746819903e21bd45a187ec881700ac01280150822037c070821b1d2e1d5c748806b021a3a2c04b879901f600cc75285c9089235846d38e111d1a3a7c0cc8e95023e47b420582df16d61ca43f08e9d061647040b686c709fa18b42f985c68823086c74b810d021e032c17384111d2a2dac19982b28fbf113c74e441184363a5c2088e9505be232a208c4370eae3a44035810d1d16025c3cc91ed0fc23a94208844d089e3a6c2e4883d006200641394411821a3a2c04b8799086e1d5c748806b023e1ca4752918f2316032c07d801f00623a74208827306163ae475184511d363a7c2e48379198a0f1c70883d9011d104674e8ea5086e025c3cc806b096205ec8f687e10be610442828ea308a23a6c2e48626882310dc2084755a492171a10dc21b05cf088474f421b9d4a086c0868e8b012e1e640d187571d2201ac2cd84b102f647b43f0911d00660b9c75187550b923a6c93283d31d3a0fcc74f850512463a623aac6cb06761d5c748810f021a1e64018801524be17cc3ef8e9316ea33c2173c59b00662bf474d8e9524da1d5c74885c900d6043474580970f32068c8f6911d06760444087801f0062329c65182c505ce33c411a865f1d26079489d8e8f0b3a4a746cd459b889211146bd421b802a086c34681408437170c752810d1d16068c19d87571d2201ac04b8111021e1e6407d8033003e00c46538ca30cbe168c2cd87df1d260cd40f5830f0eaa210c12d82750bfe3a745d1811f19561ca40b6821b09fa3a3c836820b1d461b643658b988eab025c3cc80fb0eaa4654394923102da112422284fd1d36422474e47df84e644d41364757941e1d5a3ccc7991d491e96018823c8f331be414a803104760a8474b8cb90df11d5e018823a8e3b44d43ab83348df33a4414f8ea48c571b54326860c8b4b06ac46582df1d2d154e0338575087a08843f687af108108be21f8e9d045e17fc1bb87a4879300d4111926507a610dc2288e9d1d4a3a8c1e48e9103f23a4c2ff83f707f60fcc7508e111d3215d41bb87a510810f262288ea3086e0f641fb83fb07e63a847088e990aea0ddc02088411d8e1ec412287011d1e103c0f9834f8bfe3a4a1a6c1a700d208840a5834f070e1bd48da9159025e00341a643878442329c651882f1d320e0c04283d907c63a6c2ec83d2869f069c034822100060014097916b069b3a941a5c43f0542463a175ce97034e3a240d18d42853b005409e404d9d360f6414e85c30b923a442018dc51d423a3c026883e853b3a6c1ba843b07b20f1c8c587b3107d018e74c8e9b06ea10ec03680a307b2088400a844f1d4a0a74746806300de03dc6b08def0bfa0a9c7488e931d2e17240ce92d10531018e051844f1d4a0a747468e9b1d320f6400a8ca71946384401c85c30b923a446e282a51bde239c74780631bb2376c11e8e93006235dc6ae88fb1d1100e61ba843b00da) (ReplayFast.packedGroup 6 0x459437a91bd000a004c4178085046a3a641f185c317163a6a006c0031d3e005c74480e1009a384404c800d1d2604bc63b90791d321bec4174039802e3a24001804d1c2200560a580f91d19003e1f681570111000e0078e9f00063a4415285d90105000e74f8b431d4a018c03c8e93052e3a7c110804d1c22019c05e8099231e46f467882c5016a003c03a8003002a021c74e80a301be0a9c01c8e96810f018c03c8e93052e3a7c110804d1c22019c04380bd816a01e474981eb001e01d40318015017a0bac15380df0566028c75282751d3a17fc1b440b580f23a4c14b804d1c223a5474f8221001e018c033843708a211347518e9d1d4a021c2d281a91d11021e2ff8099205101e60268e1100f2091405a8e8e80f33a7c110800f00ea018c00a8e95010e17f403c843708a211347478ea31d3a3a940f2809b22520a7c88e81310a99021e74a8e9f0442003c03a8063009a384403380151d26026414b8ceb237a4474096808701be10dc22891ed1d4604c62d291131d11021e74980a3110a021c74e412d9d260264110804d1c22019c1538ea51d2e0bac1a540878ba2184c75285ff110d01e674f800f00ea013470880150bfa31dc2268e991d3a0104096400f9d36018c0268e111d3e08841f1843b001e05ec74e4039859a3442007c00f002a028c6f78e911d3601347088ea51d3e0a7c0b582451d1e329c65180390d8a0a2c10c85bf086900e60268e11053e05ac1228e8f016a3a4c0438ea308760f8c1108063002a109474c837518ae01e46c28583007205b205ac2a322c5003e74d8063009a38446538ca3086e04dc3618deb1d4a3a7c0988e9111ce4b8c0b485d7036a3a742278ea3010e3a4c05a800f0cbd06d60268e1107c608840bdc795198904c613a8437009a384414f816b048a3a3c1418e93010e07ac098416b809a38441108bc882d30aa490782928277035474641379d3637ac13a8063086e01347088ca719463a9474f86c5050a0a2c7498e8f03ce021c098c3691d4617fc3ef412d87d20872031ce9f1d4a018c74885c91d36170c0968d171d3a111404d8075053e01347088067000600546538ca3044204c415185fd0566114414182851d463a3c362824503ca00fc09b8ea10276463c8a991bd045a33741628d711d1904ee0cf8e8d0b12420209bc3ed0aea448a098c2211d4a018c74885c91d36170c0968d171d3a01347088e93026243bc74c4131888a0fa448a412d87b2018c7488ea5053e0fdc1f98e9f1d3204b400a80750bfa3a4c75085c324ca3a7c00a822f0ae215ec0b6412d88a211347518e9d01360fcc74c83f71d42013470881bb0aa5018e74f85c31bb23a4c00a8ea50536026415290f700c63a6c0268e111b8a3a3c01f823d03c610dc03380030442021c751844f1d3a0de46f5827525c604c419b87530eb246540bb86e302f648c474581690825018e15280831d3d0156870823c809b3a9496e8bd51d323a7c4908e8d07f63a6c02680551d46018c74e40838792020a08acddb01f23a3474f80d59d2a0b1417182dd05ca0b6c744834d1d2d02de2ce85c0802f000c14e400f85b63a52001c0031d3604ec75282e7002e000c74d80b71d12007c74f800f1d1a1ba48478e10801f04b406a800f1d46009474f8017022a3a443cc80031d36172401589211b42332c708844f1bd636cc1228e9d0f3a3a3c3f08283069e189a096ce9f00063a6c08a8e910b920b9c00b80b71d121e640f6819b1d1a248420540d5802e045474880031d3602dc744879905ce3a942e48137054e3a5a00bc2e700063a6c05b8e89094e3a840078ea3036a3a2c012802b002e066c746858701aa42046d040d58b0e032467e4017825a3a5c153801704363a9200bc0b71d1204547488017058a04b474b80031d3601a43cc801509621dfc0b580d51d4905ae2e48ea4825b02dc74481151d220b3400bcea5025a045474880031d3602dc74480690f32172410d918f231646f411a801703ca0f1c7478e9f07c605ac708421b80063a6c08a8e910b92003c75181b51d1600cc012802b002a026404d88b51d263a74227851b0b8e037c12a860b0ad504b608a8e9100063a6c05b8e8900d21e641518ea51d26172404c911119e1045615281b51d160454019801f004a00ac0188ca7194608ec11e85d3161503ee22792bc801f00c40078e9104360ab4096800f1d22086c15680b71d1206a40018e9b095e06d4745811502261e6407d8031194e328c454871f0f3e0b9c8d78099013600447498e9d07960ca42e18f5d0486182c176865e84373a5c0018e9b01f602dc744821b11521c7c3cf916b001e3a440d484af00d21e6417391af053222aa10dc00f04363a42007c0b71d12003c16682311d2d003e0018e9b1d4a172405b8e89035212bc3cc80fb05ce003c8d7423180063a6c75285c90462150400a82c51d2a0d9c7c383068463000c74d80b71d1203ec15182a71d263a5c166825b115107b663d9263079506d675281ed036a3a4405b8e89054e3a5c16682e7046107b617380b71d1206d47488231059a3a5c0018e9b089206843cc809700d247b43f081ed0b92005406a423180063a6c22480b71d1206843cc809700d212c43cf91ed223a06d474885c901f645941198235002e07941e38e8f07b2020439e8e1083db000c74d8449036a3a442e480b702c23a240d0809700d2)) (q (ReplayFast.packedGroup 6 0x1b8603d8ae109922552313c07b159615945708955099243743f5807b15c22bdc3fc883310a6455457a86670bd2178c5748aef138a3874513853919660f222efc52f0f9517160e8909c8aaf38748048370896f0adc70444b18cf20cfc238cd3d078745b486042c989d61272123c52d02ce3c5211ac741085907a60e491dc831b19847c14103899e46ea03dc07b01ae12ec0c690e903d213ac0818af4831b01ec06b84bb031a2bd40818955031a2bd403d80d709762bbc54d90db106a1e2c91281c306da0cec36c86430d16091c53881b5150d063603d8f8700f6199c1238a8701ae13ac55e895515962bbc91281c3097606345568a9b15ee0f0419f89c5010208d2123d2250a7a32cc00c8b9b0862016c887423586da1e143d083ef072e081e2f48ae883d307a42f18af483d301ec06b818d0d2213da0c6c18d159625542748abd0bde2bd40e6c533023638e4245418d80f6035a097c0bb1965040e57b807b244a070c337873e80ff0724819921323b901ee03d8747159501ee3ab872915ea177c41487c3206a20c43a5882b0cc215044e2807f031a156c2af8a5b15ae2bdc565846d0cde436425a84b7089201ea03fc9c50eae1ca457a85df10521f0c81a88310e9620ac3308541086e155c2ae8acb14b62b5c57b867308da436425a84b700f7069c15088b7117601fc57785c50b920f0c410824b048e040c164803f03d244e4370807b0e2e04ba03fc1a7054222dc45d85c30bca17743138aad15d220543bf91bd096201fc126824b040e0b3411a418d938a1d5c3948af50bbe20d43c588290f8620ac3ad87f30a8222e445e877d1536289c1b58371054206743738f0315ee45c40e685dd15d246c40c690a0839b2bd457b866f138a150445b88bb15de38743118ae90bd62ab40e481cd231e45ac56590d5078211c409784b88dcf0cec3e1872915ea19842a0855920be1b5c8728a5b15ae2b2c577866d14e211b425a86e7096d1d5e3948af50bbe20d43c585410fc62bdc54d89c506d60cec82f90e515de29c41808ddb044e3f223a9c393080e2e6a3a3c72915ea133c4aa473f8fb22a6a394c5e315961ca42758abd08ca13bc55684bb0a822bbc86a87c50fe61ee42f48ae90b2a0e5c8a686b70b611ca62f78aad0bc62bbc56583d907822bec29e8591138a0f644aa84cd01023b0c73f45df9c662b2a043c087202d087e35884770bbe087a37ec3b900b6419a37cc19f033a3642315c5630c551ba606f85610c551a6e331866517c918d631a84cb130d18d631a84cf09b62f8231ac977098225e2316c53f0935182e24c82ea8bb302648e245a580be4b4a2cdcc731af915ae24c81208aa713ac090454d85ee0be415680548a333da479a814b1cb112ce0ed8ed688ab059c93844458a5e199435589131dee415a209c67508231984902440b8d560adc41043cd8026196492e43cb90aa43021e4cacb15362a1c1e3c33f0da10e1e7c98f97059a3cc21b4c43b0dd10d3e09b85ab214a442a1a6c477083e049c24f434b8c2a473a187c4dd08aa15247534169889e05a2175c05f0bf60ee2173c38b20fd0b9602f8b0285c72aec08d895285af10d429c85c7085d0a7634486d885171d8431a85b085030e2c1e9425b8b6e076c7bd424396022c4211dc5451a8908ce3098427052508c634486830be108be20f8610845b134c34d42218b52004a10ec3290a31086e14085b283f715940f6c1bf20bd078e1318337052506ee29f89d2836b0cf40e48cb0834718d4822417b8b464b320b6c673158505ae21a843102d30e042e3413b8c5e23ca09bc0330046047209ac11b1569035644080d509b6138460c41319f0a30a2096c0a3089e367a08ac5431b6d03564408c3d1102135461040bf9e7a3c340a38e68816b02d44d3898f097a266205ec1b91f0102d605a8cc1131102d62698d468113193c32e82f6810f2d941f48e7e810734dc17b4079a3122c52032c4770cde341424f84bb07260192031c3ab250501361bc87aa80730d1c15b812b099e0b5a013c1bf0ad9005e1318612802b00dc2d482690027107c309400f82423b5a006c10702f100260288b8c800b106462c4003800a1be409a8e8d000a02fc0268e1100063a5c74f80d500c5000e00280bf000500160d18013000a3a44001ccb9002e3a2400180e101920134708823b048203e42ec8e9f1d1a3a6c01386e8800b000c00b8e89009a384400a80050026005c744800301c2013470880f91d1a066c37e82c50012026404b8c508013005c744800301f23a340cd8e9f01c2032c0268e1100ce1fb48a986f50082022400780391d31001600980171d12000c07080cb009a384403382451d1e03e474f8e8d0296066c00687ed231e1bd48c5882f00f23a64004800522ca089c41382371d35003600b8e89000603e4746819b009a38440a58099012e3244006407980060384065804d1c2220bc0428e9907da00e61f18ea118d63a6a009c0171d12000c07080cb009a38440338e97034e03e474f8e8d029600e474882cd1722004c747403980723a5c031c04d1c22483c747803f0006045400b8e8901f23a340a58e9f034e0384033877b055207ec74985d7053246d41c340398072018c74840758b0e03ea031ce9f0006013470880f9027500e616280171d123a5c0d3800301c2032c0268e1100ce00e45c88e8f1d3e004e00687ed231e) (q (ReplayFast.packedGroup 6 0x374c68584af15451e160e284f90dda260c35381db1ace107c1e446ed838a14dc23b8c291096148c2ac817509f21e822fcc01b0bf10f261e48c0a8dd315642c546398ab21b52224c539083e184418d86c48843108437441c588921e140e244498d5230a431c862f105a1d9c34a8c032172178c19d835513de2ffc85d8b22838b1aa40e28bfb10e62e9a0e2c9990c9a1aa43538c0118520714133860e838b006c5b986a911da1bb436d855f01be03844cc868907aa1a9c600864d17fe1a2c5918571174e23ac474860f0e6a36844f782271b4a365c6a48d8f1b3a11240e282a110b11bb63548999174e1a0c601862f0dd92dce35486a7180230a44cc864d192e36ea4ccc6a91332300c5d38c290c7218bc36b85e313de0cec1aa8bff1646089c5b982d493331aa45d3862f0dae1bb619d86ec9307260c4cc4c478c9a33da614c6ab14f12f1e2968f1497672ea42ac8bb2913b0e9431648998d1a088a444cd93027921a61ef8fcc800f0a7c003437586ea0e62431cfed1f8a1bbe2e48ffc878b3ed474282451fad034e3548410807f10f401f401b80362d6c06941238a6e3402069c88903c221a2062c43b078901c626086ef00df14cc5e3401b8036218a012c4f51ef5006e06980c500e201bc012801b1132120c09181d71dad226644e8899185213a44344c2981a60314038806f03ae01e2610c49916bd30366068f9a98333e6c7c98c0d8b923e8a5e7c53b0b152f2667b865919992f1e260919c84d7197c195826a925f49b44978d6a84af165412b448b8a66046c2454bc5867a490c6f38eae9783440c2174b4396863af25decbbd030e060c7794bbd8006060475d409f813e3f625a1ceb50312060475448b792ea2d0c568445d8d7e162a0efc75f116d02e61bf83f503bd029e053845c80232ef400880b88d2f025c34b4bbb82ce360a5dcc3370659029e5e280a6976f13a429d84a081ab40b424f40b581aa02d25d1c46d176d2e66358865f08fb11fc23e8036971b1b5c2b74a018982134c5004461834e118212cc2590b212e2e8e1859096eb35f45af85c084af1fdc3d188030b6a0fbc12285ce83d707ac14b82568b5316a4130860e96db053c7b74b6b9dc2398201fc03f048a3b1a5b2c1b7064e2e02003c0e3000d2d0e572854f158923164628c5c966315142a18bf8965719ac4b74b158032212a57bc9c9041628aa4b2cacf09822b024aec95d15ee2594260895e95ef130c26d8b3c92bb257459584cf16610e861d0882693071fc460684c913052bd6131887695df1864105821a93331fc44cc8bf709be30f2441c431110610b2574d2950acd2b8620f8c5895af11ec08e4acba532196466c476d83a2059c3b644d589aa3d0c55b4abd8d521aac53f4aad82ce245254dc33d16e648ca543ca9302ce29da26ac4df09aa2a8240cc663203505ae361816a86271dbc3ea83130c7e2062538c1b922111db619e876d122924d649a882a944f1b643f58a0f8a82434a4eec4d30959271666d91ab21a5268619f8970917b3c5c45e498f886a05a4218498986123dea4c3c5991f1925e61f2824892ef053470d497186da484c8f3420d841a2b023cac24f1e950ab604482ad0f2925ae0f381e51f7104d609a894c92ab250c08d8a7a8ba317445c549358f7212b2490c95702362afa411ca7710462982072c0e5014d245619e9270921b07448ee48fb8cb6153247ccb81214e05da469c67711a523be36188e7a206478c21a48d79772186c5dd48d383a246da467cadd03a22a5a3acc7591a55232e056811c896b11b42a784b48bbf12fc2ef46dd81da1b7245ec52f216122ee33c919a9173106c6364331866e0cc245bc61723f522be2988c869157110447c42c98a760b22370c6450dc1140e21d8502871b03dc1c648a98a7e4452443c535206d221629f8d249103038c939487f8292455a437c4a31e5d212e29b8cb4890b185424248438cca327a41ec3d9219920be0a491de904f14e45b648258c6a46e2410c52b196d20562b191928fdb0af445747e38152441a3f0c37f0712127a3efcbed180a151c5fd45518aa247823e5c74108611e963308ad8817b146c05e47a1823a048402f8d1c8f3b068493d42f18066491c17482f107151e6628d906c8f2b193c6ad44ff83561b2c27f4087810e2d941f283e107ba39e2043c0870f2a0fac1f38e7c8f2b402c1f68e76810f021c806477fa3223faa370c64d0cb6194c14046278a7a0eb42164609855a09021e4c1cb03a225c203dc20715ea01ec5708acb098e0f2457b85470c4d0f2603d8ae10a62081c57a8acb0ce601ec57084c707922a6c80e85410dc22a1c87f8a9b06760cf430446e180f62b8454d820715ea0f2456584c70ce640742a0902110661fac6838ad70aee00645388cb106761b6432792928c6f18fc1894627840e2bd403d8ae11536494465d43c9a1f62a6a103c20700f6076c56583c91e76178c577877f00f62b8429886e11536434c3f387e90f8e189c2f78aac8c4f22e445e90d50c6e11b48d88ad70daa289c2b085630ef90f265658663153601ec57081d10a621b843338f0315ee151c869862720ae1f947c88619206a289c1e48cb30a7e414a3bfca9b00f62b84341868715ee29c43bdc5470b891d6669790d28eaf1a041e08595044e173a3a3c67f24851cfe61a82fc8dc31b8456547298ac21b52373c4ed1a45) (ReplayFast.packedGroup 6 0x24bc06a8aa914322934546866303b60bfc4cc8a4f84163d840e88b2493df08b48bd81cc933305d44f889ef13da24dc2a19256931307445cc422d845a07340bd86ad067206ea116c1cd02f62aa44c4822d05562a340bd866302ea2a9c4d2807b03a22ea2116c98914f22a345528aa71546269411691ab0eb9262634d82b893031a6c7c347d38a6210420fdd0e903f62ba23b8c3390d891a6e2ae869a82f705ec4a347678a622a9a18bc6ad165505ee0bd8a8d0392076c4c184f9131105ee0e6831702f614b455284218792156458a431782f614b418b8c030ab226049124317951a2a8c0e484cf0ce61f620bdc1cd0a7619ac554817b19662abc54684210c3228620bdcaaf062e2aa454684210c2a05ec03d445d8fa6143a210c66302ea07243d6891310560cec8198eaf20be2fca18bcaa908ba07345bc8bf117ee293c33586ad0ece0f2423b925b0ab20c5c8748b290d1610823b3c1cd16f22fc45d881c917ee293c33586ad180611b44cc831716521a2c81e921902d602943b385411db1108621086d88ecf1a2c36c922506ba141a22ecaa917fa198c0ba87ad105640cc7578b7117e61174344863917d9112627c8f7a862f2eb433182b70ae21b1c5d7844904a611b418b8ba70ee22ecc3b386db067612da5fec99914992fc60b0816717e2300a5fdc53119c52c964be8bef164a07248394bf188ee496a5cec6db03622e725f4c0cb01b6075a5f3c55f0db12f965578be3928e133c551497f982625fc2678bf0978f300c4bd84cf17d92eb619e89151be212da5d5c673082107360e68aa0975318545ccd2571dee207a593c20b1c3a1fec3a69022845b2a8c1168aa481ab1a0c05e86d71f0e0d646f585668037006c06a409f8036027a585c01b173111f600d847c825b006c0964a4b80364b22524c01b1615291e00d8c8c948b006c8df4a3d80363b7a507c01b19510b0600d82c091bf006c46f42d180360b424e2c01b217917f600d85fc91f3006c6d0483b803635b2408c01b1b0d1df600d8da68ddb006c3be46a3803631d206fc01b01bd00de00d8036888b006c81640bd992e098c32d864d0c220ccc05e86d4845b074468341cd839a08b4222862b86aa42e2222c1cd1f0e150455189471b62298a0e6c947155e073455143818ab215da123c11b128d08b65508aa914f2091c11683810c562a9c5518637151a12f40e884448c5715647c34421836e05dc23f88f887030aac123422d848e08b45f282ab17ce18541c08be30a621a8a116c24705560e045548aaf0a6601ec30a8aa7045a2a8a155c01b1bea107c21082ab0c561df2116c1750ce608b2155c41f045e33dc100864d05551a8e5f18be902ea338c5f045db8e82176a210c01b01ba032c06d84208793156431c83c90db6193c345860f1a96496a0c2c915067a06141b642479542091c53c8aa5151a2a9c0b38f6b1759091e12386830cce14f490e921906723e1c34dc01b20a2157c3be46378c2a01ea22ec52d107646b40b390e920be150419d8637178d091e5508a7908ba1a8c6158c250d3605d41238bfd18062e9c5238bfb0c324b040e8882b1496415a123c69b02ea119c37689c5176228f45d486192582091c41585411021271650786191492059c4e285431489283e557846702ea1d84409882d0fd6436c8178bab141e43a436a868b164d2eae0ba8c091b5a091a376cbab180e059c4e2854317e11a8e22e8a7915522a94615869b0d461854376807a975b27142a18aa296e709cc155c2ab0dad292e2a090db21d22ffa408d0e921b62eb2376c01b056217c4874905f18b23d2c22792ae88bb29e434d88111332292c29e86ad06721bb481e84bb16e611725fac4f701ad292e0ba8bfd1826292c608852b0c2e210c5f84ba58a7a035c5b9c59114a203c48878883004641b2526c6190c2a29324ccc53d123626642ae907f0be208c4591c5a3241126662c789818db61b543458d78902329e434d8aa9104a05ec376c07b0c2a1a8c552417b8d5a02ec2f8817b20791a8e2338175155e4a04123882b0a82436c8748aaa83bf077c43c4449856e05d42cb8253062e1dc440886811749077e0ef87fa870b006c90c877c802719a41c2864f00250e1600d841f0b3a184c134925d04be426c19183b5074e4b1a18fc477002b426c1d283b30029097e92e841f065218420bac1750d4a2ac2103c26304be005a0e2c4c117f105d635381c5040e05d20e2cc2902ea1a0c33381c50d461122009c01b14ae167485f8013213505d6353817500f5004e00983b504d20c7c5cc4175870a05d4615838502ea13c437648eda0be0c6c7a546ed985231c40e286a30dda1934224c4490dad1bb667b81c4870b07141c283c98c9a18e21c2c1c5185214d42ac86db0c1e18e418d864324390e0629a8559233105d60e2853708ee0f2424f83b302ea1bb2135c5bb0cbd05d63518c29038a19ac23b8e030a6e0f2424f8d05196600541c083851096148c2ac84f90d06469c1358610802b006c92e8175002923ae2fc865e91d314dc6744785a18a434c19d85410db50f260e283c909321e1402b8e050dd91e160e28c2908ee04740ba925d0ddb1a9c03d43c9838a14dc23b8c290dda1ba41e4841f0a4605d43d043c983b61a9c4c08bf518160f242648d668dd314dc27586e88ddb071423b8c290dda1d043c2855924b615dc69b83031b86)))) (q (q (ReplayFast.packedGroup 6 0xc1e5df8b5086071a9c18141b58a3606e489f4185803e050a0b7c6ad0756301c595402580f60094348816f12ba06d40b78185004a257c26585eb12b50b661c98818836b05bc0c28963004a12ec4af86730c2a1a9c6408411072614b44b0418582de0094348895d004a05bc0c284e3099e17ac5904185804a133c0b78b1109c6133c25d8b21039206142968d231669061646f86150d4e19842088913167641bc796416f82de2934012416f804a06140b785eb05b105be01281b5030a19d435384bb0d2205bc49e84cb0c2e104c210830712fd10866918c02860f1a9c25d86910c2a320420883930a5a34745e384cb132106d601281b5149a12ec46282d9928e132c4a541b5804a061426792b0830b009427184cf09761a440b785eb17c905be33a86a7158e185464083931a3a2044561415b84261702012c02500f500e61d38826804b009401c894082074a044e740398072061434c403994c200960128675204220d43c5882b0d4e1a4418388790892040c0ad8bfb127a185c94091771292256401c83390842427c0ec815da0da00620adc103136a285c5468617128a020433a902110661c8c3538a910256056c0ae818b11e5040e22486690cea408441487630d220c1c08182d9126e06d429e8cb312861774919816e836b0b64334869109ee06d46e78337207924de08182d90cd219d481088290ec614ec65981b5128648cc2ee8952836b19d481088330e4607240da8a7914fa02047b342d992662fcc0da89c913660cdc5fc41038cea4084414876310561ee416c810315210b664a289b50cd219d429d8cb314ee2a4415b812b05b217740ac444983b61a441838449126e1cf43488307136a076c54a8945151a072c8af493783b61a4418385dd1812048427d8f0f1ef60b8c49b82271bb63f12224d0f30891302634884f9159521e62f5802482b3089c54c40398a76437c60481591b9d009601c80250cea40847a3883482b30ffc13840258cea408441587f310f2185401c86a702b200949409098804b1a441838675204220ac3f9802521920e4c30a86a711e6149c82e808d04e20a3c245c0bb0d8900960ed90f30049056633a902110561fcc43c86150d4e19ac245853b02b232cc5fd8c139266082c49e4bfb8cea40840c2c8350f163bc20acc675204220ac3f990c90d4e18541c988350f1620cc391876f11e614b40c28a7f14fa250c091812b03920562245c675204220d43c58ef1091512de29888f28917252c5fd894e80732a5c33a902110562a443dc8039020725142458a8e807319d4810882b0fe6304c3358c290a7632cc33a9021152220a43b188311006040c54689b5128a29dc3ab8039096e2a648378a9e9853333c30a86a711e5304e54b8879182326d41058a169813437c32a8271093e35048734beb97d62b924b0cd1d12c1301e6a08c6f198e38b2181c6172581040e348830302062512601c52d129905be54c8953036a2a12015c02b02dd24e61a98938978b19c45e244b58cf212d20d1c62f0345292e2278d5c86d303a41b44207866e081a45cc539117122a623c88a8879f1af41e782928a531a9c64e428b8cc60a2a10dc619043508ee294823a8d6b027452541a38d6a068a1a6c5390699291e265926e8ea344843a8480f901e291a5dac4e30996265a5d1c755085907160e284cb09ae308a5a9c52d17952046296841286af0d641ab881096a32e8c5da410389d22d2c08148219a1a060441049a3a2e6268a5a5d247219611ec64c4b3989a6330246fcb39099e258a465c6730cea2ce2462c3ab0a7e1dac031847b119610d21d1c11d006e0e8c00d425184a2231212ec6750ce22d420b7c3370066007c52388df04ba05bc06f4b3b8ce22cea597ca87104528d630d807a89ff2d2c2698b2e8897112c27f4a3396a628cc30a8a3496a7185c30c8b529803185c6324b3b8ce619d459d4bff824e34125fec66f0d9d2fe6334921e97ef135c2608aa297e740bc41a878b22ed2fc6339867115912bf657e86d4940314cc2988ab686b70d6c87249f7940227da5f7cbe90b1d2fb629a855b0b1d2056082810710292fae540833f15292f9e6ec860e976739ac78781511ef52ec6345835d17cd262e4c5929f18352ebe0448054918b2314625461d869e49e2100c2010c21049e23b8537024d0bde0638eb085eb1a4427c42398d1a0bd417b8239027218725d6c66b0d6211dc32f4ba980a2127a4fcc66b088a29224fbc9f7098e27e25d3c35b01bd2e661a8835301bd2e0e17a82f906a22e0a5bcc3ff20b92c96147816a85a32c941684b718ada06e4291471d9e7a052c7344083857638a4041871c965302ec8c64a23944601ea37ec6fd17352c96943849c962b42b42c84ae98cde14a42a28d58949f138c5fc4a4d949a25242678ab2949b130426d894a93e3153c49649ef8a5a2eea4c5c4cf0982262a4f6c6a521d5266635286a718c9262619b922c895b20846868181095907160e28bea8c571f7c2a2854f17dd176e0e19224845b070c2a0922482f7176c62c40d582f608b431580d492730aec0de81b9102b1c7417e421f85760cdc5dc9135252237640e6d0a905f903560bd8683039a0354335822d0a6e32cc10f86e9102a05045548a19151a186433182ff03b6293c0ba89f1127227b42648988925f198c6fe40d593de08b40bd8683039a08646bf84bb09d6) (q (ReplayFast.packedGroup 6 0x164a037ca590d2a20c43a58a531436284c50f8a1d144a26bc03786a9108616bc81146f387920c7a2c9c1e101ae2c543be864d17190c7e30c869512b620ac8d887450d5226f2078c6190d2a256c41591b105161aa41cb8ab4802b009479680f1063e164c515853f0d2a20ac3f98619002a25722c9c31f1e5a03c434a88350f1620ac01285930de6284a2c9c6a50a7e1fcc30c91b110be00562908477002a164a18fcf2d004a0c7c4ca909b072628ac30c8ac10a660a2a18fcf2d01e21a5441a878b10661fac41587d50f720c7c65089dd0de7285c3798a209943009429c841f193f10c4382c0f311050c7e35286190e0903c60788a31063e03c24aec69510562574653431f8b5a00943008339004a414418f853d193a168c62c91e9194103c601286910b5a327c0788ca3132b265434a882b1456329e8d88ca58d522b6a651d1e7106a1e2c41586a50b5a1a4401280f112b646c40c683010432328c0f081c306e2285a651c3fd0242191c78485af1df103c62f280f0993f14f40128c9f0b4631648f48cf7194310648c690ad23ed327e2d68c9d8d2217c264cc53d075638b42748d41176e164466391d1085d1c1650087048b27107c1a683930b2616c255ecabd0f5932463c6871094630eac4b04a2f944606321d7c0ad075e3812516d24b2145081e20f8017040e196412f49dd946228b451784d3104320844ee4c8da2fa191467b40f18a7a107c69a909b110603c463285f0990f07444b84bf9872e312a4b0c4e912c12c462638784926b24d465d43858d162ec46fa83848c5f0d5487242a98b4629220bdcf4b055205ea14ec54106760a72145c661051618c43178dfc8f2b1e5403d401394ae004a525c53d162122761d88bf88c0319ac30046138cb2292a2d3c5a70c25205623c889c84730afc11c445d8a5a1172009c6af0025112e150844a80cb14dc0324697858620520d0c1a10d2d22f626988bc8d6b03cc35a49978c8e186487c433184c60cc472140d381a626f23a2c1a30822082c3548a1e89c305ec3a28f4a82cb059426384e1132d2c168f7856c9313482c19d89888347068c582841092c334744b04c7b89ae330a527ca4f099e132c4c24a4f949e266a63bcac514fa31d64868a9098e3037487148fb8cb2194c47d4c6da38e49141794c6587fa164262ec3fd0b15315e1138ebe98ab286426e8a209037059c56147059e5a1042053c0e7014d08ce19b826304650846108870510352c568f48b14839b073489a49e39bb23b924ecc9d913c531468f492289897135c42b48eb8a6a147a0b9c4c902e515460d4855087ff1abc475420f87fe083a5d3c5392439104e2098c6e8d47419c35181e090bb0d745d3420f8d8621720f5c20f232e07aa624cd170c2105ee34485e50b4605ea5b9c27d20860daa3bbc77702f127fe35681ff16e522ce10588b291d3119c4ff43a991d20ea211fc99f0b2107f611f82a903fa183a60bcd752095112629884488487098c1214bcfa3f2305a2d9c3c10b65095629d8255179d2f6688686d6972b13ec6158e3a8db306c436c4383a21206dc0dc86d880e70e0c0394b7981e602ba5b0c0a30186220a4bfc69112be25fa5a7c4010935095612a92b2960b18c445945938b2618324cac5331329294e299852d14a5279e209842c879b24541e6902a89ff19c433a84fe867b0cf44f38b04879b093c0b083cc967f198c9544243a10a090c0064b338756493a57fc5411791201e02f805720b90d9e8b08b78865b0cb41b38243865a06dc842407195fe090c03888069603345c30646018a7e33ea2e5c6011c31080668b8b01040105c60b881168b6716542e58d330b65058e8408162872319741c8433d972a2f6419e8b4e9603169c3064243967e090c1a38b0116c12c3e3528de295ff2ccc587833f06822bfa5ebc1cb03922f5a4b9c9a703a225ca61ec6b1206130ee8028e7507c6400a459c663116508061e88d1701ba0802614c8b90a72148401b4c27a4223152309c41d0c252efe22786109483290428f4b6b96d63ce2300cbbf1da5066e0cc819b0c02441432b4c0f854a446a604cd1719a1301e01983b897f716842e04bbf87da0f8c7684b5196a22efa5c5c2a910ed259e4b38e5893072e2c4c14bf98c5a4b642224b8b8fe22e2a5f9cfc5029e3cd259ace4116692f9601183d2978f3d2c43b85f0977f3fb47188e6a92cf3efc1f18fc291c3183c30880a30bf121a672b8fb107c63eb23efcf9b07c63e7214bc297053e397a2eac5d505cd18ae31587df1662303a387c70f07d20f8c7e5470f90d23f42001c03d0076000a386c7190e1a0f6c387477f8efe23844b38e68971730ec4d384cd18792d465a88e6907c239925a8c3e51c150e4632d8390966b2cd47f34b3987b62062470c8e107b6398a1a5c66306952cd673583df1fd92c866898e4c8ffb1ff434a43a987520df2588c69b0b1d0ea696c83b10a7e0ea421a805900364b1405780cb0b8e427a4cac52d184d141e12c850692c7166430d8a3f0946172a4b0c53b094238b45c582592071257e27184cb132925762968ada92b714cc2968ab4926f14cc56048df8d1618e2301c7f31012432478d8602918b14cc60d48798756301a413c2bb1172283a145c695105620b43f9828a9023440c72c47638b32186c7c6413f827e0782224c52d1895108659c8ab3098e2ada209d2650809) (ReplayFast.packedGroup 6 0x41e0c18f55020e07ba24bc8810a32054424b45d983063d5224bc8dd1dfd0c3669b8f34859f062477f42898d063e1c58d86d6848f10ec07584590f66462c8da8706834b423470e419b848e2a8208bcbe9173e027c186811682ff1b0c5288bef02d503fe25f9168818314f45f48587179a2e8a045c6bb011603042df828881831acc357808b1eba194c13a85c1074e2f5493a86df0e1201ac143861f0182011407f87190e4e069424b408b8ca61af435686b304ea1b2414985c1084e2f54656808b01821c2c38986df02fe066c19d869303ce0b3c37286570bfe0a6c03485d88d931aec2df912d0869066e0cd86c898830c243b543138a8a059c1894c3ba1f20054490467f8cfe19dc5ae4b2f987631045974c87807a117a63bc6f31505319e34f8f44897b130c25e894e915f198c4574b7780422dda62acc5518ce392c1f08e4c98cf0f8c1f28f8e98ab3e2472483ed1f1531061f683e5200130c67fc8e6f07c63fc2613c4fd0ac93006030842e95ef271c93f8a2894bb2bdc576481d98022972119c59d046602da16ac67b05aa474c40e43c7a2f20f1a3a3c3470e8d2ee615d8bb8984b14e44e94c178cc62aa2434c8691caa0fb41f08e52982344dc5464c0f842a084c01b400380060212508c2c1066905c629a851b07fe163a09cc13902e1277e4f589df067e2842603c5eb0e7b1cf45ea85c08baf376c2eb8c0e97ff1ed45c44bf998222a5a4bbce671cda141471f425192ee09446214bcf8cde10425dec4c7230d214e1c9909a802f334c32d80168a5f12f42a3852f08ca22ec7ff884d10a61ee43f58f231c0d2ede3a090ef0859018e2748062975f2e348d9892286bf0324063835e975320ac3ea8a2c838b07146184b8d887221025c4c3db2571111e8ac913d095e111c5c4891696df010404292a701d23db24bbc251184d25b69238141003e031c830482f9c7625b44bb882f02a638d24bbc96d12ee387a5a7c38b15f92cbe73883e11ce52c5668f913495af007c60349cb9396024243ec2a7217113fe30490b8859721f427f83e305952ab61ea83d301963ba2044c0df061a06c404446a18d0e1a824d5c7e107a526164c289ab0782266a543cafb0da929661e98fec80530aec69b802894ab0afc8534a5388062d3a3b5c64f0ed5290e91c849c93e3023c5e88ba893bb37ac1ea44ff977a3d3c5de8ddf1dcd056e2d0815a876f19641db8444855b0ab427f438995f649941e983890a391d463438e268a2f19a434586d710ee1b54668835d06aa1d4422785170acd265652a86171881262633c8a3f10a241da4aec44d0c1924fe11e8edb00a922ce1d383b5141d22be3328ab891072dbc8638172909726f41058a1e90871a1c3338baf05e50dbe352836e8fc304dc3f0482382ce2b62407c1371151201e0658419110511562748063100e11523a2c3970e891dae32c865d23b51d161e0867d2156150436a46f385763252268c4d10cee0f042a390aa8d6b1344232854721a9169e29b85a684870cdc121402b973200aa325c53f085902a605484348b5f2f3c63345a788ee29022c9c5331291020e345835501050aa635782a8805f440c21a401d803a00bc1dc920689ff0d9404444558ed62b5c03143ff81f2027a1e6c4770ac2486a1b3c44507fd0d5e3259182867b246c3078269006d0cc601a919e83c7107c5ff413f8c3222ca09dc53314f5034e19b826303c602b405585a7013a0b04407835708321842038c33704c6078c2d3809d015a0b0440788370d690056012801500e237d4069833704c60cc4308835908321bb2069c02500e2088c00a80d303f62cec09d858115262a1c6428a9082772b445358a95150219d40b38695215e2452069ca4b0d3635e436d4071802a034c0388f2d0d2a20a441a90350f1604fc09d832d95ca0c7e4398a9e82771e2c09d8873004a2a4c4c48a60827704ec54a413f9e5a1a5441a878b10561dbc09f831f065a2b6c5458aad14e90cb64869201190d0c7e568833d14d61154540413ba2ee29aa038c0d3002a009429c8207083e31645ab8695105620cc396876f0fd601c423b884b17fe49742a084bb02c210c4052813b15ca434c54f413b98f2208c457833c80e3034c012841f18b22d5c34a88350f1620ac3b78015040e426c1c9869100e2009409d8a8b153e0f3453a413b940231dc63c8f5b0a8e2ada069c015004a02ec5ab853d027601bc069869484bf0f0426584b481a720d43c58829206a20ac3b780d3027e097c8bb8aad1515097e53a8a5f13e2299a09fcb2f153d02ee3578f4b01760a1481e413b84c64a8c65940f184c60cb2069c8350f162b6c5349177152501be29e841f191a0a3c2184015804a005409f822300de034c09d80f114b21a5209dd16f16661064079918d182d03c641a878b10661fac50b8a2118aa1e12069c025002a04fc11181fb0c32217c59d874501a501be09f80f10bca01bc34c84ff0d2901be41587b9004a005411180f10bca01bc59d831e81e304fc012801504461a442d680d501e2290c34c882b0f72286c5fc8a1e81e33094348861901e230ac09d4223855633dc32c864d04be1b5a09fc015004a1a442d6817b044617c41d584e9027e2eda111c015004a05ec9618a590792246c6fa86910de60c046f5918d0446164c1b381210c8e33740a08f0b1e263bfc00785c9127d164e8c68deb0a7a))) (q (ReplayFast.packedGroup 6 0x3f2421b90ef0b86396407580091dfe00f4033857108963eec0538ec500b60bea053c0091dfe029c0c48275172e3da2071c0e31f7a15c47e18047023a396408580ef1f8104761fc87411735042e9538d95171903be1fb874081c707847de8fc30ae2011c07783fb01c63cd47de8fc31f8a0f9c0048eff090e1d045f084a51f8e161421640e381c606bc38a8fbd1f8615c402380ef9cb24a9c08e86ff0f6a2e347e085e524c9038e7b480091dfe34dc30f40099f86042c72c80091f7a03bc0ea4041808207c2004cfc301c63efc11a8fc5008e00341f080090f6646d41238fc1084e3b1444082988013038c7df82351f8a0f8421d80090ae2042c72c80eb08b1091e11a8fc507c2462c195826e81c7017c00680e305223962071cfc3048e3b1402382351f8a0fb444086ff0f6a038c004857101de1162123c2351f8a011c7e183f51cb203ac1f682470f6646d493e83ba87eb017c006829187ea023a123cfc3046a3f14004857101d60fb41154235801214f4123812109d2126411a4247801a00244818e590ae2011c6c68fbf09063f0c4b3843b01d607547de824708b2170c3d991b5110249f47628f9322b614f42df829113a617c2241c00909d204820eac0090ae2011c0ea422b884e08aa22fc3f5141108ae1158fc0877744b47c941d5a54e1bfc3da8840801304840238fc300123f141dd848312fa117c7df81d506fe3f0c0048fc5077615d44f28fc683ab125c72c8fc300123f141dd845f1f7e3ef468e81d5023b011c95386ff0f6a2e3408e4497877600349114483801a0f9c1f68fbd1cb2017c047445f80123f147e183e107760cac55143bb80123f147e183ab1f7a347422f8fbf06560eea22fc04707f6396495386ff0f6a07547e4843f10810eee00483ab1a3a3ef41ec8fc51f86120c02383bb1f7e0fec72c92a70df61f440ea84e487770eac7de83d900123f147e18483008e0eec28184050f361f44272857b0aea3da47e381b324cd0dd6932916e86d310f42ba845e8657128c2538fc7249a3cd20eac57b0aea3da48488fc680133f0c241800d09323ef40ea80090533240c72c40098012011c02092a70dee1e441ba83f71f7d07567e184991f7a00242418047001a488c72c8041254e1bdc3c8837507323efc1bb811d8e823f02004c00d07b60fa47df80091cb1042e0068902808f011c7e140c382420474085849a808f00340618f690532075c023808d03aa3efc0618f69035e3cd40d98fc7095e39644b38bf3028e3bfc09084e915450a6606181db1ed10756023808d008e396414c832b1dfe0da45c78bf30e8207521b4c04701863da448e8e5907ee2fca0eac05703aa10b2195c0c31ed239640a38f35035e05547e282991f7a0144920803307ee34dc7aa8d8b028236343b583e90e822c1c1e98aa31f82114466a8fc70a4a03542828c050a8e2eba14cc0c31ed200346c58d8d05323bfc0a381551e6a3f140d7805107e205043b5907521dd0a660eb81af0ad62fca023c32b05323cd40238fbd1cb22fcc0a3856b1dfd0cae0238fbd001a2f4214cc0c31ed248fc77f8ec51a6e00ea11bc1051841011e006804707b20fa40488e58808f3b1407780e7046e09d49728046846f030c5a38f6881df10fc7e440c3801a030c72c80ef1e6a05144818efe81df34dc07781ef9eaa060477f41ab811a3b12083c00d012103be0618e59001a205a061c077038614640618ec51a6e1762061c0770386054477f8b8f0a31003634980c31dfe03e47b4800d018e060c38940c381f202e60c48f688077061c7aa400d8076003432e92490d2600345b28fbb0226031c0bb832b1f6e00ec7e381ab1f8610f407080f901ee3da472c8067092e0a62028c10f248100ee0778ec501723da401d8f5503023bfc02b908b001900ee0838fbd03de02e402880c31cb22dbc37a878d001a3f0c063811302f234e401d40ef820e3ef40f780b900a2030c72c8b6f0dea1e347b4800d1f86031c0c186511eaa3f04089817909fa248a028c0b91ed2003406380ef1d8a060c0c48f551dfe2e0402889ac820f17fc05c8f691f86032c0838f350baa3f141b482371f7d19460c4870a86d3129c1b4461f83023d522eac0b91ed201dc72e8fbf01e61c1a083c00d021e4912061c0b9001a196c32880c71b16363444485188173030c06580c911f100ee27e89231f81003634980c301961b240648709001a396401d85d51f8a1b240f78fc30af607c437f87b503de3f0c07080c70312116477f84390c3d00362ea8fc50d9207bc7e180e1018e03bc07a8ec51ed215ec05c8fbd0312060c77f8f55020e00347e084fd0872324449140b98cae02e47df46579f8603d47b485d51f8a1b2436e87b10e0203bc76280f51ed2062477f80c70cae060c27e8713801a3d522eac0f70ba91c2e0838efe8bab03cc2ea8fbf0d92032c06480c30e0e1c2647c8f688e0f3b1472c8fc3087607bc07084970f521ecc22c8571210613f432bc0c7031222ac32b46e597fe1bfa2eac6c90196362c6c685d48dbf49647e045d587ee175457d46c99f8e03cc3648ec4892f01dc0e181ef018e125a364c0f71cb203e47b481ef1f86031c41f87b3092f46d424b469381e63b120f7cfc301960f640f78fc507ce0f847de89d71f7d195e77f861f820e3f020f7c1ef0196187c6358fbc8c3f3f0c1f485ff81ee39620f7c0f712cd) (q (ReplayFast.packedGroup 6 0x3eea025c0db21d2446487a88368093003407d800d07f6000c5e0400d808200447b481af001a075a020cfbf00223da40068f35008212bc2538fc707ae3f12020c0411e6a000c7e08fbf009e09bc02487170e0222ac27e804b1f8e14147aa80111ed206b41ec8d0302f1012e7df80031f823cd4027826f00223da40d9800d03ba161c7e183e11f8901260018fc11f7e3cd4027826f07b20de4220804100123bfc07e806d00223da404d8047001a478409989170f3a4aac0cb82c51f8e3d547dd85691f260124025840f0f521b8c0f38fb7138a31f419485612211012e0018d8b0be6012a027c0091dfe03f40018fc106f211040238d8b0f2e1e6c3809079081e04cc48b879d255617cc1628fc71eaa3eec025d087043a31f419486d313fd010672c896700123bfc01e80031f823efc22080471f8603ac9764011823a3b14020801100ce2042008c0111f8615e407680031f82110c0cf809b10b20474762804b1f7a3f2414d88cd1f6d012e020811d1d8a00447e1857900063f04023810b102101060088fc30af203b40018fc10886002477f804707b201047df804f1f7a012c1bb810b08b239643d983f90f2622547e2404f80820fcc7df404187b2000c7e0837900223f0c2bc80ed088611643d9804123160312020c0110012013a008c0031f82004421c8fc280233f2405380111f8e010402d8fc2808301d47dd82a1033a00447e280031f82026c0048eff00823964033803d01d245440f8404180823ef403a8fbb054200447e28fc708be3efc0368fc300063f0404d80ed0af64a143da822a808301d47dd82a1033a00447e280031f82026c0048eff090e010472c80b100d23cd40c48ec50172000c7e0837700123bfc02583990f1e1e3420684fd030242a47aa40b180063f0404d80111f8a01d47dd819d0542010472c80091dfe02c407180b987b2440a058c0111f8a01d47dd80b101da3f0a058c0031f82026c0ce82a106ee002477f84870096463c3c983988083019c1f580e922a2010203ac0111f8a002477f80471f8615ec03a8c871cb101d608e8ec500223f147e18fc700123bfc03a8fbf01723ef405888a28173100408e80b880eb003404e81bf08a20a9c06f405b9f8a0f641f383e11f7a28247df40119f8e004402d8075023a259c05cd1031d8901d67e38fc300223efc02380091dfe01d472c803d01d2021437f87b500063f04220845a80eb01d402d800d0125029e00480e31dfd01d60018fc100223efc220837900b63ef403a80a70f623f0c0769258814f1e4438080091dfe012c0018fc1014e1032059c7910e02248c053c39b09fa16b406a856480b70ff402d407580062e6a02dcfbd00223efc0238fc301da100c72c86e5254d00460018fc1008e39747de8fc301da00441ec83f91cb23454953403b96e21592008c45120fe0024454805b09e5000e0048eff00763da407180031f7e03bc008400380763da47e180031f7a02cc7aa8097033202e405380750146003414a80df037e3eec1508fc881730f6c21d806d212d02ce03a800d014602cc053cfc300063ef41ed843b00763da407680091dfe3f1c2bc845903021ecc7aa918b014e140a03acfc300063ef41ed843b00763da407680091dfe011c22784171f8e15e422c81810f5e3d5422390a91e69013e05381ee807700447e180e7008e000c7de803b1cb24a9c37f87b501d6000c5c48fbc807706ac0048eff007600440278f3500ea3f1c0048eff01fa000c7de80471f8602e4073c0ef1f7d02e61ed843b122e12bc38f879f1611000e00880091dfe011c2138ec503aa3efc7e180e70312061c7b48f550e6e39644b380030dea013c79a844700ea3f1a027c10d2481004609680111d8a045c05c8fc7009e3d547e280091dfe011c21392831f863ef41f38575090e041c27284a500b63cd48318246820f002477f87cd22b221fc0c08106825b004476280b91f8e3f140048eff1f7e128c2138fc31f7a140c95688a2822f02e411a8fc6820f3cd42808f688173013c7aa80091dfe00340c084ab1ed1013e0088ec5014600340278fc7089e02ce28d81b901be34e4884801f0066044c0578799054e3252058c7930f661b72027c0111d8a3f0c11a804f1f8a15d421e80a300123bfc023800d084e3ef4025848707ce02c422c87b3231645ac3c987cf10de21fc1cc839f09ce3efc79a8373002a113461a8899141e2e0a058cfc31f8a00447628407046a109c7de83e700123bfc02591610aea10f40b08047016602c40768f6905220a1c8968f351f6e3e4c25281e70aa2212422e401180123bfc05c8011046a3f1c0d9800d014600240838f550a361d0c0bc8113022d041e00481871dfd004600880fb089a02947e280091dfe3f0c0c38f5505223cd40838fc70a364174832410781ce10f425281a881f700346574011820e0f647df8fc500123bfc0238fc301ce061c7aa82911e6a004407d8fc70aea0a62008c4a70876011c0068d8b0ae20a647e3851b025a34e42c28a71052a00cc008906d034e33ec18e8fba853310ec2238710852306b445f9063021a4a3c2c5424783023da211acfc500123bfc72c803d008e0da47e141d587e21d020d4c09500123bfc023800d01fa06a41638295013e02e208ec009059d038e0c48ec4814f12bc186405b801a038c6578fc301c60dfc1f987411f8241fc2288fc70136) (ReplayFast.packedGroup 6 0x109c2a08cc70c5e17a42dd8bd50cbe049419d831b05c20bbc5cc800301c22e5c007818501d609145c88181053e30c20c2ce651c6e38fc734829708760682092ca110fae4634627410380f200e429c890b0d62383c63785c1086a105c00c87990c9a24e40798b9901be0a8c641410180f21ac42ee8133033a376433481d900321e646638c8306a2066203cc6b1024a08bc0ce841b00321e64663819f00f2040415d8c8305da0d440cc85d30cbd04060cf8019198e175a03cc5390d620494117819d0032106c3cc819f0d8a04cc03c8101004a2bdc08185590bc649940d385ef01aa076c47782ff08dd040e0998125045e01e429c819d003204040128af717f206e42a0841714ba17bc2f1856d030a040c2758591035703e427592b282071a9484e8102830b07240d4410394661cec08189cd13a2273c4ea87c501fd040629c8125045e067400c841b0f32067c09981b9198e150464181e706760d5421a8a5d18f2040457b4079837214e40c28133024a08bc0d68079033a006420d879919060d4421a841717320d540ea8b330fc606ac2b641d58a7204941178133033a105c20d80190f32331c0cf81b900f2320c1aa8185086a04045cb856d03c216941848f611d82062477c410185761ac42f78687189a178c2d58021160629041a782c881d737747b040798a72061421a8125045e0674358801908361e640cf802503721b146638417026606b45ea80eb0ab2040407c81d50da60c6432f85d103de01e41fe85a5168501e682d814100f23e7c4d38f610af63e720f7c3010bde1a7c43480d483ab36bc19a410181be35d48d491a681d704cc07591c11ae903ae29c8185086a06e4092822f033a006420d8799026606b419a8a110586017c29c843517aa050c17f83871ea63e747cb8f951f463cc47288ef9020203ac21f814708c106160dc813303ce07540798185015d079e0ce8125045e006420d8799082e04cc0d68c8301e62e620eac13322c206e40798d75170e075c17f83871dae25020dcc133231906b629c8b608353304c4a841a7a56e07445fc419f8d8219248424125833e1b040ce841f0a72069c00c8cc70266106c20b80a10d6204940d482a30fae23e48c6922903fe10d4118856d03c21694275830913f906a629c8b33170e290a092c133231a067c360819d083e069c00c8cc70266106c20b82a301421ac41368021006207fc09280df0a7223e40798435077231942f7856d0d160c044fe419f833a107c29c81a70032331c358813313a62cac36283570352496c1908301033e35ca0d4c6b1165614e40ce841f0266069c36286490c82099400c91ef082e0cbc41d841b03521924320802118b606ae1dc90ad18c906a63248b04834f146c00c419f95ee4adc5fc80b501f5067669a81330a721c120ccc2ed00a906064f98c7913e904ce19b85390d62122a096c0b51e1d04768658f2710c1045e08d8a64821b119c5d4410b990201ea083c673177a101c84f40fb83a243fc34c833b144e20ca077c0571e3d031633583d9207a2e6c82e874122061c3205cc0e312b2185405c861b12a6178c4ab866f031a32049458393129214c4296894f129a417403280c1851e2e1a05cc0c101f6030405c89410c2a198c07189590cf649a458740c1817214c4077894e81731b0c36085f30172255c08385930a6214b4407894f129a031443c84771966251c4a58943128a291c025839312b2347442280c1242d041e05c89570c2a063407ec0e312b102e630a86a70be6198c05c80fd129e038c4ac87ad109a22ec4a540fd8be602e407dc6150b2e1a9c1bd8753125d02e634386c10d7a16b42c985310a5a253c4a684eb08ee1ba468c87a112b202e452a40c581de17cc2c988790a5a25344a589470c2a0ce41c08959017219e4062895281df164c296894d128a252c4a080150d02255c3748959068203ba05cc07b0a62253c4a280fb01de0cec1a0833f1282250c3468337127a164c05c89571a3213ac34b87a081f719e44a540ef8d861b3c301884c81d301ec4a880e312b2186c33b80e90ffe41dc4a540e98fe6180c740853f1291038e071894101d2178c4a9893309fe089c17f800281d3038c4a08957002a25442ee89331bb60c144a980e7844e000a071c0e301ce43944ab8945067624a438d40e781c6253c2f490b90a6225444a2833b06aa198c4a1836b209a1e0c30a87d500f60aac4a6875d1295038e1ad868b10ca14f45d8921901be1bb407980f912662514833905d03c2163c90b8c63072612ec2a0894b129a1b5c317846d18ca0cec270871b128e254c4ab90d50cfa0f042f487c904ae2542062cc130b6502e603d8395126502ce19d8341067e250437989428163009434586391805029e5fe804b0c0a0cec4a1824f177102162f4895080eb37ac8c685fc80b7153c5e540518ce21ff42e6404fa47639ba025c33f06c501265b68e44808f0fcc877403d9376082c50e40118ce219fa004caf105c604c47874003808e012472c800d07b2002477f803d1f8603ac04286ff0f6a000c36f400d9f86000c7e0800d1f7a0ddc0048eff0092396401e804701d60fa4953810b23021bd437b85710b5a1e3405980d512462cc47e3400d801a0dfc83f90ef00223da46c58d8d009601442c6876b20e9012e7e18fc9001a11447e380491cb203ac2e1806700063f0404d804b0896))))) (q (q (q (ReplayFast.packedGroup 6 0x3a403d861b147e012c5408079116d03fe19d8bb8801b031457286770b8617bc553800d0d0e17a456e80ff00f6186c080815d1b56213c400907715890576032833b043e2faa080caa714020d2c55b40ff801a03a60628a9501fe43cc07440ff80ca0cec3798bea81d32b9433b836d0f0240d48608541179222da006c0ff156e2a540628ae514d617bc55380650b8617a456e89bf0b2a0e5c0d0822700f603a4038826304060cc46a98d6f0b6a312400687fb1f961a7c3a689791f9d03fe5358a950bde2a9c0628ae50bd22b744df81a100f61abc56280650eae20140dd86f1066e1d1c54040f1866e03c2062c0ff018a17bc55340c581fe040442f86830b862a5456283c102ba2b740f18ab7018a26fa0f1c83d0e8903161ec853f014e43cc0ed88e7018a02042668e4c82bb17a407fca9515c619c40328695106a1e2c0f18add01fe167457a92cd030103fe54a8ae302ba19c434a88350f16078c56e88290f862adc2f58025154e30ac38d833b08522b142a080fe83c7005434581b883bf01ec3538eac82bb2b8c54a815d15ba00540eaceaf0d1620d43c581b8839b43941ae86ec837333b436b415d80ca22b496283b10bd60edc27c862c81d303a454a410b8fbe3942032c01315c617a456e806515be28844df8e1d0ff61d3495b85ef154e0934040894e81fb177456e40658026178c57140139442042c56f815d15ba1864032807b01fa1a9c33891310822080c009885e80cb01940ae8add002a288430c810b15be19c43178a810d56104439c885310bd05760ae806502161a440dc8adf10ee18bc39a8a6b137e0c0407341b982ba01940c7c339030321dc9138cd1084a366c05b415d80ca042c56f8671144201ec35386170822149c42f8181244d019657286a502162b7c3388a2100ca2b7430c873908220e4c500885f00f20d3407e406595ca1a940858adf0ce228840ae818f00f6019430b81cd0821063e5728adf0ce217ac553869510521f0c84d8ad1158a1fc48124127802a2b72085c5dd15ba00542ee8add14424adc085861920be2a5419d835516e62a040ef87948217177495b89bf14422b7430c8ae50cde479c1ca882b00f61d6c7a5824f04f903f6510807b0c2e1a9c07e8a0110be2b7403d859714422a0412986170a6e11dc0c7880b0c0e101c093849f158a0e4c339810a831f01ec41687f521920e4c0c78d1c80cb288403d8a8104a62b940dc866f1402217c0ea8add00ca1a5409387bb1055075651081b91402217c23b8ae500f6185c1d49299024e12ec2038cbb105620248ae41cd80f2217a0dcc07b0c2e0634572415d87260eb41d88aa714022adc63d8ac4820f12ec34885eb159630aa080c5e315be14e42f78aa7137e040434f80a711ce02045628389078242da080d05b137e17bc55385e315be1ac429c89d3158a0e241e080a7041e42d207ec4110ce62b12074ca9b1501038e90b88df0792156429a80e3036218e4327851d00320d7c0eb40e38ab21b6a059ccc70da902c603c815c814f038c042c959016202144a480a712ae17bc4a383971296473433c85e312a624cc1e082570f7a164c8a640b18162255c0538951015e17744a9885b105240d44a780a712a225644a59269020e1b344a68cf900f502c62f785e3128a251c0589269129625644a789a50a7e254c1e0898900f602cc062c9ab03b643cc34f8f76816720541e990190aca01e40f140b18a7e02bc4a880a712ae13ac2c885e30386254c49980e9128a155c49e806f04a902164a880af010a17bc4ab80a70bd62542042c949129612f4500894f128e177c41980851976255a042c5e312a613441cb8084814f1a4405980a701622562059c6910166040407e40b381fa25140598c7912e203142a081c3129a1514912894e818b25140598aff18f102e67028477024603bc92e40838612020a058c07b0c2a1a9c0588bab129502c629880b1129d029e4ab80a712a601ec30a86a70cde042c1c985e5128e0e5c4a480b9018a1f4c4a740a780f6165c30a8957002a2514757882b1052202481a80e312b2040430d80a68203255c8f388350f1620a481a866f127a18644a286a5082206e44a1892d23ba04042b9894e8373479c41586a5127a46c403c8c02835b417404689e68343186c3b188510c51067e0e490fc8337066c17183c1129505a62df8391181d04ce15d81cc820701ec30d8af8815f17a409992250a7a02bc334819f020630f43628653011617040b48c9e820704cc0cf81ad034203cc2f5915b06fa040a0d6c28f034317ac82e83b10266040a0cfd12d0b7e41720cec08b1c1d04ce2f48132833319dc3424185809e03ac001418180f20ce2099c30901f217ac5f48b9f03ae2d1c04f81b303021b0c09992b310d613da0c0c66901f217ac0488271207904ce0578b24824b25a482e40af826602bc2ce91e9215902be2ce86690a7a33ec092828f225a03cc2e083b5015d04ce334853d19f61674966412583c241741d8917e820713dc0f04101867e26841168c7881c3036c06380d90366027c3aa40798266004c29c82190b7e10d402c8b78802701e4009807901c2177401285e915e20c042f581010206089c6ed800c820700945394101804a271a075c2451819038629c8133193e01e408183b5076200e429c890b02020aec16286b11c1e19a42f585dd0266105c00c8d170f32) (q (ReplayFast.packedGroup 6 0x264645800c81330cdc04d86af21bd025e3b78897012e02644498cff122a0c544648e231121026e04d809500f60644649409b82fa025c04c827b1262225c04a91e710561dbc67f88d90faa249c04d80af00f2247c664890e82fb02540be8191901620b40c8417d812a09ec13f88b502fa18c431e869510561dbc3ea85dd112e025c04d80991256267446a8079120e144447f417d812a09ec13f88b50136026430386170bba24ac4478f4d02fa225c04b809b01321dbc3ea8cff11aa0cdc03c890718fe332447b90df123109fe04a88970136026433891750d2a24ac41580af0e5a322c492427b912e09ec41a878b19da025487280248327227c396819283b30764058427b812a06460a08698812b225c14a888d10f6025c04a809904f60a6413f86b703221cc43c4837084f70744006827b041602bc458427b812a026413d8297053317dc3c383708087150c813846d0cfa0f042628042852b0a6414a8097013602544538897001a22940e8846d08b90a6614a8299053f14b4453429991820a5404b809b053e14ec275858b0a820a643ee850d114d0a663998897012e025414c429f812e026c151872b21660a7c14a88a68547225c04b80950322064c0e4886c853f31fc287846d11e90a660c882978392029a14ac29511920a5c46080e31126225c0068337191607449488731113e1e2464d829885370c842898576852f0a5c14d80e300190a6e14a88c8852f225c04b809919161cac8d6831506760a5a14ccc8b0e661fbc6b585412186229214bc2951182232464587330fde35ac2a088a521a613240534295852e0a5419b8897012e0264645872b0e6646b43f78cff11a205cc4334297852e01bc006429780f60a5c14c80970132224c67f889685331dcc3ba880d0e62324c44b8c8b116202bc0064297866e0a564608c2502fb05f469441938a66025c04a81ab03250a2e30b807a842f20d43c5890c802f32148138161080e005a0f3c4c71976151c41487c3042e364415084b503ce40940d1c3bd0f5503d630c81a3041603d4145839301ea003414a89f711e61aa435589bd00f226ca14ac295137a1aa467189ba852b347425d88f30d4e426c03d41a38c3203d40d1429190462a2213eced7014d09be00681cb014d09b64f581d1141909964908eee81d72f5c4b9404f81d6013a098c13101f62a6212bc595027d09560d490f90c8e082c0f841f599be338436241f383ea07cc3bb909284a73eb47d483db1f6108fe8f190e7094100f601e8ac6843f405c80f85c91fa9087668e8a008357046c0534117822e029a0bfc6c303b606ac0bf41c58fc241fa0bfc1db015e05fa0d6c77d0dad05fe0b281db017617c20b2cb9f17d20ffc0b28e0311f221aa0b2c28f02fe076a0aec81b14f9050649480af02ba0504526895f14622f8a0aec14102ba268c2f587f082bb05040d6815c828329340a08165176a2f8c5188141176a2f8c0b281ad82de29320a0c9290c2a1a9c52681ad028212ec0c6881908220e4c3368d2708f207144b08a4e838b48642e38b9a835b12ec0e284bb0d2206b4691898301c6087a0d6c53909761a4405a882501c6259410e898b075a17840d6421d8d4e050410e421f897611dc68e8d2325320e4c5f18a4f251a257a0e2c98d176a348c5f141418282256c0a080f5043e14b426584cf038a25ea10fc14101ea08fc271821e847f2a8c0e2c16f1461050603d8141097608fc0e2866f19020e4c68e8634838b03d407184bb0d22071468e8393229e320211fc0f502820576057897e828312ec69180f501c624dc0a0815d098208fc07a8253015e1794616425381ea149c35b84bb0c3616642c5898b0a82189c2038d88847f03d40578c2e82bb050403d91e7105240d44188803105603d426085270976057406b85e500f2180c2a08b7f0962235a0a0c0f501c61adc25d8d230282231411f866f23ce20ac4048253090a32041c98b9b0bca101c1c78c1c84a714cc60f423f8a66308a0a0c0af01eb14c4006403f8a7a00fc11f868b244205042c88683060a193463283f70806376c525905d1dae000c10c922923d206a40128c0d15e100fe11f86830d160c14321806307b214f42b886ad207a376c07a800304a6317482e8969187638947868ef9007e3c42129c55f19b908fe90c853d121608fc1228235048f0ff45b442458abe1b64910423f8a7a07842c582590aba242c07c823581be0a9c36b40f5811a03d45e8905c8093012479441ef89d607bc15c422f8a7605bc1d58601250608fc209422b901e0ec4058864a834b082c0d240c38186128210fc52d1321087630a8bce83ff107c01d8ccc83e3046c4dc41ef83c22e7c5f488f8827311fc09c41e78ce62ef20f1c53d100d049e3268126837714ac5c941a18a720f320aec67712c5049e32288fa82030b6c4f140fd98be2d32074c609000503165cc86f2801b003456f80c501d2168c67b81fa81d3003456f80c50bc62b8c2d18cf715a23d2c127806524a62a045728beb23ce20ac0b3876f062903160748ae3018a01ec0068adf01fa177456e87f10c2a1a9c34c88f31056217c3f990c907264b2a07ecaa714022adc1a580fc81d300342f18ade818b00342f28ade801b170c54a80c515ca0034571885b106a1e2c07481011a7a2a02080c065004a2bd409340e98b8600340628ae310b620a481a8ae5152a) (ReplayFast.packedGroup 6 0xc04001809f804a0116578801994e6089c4e3401180f202c400c841523de159a004c009066e08cc04585eb0bd217740578669013e056c2e088e50cb61934008862f03262d3c5958301004a30ac4318af0802300242ee809f02b6239411985eb0bd202bc070802506022bc400884bb159627ec0738b1e802302bc2ee85e901c200241198025013e056c4728301000604cc57880110562170432d80450b3e196403c808b0bd6039489a90a91e563dcc1668b5916ba186c11d413382b209b2072c02515e219a441b884709f2218a070c0af00120ac404f85c10cb60114119859f016219342ee815b11ca17a403c85eb02660cec84f842f22060384184809b09f630ac12d8bb3132631e2070c09f0b820024119859f0162427c090409f813e02bc1d8800917aa17a411985eb0bba18bc0c98301004a376c61591d7138d027e00483371c020ed41d382c1076217a415885eb015e0114184817d09f609bc7bd4045866e2f7c840809f03ba2c541a9832e801317ac02285dd0bd2071c0578c2b09f206045fd81e50b4200c45ba830904b604b40049203241901160c780451e4247fa022c5e9031e071c2f580af185613e42ee88e5030216b413a83930b760e9c1da90ef03ca47f43618c07050a242c218819d082e11f437680e103b226dc2e5886918aa01144b5870301c9067661585c720da036c8408c7122120674112822903ed089645b83c483ef277c4ec88e9091907962f585e903ca47c41428bc683cb109466841c78bd617a40e3418f8bd617a42ee80af031e170432c86e103ca13e494c41e5831e056c2f58181220617a42ee80af03ca14e447284f1010e26dc3158c2b0aca0f120f2c08b0cd22c620c7c28f031d06768038b2f0c55063e215819c830306040fb82b10bd609d42d685e903020c040c98acb015e30ac2ee8ddb1d9607940c786c304232f4421a41e59f3e000c0f280451cd6475c10841f78bd2064c56585eb015e30ac18085dd0156440c0fb80d901b609041ea91d716a226da0fbc3011cd607747bd8121025a054405341938bd617a40c941818bd617a405784f903021b0c11281f684cf158c21442258d161ca448581cc83ef1b0c3458285051e1b5443b898e830317a405785eb159630ac34585dd150e0d6c0458669217e06040c7893f044a0a4c7998087136e076618491d6831f2f5488191fe82b32bc407e822703a22c72025cecd001a1514549804b14fd033e15288350f160cb2066c07b144a185c066807b0d4e050447940cd815e14c403240958d1603ea02ec6a916c501660ac8a60807317a40c78059019e0174003868b0c5e2f6404980cb06b602bc34580070d5a19a491486d50ace00e469a82d70c2609aa02cc68b019a16fc334865d012a0164876805d019e024c065800705ad033632d80cf03b1024e1ad8deb01bd017634585eb0bba2a1c054835b0d5a19a406680c706ba10a42b181b3037a24fc17e83bf0cb6024c0fb85bf00ba021c417894683ef196c0ecc8b30b81024e2b480930b81063e05782c30153001c35683b11656192c0ec833880bb017404ac6ad03ed001e00383b1000e21dc2ce85c1246a063c29f826701520aca003c59d000e0b1c2e040078bd233442ee8877015e145c932917f012a1cd402f92350b3a02bc2f58301084e30ac60380031cd63b2c8eb8ffd1fda2d4400342c78b3602568bf8094858717ac2784095815e145c2f4830110ee177439a800319a249941618af10bd630ac04a42c38bd202bc16185eb18550b0e43b85dd015e145c39a8cd124ca1a4418080031fda3ff42e4800885570a9441586610f5a063465242a5854a1a6434a86710ce6479c62285e5149d0a9615582a50d310aae34c87f10d2a17945f842a58d16486425d81411bea1b5c3be81e08027004c5aa42a38026444a14fc013197d047e009811e8533004c8c74295802647b213fc5ad01aa2ac48f388350f163bc4546427b854a0bca139c0af0be109961d9844480b7016c5ed424b8cd225ba11dcb4d16ba08ec5a240a38146178c42580a30d8e020c56a8a1f0c3234fc3fd874d137a093404080a683db07b487440a393021a0c051824b0dae06fc7c340a38b5a02740518df5120a411c48886c30a620b64219424b8d8e020c37680cb130242047c3845118661ab4125842f17a24b5c363808307b21ab42d68b2b15ae2d7c0bc82ca84970f6433391031e66021c34f877e844b188476d827283ab1a7c73f408395b6020c0ea80d503fb17bc56c41d5954a17b456c416f807e05bc09040838106092c06a8a9314fe17940fe81d515a907f600a8b410bca314c5e28a0681071a4412580d503fa020c01241fd8d22179431781fd002a0c04112424b8bd62a92112cb4118a6039c50341c79596064e05784f8825b13d40964191967a039c502417d8bd602bc615409b8612026a075c1652449026e09081db01d6099204ccc9504c60cec48083ca812b1bbc7f640518d3220ac3ea87b90132014404a40998a92188c76640978a62071c2a5857e80d701ac033824a812b004c8c78095156a28b423984750dc50256009848908d611a489c40518d3220a481a882b0f72089431280511c7a18ec2448ab480270254009882b0d2a19cc45240138132025c3968095111a004c05788b1002a186431788c9031a01e414f4013912e025464580128133025c0c9872d112e))) (q (ReplayFast.packedGroup 6 0x13ac55a90710f821c9409c80a282572b0c54981c9137a02040958ab501464954838412b8256021435089bd01022b0c2668a9303920f6429d823f16422fa40e281d50782178c56a412b9586133454981c9010a29a4095813509d62d2c79f869d1afd04d655a813521e241c2051cab5026a13640af408582b217a456980a3010a05640b485ef002105a60ed8159137a2a4c00681d107b2137c04092dd16410566549800d15b21e9442f8169004a01ec52d82a510561eb40ac861500122b4a0b4c1d102de05a4534800715b622dc2e2416fa4560a920b4c11b002a2d020adc0772025056603d8617143d04e604089bc8267186440f413184160932092c62f0166046c3488015004a2c5c03c8125169207ec12e8580824b1acc59588ed007e17c208dc2c5002a2a5c33a8695106a1e2c081c29706e103fe03b853f243a2ccc521865923d237e207cc3e7002101de03b80f91652075a03bc0770cce0c2435f8c8901ee02341084077814e01dc33581210cce040c07f84f5016a35940a88cf28207199c1848ed681ff1afc2c78667037a0c246a786bf0d82322407f815111ba07d207fcd091912052c6a740d5867e244a04cc11b1105004600885e31556035404c807a81ab03fc4db87ff01aa04943b18a6281ff00442f48aa90cc6026408181750c6e1eb206ac1250cee02640988103002217a45548c170b2a04cc03d86150a5203544f6824f01fd04ce09280991469035660889ec8133049454689b7154604c404c85470a9e00340378aa4813319dc09880d514c6026453c8c1108e103c63c58d3c813300443338cb3057614f404c800c81ab00442f48c17155204c406a82c5044e0d0407382d514f20ad415780f0826300442f4810302ea2aa44db8257143104b688e8294824b2ac406ac0110bd20352081c89b00221d9c29981ef1541039e2ca8347056e19dc113874705aa1d943b4840b100612a42e74011955e039c0578767155e0044081866102ea04b4152882b024a1eb2096caaf002205d45318675082204961458a188207040c0048aa882070044557866102ea16b400a80d5054a20a4419882d206a1fac3b387610c2a23c46058c151546050478085471176459c04b857d24c20a840e7829e8023004455780e7955209fc0534011955e0044057800d054a20d43c588731519004655780070022298c33a80af0b3a17744db8695001a2a845588aab021a4a5c552807914f100462ce8cd90406298c2ee89b700222aaa072c025001200e2059c0e50166022c00686d70daa0cec2a081310ce21a5441a878b06d62a3c137923c81cb1774059808b0bca035407080e5001a03ec54b40e581ca0094152882b0166280433081de81cb179406a80e502060a9441a878b10661fac05980e10116003407382a5106a1e2c415876f117a18fc7a586d70c5e093c19d8311037229da081c0e5054a20d43c588330fd602cc2f280d501c200343c28a9681cf1e1454740e5802a02cc2f280d501c200344678a6d15722a5c33a903b053a48f2070c4d7166d033e82f833b0e3502ce067808b015e0a9441a878b105602cc0718661037218bc50b8a970c32256c55e40cf81161a4401290510166078c066c53d048a08d40d681e102f6091c13940b381161a6c36a408b819a0164341868b0d121934321921f01162bc40578aeb0c1e0a145148019034a271a045c64300b2487c045866d0c9a02cc41580e1019e4082070c0b31056022c345866d002a405481040b38c860164066921f0116038c345864d0ede1f54059860f0c1a101c00a824f152e29b4569902b03762a0c2a0831b0db5033e25d8bf703c20eb40929126819b02cc34486830be21a24059816f00b102ce0578058811701640578683157e1a2c00a8ab880b31a2c0458015004a0164336864d01660334810882b0faa18342038874819b022c3458007004902ce3458025000e1a2c0128c4715a5027e3268c9681171a0c345868915e200646ed83010005001e004800680b31a0c05a404b80f603344c38a12808b1aa4917403f807e0484274822e8023408c8fa8eae801300241418011001216f43074011808a022c00485bf0b7a1774057866900220164006804b0d1602cc04f853911721ca44ed82d68167022c00485bf0cd214fc4ed8434813f0504345809f056a01ec098836101f60c1a04fc68b0cbe0a34059842e809702bc2f48009008a01642df8213042a17ac025853911724b2c2908c29005e283c23e809f06120484096409f8a72046409c8a41186a04640ed8b95014d012e00885dd015e011402c800d019e0a94414903500f622dc0258a3f1626085c5424059808a004404585eb0bd202bc19b80790c5e050402c824b09e101662b288b706123fea008c045001216fc0578059066e0aec00882af242a10ba02cc5dd0bd22bc4057800d153a2a2402c8af90206234a02cc5e9001217ac55780af001a230c2ee8af1008a16f410982150d162a1c56683c100b20afc413816915b2101c021405980b2230c04586691616197c1c18291076e13c47af40598976227461540458bd200242ee8d6f0602000c04f80e1001216fc2ee80af2136011454c800d14de2b543b68a84808b00242ee8d6f0bd20c04001804500b226d2022c045015e19c434a88350f1621cc0064045801217746b785e90602011400140e195ea00242ee8d6f0bd2) (q (ReplayFast.packedGroup 6 0xa8437980130b4631645d4840708da057428640138106003471e897517e20764008801b0842343457486f901da004c034806d0972228200bcacf002e07720efc1bd0d5e03d405c828f0d2216b407a81bd0a7a02ec6fa905d086210642f883fd04b21bb20e3c261044106f60f181bd062e02ca0dec1bd001a0054152882b0fe601ec30a90c907261a9c0ef8079096e071c25d821c83bf0a9441681df010506f60f1801500f618540de41e3802a0a9441587f300f643241c9861501ea1a9c0a084b7001a0a3c82e41df8cc2017400641dd95161d7456741d9810607740ec8a8504be29f20eeca9904be2a420ecc92d134215042ed88b6839f14fc67741bb854a20a481a90d9038206ea0e5c01b0be105d632a8174838b1474041415990d6020a07ac015054a20d43c581c50ae203d40ac83390396073c29f805703af285c4868a2a839f072c0ac8339062e005415281c50ae203d40ac8a3703a214c441987eb1476339c51c41cb838a15c407a8159142a07142b880f5016628ac00a81c50ae203d415288350f16243450b41c78cc21eb40c691f2838b05642d6800d067214f40e28063144507160ac8339002a06f6152882b0cc2049c0de41a390521f0c81a882b0faa108c2a781a3054243620acc159002a0a9441a878b0206285a0acc079002a0a94415861902b106f60228082834711b425a90d5034609da0cac279032906ee57f8082837304940dbc33900ad06b625f8010834b01e4041419d8bd2067434f8f8709de00442758981034a06b42f18afa835b0864090810b04aa3bf20d2c20f0229067685c8981172e07820c9c25303263e9c1ee8faa83270f841f38fa4832307c44994087810e1014008418f8a0e16420c1c41908a50606071808280ef01dc5d3417d80ee0d9a0bbc0770c3905d603b876a82db01dc52a405580ee0152039c07700e504e603b8280824f01dc61e411d80ee222208ac077243d042603b82f081ff01dc2a640fd80ee0b9a077c07705c9038603b8b02818701dc08440c180ee0e2a05cc0772079010603b86c4805301dc32f401b8bde17ac00d811b014e006c1d5811d08aa00a4041916f080e17941ba8af1060a376c020819101fa072c08a4075801a2a243ae8acc80af01dc90e402b901e05b407f802902ee034c3a782428053179401483ab017100a6599801b0756048c2f5807700ae14fc01480c1243900a603b86b10d1e187200dc077075614fc01492071666203c0ba808d0056279c27480a709da02b42168075088a006c1d180ef020a0c240ed82710a9a1a2c061841700f2169c09c80d920b1030e2b288b71e8101d60148b33011a0eac29f802b13ce13a405384ed085a2ddc0918b770062203c046830903b63b5c09e80db0b52171a031c07719f500ae0158029166602b41d5853f085a481c407817500c61abc2d185a913f1018e06184ed011a42242e380db01c2018c24f872f0035018e249830900ee09c47bf85d3149100ae03b8029166602ac056853f0756481c21686b11a46048c23b86e70742105c27487ed006e00ac184823910ba04e2014c3ab0bd600a40918b332136326435880ef00c6472c2d3406380ee015c34585e50c3900a6014880f166645bc2e380cb22b614fc0148b3322de203c2e380cb01b6027404983ab01c217bc24f816d06120ab2014c0750052060486b402980ee01d41d5853f16660234357817d024e018c24f80a706121dac01484b2824f01d409381818cb2183a093c0771666015c1d5853f240e10b420e82a911c2183c0828309024d05f629f86af02f701dc3b8407582ee14fc1d5849f110a481c0bd801b0fc601d20bdc0770d5e07e46204177970e2cca0bac65d141e015c430413988ee434409c886b251205da0b6c0b122dd038646e813d08f6127a035cc3704c62efc06240538042008c2d5404b8a72020a017c11b0bba046c0298009005e02cc00880af01c219845ab9021105620c4401800d00f601ac181903f009501ae18189ae80a7046c004811b0bba01ac05b8c09005e02cc1018011015e038459d902110621d2c5c5806500a627245798a75044e1c3c1244053823600bc035909b0106004405780e10bba2cec810859d021a05b408d85dd00d602dc6048691005e426c0418011015e038459d902110661fac41587d5156e2ba468683db07d22f1c6689235246e101c0298e17030633220b6c11b0bba01ac017909b0106004405780e11676408441587d50f72215c55b8cd1080e20e2035c011023602bc01780e10bba02cc59d902110561ee41c981750106215c560811b005e004405780e1140216742ee8b3b204220c43a588330fd60e4c0ba882b0f72020c42b8ab715761f540bd8a1b00a2334421384070b7e2e2c6648d0d02da060c62b4051810602cc102820900d62b046868097039e01420bdc08310ae26e20baccf9023500be08d80250bba167466c8c090b7e1a44057853f005e004418284f9166905be004811a82db02bc5008a6518f6299a0b4c6171455046e00a811b14d905660418661008904e601381b70a3d04d63bf80108147137c0084085872e0042041c0a7152604d405180830d8e004404281c914622ad426d8138826b028c0fe80108147028c56c84e31526072409a4139952604d60b687d8825738bc881905501223b0c4e58eb7003e031c94740a3810a2a4c0e48ac30256) (ReplayFast.packedGroup 6 0x25410d40cd8a56413a01fc0af0bca00fa045c08b016f056c525869b055e2e72045c08b015e006c05b82311bea067490c80cc816f1ab404580b721bd022e6fa819d0116486408a80cd016f18bc19c40b381ae1a6c5d24071a2f601c201bc3370012411c03c8e13066207cc0588037015a3002038c15b0135005e15880d3002e01c2055c0af000300045754075800201d200cc0010031026e000809a812f0004578409580022bda044c0010b5d01fe0008eb280db000463440658002222a02ec0011185016e0008acc80a3000454e404580022a2201cc001157d00be0008af8804b000451440158002271a009c68b06aa10a449c905f05761ab419b9135001204bc5ee829b02da05e2005c4770105001e35982bb00510006012800b00020054003801315da0a9441a878b158e00bc041820700de2a0c006890d152d00be152882b0faa004c296854f18f2142c19d816718ed00960048000800f002c0038001002a0a9441a878b10661fac0058013152e2b1c1c28b11001900560b780018002004c5638015003602cc55c8aed0a66451c26086a5132e23ca00ac001002a3272000c00b002a00042ce8007015e019442d882b106220cc3dc874b0fd6009405b85eb19b2041c1c98011140200e4022802f00b62aec67c805080b7312c67b8082808b2b0484a8ace8073002c01285eb0b3a005458080af19b21a4427880110e7a21a2017c00b004a17ac05780650b3a004466c8007002a216c41487c3144a286c35a8a1c804b02bc03285eb0022002c2ce801518e6001c42d88350f16295c2f9802500f2020c18f81e7021a21dc19e8ab3246e073a012c00b0b3a21dc8f48d98802b00542ee811a802b009400a82bd0576002c05d91e51e95009600580050b464b5401281cd0bba0a9400a82bb00162b84041800d105240d40098aed152e2a0c2a2892c804b002c00a82bd1e960aec8f240158bca002c2d1868d0d5e00a4152882b0faa17740098015004a2eb4017808308c6316420384490a11009600a800b0b461a34357802908c60a9441587d50bba004c0598a0118b22b8420380250105005600586af0d1a00542d180290bba00e429e85a315c2246c2408c5115ae10d201cc00b000a1abc34680fd0b464b5400a802908f62c8c19e8c51039d005600580bb002900961288508802b002c58685a30d1a1abc0148463054a20ac3ea85dd00261a4400a847b00362eb429f8083089200940be8265005e02b48248432805f177400985410daa0942012c261178d00562d1868d0d5e00a423182a515c2020c059882b0faa004c5768a2d0019002e0178015008a009401c800b054a20d43c5800d001201ec30b81d71429002e01c8045002a00bc02d800900f2020c006807b001605a202dc015004a0a9441a878b008a08ac5478873156d00e60178025054a20ac330803905561eb403c8ba08073011401282a5105a1984500800d00ba00e40414045815e005201cc015003611dc17a9298802b005401780450022046c0368083007214c4358805b00c901b6152882d00262664330852d00da20743b0406d8282004c0c68995105240d441587d5012a068a01cc015005e28bc01c405b80f20ce405c404580360054017805b14460a9441580131332011202dc02f002a050400988cb204220ac4cc8a23008b4a0455c4015802a00bc01cc01315d9005603d802500720054022905100b603ac147806d20cd016e828828f20ce016c036c44f14a2156c376405b8d222fd2022c01500da00e4348804520a20a3c15782b120ce105c0b886ed0ab62fb4184808911d5011604181410036004c87c8935014e2a3c5be807f1835005601c8127010601b48f38829206a20ac3ea802f0026011400a8b5302ce2a4402d850a808b004c3ea86610a5a01145c280958a9e09dc2fa842280db056c01cc00d0072479c41a878b10661fac009806d18ea2e12036c5310026233c6734039a3ce20a481a882d0cde00bc0098999066e009415d8079010638f409485f50fa500be07280250d1602cc092802f0a762ec490c80e300ae41440b58339015608d2017c0e5002600bc059869117a6050400d80cf0be100be07280b3005e050401282a510561f54009835b024a02544718b6717861d7404181a10562217413380de805f02cc05480b30a7e06e2000c0f1005e01b40008039004901b60788007000300044e4402f801203c2005c4d3197620cc3f5882b0faa1ee4410400181e200042f58010800303c48f388330fd620a481a88310f4620ac3ea87b901ea14c4017830b00261374187809701da01e416280830a8a2ba40e08e3d21a6115c15083490ef249ac3c9811f095a019c000800b00da0e741f7402f82ba03d400d8011005e137409189c90d1603ec4da412382ba006c01782a5106a1e2c07a8123136505764d980b3139203d44dc84d3197620d43c58123921a26d207ac00d015e03c600989c081db17ac017406b8246020a034c337057601e41318c8f19a5005e61b925304c603140358c490305005615280f11069004e0ef81bd002a03d42d686911bea004c20f8079038e088c62c8017075e17c200bc5390d5e209c23e925d199a33dc0ff8c3521a2193406e805505f9004e00a81bd03be03d42d68691002602cc0fd81ca8027217c041800d054a20cc3f588290f8640d441587d512ea005c0dd8e3d0676)))) (q (q (ReplayFast.packedGroup 6 0x3f740548fe080834b6c09a403b8102399201cc1211de900de7d78fb501723eca017c5e3000100962f78000803b17a40004009800213ac004817f03c1002600085e9000213ac86f865505922ddc0788c61079d000600080af00a60144004800100720ec4025806f00ba08ac0bd4009803a000401c800904550076062804500b60cfc4f740158e8202d2000c015003a00e400d80130002198c0068037005e014402d808303a20dba00ac041004a000401d807b0b2e004c036801d027e005201dc0a7003a00e400d803b0026000433180cd006e00bc02880bb00b61eb43b0854101261f143fa84b51b7e03cc2d8403b802600ec01c801b0d4a1aa403680eb011100ee01b80010cc6007435c878b02060142002c0050a7e002c039803b019f01cc05a40bd81164b7a05ac00b019d029606c90ce8073004c0288039001a2804808803703a202d201cc039014a00dc066801d00b6119468781ad015e00042f280bc814b01448088037014a0034009802f0d4a4b040e88f24814b010400e8393202200dc0578001004a0054066905d0d7202943af90a081e70e4c02540f18a7a063a077c0d112ee02b47f78f570a0a3fa2076c0ed1cc602b47f140ed802202a4732406580ca04ba025c04b00e610b2075c07318b103967648f59030e3c32071cf3d1fea053c0a68e6923423de2070c0951cc9037e7f28e6901623faa05ac02f001a016c05a836e81a303447f940d39e7a05147bc40d19fee14147ac40cf80de0712015c00b00de1272004c015002600bc02880090055025e2a3808321a500260098009004a00bc35280370cc6082c0678e1d012e3d2c127801d2081033e331802f0d4a00dc3fb801d0f4d033635286a9030200ba05dc0bb0082009400e8013015e00bc00086a523621e0c91281c306e102ee05d86a5018b004c01740bd967e025a05dc00d03a200dc9608f2480230f6c00840b987c20042058c3df002102b61f1801081570f9400840a987d2004203ec07d0021027e1f5801081030204008409b89b2004204ac3ed0021024e266801081170f040084083898a004203fc4fd0add01e628f808280ef148c04140758a4a020a039c41f010501c628a808280df14dc04140658a6a020a02ec6b10105016661b80c480af294c4f84041802600260388051005e011419f80091dd61a9401b801d0f5a2134020805b0cf2035411690c080830024775802f0d4a00dc3d6884d00a20cfc00686d100b500de009802f00a200dc01286190057000405785eb001a00ac0e889830c66434a01bc013005e0104029806f02b600da029c05100e200340e88013005e01141e3805a808301ec30b8615004a0024000403781061adc0228051067e2eec02d402b8a8e016a00ec07f015614b4041807f024e16b400e801b005622e423b888720fe00dc008852711ce0ce4184816516a211bc3bf818b0b4a3bf201bc02b006e01fc293806301760ce201bc01d00fe006c139402b8a5a069200ec533007100660ea8e64802700dc02b8079008200642f4802b0676020c3548013003a00fc5738663001a28940998a988087004410c81db23c6042c0d3846e8083006434186d50a8217a401b802b0676004c01f8041256e2fe40d3853106da1e243f5857f097635fa020c0190d0617bc00e8a8700321a0c36a85ef002617a410c801d006e13fc60c869f002200fc8418040803300ac00e80370c120062020c19317a221a2015c083006e015c00e803f00821b5c85c864d00b2025c3068407008600ac0084043801a010c02d4041802600fc36b80590d0602a403d8065008100de01b801321ca0d540db4041812a000201bc6c300261a2c87286d506ba01dc01f85672106034404940138026014c356805d008200dc36a8df5039a0a145df405d8026014c31780370daa1b5c0df8009003a00fc35686c31276088c48d8b2b0ace47ac57e84191a36184432d8287085e2f5402e85ef01350176356801101de0b2a029c013007e02f402b40378d16027c02b401380261a2c341807100ad004e0098057016204bc19b8009003a00fc356807916561b5c36a835900e2022c2f7803706b21ab45438567186601741998287085e2b5c070805300e5017619b8325019a0a4c0568a44802702e4009872900ba0732009c03f017201ec032808300123bac0008013007e01d205cc0b900f50336361842b13c20a4a05cc0a7003a17bc543803f03b600443538009001a137c13780b7019a0f0454880b9158d03363538a9915ce02e633186150a622ce416940b79eee1a7c7c540b38dd62a5a03ac6150d52204c3ed8074811705e43a181130115025604a88c68163002419b9046813b0864008860b17aa3b5c0d4810a81174294014405780ae21f41444057803a376c00cc01d012e0c0400c8002803b015c2f281ed21d200fc35685e301160074595809a803b1b0c2ee801d089e10c200ec6ed0ace380c00e408b8bca178c82f82a70116177404a82190d86015c15980f700221f2c184810a811700fc03b905f054e43a484182b280af027420485e30bca417c0f690e9007e1ab415380f301be11440458b2b00ae13c4215808681170a9c6fc403f807e00440718083033a016c236808b016612ec35680b900f602bc00080cd007202dc82e906702d629441d280b101ba2e7491240b7815e0674045800100f602dc0128597014a) (q (ReplayFast.packedGroup 6 0x27a45488bd30102022c2a3805b184e2bec0318e6480030044279800f00d6000461380a500ba002c037805518da434401383271a6e03fa000c01109e62b9c25d802b0076280c61c804d0102074c03181db000100ee04580bf0a8e02d40318a0b1a2e00ea015c02b1efa074c5058c390102022c02dce6d10e23fba015c00f1baa00ac8408e6d07aa02047f7808b140501167be8e4705ee0242007c025001e00bc022800f002225b400a8d5124da3c9c07682370b1a016c21389fc80cb2b5c09a405b81de01d2022c3d307aa00cc06d8142801f003c008804500ca076c02d910321ce024482a8063018e007c93b89fc80b700bc008804500ca016c09b849907a604d202dc00f03b609f2022c025001e13cc008400f805e0254008807f007e003c55683d5106e0114730400f8022016c044811705c6025403f80b9001e066c7ef80af01d1003e008805b024200fc0078b6b2382242205cc01100b6022408b82e300fe0e3400180af844e0642044c01100b6048403f80890022016c09080951e0e00fc03f883707aa014204ac01100b6048403f803f012a022471280af007e004402d8095024201fc044805180a2005204ac20d022e0d04047c1ab151d00460128011002a00bc07c80b9012a03dc8f1808f17ca3f8a008c02f004a005404a80f723c6023c7f3802300222962054c2bb06c9025604a80cf008e03847f64095815203e404a8e6281533f9c0548e6a819f02e40568e6a819b0be417982bb2265032e06680cb012a02e473840cd9ce640040559004819739d40569002805b00c401680210bf209a430740c58cca006205fc5430019012e17585bb009502f600a8b5b1f61000659080008177075400040b798ce000204bc75100010236421800081070ae4000407f89de000203cc69d000101ae343800080cb13b4000405b89d60002026cc430a8a30e2013c07900ee113c013402980020afc0188687047a0be48ea91c88037004c4e44015814e00040128029002a02fc07185530036076c7bc40298002006c7bc81af002a39a469b923f027a1634786811102aa3fd401484eb03b500a600086871b960afc014801b1ef2009400a84f30b0e162403c80d10e82037c2dd8ad68037009400a8e6902ae054438e8ff51e1a08dc0828135248a1d0469b88dd01a2036c0ac85fb20fd005600a8f7900363fd40a681531e7a23f4786401b8002006c00a84ed009a034c0908f0c809b023447e8d3701c9006e00a90e720aa0244786801f018e04f406940158002372c00d8ec3005613bc00a402b80023b0c5ef926720c606c42f38842803700044cf85551d863c3479e81491fea13bc0ed401580023fd435080151e1a432c79e814d029e39a44cf8f78802b054c0aa81491ef239a42aa8f3c801300ac00d800100de002c02d849b13920054031800903b616dc032804c80b7000427584ed03b616dc031805b00d604dc03f874113ca02d203fc00109761a7c05b8b2101623dd202dc00109da018c27585b703b612ec4e48015009b178c00080b700b62612015c0010bd200aa00aca09002900ae041802b00de013403f80a68107000427581db0b6e297410c869f1ec101fe08c807f001a074c54f407f9392006c032808102be1c8c3c48371153d0196032899b010626a2032c093014630fa031d1e321ce01aa02dc0811641014e0028013153e014c00681d1005e14fc0008013159e014c00680a70992076c57985ef011626ac05b4005800a014e00084eb0a7e013612c80ca800b00042f18001001a006c00280830a7e2edc0268a99011609bc0ed80b6809b0004006801b000a020c2a386790bd214c4363853f0d4a074404b87591a621f9c3f487e506760d0c19f87d50f8e40d445d804d0c362b9c5428069025e40fa026c53f00f6018c026800b00e601dc308860d1bb20c8c32d864d0e7e297a026c67904ee02f402684b4800b00042f4800d0a621b1c29f86a515222b1c0e880690cc628740978a7d121a035419f87830f021854189903500f60014067805b230900de5f481b300fd00665598019006e014c55b8a8f0ef62992029c013158100de000819d158200645328ab3006e198c4dc802f15762c9c0738a1b02b629ea01bc053000100664dc800101762adc54785e9014e072401b8ab9000206745608001151e00642f780a7039217a44578ab30d4a153c0348a1b00ca031453d80d50c2a483448d80730df900de00080bb156e17bc0ce8ab3151e00dc062820d09622552062c001033a2b0454780a714f6024c04080c382be1c840f44037800217a455c800101762adc2f48ab3018a033401b8583025e4ad410c80c2806f000401b869f1ef900de00085ef05761acc2f4868717d2162407e812f256a086401b40cd81ae00043438939019733740f040c5800217bc15d86b30bd21a1c2f1813902b64ad410c8037018603140d9800117d22e7c0ce807f00e61a8a062c1211eca3bb47b180930335030e000869f0b0e3d8201bc001006e1a7c7d040bb951e074455983710f121fac053801302e62b0200cc0011566029c4dc85270bde024c04088e70bc62aec5db808b003101a68d88f24802f01a47098016815f011c78480a91e1902268f1809120aa3c2478680cb004600441e88f0a80db3e6472880a91f39016e33b86791591014e2f48ab880a338940568f0a8097030c5af4045a1de) (ReplayFast.packedGroup 6 0x1adc106819e8013014c009848f1581001601280108007014c012802f014e0204001800514362aec0048e1c800b000c01280a7010200bc00780850136005c5128595003216c435b8005033d006605387f90f7e123a00bc5b900131d240984003804a00240538081005e00640018053014e2aec042809b001e16b440c807b002e0b8c54281c90185006602980250012029c040800f003e008419d833f0032014c053800f010a026c40c807b0de625540cf402180020664007401f800219dc007801f067e1a1200fc0530a4e04bc09d40118102029a007c013153e00bc54c8001004a014c00a89b5151e029c96e808101363a1a005c9c91ee226d2002c053000e191a001c0050a660062000c009014e170c51a8003004a0004007801d0432024c01e801102aa055c04f80ab1df63e947b1800b05d500460018a350002009400e8093007a170c0078219006e4b0c0184001804a000c51a80150b86000400e80370352086472b80111f5a003e10082bb001d004605680bc8003000c51a8015003a00dc10c802b0002020472b8011142a082c5414011806e007410c80150102395c2e182bb001e00cc01e4001946a00dc00180150b8600d415d800f002200cc000803b0b920cec0108e5a801f1abc00780c11bd60f42008c07d006a000c00e8a35006e1abc00780150052188c3128677005a009c00f8011004617240588f371f9e052c0a3804900823c12011c2191f5a3f4c0118bf91e3a052c88e836d05460f0a016c067146a000c00e8219002a00a431186250b861b1c19d86cb005a3eb480c8bf9068a0a648de8f1d1fa6376430881b5190500b619d80150b86022c056821f004300b46ec802117ce184464186c30cb20b4400389b0806b26cc015c003003a086451a80150b861b1c1858201006a0cfc5fc802b1f5900ee0008e750b92007c72d40358b86080401b9143004f00540654003946a170c012803b0c4a188c30d8029146a009c0018037014e009400a8677007e02040218e7f0b92396c00f80351ce9010e548833f1522028c0f48781206a43042a080d700190106005804a807f28d401386250c46186c0148003137500d619f8a90800700dc0538025002a170c0458093007600cc033808100fa4b0c7e98035006e09d400a81eb1fb60284001403586161b1c6389003067e26d2013ca35006e029c01285a904ea0054014861b0b8600d40458093007600cc040802701ba08f47e981eb1fb6098c4d940278b8618943118029146a029c01a80250116005401b803b0066019c040807d012609d430d92c305623f4c02c81eb11b63f6c001c01d0006009c3768fad032e04b478e403b87aa1b844ae4037804a4b7201ac035003a2b1a01aca35006a325c53e4035946a00d4308826314f900d632d8659014e009400a8407006a29f4669812f02c201c40ad853f09aa1edc5594035803a0e4c042862d002e2dea019c08b012639fa018ce4f0b92394a015c08b152100a61628008804f018467a400181760002011c0b7000100860808000803f0b74000401596b60002008c2df0001003e03580088017017c78f801d000200bc03c849500be14fc005805d00ee01cc0bb400b8026076c01b808280130bfc0004007801e00fc0538009003a001c00c89c90d4a14cc0e4800a800f09d400e8219004a029c004800702420204008820b1572072404d911706e1004696e8e20801f029c00480070242031450081db003a09bc66b827504323bb41b88069256e1e0c059872d0329002e1b8878323622702004c0a7151e001c0908001136a0024012808101362d6c0954009801a2a4404c8013153d001e047802f05c6064400e90f90aae16540c48aee800700045ad80868003004c008800100fe00bc0058007026a000c0038001002201fc017800b003a182c0284003801e000404b80030321001e000801100fe00bc005827107aa0f4c37080090212001a001c01f0002003c008807f005e002c00e8097000646344ee80650279000e0078001003e004403f802f001609c400e809700d60abc171800305d208f409c80408007000400a801100fe00bc0058271000603b41ea86e1000d000e00780030002004403f802f0016007404b804713c2013a00fc119001e0004008807f005e002c00e80970012007c17182af026a4b6c4f0823d0309007e00f800f172e09ec8564009801e0004008807f005e002c138806b07aa002409c401f803a0864000801100fe00bc0058ed7035201b4023809c800f003c035801f000e036c6388020800300bc0004021823a0bca00fc175001d002615d800f01ba31c40464001804a003c005801109e601ac0048001003e00c401a82bd07a62cb409a849100a9000600580010b5a03741ea8135055e010a00fc01109e6002400a800f001601ac11e802105f2023415d8c71003e0f540764021801e08f40108175002213cc004800b000216b40358d37004600cc087816d00520f4c66980430269008e69b813d248a036c0ac83d5026a28f40774021802213cc005802307a60ecc09a401f802200042d6860b001e002c03580cd04f9002e007806b0122415406480c70042007c11e813d165a02a417940098caa1aec13880f700ad000600e8025014e2b9c0008c4317b600340e9801109e62724040800b005602fc004400b802215040b18044800300442798ae70002))) (q (ReplayFast.packedGroup 2 0x340e981db032200e2002c01b00070014001801d005e2b9a002c015004a014c004800d000a000c00e80a7010243e4090812a8013014c001801d1572004c5768ac7000214bc053400580a6000c00e8ab9014e130c563400380a6003c009802f004a000c5608af3010a165400280a7013600243de87f70b62) (q (ReplayFast.packedGroup 1 0x3c00286c7002a000c00589b3005e270c33b8001236e36ac0e1885503c21e2c486800c800f029c02980030012001c0ad89ae8013014c0018015001e) (ReplayFast.packedGroup 0 0xa6000c00080251372026c0534001800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39921 : (runProg 6 (evenMask 217) (s39921,get4 s39921 0) p39921).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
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
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h14 h26 h28 h30 h64 h76 h78 h84 h90 h96 h102 h104 h107 h119 h120 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u116 := (R (R u120 (R (R (R Z2925 u104 104) u118 118) u119 119) 120) u128 128)
  have u88 := (R (R u120 (R (R (R Z2928 u104 104) u118 118) u119 119) 120) u128 128)
  have u24 := (R u88 Z1182 88)
  have u52 := (R u116 Z2666 116)
  have good : Claims4 f s39921 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3787,(R Z7777 u104 104),(R u1 Z3 1)⟩,⟨(R u65 Z856 65),(R (R Z5158 u84 84) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u116 Z1860 116),Z5683,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2738,(R Z6652 u119 119),Z2738,Z2738⟩⟩,⟨⟨Z161,(R (R Z4154 u84 84) u107 107),Z161,Z161⟩,⟨(R (R Z1102 u24 24) u30 30),(R (R Z5333 u26 26) u90 90),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R Z2131 u107 107),Z5972,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z3034 57),Z6870,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4614 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5422 u107 107),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨Z2304,Z6180,Z2304,Z2304⟩,⟨Z3372,Z7100,Z3372,Z3372⟩⟩,⟨⟨(R u14 Z653 14),(R Z4845 u76 76),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u65 Z1692 65),Z5550,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2480 u64 64),(R Z6382 u104 104),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3614,Z7461,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3835,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5201 u26 26) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1911,(R Z5759 u107 107),Z1911,Z1911⟩,⟨Z2840,Z6734,Z2840,Z2840⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4277 u26 26) u90 90) u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1149 7),(R (R Z5353 u26 26) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2188,Z6029,Z2188,Z2188⟩,⟨(R Z3120 u128 128),Z6897,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),Z4666,(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨Z1479,(R Z5445 u107 107),Z1479,Z1479⟩,⟨Z2345,(R Z6230 u119 119),Z2345,Z2345⟩,⟨Z3434,(R Z7157 u119 119),Z3434,Z3434⟩⟩,⟨⟨(R u7 Z716 7),(R Z4882 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u102 Z1739 102),Z5583,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u121 Z2542 121),Z6440,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3654,(R Z7528 u28 28),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3876,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z968 u84 84),(R Z5242 u96 96),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1990 7),(R Z5803 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2948 57),Z6772,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4307 u26 26) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1279 121),(R (R Z5381 u26 26) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2245,Z6074,Z2245,Z2245⟩,⟨(R u126 Z3206 126),(R Z6949 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R (R Z4784 u26 26) u76 76) u90 90),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1560,Z5482,Z1560,Z1560⟩,⟨Z2401,(R Z6292 u119 119),Z2401,Z2401⟩,⟨Z3501,(R Z7254 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z754,(R (R (R Z5082 u26 26) u84 84) u90 90),Z754,Z754⟩,⟨Z1773,(R (R Z5618 u96 96) u107 107),Z1773,Z1773⟩,⟨(R Z2611 u118 118),(R Z6542 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3715,(R Z7591 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3978 u76 76) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1056,(R (R (R Z5314 u26 26) u90 90) u96 96),Z1056,Z1056⟩,⟨(R (R Z2056 u38 38) u56 56),Z5846,(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6839 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z334,(R (R Z4434 u96 96) u107 107),Z334,Z334⟩,⟨Z1374,(R (R Z5399 u26 26) u90 90),Z1374,Z1374⟩,⟨Z2261,(R Z6132 u28 28),Z2261,Z2261⟩,⟨Z3319,Z7054,Z3319,Z3319⟩⟩,⟨⟨Z599,(R Z4805 u76 76),Z599,Z599⟩,⟨(R Z1601 u96 96),(R (R Z5512 u96 96) u107 107),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2441,(R Z6330 u104 104),Z2441,Z2441⟩,⟨Z3559,(R Z7401 u28 28),Z3559,Z3559⟩⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u96 96),(R Z5114 u84 84),(R (R (R Z810 u76 76) u78 78) u96 96),(R (R (R Z810 u76 76) u78 78) u96 96)⟩,⟨Z1823,(R Z5663 u107 107),Z1823,Z1823⟩,⟨(R u116 Z2695 116),(R Z6584 u104 104),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3756,(R (R Z7736 u28 28) u104 104),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3803,(R Z7795 u119 119),(R u1 Z7 1)⟩,⟨Z876,(R Z5171 u84 84),Z876,Z876⟩,⟨Z1885,Z5688,Z1885,Z1885⟩,⟨Z2745,(R Z6680 u104 104),Z2745,Z2745⟩⟩,⟨⟨Z166,(R Z4182 u84 84),Z166,Z166⟩,⟨Z1108,(R (R Z5338 u26 26) u90 90),Z1108,Z1108⟩,⟨Z2157,(R Z5990 u28 28),Z2157,Z2157⟩,⟨(R u121 Z3055 121),Z6884,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4630,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),Z5427,(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96)⟩,⟨Z2316,(R Z6194 u28 28),Z2316,Z2316⟩,⟨Z3382,(R Z7129 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u14 Z663 14),(R Z4861 u76 76),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u65 Z1700 65),(R Z5558 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2493,Z6404,Z2493,Z2493⟩,⟨Z3618,(R Z7469 u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3858,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z928,(R (R Z5206 u26 26) u90 90),Z928,Z928⟩,⟨(R u102 Z1959 102),Z5769,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2849 u56 56),Z6741,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u102 Z286 102),(R (R Z4286 u26 26) u90 90),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u71 Z1167 71),(R (R Z5357 u26 26) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2200,Z6036,Z2200,Z2200⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6918,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z493,Z4686,Z493,Z493⟩,⟨Z1487,Z5452,Z1487,Z1487⟩,⟨(R u62 Z2351 62),Z6244,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3446,Z7189,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z723 7),(R Z4888 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1746,(R Z5591 u96 96),Z1746,Z1746⟩,⟨(R u121 Z2551 121),(R Z6454 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3665,Z7542,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3880,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z994 u28 28) u52 52),Z5251,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u7 Z1996 7),(R Z5816 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2953 121),Z6786,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4311 u26 26) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1353,(R (R (R Z5385 u26 26) u90 90) u107 107),Z1353,Z1353⟩,⟨Z2249,(R Z6084 u104 104),Z2249,Z2249⟩,⟨Z3229,(R (R Z6996 u28 28) u104 104),Z3229,Z3229⟩⟩,⟨⟨Z550,(R (R (R Z4789 u26 26) u76 76) u90 90),Z550,Z550⟩,⟨Z1574,Z5488,Z1574,Z1574⟩,⟨Z2409,Z6299,Z2409,Z2409⟩,⟨Z3509,Z7293,Z3509,Z3509⟩⟩,⟨⟨(R u14 Z770 14),(R (R (R Z5087 u26 26) u84 84) u90 90),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨Z1790,(R (R Z5624 u96 96) u107 107),Z1790,Z1790⟩,⟨Z2632,(R (R Z6550 u28 28) u104 104),Z2632,Z2632⟩,⟨Z3721,(R (R Z7596 u28 28) u119 119),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3998 u76 76) u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1067,(R (R Z5319 u26 26) u90 90),Z1067,Z1067⟩,⟨(R u57 Z2091 57),Z5871,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6843 u28 28) u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4481,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1381,(R (R Z5404 u26 26) u90 90),Z1381,Z1381⟩,⟨Z2279,Z6148,Z2279,Z2279⟩,⟨Z3326,Z7064,Z3326,Z3326⟩⟩,⟨⟨Z612,(R Z4818 u76 76),Z612,Z612⟩,⟨Z1605,(R Z5516 u96 96),Z1605,Z1605⟩,⟨(R Z2450 u107 107),Z6336,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3577,(R Z7413 u28 28),Z3577,Z3577⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z5121 u84 84) u96 96),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1831,Z5670,Z1831,Z1831⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6602,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3760,(R Z7748 u28 28),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3818,(R Z7809 u104 104),(R u1 Z14 1)⟩,⟨Z887,(R Z5192 u84 84),Z887,Z887⟩,⟨(R Z1895 u38 38),Z5694,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R (R Z2769 u118 118) u119 119),Z6713,(R (R Z2769 u118 118) u119 119),(R (R Z2769 u118 118) u119 119)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4255 u26 26) u90 90),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1119,(R (R (R (R Z5343 u26 26) u90 90) u96 96) u107 107),Z1119,Z1119⟩,⟨Z2164,Z6002,Z2164,Z2164⟩,⟨Z3071,Z6888,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z428 65),Z4636,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1469 u30 30),(R (R Z5434 u96 96) u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2321,Z6202,Z2321,Z2321⟩,⟨Z3388,(R Z7134 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),(R (R Z4868 u76 76) u107 107),(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨Z1706,Z5565,Z1706,Z1706⟩,⟨(R (R Z2506 u104 104) u128 128),Z6416,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3633,Z7483,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3862,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z941,Z5215,Z941,Z941⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z5788,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R u57 Z2939 57),Z6745,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4291 u26 26) u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u120 (R u88 Z1224 88) 120),(R (R Z5362 u26 26) u90 90),(R u120 (R u88 Z1224 88) 120),(R u120 (R u88 Z1224 88) 120)⟩,⟨Z2208,Z6044,Z2208,Z2208⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6928,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z515,Z4719,Z515,Z515⟩,⟨Z1497,Z5471,Z1497,Z1497⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6260,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3456,(R Z7205 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5064 u84 84) u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u102 Z1755 102),(R Z5596 u96 96),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R Z2581 u52 52),Z6468,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3690,(R Z7557 u104 104),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3884,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1030,(R Z5268 u107 107),Z1030,Z1030⟩,⟨(R u71 Z2021 71),Z5822,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2957 121),(R Z6796 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4387 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1360,(R (R Z5390 u26 26) u90 90),Z1360,Z1360⟩,⟨Z2253,Z6104,Z2253,Z2253⟩,⟨(R Z3234 u64 64),Z7018,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z557,(R (R (R Z4793 u26 26) u76 76) u90 90),Z557,Z557⟩,⟨Z1590,Z5494,Z1590,Z1590⟩,⟨Z2423,(R Z6312 u28 28),Z2423,Z2423⟩,⟨Z3519,Z7303,Z3519,Z3519⟩⟩,⟨⟨(R u14 Z774 14),(R (R Z5093 u84 84) u107 107),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨Z1814,(R Z5631 u96 96),Z1814,Z1814⟩,⟨(R u116 Z2642 116),(R Z6558 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3729,(R Z7613 u104 104),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4022 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1074,(R (R Z5323 u26 26) u90 90),Z1074,Z1074⟩,⟨(R u57 Z2099 57),Z5939,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3020 57),Z6849,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4497,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1387,(R (R Z5410 u26 26) u90 90),Z1387,Z1387⟩,⟨(R Z2289 u107 107),(R Z6152 u104 104),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3339,Z7075,Z3339,Z3339⟩⟩,⟨⟨Z638,(R (R Z4834 u76 76) u96 96),Z638,Z638⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R Z5523 u107 107),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2454,Z6356,Z2454,Z2454⟩,⟨Z3593,Z7427,Z3593,Z3593⟩⟩,⟨⟨(R u65 Z840 65),(R Z5131 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1846,(R Z5674 u107 107),Z1846,Z1846⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6620,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3775,(R (R Z7753 u28 28) u119 119),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3824,Z7827,(R u1 Z18 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5196 u26 26) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u102 Z1900 102),(R Z5754 u107 107),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u62 Z2790 62),Z6727,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4266 u26 26) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5347 u26 26) u90 90) u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2177,Z6014,Z2177,Z2177⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6893,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z440,Z4651,Z440,Z440⟩,⟨Z1474,(R Z5438 u96 96),Z1474,Z1474⟩,⟨Z2334,Z6212,Z2334,Z2334⟩,⟨Z3425,Z7152,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4874 u76 76) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1734 u38 38),Z5576,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u57 Z2518 57),Z6424,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3645,(R Z7523 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z35,Z3868,Z35,Z35⟩,⟨Z961,(R Z5226 u107 107),Z961,Z961⟩,⟨(R u7 Z1981 7),(R Z5796 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2944 57),(R Z6759 u104 104),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4298 u26 26) u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1256 u26 26),(R (R Z5376 u26 26) u90 90),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2214,(R Z6062 u28 28),Z2214,Z2214⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6939,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z531,(R (R Z4756 u76 76) u84 84),Z531,Z531⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R Z5475 u107 107),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6272,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3491,(R Z7248 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1762,(R Z5612 u96 96),Z1762,Z1762⟩,⟨(R Z2586 u52 52),(R Z6490 u119 119),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3708,Z7574,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3939 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1047,Z5292,Z1047,Z1047⟩,⟨(R Z2052 u38 38),Z5831,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u121 Z2961 121),(R Z6808 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4407,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1365 u28 28),(R (R Z5395 u26 26) u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2257,Z6112,Z2257,Z2257⟩,⟨(R Z3260 u128 128),Z7045,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z569 u28 28),(R (R (R Z4798 u26 26) u76 76) u90 90),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1595,Z5504,Z1595,Z1595⟩,⟨Z2430,Z6320,Z2430,Z2430⟩,⟨Z3525,(R (R Z7357 u28 28) u104 104),Z3525,Z3525⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R Z5105 u84 84),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨Z1818,(R Z5637 u96 96),Z1818,Z1818⟩,⟨(R u116 Z2649 116),(R (R Z6568 u28 28) u119 119),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3738,(R Z7668 u104 104),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z153,(R (R (R Z4126 u26 26) u84 84) u90 90),Z153,Z153⟩,⟨Z1095,(R (R Z5328 u26 26) u90 90),Z1095,Z1095⟩,⟨(R u121 Z2117 121),Z5959,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3030 57),(R Z6858 u104 104),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u88 (R u71 Z368 71) 88),Z4570,(R u88 (R u71 Z368 71) 88),(R u88 (R u71 Z368 71) 88)⟩,⟨Z1391,(R (R Z5417 u26 26) u90 90),Z1391,Z1391⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6168 u119 119),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3353,(R Z7085 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4840 u76 76) u107 107),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u1 Z1672 1),Z5530,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2463,Z6372,Z2463,Z2463⟩,⟨Z3609,(R (R Z7448 u28 28) u104 104),Z3609,Z3609⟩⟩,⟨⟨(R u65 Z849 65),(R Z5150 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1853,(R Z5679 u107 107),Z1853,Z1853⟩,⟨Z2729,(R Z6634 u104 104),Z2729,Z2729⟩,⟨Z3782,(R (R (R Z7762 u28 28) u104 104) u119 119),Z3782,Z3782⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3789,Z7778,(R u1 Z4 1)⟩,⟨Z864,(R (R Z5159 u84 84) u107 107),Z864,Z864⟩,⟨(R u116 Z1864 116),Z5685,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2740,(R Z6656 u104 104),Z2740,Z2740⟩⟩,⟨⟨Z162,(R Z4162 u84 84),Z162,Z162⟩,⟨(R u88 Z1103 88),(R (R Z5334 u26 26) u90 90),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z2136,Z5976,Z2136,Z2136⟩,⟨(R u121 Z3045 121),(R Z6874 u104 104),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4619 u107 107),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z5423,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2308,Z6182,Z2308,Z2308⟩,⟨Z3375,(R Z7102 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u14 Z654 14),(R Z4847 u76 76),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u65 Z1694 65),(R Z5551 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2481,(R Z6384 u104 104),Z2481,Z2481⟩,⟨Z3615,(R Z7463 u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3837,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z917,(R (R Z5202 u26 26) u90 90),Z917,Z917⟩,⟨Z1923,(R Z5760 u107 107),Z1923,Z1923⟩,⟨Z2842,Z6735,Z2842,Z2842⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4278 u26 26) u90 90) u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u88 (R u71 Z1158 71) 88),(R (R (R Z5354 u26 26) u90 90) u107 107),(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨Z2194,Z6030,Z2194,Z2194⟩,⟨Z3124,Z6898,Z3124,Z3124⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4670,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1481,Z5446,Z1481,Z1481⟩,⟨Z2346,(R Z6232 u119 119),Z2346,Z2346⟩,⟨Z3437,(R Z7163 u104 104),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z719 7),(R Z4883 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1740,Z5586,Z1740,Z1740⟩,⟨(R u121 Z2544 121),(R Z6446 u119 119),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3656,(R (R Z7530 u28 28) u119 119),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3877,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z969,Z5248,Z969,Z969⟩,⟨(R u7 Z1992 7),(R Z5806 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2949 121),Z6775,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4308 u26 26) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1280 121),(R (R (R Z5382 u26 26) u90 90) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2246,Z6076,Z2246,Z2246⟩,⟨(R u126 Z3209 126),Z6952,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z545 u107 107),(R (R (R Z4785 u26 26) u76 76) u90 90),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1562,Z5483,Z1562,Z1562⟩,⟨Z2402,Z6294,Z2402,Z2402⟩,⟨Z3503,(R Z7267 u104 104),Z3503,Z3503⟩⟩,⟨⟨Z758,(R (R (R Z5083 u26 26) u84 84) u90 90),Z758,Z758⟩,⟨Z1779,(R (R Z5619 u96 96) u107 107),Z1779,Z1779⟩,⟨Z2613,(R Z6543 u28 28),Z2613,Z2613⟩,⟨Z3716,(R (R Z7592 u28 28) u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z87,(R (R (R Z3986 u26 26) u76 76) u90 90),Z87,Z87⟩,⟨Z1058,(R (R Z5315 u26 26) u90 90),Z1058,Z1058⟩,⟨Z2083,Z5849,Z2083,Z2083⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6840 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4448 u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1375,(R (R Z5401 u26 26) u90 90),Z1375,Z1375⟩,⟨Z2262,Z6136,Z2262,Z2262⟩,⟨Z3321,(R Z7058 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u14 Z605 14),(R Z4807 u76 76),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R Z1602 u96 96),(R Z5513 u96 96),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2443,(R Z6332 u104 104),Z2443,Z2443⟩,⟨Z3572,Z7404,Z3572,Z3572⟩⟩,⟨⟨Z811,(R (R Z5117 u84 84) u96 96),Z811,Z811⟩,⟨Z1825,Z5665,Z1825,Z1825⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6592,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3757,(R Z7741 u28 28),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3805,(R Z7798 u104 104),(R u1 Z11 1)⟩,⟨Z877,(R Z5172 u84 84),Z877,Z877⟩,⟨Z1888,Z5689,Z1888,Z1888⟩,⟨Z2764,(R (R Z6688 u104 104) u119 119),Z2764,Z2764⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4189 u26 26) u90 90),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 Z1113 88),(R (R Z5339 u26 26) u90 90),(R u88 Z1113 88),(R u88 Z1113 88)⟩,⟨Z2159,(R Z5992 u28 28),Z2159,Z2159⟩,⟨(R u121 Z3057 121),Z6885,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4632,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1447,Z5429,Z1447,Z1447⟩,⟨Z2318,(R Z6195 u28 28),Z2318,Z2318⟩,⟨Z3384,(R Z7130 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u14 Z665 14),(R Z4862 u76 76),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨(R u65 Z1701 65),Z5559,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z6410 u28 28),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3619,Z7470,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3859,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z935,(R (R Z5207 u26 26) u90 90),Z935,Z935⟩,⟨(R u102 Z1968 102),Z5772,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z2850 u56 56),Z6742,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u102 Z289 102),(R (R Z4287 u26 26) u90 90),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u71 Z1169 71),(R (R Z5358 u26 26) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2202,Z6038,Z2202,Z2202⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6922 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z503,Z4691,Z503,Z503⟩,⟨Z1490,(R Z5464 u107 107),Z1490,Z1490⟩,⟨(R u62 Z2354 62),Z6248,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3451,(R Z7192 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u7 Z725 7),(R Z4897 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u102 Z1749 102),(R Z5592 u96 96),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2556,(R Z6456 u28 28),Z2556,Z2556⟩,⟨Z3668,(R Z7547 u104 104),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z995 u24 24) u28 28) u52 52),Z5252,(R (R (R Z995 u24 24) u28 28) u52 52),(R (R (R Z995 u24 24) u28 28) u52 52)⟩,⟨(R u7 Z1997 7),Z5817,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2954 121),(R Z6788 u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4319 u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1355,(R (R (R Z5386 u26 26) u90 90) u107 107),Z1355,Z1355⟩,⟨Z2250,Z6090,Z2250,Z2250⟩,⟨Z3231,(R Z6997 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z551,(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107),Z551,Z551⟩,⟨Z1577,Z5489,Z1577,Z1577⟩,⟨Z2411,Z6300,Z2411,Z2411⟩,⟨Z3512,(R Z7297 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u14 Z771 14),(R Z5088 u84 84),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1791,(R Z5626 u96 96),Z1791,Z1791⟩,⟨(R Z2634 u52 52),(R (R Z6552 u28 28) u104 104),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3722,Z7605,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4002 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1070,(R (R Z5320 u26 26) u90 90),Z1070,Z1070⟩,⟨(R u57 Z2093 57),Z5906,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6844 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4483,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1384,(R (R Z5406 u26 26) u90 90),Z1384,Z1384⟩,⟨Z2280,(R Z6149 u104 104),Z2280,Z2280⟩,⟨Z3328,Z7065,Z3328,Z3328⟩⟩,⟨⟨Z615,(R Z4821 u76 76),Z615,Z615⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R Z5517 u96 96),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2451,Z6338,Z2451,Z2451⟩,⟨Z3579,Z7416,Z3579,Z3579⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5125 u84 84) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1833,Z5671,Z1833,Z1833⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6604,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3762,(R (R Z7749 u28 28) u104 104),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3820,Z7812,(R u1 Z15 1)⟩,⟨Z897,(R (R Z5193 u26 26) u90 90),Z897,Z897⟩,⟨Z1897,Z5696,Z1897,Z1897⟩,⟨(R Z2771 u119 119),Z6715,(R Z2771 u119 119),(R Z2771 u119 119)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4259 u26 26) u90 90),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1127 u118 118),(R (R (R Z5344 u26 26) u90 90) u96 96),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2166,Z6004,Z2166,Z2166⟩,⟨(R (R Z3092 u52 52) u64 64),Z6889,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4646,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1470 u30 30),(R Z5435 u96 96),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2325,Z6204,Z2325,Z2325⟩,⟨Z3390,(R (R Z7136 u28 28) u119 119),Z3390,Z3390⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R (R Z4869 u76 76) u107 107),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1712,Z5568,Z1712,Z1712⟩,⟨Z2507,Z6418,Z2507,Z2507⟩,⟨Z3635,(R Z7491 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3863,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z942,Z5216,Z942,Z942⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z5790 u107 107),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u57 Z2940 57),(R Z6747 u119 119),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4294 u26 26) u90 90),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R u88 (R Z1229 u84 84) 88) u96 96),(R (R (R Z5373 u26 26) u90 90) u107 107),(R (R u88 (R Z1229 u84 84) 88) u96 96),(R (R u88 (R Z1229 u84 84) 88) u96 96)⟩,⟨Z2209,Z6048,Z2209,Z2209⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6929,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z517,(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),Z517,Z517⟩,⟨Z1498,Z5472,Z1498,Z1498⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6264,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3458,Z7211,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5074 u26 26) u84 84) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u102 Z1756 102),(R Z5597 u96 96),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R Z2582 u52 52),Z6472,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3691,(R Z7558 u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3885,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1032,Z5269,Z1032,Z1032⟩,⟨(R (R Z2024 u104 104) u119 119),Z5823,(R (R Z2024 u104 104) u119 119),(R (R Z2024 u104 104) u119 119)⟩,⟨(R u121 Z2958 121),Z6799,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4392,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1361,(R (R Z5391 u26 26) u90 90),Z1361,Z1361⟩,⟨Z2254,Z6108,Z2254,Z2254⟩,⟨Z3256,(R Z7027 u104 104),Z3256,Z3256⟩⟩,⟨⟨Z559,(R (R (R Z4794 u26 26) u76 76) u90 90),Z559,Z559⟩,⟨Z1591,Z5495,Z1591,Z1591⟩,⟨Z2425,Z6314,Z2425,Z2425⟩,⟨Z3521,(R Z7310 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z777,(R Z5094 u84 84),Z777,Z777⟩,⟨(R Z1815 u107 107),(R Z5632 u96 96),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u116 Z2643 116),(R Z6559 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3733,Z7614,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4026 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1075,(R (R Z5325 u26 26) u90 90),Z1075,Z1075⟩,⟨(R u57 Z2100 57),(R Z5950 u119 119),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3021 57),(R Z6851 u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),Z4498,(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨Z1388,(R (R Z5411 u26 26) u90 90),Z1388,Z1388⟩,⟨(R (R Z2290 u76 76) u107 107),Z6154,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3341,(R Z7077 u104 104),Z3341,Z3341⟩⟩,⟨⟨Z641,(R (R Z4836 u76 76) u96 96),Z641,Z641⟩,⟨Z1659,Z5524,Z1659,Z1659⟩,⟨Z2458,(R Z6362 u28 28),Z2458,Z2458⟩,⟨Z3594,(R Z7444 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u65 Z843 65),(R Z5136 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u116 Z1847 116),(R Z5675 u107 107),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2719,(R Z6626 u119 119),Z2719,Z2719⟩,⟨Z3776,(R (R Z7754 u28 28) u104 104),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3825,(R Z7829 u119 119),(R u65 Z19 65)⟩,⟨(R Z913 u84 84),(R (R Z5198 u26 26) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u102 Z1902 102),(R Z5755 u107 107),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2836,Z6731,Z2836,Z2836⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4268 u26 26) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z5348 u26 26) u90 90) u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2183,Z6016,Z2183,Z2183⟩,⟨(R u116 Z3105 116),Z6894,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u14 Z453 14),Z4654,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1475,(R Z5439 u96 96),Z1475,Z1475⟩,⟨Z2336,(R Z6214 u104 104),Z2336,Z2336⟩,⟨Z3427,(R Z7153 u104 104),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4875 u76 76) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1735 u38 38),Z5577,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u121 Z2535 121),Z6428,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3647,(R Z7524 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3873,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z964 u84 84),Z5234,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1984 7),(R Z5798 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2945 57),Z6760,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4299 u26 26) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1274 121),(R (R Z5377 u26 26) u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2242,Z6068,Z2242,Z2242⟩,⟨(R u126 Z3198 126),(R Z6941 u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4761 u76 76) u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1553,(R Z5476 u107 107),Z1553,Z1553⟩,⟨(R u126 Z2386 126),(R Z6276 u104 104),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3495,(R Z7250 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1765,(R Z5613 u96 96),Z1765,Z1765⟩,⟨(R u116 Z2589 116),(R Z6492 u119 119),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3710,(R Z7588 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3951,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1049,Z5298,Z1049,Z1049⟩,⟨(R (R Z2053 u38 38) u56 56),Z5834,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u121 Z2962 121),Z6814,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4408,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1369,(R (R Z5396 u26 26) u90 90),Z1369,Z1369⟩,⟨Z2258,Z6116,Z2258,Z2258⟩,⟨(R (R Z3261 u119 119) u128 128),Z7046,(R (R Z3261 u119 119) u128 128),(R (R Z3261 u119 119) u128 128)⟩⟩,⟨⟨(R Z570 u28 28),(R Z4801 u76 76),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1597,Z5505,Z1597,Z1597⟩,⟨Z2431,Z6322,Z2431,Z2431⟩,⟨Z3528,Z7370,Z3528,Z3528⟩⟩,⟨⟨(R (R (R Z807 u76 76) u78 78) u96 96),(R Z5107 u84 84),(R (R (R Z807 u76 76) u78 78) u96 96),(R (R (R Z807 u76 76) u78 78) u96 96)⟩,⟨Z1819,(R Z5642 u96 96),Z1819,Z1819⟩,⟨(R Z2665 u119 119),Z6572,(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3739,Z7669,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z158,(R (R (R Z4127 u26 26) u84 84) u90 90),Z158,Z158⟩,⟨(R (R Z1097 u24 24) u30 30),(R (R Z5330 u26 26) u90 90),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R u121 Z2119 121),Z5960,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3031 57),Z6859,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z387,(R Z4594 u107 107),Z387,Z387⟩,⟨Z1392,(R Z5418 u96 96),Z1392,Z1392⟩,⟨(R Z2294 u76 76),Z6172,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3355,Z7088,Z3355,Z3355⟩⟩,⟨⟨(R Z649 u78 78),(R Z4841 u76 76),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u1 Z1674 1),(R Z5542 u107 107),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2472,Z6374,Z2472,Z2472⟩,⟨Z3610,(R Z7449 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z851 65),(R Z5155 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u116 Z1854 116),Z5680,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2731,(R Z6636 u104 104),Z2731,Z2731⟩,⟨Z3783,(R Z7763 u28 28),Z3783,Z3783⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3792,(R Z7787 u104 104),(R u1 Z5 1)⟩,⟨Z865,(R (R Z5163 u84 84) u107 107),Z865,Z865⟩,⟨(R Z1866 u104 104),Z5686,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2741,Z6664,Z2741,Z2741⟩⟩,⟨⟨Z163,(R Z4172 u84 84),Z163,Z163⟩,⟨(R u88 Z1104 88),(R (R Z5335 u26 26) u90 90),(R u88 Z1104 88),(R u88 Z1104 88)⟩,⟨Z2147,Z5980,Z2147,Z2147⟩,⟨(R u121 Z3046 121),Z6878,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4624,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5424,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2310,Z6184,Z2310,Z2310⟩,⟨Z3378,Z7103,Z3378,Z3378⟩⟩,⟨⟨(R u14 Z656 14),(R Z4848 u76 76),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R u65 Z1695 65),(R Z5553 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2484,Z6392,Z2484,Z2484⟩,⟨Z3616,Z7464,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3839,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z924,(R (R Z5203 u26 26) u90 90),Z924,Z924⟩,⟨(R u102 Z1955 102),Z5761,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2843,(R Z6738 u28 28),Z2843,Z2843⟩⟩,⟨⟨Z247,(R (R (R Z4279 u26 26) u90 90) u107 107),Z247,Z247⟩,⟨(R u88 (R u71 Z1161 71) 88),(R (R Z5355 u26 26) u90 90),(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨Z2196,Z6031,Z2196,Z2196⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6900 u119 119),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4671,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1484,Z5447,Z1484,Z1484⟩,⟨Z2347,Z6236,Z2347,Z2347⟩,⟨Z3439,(R Z7164 u104 104),Z3439,Z3439⟩⟩,⟨⟨(R u7 Z720 7),(R Z4885 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u102 Z1743 102),(R (R Z5589 u96 96) u107 107),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u121 Z2548 121),(R Z6447 u119 119),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3661,Z7539,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3878,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z973,(R Z5249 u107 107),Z973,Z973⟩,⟨(R u7 Z1993 7),(R Z5810 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2951 121),Z6780,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4309 u26 26) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1341,(R (R (R Z5383 u26 26) u90 90) u107 107),Z1341,Z1341⟩,⟨Z2247,Z6080,Z2247,Z2247⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),(R Z6961 u28 28),(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨Z547,(R (R (R (R Z4786 u26 26) u76 76) u90 90) u96 96),Z547,Z547⟩,⟨Z1563,Z5486,Z1563,Z1563⟩,⟨Z2404,Z6296,Z2404,Z2404⟩,⟨Z3505,Z7274,Z3505,Z3505⟩⟩,⟨⟨(R u14 Z761 14),(R (R (R Z5084 u26 26) u84 84) u90 90),(R u14 Z761 14),(R u14 Z761 14)⟩,⟨Z1787,(R (R Z5621 u96 96) u107 107),Z1787,Z1787⟩,⟨Z2625,(R Z6544 u28 28),Z2625,Z2625⟩,⟨Z3718,(R Z7593 u28 28),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z3988 u26 26) u76 76) u90 90),Z88,Z88⟩,⟨Z1060,(R (R Z5317 u26 26) u90 90),Z1060,Z1060⟩,⟨(R u57 Z2086 57),Z5859,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6841 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4450 u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1376,(R (R Z5402 u26 26) u90 90),Z1376,Z1376⟩,⟨Z2264,Z6138,Z2264,Z2264⟩,⟨Z3322,Z7061,Z3322,Z3322⟩⟩,⟨⟨(R u14 Z606 14),(R Z4811 u76 76),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨(R Z1603 u96 96),(R Z5514 u96 96),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R Z2448 u107 107),Z6334,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3574,Z7407,Z3574,Z3574⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5119 u84 84) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1827,Z5666,Z1827,Z1827⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6598 u119 119),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3758,(R (R Z7743 u28 28) u104 104),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3806,Z7799,(R u1 Z12 1)⟩,⟨Z883,(R Z5176 u84 84),Z883,Z883⟩,⟨(R Z1893 u38 38),Z5691,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2766 u118 118) u119 119),(R Z6700 u119 119),(R (R Z2766 u118 118) u119 119),(R (R Z2766 u118 118) u119 119)⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z4191 u26 26) u90 90),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u88 Z1114 88),(R (R (R Z5340 u26 26) u90 90) u96 96),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨Z2160,Z5996,Z2160,Z2160⟩,⟨(R u121 Z3059 121),Z6886,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4633,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1459,Z5430,Z1459,Z1459⟩,⟨Z2319,(R Z6196 u28 28),Z2319,Z2319⟩,⟨Z3385,(R (R Z7132 u28 28) u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u14 Z667 14),(R Z4864 u76 76),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R u65 Z1703 65),Z5561,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2503 u128 128),(R Z6412 u28 28),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3620,Z7471,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3860,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z938,Z5212,Z938,Z938⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z5774,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨Z2851,(R Z6743 u104 104),Z2851,Z2851⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4288 u26 26) u90 90),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u71 Z1172 71),(R (R Z5359 u26 26) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2204,Z6040,Z2204,Z2204⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6925,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z506,Z4702,Z506,Z506⟩,⟨Z1495,Z5466,Z1495,Z1495⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z6254 u28 28),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3452,Z7195,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z733 71),(R Z4900 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u102 Z1750 102),(R Z5593 u96 96),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2560,Z6460,Z2560,Z2560⟩,⟨Z3670,Z7548,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3882,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z996 u24 24) u28 28) u52 52),Z5254,(R (R (R Z996 u24 24) u28 28) u52 52),(R (R (R Z996 u24 24) u28 28) u52 52)⟩,⟨(R u71 Z2016 71),Z5819,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2955 121),Z6789,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4342,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1358,(R (R (R Z5388 u26 26) u90 90) u107 107),Z1358,Z1358⟩,⟨Z2251,Z6092,Z2251,Z2251⟩,⟨(R Z3232 u64 64),Z7012,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z553,(R (R (R Z4791 u26 26) u76 76) u90 90),Z553,Z553⟩,⟨Z1578,Z5492,Z1578,Z1578⟩,⟨Z2412,Z6304,Z2412,Z2412⟩,⟨Z3515,Z7300,Z3515,Z3515⟩⟩,⟨⟨(R u14 Z772 14),(R Z5090 u84 84),(R u14 Z772 14),(R u14 Z772 14)⟩,⟨Z1797,(R Z5627 u96 96),Z1797,Z1797⟩,⟨(R Z2635 u52 52),(R Z6554 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3725,(R Z7607 u104 104),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4011 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1072,(R (R Z5321 u26 26) u90 90),Z1072,Z1072⟩,⟨(R u57 Z2095 57),Z5930,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3018,(R Z6845 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z343 7),Z4484,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1385,(R (R Z5407 u26 26) u90 90),Z1385,Z1385⟩,⟨Z2282,(R Z6150 u104 104),Z2282,Z2282⟩,⟨Z3333,Z7068,Z3333,Z3333⟩⟩,⟨⟨Z625,(R Z4822 u76 76),Z625,Z625⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5519 u96 96),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2452 u107 107),Z6340,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3589,(R Z7418 u104 104),Z3589,Z3589⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5129 u84 84) u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1836,(R Z5672 u107 107),Z1836,Z1836⟩,⟨(R u116 Z2706 116),Z6614,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3763,(R Z7750 u28 28),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3821,(R Z7816 u119 119),(R u1 Z16 1)⟩,⟨Z909,(R (R Z5194 u26 26) u90 90),Z909,Z909⟩,⟨(R u102 Z1898 102),Z5704,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u62 Z2777 62),Z6716,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4262 u26 26) u90 90) u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1129,(R (R (R Z5345 u26 26) u90 90) u96 96),Z1129,Z1129⟩,⟨Z2171,Z6008,Z2171,Z2171⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6891 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4648,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1471 u30 30),(R Z5436 u96 96),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2330,Z6206,Z2330,Z2330⟩,⟨Z3422,Z7145,Z3422,Z3422⟩⟩,⟨⟨(R (R u14 Z678 14) u30 30),(R (R Z4870 u76 76) u107 107),(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,⟨Z1720,Z5571,Z1720,Z1720⟩,⟨(R u57 Z2509 57),Z6420,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3642,(R Z7502 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3864,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z943,Z5218,Z943,Z943⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),(R Z5792 u107 107),(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R u57 Z2942 57),Z6749,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4295 u26 26) u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1235,(R (R Z5374 u26 26) u90 90),Z1235,Z1235⟩,⟨Z2210,Z6052,Z2210,Z2210⟩,⟨(R u62 Z3181 62),Z6932,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z518,(R (R Z4754 u76 76) u84 84),Z518,Z518⟩,⟨Z1499,(R Z5473 u107 107),Z1499,Z1499⟩,⟨(R u126 Z2377 126),Z6266,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3469,(R Z7217 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R (R Z5075 u26 26) u84 84) u90 90) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u102 Z1757 102),(R (R Z5608 u96 96) u107 107),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R Z2584 u52 52),(R Z6476 u104 104),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3696,Z7561,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3886,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1044,(R Z5279 u107 107),Z1044,Z1044⟩,⟨Z2035,Z5827,Z2035,Z2035⟩,⟨(R u121 Z2959 121),(R Z6801 u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4399,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1363 u28 28),(R (R Z5392 u26 26) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2255,Z6110,Z2255,Z2255⟩,⟨(R (R Z3258 u119 119) u128 128),Z7038,(R (R Z3258 u119 119) u128 128),(R (R Z3258 u119 119) u128 128)⟩⟩,⟨⟨Z561,(R (R (R Z4795 u26 26) u76 76) u90 90),Z561,Z561⟩,⟨Z1592,Z5499,Z1592,Z1592⟩,⟨Z2427,Z6316,Z2427,Z2427⟩,⟨Z3522,(R Z7322 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z783,(R Z5097 u84 84),Z783,Z783⟩,⟨(R Z1816 u107 107),(R Z5634 u96 96),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u116 Z2647 116),(R Z6560 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3735,(R Z7623 u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4030 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1076,(R (R Z5326 u26 26) u90 90),Z1076,Z1076⟩,⟨(R u57 Z2102 57),Z5956,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3022 57),Z6852,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4555 u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1389,(R (R Z5413 u26 26) u90 90),Z1389,Z1389⟩,⟨(R (R Z2291 u76 76) u107 107),Z6158,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3351,Z7078,Z3351,Z3351⟩⟩,⟨⟨Z644,(R (R Z4837 u76 76) u96 96),Z644,Z644⟩,⟨(R u1 Z1663 1),Z5527,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2459,Z6368,Z2459,Z2459⟩,⟨Z3595,(R Z7445 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u65 Z845 65),(R Z5137 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1848,(R Z5676 u107 107),Z1848,Z1848⟩,⟨Z2722,(R Z6628 u119 119),Z2722,Z2722⟩,⟨Z3778,(R (R Z7759 u28 28) u104 104),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R Z7843 u104 104),(R u65 Z20 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5199 u26 26) u90 90) u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u102 Z1903 102),(R Z5756 u107 107),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2837,Z6732,Z2837,Z2837⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4274 u26 26) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5350 u26 26) u90 90) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2185,Z6020,Z2185,Z2185⟩,⟨(R u116 Z3106 116),Z6895,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),Z4658,(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨Z1476,(R Z5441 u96 96),Z1476,Z1476⟩,⟨Z2342,(R Z6216 u104 104),Z2342,Z2342⟩,⟨Z3428,Z7154,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z713 7),(R Z4876 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1737 u38 38),Z5580,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u121 Z2538 121),(R Z6431 u104 104),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3649,(R (R Z7526 u28 28) u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3874,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z966 u84 84),(R Z5235 u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1986 7),(R Z5800 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2946 57),Z6764,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4300 u26 26) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1276 121),(R (R Z5378 u26 26) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2243,Z6070,Z2243,Z2243⟩,⟨(R u126 Z3199 126),Z6942,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R Z4768 u26 26) u76 76) u90 90),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1554,(R Z5479 u107 107),Z1554,Z1554⟩,⟨(R u126 (R u102 Z2388 102) 126),Z6280,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3498,(R (R Z7252 u28 28) u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5080 u26 26) u84 84) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1767,(R Z5616 u96 96),Z1767,Z1767⟩,⟨(R u116 Z2590 116),(R Z6534 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3712,(R Z7589 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3955,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1051,Z5302,Z1051,Z1051⟩,⟨(R (R Z2054 u38 38) u56 56),Z5842,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u121 Z2963 121),(R Z6819 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4420,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1372,(R (R Z5397 u26 26) u90 90),Z1372,Z1372⟩,⟨Z2259,Z6124,Z2259,Z2259⟩,⟨Z3317,(R Z7048 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R Z571 u28 28),(R Z4803 u76 76),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1598,Z5508,Z1598,Z1598⟩,⟨Z2435,Z6324,Z2435,Z2435⟩,⟨Z3531,(R Z7378 u104 104),Z3531,Z3531⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R Z5111 u84 84),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1820,(R Z5649 u96 96),Z1820,Z1820⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6576,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3741,(R Z7733 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z159,(R Z4142 u84 84),Z159,Z159⟩,⟨(R (R Z1098 u24 24) u30 30),(R (R (R Z5331 u26 26) u90 90) u107 107),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R u121 Z2126 121),Z5964,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3032 57),(R Z6864 u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4595 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1393,Z5419,Z1393,Z1393⟩,⟨Z2295,Z6174,Z2295,Z2295⟩,⟨Z3357,(R Z7090 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R Z650 u78 78),(R Z4842 u76 76),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u1 Z1675 1),Z5545,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2475 u64 64),Z6376,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3611,(R Z7450 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u65 Z853 65),(R Z5156 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u116 Z1858 116),Z5681,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2732,Z6644,Z2732,Z2732⟩,⟨Z3784,(R (R Z7765 u28 28) u119 119),Z3784,Z3784⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3801,Z7791,(R u1 Z6 1)⟩,⟨Z868,(R Z5166 u84 84),Z868,Z868⟩,⟨Z1871,Z5687,Z1871,Z1871⟩,⟨Z2744,(R Z6672 u119 119),Z2744,Z2744⟩⟩,⟨⟨Z164,(R Z4176 u84 84),Z164,Z164⟩,⟨(R u88 Z1105 88),(R (R Z5336 u26 26) u90 90),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2151,Z5984,Z2151,Z2151⟩,⟨(R u121 Z3048 121),(R Z6880 u119 119),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4627,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z5426,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2313,Z6188,Z2313,Z2313⟩,⟨Z3380,(R Z7128 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z4859 u76 76) u107 107),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u65 Z1698 65),(R Z5555 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2487,(R Z6400 u119 119),Z2487,Z2487⟩,⟨Z3617,Z7465,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z926,(R (R Z5204 u26 26) u90 90),Z926,Z926⟩,⟨(R u102 Z1957 102),Z5767,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2848 u56 56),Z6740,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4283 u26 26) u90 90),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u88 (R u71 Z1163 71) 88),(R (R Z5356 u26 26) u90 90),(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨Z2198,Z6032,Z2198,Z2198⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6917,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),Z4679,(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨Z1485,Z5449,Z1485,Z1485⟩,⟨Z2348,Z6240,Z2348,Z2348⟩,⟨Z3443,(R (R Z7166 u104 104) u119 119),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z722 7),(R Z4887 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u102 Z1744 102),(R Z5590 u96 96),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u121 Z2550 121),(R Z6448 u119 119),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3663,(R Z7541 u104 104),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3879,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z992 u24 24) u28 28) u52 52),Z5250,(R (R (R Z992 u24 24) u28 28) u52 52),(R (R (R Z992 u24 24) u28 28) u52 52)⟩,⟨(R u7 Z1995 7),(R Z5813 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2952 121),(R Z6783 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4310 u26 26) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1352,(R (R (R Z5384 u26 26) u90 90) u107 107),Z1352,Z1352⟩,⟨Z2248,(R Z6082 u104 104),Z2248,Z2248⟩,⟨Z3211,Z6964,Z3211,Z3211⟩⟩,⟨⟨Z548,(R (R (R Z4787 u26 26) u76 76) u90 90),Z548,Z548⟩,⟨Z1566,Z5487,Z1566,Z1566⟩,⟨Z2407,Z6298,Z2407,Z2407⟩,⟨Z3508,(R Z7283 u104 104),Z3508,Z3508⟩⟩,⟨⟨(R u14 Z762 14),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u14 Z762 14),(R u14 Z762 14)⟩,⟨Z1788,(R (R Z5623 u96 96) u107 107),Z1788,Z1788⟩,⟨Z2630,(R Z6548 u28 28),Z2630,Z2630⟩,⟨Z3719,(R Z7594 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3995 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1064,(R (R (R Z5318 u26 26) u90 90) u107 107),Z1064,Z1064⟩,⟨(R u57 Z2089 57),Z5868,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6842 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4478 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1377,(R (R Z5403 u26 26) u90 90),Z1377,Z1377⟩,⟨Z2268,Z6144,Z2268,Z2268⟩,⟨Z3323,(R Z7063 u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u14 Z609 14),(R (R Z4813 u76 76) u96 96),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R Z1604 u96 96),(R Z5515 u96 96),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R Z2449 u107 107),Z6335,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3575,Z7408,Z3575,Z3575⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5120 u84 84) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1829,Z5668,Z1829,Z1829⟩,⟨(R u116 Z2700 116),(R Z6600 u119 119),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3759,(R Z7744 u28 28),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3808,(R Z7808 u104 104),(R u1 Z13 1)⟩,⟨(R Z885 u26 26),(R Z5186 u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1894 u38 38),Z5692,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2767 u118 118) u119 119),(R Z6708 u119 119),(R (R Z2767 u118 118) u119 119),(R (R Z2767 u118 118) u119 119)⟩⟩,⟨⟨(R Z190 u84 84),Z4231,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u88 Z1116 88),(R (R (R Z5342 u26 26) u90 90) u96 96),(R u88 Z1116 88),(R u88 Z1116 88)⟩,⟨Z2162,Z6000,Z2162,Z2162⟩,⟨(R Z3069 u107 107),Z6887,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u65 Z427 65),Z4635,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1461,(R Z5433 u96 96),Z1461,Z1461⟩,⟨Z2320,Z6200,Z2320,Z2320⟩,⟨Z3386,(R Z7133 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R (R u14 Z675 14) u30 30),(R Z4866 u76 76),(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨(R u65 Z1704 65),Z5562,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2504 u104 104) u128 128),Z6415,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3632,(R Z7479 u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z940,Z5214,Z940,Z940⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z5775,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u57 Z2938 57),Z6744,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4290 u26 26) u90 90),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u120 (R u88 Z1212 88) 120),(R (R Z5361 u26 26) u90 90),(R u120 (R u88 Z1212 88) 120),(R u120 (R u88 Z1212 88) 120)⟩,⟨Z2207,Z6042,Z2207,Z2207⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6927 u104 104),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z514,Z4707,Z514,Z514⟩,⟨Z1496,Z5468,Z1496,Z1496⟩,⟨(R u62 Z2360 62),(R Z6256 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3455,Z7198,Z3455,Z3455⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5057 u26 26) u84 84) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u102 Z1751 102),(R Z5594 u96 96),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2579,Z6464,Z2579,Z2579⟩,⟨Z3689,Z7549,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3883,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,Z5256,Z1023,Z1023⟩,⟨(R u71 Z2018 71),Z5821,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2956 121),Z6793,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4367,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1359,(R (R (R Z5389 u26 26) u90 90) u107 107),Z1359,Z1359⟩,⟨Z2252,(R Z6100 u119 119),Z2252,Z2252⟩,⟨(R Z3233 u64 64),(R Z7017 u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z555,(R (R (R Z4792 u26 26) u76 76) u90 90),Z555,Z555⟩,⟨Z1579,Z5493,Z1579,Z1579⟩,⟨Z2413,(R Z6310 u28 28),Z2413,Z2413⟩,⟨Z3517,(R Z7302 u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u14 Z773 14),(R Z5092 u84 84),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨(R Z1813 u107 107),(R Z5628 u96 96),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2637 u52 52),(R Z6556 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3727,Z7608,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4014 u76 76) u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1073,(R (R Z5322 u26 26) u90 90),Z1073,Z1073⟩,⟨(R u57 Z2097 57),(R Z5934 u104 104),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3019 57),(R (R Z6847 u28 28) u119 119),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4486,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1386,(R (R Z5408 u26 26) u90 90),Z1386,Z1386⟩,⟨Z2285,(R Z6151 u104 104),Z2285,Z2285⟩,⟨Z3337,(R Z7072 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z637,(R Z4825 u76 76),Z637,Z637⟩,⟨(R (R (R Z1630 u24 24) u30 30) u64 64),(R Z5520 u96 96),(R (R (R Z1630 u24 24) u30 30) u64 64),(R (R (R Z1630 u24 24) u30 30) u64 64)⟩,⟨(R Z2453 u107 107),(R Z6348 u119 119),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3591,Z7419,Z3591,Z3591⟩⟩,⟨⟨(R u1 Z827 1),(R Z5130 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1842 u52 52),(R Z5673 u107 107),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6616,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3764,(R Z7751 u28 28),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3823,(R Z7823 u104 104),(R u1 Z17 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5195 u26 26) u90 90) u96 96),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u102 Z1899 102),Z5707,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u62 Z2781 62),Z6724,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4263 u26 26) u90 90) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z5346 u26 26) u90 90) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2175,(R Z6012 u104 104),Z2175,Z2175⟩,⟨(R (R Z3094 u28 28) u64 64),Z6892,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z436,Z4650,Z436,Z436⟩,⟨(R Z1472 u30 30),(R Z5437 u96 96),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2332,Z6208,Z2332,Z2332⟩,⟨Z3424,(R Z7147 u104 104),Z3424,Z3424⟩⟩,⟨⟨Z705,(R (R Z4872 u76 76) u107 107),Z705,Z705⟩,⟨Z1726,Z5573,Z1726,Z1726⟩,⟨(R u57 Z2512 57),Z6423,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3644,(R Z7522 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z958,(R Z5222 u96 96),Z958,Z958⟩,⟨Z1977,(R Z5795 u107 107),Z1977,Z1977⟩,⟨(R u57 Z2943 57),(R Z6754 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4297 u26 26) u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1248 57),(R (R Z5375 u26 26) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2212,Z6056,Z2212,Z2212⟩,⟨(R u62 Z3191 62),(R Z6936 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z519,(R (R (R Z4755 u76 76) u84 84) u96 96),Z519,Z519⟩,⟨(R u126 Z1535 126),(R Z5474 u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2380 126),Z6268,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3488,Z7223,Z3488,Z3488⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5076 u26 26) u84 84) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1758,(R Z5609 u96 96),Z1758,Z1758⟩,⟨Z2585,Z6484,Z2585,Z2585⟩,⟨Z3707,(R Z7568 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3895 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1046,Z5287,Z1046,Z1046⟩,⟨Z2048,Z5828,Z2048,Z2048⟩,⟨(R u121 Z2960 121),Z6802,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4405,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1364 u28 28),(R (R Z5393 u26 26) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2256,Z6111,Z2256,Z2256⟩,⟨(R (R Z3259 u119 119) u128 128),(R Z7043 u28 28),(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩⟩,⟨⟨Z564,(R (R (R Z4797 u26 26) u76 76) u90 90),Z564,Z564⟩,⟨Z1594,Z5502,Z1594,Z1594⟩,⟨Z2429,Z6318,Z2429,Z2429⟩,⟨Z3524,(R Z7355 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R (R (R Z805 u76 76) u78 78) u96 96),(R Z5101 u84 84),(R (R (R Z805 u76 76) u78 78) u96 96),(R (R (R Z805 u76 76) u78 78) u96 96)⟩,⟨(R Z1817 u107 107),(R Z5636 u96 96),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u116 Z2648 116),(R (R Z6566 u28 28) u119 119),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3737,Z7627,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z141,(R Z4042 u76 76),Z141,Z141⟩,⟨Z1082,(R (R (R Z5327 u26 26) u90 90) u96 96),Z1082,Z1082⟩,⟨(R u121 Z2115 121),Z5957,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3029 57),Z6856,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),Z4567,(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,⟨Z1390,(R (R Z5414 u26 26) u90 90),Z1390,Z1390⟩,⟨(R (R Z2292 u76 76) u107 107),Z6160,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3352,Z7079,Z3352,Z3352⟩⟩,⟨⟨(R Z646 u78 78),(R Z4839 u76 76),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u1 Z1666 1),Z5528,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2461,Z6370,Z2461,Z2461⟩,⟨Z3596,(R Z7446 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5148 u84 84) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u116 Z1852 116),(R Z5678 u107 107),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2723,Z6632,Z2723,Z2723⟩,⟨Z3780,(R (R Z7760 u28 28) u104 104),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3833,(R (R Z7845 u104 104) u119 119),(R u65 Z21 65)⟩,⟨(R Z915 u90 90),(R (R Z5200 u26 26) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u102 Z1905 102),(R Z5757 u107 107),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2839,Z6733,Z2839,Z2839⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4275 u26 26) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5351 u26 26) u90 90) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2187,(R Z6028 u119 119),Z2187,Z2187⟩,⟨(R u116 Z3117 116),(R Z6896 u104 104),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),Z4659,(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨Z1478,Z5444,Z1478,Z1478⟩,⟨Z2344,Z6224,Z2344,Z2344⟩,⟨Z3430,Z7155,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z714 7),(R Z4879 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1738 u38 38),Z5582,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R u121 Z2541 121),(R Z6432 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3651,(R Z7527 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z967 u84 84),(R Z5241 u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1987 7),(R Z5801 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2947 57),(R Z6769 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4306 u26 26) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1277 121),(R (R Z5380 u26 26) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2244,Z6072,Z2244,Z2244⟩,⟨(R u126 Z3205 126),Z6946,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4779 u76 76),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1557,(R Z5480 u107 107),Z1557,Z1557⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6284,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3500,(R Z7253 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1770,(R (R Z5617 u96 96) u107 107),Z1770,Z1770⟩,⟨(R u116 Z2602 116),(R Z6536 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3713,(R Z7590 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3959,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1054,(R (R Z5313 u26 26) u90 90),Z1054,Z1054⟩,⟨(R Z2055 u56 56),Z5845,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2964 121),(R Z6828 u119 119),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4422 u96 96),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1373,(R (R Z5398 u26 26) u90 90),Z1373,Z1373⟩,⟨Z2260,(R Z6130 u28 28),Z2260,Z2260⟩,⟨Z3318,Z7049,Z3318,Z3318⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4804 u76 76) u107 107),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R Z1600 u96 96),(R Z5511 u96 96),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2437,Z6328,Z2437,Z2437⟩,⟨Z3534,Z7379,Z3534,Z3534⟩⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R Z5113 u84 84),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1822,(R Z5652 u96 96),Z1822,Z1822⟩,⟨(R u116 Z2694 116),Z6580,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3754,(R Z7734 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z160,(R Z4150 u84 84),Z160,Z160⟩,⟨(R (R Z1100 u24 24) u30 30),(R (R Z5332 u26 26) u90 90),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R u121 Z2128 121),Z5968,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3033 57),Z6865,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4599 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),Z5421,(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96)⟩,⟨Z2299,Z6176,Z2299,Z2299⟩,⟨Z3359,(R Z7097 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z651,(R Z4843 u76 76),Z651,Z651⟩,⟨(R u65 Z1689 65),Z5546,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2477 u64 64),Z6380,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3613,Z7454,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5157 u84 84) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1859,Z5682,Z1859,Z1859⟩,⟨Z2735,(R Z6650 u119 119),Z2735,Z2735⟩,⟨Z3786,Z7772,Z3786,Z3786⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39921 ok39921)
