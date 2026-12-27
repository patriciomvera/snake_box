import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s17116 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 7305586267904576503816) (lf 548883) (lf 548883)) (lf 1126004372998078618) (lf 1648379043718676558) (lf 136355548954736)) (node (node (lf 117108525670547) (lf 7969687075554907602964) (lf 117108525670547) (lf 117108525670547)) (lf 8412670172895966150788) (lf 3252619) (lf 126459138850916)) (node (node (lf 1318945) (lf 7969741127546529169444) (lf 1318945) (lf 1318945)) (lf 9003002018649834406036) (lf 3441003) (lf 1130494776001740822)) (node (lf 1062946280693907620) (lf 15101321433) (lf 7896161321232462676012) (lf 1130522265135022122))) (node (node (node (lf 4630814725) (lf 8781388844198808289288) (lf 4630814725) (lf 4630814725)) (lf 12953575607) (lf 2007267) (lf 125356808634426)) (node (node (lf 5972877333) (lf 7969786154746709934100) (lf 5972877333) (lf 5972877333)) (lf 1613961) (lf 3195163) (lf 1130496974085505032)) (node (node (lf 12013854883) (lf 7305703377987562766374) (lf 12013854883) (lf 12013854883)) (lf 9076798002144061571222) (lf 3187075) (lf 1130500273828397082)) (node (lf 4362477613) (lf 1035953273856082082) (lf 131953610063926) (lf 138001461477438))) (node (node (node (lf 9887652997286160605188) (lf 999900281473581064) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 4765294659) (lf 2007253) (lf 8265105231896812109908)) (node (node (lf 12483526811) (lf 6494001593950499291158) (lf 12483526811) (lf 12483526811)) (lf 13758931085) (lf 3178821) (lf 1130534357481406472)) (node (node (lf 1324114369164140578) (lf 8781650069469870669862) (lf 1324114369164140578) (lf 1324114369164140578)) (lf 136903762043093) (lf 126454307012636) (lf 1130522264463933472)) (node (lf 12550824099) (lf 108203214782563847118798918) (lf 131954281152576) (lf 1130534361105285182))) (node (node (node (lf 3288473609) (lf 6125039685380314759180) (lf 3288473609) (lf 3288473609)) (lf 11953940565910645915652) (lf 206716307161176) (lf 136353669906516)) (node (node (lf 121506840682637) (lf 7969714100451206758426) (lf 121506840682637) (lf 121506840682637)) (lf 5839167571) (lf 3359067) (lf 1130488178797658132)) (node (node (lf 3959791659) (lf 111063023288394) (lf 3959791659) (lf 3959791659)) (lf 14832804045) (lf 102266124582956) (lf 138001058676774)) (node (lf 9076653869361651925158) (lf 7584161893) (lf 125358687682646) (lf 138004682096744)))) (node (node (node (node (lf 1335429) (lf 6125039683181291503624) (lf 1335429) (lf 1335429)) (lf 483373) (lf 1657386792662138928) (lf 102266795671606)) (node (node (lf 116558232961156) (lf 7969714097152671875092) (lf 116558232961156) (lf 116558232961156)) (lf 1468229559387799623) (lf 3178765) (lf 136355548954736)) (node (node (lf 87046201075363972919820304) (lf 7305703376888051138596) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 1761367) (lf 3408241) (lf 138001058545686)) (node (lf 1450155) (lf 15101304993) (lf 117659287601196) (lf 1130507971886301232))) (node (node (node (lf 13221568645) (lf 7969741112153366380552) (lf 13221568645) (lf 13221568645)) (lf 4362592305) (lf 2023651) (lf 136351925076026)) (node (node (lf 2214764553) (lf 8191327227616722354196) (lf 2214764553) (lf 2214764553)) (lf 630859) (lf 3277089) (lf 1103486371437723656)) (node (node (lf 8338730055520019054755) (lf 855785095410728998) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 53332287348821) (lf 94568469331996) (lf 1130514567479771162)) (node (lf 12953460909) (lf 1603338648727339044) (lf 123157785346106) (lf 138003206307928))) (node (node (node (lf 112711552835717) (lf 972852293282758664) (lf 112711552835717) (lf 112711552835717)) (lf 14161584323) (lf 7986798679) (lf 8412724220483030745172)) (node (node (lf 18143888236565) (lf 747680008495218710) (lf 18143888236565) (lf 18143888236565)) (lf 5302214727) (lf 3227975) (lf 1130491476795719692)) (node (node (lf 3288653861) (lf 855785096081817648) (lf 3288653861) (lf 3288653861)) (lf 15101272277) (lf 7084387479601361141788) (lf 1130496975964553252)) (node (lf 34638307581975) (lf 131407143297191) (lf 126457528238156) (lf 134703462809670))) (node (node (node (lf 1812127763) (lf 7453250294686092181516) (lf 1812127763) (lf 1812127763)) (lf 125907840311491) (lf 1121531563521802424) (lf 9150621006130030886998)) (node (node (lf 990878240020267148) (lf 7969741125347505913888) (lf 990878240020267148) (lf 990878240020267148)) (lf 14430150867) (lf 3375457) (lf 1103473178103300116)) (node (node (lf 12550758563) (lf 130854232637544) (lf 12550758563) (lf 12550758563)) (lf 1826911) (lf 123156845821996) (lf 1130522264866586662)) (node (lf 9076653868811560468630) (lf 199018987405386) (lf 1753174) (lf 6051198663690790535176)))) (node (node (node (node (lf 1597603) (lf 720650714149552136) (lf 1597603) (lf 1597603)) (lf 368669) (lf 132507124990128) (lf 126456051843126)) (node (node (lf 118209782145171) (lf 828752501322055700) (lf 118209782145171) (lf 118209782145171)) (lf 126458200121538) (lf 3211535) (lf 1130484879457419272)) (node (node (lf 15033958561) (lf 855785095276511268) (lf 15033958561) (lf 15033958561)) (lf 52232641372183) (lf 3391859) (lf 1130525562327777302)) (node (lf 1400999) (lf 6913040483) (lf 9150666019036560490540) (lf 1130514568956166192))) (node (node (node (lf 11074183301) (lf 828759097586614280) (lf 11074183301) (lf 11074183301)) (lf 106115691389089) (lf 2056403) (lf 125357211287616)) (node (node (lf 1261056276323024916) (lf 828750302432985110) (lf 1261056276323024916) (lf 1261056276323024916)) (lf 1671371) (lf 3195179) (lf 1130512367248523272)) (node (node (lf 125905692565637) (lf 972878685722574886) (lf 125905692565637) (lf 125905692565637)) (lf 6510288983) (lf 100066027552796) (lf 1130493677161185312)) (node (lf 131954281685164) (lf 1099004218327990436) (lf 136351925076026) (lf 1130511271360757822))) (node (node (node (lf 112161730035853) (lf 6124985642184786214924) (lf 112161730035853) (lf 112161730035853)) (lf 15235342531) (lf 16712130775) (lf 8486529211176512684116)) (node (node (lf 18143888187405) (lf 999900282413105174) (lf 18143888187405) (lf 18143888187405)) (lf 7449731143) (lf 3375445) (lf 1103478675124649996)) (node (node (lf 7046832167) (lf 8191327243009885143088) (lf 7046832167) (lf 7046832167)) (lf 1117015867454570708) (lf 9150449837458353291292) (lf 1130511269615927332)) (node (lf 101717107957927) (lf 1108012517094375590) (lf 117661971955796) (lf 1130525565817438282))) (node (node (node (lf 14161191059) (lf 6051207677487115059220) (lf 14161191059) (lf 14161191059)) (lf 13758931077) (lf 2056413) (lf 8486529217773582450784)) (node (node (lf 4228128799) (lf 999900283084193824) (lf 4228128799) (lf 4228128799)) (lf 14430134419) (lf 3514795) (lf 134702523645972)) (node (node (lf 26941055131661) (lf 999907975907491910) (lf 26941055131661) (lf 26941055131661)) (lf 15034212566) (lf 136350985551916) (lf 1130534359494672422)) (node (lf 136352328261814) (lf 16175177933) (lf 136354475212896) (lf 7969660047360073564168)))) (node (node (node (node (lf 4630585349) (lf 7305649318299359805448) (lf 4630585349) (lf 4630585349)) (lf 1432179870104240158) (lf 679987) (lf 8486421110491804434490)) (node (node (lf 14362787991) (lf 828753600833699860) (lf 14362787991) (lf 14362787991)) (lf 1777863) (lf 3326223) (lf 1130491476527284232)) (node (node (lf 11208532131) (lf 972867686445547556) (lf 11208532131) (lf 11208532131)) (lf 122610110881943) (lf 3424633) (lf 1130493676758532122)) (node (lf 1958055) (lf 15369789635) (lf 116560447045686) (lf 1130525564072607792))) (node (node (node (lf 139273) (lf 792708308187611144) (lf 139273) (lf 139273)) (lf 106115624272032) (lf 1728691) (lf 116561923440716)) (node (node (lf 10404224882845128286226) (lf 6493992586751244533782) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 42336231399437) (lf 3277119) (lf 1103503963624030216)) (node (node (lf 125355399856260) (lf 7969885243834116915238) (lf 125355399856260) (lf 125355399856260)) (lf 8120901717) (lf 116558702215196) (lf 1130500274231050272)) (node (lf 3691405331) (lf 61029942616135) (lf 117660629778496) (lf 1130525565012131902))) (node (node (node (lf 1140957193) (lf 666609717644263436) (lf 1140957193) (lf 1140957193)) (lf 55530505150531) (lf 16577650871) (lf 9150621005030519259220)) (node (node (lf 121506840682651) (lf 999881587628425238) (lf 121506840682651) (lf 121506840682651)) (lf 16175079629) (lf 3490133) (lf 1130514566540247052)) (node (node (lf 7046733833) (lf 104465953521726) (lf 7046733833) (lf 7046733833)) (lf 190221015138330) (lf 9150593952646429409308) (lf 1130534359360454692)) (node (lf 101717107859607) (lf 7047274597) (lf 131955623329876) (lf 1130534362850115672))) (node (node (node (lf 14161240211) (lf 7969669061156398088212) (lf 14161240211) (lf 14161240211)) (lf 125908377247941) (lf 137455329968348) (lf 131956428636256)) (node (node (lf 6375596059) (lf 999887085186564128) (lf 6375596059) (lf 6375596059)) (lf 1531272257522401300) (lf 3506533) (lf 137998642249748)) (node (node (lf 95119232770189) (lf 1071978764487688286) (lf 95119232770189) (lf 95119232770189)) (lf 193520556818520) (lf 102266124582956) (lf 1130507971483648042)) (node (lf 4228341803) (lf 15906480301) (lf 136354743648356) (lf 6051207670890045292552))))) (node (node (node (node (node (lf 548899) (lf 7969669054559328321544) (lf 548899) (lf 548899)) (lf 1126004372998013082) (lf 16175194343) (lf 1966192)) (node (node (lf 117108525670533) (lf 6125039689778361270292) (lf 117108525670533) (lf 117108525670533)) (lf 1630279) (lf 3350935) (lf 9150666049822886068324)) (node (node (lf 4362346525) (lf 747687705076613156) (lf 4362346525) (lf 4362346525)) (lf 9002984002601856041108) (lf 3457387) (lf 1130496975025029142)) (node (lf 1062946280693907596) (lf 123710025179297) (lf 8265096202707324796972) (lf 1130525563669954602))) (node (node (node (lf 9463472261) (lf 6494001586253917896712) (lf 9463472261) (lf 9463472261)) (lf 12819325111) (lf 2007251) (lf 126456320278586)) (node (node (lf 2214780937) (lf 792714905257377812) (lf 2214780937) (lf 2214780937)) (lf 1777801) (lf 3244315) (lf 1103478674856214536)) (node (node (lf 15235080355) (lf 7969786164642314584102) (lf 15235080355) (lf 15235080355)) (lf 9076770979996205891734) (lf 3219847) (lf 1130507970409906202)) (node (lf 7583703085) (lf 1876069) (lf 1490998) (lf 138001998348358))) (node (node (node (lf 9887797112474236461060) (lf 101164197412872) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 5033746499) (lf 8121147495) (lf 8412679184486756958292)) (node (node (lf 102265051635858) (lf 828753600967917590) (lf 102265051635858) (lf 102265051635858)) (lf 14832738445) (lf 3195205) (lf 1130484879725854732)) (node (node (lf 127005875298467) (lf 1071947978162110502) (lf 127005875298467) (lf 127005875298467)) (lf 15101272279) (lf 131951865233436) (lf 1130525562998865952)) (node (lf 12550824083) (lf 108203214782563847118798886) (lf 1572928) (lf 134703328591940))) (node (node (node (lf 3288604689) (lf 7305631306099873546252) (lf 3288604689) (lf 3288604689)) (lf 14295802051) (lf 206716307046488) (lf 8412724221582542372950)) (node (node (lf 121506572181645) (lf 828753601236353050) (lf 121506572181645) (lf 121506572181645)) (lf 696403) (lf 3391835) (lf 1130491477332590612)) (node (node (lf 1342104577746755618) (lf 999917876880851032) (lf 1342104577746755618) (lf 1342104577746755618)) (lf 14832803997) (lf 105564659515436) (lf 1130507971215212582)) (node (lf 9076653869361651925142) (lf 8121032805) (lf 126458199326806) (lf 5460866824533992112136)))) (node (node (node (node (lf 1597573) (lf 828750301493461000) (lf 1597573) (lf 1597573)) (lf 483357) (lf 202317723664432) (lf 9150503894947532996662)) (node (node (lf 116558702747780) (lf 720657311219318804) (lf 116558702747780) (lf 116558702747780)) (lf 12027736550504854511682) (lf 3195149) (lf 1103458883646619656)) (node (node (lf 123708011454621) (lf 7969786163542802956324) (lf 123708011454621) (lf 123708011454621)) (lf 52232775721031) (lf 3457393) (lf 1130507970141470742)) (node (lf 1450151) (lf 15101272225) (lf 9150593961442522431532) (lf 1103489672657010736))) (node (node (node (lf 10000375941) (lf 8191102041038283653128) (lf 10000375941) (lf 10000375941)) (lf 35738356162593) (lf 2023635) (lf 8265105220901695832128)) (node (node (lf 5972959253) (lf 972858890352525332) (lf 5972959253) (lf 5972959253)) (lf 647243) (lf 3227943) (lf 1130507969201946632)) (node (node (lf 1351717) (lf 882806693175001126) (lf 1351717) (lf 1351717)) (lf 66526426882133) (lf 6862963500321660567580) (lf 1130525562596212762)) (node (lf 16174686381) (lf 130307497435301) (lf 125356808634426) (lf 16443179112))) (node (node (node (lf 112711552966797) (lf 999873891047030792) (lf 112711552966797) (lf 112711552966797)) (lf 15235326147) (lf 7986798647) (lf 8486511196778003169364)) (node (node (lf 18143888236557) (lf 7969786155846221561878) (lf 18143888236557) (lf 18143888236557)) (lf 6375989323) (lf 3293511) (lf 1130493675819008012)) (node (node (lf 2617548809) (lf 972878686393663536) (lf 2617548809) (lf 2617548809)) (lf 136904298930389) (lf 7527109337371195686940) (lf 1103478676735262756)) (node (lf 65425170161703) (lf 1108016365720846534) (lf 131955086458956) (lf 138001997692998))) (node (node (node (lf 10134659219) (lf 972854492306014220) (lf 10134659219) (lf 10134659219)) (lf 125908377182403) (lf 136905573990584) (lf 126458199326806)) (node (node (lf 990879889489035404) (lf 8191102054232423186464) (lf 990879889489035404) (lf 990879889489035404)) (lf 14295916739) (lf 3408225) (lf 1130494775867523092)) (node (node (lf 102266125508770) (lf 1071964470836527172) (lf 102266125508770) (lf 102266125508770)) (lf 6510338135) (lf 125355869110316) (lf 1130525563401519142)) (node (lf 136902151184567) (lf 199018987405354) (lf 125359358771296) (lf 6124985639985762959368)))) (node (node (node (node (lf 106663500726404) (lf 6125057697579801018376) (lf 106663500726404) (lf 106663500726404)) (lf 1564735) (lf 974947) (lf 136351656640566)) (node (node (lf 12215050386) (lf 7305649324896429572116) (lf 12215050386) (lf 12215050386)) (lf 1630405) (lf 3244303) (lf 1130485978969063432)) (node (node (lf 123158188531868) (lf 999900283352629284) (lf 123158188531868) (lf 123158188531868)) (lf 103367511432038939215151126) (lf 3252619) (lf 134700241584150)) (node (lf 1564843) (lf 827491) (lf 131952938975276) (lf 1103500667773452336))) (node (node (node (lf 13221666949) (lf 7305703361494888349704) (lf 13221666949) (lf 13221666949)) (lf 106115691323553) (lf 2056371) (lf 126456722931776)) (node (node (lf 1261056276323008520) (lf 7969714098252183502870) (lf 1261056276323008520) (lf 1261056276323008520)) (lf 13691871426) (lf 3309867) (lf 1130514566271811592)) (node (node (lf 94569074278532) (lf 999900283486847014) (lf 94569074278532) (lf 94569074278532)) (lf 8120901719) (lf 102265050841116) (lf 1130494776672829472)) (node (lf 1466419) (lf 9003074083391570215076) (lf 1523770) (lf 1130512370872401982))) (node (node (node (lf 918828892453707908) (lf 6493920523659648335884) (lf 918828892453707908) (lf 918828892453707908)) (lf 14161633475) (lf 16712130743) (lf 8855464092651374805076)) (node (node (lf 2214830101) (lf 101165136936982) (lf 2214830101) (lf 2214830101)) (lf 7449862223) (lf 3391829) (lf 1130500272888872972)) (node (node (lf 7046750217) (lf 972874283515314224) (lf 7046750217) (lf 7046750217)) (lf 6375956507) (lf 105563585773596) (lf 1130514568150859812)) (node (lf 101717107957911) (lf 1108016365720617126) (lf 123159530176596) (lf 1130534361910591562))) (node (node (node (lf 10403111059) (lf 6124994653782087483412) (lf 10403111059) (lf 10403111059)) (lf 15369674949) (lf 2007277) (lf 125359358771296)) (node (node (lf 6375612447) (lf 101165808025632) (lf 6375612447) (lf 6375612447)) (lf 48933972254741) (lf 3375461) (lf 1130507970007253012)) (node (node (lf 24741897609229) (lf 8781650087062056714310) (lf 24741897609229) (lf 24741897609229)) (lf 1827030) (lf 1409068) (lf 1103478677137915946)) (node (lf 16644513974) (lf 16175177901) (lf 1835104) (lf 8191020976244990836744)))) (node (node (node (node (lf 1409392645) (lf 7969732104954111623176) (lf 1409392645) (lf 1409392645)) (lf 1432179320012849182) (lf 1666396739890462770) (lf 117660227125306)) (node (node (lf 117659959222418) (lf 7969741118750436147220) (lf 117659959222418) (lf 117659959222418)) (lf 1630345) (lf 3227927) (lf 1103472077786349576)) (node (node (lf 11476967587) (lf 1071946878650482724) (lf 11476967587) (lf 11476967587)) (lf 119311441649815) (lf 3449251) (lf 1130494776270176282)) (node (lf 1958079) (lf 15369789603) (lf 117659958689846) (lf 134701986414640))) (node (node (node (lf 1122436) (lf 8781442887394336833544) (lf 1122436) (lf 1122436)) (lf 106115624206496) (lf 9224480056518695862450) (lf 117661435084876)) (node (node (lf 102814874558611) (lf 7969732112650693017622) (lf 102814874558611) (lf 102814874558611)) (lf 182524098199620) (lf 3350935) (lf 1130525561388253192)) (node (node (lf 125355869642884) (lf 8191246172719034187814) (lf 125355869642884) (lf 125355869642884)) (lf 8120967257) (lf 117658213859356) (lf 1130507970812559392)) (node (lf 12550856883) (lf 61029942616103) (lf 123158187999296) (lf 134702925938750))) (node (node (node (lf 2214731789) (lf 6125012663782550487052) (lf 2214731789) (lf 2214731789)) (lf 55531042086981) (lf 2039929) (lf 126458065109076)) (node (node (lf 86322065875085) (lf 1071939182069088278) (lf 86322065875085) (lf 86322065875085)) (lf 1974497) (lf 3539285) (lf 1130525561656688652)) (node (node (lf 7046832137) (lf 108864000032838) (lf 7046832137) (lf 7046832137)) (lf 15101305045) (lf 123155772080156) (lf 1130496976098770982)) (node (lf 135802102669479) (lf 66528037642343) (lf 136353669906516) (lf 134705073422430))) (node (node (node (lf 7748434236364146507923) (lf 675621314945531924) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 117111747289221) (lf 3187075) (lf 136354475212896)) (node (node (lf 4228112407) (lf 6494001601647080685604) (lf 4228112407) (lf 4228112407)) (lf 119311307415701) (lf 3359079) (lf 1130534358286712852)) (node (lf 97318390243469) (lf 1585320401457315872) (lf 8265006130714777223212) (lf 1130511270018580522)) (node (lf 4228341787) (lf 1080994217999302828) (lf 1867876) (lf 6124994647185017716744))))) (node (node (node (node (node (lf 1161964990027153412) (lf 675614717875765256) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 1126002723126591642) (lf 16108085478) (lf 2031736)) (node (node (lf 85771907383428) (lf 828750302298767380) (lf 85771907383428) (lf 85771907383428)) (lf 1468220762757849154) (lf 3482023) (lf 9150666050922397696102)) (node (node (lf 6509830173) (lf 8781397866791225835556) (lf 6509830173) (lf 6509830173)) (lf 9003002017000365523092) (lf 3285391) (lf 1130500273559961622)) (node (lf 1062944631225090188) (lf 15101321377) (lf 9150539918246993887276) (lf 1130534359763107882))) (node (node (node (lf 10000343173) (lf 828753600028393480) (lf 10000343173) (lf 10000343173)) (lf 105565935583414) (lf 2007219) (lf 9150666026733141884986)) (node (node (lf 5972959255) (lf 972878684514615316) (lf 5972959255) (lf 5972959255)) (lf 118760544960648) (lf 3178785) (lf 1130500272620437512)) (node (node (lf 12013887651) (lf 8191147093527231856678) (lf 12013887651) (lf 12013887651)) (lf 9076798001593970114710) (lf 3416479) (lf 1130511268944838682)) (node (lf 62126769446957) (lf 57731139018789) (lf 105565599039546) (lf 138002266783818))) (node (node (node (lf 9887797121270329483268) (lf 7969885227341442498568) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 13356277955) (lf 8121147479) (lf 8486466160781729382484)) (node (node (lf 12483518610) (lf 7305658333195195957270) (lf 12483518610) (lf 12483518610)) (lf 15906480269) (lf 3162439) (lf 1130485979237498892)) (node (node (lf 15503646887) (lf 101166479114282) (lf 15503646887) (lf 15503646887)) (lf 136904298930391) (lf 136349911810076) (lf 134700912672800)) (node (lf 1499191) (lf 131407143526567) (lf 117661435084876) (lf 1130514570432561222))) (node (node (node (lf 1204243) (lf 7969714092754625363980) (lf 1204243) (lf 1204243)) (lf 15369543875) (lf 136905708437720) (lf 9150593984532266614870)) (node (node (lf 990879889489084564) (lf 7969732118148251156512) (lf 990879889489084564) (lf 990879889489084564)) (lf 5704933395) (lf 3440987) (lf 1103472078591655956)) (node (node (lf 12550774955) (lf 118759604682840) (lf 12550774955) (lf 12550774955)) (lf 14832738461) (lf 116559775957036) (lf 1130512369261789222)) (node (lf 9076626847213796245654) (lf 8121098345) (lf 131955757547606) (lf 5534689829625983565832)))) (node (node (node (node (lf 1335443) (lf 7969714090555602108424) (lf 1335443) (lf 1335443)) (lf 532525) (lf 16175194289) (lf 112162400469046)) (node (node (lf 5838921751) (lf 6125057704176870785044) (lf 5838921751) (lf 5838921751)) (lf 15503909063) (lf 3293453) (lf 1130480481410842632)) (node (node (lf 12886220956) (lf 792723701350400036) (lf 12886220956) (lf 12886220956)) (lf 52232775720983) (lf 3482023) (lf 1130514567211335702)) (node (lf 1564849) (lf 1013431976714764448) (lf 123156845821996) (lf 1103490772168654896))) (node (node (node (lf 11074117765) (lf 747672311913824264) (lf 11074117765) (lf 11074117765)) (lf 1441187619047604256) (lf 2023603) (lf 9150593972437638709312)) (node (node (lf 5972860937) (lf 999880488116797460) (lf 5972860937) (lf 5972860937)) (lf 13691871426) (lf 3309863) (lf 1103489669972656136)) (node (node (lf 6778363941) (lf 891813892429758502) (lf 6778363941) (lf 6778363941)) (lf 5973401685) (lf 7527046286976412385308) (lf 137999044902938)) (node (lf 16174817457) (lf 1099008066820260036) (lf 126456320278586) (lf 16845832296))) (node (node (node (lf 112160656171140) (lf 1071931485487693832) (lf 112160656171140) (lf 112160656171140)) (lf 13624729795) (lf 7986667575) (lf 8855446078252865290324)) (node (node (lf 15944730714125) (lf 909828289865531414) (lf 15944730714125) (lf 15944730714125)) (lf 7449731147) (lf 3342663) (lf 1130494775330652172)) (node (node (lf 7046750245) (lf 101166881767472) (lf 7046750245) (lf 7046750245)) (lf 16711885013) (lf 8265006121918684200988) (lf 134702523777060)) (node (lf 11437512784544503578662) (lf 1108016365720846502) (lf 136353133035596) (lf 1130534361642156102))) (node (node (node (lf 10403094675) (lf 1071933684510949388) (lf 10403094675) (lf 10403094675)) (lf 14295867589) (lf 2056379) (lf 131955757547606)) (node (node (lf 2214846491) (lf 7969786161343779700768) (lf 2214846491) (lf 2214846491)) (lf 14295916691) (lf 3440993) (lf 1130496974890811412)) (node (node (lf 1417261) (lf 8191327255104513048646) (lf 1417261) (lf 1417261)) (lf 15034212566) (lf 126455380754476) (lf 134701315325990)) (node (lf 12886417590) (lf 199018181902378) (lf 126458870415456) (lf 6493920521460625080328)))) (node (node (node (node (lf 1089541) (lf 6493992579054663139336) (lf 1089541) (lf 1089541)) (lf 35738356244535) (lf 974931) (lf 7527136375461634375738)) (node (node (lf 14362534034) (lf 7969732111551181389844) (lf 14362534034) (lf 14362534034)) (lf 14564253893) (lf 3260687) (lf 1130488177992351752)) (node (node (lf 2885984291) (lf 101166076461092) (lf 2885984291) (lf 2885984291)) (lf 103367511405016791359471638) (lf 3375481) (lf 1130534358420930582)) (node (lf 1958059) (lf 843875) (lf 102266795671606) (lf 1130522265537675312))) (node (node (node (lf 13221798021) (lf 7969786148149640167432) (lf 13221798021) (lf 13221798021)) (lf 106115288670369) (lf 1859795) (lf 9150666030031676768320)) (node (node (lf 1269787) (lf 720658410730946582) (lf 1269787) (lf 1269787)) (lf 1663170) (lf 3359031) (lf 1103500665089097736)) (node (node (lf 125355869642914) (lf 101166210678822) (lf 125355869642914) (lf 125355869642914)) (lf 66526963769429) (lf 105563585773596) (lf 1130496975696117792)) (node (lf 3959873587) (lf 1099008066820014244) (lf 112163071557696) (lf 1130514569895690302))) (node (node (node (lf 647185) (lf 7305577262904345001996) (lf 647185) (lf 647185)) (lf 15235375299) (lf 16577781975) (lf 9150611997831264501844)) (node (node (lf 88521223397525) (lf 8191327228716233981974) (lf 88521223397525) (lf 88521223397525)) (lf 1843405) (lf 3424597) (lf 1130507969470382092)) (node (node (lf 3288637449) (lf 1071953475720249392) (lf 3288637449) (lf 3288637449)) (lf 190221820510282) (lf 8486466129995403804700) (lf 1103500666968145956)) (node (lf 105015777091751) (lf 9076870067985174806694) (lf 125358553464916) (lf 1130525566756962392))) (node (node (node (lf 12013723795) (lf 6493929535256949604372) (lf 12013723795) (lf 12013723795)) (lf 14295801989) (lf 2007261) (lf 8855473106447699329120)) (node (node (lf 2080595991) (lf 8191327234213792120864) (lf 2080595991) (lf 2080595991)) (lf 1531272257522516036) (lf 3391845) (lf 1130514567077117972)) (node (node (lf 26941055082509) (lf 999910174930747466) (lf 26941055082509) (lf 26941055082509)) (lf 1843297) (lf 100067101294636) (lf 1130500274902138922)) (node (lf 136352328261814) (lf 15906676941) (lf 126459138850916) (lf 666607518621007880)))) (node (node (node (node (lf 2483134469) (lf 8191093033839028895752) (lf 2483134469) (lf 2483134469)) (lf 106115691405495) (lf 2023669) (lf 123157785346106)) (node (node (lf 2214780949) (lf 8191102047635353419796) (lf 2214780949) (lf 2214780949)) (lf 14564253833) (lf 3490073) (lf 1103473177297993736)) (node (node (lf 12013838499) (lf 828755801064947750) (lf 12013838499) (lf 12013838499)) (lf 122609976533143) (lf 3473785) (lf 1130496975293464602)) (node (lf 1071961176731369638) (lf 15504007363) (lf 125356540198966) (lf 138000521297968))) (node (node (node (lf 1155085) (lf 855785093397463048) (lf 1155085) (lf 1155085)) (lf 106115221553312) (lf 2040053) (lf 123158993305676)) (node (node (lf 102265051635858) (lf 8191093041535610290198) (lf 102265051635858) (lf 102265051635858)) (lf 13758980293) (lf 3506497) (lf 134699302060040)) (node (node (lf 1368103) (lf 8191327237512327004198) (lf 1368103) (lf 1368103)) (lf 123709622509781) (lf 123155772080156) (lf 1130512368859136032)) (node (lf 12282388643) (lf 57731273252903) (lf 125357211287616) (lf 138001460822078))) (node (node (node (lf 3288473613) (lf 7305604284502109274124) (lf 3288473613) (lf 3288473613)) (lf 11953868503918561476612) (lf 1693419988264484952) (lf 9150666041026793046100)) (node (node (lf 88521223348365) (lf 6125039693076896153626) (lf 88521223348365) (lf 88521223348365)) (lf 16107962572) (lf 3359063) (lf 1130534357749841932)) (node (node (lf 1333122666856742920) (lf 1071965575314260038) (lf 1333122666856742920) (lf 1333122666856742920)) (lf 15101305037) (lf 126454307012636) (lf 1130500274633703462)) (node (lf 105015642841239) (lf 7584161895) (lf 1736788) (lf 1130534363252768862))) (node (node (node (lf 1220629) (lf 6125012668180596998164) (lf 1220629) (lf 1220629)) (lf 125907840311429) (lf 3195139) (lf 8855473108646722584676)) (node (node (lf 6375596055) (lf 828753601907441700) (lf 6375596055) (lf 6375596055)) (lf 121510330671253) (lf 3457383) (lf 1130488178931875862)) (node (lf 130304007577765) (lf 193520556769312) (lf 9150449846254446313516) (lf 1130512369530224682)) (node (lf 34638576050203) (lf 1957999) (lf 136354877866086) (lf 6493929528659879837704))))) (node (node (node (node (node (lf 1204357) (lf 6051252706886319079432) (lf 1204357) (lf 1204357)) (lf 532539) (lf 202317723713640) (lf 8486340043499488362550)) (node (node (lf 116558702747794) (lf 7305631310497920057364) (lf 116558702747794) (lf 116558702747794)) (lf 1468229558850871362) (lf 3514795) (lf 136354877866086)) (node (node (lf 6510092321) (lf 828759099465662500) (lf 6510092321) (lf 6510092321)) (lf 9003002018649834291348) (lf 3309935) (lf 134702523662358)) (node (lf 1062946280693858444) (lf 123709890961569) (lf 8265105209906579554348) (lf 1103486374122078256))) (node (node (node (lf 11074084997) (lf 7305658325498614562824) (lf 11074084997) (lf 11074084997)) (lf 1581121) (lf 2056439) (lf 131953878499386)) (node (node (lf 5972877321) (lf 101165002719252) (lf 5972877321) (lf 5972877321)) (lf 1663051) (lf 3244321) (lf 138001058430984)) (node (node (lf 15235113123) (lf 792724800862027814) (lf 15235113123) (lf 15235113123)) (lf 1777753) (lf 3383707) (lf 1130512368456482842)) (node (lf 7583834161) (lf 1603338648727339076) (lf 117660227125306) (lf 134704671424600))) (node (node (node (lf 95118293049477) (lf 8191327221019652587528) (lf 95118293049477) (lf 95118293049477)) (lf 13624713411) (lf 8121147447) (lf 9150548947436481200212)) (node (node (lf 1286173) (lf 7969741119849947774998) (lf 1286173) (lf 1286173)) (lf 8707854107422429315212) (lf 3211591) (lf 1130488178260787212)) (node (node (lf 126456052375714) (lf 999892582744703018) (lf 126456052375714) (lf 126456052375714)) (lf 16711885015) (lf 1277980) (lf 1130534359092019232)) (node (lf 34638307680295) (lf 135805726941351) (lf 123158993305676) (lf 1130525565549002822))) (node (node (node (lf 1812111379) (lf 828753600296828940) (lf 1812111379) (lf 1812111379)) (lf 117111747289283) (lf 136905708437688) (lf 125358687682646)) (node (node (lf 990879889489084556) (lf 828753601639006240) (lf 990879889489084556) (lf 990879889489084556)) (lf 712787) (lf 3318163) (lf 1130493676355878932)) (node (node (lf 102815948431523) (lf 122058139566174) (lf 102815948431523) (lf 102815948431523)) (lf 1008927826794610844) (lf 117659287601196) (lf 1130514568285077542)) (node (lf 9076653869361651826838) (lf 7449698347) (lf 136353804124246) (lf 5903624711100845686792)))) (node (node (node (node (lf 1597587) (lf 8191075019440519381000) (lf 1597587) (lf 1597587)) (lf 532509) (lf 16175177905) (lf 125356540198966)) (node (node (lf 10256777044239291965458) (lf 6493992585651732906004) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 127008023044291) (lf 3162383) (lf 1103463281693196296)) (node (node (lf 15033704604) (lf 8781442902787499622436) (lf 15033704604) (lf 15033704604)) (lf 48934106488855) (lf 3359091) (lf 1130522263792844822)) (node (lf 1958065) (lf 1859683) (lf 126455380754476) (lf 1130512369932877872))) (node (node (node (lf 13221601413) (lf 8781397851398063046664) (lf 13221601413) (lf 13221601413)) (lf 106115691389105) (lf 2056419) (lf 8486529200181396406336)) (node (node (lf 5972959241) (lf 6051252714582900473878) (lf 5972959241) (lf 5972959241)) (lf 13691871426) (lf 3408169) (lf 1103490769484300296)) (node (node (lf 125905692565667) (lf 909828290939273254) (lf 125905692565667) (lf 125905692565667)) (lf 66526963769431) (lf 8264916049926136627228) (lf 1130534358689366042)) (node (lf 132504104607917) (lf 1099008066820260004) (lf 131953878499386) (lf 138004682702958))) (node (node (node (lf 112161729912964) (lf 6051198665889813790732) (lf 112161729912964) (lf 112161729912964)) (lf 14161600707) (lf 16712130791) (lf 9150593983432754987092)) (node (node (lf 1946378261) (lf 972878684648833046) (lf 1946378261) (lf 1946378261)) (lf 6375989319) (lf 3391821) (lf 1130496974353940492)) (node (node (lf 3288653833) (lf 1071957878195994672) (lf 3288653833) (lf 3288653833)) (lf 16711950553) (lf 8412580074508629049372) (lf 1130507971080994852)) (node (lf 11437512784544503578646) (lf 1071983720075411622) (lf 1671244) (lf 1130522267282505802))) (node (node (node (lf 12013707411) (lf 5903633724897170210836) (lf 12013707411) (lf 12013707411)) (lf 15369609413) (lf 2056429) (lf 136353804124246)) (node (node (lf 2214846487) (lf 972878685319921696) (lf 2214846487) (lf 2214846487)) (lf 14430134467) (lf 3490145) (lf 1103478675661520916)) (node (node (lf 26941055131685) (lf 972886378143219782) (lf 26941055131685) (lf 26941055131685)) (lf 1835231) (lf 131952938975276) (lf 137999850209318)) (node (lf 136352328261814) (lf 16175177957) (lf 131956428636256) (lf 828743704423596040)))) (node (node (node (node (lf 872488965) (lf 828752500516749320) (lf 872488965) (lf 872488965)) (lf 11732417495893935570974) (lf 811091) (lf 105565599039546)) (node (node (lf 117659959222418) (lf 6494001592850987663380) (lf 117659959222418) (lf 117659959222418)) (lf 13356277897) (lf 3293455) (lf 1103469878763061256)) (node (node (lf 2886000675) (lf 8191327236412815376420) (lf 2886000675) (lf 2886000675)) (lf 122610110881991) (lf 3408249) (lf 1130491477735243802)) (node (lf 1564839) (lf 15504023779) (lf 112162400469046) (lf 1103503966308384816))) (node (node (node (lf 1122313) (lf 8191147077034557440008) (lf 1122313) (lf 1122313)) (lf 106115624272048) (lf 1859763) (lf 136352327729216)) (node (node (lf 3959660571) (lf 6125057705276382412822) (lf 3959660571) (lf 3959660571)) (lf 1679437) (lf 3211583) (lf 1130522262853320712)) (node (node (lf 1026915284114751620) (lf 1071957877524906022) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 6510288981) (lf 112160655638556) (lf 1103478676466827296)) (node (lf 3691405347) (lf 1892455) (lf 116561118134336) (lf 1130522266477199422))) (node (node (node (lf 148439304486928) (lf 7969660049559096819724) (lf 148439304486928) (lf 148439304486928)) (lf 1613893) (lf 16577781943) (lf 8855473099850629562452)) (node (node (lf 88521223397517) (lf 972859989864153110) (lf 88521223397517) (lf 88521223397517)) (lf 1974477) (lf 3473749) (lf 1130512367516958732)) (node (node (lf 7046832165) (lf 972881985465417790) (lf 7046832165) (lf 7046832165)) (lf 190221820510234) (lf 117658213859356) (lf 134701181108260)) (node (lf 105015777091735) (lf 62129454243941) (lf 126458065109076) (lf 134704670769240))) (node (node (node (lf 14161207443) (lf 828744804740546580) (lf 14161207443) (lf 14161207443)) (lf 15369543813) (lf 1941725) (lf 126458870415456)) (node (node (lf 4228112411) (lf 972865487422292000) (lf 4228112411) (lf 4228112411)) (lf 1531272257522515988) (lf 3457381) (lf 134700107366420)) (node (node (lf 97318390292645) (lf 1071967769371410506) (lf 97318390292645) (lf 97318390292645)) (lf 53332690018337) (lf 7084387488397454164012) (lf 138001058709546)) (node (lf 16644571321) (lf 15906676909) (lf 131956697071716) (lf 5903633718300100444168)))) (node (node (node (node (lf 2483200005) (lf 738665112659066888) (lf 2483200005) (lf 2483200005)) (lf 12953575611) (lf 2056437) (lf 8486529196882861523002)) (node (node (lf 1543675913) (lf 747678908983590932) (lf 1543675913) (lf 1543675913)) (lf 1777861) (lf 3522841) (lf 1130494775062216712)) (node (node (lf 15235063971) (lf 828759099599880230) (lf 15235063971) (lf 15235063971)) (lf 9076798002144061571270) (lf 3506553) (lf 1103478676064174106)) (node (lf 1450033) (lf 15504007331) (lf 126456051843126) (lf 1130534360165761072))) (node (node (node (lf 42334217805837) (lf 972878683709308936) (lf 42334217805837) (lf 42334217805837)) (lf 1597507) (lf 2007269) (lf 136353133035596)) (node (node (lf 10470252690) (lf 738672809240461334) (lf 10470252690) (lf 10470252690)) (lf 13758980237) (lf 3547567) (lf 137997836943368)) (node (node (lf 6912663591) (lf 999890383721447462) (lf 6912663591) (lf 6912663591)) (lf 14564384981) (lf 125354795368476) (lf 1130514567882424352)) (node (lf 12282388627) (lf 61029808136231) (lf 126456722931776) (lf 1103512763341062206))) (node (node (node (lf 2214731785) (lf 7969687071156861091852) (lf 2214731785) (lf 2214731785)) (lf 11953940561512599404548) (lf 206716307161192) (lf 131955623329876)) (node (node (lf 121506840682645) (lf 7305631313796454940698) (lf 121506840682645) (lf 121506840682645)) (lf 1728595) (lf 3424599) (lf 1103464382010146836)) (node (node (lf 1400875) (lf 972888582535184458) (lf 1400875) (lf 1400875)) (lf 15101304989) (lf 100067101294636) (lf 134702523793446)) (node (lf 7010591510958326464662) (lf 8121032807) (lf 123159664394326) (lf 134706147213416))) (node (node (node (lf 5704491029) (lf 7305604288900155785236) (lf 5704491029) (lf 5704491029)) (lf 125908377182341) (lf 3227907) (lf 9150621013826612281444)) (node (node (lf 6375858207) (lf 7305658340891777351716) (lf 6375858207) (lf 6375858207)) (lf 9003002018649834406084) (lf 3391851) (lf 1130491477466808342)) (node (lf 792728653582860428) (lf 15101321437) (lf 112161729380396) (lf 1130514568553513002)) (node (lf 1126004372998078634) (lf 7584211047) (lf 1884262) (lf 828744803935240200))))))
set_option maxRecDepth 524288 in
private def p17116 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b541a98a24938f1e0c3678353138d126624c8056945f1c441a9870c945b1c54166870c94571ecc3dc899d06a61ed202ac05514530d4c3c14a27856e0ac2371c6e30e5d27ee4fd87cd05921f4a512c9cf0f69288e11581fd0aed28864e786dc943f0d4c3bf4511859a0b4450f441b8a4a144420d479d829e054c3ce421783fa085a4e3c9cf0efd0b4e16989c6943f1cfc4ce873c8967125c0b184e709651c3e08d870e943b04e450dc11b0305133603589c8897712ec2664a1981ba266a0bcc02d02f2046c0994a13846a07da387c46d02ee05aa35bc70f0d6d281e0fe816286af0b9c1b5835693d70dac33949dd85c60bd23a0c74100ad27664e1806d01d5275e0c381890309123625984e7091926464fe803a818703ac06147418a0a1252387c70f0dfe02bc349470f814e029434c46b78e1e1d0405186b68f97090c1424487890e13623a9c9a906f51b5e36b875c89c7149427145198a3614623a8c72302761c2a269c52509a51cc6085823a8e5311b40b5800d1385036e236806d01b6030a371c71d07ce1ca2370c02700751b2e4c886948d8701b44e1448189021b2c36180c90d8d1b2e06880cb0dc112063718717019a1b2223dc007007500560cf80148087015c4eb84b0802b142c36b89cb0086018c24087310ea6015c247847b09121f2c00a8023004e00a40c9874902921b2c3a882b900891d263a48a070d9d1f2e01d84808ea7120414d86d7032e109c21783d50a1600ec0058023004e27643e5858f056a1d4a398c431084e0b4c168829b0f8e1afe1b9836f07020c8a287c2d1057e0a6c4fd44818dae053c0a886be80ab1dfc4ce877c80871b5c285873114321cc44e5846d0462089408681c5018e010c24089d90096277c15889eb00c2143c34a404380aa0b3416982d11422284c23d84890086263c3e8404385620afc15b8017008512062368231044a07140c989dd054e282c02b8493090212ac0a786a11422282608b83bf028127764ee814f0d6527762368231044a07140c989cb1436277c1f389dc93d7053c349869500d2279c0a783090d2a0dcc4c849dd8e0627ac50489dc9437283c1f3870313d6277406a87030dda027c3504a0f80c201743464753941e1d4a3a4c17502e21d22398c7310462043450bc03b13fa001c4e147318076009c0a487309397075c4e58193142e024c003803b029e1a8250bc093000e003c035803b056a286450b814f0d2128660a78698942f02a41f386b29427123c02b82cd05a2053c508c6b3133a1ac236bc50b032e1b5c0eb81930eb6024c00782b507ce1d9a36bc19714221c0436b80ef01fa284c39946d7832e1c0436b850b142a11b450b8733046208940e289e706120dcc088876b061a0e2c3b44a178146027434f89e90dd5285616682d10ece26743b24a13931e1daa4f3c05713ce023a508c06100ba1a7c4e686cc8daf019403486d68f970eec1df87ca941f05bc0c9877e941b0e2c0884a0b80c201744e7868c8daf270c38d42bf933a0ac415f86d693bb277438e80570926120424d808f06a60c241b987829413064c031806100ba1cd435086cf0462008c02782d50221281e0b786ca940b1d9c1df87c49407273c3664a018e361ca41df899d0e4d265636b831d0db5143e4ca869889e70ea420d850f09e508f6085823c93ff03b406580570086123c290848893fb11c4011802501d127ee16682d10f89120e2668057090612624fcc49300ad27de02b8287092627d628984c893e71e3c4f8c3bf04860a2a4f7c3bf050d0c7618e837293db0b341688791133a1e3a4f5c06500d2270c38e46e78076009401386e693d3009401d49e78936144c24949dd8e3a03d4381450b8a1606343cf450b93ba142c23789e5833e064c0c049e3832e07924efc0d713a927764ee89df0d8127760cb877113ba142c0bd89e1829e1e7a4efc9dd005a00ea4eec50b031a27624edc5230941276623781930305275e291849093ab11b406049d3831a08f24e8c06b0125142e2858197031a1dc43cf8149026a1d62287c5270a1d273e15f82b0939b008c01d44ff8a4a13fa4e4c1d7012504ee23689c8826b04d4004813a939711b40eb82310449272603980c4938f0b3c16587cd133a1f4a285c197031a1dc43cf814f0d82271c01d4485890a142a4e3c46f085e107c01380290765271600580110265270e23680c493830a4c19149bf888209b41b082fe937b0484091843a937710f41a68464890f121c28f446988a610f40f584689373047c00944d586f60b8427684d505ed12d629384b4936f0b8c17b41cf811a073a270c451087a0d1c23244d58a36135224ec48709391346268852709c126d621e846489bb149c26e49b3935e10ea4d8c1ad047526be006800f07410c4e2268331011a0c4a4d6c42f0842262a4d5c45d06f226a628c851b09d9269e21f83ad08ee0bfa4d2c2e105e9268e10089a1832608124cfc06f01090ab612682ac933b093415a499b80d602124ccc085001a04e2102c46d0409047e08e811f0875265e228836c932b263c4c8446b887a11aa4c9c38908f1264635983530d750af612382bc931f0e141b742bd857a0ab24c6c447067611824c5c36508f1262622f83a9130f145c27ac52509e926161ae847893070aa41ac498180f202fa4bfc43508560f444bec199079525ee17582ed00250d561b582e706a9) (ReplayFast.packedGroup 6 0x279c02f805904310e060c4831780021b8a16cc3110cd50506213842f05060f540d28140857f1c54144c09f0df508a6386809f0de9086e1f3870284331d1c4ef86dc834b1e141df875a82831d6c38181c90c2103e607d80ff0e2204ec395405593da1e7a022c3430645005e0c487788003005c000804500be01840d2818d02810116022819700a90116022801706de0dcc01b80f900aa08644c7838104360c7435b421b884e10c43b2878f0646272c3d14219831a015207cc00100aa066c09b4055808a005c1b980010f660c7418b870b014e1eda022c01706de00040228197043602bc0d2404581f2000400b8055026e0b4402284c90a26124c02b80ed0282263c0a7873280ab0864164801706de00040cd80550f69086e1c087b6843303e400b83730612086402b84930a261324142823f04860ad451d42198002005c076819b034b263c39d40f98316000400b818f026e0b4402284c90a26124c02b80ed131e063439d404585a20a0c1b98309008a08fc12182b5140a0a22022c2d101f1000600b800100be016410c8061028201144e781a48433263c36441a5831e263c39f83e70e8d05064c78738808b263c0c48734800300040a080168003005c0008373008a06943e2831d062e086438641a585560002022c36f0592263c1c0873f015e1f3a000c045002e00040d283e70f8a0c743868373062e086605387ce834b000400b82190332069210cc3730f9a00e418b80a70fb1069600b8373061208a40018039031e1e7201cc7cd063a1c52001c0f70071000602280f700ae124c28984c90922148c0fe801706e60c2414284b10942000400180b90422058a022c017008a05061b7805585aa0ac2022c017008a086402a89fb059a0c74516898f01461cfa02ac0f7002e015c2498513099201540c8877f02821df418e870306e60c5c053878080ab086400b80550312069400b821b04531d9418e870106e60c5c053876884370dcc522831d062e053c3ca80a70e09069607b8a3b00ae124c28984c90281015607b80570926144c264877f0eb601543be831d034a1c0a02ac243077e01541454219802e01143e982ab0f0a06443b880f700ae124c28984c902821f3418e8715034b0dcc03481c90612279a0a0c24301f30a1402ac30906e501160cc837300aa011418e8317032a1e040538702808b03e4164804480ab03dc02b84930a26132402a80f906e60c2407b831d032a1d6c01c870281f306543be405586e60c243e58045832a1dfa01cc0690392279a00bca3d007203e402a80170f7206940c68044802f050407b80168283016451840178fba26743e382d100ae123c290848902821e644e780170db505064ce87dd0f8e0b4402b84930a261324255818b0fba1f1c168876b022e0efc0a08289038a072418480990e21015601c87830322015207cc03901f21f420d2c1970ed503e651e80390fba03e40c881a481f328f401c87dd01f206961f3878281f300e402ac76b031201160a78798807328f401c804500aa069407c8059032e289207cc045147a00e402a81a505a603e402b848f0a42122410c81970f12005c5124219831601520d2c0f903fa062c16c82b5047e00440c5815f133a0b4c237846d00ae08a42498495092e144c28284e7099212e4283821b0432273c0c18579057e100414381a50f1d0afe0e283b7028d08a61698057091e1484244879f1442005e0b88a27002d01560228039147a01541148059144a063416c4229947a00e40228055026e0ad411f899d05a603e402b84930a26132415f818d148e290c1df8228857f28f409b8a2b13de1d8a02ac427133a10bc1ea82d301f211b40fe805500ae016415f8a210c460efc5014055884e10bc1ea80f908da125428284b900aa086c311813f0eca0ee43b74055892a141425c8427085e0f5402a877084531b5c3b0405588da188c09f821a808b011402a8191032e1de202ac04500aa064c0c48763029e1e2209bc50b0f8101560228779031a28fa022c039147a0b4c07c846f05620ad415b8011001608fc12380550322062c3bd8775003201844e38057007a123c0c1852109121304022825f0e920e8c09b4055807201540c4822905b3273c5204229947a109c01c899d085e0f5415a800f05620b4c07c846d0862015c24a8505097208a40fd821b0c4607141ff862705b218741b5861b01260c92114c9e10ee1015651e80550f09005e00b804480ab28f42138039133a10bc1ea846d00aa1d6c1df81fb0c4500e61a980390f6a065c0c68a3a80730d4c517877f147a0b4c07c81fd0072062c3c8806100ae125428284b90452086201cca3d06a628bc3bf82d301f2292401c805694930d4c3b3811703fa03e424884950a46141425884b9149128be51e835305a603e40c9819103121ed43b3879100c2015c24884950a46141425084b9149a086c10c81c50392089c1158a2f0e7e043404980c700ca02e2526c353032607ec3da4a4b8fa610bc213846d07aa28143114a4982c6083410c4a3d947a063c0cc8799029e1daa51ec199031e0d4c07c8a3d133a0ac44e782b5047e290416b8405076e290c523c765148b053c3c74a43859e27da520c06100b21b4a51fc775029e1d6a51ec199031e28ee3c88a39829e1d9a51bc6d90306288e0b88a22946b0a14184809494671f7418887149463273c36d4a258f72)) (q (ReplayFast.packedGroup 6 0x1cd411583530f06018c16680f700ae123c29084a5011e1dd439a822b08e2039c02a86ce80b70664001404588e211bc2368025004627f40148481058e0aa42a540438322066409b403d8316000a01cc28d064500664e6818480070064001871b0e4205443964003800600643b1878902a21ef2001c003131e006402181c708de11b403286e1030e01140b54003803208ec07c80f70002000c35987910fa61cfc115806300721f4402d803d06de06942548505092a143c02b405b8e7e11c436c80e700ab032c2a9403980021acc39f80f708da0b4c02b8617091e02dc29084a502120ddc15187ce8007006407c805500b601740018001139a1a62001c0f7000208ac03180030ee21a7c50a836f034a1d04254400380c608ac07b8039059a015c2478521094a000c047c1a506dd000e07b8063059a015c2498513099200041b9830900061a4c18e89f10d6100e6031822b01ee0004360836f06e60c240d284a70952144c282849b092a015c164803900d2023a0d2c3750046042406382d5009901761b480f706de0dcc1ba8309034a1ccc3a385110d92017402b800309261bfc289831d099227c439e41a581ee08ac03181fb0d9a032c0d241fb81ee069406586dd059a000c02b86c5092626542898243077e1324145405b8032016c0e3c9cd00c9016e11d847101ce016c1a9874280b711b411583530db6032c0fd854880ab1d7439c80550f3e0d4c3cc822901ee1b4c02d80570926144c26483730612000c382831d13e5058e0fe84b107ce058c0b886dc826f000436083e70d4103e60ca80438032000402186b30efe07f44e6877f0f2211bc23681830db205c42bc40f18efe1e44237846d146d010e00c8043131e04dc07c80f1139a045e4c7806481e307f407b80f102e201741a982ab0ed6015c08b84b281f3263c07c4137931e28a2021c01908da08ec021875b0eba1ccc0fe822b05520d4c30a876b05aa0dba021c019047604dc1b783750086071c0fe825d139a0004236869904560aa416a861484bb006409b823b06de0dd402182298002273435241c780022734350404381ee11c4237818301ce071c0fe811704520974364817100ba058c155804284bb09740fe847108de11b411582a90c2a097e15082c684bb0004236869914461a32114c1fd000211b435287390da6016c065852b02e60aa415589ff00361b9a0e3c0f70eea1b3c39a80cb00ba08ac0d2c10909520aac3a04137803208ec03289cd08de11b40c18a2901f20d4c3a18a230db503e61a9879881e30d4c36d401983120062022c0090075006600c818f0dc603dc3da81370ef1006600c818f0dc603e4078804500020a6c35540458866109c0f4846d03fa01143b3870d03921822022c29b008903c607c818f038e109c0c7842f07aa03e43718433003207a423681fd01e21d9c38687d3140a072430340f181f2063c371801901e2109c21886be808b000402240f9831e1b8c2198427003207a400086a10ef21d6c38181c9053610bc213846d0efa0f540d281fb0c0d019600086ca803300640c786e301f20a6c03242199322043207cc0f9038f1ed409bc3e7026d03e60fe80f91495050616d836e81f307f4078836f07ce109c21783d508da1dc43e687e1077a0aa416a861881e30f9c1a987dc80cb0004359804587ce1b0200cc019131e1c7450f878280331dfc0c78785059a0004350871d0e6a006402b805b139a1b3a00cc785059a124c28984c914520c741b9877d0612090c0d2828a800300040cb804508da08a40328018808b00040cb8065000203c40c9819b04ba142c02283e7147103c6000819303360c5a032c18d0001005e3bc83e7033204da000c01700021d44391846d018a01b404f86f2802f005c0008219133a01940cc814101e203e41b781c702760e1438b4141933a0004236814108da097c11480010e421bf4397806105a2015c249851309920ad411f828506120c441b9872a84bf000409d87210e5e018416880570926144c26482b5001e08fc51a4229818a086e00782b4843308640328191062e11b4062806d027608a410c806503220c5c23680c500da04ec0c8821b04be0f9c144425f813e1bb210dc21b0e2909763c8877507ce1e7a10cc19900c9023e0e4808e80cb005c00c813b08da03140368065002e1e720e5c3090521071e0008427086203ec07880f90dfe0dcc1b7838306450196380809f0dd5011623680c500da04ec032401980021c840a7871a802f0004236818f00321c8c09b80c5001e005c1f382b50f69005e00b8019831600042368019008a26740a0c2b50e4e003c0624045831e0e040c4846d018a01b409d8045045211b4062806d02760f9c032c6ed013e1c0a022c46d018a01b409d82be8033063c000806506e60c2402282a705620ad415b800f047e091c4e187250e5e1c6c500801905a20a2c26284c70996148429184e7098211f4256825f04ba062400083930e3a045c504800502a6052c0e581c705ca13ca022c06506e60dbc141818f084e10c40a0813b00890506000871b062e1c3c0a5871880cb063c00080f900ca0a9c15a800f047e270c3978a0105a20a1c26485130926015c02c89cf0d8d0196213818f085e0a0c1ea8433086227ec1c0813b03d20c940c4814100ca0f9c50287d105b21c32032c46d018a019409d800101f21c5451987710392) (ReplayFast.packedGroup 6 0x74236dc0730125038e01580e28db306ec0f046d7867e03c2257c0f1093710ac4da415d82ba126c27a84ae8dab0034003813883a307440a346d38232051a1d6c3ad08c112ce20584b308c51b3e4b0896907ce251218ac32b05c20c52362c2110ae1132e36284cb11c11b361ad816e8d97115c1cb83ca8d830e7c00946958d2a053c36046c98a5204b429f46a786be1a9a327c32d06620ccc32746c786c2036a192c423083a0c92362c0d10192217a25ec22709791b060a58908857f0d7415f46bf82c61aee21a80da8d6f0d8417480da8d67147423146b1887210b419246ab888a1182353c3f308f118361cb81a487a7183441643cf87a610a41e746a58d4a237c06688628d4b0344064885c8d430fbc0b1469f88a607ac0614699861e22da34ac8ff02aa2482349c149029620d2348c8bb1036028c472468d829e02b444746278ffa02843f6461d918e028c474461b813a1ffa30cc619014602a443b4619910a027c458461782a622b230ac615127e24ec1dc89408c2b18544b883bb12e518561de83bf12f118360a488388c1313a4189460791d6203c0a988f88c03228c3f68153112d15de0a7814b120d154e1fb81368a970e5c1e844e989ba13a22a4c36301e114b6005801112f603e2295c247055d095612a843a8a4f002404245258a7e01fc2ea45239126225418788708a4311b423c451b85d2116421d451385220a92288c34d137d143e1c983a68a1b11dc07380e50056013a285c39702c5141e22c831e87d30ffc1ca83e88a0b0fe402581828a07099413b8012811f001c04744fd805e014a27dc13f126913de03f82f689e7113c06144f184320bd2277c3ef08f113ae154835489cf0d24078403988aa00e226fc35b067a119226cc393075113561f2845e889b0aa41f441cf889a073a17bc2e1065a0bda267c2a907d9132e0668864824f00bc0274125824a049c21d44c986d6131627184eb06f5130e0ad893489830e4c4c444bf930e117a25cc3ad07d512de20484b3890a147207ac031011101a607a8069017112c601a8012895b0e74255c45708750a1e16883b9050d026e039809a895308e406f8478894f08740dd805a894b12941f283e10bf1129630083e30bed12860268182893f0ca426a449b87220ea224bc35b01e1022e22980c2810f022c0038086892b09b407d4493887a26d4248c42708f1123e21a8162891726d421481a4882f134c27a83a7082e0bd2244c43f08f1120622c81e288ff09cc23ec2e901f1119e13980fa88cb0ba40b7441f84f20422200c10b04710f562758378876f09cc4d343b58736004a1d9c10706f90ec61cd839900250ebe0d7823a875b1464280438387260fb21acc2e306b10e06003813286ef00bc026431d887e04e218bc35f01d50c1e011804c860b0fe416340bd80da035405e430384660442180c38708f10bfe1d0843a85cb0d8416cc44108f10b4e1b1847884a30944127843a85870b0c070804c859b00c44cd42cb88f62722164c40f08f10afe1f8847885570cfc17489be853b090414240e381c60b0c026428b887a11e2125c26f07ea26b40b142498496092421d41e7812a11640f041df83be10b40f342898062266212fc46d1345097601881328487146c26f422b8a4a133a002c513000908a625f849e844f13c4277421989e2136210bc50d0a05080e28684fc8403143427b41ff8a4e13ea0fdc5230985001623f8004838f00c44cf41a5887e0eba0b8c46d040105be220830082c710fc1d64137887e0ed208bc43f0761042621f83b281f7110418340f988820c0a078c44105fd036e2208304818710f423340b788da080a02dc46d03fd00060008a1080af113c4da405580021aea022c0010d49010e0008698807b0004349401b80021a4200bc0010d29000e02a87a5000601543d0400380aa000c0c881990089000e0018433084e04ec02a81e300b6005c00d89df08e211bc01e825f0085005e0018055002e017202ac05b000600042368055018a001c01d86b30d56006e4ea80d5018e277c09d80010d4a1a4c507868d0d2203ec00d80b70082122c291849100ae0b2c4c786ba816f00040b681710e521a8202ac0030002015402d80b7032208ec00180170276000435286930d3208ac061809d0d21030e00086a10d4a11bc23680db0d1a060c0b881f90aed02de001813b0866109c0f4805b047607b2047c00f0501016e0c4800308da0314003805a807b00f4384405d80021a9a02dc03b00021acc35083e7031e1b0202ac0170d5501163bb83e70f5d010e154860c807b07243b0401788e211b401d89cd000e009406140038006064400b81990dc5005e00b800303161e2400086ab03221de43da847108de1b8401d874f0302009401189fd005205bc37986d500861ec200bc01700aa086402a804503fa000c0c8803d01ee11bc2368227046e1b8401d81810012009401189fd00b601740e28217096e148c04787910dea1b643a480cd0a55023e1f3879f0eb204540b1405d883e10bc21381f3028e119414e83ca80ab045c00b40458006064401e80010d421dfc3ba847108de1b8401d8181004a008c4fe80290dda1b3c3a4877b00870b1c06682b90a59005e00181910086005c3da4043807a08ec00181910002010c359873f139a03c2021c003007a010c02d805503fa011401d4055847606443c281910eea))) (q (q (ReplayFast.packedGroup 6 0x158230cc6191016186c3f748eb88da0ada268c45509a11cd61f781a48a0300d40b1421b84361cd208ec437023a14021c0c00d070123a64ec80e691c30acc1cc8247021122de10485728fe322dc44487f1014621e246fc1af030d22de4068803015222ca406c09d013e2032388c2b5000518a638885c28c2718a410a861283cf079c0ef483188ae163421d45779062205c2bb88fc915b01dc21d483788b213422c6c1bd106d16262c6836b0b1120c64568830906f06fc009482b906e24940ad882a906f05440a98836915b05540a48824914711ac449c45303d921c64b683bd12792196421894d029e24d2431c45905e206fc21d485f86c625ec009808102dd141e283845910bb10e40f04831923e15dc418407180660222037c06f00e210ea228c451123e054c418430586ca0c1241cc1f703c120b603680e6901f1ec422f445182a2056c41242b786be11e210bc2b7042e110422843fb82be0a9c1f642b785b602da10bc0b705b611b405b835f042e109423c83fb056e203a10bc5dd016e085c407c2d50b9d1ed605b810b094e08743da47e1811a233a3eec4570799114605b835f08da1f3c22847d983da030a228c3fb08f10d16228834513691f4e096856484ab114c12a47d1889e09523e7c2d5016d08061b1816e816f080405b85fa8f970cbc32143a98ae6168c22383a88f2b098c00946c188aa10ec1cec39d0d81080610085f2898b099c06d4201898a0cec2b98393098a04b41f182008ee304b43ca43a987261dc2100c2010751160619783350b01119619f84648ee30f8c3b846b38336065c1e744c5898a1812100c2010d651e561f1878988ba261c26c476783761df436c44c5898a17ca0d9c1b30cf1131627080b70bf60db43b580b70e561d9c2628099026a22f43c2c12d0ae513162f4808d0b450fc61b283f086ab0cc426283548eb7027c46543c387fe17fa1c1c39508960ffc09f83c285770aa415d42f58eb616f210bc2a904b6277417a84d7016a085c1c1820484a30944148476386de0c82304c02b011114060b1803502650fa6221850107d112be1f281a709650f5603b809685c718241bc40b78be61e2405b876b095e1d9c270872b0bba0b8c2e785e90b460aa41ea47478346102a39ec2ef087514661f281a30965139605a87b687ab1e141aa43ad85ce0dac18943598322075402d41c385520fa20e0c277022d06ce1ff8676827b0e5c22a828d0f9e0f4205bc0b70c0903661cb87ca816f1e242f9876b03860cd406c85cf0552180c1ea85e9075a17fc1468455016e0e5c1e884e503221464253873c816f0cd41d685ff08aa0a341ac80b50ec61d3c2d1844707a204f40c8873d040a02dc28a81b30e8d036621f83ef0a4203642d181c1016a0d6427285191319070e25785dc83830fbc12f87950382070c28147c188aa1f0206cc74f043a036425347cf83321c9a3e6c397022d1f2e14687268f8f0fbc30647c587de04da3e0c28d07a10d661ac87bd8552173a3dcc04f01d11ede171898281b303643dac189047512ae21f8397095512e625c845e8f67070402d47b1888617fa3d7c565041a16da3d2c79f00b51e8e22384430c2112be13984ae87d70e541ff83ea8e1b111c222859a895f1c341b184ae8e570dac2f4470d86c61e6439587890c0a177c30183e50e19177e19d83330bbd1c3630285f30e1a145c27185cf09d713ac2f447a182e21e7e0e081c30025039608880e48f3b0aa41ea42c7856a0b1a277c43f09dd1b5e17483630dad12be1a684ae87ab0dac1ea83548f330ba436b473f86c610d41cd83990e7e036a3cac76302c51cae1b183ef0e551e460cc83d08e470fd4391478f823e04ca3c4c43f08da0fd44c5478589ca090c18943f187e20a2a3c1c18b08211e0622b839f08751dfe2b982110a8d1df60c8805a8ef70fcc29046c58d8a15123a8c98708b913e61f7850a897f12fc28744f189e213e23a4c7490ea11de6236898a8eef057c102477584b6105a3b8c12d13111dbe16b85ce8ed715cc10685c28ed3107421083ca8a73159410885388707057c1c14219843213e23b3c1bb094e087422981eb032207823b2c2110a6117b6108853e83ff07fc28a43b5866a17b213ec137034a09f41da4763886e097a3aec45113691d6e106856a8eb3023426d822901610c7e22a828d063d1d46294820d0a6909561a789b484a7094c12a466386560cd43314749841e1d223a7c1bb043a05c23a4c2110ac50be6016804c8433086417c4747842612d40e6474384b626923a0c3610882148239fc08100251cf64c685a28e7701b40424739840e16b239ac0f50e67031407445018a02146426a472f83ee1d32396c00f00160222395c46d09111ca610c84f8875b110c1d683e88e4f11541e54725886a10a418f472384de142a1eac4e307a91c8603980be8e3b095c285471b8026070c268c2f108750bd6171835909a20bd238cc03502711c5e00581388e2b0df44d484628e23081c2d9470f87fe196a386c45d088a17a2385c547041e170a382c27d0e0704c408447018a7a083c2dd46ff8a2e117237ec5bd041e14fa37dc539041e16da37ac19508211bce14c83ce8ddb16bc10585428dd7111c2d146e7821e08ea28dc51b0dc7083c10385328dbb07bc3d3451b8a6a082c2d244fb87be13ea18ac4450629139e220851a83a30d6c27341218242) (ReplayFast.packedGroup 6 0x130a262c361098912561b08494932306bc4c84971861625c223fc33f08fd237e1f988de9373037441744df85d2137a406c19b00051e06050880c849f06f43c04245848a093c06d4779806226e220bc25b066a105a10ac3f305a5073e10a81ce8ea7112c05b45118a2210ac4dd444b87f21de20e6c44b03991aae3a986aa935b0fcc0d788ad11bd25f61cb897d0a9504a60a18128839f06d40e749ab93a610024d0c72102e112de25b845e912708840f947a18f3e26843d047e188d6224c4da474387f21482394c3330fc11a2612d87430e520e9a343c68707fe1a220f3c4550645024e0f3809293530b6c1a8498d84de1a824c5c36101e125360cb805a87070f741c141e393c6078a482c8e71186028c41248fb834e2532467c4b1079922b609a813907e6286a43ec3190131149e32183a1135e149a43bc26f10b515ee108820f0af521be2a0807f0bad21960ca819b00b521660b18399058d20be015804c850f0a1c16884829027204c4a1891b02962132409c813105e056448248558e9e129c10e8073032207a2429c25b074d09ee13d86c683830e5c0e047ff851a152a332c3f9030d191e0c889268c87003c00580848c83193c3238339067619021dac3b50c850d561b583548c8f193c332864f066e191a336c36b0cd918de0dd86368fdf233c3f78877015a1ffa3f7c0a701421fba428c1af046d213e136887c8fc70fdc0844633885210ac1db4631841a161a248c41d092116a610485a88c4311b416944b1886e10a40f043c7823212c20a9c1530c420f1a0a9c85310b218840a987e2805300a401d41538316054c42843c78fc6056c42c43c5878a0f1a310c62110b21b8442781570316214a310c62110a101d603a88ac89630924258462190b20534370884e8b4b082410685a48c2318cc31182150c21183e3078631042a1882421c0a7015a02bc4374585931a1612411c52900fe1592143c241050d1cbe187810c8dbb00d41404659887a1cba2f8c43d0db90ca6086843d088217c4194832f0bb517c621e8659065617c2240c1f70901205e40b8915126a052c42148179046054c0a68816904723f40ac882488a31144432481580fe151a409c14d02a62082300c60110261fd40a7889e902723ec0a887ea87a70f4c411885510260f4c41188551029208e1e9815702b20534411481382a2204a265c29302c5032e26580ca891f09cc24781d0930f09cc3cc446786b60d2423348fb82a6056c44b486187f2262a1e5c42d086e0f2a42ac15302b6056447d40cd819a2182352c6a510a909f61fa827c892b0d3424a495987ea058a3a8c7510a1d12261fb84888e070fdc13f87028fa701340c2465d87ee1482329c18b079917e60b2805a8bcf083c29d410d8bce02ac3a285e70bf20ce419d80ad015601f421f844108e6194c4e686e112b2196432e8525021a248422087d28cb311042e94653815a179c35e45f9815a02ac21e84410bf2196432985da92b31b843ab465980fa19722fcc6590bf1197621e865d03ee1eaa32ec10b062e273434b4659887a0ce403f85448ca710f4325c3370be1190e19d864a8bf310f422085da8bcf17e42f3843d0882190c32345e7887a0ce42f345f9887e10f42fc83d907c6194c252841d084226a2329c43d0bf9194620184108bf310fc21e85f9067210fc210841d087a110432c865507be0f943288959130e194a32cc421083a10f422083d907c60f8432c865d13530a344c3c4030795256621f8441051a1942321c43f08820f8c321492788ae07a23c1c1990f05072649a88d30392256225cc39507fe0f6c25c490d87fe101a169c44105a5105e20b86fe92070fdc0d2483786c209e4078481f906e004a0e6c13f03990f4e48183d3103d240e481814f02962432481c90302aa249a222c44506d626aa483c35f017d22261b189868047008c02742478e22091c00144df89be0d6c19e8887806603c226ac44709a9216e1fa813681a30d8c06d40c981a2032442d46698cd20cb432c485d88562172440c87f122a25340a4893490ff21fc0ab814d123d21fe483815111f921f61b080fa90af0d2c4da485590fa2152342c68510a1032e42b88810196222243ec887019621fa342c87d0196220a33fc6850cfd269e09685f88f1f1674096855e8d0b0f7c1f183e50cf91a0e013878e8cff1a1434183dd0cfd1a161ec83e10d09232e4d380af0146232a4d3c9a90ff925b64d380af12d926a60528834934f206c05287f893470034042499f86b60b624cec189094e07ca4cdc3f702c52666039809481130094044424d849a0a424cac1070206156a4c8c3f30301263e03580968b170dac1bd4487934a121c35545858b0a0cdc2c5498d86760ce42c1498792f603c24adc2f106450efe1df83bb12b525ce0b280b683b7048414882510022076c0a34971859e0a724b6c0a31175251613983f70a1507360da81cc928309cc3504811813e0274408493f87e606bc20846bb87ee1aec084493b87de23e6139850a860b012c182470587f21c1220fc3f5083d1a361fb88f8874b01ac04a426182961a3200fc01f04820e941798260924b23ac05b48cf914a20fc04f88ce924306a40c348378b1a20da135c39904d6058a1e3c3c708750c5e085831691ff115c1e848f9873604bc0d24637837e0312309c6130c6d202e15880028e7b116439e461b840e)) (q (ReplayFast.packedGroup 6 0x79411283df0c2224a40a88948819b16040f2845b141e0b6c2c080cd03ca116c0f783c50806198c0f285810d1a051c4e7840d08b607940f7858103361cfc1ef84510c220a8c4ab44038b0206ac20144a1801e001c39f80bb0f410f1645b843f07e60e5c27c84cb05420f2c4bf84a1081a0f1422844a187e62822066c58103ca116c50780cd0be9100e2c083f3082103362c081ab0b02128420180cc8c9306544f740cd85b60fcc3428649051a0332342c3f303ca116c0f7887f0dc21a1430782251292056c41e46858dc20b6c1f988a5027204643798684914b00244b989ee90ff06040c8887e907f1ce42df44a18b021284393c7270e151286250883f05b6079422d81f50c920d441f180870a4a229241fc1e50b02116c507473f801e001c0b287a48e4f273c00383f3035e24fc16b804d0e311a164a5815b107d12862c0868503ca116c0f983f3139e001c250803b0d1a051c0d5845089431ffc391819103161282342c5810bea0a341f981ab0806033639383cf073e06444f740c98d0a032406688dc84ff0fbc1b1894104e609fc39f458185b6160232dc3390cb522de217805d05421a822c0c58107be281a2c0c2db0b011f1e05b85a48b5722dc2d945838b2a08242af45818efe02dc2c0893b0b55160616d877f016e079450a83ef09f21f1c12b82770266160c3ff89dd0b02287e10485b293bb1c34230851709a627742ee4a158efe02dc2d5461b83160f3a2d5c3e30ad716ac104856a8b4b169430d85628c1f07941f1860e9423084410585608fff11543ff426b84f209aa4d7c9af03010b961fc82e48adf15bc434c2090b5d1f3e22087ce82c30dac333403f8552058401f88688a8715bc1088542941310440c58a08941f07cc4284a0985260f3a4acc10b016d09a61348958936306444d8473d805a00c407546bf80260ec439e426b86c60fd435f885b010209aa503c56d041208442d680b70a81193619c833b0c9907960f289ab87ca180a03ac58d0266050c1cb8457087e01d41e6497d88ae25f22a5c39708ae10fc146881f0286152a4bec7cd052625f2360c19b03c119d608b8137086a1b0232bc3e507be19d419a8656924f256435f8429086e0e940f148e586ce148203ac457033601d4493427f800e09fc472826b84d610fc0b18435085e10a44d548ed933223b2501c5030762058a0f2c1e5140528164fd837894070f7c2ff4a01835a0f4a4ffc09103d127862dc82070b4d26c60c5818083cb07941cb8457080605141e649af85f2060a4b1c45905d20c7a472c137034a09fc1d8411d886e04740d24851927e066c428464586720ccc3224863935e218a42fc33f11dd19c6131885e8c3f0f8c1ef861e8a9f153c1f1833b0ce1153e230851f044e0f8c338854f06f9163e2c782090c4507960f285f587c60f7c2fa467187be19c2331c3df076919460d6865083cb07944b1821d094e198c0c487310f95198e4b181e511ca198c10e80b7021e26c24b1c8e503ca198c1108457035a100c0a2819d079a0e7c0b546478376087405b86468f9706ec10e86478e9e129c39086468cc7100c49f431f888210ec238816e83cb239420188e512c6116c18f81f7028a115c1e683cf13c210d40f2809500d61bcc14980f8863f0ba419f8141063d192633183e30f961922331c3e30cc5258e0a2896313fe28041b84963940627fc22d864106a207dc4fd896294070514500c8e5051a100c1e749ff85b623924f7c18113de060a4f9c0910109221e443816e939711dc20849ab8ef2036a4d0c9a103d1233e22b818d031e233a4c5c14311fd25b604089f291db01ac06548e588b61292360c47701e10bbe17786c09197087c3d248c184ae22be19e89ca900f07cc40348a180960d940734807821626aa3eec215016d1f3e17486c08e3306540c146ff92da1bfc47280a7115d1bfe4b688068d57232c47644f1823e1c62246c6db01c910561b586aa874f1d0c3e741d783ae0262133c3f90515061612d84170826105427883a682e71dd437f411587f2012c0c2404184ce262a00ec01d02e60454020848d140d11160a187dc80eb01d404a432f865e111244bc917108e052c49e488f809a26b210cc33900fe08623f6c8970fda052c447475b8eb6228242bc7fb02921fe2332c14b11810d2e42b834b08561b321edc3db0cc922ce04688b28ccb110c25ec3ff096d121e0258664845b12f4116432b8656121a17dc35111dd01c617d807092df235c188896e8bdb0554414442d8bda15aa1e5c437085a0f440cc83ca8d7f0fd413c83610d7d27f613789588f7301e43dc4587936a10a408b43b7885210ac1a683b68b070e6c08c81a48b0316042c3832b0b0527ee39585f291f70f9447d41a18342069c2c849f786920d6c07d49f392f6036a40fc73d103d0b4616889f693e309cc09c44b9888612e24f7c02d027127b6105854493cf17a419585dc8c97192c33047a18f4208924e7c3f7139e1a34281421984b6086442949e1885a10dc1e649df80960fe416349d985da021241bc837086a107a4eac335136d274e19f80868fcb02943f249cf939e058a40ac8150bb901ee048807a939f0ec4098813693970ba424b45db8a8a01fc2ed48b59116204445a462f886e078a2a7c107020a153a30fc61f040e18ba4e3c1950799270e2d3820b0a7521560df8854842f0e8c10b44c3829e) (ReplayFast.packedGroup 6 0x7c631882730dae083c106852e804300140e7833b066601a412c828306c61532002c447019a117c28b84f5042e00840e78327042e0ccc0fa85e7018e116c0f882d50009085e034864483eb073c19d833300d203342dd844708be145c27a85b9115e095c28782f480d301a40e783390df607d40e7833300d2085c15f82df87ee123a15fc447019a117c28b84f50bce22bc12b850f0df9085e0fa81cf0666085c12cc35b130e16e210bc1f5039e0ccc0668447042d07d60e7833b0e0201a60e7806903730ce42ee41b786760ce42e94069839e0c9c1b18069036a09cc23381d1010610d4444812f0fc506d64c385de80d30d8c0e78333088e033422f851709ea116c0f880c7064e0afc16a8021000b111c06680050bc206d40fa40218d6622ba002c447019a117c28b84e307be17842e2839303ea12fc4c48419037206dc12b802104b2074400282eb09460acc154898300d2233215fc33b088e117c28b84f5064e177c17480f104ae143c2f54283930e18aa10bc5bd0b72230425f41f588be145c1c984bf0836095c16f41cf8b46073c3a485c307f6073c15f80cd07ee111c22e851d090a080c22d81f5034e0e0c107840907fa1504285896511f60a5430d41cf8b860fec10b82bf019a111c22e851d090a080c0d3838308120ff4066844708ba145426e84b50bfe04f42ee85e9039e02342d9831505060f2c1e24217842e116c0fa85c307e60fec0d3841503620d244a54415819a111c22e82bf07f614741018383080725142ff43fb842e180a1f9c5c3095e0afc10b864507ee188420142bf8e1617ec066844708ba145c27f82bf07f61a1406684470bba05cc2e742bf857e0334223845d0a2e13fc34283fa857f0334223845d08b607d415f851709ea143c12b88af0a66192216fc2df03a10afe22d80cd03ea0afc08983f30b6a021c08985bb0a6a04142db807f11090fce15f83f308b607d4089899510be15821f9c11308b607d429a85bb020a23bc19f83f30b710afe15f8217019a191420a84af019a111c22e851709fe17642fb81730d0a172a20ac6f3095e105215fc0cd057e0334223845d0a2e13d42b184ff091a16f43428416891b198c2de42bf88b607d41b18965067e1234469808d0b71085e16d82bf019a085c22d81f5022623cc4b284a10af6265429b457b927604f41a8453788b607d42bd42bf842e0fbc21f845b03ea033415f88eb0b4a10fc3d686a689f7020c04083b0857f1914066821708b607d415f85370b7e128422d896506a204f436984fb0e7116fe22d82170a6e03340fa84a1019a085c22d81f512ca0d4409e857b8da613ec2df453786c613e44e782730d1a04c44b642bf857e085a250c96505f70a7c3e242bf8942273a10bc5fb0b86033422d81f5042e0bec2bd845b088e171c10786e30df611b40b98537068617c415f45c783ea044c2dac99511e515ee066844708ba145c27a850f04ae22bc089899510bd0bee2bd85c305f6085c22d81f50ea20334223845d0a2e13fc34285b50ba605cc2e345b5819a111c22e851f044e0eca17dc217019a111c22e851709ea143c12b86d6842f170c10b85b5088e083c17d808d0a750bee22d81f505f6033410786e30df61c1c2368173057e14da17dc113132a0bea2dac4410ac20d6c371877b0e91158622d81f5022626542f383f3811a026445842178b860334223845d0a2a12d428b83f30cd2198c2da82170ac116d622d81f5135216d2383c0990e0d198e22380cd08ba145c334845b06a2198a334c6690ba1198e22d81f50cc50fce066844708ba145c27a850f04ae1c241f983fa8ac3073c3b8856087e70fcc38d470986c6116c0fa83fb091a17a4046870904291dd603f88a68ea30d0c2dac5f10f521a9a20bc50f04ae111c36b85bb0b6a105c2db45638b7a136409685628e37267c21881d08de7111c22e851709ea0d8c3cc86b384ae143c2fd46858f120e4c3a8812b04ae0452334c4ff019a1e241c987510eea04ac12b85c5022a085c4f0466381321ca2324c34903a20bac159895f05521712322c7c70e91187e0c588ce830b0cd40c243a786ca0e9a13ec26904f911161cf84448c2311c44744269873209a2262c2eb0989183e236871a8beb0fd442c45ef8c8a19a2246c98f091915ee17a83fb842e169208ac11507f60c122a6c57b0a991706005804900660b1a2d7c09f11ad16061a88964819b03344d5456f82160d7c4168316887711dc237843b00de1ee2299c34907be1ca2294c0b70add0fb63bb83ec882b17bc2f281070829100e2e082070b5d05ee0bd804e87bf025c4c782ed0d990f3e5088529041214ca1e2c3cf0d661df216cc3330bc903361e280cd0b020fcc16b82d9127e0b4c158880c85b30b6406683c504fe0b6c30f846d0fb90f162c081e508b6283c2c081ab07be079422d81ef08060b6436983c48a9f0cfc23e4403819a100c27cc2730f89100e0f282d90f460b6c2a742d985ae160406681e508b6100c27c836305b20ac40f9800310a2089216cc3f305b113e616b80cd0b020fcc47c84f9035e24fc3248009111d13e62c081ab03ca160406683f311f2116c0f782d70bea13e207dc275006203ea2fac2f907e626bc4568191004e114227cc1e50806160411280cd07e623e4307845b03de25240ab891088070b6c066846d0fba0f7e2c081ab05ae0fcc0b289ae878b)))) (q (q (q (ReplayFast.packedGroup 6 0x2cc24781e2816708640f180b304e60caa059c20f0166049c0c980cd08b6101432683b503ee0afa093c20f03c60fdc0598127019a116c0ef87e3136210dc21481f7039e27940f041df83c602cc22d8193019a049c13b890303be0ec2107c1e3032602cc093845b0e6a273c21482d9041e190216cc19303c6273c39a80b3024e033422d81df8852077c0fb80910b01078e0c980b30c8906d604881e283270b64059845b024e240c1fb81f71362064c0da84b085b30b6410c835f016610fc32e876a85b302cc2d242b78c72269431d421981661c2a107c09103bf07dc31741b5831a0602059c12712fa06d413980b3022e10d427d80d0839f118c28e8485043106d609382210166077c1fb820f036a06bc0cf80cd039e06d40ef80cd035e118c28e8485033e08662058602841f10fc23382b6836b02cc0ef83f70302061c22d87310322273409381b506a219041be41b587ee069422c843713fe06d20efc1270442077c059844708b610044ce85aa839f073c1da84bd0c99077e0598731088d02ce0598221024d02ce0598273024e077c2a984a1079d077e05982730aa60bdc09383cf037608620afc4a70e9e06440ef40b38166116c107815f027a190215fc3ff12d1057e10782bf01660ce40af819f07060c020afc1cf07e6145c27f83f70c9a0ed40c0815f07d50afe10783e911be0ce2107c12705b20afc10782f6860f11641dd420f833e033405984630a3a1214093830707ee10fc472820e87070fdc21f88e4860f118c28b84ff079e129c2a1815f07d6281a17bc0b30dcd0afe093843f07de0fa446f83cf035a0afa107c40b0dd902ce0938221041e049c05982d9872e240c24640b3824e02cc17b819f05b60b64180c6ed07b6196a16cc45b0376129c0af81911342116416c84b90bdd0bde05982db05ee0fdc0c0815f07050bde19c80b38166083e13981d1086a1f8c21584d5024d02ce17b83f70c1a02cc0d7819f024e0334180821d0f62117428e86ed090a10241ff8307041d0c0617b83f7016618340d7819f06021bb41ed84558aba0c1e10586228603049c17b81bb094e06444d0842912050bde0598127079e062425340b3824e10fc05982f707ee2384110823b00060c0217bc2db01660d0c09380cd091a150c29c83cf08c6129c28b851d02be12e4269848510de0bdc22a8554816702cc1fb8181030e0644183837c8167049c26e82db019a021c05987cd09fa254c48c88ab10d605d441140b3824e03341e782370476118c0dd84a706b2040428f815f093a021c2a184b910de225444d814b0165137610e83ce89ab0f3c268c74f10aa02fa25bc35b0e9e260436688870e7512be1b1800701061cca251c003045e0172250c46d037608743b384a10852139a250c1bb043a129c0c883ba83bf1c840ef448d8f960f3a094c1bd0251064e0c88903032612c215fc46d043a0afc11d446791c2000a201c51d090a100c2944127824e168a201c90d140d0cae1b187e309f61aea0dac3f70762011c490412788ce049c0da860303fe100a0dac127065612342508363036912861958467024e123429481ff04e61f3428c856c891b0cac002845b100d049e233812707ee183430181ff0bfd049e1958127088f02dc2d54127865600140668127000a042c223845f0a2e138c2e785dd09ca1432093c10b087e0adc2178109024e1842233c00508ce26440ca893e88cf0cac1f7843f124a16aa1f6c5a90ad10fa61bb87c48657001419587c506ee237c3bf432b8c060cac2988597091a0aa424783e90b3d0cae2338447065607fc1f687cd0a810fb6066845f0a2e13fc271820b04221f342e485ad0ada1f8c1c784370f6e0aa405a83ec891f0fdc306432b88ce07fc2a38257065608442ff860d07ee04f42b3446788ce14e40ff83f70c1a175a246c2110abd119e139855308ce09cc27c848f0f9a1232247c7650abd12362a181ff140d119e13983490ce91186230853c86730ce429c4461842215a222ac211121a15b220dc4550c1d0e0e19c865b0972197a0b4c16911950bfe0ff857484330624117805a82e7086419c841302e50926124811e83471a544138149106506860d086350342068a08fc11f05fd05ee0c5823a805b00b40bd41a3834615f20ffc4d503fe0e0a20cc1a3096d105e1b289de87770eec0b841038206105c0838558882f040c2a843f388c2195c22f43c587e60f143fa43d78e1e197a1e5c3cb0ced040e08281030c5905860b08216851f0ffc3404161851e0f2c1eb816087970dac335428f8cee0f5c339413b8cf60dac33740ef8b22082431240ed851e0f2a00bc0ed01de005c09d803c882b22ac2d7884887f71a440a5861c87e722d405480a310f50bbe26882ef00250f9e3f481490fd50f7e4e5819b046d0f164088804877726640ef43b99262029c46143ad875a0eec1de895c875b24b41dc8936873b23dc42480a311ad0df61be86931036053c485437d924617b44804335922e25440aa8846862b0c540a7875a862b226c04f88c6857f264c08742838316065c11b425992f2251c1f38974842f19b433c420f87fe1572106c4e9075907d64ae8937077a25a20f8c4ad073a20c20e7c4430769033e19a837c80d3033c3db402186b6261a002c5a3039e0ce400280690f5d001603481cf06660cec002802103e20d6c4c381cf00d20ccc010820d0acd) (ReplayFast.packedGroup 6 0x3de28081a481e712840a5830c803b07bc00e406d8f0a17ea00ec06d003903be4c783d50d8d03a603f859881cb095c28740e1819a12fa06ac0cd065d02f609f801c808f011c0c14093874a025403b80f880e71294039813503ee2452039c78505e901b605e85fc8047008c3e2829f00461f1416d873505260dbc3924023827a21dc05984e10d0e008c039840500d901ce011818f0316204a036c06d00e621340aa891a80e7056c0ab882080db255441d8159121d008e150806d09c207dc370813708ee21dc2a9802309c202cc08b839b086e01b401d89e9012608c406a800700e605aa049c0eb0d8901ce4ac80be80db038437088770166138403682a10f9a154c0cc818b032e08dc039406d939a03843708877016613843ff801d007600a40058117026e154c23b8987004a039403688810bfa06c4119831712b2063c15784b1012503962ed8891029a229a070c6e10f8a09dc01d40d580b60ec2049c0d50d0e03bc1ee809281ab110c066845f08060f3a05ec3bf03e9024e4a1896b10da25dc09f82b90c1501ce34381a1129d00ae0c78652803f04ec1388466803b007c228801f104a01cc49880ad113203cc473875f0ec2007416d840f021e044418184a8803b007416a818d01e6239c1c28933003e209403983b9126202b444c83a513a201ac0498507017a0ab44718353125d007607988e7003e209403983b9126202b444c83a500d600ac4338059021e0c0c06380d51252238c0c482dd123a0aac00e80f511f901ce07988e70716043c14f892b053224b4120893501e6239c1c5802b10ce007c41280590986247c0c680731252238c0c780d5126e2264143809f01fe0c644614073925a00ac433801f104a01640c68929031e03dc49b83ad05a1007e15180f311ce01cc1c2893312620a84495829b126a24b44b884c703f627a43708899003e23f2039c3fd01e6239c087811100e60d9416e81ad07bd01ce03e80f311ce24c405088c3021e044401580e900e61b6c18387328057039416280f311ce00ac07084d481cb0394264802d102d132622880e5899203cc473802b01ae0374070802301ca214416e44c981e6239c01580dd11320e2c49880ad099100ae07988e7139a2094087838b12620ee4056802b113113264e68824863324cc18c836c805700ac50c43fd93d22262079c0f3104a0ff444c80ab054624c21fec0f313d22092079c0af12620a6401b8101015e24c426480a9113224141fe892d126603cc02f806b012a0c24038892b09060a7205ec931077202b436d8899037602f226ac75f0ec211e2264c8e7104a24140548319074a226220ac6f90dee11e2137c415085e0fdc1378162802f005c0214305860a09a415a430584de0c12262c80b08f113060cd893e897b05940c1430186620c020d1c1a306f912e600489a2896f04d4177875686571cf40994307843a06ec183832a85df269c2b840ed81da0bba20cc43f0d7d0f961f28418895f04c40978012836f06dc325430d908a0c3440044a192720c34462406d81d6039c0368088893b00d401789d6868711b41a1446793d6199a20ac43f08cd068e20a849d094205240d1830f0ff5128640c830f0ff1127634a8155029e1a62130c0ad04c2029c439448f8fe2210c247878101561fda247c8430fca1f9a223c91712a2052449e4415888e0c3c45c86650ff90c563008415062a028405687fd02a21fea18ac3151052054441a4415882a0284056880482ff06440c5817e891b126c07c40bf817e097a233c3f51309111e0d18908881706fc4d9440184f2216a1fec92d059e24ca0b3c16702510fce1a684688473043c11c427d8d1a004c098827c836b11642c681b5002504261fb839b025e04221f5c4350e0625ea1f4c6430a5901ee0df807a81b30ff406c43e3816e1dfa1abc163034a00d440f430189920d5a0afc21d02bd05be21c81bd037e221c0b7830101090f6e32184c484a7094c15943bb867e0c041dbc08304ea03421dac9ed0b610ec62b882090b610ea631f825b0cc10e8e09287d28707088c39f4343837607c203dc2f100f50ce602384ae8657087436c43018ce2222217bc9bf13b2213a138c005019f033406782f7060206a41d18505090e1b54069811b002609c420b43018602111c067430185aa0bde17b817281a7004438b40cf819a0c04067836108821dfc3a1820e819f0cac2f985dd0a8e1bac22f85170a3e134c11389d501a6033a195c301041e0d74236845b0efe0fe423c8087102a0caa107c20f0a8d0cae0f986f08603033416c82f782561bac26042eb905e275a16cc1730e1504a61cf812880830bac0204219876e26ea0f1c279124d07262948542830b07242c14173816617ec2e783e302e6078c2f981850bba0cec23185170a3e13d411383790a1e095c36b89fa83c705cc05985fb0b9e078c10c81a904421cc210cc3e30dd60b6425f825b0bb905ce05985fb07c6151c0b985f30676041438a41738b9e151c059820f0bf60f8c2a381730bba086416cc3e308b61bac2d181f3097e095c45785e913ee0d244c78728841f082c2d941e38ae6078c2d58211016e151a0f1c20f0ae6078c0f282bf09ea142416d87470c050afe3c281e509b108661a484b6841f02cc1d485fa83cf14842d941e3816617ea0efc28d0686079a0e7c1970475064e41182110d91049e00481468167)) (q (ReplayFast.packedGroup 6 0x1d741da4027812211644e9895b052e0bc401c8087088209cc013800f10c601741cd8042804f1104048845905e200e408980430815009613b82650b1a152a005c05708d60c1c005802d073e11a418480250132009c11a89e906da014415c4027860e002c184837108d2009401d8009028e0c1c005802d073e1b8401383090132111c184829b009a25ba013c469004a023c01b803b0012051c183800b005a0e7c184829b004e0f641b6846710e1009e2358469004a00ec0048147060e002c016839f011e009c184809913d20db41e582b9046a111a047c02507de023a01bc307001600b41cf84690612026401b808d11ad023e370848a806f009401b8027804e04d201bc307001600b41cf8025139a11a446f878f1231009601b800b004a0b72026c21707ba0f2a01bc46908d60c1c005802d006e0fbc24589b506120e7c04c84270f06023c043835309de037c0d783af073a1aac0a8815b014900de0168025060e0c242348319006e00440264037804a00b401b830706120c642348281001201360a38a00806f11a42358307061200dc01689b5084e144c152872d009a023a01bc097001e144a016c037071600b201bc029060e0c2400580370136073c1b882e6813700b41b189b5084e002c012843d05920b7201bc02d06c600dc24d80f10756124a01bc02d0716034c012803500ae04e408c811b005a0d8c09a83070612002c4da8427092208540be82a106e2101418482b3006e0964028c30913f500de0b0882a805b00b4370802d006e26d42138051043211a418389b5089e1b4c18486d5012e023e235848f046a0c52028c28905fa0eac1454037860e0c241f48036805b0c1c016848d0c8627a4184803780ae144a016c00b005a0c1c18482a1006e062c2f989fb0662225a01bc0370016065c373404d887a015c0ed403785420f4a016c30706120db4005c00b08ee01442458469060e0c240168099139a00dc1ad835f010e1f4416d8389053600ec0048007028e241c02680e880a31b84016c00b06fe0144016800b06b60d7c23b87d108d6023c117819707a5023e0438307061211a404783850521023e11d818f08d2062c0438025060e0c24065848b054a205404d808f012d026e29180f306220c2c43c40518712002a016c00b07120c1c012800b06fe11a4028823b061200b41ad835f08ee1f440c783190fa21b4c0438309136a10a426580a10136025c06580c90a822054043837d015d032e043861510de1fcc30b889c81930c24476830b0d490286043848e80a311ac005835b06be021c183830903ae123a026c547080a032c06486a5065a053418783d711b5002e005830706120dcc1c6400b8fa20c1c184846b087a08d400589b5084e1224050804d00a2076c4e283d2809b11ac00580a1021626d42138489092208d42348307061202643e882a504ca0132050c2a10dc2161a026c46b060e0c2428983ab034604841e7400b809a002a028c7d103960c1a026c10b08d608d423487d113d212e4144814707a5002e235823108d20c1c18480990fa210f4026824d0006076c148846b0016034c01d80a0809b042c235823508d20c1c18480990fa2009402889cd05f2013409381a280a30d2c3e8846b08d201440bf810b046a0c1c184809902ba068c01b80e90b46023440a814882bb0c1c18487d1004a1b8418c4153880a06720a4c875029221ca074c52301d221bc292813f02b90146085846b046a11a4183830901321f440128051069604d40a9852301d221bc292808d027e057405688ba82a71e3c046819302a60e1c43a832d02ea1592012c2d5060e0c241b6843d004a0d943a9817b139a27a423d873282f7099c18385f306620094125813508d20c2404c82e70dfe1e3c0bd826885cf0c1c23585f306620c2411a89fb0669009618385f304ce0c2423482e7131e021c25c825d106e009408783310dfe1b243c7810511650b9e18385f306620c242348099021e27ec15cc8a911aa027447a426784ce0d941b082d50572265c4da42b9860e11a404385f306620c244fd88a901d20b9c15c4267860e0b542f983310612099c4fd836d0fa90e7e19683310ba50e6e118871084d3023413488028717126c2a44387826a21e444a808d0f1d05761ec815c804b021c01282f68143123c11a80a0870b003c04b848e815f02bc3f5437d827e168a057c89b015e220a090c19102422532074c0e90a610286050837c82f7065c0bd41cf839e0f4a1a9c135070218cc07a431981a61b74289430d939a1b840c343078eba17a2181c6d501e9009e4e680271359091e2188247092d0bd619985e885c71624108855b06d6155a130c3870911028617a826105c6028442b42f58fda0f9c0aa814f11190b8e130862685a320ac46c42c5914626ea15cc33105c50abe06684d88527079422f428782c610a43ec417f8da605fa13ec39f131509a601b83fa81db11b41cb843f07ee1a3407b80ed083505de0bb86f4844b089443280f8846f24fc1fb89cf046e13041238233091108de49f885107ee1a840f9842f0516066c119c007035e0ebc161871881570e5422640a58462065c4048829015602943f584cd0ff5087e23080b707d9083617483ba83f706ac25e41f584d209f20f7c3c3081106c60fb89e2834308342c5416b8d8a02dc1d8414b883e02ca08bc21f0446001207cc1ab0821) (ReplayFast.packedGroup 6 0xac0fb805a812310fc09a8091035a196204fc43d0eae1d340f281f281370f4433f4091887e108420e843d012200ac33f408f8e2611d423980a3013a1af44f48414810b10f421f84a480f301e40c584210f81016e20e8425087a06340c4818f03c2016c30986870f7d01e603c843f087a19fc0428079011d024621f843d096d023e21e84050d0e1f7a042c079019a10143ef819f010a10fc047828f0cf9023e06682710072147424281ef0c0502161ff860280f70bbc3724079831606b421e81ab087e04d432c81f705de1074212818d03c20012011c13f113d007627082db06da00740d68022808f1854503401d808e114c4da83470046062c0238453003a0fbc08e802300f20e0404a818d03d101e6023845305f626d2023c3ef00f20a1a011c02300161f82011c01d07de0a7c09b81630f0610a42708381012a10d421f89c5085e1de416d82a309c218044fd82d11056027c425401d803a13843958023085e1c9c24483ef00f60214206818301c6011c1618141085226d415187831056181c30080a9109502160118397085226d41fb814100de003c16d84e105321e0c4fd8615107d008e037899b004601e60f6829f08d5008e4cd8453053e26d200ec2db0be5003e236868d00de0fdc21f801d001e06ec1ab8399004612bc270802c8047008c00e400f803a008c0b28079001e273a03cc13100de0fdc3cf82250f49007600e899b04ca0fdc07b81a500f2273c3cf80bb02ee081203cc01d133626341fb837703f5007600e84370bf101de33b80ab0c79007621b8397085211b421f8251072e10dc432842900de0fdc208818b0446045c3ec801c80df08dc1fb843f127e273c16b822104661312029c053072e06ec236843f004a01bc40f4053825e059a012c397004a25140a588f908ee11bc17a80390a3e089c02980fb069201d62f9872b06f1014e4e28074804b009402983f700af0f8c2d540538072145c2698076804b015c1cb8457004a075402940578e4602cc03c877f0ed6015c2d540798072145c26983f700ef17a44f385dd0e3a2692028c1a70b8500e601c8293088617fc028807709be002417481df012211041a185aa80ef0144004821f03ca0cec231406f82621c14059405183ca06e4231403983ca00e201fc0510f4d00960a28397004a058c237899b007e10fc22b83cd0336217430f868308a1014e0cd83cc804b115c061805304ee09f401f813304ca09dc2c68457087e0e5c029827d007e1b8402e802509560eac501807700de023c139835104c21862029c457087e0e5c14a803f0dc2017413282770b1a12ac0478503088a0f1c360403f872e10fc22b87cd0c1a0704132846f106200fc14a8297011e140c0a189c7025100fe04287cd0c1a11bc132843f072e0704418858d120613cc0f2872308ae09f447f8503032201e421d825f00a6094c01f408581360e5c042409b81360f2414d818f08a1026e391839708ae0f3436582ad03221b3a047c07700de1fba042c14511fd01ee1f7819501f1015e398810b06be06243d9832a80a30434378404d8546002a01fc5cd0a8a16c401f857080730bd4231403789ea0aba018c165094d00be1a7800a805308442a3816d016e287a013ca1d090d00861fc804c8033286c0c3400985d200bc0248009067e00640108459138200d4048803b00ad00860048441005e012400c845905d213c200cc7990a9e1b5c238803109ce149c19f82e913e600e2006c009009200bc22c82e90882139c124852700120124017845905d2110406d847101a6047a004c00d0dae098c17483b700120204028803708b211040098021032226f40fb846f00320172010c00d0dae014401b802f08b207dc41c818d005215da006c009067e0ba400680f1110e0082006c00905560212004c33f05560124017845905d2110423280270a9e258c100847708e209d400687cf0011014619f82ab009200bc22c82e90882014403d84e7011e1194013820108ee0022047c44100f6116401782e900a201242738527041a04944c88123035208840a9407b867e0aac174847101e214ac110800280a30cfc155802f08b20ba401c809100f610bc18f82b113d2014203dc33f05d200e404882ab005e1104256824f00f608340f88887010b11dc175407b8a9e09d40094057857a014602e89c9000501361b085c080930ba422c847f04e60cfc0e886d700920b343b1404984e61b5c23f82ab07ee0baa010c021010900261d0811f00120e8a01bc34108b226d2017c037005e06fc19f854f0dae01440424037805e00dc0df80490d6e021431b88a08067034c4eb402f805e06f40df8794805f00dc0dd8049006600d4017849d00a211dc1a080eb009900de01b8049067e0142024c2e907f2012413d803113ad0146174888708ee0d8c24e847d038e0baa01bc037067a0d6c0b74037837a00dc1068112806f10cc02881bd037e004c23b8057010a00dc122836f0d61015e0de820c80a30b4c087404d85b20ed201bc1dd03a608e2013c2630a9d003614f8027000e003c00681b5006e0d140fb403781220bc422c8762804f008403d845910aa0302010c2f1012211644e98039004e00dc043844100420884123840a806f009c1a2802d812206fc22c81b10901009e003800d004e27c40434027804e11644e9808704da0b6401689b5020500b616c845910aa))) (q (q (ReplayFast.packedGroup 6 0x2cc0088131025e00b422c870b09a2083a016c00708b600ec314846d037600b420c40118efe00443b587b50b5500463bf8007016600141af810b0e7a013c2b780e7062e0314008825c804f0ffc1f24007800e17ea004c01305b1001e13880390a2e13d41578009087204ac218842b000e009c13881e50096116c01f82a903ee2582004c2710072145c27a81e50082001c01b82d9001203942a44009808200cc0048007006e0b6402c808100e200e428b84e30096074427585f280b30104003803705b200e428b84f503ca0394068404b800e173a020c271000e17742e780390a2e13d40f2825b10a6104c070403f800e05ca01bc12b007200dc28b400784e200e428b84f5055e04ac27f8033072607942878257022a0fe42a3803f06ba082c003403f807200cc0f2851709ea143c12b82af025613fc1c981150be6004c2ee80390a2e134c40a89d480671dac06780390a2e13d415f4017836601da00ac03f08de00cc0c389cd007e11bc0198181090e011402e8041002e08ec0ca8014808308c4405403388de00fc4eb804b139a00ca01fc6e100ba00fc00182b108e211b4009804b043500fe118822f002e01140cd8014807706a40178731112608f2019c2b1094500460088168806301fc27b832d0eb100a61a3800a800f001c0f34027800e094a010c0070895007e003886080271444155804100260b5401f801300820ed2009c2d504d601041b0826d0026036c17680210e66012c02d401384d60aac010801f06da004c02081f300520fe409a8913004e0bba014c02104da0aac07781f311a2004404183610076210405188f101ba0b1a009c26d00520d8401885f5010602040098041004200cc02d403180820fe41fa803080530084020804b00b20fd4014405b804e0ec202cc02105560db41698059027609c4135846680b3273402a4047800e1d4a020c007074e00843a083f507f20104138842c80831d041fc86c4806b07cc4b34031804200a60b5802784e215aa010c027005200843a44027805200c410c81f7004d00c601482d502220aac01082d7005209b40398495069a020c01d813500da024c37f402980420b5415583f3006200d442789e9026a0db401482ef0276207448b80a7074a22f2014c1e50be60cbc014403580420b54155829906da27ec2d581bb0c8e129c4328191008d00c6200800704420fd40108361138a1c4423c40278556078a010c007004e0084151834d03ee0174430836107f200ac28d402184da213c018802105ed00c60208416804f0d841368031004e00d4078402785460c9c02c83f907e60b5c16a82ab00b6012c19c805f0276085c0f284b3033e009a02fc36d00aa0b9202dc22107b61c44172405985aa0fcc13682ab02120c141f589bf064e07d41c183b50072147c1138074807f17cc06a89c2806b10c4172402b800e1482014c0290acd00661c080be800f00644f4803f006a00ac00c800708ea10fc21e8473053610443b4867f0f921c4c3978414807f00d40158019000e11d421f843d088211cc20889e905361b84186876900e619fc3d584150eae0b2c0c98731065100d601a80070f261f5c00c86e102ae1d5201ac2a3003100ae00c86e100320a8c01a8059021a0c2403e803f005610f422085db0c82006421e89cd062e07da02cc03f0032001c21f843d08e61d5417789cd030d00d600c89e908e6001c01a8187007e10fc21e807a807f00643708019000e10fc239830d00da027a01ac9cd003100ae00c802b05461e9c00c841d087a11042118641061200fc044806b05360c8a015c2db003210fc210841d087a0a6c3d58199013500660158141003100ae01a8019000e016c031800708e6104414f829905ae0b6c21e844113520c240cd80610f161e343c38241059e03fc14284c713ea276c015805f00b21cdc08781951372031c06b87730dde1c7c0fe8067017101860308079059e056c3e187bb053a03fc241407982b61f22031c79702b61f6a02dc035000e016c00c82db087a11040db405b8f26056c3eb403580321074211803500c61ad4190805a80c7006421e8441135200d414c8324806b1ae400386a3003210f4220847300f21ad44d4830906361abc167829f08221af4356829d033612ec35480ff0932018c34b8a0d0ca2066406680350d3901e600386a3003210f4220847300b60c24086868f00d6182407a868b030e1a6c0ba82db0b09016e21e844105b61902015c0ff13f1006600380190056016c35181570d35016e0158019000e016c0ac874a80b7056c0154059800e018402c86d08057006400386bd0f3605543ab401980320214015843f087a01e433f4035877a17f2015c02b010a001c14c86b502b61e4a015c085005610fc21e8441064e0a9402d86ad006a1a3c179810d0c9e0ccc16a83a90ca9016e21f8441060602b405386df011e016c04c408f887e10f4146867e810b001c35e879b010a001c21f8473023206444f78134810b053c3b64079884210743c8876880b7001c37781d9029e1ba201ac43f08820c0a00cc035000e10fc2208473026a034c18e828105820062015c0850f55001e21e80071426016c01540078056001c02dc0cd0f55001e015843d03e607943a2808f00f211d42398095074a001c20a803b01521af2015c43d087e016c01582ee80b70244015c1ab0842107421e818b0352) (ReplayFast.packedGroup 5 0x7434f89fd10ee0e3c36980130ba214ec2f285e30b3601fc1ee80228027003c00480130bae17642cc83dd011a04fc04c88c88027151c002802f0be6002c193810509ee00c426b859f0b42080c22483dd07fe005c1e04011800a00bc2f98003001e0024391869f0bc2175429f80130b39000e16b86030012021c008800307c21dd42a3401780fe041427b84db093e08a418880b0802704140184003800a07ac005802f0be60024043800f064e0f84001853b0a620b84009836910fa0c4c12184ed06f6040415183c4802700140f5800f01320014007853b03d614c4046802f0be60dac46c400380fe000a008c0090bb9003e014800480070dd4004808707c20414087888a8003002400080870006205400d4003809a0012000ca17000a1a7c014842701860264005834f06da002401e80010086027400d872d056a1b0c0324001800a00a4005834f06da015407e8231046a000c02282a714160004167831113f227d4142823f0e2100260048004801b13cc0024009869a002a002c0050c09001e0c88147032e1eca002c011001e001c0028013004a012402b4005800e003c002827f0075001610780130072147c113851709fe003c0028011000e11b42538019001a0fdc03782f5001205e40138a05002d009e1b0827907b60b1a00cc013001e001400381bb0e9e08740af83590e4207a421480190295004e0028007002600b4037803a8027001c0078011019a116c4a2813d00260b8c1b68034802700440668007001e004c059813d128a116c00280b7070207cc04b82830dc211440c68184801f001c007802d07ee033409e87230a160bd412b84630a2e08ac26982bb056d003e00780270b1e009c015800f000e0c1422a40278056003c0198005000e009c0378305006e1bb2013c7a305ae00fc0138592807f1e8c01388688057003c0198005000e00ec037858f143e03342bc857f072a203c28a84b50a2e13fc26781f9039a15d2007c0070056003c01dc0330c0617fc01bc1ff0b4500ae0198011016e00ac3d18a070a86009e01382fe8057004405b800707de0b5c1b3802a8067001c01980390a3a033401b80250c06121406c8406806f00e428e8485019a180c1e1840680670014003806f005b004402b4005800a00440038645001e18a2002c007005a180c00280390a3a1214066862900a601440f7402d8c8a0046016801106ba001c1fa802b0b5500b6008826f000d004600382db002200b4002803b0066180c2d181ff0bfe03b4107403385be173c06682f50e1a117428b84e309a6001401d85470bba01a44db402d800e0b6c01c851709fe00b401285cf0c06070c2ff402d800e)) (q (ReplayFast.packedGroup 3 0xc003c00f000d00360b880b50601001e00680150b4617fc05e8207000e16ca002c01d00090006000862880371f440024019936a001200bc4530009005600085c280271384002401184aa0012007c08b0009002e000870a80130014000834d0589000e0f68001800600042e74003800a000c01785f300160c9c3ce4003801e17a2000c0050006002401780010392000c0048573000a00bc001824b0012011c2b58005005e00440018047049600240078209026a1a7c09683e10132165404688be80230014001802f008e002400785a70412159a000c00500020fc2004c015003d000e002800f0012000c04380110bf6) (q (ReplayFast.packedGroup 2 0x16002800380260054001800f0be600442f48213020e00040dd800c8023005c2d185e9002a00742f940038006004200bc009002e0e7c2e8401d820e0682008c603001200442f985dd002a0cdc0d3801c802300442d1400f8022003a00ec107045a0eca00bc3370be5001e00b800e8007001c0e28002801f) (ReplayFast.packedGroup 1 0x80050bf500060018009000e00641938013000217742f485ff07220f64344876e80030054009801b0be6041c02b85e90016000401087bd06a9))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17116 : (runProg 6 (evenMask 217) (s17116,get4 s17116 0) p17116).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h63 h64 h76 h84 h87 h90 h100 h104 h109 h116 h117 h127 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u23 := (R u87 Z1129 87)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u3 := (R (R (R (R Z4309 u26 26) u63 63) u90 90) u127 127)
  have u5 := (R (R (R (R Z4311 u26 26) u63 63) u90 90) u127 127)
  have u12 := (R (R (R (R (R Z4798 u26 26) u63 63) u76 76) u90 90) u127 127)
  have u20 := (R (R (R (R (R Z5087 u26 26) u63 63) u84 84) u90 90) u127 127)
  have u45 := (R (R (R (R (R Z5396 u26 26) u63 63) u90 90) u109 109) u127 127)
  have u53 := (R (R (R (R (R Z5414 u26 26) u63 63) u90 90) u117 117) u127 127)
  have good : Claims4 f s17116 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z6757,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1496 u94 94),(R (R Z2850 u23 23) u63 63),(R (R Z5415 u26 26) u90 90)⟩,⟨⟨Z473,Z7064,Z473,Z473⟩,Z1763,Z3322,(R (R Z5856 u63 63) u127 127)⟩,⟨⟨Z758,Z7497,Z758,Z758⟩,Z2185,Z3805,Z6184⟩,⟨(R Z1124 u94 94),(R u104 Z2485 104),Z5268,Z6480⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6805,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u87 Z1584 87),(R u121 Z2951 121),(R (R Z5576 u63 63) u127 127)⟩,⟨⟨(R u12 Z550 12),Z7124,(R u12 Z550 12),(R u12 Z550 12)⟩,(R u104 (R u100 Z1857 100) 104),Z3443,Z5984⟩,⟨⟨(R u65 Z851 65),Z7581,(R u65 Z851 65),(R u65 Z851 65)⟩,Z2238,Z3866,Z6252⟩,⟨(R u20 Z1193 20),(R Z2556 u117 117),(R (R Z5324 u26 26) u90 90),(R Z6536 u28 28)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z6845 u28 28),(R Z268 u5 5),(R Z268 u5 5)⟩,(R u1 Z1663 1),(R u126 (R u121 Z2997 121) 126),Z5754⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u109 109),Z7216,(R (R (R Z649 u69 69) u79 79) u109 109),(R (R (R Z649 u69 69) u79 79) u109 109)⟩,(R u104 Z1963 104),Z3632,Z6028⟩,⟨⟨(R (R Z943 u3 3) u23 23),Z7631,(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,Z2271,(R (R Z4947 u26 26) u90 90),Z6336⟩,⟨(R u121 Z1279 121),Z2634,(R (R Z5349 u26 26) u90 90),Z6600⟩⟩,⟨⟨⟨(R u7 Z340 7),Z6933,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1736 u36 36),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z5788 u63 63) u127 127)⟩,⟨⟨Z693,Z7303,Z693,Z693⟩,(R u57 Z2086 57),Z3733,Z6108⟩,⟨⟨(R u53 Z1032 53),(R (R Z7757 u28 28) u116 116),(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R u126 Z2391 126),(R (R Z5194 u26 26) u90 90),(R Z6412 u28 28)⟩,⟨Z1389,(R u20 Z2679 20),(R (R Z5384 u26 26) u90 90),(R Z6712 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6780,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u62 (R u30 Z1509 30) 62),(R (R Z2900 u54 54) u64 64),(R (R Z5430 u63 63) u127 127)⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z7078,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,(R (R Z1790 u3 3) u36 36),Z3372,(R (R Z5872 u63 63) u127 127)⟩,⟨⟨Z782,Z7515,Z782,Z782⟩,Z2189,Z3827,(R Z6196 u28 28)⟩,⟨(R u87 (R u71 Z1158 71) 87),(R u104 Z2495 104),(R (R Z5284 u63 63) u127 127),Z6500⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6814,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u30 Z1608 30),(R u121 Z2955 121),(R (R Z5586 u63 63) u127 127)⟩,⟨⟨(R u12 Z557 12),Z7167,(R u12 Z557 12),(R u12 Z557 12)⟩,(R u53 (R u45 Z1879 45) 53),Z3472,Z5994⟩,⟨⟨Z859,(R Z7588 u28 28),Z859,Z859⟩,Z2243,(R (R Z4921 u26 26) u90 90),Z6272⟩,⟨(R u87 Z1210 87),(R (R Z2582 u54 54) u58 58),(R (R Z5333 u26 26) u90 90),(R Z6556 u28 28)⟩⟩,⟨⟨⟨Z292,(R Z6879 u116 116),Z292,Z292⟩,(R u65 Z1694 65),(R u57 Z3032 57),Z5768⟩,⟨⟨Z653,(R Z7225 u116 116),Z653,Z653⟩,(R u7 Z1990 7),Z3645,Z6044⟩,⟨⟨(R u20 Z971 20),(R Z7688 u28 28),(R u20 Z971 20),(R u20 Z971 20)⟩,(R u100 Z2279 100),Z4966,Z6356⟩,⟨Z1358,Z2658,(R (R Z5368 u26 26) u90 90),(R Z6646 u116 116)⟩⟩,⟨⟨⟨(R u1 Z398 1),Z6976,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1744,(R Z3120 u128 128),Z5809⟩,⟨⟨(R Z703 u94 94),Z7419,(R Z703 u94 94),(R Z703 u94 94)⟩,(R u121 Z2112 121),Z3758,Z6118⟩,⟨⟨(R u87 Z1060 87),(R (R Z7768 u28 28) u116 116),(R u87 Z1060 87),(R u87 Z1060 87)⟩,Z2401,(R (R Z5201 u26 26) u90 90),Z6436⟩,⟨Z1393,(R (R (R u53 Z2740 53) u54 54) u61 61),(R (R (R (R Z5389 u26 26) u63 63) u90 90) u127 127),Z6734⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z6791 u116 116),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u62 (R u30 Z1520 30) 62),(R (R Z2926 u116 116) u128 128),(R (R Z5502 u63 63) u127 127)⟩,⟨⟨Z535,(R Z7085 u28 28),Z535,Z535⟩,(R (R Z1817 u67 67) u103 103),Z3384,Z5960⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u79 79),(R Z7522 u28 28),(R (R (R Z809 u72 72) u76 76) u79 79),(R (R (R Z809 u72 72) u76 76) u79 79)⟩,Z2207,Z3835,Z6224⟩,⟨(R u87 (R u71 Z1167 71) 87),(R u57 Z2509 57),Z5310,Z6512⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6829 u28 28),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1638,(R u121 Z2959 121),(R (R Z5642 u63 63) u127 127)⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z7192 u28 28),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),Z3519,Z6004⟩,⟨⟨Z909,(R Z7593 u28 28),Z909,Z909⟩,(R u12 Z2249 12),(R (R Z4937 u26 26) u90 90),Z6296⟩,⟨(R (R Z1234 u72 72) u84 84),(R Z2610 u116 116),(R (R Z5338 u26 26) u90 90),Z6572⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z6888,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,(R u65 Z1701 65),(R u121 Z3047 121),Z5774⟩,⟨⟨Z663,(R Z7254 u28 28),Z663,Z663⟩,(R u7 Z1996 7),Z3707,Z6058⟩,⟨⟨(R u20 Z977 20),Z7727,(R u20 Z977 20),(R u20 Z977 20)⟩,(R Z2291 u76 76),Z4989,Z6372⟩,⟨Z1369,(R Z2663 u116 116),(R (R Z5373 u26 26) u90 90),Z6664⟩⟩,⟨⟨⟨(R u65 Z422 65),Z7039,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u100 Z1751 100),(R u126 Z3198 126),Z5838⟩,⟨⟨(R u7 Z713 7),(R Z7450 u28 28),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u121 Z2125 121),Z3763,(R Z6130 u28 28)⟩,⟨⟨Z1079,(R Z7830 u116 116),Z1079,Z1079⟩,(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R Z5206 u26 26) u90 90),Z6448⟩,⟨(R (R Z1443 u76 76) u90 90),(R u126 Z2812 126),(R (R Z5401 u26 26) u90 90),Z6744⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6799,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1577 u23 23) u63 63),(R u57 Z2947 57),Z5537⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),(R Z7097 u28 28),(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,(R u104 (R u100 Z1849 100) 104),Z3390,Z5972⟩,⟨⟨(R u65 Z840 65),(R Z7562 u116 116),(R u65 Z840 65),(R u65 Z840 65)⟩,Z2222,Z3860,Z6240⟩,⟨(R u87 (R u71 Z1174 71) 87),(R u121 Z2541 121),(R (R Z5317 u26 26) u90 90),Z6524⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),(R Z6837 u116 116),(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,(R (R Z1655 u94 94) u128 128),(R u121 Z2963 121),(R (R Z5716 u63 63) u127 127)⟩,⟨⟨(R Z620 u5 5),Z7204,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1931,Z3610,Z6018⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z7614,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u12 Z2258 12),(R (R Z4942 u26 26) u90 90),Z6308⟩,⟨(R u57 Z1251 57),Z2619,(R (R Z5343 u26 26) u90 90),Z6592⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z6899 u116 116),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1718,(R u121 Z3060 121),Z5781⟩,⟨⟨Z682,(R Z7290 u116 116),Z682,Z682⟩,(R u104 Z2070 104),Z3713,Z6080⟩,⟨⟨(R u20 Z986 20),(R (R Z7739 u28 28) u116 116),(R u20 Z986 20),(R u20 Z986 20)⟩,(R (R (R u45 Z2320 45) u46 46) u61 61),Z5040,Z6400⟩,⟨Z1375,(R u20 Z2670 20),(R (R Z5379 u26 26) u90 90),Z6700⟩⟩,⟨⟨⟨(R u65 Z431 65),Z7049,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1755,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R Z5851 u63 63) u127 127)⟩,⟨⟨(R u7 Z720 7),(R Z7486 u116 116),(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R Z2162 u46 46) u58 58),Z3782,(R Z6164 u116 116)⟩,⟨⟨Z1108,(R Z7852 u116 116),Z1108,Z1108⟩,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R Z5234 u63 63) u127 127),Z6460⟩,⟨(R u30 Z1449 30),(R u126 Z2818 126),(R (R Z5406 u26 26) u90 90),Z6750⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z6760,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1497 u94 94),(R u87 Z2858 87),(R (R (R (R Z5416 u26 26) u63 63) u90 90) u127 127)⟩,⟨⟨Z484,Z7069,Z484,Z484⟩,Z1765,Z3328,Z5860⟩,⟨⟨(R u12 Z770 12),(R Z7499 u116 116),(R u12 Z770 12),(R u12 Z770 12)⟩,Z2186,Z3806,Z6188⟩,⟨(R Z1126 u94 94),Z2487,Z5270,Z6484⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6807,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u87 Z1590 87),(R u121 Z2952 121),(R (R Z5580 u63 63) u127 127)⟩,⟨⟨(R u12 Z551 12),(R Z7126 u116 116),(R u12 Z551 12),(R u12 Z551 12)⟩,(R u104 (R u100 Z1862 100) 104),Z3445,Z5986⟩,⟨⟨(R u65 Z853 65),Z7584,(R u65 Z853 65),(R u65 Z853 65)⟩,Z2239,Z3868,Z6260⟩,⟨(R u20 Z1195 20),Z2560,(R (R (R (R Z5326 u26 26) u63 63) u90 90) u127 127),(R Z6544 u28 28)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z6846 u28 28) u116 116),(R Z269 u5 5),(R Z269 u5 5)⟩,(R u1 Z1672 1),(R u57 Z3020 57),Z5755⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R Z7217 u28 28),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,(R u104 Z1965 104),Z3633,Z6032⟩,⟨⟨Z958,(R Z7632 u116 116),Z958,Z958⟩,(R u100 Z2273 100),(R (R Z4949 u26 26) u90 90),Z6340⟩,⟨(R u121 Z1280 121),Z2635,(R (R (R (R Z5351 u26 26) u63 63) u90 90) u127 127),(R Z6622 u116 116)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z6939,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u100 Z1740 100),(R (R (R Z3097 u28 28) u58 58) u64 64),Z5796⟩,⟨⟨Z696,(R Z7322 u28 28),Z696,Z696⟩,(R u57 (R u45 Z2089 45) 57),Z3735,Z6112⟩,⟨⟨(R (R Z1044 u5 5) u23 23),(R Z7763 u28 28),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,(R u126 Z2393 126),(R (R Z5195 u26 26) u90 90),Z6416⟩,⟨Z1390,(R u20 Z2681 20),(R (R Z5385 u26 26) u90 90),Z6713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6783 u28 28),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u62 (R u30 Z1510 30) 62),(R (R (R Z2904 u40 40) u54 54) u64 64),Z5462⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z7080 u116 116),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,(R Z1791 u3 3),Z3373,Z5954⟩,⟨⟨Z800,Z7518,Z800,Z800⟩,Z2194,Z3829,Z6200⟩,⟨(R u87 (R u71 Z1161 71) 87),(R u104 Z2498 104),Z5296,Z6502⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6815,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1614,(R u121 Z2956 121),Z5618⟩,⟨⟨(R u12 Z559 12),(R Z7168 u116 116),(R u12 Z559 12),(R u12 Z559 12)⟩,(R u53 (R u45 Z1885 45) 53),Z3501,Z5996⟩,⟨⟨Z864,(R Z7589 u28 28),Z864,Z864⟩,Z2245,Z4923,Z6284⟩,⟨(R u87 Z1212 87),Z2605,(R (R Z5334 u26 26) u90 90),(R (R Z6562 u28 28) u116 116)⟩⟩,⟨⟨⟨Z293,(R Z6881 u116 116),Z293,Z293⟩,(R u65 Z1695 65),(R u57 Z3033 57),Z5769⟩,⟨⟨Z654,Z7244,Z654,Z654⟩,(R u7 Z1992 7),Z3649,Z6048⟩,⟨⟨(R u20 Z973 20),(R Z7693 u28 28),(R u20 Z973 20),(R u20 Z973 20)⟩,Z2280,Z4968,Z6358⟩,⟨Z1359,(R Z2660 u116 116),(R (R Z5370 u26 26) u90 90),(R Z6648 u116 116)⟩⟩,⟨⟨⟨(R u65 Z415 65),(R Z7032 u116 116),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1746,(R (R Z3123 u116 116) u128 128),(R (R Z5810 u63 63) u127 127)⟩,⟨⟨(R Z704 u94 94),Z7420,(R Z704 u94 94),(R Z704 u94 94)⟩,(R u121 Z2117 121),Z3759,Z6120⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R Z7817 u116 116),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,(R u45 Z2402 45),(R (R Z5202 u26 26) u90 90),Z6440⟩,⟨Z1427,(R (R (R u53 Z2741 53) u54 54) u61 61),(R (R Z5397 u26 26) u90 90),Z6735⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z6793,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,Z1553,(R u57 Z2939 57),(R (R Z5508 u63 63) u127 127)⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),Z7088,(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,(R u104 (R u100 Z1845 100) 104),Z3385,Z5964⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R Z7528 u28 28),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,Z2212,Z3854,(R Z6226 u116 116)⟩,⟨(R u87 (R u71 Z1169 71) 87),(R u57 (R u53 Z2512 53) 57),(R (R Z5311 u63 63) u127 127),Z6518⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6832,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1640,(R u121 Z2960 121),(R (R Z5646 u63 63) u127 127)⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z7198,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,(R (R (R Z1922 u69 69) u109 109) u117 117),Z3524,Z6008⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z7594 u28 28),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u12 Z2252 12),(R (R Z4938 u26 26) u90 90),Z6300⟩,⟨Z1235,Z2611,(R (R (R (R Z5339 u26 26) u63 63) u90 90) u127 127),Z6576⟩⟩,⟨⟨⟨(R Z298 u69 69),Z6890,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u65 Z1703 65),(R u121 Z3048 121),Z5776⟩,⟨⟨(R u30 Z664 30),(R (R Z7255 u28 28) u116 116),(R u30 Z664 30),(R u30 Z664 30)⟩,(R u7 Z1997 7),Z3708,Z6060⟩,⟨⟨(R u20 Z980 20),(R Z7728 u116 116),(R u20 Z980 20),(R u20 Z980 20)⟩,(R u45 Z2310 45),(R (R Z4990 u63 63) u127 127),Z6380⟩,⟨Z1370,(R Z2664 u116 116),(R (R Z5375 u26 26) u90 90),Z6672⟩⟩,⟨⟨⟨(R u65 Z424 65),Z7040,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u100 Z1752 100),(R u126 Z3204 126),(R (R Z5842 u63 63) u127 127)⟩,⟨⟨(R u7 Z714 7),(R (R Z7451 u28 28) u116 116),(R u7 Z714 7),(R u7 Z714 7)⟩,Z2151,Z3775,Z6136⟩,⟨⟨Z1082,Z7831,Z1082,Z1082⟩,(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z5207 u26 26) u63 63) u90 90) u127 127),Z6450⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R u126 Z2813 126),(R (R (R (R Z5402 u26 26) u63 63) u90 90) u127 127),Z6745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z6802,(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R Z1579 u23 23) u63 63),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5558 u63 63) u127 127)⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z7103,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,(R u104 (R u100 Z1851 100) 104),Z3425,Z5974⟩,⟨⟨(R u65 Z843 65),(R Z7566 u116 116),(R u65 Z843 65),(R u65 Z843 65)⟩,Z2224,Z3861,Z6244⟩,⟨(R u87 (R u71 Z1175 71) 87),(R u121 Z2542 121),(R (R Z5318 u26 26) u90 90),(R Z6526 u116 116)⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),Z6838,(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,(R (R Z1656 u94 94) u128 128),(R u121 Z2964 121),(R (R Z5724 u63 63) u127 127)⟩,⟨⟨Z631,Z7211,Z631,Z631⟩,(R (R (R Z1945 u40 40) u46 46) u54 54),Z3613,Z6020⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z7615,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R u12 Z2261 12),(R (R Z4943 u26 26) u90 90),Z6316⟩,⟨(R u121 Z1274 121),Z2620,(R (R Z5345 u26 26) u90 90),(R Z6594 u116 116)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z6919,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1729,Z3071,(R (R Z5782 u63 63) u127 127)⟩,⟨⟨Z683,(R Z7292 u116 116),Z683,Z683⟩,(R u104 (R u100 Z2073 100) 104),Z3715,Z6092⟩,⟨⟨(R u20 Z989 20),(R (R Z7752 u28 28) u116 116),(R u20 Z989 20),(R u20 Z989 20)⟩,(R u126 Z2386 126),(R (R Z5041 u63 63) u127 127),Z6404⟩,⟨Z1376,Z2671,(R (R Z5380 u26 26) u90 90),(R Z6702 u116 116)⟩⟩,⟨⟨⟨Z436,(R Z7051 u116 116),Z436,Z436⟩,Z1756,Z3318,(R (R Z5852 u63 63) u127 127)⟩,⟨⟨(R u7 Z722 7),Z7490,(R u7 Z722 7),(R u7 Z722 7)⟩,Z2177,Z3784,Z6168⟩,⟨Z1114,(R (R Z2477 u46 46) u64 64),Z5240,Z6464⟩,⟨(R u30 Z1450 30),(R Z2821 u117 117),(R (R (R (R Z5407 u26 26) u63 63) u90 90) u127 127),Z6751⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z6762 u116 116),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R Z1498 u94 94),(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R (R Z5417 u26 26) u63 63) u90 90) u127 127)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z7072 u28 28),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,(R (R Z1787 u3 3) u36 36),Z3335,Z5866⟩,⟨⟨(R u12 Z771 12),Z7500,(R u12 Z771 12),(R u12 Z771 12)⟩,Z2187,Z3823,Z6192⟩,⟨(R Z1127 u94 94),(R u104 Z2489 104),Z5275,Z6492⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6808 u28 28),(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1602 u79 79) u127 127),(R u121 Z2953 121),Z5584⟩,⟨⟨(R u12 Z553 12),(R Z7133 u28 28),(R u12 Z553 12),(R u12 Z553 12)⟩,(R (R u100 Z1868 100) u116 116),Z3469,Z5988⟩,⟨⟨(R u65 Z854 65),Z7585,(R u65 Z854 65),(R u65 Z854 65)⟩,Z2241,Z3875,Z6264⟩,⟨Z1197,Z2576,(R (R Z5327 u26 26) u90 90),(R Z6548 u28 28)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z6865,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u65 Z1689 65),(R u57 Z3021 57),Z5756⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u109 109),Z7220,(R (R (R Z651 u69 69) u79 79) u109 109),(R (R (R Z651 u69 69) u79 79) u109 109)⟩,(R u104 Z1966 104),Z3642,Z6036⟩,⟨⟨(R u87 Z961 87),(R (R Z7650 u28 28) u116 116),(R u87 Z961 87),(R u87 Z961 87)⟩,Z2274,(R (R Z4950 u26 26) u90 90),(R Z6342 u116 116)⟩,⟨Z1341,Z2652,(R (R Z5364 u26 26) u90 90),Z6632⟩⟩,⟨⟨⟨Z387,Z6942,Z387,Z387⟩,(R u100 Z1741 100),(R (R Z3118 u116 116) u128 128),Z5800⟩,⟨⟨(R Z701 u94 94),Z7407,(R Z701 u94 94),(R Z701 u94 94)⟩,(R u57 Z2093 57),Z3737,Z6114⟩,⟨⟨(R u87 Z1051 87),(R (R Z7764 u28 28) u116 116),(R u87 Z1051 87),(R u87 Z1051 87)⟩,(R u126 Z2394 126),(R (R Z5198 u26 26) u90 90),Z6424⟩,⟨Z1391,(R u20 Z2684 20),(R (R Z5387 u26 26) u90 90),Z6731⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6789,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u62 (R u30 Z1515 30) 62),(R u104 Z2914 104),(R (R Z5463 u63 63) u127 127)⟩,⟨⟨(R u12 Z503 12),Z7082,(R u12 Z503 12),(R u12 Z503 12)⟩,(R u100 Z1799 100),Z3378,Z5956⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u79 79),(R Z7520 u116 116),(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z805 u72 72) u76 76) u79 79)⟩,Z2196,Z3830,Z6212⟩,⟨(R u87 (R u71 Z1163 71) 87),(R Z2503 u128 128),(R (R Z5297 u63 63) u127 127),Z6506⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6816 u116 116),(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1631 u28 28) u64 64),(R u121 Z2957 121),Z5636⟩,⟨⟨(R u12 Z561 12),(R Z7170 u116 116),(R u12 Z561 12),(R u12 Z561 12)⟩,(R (R (R Z1919 u69 69) u103 103) u109 109),Z3505,Z5998⟩,⟨⟨(R u20 Z877 20),(R Z7590 u28 28),(R u20 Z877 20),(R u20 Z877 20)⟩,(R u12 Z2246 12),Z4926,(R Z6288 u116 116)⟩,⟨(R u87 Z1217 87),(R Z2607 u116 116),(R (R Z5335 u26 26) u90 90),(R (R Z6564 u28 28) u116 116)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z6883 u116 116),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,(R u65 Z1698 65),(R u57 Z3034 57),Z5771⟩,⟨⟨Z657,(R Z7251 u28 28),Z657,Z657⟩,(R u7 Z1993 7),Z3651,Z6052⟩,⟨⟨(R u20 Z974 20),(R (R Z7695 u28 28) u116 116),(R u20 Z974 20),(R u20 Z974 20)⟩,(R u100 Z2282 100),Z4984,(R Z6362 u28 28)⟩,⟨(R Z1363 u28 28),(R Z2661 u116 116),(R (R Z5371 u26 26) u90 90),Z6652⟩⟩,⟨⟨⟨(R u65 Z418 65),(R Z7036 u116 116),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u100 Z1749 100),(R u126 (R u121 Z3157 121) 126),(R (R Z5815 u63 63) u127 127)⟩,⟨⟨(R u7 Z707 7),Z7440,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u121 Z2119 121),Z3760,Z6124⟩,⟨⟨Z1076,Z7827,Z1076,Z1076⟩,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R Z5203 u26 26) u90 90),(R Z6442 u116 116)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R u53 Z2744 53) u54 54) u61 61),(R (R Z5398 u26 26) u90 90),Z6737⟩⟩⟩,⟨⟨⟨⟨Z35,Z6795,Z35,Z35⟩,Z1554,(R u57 Z2940 57),Z5510⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),Z7091,(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,(R u100 Z1846 100),Z3386,Z5968⟩,⟨⟨(R u1 Z817 1),(R (R Z7529 u28 28) u116 116),(R u1 Z817 1),(R u1 Z817 1)⟩,Z2213,Z3858,Z6232⟩,⟨(R u87 (R u71 Z1171 71) 87),(R u57 (R u53 Z2518 53) 57),(R (R Z5313 u26 26) u90 90),Z6520⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6835,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1649,(R u121 Z2961 121),Z5650⟩,⟨⟨Z599,(R Z7200 u116 116),Z599,Z599⟩,(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),Z3572,Z6014⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z7595 u28 28) u116 116),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,Z2254,(R (R Z4939 u26 26) u90 90),Z6304⟩,⟨(R u57 Z1248 57),(R Z2612 u116 116),(R (R Z5341 u26 26) u90 90),Z6580⟩⟩,⟨⟨⟨(R u7 Z306 7),Z6894,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u65 Z1704 65),(R u121 Z3058 121),Z5777⟩,⟨⟨Z679,Z7287,Z679,Z679⟩,(R u104 (R u100 Z2067 100) 104),Z3710,Z6068⟩,⟨⟨(R u20 Z982 20),(R Z7732 u116 116),(R u20 Z982 20),(R u20 Z982 20)⟩,(R (R (R u45 Z2316 45) u46 46) u61 61),Z5024,Z6386⟩,⟨Z1372,Z2665,(R (R Z5376 u26 26) u90 90),Z6692⟩⟩,⟨⟨⟨(R u65 Z427 65),Z7042,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u100 Z1753 100),(R u126 Z3205 126),Z5844⟩,⟨⟨(R u7 Z716 7),Z7483,(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R Z2157 u46 46) u58 58),Z3776,Z6148⟩,⟨⟨Z1088,(R Z7840 u116 116),Z1088,Z1088⟩,Z2454,(R (R Z5221 u63 63) u127 127),Z6452⟩,⟨(R (R Z1445 u76 76) u84 84),(R u126 Z2815 126),(R (R Z5403 u26 26) u90 90),(R Z6746 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z6803,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1580,(R u121 Z2949 121),(R (R Z5571 u63 63) u127 127)⟩,⟨⟨(R u12 Z547 12),Z7104,(R u12 Z547 12),(R u12 Z547 12)⟩,(R u100 Z1853 100),Z3437,Z5978⟩,⟨⟨(R u65 Z845 65),(R Z7568 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,Z2233,Z3862,Z6248⟩,⟨(R u87 Z1177 87),(R u121 Z2547 121),(R (R Z5321 u26 26) u90 90),(R Z6528 u116 116)⟩⟩,⟨⟨⟨Z247,(R Z6839 u28 28),Z247,Z247⟩,(R (R Z1658 u94 94) u128 128),(R u126 (R u121 Z2992 121) 126),(R (R Z5737 u63 63) u127 127)⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z7212,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,(R u104 Z1951 104),Z3618,(R Z6022 u116 116)⟩,⟨⟨Z917,Z7627,Z917,Z917⟩,Z2269,(R (R Z4945 u26 26) u90 90),Z6324⟩,⟨(R u121 Z1276 121),Z2623,(R (R Z5346 u26 26) u90 90),(R Z6596 u116 116)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z6925,(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1734 u36 36),(R (R Z3092 u58 58) u64 64),Z5786⟩,⟨⟨Z689,Z7294,Z689,Z689⟩,(R u104 (R (R Z2080 u72 72) u103 103) 104),Z3716,Z6100⟩,⟨⟨(R (R u20 Z994 20) u28 28),(R Z7753 u28 28),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,(R u126 Z2388 126),(R (R Z5050 u63 63) u127 127),Z6408⟩,⟨Z1379,(R u20 Z2673 20),(R (R (R (R Z5381 u26 26) u63 63) u90 90) u127 127),Z6708⟩⟩,⟨⟨⟨Z440,Z7055,Z440,Z440⟩,Z1757,Z3319,Z5854⟩,⟨⟨(R u7 Z723 7),(R Z7491 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,Z2180,Z3789,Z6172⟩,⟨Z1115,(R (R (R Z2480 u40 40) u46 46) u64 64),Z5245,Z6468⟩,⟨Z1461,Z2825,(R (R Z5410 u26 26) u90 90),Z6753⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z6779,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u62 (R u30 Z1504 30) 62),(R (R (R Z2899 u40 40) u54 54) u64 64),Z5426⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z7075,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,(R (R Z1788 u3 3) u36 36),Z3337,(R (R Z5868 u63 63) u127 127)⟩,⟨⟨(R u12 Z777 12),(R Z7512 u28 28),(R u12 Z777 12),(R u12 Z777 12)⟩,Z2188,Z3824,(R Z6194 u28 28)⟩,⟨(R Z1128 u94 94),Z2493,Z5278,Z6498⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6811,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1606,(R u121 Z2954 121),(R (R Z5585 u63 63) u127 127)⟩,⟨⟨(R u12 Z555 12),(R (R Z7135 u28 28) u116 116),(R u12 Z555 12),(R u12 Z555 12)⟩,Z1871,Z3471,(R Z5992 u28 28)⟩,⟨⟨(R u65 Z856 65),(R Z7586 u116 116),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2242,Z3881,Z6268⟩,⟨(R u20 Z1200 20),(R (R Z2581 u54 54) u58 58),(R (R Z5331 u26 26) u90 90),(R Z6554 u28 28)⟩⟩,⟨⟨⟨Z290,Z6878,Z290,Z290⟩,(R u65 Z1692 65),(R u57 Z3022 57),Z5759⟩,⟨⟨Z652,Z7223,Z652,Z652⟩,Z1975,Z3644,Z6040⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z7685 u116 116),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,(R u100 Z2276 100),(R (R (R (R Z4951 u26 26) u63 63) u90 90) u127 127),Z6348⟩,⟨Z1352,Z2657,(R (R Z5366 u26 26) u90 90),Z6644⟩⟩,⟨⟨⟨(R u1 Z392 1),(R Z6961 u28 28),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1743,(R (R Z3119 u116 116) u128 128),(R (R Z5806 u63 63) u127 127)⟩,⟨⟨(R Z702 u94 94),(R Z7413 u28 28),(R Z702 u94 94),(R Z702 u94 94)⟩,(R u57 (R u45 Z2095 45) 57),Z3756,Z6116⟩,⟨⟨Z1054,(R (R Z7766 u28 28) u116 116),Z1054,Z1054⟩,(R Z2396 u109 109),(R (R Z5199 u26 26) u90 90),Z6428⟩,⟨Z1392,(R u53 Z2735 53),(R (R Z5388 u26 26) u90 90),Z6733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6790,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u62 (R u30 Z1516 30) 62),(R u104 Z2920 104),(R (R Z5498 u63 63) u127 127)⟩,⟨⟨(R Z519 u3 3),Z7084,(R Z519 u3 3),(R Z519 u3 3)⟩,Z1805,Z3382,Z5958⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),Z7521,(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,Z2198,Z3833,Z6220⟩,⟨(R u87 (R u71 Z1165 71) 87),Z2507,(R (R Z5306 u63 63) u127 127),Z6508⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6817,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1637,(R u121 Z2958 121),Z5638⟩,⟨⟨(R u12 Z564 12),Z7188,(R u12 Z564 12),(R u12 Z564 12)⟩,(R (R (R Z1920 u69 69) u103 103) u117 117),Z3509,Z6002⟩,⟨⟨Z897,(R Z7591 u28 28),Z897,Z897⟩,Z2248,Z4930,Z6292⟩,⟨Z1223,(R Z2608 u116 116),(R (R Z5337 u26 26) u90 90),(R Z6568 u28 28)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z6887,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,(R u65 Z1700 65),(R u121 Z3046 121),Z5772⟩,⟨⟨(R u30 Z658 30),(R Z7253 u28 28),(R u30 Z658 30),(R u30 Z658 30)⟩,(R u7 Z1995 7),Z3672,Z6056⟩,⟨⟨(R u20 Z976 20),(R Z7696 u28 28),(R u20 Z976 20),(R u20 Z976 20)⟩,(R u100 Z2285 100),Z4985,Z6368⟩,⟨(R Z1364 u28 28),(R Z2662 u116 116),(R (R (R (R Z5372 u26 26) u63 63) u90 90) u127 127),Z6660⟩⟩,⟨⟨⟨(R u65 Z421 65),Z7038,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u100 Z1750 100),(R u126 Z3197 126),(R (R Z5816 u63 63) u127 127)⟩,⟨⟨(R u7 Z710 7),(R Z7449 u28 28),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u121 Z2123 121),Z3762,Z6126⟩,⟨⟨Z1077,(R Z7828 u116 116),Z1077,Z1077⟩,(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),(R (R Z5205 u26 26) u90 90),(R Z6444 u116 116)⟩,⟨(R (R Z1442 u84 84) u90 90),(R u126 Z2809 126),(R (R Z5400 u26 26) u90 90),(R Z6738 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6796 u28 28),(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1574 u23 23),(R u57 Z2945 57),(R (R Z5520 u63 63) u127 127)⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z7096,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,(R u100 Z1848 100),Z3388,Z5970⟩,⟨⟨(R u1 Z823 1),Z7561,(R u1 Z823 1),(R u1 Z823 1)⟩,Z2220,Z3859,Z6236⟩,⟨(R u87 (R u71 Z1172 71) 87),(R u121 Z2535 121),(R (R Z5316 u26 26) u90 90),Z6522⟩⟩,⟨⟨⟨Z141,Z6836,Z141,Z141⟩,(R (R Z1654 u94 94) u128 128),(R u121 Z2962 121),(R (R Z5652 u63 63) u127 127)⟩,⟨⟨(R u45 Z609 45),Z7202,(R u45 Z609 45),(R u45 Z609 45)⟩,Z1924,Z3608,Z6016⟩,⟨⟨(R Z913 u84 84),(R Z7596 u28 28),(R Z913 u84 84),(R Z913 u84 84)⟩,(R u12 Z2255 12),(R (R Z4941 u26 26) u90 90),Z6306⟩,⟨(R u57 Z1250 57),Z2613,(R (R Z5342 u26 26) u90 90),Z6588⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u23 23),Z6897,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u23 23),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u23 23)⟩,Z1712,(R u121 Z3059 121),Z5780⟩,⟨⟨Z680,(R Z7288 u116 116),Z680,Z680⟩,(R u104 (R u100 Z2068 100) 104),Z3712,Z6076⟩,⟨⟨(R u20 Z983 20),(R Z7737 u28 28),(R u20 Z983 20),(R u20 Z983 20)⟩,(R (R (R u45 Z2318 45) u46 46) u61 61),(R (R Z5028 u63 63) u127 127),(R Z6394 u116 116)⟩,⟨Z1373,Z2667,(R (R Z5377 u26 26) u90 90),(R Z6694 u116 116)⟩⟩,⟨⟨⟨(R u65 Z428 65),(R Z7043 u28 28),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u100 Z1754 100),(R u126 Z3207 126),(R (R Z5846 u63 63) u127 127)⟩,⟨⟨(R u7 Z719 7),(R Z7484 u116 116),(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R Z2159 u46 46) u58 58),Z3780,(R Z6162 u116 116)⟩,⟨⟨Z1103,(R Z7842 u116 116),Z1103,Z1103⟩,Z2461,Z5222,(R Z6456 u28 28)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R u126 Z2816 126),(R (R Z5405 u26 26) u90 90),Z6749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z6804 u116 116),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u87 Z1581 87),(R u121 Z2950 121),Z5572⟩,⟨⟨(R u12 Z548 12),(R Z7105 u116 116),(R u12 Z548 12),(R u12 Z548 12)⟩,(R u104 (R u100 Z1855 100) 104),Z3439,Z5980⟩,⟨⟨(R u65 Z847 65),(R Z7578 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,Z2236,Z3863,Z6250⟩,⟨Z1182,(R u121 Z2548 121),(R (R Z5322 u26 26) u90 90),Z6532⟩⟩,⟨⟨⟨Z267,(R Z6844 u28 28),Z267,Z267⟩,Z1659,(R u126 (R u121 Z2996 121) 126),(R (R Z5752 u63 63) u127 127)⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),(R Z7213 u116 116),(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,(R u104 Z1954 104),Z3620,(R Z6024 u116 116)⟩,⟨⟨(R u20 Z926 20),(R Z7630 u116 116),(R u20 Z926 20),(R u20 Z926 20)⟩,(R u100 Z2270 100),(R (R Z4946 u26 26) u90 90),Z6328⟩,⟨(R u121 Z1277 121),Z2632,(R (R Z5347 u26 26) u90 90),Z6598⟩⟩,⟨⟨⟨(R u7 Z339 7),Z6928,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1735 u36 36),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z5787 u63 63) u127 127)⟩,⟨⟨Z691,Z7300,Z691,Z691⟩,Z2083,Z3719,Z6102⟩,⟨⟨Z1023,(R Z7755 u28 28),Z1023,Z1023⟩,(R u126 Z2390 126),(R (R Z5193 u26 26) u90 90),(R Z6410 u28 28)⟩,⟨Z1388,(R u20 Z2675 20),(R (R Z5383 u26 26) u90 90),(R Z6710 u116 116)⟩⟩,⟨⟨⟨(R u12 Z453 12),Z7061,(R u12 Z453 12),(R u12 Z453 12)⟩,Z1758,Z3321,Z5855⟩,⟨⟨(R u7 Z725 7),Z7494,(R u7 Z725 7),(R u7 Z725 7)⟩,Z2183,Z3803,Z6176⟩,⟨(R Z1123 u94 94),(R u104 Z2482 104),(R (R Z5267 u63 63) u127 127),Z6472⟩,⟨(R Z1495 u94 94),(R u53 Z2826 53),(R (R (R (R Z5411 u26 26) u63 63) u90 90) u127 127),(R Z6754 u28 28)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17116 ok17116)
