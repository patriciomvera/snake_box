import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s22940 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 15436144742) (lf 90117) (lf 90117)) (node (lf 26941189365801) (lf 792710508485935116) (lf 26941189365801) (lf 26941189365801)) (node (lf 122610110881943) (lf 999900282413105174) (lf 122610110881943) (lf 122610110881943)) (lf 1941725)) (node (node (lf 1663115) (lf 864785690750566444) (lf 1663115) (lf 1663115)) (node (lf 1564735) (lf 7231871349203642138632) (lf 1564735) (lf 1564735)) (node (lf 761941) (lf 104465953177632) (lf 761941) (lf 761941)) (lf 3309867)) (node (node (lf 7896026205551422750854) (lf 1026926274868150330) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 7822338331541218279556) (lf 891789696731185164) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407143526599) (lf 8191246172719034187814) (lf 131407143526599) (lf 131407143526599)) (lf 3375461)) (node (node (lf 12013887651) (lf 9150666034429723279432) (lf 12013887651) (lf 12013887651)) (node (lf 13758980237) (lf 8191102047635353419796) (lf 13758980237) (lf 13758980237)) (node (lf 16175194289) (lf 8191246185913173721150) (lf 16175194289) (lf 16175194289)) (lf 12214951990))) (node (node (node (lf 1597575) (lf 12214255656) (lf 1597575) (lf 1597575)) (node (lf 864788446912544912) (lf 5460866824533992112136) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526426882121) (lf 101165404782618) (lf 66526426882121) (lf 66526426882121)) (lf 3482023)) (node (node (lf 1302673) (lf 9150503889449974857772) (lf 1302673) (lf 1302673)) (node (lf 1441187619047702576) (lf 891813890416492552) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 122610245099679) (lf 999917870841004064) (lf 122610245099679) (lf 122610245099679)) (lf 3211583)) (node (node (lf 118759605043336) (lf 16107044922) (lf 118759605043336) (lf 118759605043336)) (node (lf 98531217785703672605851654) (lf 7010555458514021908492) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835899593) (lf 909828291610361904) (lf 136904835899593) (lf 136904835899593)) (lf 3375481)) (node (node (lf 1333091880732508196) (lf 9150666036628746534988) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 16174915785) (lf 1044939577087213588) (lf 16174915785) (lf 16174915785)) (node (lf 111830139851395718072385586) (lf 1071984267951456326) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1035937874518523976))) (node (node (node (lf 2483200005) (lf 1026932871938015272) (lf 2483200005) (lf 2483200005)) (node (lf 1458324) (lf 7305577260705321746440) (lf 1458324) (lf 1458324)) (node (lf 15101272277) (lf 882806692369694746) (lf 15101272277) (lf 15101272277)) (lf 3244303)) (node (node (lf 11879456909) (lf 136350985551916) (lf 11879456909) (lf 11879456909)) (node (lf 13624713411) (lf 1044943974328483848) (lf 13624713411) (lf 13624713411)) (node (lf 1859683) (lf 15570763812) (lf 1859683) (lf 1859683)) (lf 3227975)) (node (node (lf 10478164998020239933452) (lf 8486511185782886891584) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 1477229061188665412) (lf 7453376395475658784780) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 7584194605) (lf 1044953872617635888) (lf 7584194605) (lf 7584194605)) (lf 3383707)) (node (node (lf 90673421238059478307651620) (lf 136353669906516) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698586323) (lf 1071984264596013076) (lf 14698586323) (lf 14698586323)) (lf 7986798647) (lf 1008922874092453972))) (node (node (node (lf 1630343) (lf 1035951066443415592) (lf 1630343) (lf 1630343)) (node (lf 16711622839) (lf 7453178234893030866952) (lf 16711622839) (lf 16711622839)) (node (lf 122610245066907) (lf 104457765683232) (lf 122610245066907) (lf 122610245066907)) (lf 3178785)) (node (node (lf 1220629) (lf 8486457137089800208438) (lf 1220629) (lf 1220629)) (node (lf 117111478853827) (lf 7231799293808627335180) (lf 117111478853827) (lf 117111478853827)) (node (lf 107598678076771388835266596) (lf 7969786164642314584102) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3391829)) (node (node (lf 14966579351) (lf 9150539933640156676168) (lf 14966579351) (lf 14966579351)) (node (lf 8560262138234951729288) (lf 7969687075554907602964) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129856897071) (lf 127556637884486) (lf 62129856897071) (lf 62129856897071)) (lf 819749699509993516)) (node (node (lf 4228243499) (lf 126458870415456) (lf 4228243499) (lf 4228243499)) (node (lf 121510599237829) (lf 6494001593950499291158) (lf 121510599237829) (lf 121510599237829)) (lf 136904835801273) (lf 1026940571136852058)))) (node (node (node (node (lf 155659) (lf 16107266160) (lf 155659) (lf 155659)) (node (lf 62126769446957) (lf 104461859536932) (lf 62126769446957) (lf 62126769446957)) (node (lf 9076798002144061571270) (lf 7305793441184017317910) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 17249018049)) (node (node (lf 112711552835717) (lf 11543199788) (lf 112711552835717) (lf 112711552835717)) (node (lf 35738356211759) (lf 1044926382142177288) (lf 35738356211759) (lf 35738356211759)) (node (lf 14832853197) (lf 118759604551712) (lf 14832853197) (lf 14832853197)) (lf 3522861)) (node (node (lf 12416376969) (lf 1026930672914726970) (lf 12416376969) (lf 12416376969)) (node (lf 8412670172896167501956) (lf 855760899175383052) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 8781695141208057757862) (lf 8191327237512327004198) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3506533)) (node (node (lf 10773096719422698307588) (lf 8412670172889455689804) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 13758931085) (lf 7969759133148945661972) (lf 13758931085) (lf 13758931085)) (node (lf 17248952553) (lf 1044953873557159998) (lf 17248952553) (lf 17248952553)) (lf 954868683447631936))) (node (node (node (lf 1335443) (lf 125351036928040) (lf 1335443) (lf 1335443)) (node (lf 1080969475564880016) (lf 6124949611188743929864) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 66526963769417) (lf 972862187813208090) (lf 66526963769417) (lf 66526963769417)) (lf 3178761)) (node (node (lf 1302663) (lf 116559775957036) (lf 1302663) (lf 1302663)) (node (lf 141300197695665) (lf 127555697967112) (lf 141300197695665) (lf 141300197695665)) (node (lf 123160269340830) (lf 972868784883023908) (lf 123160269340830) (lf 123160269340830)) (lf 3375425)) (node (node (lf 86871821664394) (lf 8486403099391829803072) (lf 86871821664394) (lf 86871821664394)) (node (lf 127008023060679) (lf 855785093665898508) (lf 127008023060679) (lf 127008023060679)) (node (lf 1117020816129425608) (lf 7453340386469849055280) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3473785)) (node (node (lf 10994520702001000833034) (lf 8412679184486756958292) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 16174882961) (lf 1044942875622146068) (lf 16174882961) (lf 16174882961)) (lf 1859795) (lf 954875280517398604))) (node (node (node (lf 13221568645) (lf 963886874261880872) (lf 13221568645) (lf 13221568645)) (node (lf 30239992635415) (lf 1044916486537379848) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711950553) (lf 7305766421785276301338) (lf 16711950553) (lf 16711950553)) (lf 3162391)) (node (node (lf 1450129) (lf 8486367065097252634678) (lf 1450129) (lf 1450129)) (node (lf 14161600707) (lf 8191327221019652587528) (lf 14161600707) (lf 14161600707)) (node (lf 15369789635) (lf 909834881834975268) (lf 15369789635) (lf 15369789635)) (lf 3424585)) (node (node (lf 2214846491) (lf 125357211287616) (lf 2214846491) (lf 2214846491)) (node (lf 128106595147973) (lf 8191327223218675843084) (lf 128106595147973) (lf 128106595147973)) (node (lf 1974509) (lf 972881985465417790) (lf 1974509) (lf 1974509)) (lf 136348502523915)) (node (node (lf 97318390292621) (lf 123159664394326) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430134467) (lf 7453178242589612261398) (lf 14430134467) (lf 14430134467)) (lf 16712130743) (lf 14228185172))) (node (node (node (lf 79791760605864921497911300) (lf 1080989262411497512) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16711688377) (lf 792708304429383688) (lf 16711688377) (lf 16711688377)) (node (lf 999920078253801626) (lf 101166210138144) (lf 999920078253801626) (lf 999920078253801626)) (lf 3195173)) (node (node (lf 1220741) (lf 9150548930943806783542) (lf 1220741) (lf 1220741)) (node (lf 125908377182403) (lf 693631310845132812) (lf 125908377182403) (lf 125908377182403)) (node (lf 129757741859012) (lf 891813892429758502) (lf 129757741859012) (lf 129757741859012)) (lf 3359063)) (node (node (lf 6510092321) (lf 9150548940839411433544) (lf 6510092321) (lf 6510092321)) (node (lf 120410282221763) (lf 101165002129428) (lf 120410282221763) (lf 120410282221763)) (node (lf 16175194287) (lf 127556906319946) (lf 16175194287) (lf 16175194287)) (lf 864791193341919286)) (node (node (lf 7449600047) (lf 9150666049822886068324) (lf 7449600047) (lf 7449600047)) (node (lf 990910679573217428) (lf 7969741119849947774998) (lf 990910679573217428) (lf 990910679573217428)) (lf 1121531562716496056) (lf 14630871130)))) (node (node (node (node (lf 548883) (lf 94561892663336) (lf 548883) (lf 548883)) (node (lf 91882494582086001678942224) (lf 972874284387729456) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9076798002144061472918) (lf 7453376400973216923670) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1157561459784024256)) (node (node (lf 918828891648401546) (lf 8486367059599694495788) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 864796144030826654) (lf 7231916385199915925512) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1826911) (lf 891817184522125344) (lf 1826911) (lf 1826911)) (lf 3359031)) (node (node (lf 14563844233) (lf 13690830906) (lf 14563844233) (lf 14563844233)) (node (lf 56629748359235) (lf 7010510422517748121612) (lf 56629748359235) (lf 56629748359235)) (node (lf 132506789404901) (lf 909828291207708714) (lf 132506789404901) (lf 132506789404901)) (lf 3309935)) (node (node (lf 819750800901554310) (lf 8265105227498765598796) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8707854107422429315212) (lf 1044931880505704468) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9445818464107210014896) (lf 8191327254005001420868) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 1116998269764829248))) (node (node (node (lf 1089541) (lf 1035933474257109032) (lf 1089541) (lf 1089541)) (node (lf 1499315) (lf 7453115184498247565320) (lf 1499315) (lf 1499315)) (node (lf 119311441764553) (lf 7010510430214329516058) (lf 119311441764553) (lf 119311441764553)) (lf 3293449)) (node (node (lf 1187857) (lf 9150593961442522431532) (lf 1187857) (lf 1187857)) (node (lf 140750441873584) (lf 7305793433487435923464) (lf 140750441873584) (lf 140750441873584)) (node (lf 12986944728738600517664) (lf 855780690384781348) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3506497)) (node (node (lf 981871590588432522) (lf 9150503900445091135552) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 8486466154191170060422) (lf 127555697999884) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 130857723248842) (lf 7969876242132420296752) (lf 130857723248842) (lf 130857723248842)) (lf 3219847)) (node (node (lf 783720904639398026) (lf 119860995244116) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 131955087179920) (lf 1044943975133790228) (lf 131955087179920) (lf 131955087179920)) (lf 991349) (lf 1026932874287022156))) (node (node (node (lf 1105927) (lf 1117009263874179112) (lf 1105927) (lf 1105927)) (node (lf 11437512784544503578662) (lf 828744803935240200) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232909905995) (lf 7453376403172240179226) (lf 52232909905995) (lf 52232909905995)) (lf 3293463)) (node (node (lf 1812127763) (lf 8043681236124437119030) (lf 1812127763) (lf 1812127763)) (node (lf 1613893) (lf 6124985642184786214924) (lf 1613893) (lf 1613893)) (node (lf 15504007331) (lf 127556905418788) (lf 15504007331) (lf 15504007331)) (lf 3195211)) (node (node (lf 2080595991) (lf 131954281152576) (lf 2080595991) (lf 2080595991)) (node (lf 128107668906183) (lf 7305586274501646270484) (lf 128107668906183) (lf 128107668906183)) (node (lf 16175177957) (lf 891820490707484740) (lf 16175177957) (lf 16175177957)) (lf 117656804573224)) (node (node (lf 129753983303820) (lf 136353804124246) (lf 129753983303820) (lf 129753983303820)) (node (lf 1744981) (lf 891795194289324054) (lf 1744981) (lf 1744981)) (lf 1117028512710705334) (lf 1008923973335646294))) (node (node (node (lf 900799099506311300) (lf 15435874344) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 94905178124558541550665754) (lf 909801896485847048) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510321755) (lf 972868784883023904) (lf 6510321755) (lf 6510321755)) (lf 3227943)) (node (node (lf 1237015) (lf 123157516910646) (lf 1237015) (lf 1237015)) (node (lf 125908377215173) (lf 7305604284502109274124) (lf 125908377215173) (lf 125908377215173)) (node (lf 13208400242012121219142) (lf 127555698212902) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3490139)) (node (node (lf 2885984291) (lf 9150566955237920948296) (lf 2885984291) (lf 2885984291)) (node (lf 981896882577490058) (lf 999880487445200916) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 202317723713644) (lf 1071975470918910040) (lf 202317723713644) (lf 202317723713644)) (lf 1008906378532012043)) (node (node (lf 16040468655) (lf 136354877866086) (lf 16040468655) (lf 16040468655)) (node (lf 1761367) (lf 7453277321781414592534) (lf 1761367) (lf 1761367)) (lf 1007725) (lf 15033491552)))) (node (node (node (node (lf 1204357) (lf 1116987273641295912) (lf 1204357) (lf 1204357)) (node (lf 132504104607919) (lf 107764488511556) (lf 132504104607919) (lf 132504104607919)) (node (lf 48934106603593) (lf 8191327228716233981974) (lf 48934106603593) (lf 48934106603593)) (lf 3285391)) (node (node (lf 385055) (lf 7822338316140471222316) (lf 385055) (lf 385055)) (node (lf 864796144030826654) (lf 8191147077034557440008) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 52232909938767) (lf 909835981346619424) (lf 52232909938767) (lf 52232909938767)) (lf 3391803)) (node (node (lf 118757323341960) (lf 14630469690) (lf 118757323341960) (lf 118757323341960)) (node (lf 47834057990211) (lf 8191102043237306908684) (lf 47834057990211) (lf 47834057990211)) (node (lf 132506789404873) (lf 1044946175633473578) (lf 132506789404873) (lf 132506789404873)) (lf 3482023)) (node (node (lf 26940786663461) (lf 123158993305676) (lf 26940786663461) (lf 26940786663461)) (node (lf 6375989319) (lf 972878684514615316) (lf 6375989319) (lf 6375989319)) (node (lf 1007715) (lf 1044946177512521798) (lf 1007715) (lf 1007715)) (lf 918844284206678088))) (node (node (node (lf 4630585349) (lf 954873077803057192) (lf 4630585349) (lf 4630585349)) (node (lf 12282388627) (lf 5682263782215928414216) (lf 12282388627) (lf 12282388627)) (node (lf 15101272279) (lf 7453250302382673575962) (lf 15101272279) (lf 15101272279)) (lf 3244301)) (node (node (lf 2214731785) (lf 125355869110316) (lf 2214731785) (lf 2214731785)) (node (lf 5033746499) (lf 1044942874816839688) (lf 5033746499) (lf 5033746499)) (node (lf 17248821471) (lf 104465953177636) (lf 17248821471) (lf 17248821471)) (lf 3195205)) (node (node (lf 6241394715) (lf 9150548936441364922432) (lf 6241394715) (lf 6241394715)) (node (lf 48933166964805) (lf 1044939576550342668) (lf 48933166964805) (lf 48933166964805)) (node (lf 130857051963562) (lf 7969885249331675054128) (lf 130857051963562) (lf 130857051963562)) (lf 3441021)) (node (node (lf 59926672416811) (lf 9150611997831264501844) (lf 59926672416811) (lf 59926672416811)) (node (lf 5839167571) (lf 1044946174157078548) (lf 5839167571) (lf 5839167571)) (lf 8121147495) (lf 13691347020))) (node (node (node (lf 581639) (lf 1080981565829988392) (lf 581639) (lf 581639)) (node (lf 105015642841239) (lf 8191029983444245594120) (lf 105015642841239) (lf 105015642841239)) (node (lf 104576584825608357357961290) (lf 1044946174559731738) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3391773)) (node (node (lf 12013723795) (lf 9150485880549023481910) (lf 12013723795) (lf 12013723795)) (node (lf 55531042086981) (lf 7305577262904345001996) (lf 55531042086981) (lf 55531042086981)) (node (lf 59930162520133) (lf 7453250308979743342630) (lf 59930162520133) (lf 59930162520133)) (lf 3391821)) (node (node (lf 10671579287) (lf 7896161336625625464904) (lf 10671579287) (lf 10671579287)) (node (lf 128106595131529) (lf 6125012668180596998164) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676909) (lf 127556503666756) (lf 15906676909) (lf 15906676909)) (lf 136348502523944)) (node (node (lf 3288719399) (lf 131956025983066) (lf 3288719399) (lf 3288719399)) (node (lf 102762974726246480931749908) (lf 792716001010810902) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1693419988264583256) (lf 14362402902))) (node (node (node (lf 614411) (lf 819749694074175532) (lf 614411) (lf 614411)) (node (lf 499771) (lf 891787497707962376) (lf 499771) (lf 499771)) (node (lf 6510321749) (lf 882802288551657504) (lf 6510321749) (lf 6510321749)) (lf 3162411)) (node (node (lf 84023517546408279781031942) (lf 136351656640566) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 117111747289221) (lf 747674506507845644) (lf 117111747289221) (lf 117111747289221)) (node (lf 135805726957799) (lf 7969876236634862157862) (lf 135805726957799) (lf 135805726957799)) (lf 3408225)) (node (node (lf 6644129827) (lf 123158724870216) (lf 6644129827) (lf 6644129827)) (node (lf 100344827939107644646129676) (lf 828753600833699860) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 141303419363561) (lf 7453367415764194721854) (lf 141303419363561) (lf 141303419363561)) (lf 1116992772206690358)) (node (node (lf 12819226791) (lf 76974068629516) (lf 12819226791) (lf 12819226791)) (node (lf 52232641372183) (lf 882806692101259286) (lf 52232641372183) (lf 52232641372183)) (lf 761917) (lf 1117018061242564708))))) (node (node (node (node (node (lf 155653) (lf 15436177510) (lf 155653) (lf 155653)) (node (lf 35737416622121) (lf 855760903269236748) (lf 35737416622121) (lf 35737416622121)) (node (lf 135804250415303) (lf 127555698081814) (lf 135804250415303) (lf 135804250415303)) (lf 17181802716)) (node (node (lf 1155085) (lf 954857684640153644) (lf 1155085) (lf 1155085)) (node (lf 35738356244535) (lf 7305658325498614562824) (lf 35738356244535) (lf 35738356244535)) (node (lf 761933) (lf 107764488110112) (lf 761933) (lf 761933)) (lf 3326251)) (node (node (lf 10134659209) (lf 1080969471201902650) (lf 10134659209) (lf 10134659209)) (node (lf 8412634141899923931268) (lf 909804095509102604) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805726941383) (lf 1044943976341749798) (lf 135805726941383) (lf 135805726941383)) (lf 3391845)) (node (node (lf 15235113123) (lf 131954818023496) (lf 15235113123) (lf 15235113123)) (node (lf 112713566560397) (lf 1044926382947483668) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177961) (lf 1044943977952362558) (lf 16175177961) (lf 16175177961)) (lf 117656804573242))) (node (node (node (lf 1204363) (lf 112155286781992) (lf 1204363) (lf 1204363)) (node (lf 1080969475564880044) (lf 5534653800828964536328) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 53332287332425) (lf 855768595756744730) (lf 53332287332425) (lf 53332287332425)) (lf 3514795)) (node (node (lf 1433745) (lf 112161729380396) (lf 1433745) (lf 1433745)) (node (lf 1441187619047702560) (lf 909828288926007304) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 123160269373654) (lf 127557845057568) (lf 123160269373654) (lf 123160269373654)) (lf 3244351)) (node (node (lf 1269787) (lf 16643981370) (lf 1269787) (lf 1269787)) (node (lf 98531217821735768159698950) (lf 7231916387398939181068) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136905372803273) (lf 972878686393663536) (lf 136905372803273) (lf 136905372803273)) (lf 3408249)) (node (node (lf 1400875) (lf 131955086458956) (lf 1400875) (lf 1400875)) (node (lf 16175079629) (lf 7305793440084505690132) (lf 16175079629) (lf 16175079629)) (node (lf 2023651) (lf 1044953874362466378) (lf 2023651) (lf 2023651)) (lf 13422878792))) (node (node (node (lf 4630683653) (lf 1080976068271767592) (lf 4630683653) (lf 4630683653)) (node (lf 1507476) (lf 7453151213295266594824) (lf 1507476) (lf 1507476)) (node (lf 14564368585) (lf 909828290133966874) (lf 14564368585) (lf 14564368585)) (lf 3260687)) (node (node (lf 1187981) (lf 900819985864540214) (lf 1187981) (lf 1187981)) (node (lf 14161584323) (lf 8191264170624869285896) (lf 14161584323) (lf 14161584323)) (node (lf 6913040483) (lf 130854232637476) (lf 6913040483) (lf 6913040483)) (lf 3260743)) (node (node (lf 10478164998019837231116) (lf 9150593972437638709312) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 12101460469257547055112) (lf 7969885229540465754124) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7315693645) (lf 882809992917844030) (lf 7315693645) (lf 7315693645)) (lf 9060024331)) (node (node (lf 90673421238059478307651596) (lf 119861129461846) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14295916739) (lf 828747003898052630) (lf 14295916739) (lf 14295916739)) (lf 7986667575) (lf 1026937272333533268))) (node (node (node (lf 1122313) (lf 1117015860944044072) (lf 1122313) (lf 1122313)) (node (lf 136902151184567) (lf 1044919785072312328) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245001371) (lf 108856349065248) (lf 122610245001371) (lf 122610245001371)) (lf 3211553)) (node (node (lf 1220755) (lf 9150539923744552026166) (lf 1220755) (lf 1220755)) (node (lf 125907571876035) (lf 7453160222693544607756) (lf 125907571876035) (lf 125907571876035)) (node (lf 13134604257418382180388) (lf 8191147093527231856678) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3424597)) (node (node (lf 14966841503) (lf 116561655005256) (lf 14966841503) (lf 14966841503)) (node (lf 1663051) (lf 8191048004439824875540) (lf 1663051) (lf 1663051)) (node (lf 13503521126143398363182) (lf 1071965575314260038) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 963864887317676076)) (node (node (lf 7449468971) (lf 131956428636256) (lf 7449468971) (lf 7449468971)) (node (lf 119311307415701) (lf 828753600967917590) (lf 119311307415701) (lf 119311307415701)) (lf 1153058410315186392) (lf 1117012563415990362)))) (node (node (node (node (lf 286731) (lf 16644104312) (lf 286731) (lf 286731)) (node (lf 35737416572945) (lf 792724802137096230) (lf 35737416572945) (lf 35737416572945)) (node (lf 8191327264458147414166) (lf 7453367393773962166294) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 17248952545)) (node (node (lf 774698310208405636) (lf 7379562415175108132908) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 96111964126363120197550110) (lf 7305676339897124077576) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101305045) (lf 122058139484192) (lf 15101305045) (lf 15101305045)) (lf 3178801)) (node (node (lf 14563860617) (lf 1080973869248479290) (lf 14563860617) (lf 14563860617)) (node (lf 1630279) (lf 882782497342259212) (lf 1630279) (lf 1630279)) (node (lf 9076843046387410583718) (lf 1044953871946547238) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3539301)) (node (node (lf 56628540153895) (lf 8855392030659290234956) (lf 56628540153895) (lf 56628540153895)) (node (lf 14832738445) (lf 7231916391796985692180) (lf 14832738445) (lf 14832738445)) (node (lf 141303419314353) (lf 7453376426261984362564) (lf 141303419314353) (lf 141303419314353)) (lf 963875882433953856))) (node (node (node (lf 1597587) (lf 126450682773544) (lf 1597587) (lf 1597587)) (node (lf 1080969475564863632) (lf 6493884492663606050824) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 12691792317210438565960) (lf 855768595756777498) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3211529)) (node (node (lf 1433735) (lf 8412679162496524402732) (lf 1433735) (lf 1433735)) (node (lf 106115624272048) (lf 1071957875511640072) (lf 106115624272048) (lf 106115624272048)) (node (lf 1843297) (lf 855777391849848868) (lf 1843297) (lf 1843297)) (lf 3408193)) (node (node (lf 981871590588432522) (lf 9150485886046581620800) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 127008023044291) (lf 882806691430170636) (lf 127008023044291) (lf 127008023044291)) (node (lf 1117024664621465800) (lf 7969849220534656024624) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3506553)) (node (node (lf 10994520702000933650442) (lf 9150548947436481200212) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 16175079569) (lf 8781532965983954173972) (lf 16175079569) (lf 16175079569)) (lf 1859763) (lf 963882479503720524))) (node (node (node (lf 10000375941) (lf 1008922871206674472) (lf 10000375941) (lf 10000375941)) (node (lf 34638307581975) (lf 8781316786604770230280) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711885001) (lf 7453340374375221149722) (lf 16711885001) (lf 16711885001)) (lf 3211543)) (node (node (lf 1543675923) (lf 9150449851752004452406) (lf 1543675923) (lf 1543675923)) (node (lf 15235342531) (lf 1044953869933281288) (lf 15235342531) (lf 15235342531)) (node (lf 15369789603) (lf 972885277557686308) (lf 15369789603) (lf 15369789603)) (lf 3457353)) (node (node (lf 2214846487) (lf 9150620994035402981440) (lf 2214846487) (lf 2214846487)) (node (lf 14564270279) (lf 1044953870201716748) (lf 14564270279) (lf 14564270279)) (node (lf 1941733) (lf 999903583229689918) (lf 1941733) (lf 1941733)) (lf 100064886702120)) (node (node (lf 130304007577741) (lf 9150611998930776129622) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698569923) (lf 747680004065984534) (lf 14698569923) (lf 14698569923)) (lf 16577781975) (lf 14227767307))) (node (node (node (lf 9740205152082650513412) (lf 1117018059967332392) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 2039993) (lf 101164196823048) (lf 2039993) (lf 2039993)) (node (lf 990912328639266970) (lf 882796790993436704) (lf 990912328639266970) (lf 990912328639266970)) (lf 3227941)) (node (node (lf 14295408773) (lf 117659958689846) (lf 14295408773) (lf 14295408773)) (node (lf 117111747322053) (lf 6125012663782550487052) (lf 117111747322053) (lf 117111747322053)) (node (lf 129757943210180) (lf 909828290939273254) (lf 129757943210180) (lf 129757943210180)) (lf 3277145)) (node (node (lf 10625756967207516225552) (lf 117661166649416) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 13758980291) (lf 855765297221861396) (lf 13758980291) (lf 13758980291)) (node (lf 16040911023) (lf 1071967774337515594) (lf 16040911023) (lf 16040911023)) (lf 954863185889493046)) (node (node (lf 11879702699) (lf 131956697071716) (lf 11879702699) (lf 11879702699)) (node (lf 972894631594852500) (lf 7453250300183650320406) (lf 972894631594852500) (lf 972894631594852500)) (lf 1153058409375531192) (lf 1026943869671735392)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864785690750451752) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 91882494649641645491159056) (lf 972874284790382640) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 9076798001593970114710) (lf 7969885235038023893014) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3162371)) (node (node (lf 918828891447050372) (lf 9150449846254446313516) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105565935550638) (lf 7305703361494888349704) (lf 105565935550638) (lf 105565935550638)) (node (lf 53332690034775) (lf 909831583300042784) (lf 53332690034775) (lf 53332690034775)) (lf 3424567)) (node (node (lf 14564139157) (lf 14227767354) (lf 14564139157) (lf 14564139157)) (node (lf 47834058006599) (lf 7231871351402665394188) (lf 47834058006599) (lf 47834058006599)) (node (lf 136904835916005) (lf 972878685991010346) (lf 136904835916005) (lf 136904835916005)) (lf 3408241)) (node (node (lf 1035927981061849222) (lf 8412679180088710447180) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5302214727) (lf 882806691967041556) (lf 5302214727) (lf 5302214727)) (node (lf 1007735) (lf 1044953873959813188) (lf 1007735) (lf 1007735)) (lf 12886007872))) (node (node (node (lf 872488965) (lf 1116998268757737512) (lf 872488965) (lf 872488965)) (node (lf 1466531) (lf 8190984947447971807240) (lf 1466531) (lf 1466531)) (node (lf 136903762043093) (lf 7453232287984164061210) (lf 136903762043093) (lf 136903762043093)) (lf 3326217)) (node (node (lf 1140957193) (lf 123156845821996) (lf 1140957193) (lf 1140957193)) (node (lf 1597507) (lf 7453367386077380771848) (lf 1597507) (lf 1597507)) (node (lf 1585320401323098144) (lf 882802288551657508) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3522881)) (node (node (lf 2214813717) (lf 112163071557696) (lf 2214813717) (lf 2214813717)) (node (lf 1035945575462789254) (lf 7305766414088694906892) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 130857723248810) (lf 8191237171017337569328) (lf 130857723248810) (lf 130857723248810)) (lf 3375485)) (node (node (lf 1417261) (lf 8412724220483030745172) (lf 1417261) (lf 1417261)) (node (lf 131956429389968) (lf 8781541973183208931348) (lf 131956429389968) (lf 131956429389968)) (lf 958565) (lf 1026932874555457612))) (node (node (node (lf 73735) (lf 14227767336) (lf 73735) (lf 73735)) (node (lf 11437512784544503578646) (lf 7305586267904576503816) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232909905947) (lf 7969885237237047148570) (lf 52232909905947) (lf 52232909905947)) (lf 3326231)) (node (node (lf 10134659219) (lf 8265042165009354391606) (lf 10134659219) (lf 10134659219)) (node (lf 46734412161093) (lf 828743704692031500) (lf 46734412161093) (lf 46734412161093)) (node (lf 1859779) (lf 999917870841004068) (lf 1859779) (lf 1859779)) (lf 3244363)) (node (node (lf 4228112411) (lf 136352327729216) (lf 4228112411) (lf 4228112411)) (node (lf 128106595147913) (lf 7453160227091591118868) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175177933) (lf 909834889216999492) (lf 16175177933) (lf 16175177933)) (lf 123154362794024)) (node (node (lf 129754184654988) (lf 123159932829786) (lf 129754184654988) (lf 129754184654988)) (node (lf 48933972254741) (lf 909809593067241494) (lf 48933972254741) (lf 48933972254741)) (lf 2039929) (lf 1035945571099918422))) (node (node (node (lf 106507) (lf 1117024657037197352) (lf 106507) (lf 106507)) (node (lf 94905178115550791936065562) (lf 972852292208558088) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6241869909) (lf 999890383049900064) (lf 6241869909) (lf 6241869909)) (lf 3260711)) (node (node (lf 10256632915856606773254) (lf 125356540198966) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 117111478853765) (lf 7453178237092054122508) (lf 117111478853765) (lf 117111478853765)) (node (lf 13208400242012121219110) (lf 1071957877524906022) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3539291)) (node (node (lf 3422855203) (lf 119860189937736) (lf 3422855203) (lf 3422855203)) (node (lf 1679437) (lf 127553281196052) (lf 1679437) (lf 1679437)) (node (lf 1657386792662171696) (lf 127558248497246) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 1008906381418037302)) (node (node (lf 11745452199) (lf 136355548954736) (lf 11745452199) (lf 11745452199)) (node (lf 52232775721031) (lf 7969786155846221561878) (lf 52232775721031) (lf 52232775721031)) (lf 1007709) (lf 15033171979)))) (node (node (node (node (lf 1335429) (lf 11543085096) (lf 1335429) (lf 1335429)) (node (lf 132504104607917) (lf 107764488560708) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526426882133) (lf 1044953870872805398) (lf 66526426882133) (lf 66526426882133)) (lf 3293443)) (node (node (lf 81605370723245044590002182) (lf 7896125292435443646508) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015575691422) (lf 1044931879700398088) (lf 105015575691422) (lf 105015575691422)) (node (lf 12913153249393488019486) (lf 972886377069330464) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3440955)) (node (node (lf 118759605059732) (lf 15033172026) (lf 118759605059732) (lf 118759605059732)) (node (lf 56630151012419) (lf 1044926382410612748) (lf 56630151012419) (lf 56630151012419)) (node (lf 136904835915977) (lf 855785096081817648) (lf 136904835915977) (lf 136904835915977)) (lf 3359091)) (node (node (lf 22542605918217) (lf 8855464088253328293964) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449731143) (lf 127555698065428) (lf 7449731143) (lf 7449731143)) (node (lf 1007699) (lf 8191327255104513048646) (lf 1007699) (lf 1007699)) (lf 963880280480464968))) (node (node (node (lf 1409392645) (lf 1026930672914726952) (lf 1409392645) (lf 1409392645)) (node (lf 12416606357) (lf 666607513789169672) (lf 12416606357) (lf 12416606357)) (node (lf 136903762043081) (lf 7010555466210603302938) (lf 136903762043081) (lf 136903762043081)) (lf 3326221)) (node (node (lf 3288473609) (lf 126455380754476) (lf 3288473609) (lf 3288473609)) (node (lf 5570617411) (lf 7453376393276635529224) (lf 5570617411) (lf 5570617411)) (node (lf 15101305049) (lf 108863999754276) (lf 15101305049) (lf 15101305049)) (lf 3227973)) (node (node (lf 1812111373) (lf 117660629778496) (lf 1812111373) (lf 1812111373)) (node (lf 40136939708425) (lf 7305793435686459179020) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941613) (lf 8191246178216592326704) (lf 1941613) (lf 1941613)) (lf 3473789)) (node (node (lf 24741897609229) (lf 125358553464916) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107603027) (lf 8191327227616722354196) (lf 6107603027) (lf 6107603027)) (lf 8121147479) (lf 963886877550231636))) (node (node (node (lf 1122439) (lf 1117010363385823272) (lf 1122439) (lf 1122439)) (node (lf 9076626847213796245654) (lf 1044917586049024008) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 104576584825608357357961242) (lf 8781559990880253329434) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3440925)) (node (node (lf 14161207443) (lf 109963377180726) (lf 14161207443) (lf 14161207443)) (node (lf 97926090784102505085681668) (lf 7453151215494289850380) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13134604257418382426180) (lf 828759099599880230) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3490125)) (node (node (lf 12819095707) (lf 8043735289215570313288) (lf 12819095707) (lf 12819095707)) (node (lf 15638143177) (lf 828747003763834900) (lf 15638143177) (lf 15638143177)) (node (lf 15906480301) (lf 1071964475802632260) (lf 15906480301) (lf 15906480301)) (lf 1105960)) (node (node (lf 4228259887) (lf 136354072559706) (lf 4228259887) (lf 4228259887)) (node (lf 102762974726248130400518164) (lf 891795194289356822) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 206716307144792) (lf 14362001419))) (node (node (node (lf 1155211) (lf 7084369473998944649260) (lf 1155211) (lf 1155211)) (node (lf 4362575917) (lf 909801896485879816) (lf 4362575917) (lf 4362575917)) (node (lf 6510321741) (lf 891809487940616224) (lf 6510321741) (lf 6510321741)) (lf 3195179)) (node (node (lf 14429642899) (lf 900825483422728250) (lf 14429642899) (lf 14429642899)) (node (lf 125907840311429) (lf 792710503452639244) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407277777095) (lf 1044942876830105638) (lf 131407277777095) (lf 131407277777095)) (lf 3440993)) (node (node (lf 11476983971) (lf 9150611991234194735176) (lf 11476983971) (lf 11476983971)) (node (lf 13758980293) (lf 7231871355800711905300) (lf 13758980293) (lf 13758980293)) (node (lf 16175194345) (lf 8191237178713918963774) (lf 16175194345) (lf 16175194345)) (lf 12214255623)) (node (node (lf 16040452263) (lf 747674511809495052) (lf 16040452263) (lf 16040452263)) (node (lf 103367511432038939215151174) (lf 891813891356016662) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 14020074998952721350716) (lf 15301640203))))) (node (node (node (node (node (lf 286725) (lf 16107233392) (lf 286725) (lf 286725)) (node (lf 35737416605737) (lf 91267719807008) (lf 35737416605737) (lf 35737416605737)) (node (lf 119311441649815) (lf 1071957876451164182) (lf 119311441649815) (lf 119311441649815)) (lf 17249018097)) (node (node (lf 5167751181) (lf 1026915279751823404) (lf 5167751181) (lf 5167751181)) (node (lf 35738356244527) (lf 7453232278088559411208) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101305051) (lf 108863999754272) (lf 15101305051) (lf 15101305051)) (lf 3391789)) (node (node (lf 12416376981) (lf 1116998268757737530) (lf 12416376981) (lf 12416376981)) (node (lf 8412670170696942895236) (lf 747674506507878412) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870068535266394310) (lf 8191264187117543702566) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3424613)) (node (node (lf 1017911383730471075) (lf 136352864600136) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 14832738501) (lf 8781397857995132813332) (lf 14832738501) (lf 14832738501)) (node (lf 132507057856689) (lf 7969903271426765963326) (lf 132507057856689) (lf 132507057856689)) (lf 475147))) (node (node (node (lf 1335435) (lf 116553870164008) (lf 1335435) (lf 1335435)) (node (lf 1080961229026328720) (lf 5682227753418909384712) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 66526963769429) (lf 891797393312579610) (lf 66526963769429) (lf 66526963769429)) (lf 3547567)) (node (node (lf 1302667) (lf 8412670155297269645356) (lf 1302667) (lf 1302667)) (node (lf 1441187618913386528) (lf 972878683709308936) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1008928926708973726) (lf 101166210138148) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3277119)) (node (node (lf 6107389979) (lf 7527172407557188288576) (lf 6107389979) (lf 6107389979)) (node (lf 118210990497987) (lf 7453277316283856453644) (lf 118210990497987) (lf 118210990497987)) (node (lf 1117024664621465828) (lf 999900284157935664) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3424633)) (node (node (lf 90067113590792198824411146) (lf 136353133035596) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16174915729) (lf 7453367392674450538516) (lf 16174915729) (lf 16174915729)) (node (lf 2023635) (lf 1044957173836922968) (lf 2023635) (lf 2023635)) (lf 13422911560))) (node (node (node (lf 9463472261) (lf 1117004865827602472) (lf 9463472261) (lf 9463472261)) (node (lf 1499191) (lf 7969660047360073564168) (lf 1499191) (lf 1499191)) (node (lf 16711885013) (lf 972878684917268506) (lf 16711885013) (lf 16711885013)) (lf 3293455)) (node (node (lf 11879456905) (lf 12214288438) (lf 11879456905) (lf 11879456905)) (node (lf 15235326147) (lf 1044946173351772168) (lf 15235326147) (lf 15235326147)) (node (lf 15504023779) (lf 882809985133166628) (lf 15504023779) (lf 15504023779)) (lf 3293511)) (node (node (lf 10478164998020239884300) (lf 123158187999296) (lf 10478164998020239884300) (lf 10478164998020239884300)) (node (lf 1477229061188665352) (lf 1044943974596919308) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 7315693613) (lf 891817192172601406) (lf 7315693613) (lf 7315693613)) (lf 117656804573195)) (node (node (lf 90673421238057828838834188) (lf 8412724221582542372950) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14295916691) (lf 7231817313704694988822) (lf 14295916691) (lf 14295916691)) (lf 16712130791) (lf 1035944471588290644))) (node (node (node (lf 9740061023700435124228) (lf 15033172008) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 16711622839) (lf 74769206870024) (lf 16711622839) (lf 16711622839)) (node (lf 999920078253867210) (lf 111055640756256) (lf 999920078253867210) (lf 999920078253867210)) (lf 3244321)) (node (node (lf 14295408787) (lf 116560447045686) (lf 14295408787) (lf 14295408787)) (node (lf 117111747289283) (lf 7969669056758351577100) (lf 117111747289283) (lf 117111747289283)) (node (lf 1062977070778040516) (lf 855785095410728998) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3473749)) (node (node (lf 4362346527) (lf 8265105225299742343240) (lf 4362346527) (lf 4362346527)) (node (lf 99739700883462732043010058) (lf 81366276636692) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1648379043718479918) (lf 972888582535184458) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 11543085067)) (node (node (lf 4228243495) (lf 136354475212896) (lf 4228243495) (lf 4228243495)) (node (lf 121510330671253) (lf 7305658333195195957270) (lf 121510330671253) (lf 121510330671253)) (lf 1153058410315186360) (lf 14630838362)))) (node (node (node (node (lf 548875) (lf 16643981323) (lf 548875) (lf 548875)) (node (lf 62126769446953) (lf 909818392046288934) (lf 62126769446953) (lf 62126769446953)) (node (lf 9076798002144061571222) (lf 7969876227838769135638) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 17248952513)) (node (node (lf 918813498284261508) (lf 7822284272944942678060) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11732417495893935505438) (lf 7453250292487068925960) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101305037) (lf 15570763808) (lf 15101305037) (lf 15101305037)) (lf 3211569)) (node (node (lf 14564139159) (lf 1117002666804314170) (lf 14564139159) (lf 14564139159)) (node (lf 43435608825923) (lf 909804095509135372) (lf 43435608825923) (lf 43435608825923)) (node (lf 9076870068535266164902) (lf 7010555475006696325162) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3457383)) (node (node (lf 88858040197222780681601030) (lf 9150539935839179931724) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15906480269) (lf 7305703368091958116372) (lf 15906480269) (lf 15906480269)) (node (lf 16175145137) (lf 8191246189211708604484) (lf 16175145137) (lf 16175145137)) (lf 981890281211904064))) (node (node (node (lf 1597603) (lf 136347495383080) (lf 1597603) (lf 1597603)) (node (lf 1466419) (lf 828739306377019400) (lf 1466419) (lf 1466419)) (node (lf 12691900407449987498056) (lf 909811792090529818) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3227913)) (node (node (lf 1433759) (lf 117659287601196) (lf 1433759) (lf 1433759)) (node (lf 140750441922744) (lf 7453340364479616499720) (lf 140750441922744) (lf 140750441922744)) (node (lf 53332690018337) (lf 909820588183601188) (lf 53332690018337) (lf 53332690018337)) (lf 3440961)) (node (node (lf 119857371897994) (lf 109964048269376) (lf 119857371897994) (lf 119857371897994)) (node (lf 963880284776317062) (lf 891813890684928012) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1117024664621449416) (lf 7305793455477668479024) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3539321)) (node (node (lf 11745468587) (lf 117661971955796) (lf 11745468587) (lf 11745468587)) (node (lf 131956429390024) (lf 7453376399873705295892) (lf 131956429390024) (lf 131956429390024)) (lf 1728691) (lf 981896878281670732))) (node (node (node (lf 13221601413) (lf 1026937269984591912) (lf 13221601413) (lf 13221601413)) (node (lf 65425170161687) (lf 675614713043927048) (lf 65425170161687) (lf 65425170161687)) (node (lf 9150593986187843240136) (lf 1044939577489866778) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3227927)) (node (node (lf 1812111379) (lf 105565330604086) (lf 1812111379) (lf 1812111379)) (node (lf 14161633475) (lf 1044957168468213768) (lf 14161633475) (lf 14161633475)) (node (lf 1892579) (lf 909835981346619428) (lf 1892579) (lf 1892579)) (lf 3490121)) (node (node (lf 4228128799) (lf 126456722931776) (lf 4228128799) (lf 4228128799)) (node (lf 15638012103) (lf 1044957168736649228) (lf 15638012103) (lf 15638012103)) (node (lf 1941709) (lf 127556101013566) (lf 1941709) (lf 1941709)) (lf 112159246352424)) (node (node (lf 129754184655018) (lf 125358687682646) (lf 129754184655018) (lf 129754184655018)) (node (lf 14698569875) (lf 101165136347158) (lf 14698569875) (lf 14698569875)) (lf 16577781943) (lf 14228217940))) (node (node (node (lf 9740205152083120300038) (lf 15301640232) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 34638576050203) (lf 855758700152094728) (lf 34638576050203) (lf 34638576050203)) (node (lf 999919527894007962) (lf 891803990382395424) (lf 999919527894007962) (lf 999919527894007962)) (lf 3162407)) (node (node (lf 1745045) (lf 119858981978166) (lf 1745045) (lf 1745045)) (node (lf 125907840344261) (lf 828747003226963980) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892455) (lf 972878685722574886) (lf 1892455) (lf 1892455)) (lf 3359067)) (node (node (lf 1335331) (lf 8412697192288196706376) (lf 1335331) (lf 1335331)) (node (lf 14698520779) (lf 891794094777696276) (lf 14698520779) (lf 14698520779)) (node (lf 131957436235950) (lf 999917876880851032) (lf 131957436235950) (lf 131957436235950)) (lf 963870384875814966)) (node (node (lf 11879702695) (lf 136354743648356) (lf 11879702695) (lf 11879702695)) (node (lf 990909030104334484) (lf 828759098526138390) (lf 990909030104334484) (lf 990909030104334484)) (lf 1007707) (lf 1035951068658057312)))) (node (node (node (node (lf 1106053) (lf 918828887084204072) (lf 1106053) (lf 1106053)) (node (lf 106114751783085) (lf 104465953628222) (lf 106114751783085) (lf 106114751783085)) (node (lf 1777753) (lf 8191246163922941165590) (lf 1777753) (lf 1777753)) (lf 3195139)) (node (node (lf 139275) (lf 105564659515436) (lf 139275) (lf 139275)) (node (lf 105565935550622) (lf 7453277314084833198088) (lf 105565935550622) (lf 105565935550622)) (node (lf 53332690034767) (lf 999906875724562464) (lf 53332690034767) (lf 53332690034767)) (lf 3522871)) (node (node (lf 14564139145) (lf 14362001466) (lf 14564139145) (lf 14564139145)) (node (lf 56630151028807) (lf 7305658327697637818380) (lf 56630151028807) (lf 56630151028807)) (node (lf 128108608659657) (lf 7453340383171314171946) (lf 128108608659657) (lf 128108608659657)) (lf 3441009)) (node (node (lf 1035927981531652230) (lf 8412697194487219961932) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6375989323) (lf 891813891221798932) (lf 6375989323) (lf 6375989323)) (node (lf 974947) (lf 1044957172494745668) (lf 974947) (lf 974947)) (lf 12885426187))) (node (node (node (lf 1409359877) (lf 12885426216) (lf 1409359877) (lf 1409359877)) (node (lf 1466515) (lf 1044912088490803208) (lf 1466515) (lf 1466515)) (node (lf 14564384981) (lf 1044926383350136858) (lf 14564384981) (lf 14564384981)) (lf 3178765)) (node (node (lf 2214731789) (lf 8855464070661142249516) (lf 2214731789) (lf 2214731789)) (node (lf 4765294659) (lf 7969876220142187741192) (lf 4765294659) (lf 4765294659)) (node (lf 15101321437) (lf 909823886718533668) (lf 15101321437) (lf 15101321437)) (lf 3547567)) (node (node (lf 2214813709) (lf 9150539929242110165056) (lf 2214813709) (lf 2214813709)) (node (lf 1035945575395639430) (lf 7453340366678639755276) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 130857723052202) (lf 1044942877501194288) (lf 130857723052202) (lf 130857723052202)) (lf 3391869)) (node (node (lf 26941055131685) (lf 9150593983432754987092) (lf 26941055131685) (lf 26941055131685)) (node (lf 131956429357200) (lf 7969903248337021779988) (lf 131956429357200) (lf 131956429357200)) (lf 958549) (lf 1035940073541779532))) (node (node (node (lf 188423) (lf 1008923970718318632) (lf 188423) (lf 188423)) (node (lf 11437512780695877238806) (lf 7453160220494521352200) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232909840411) (lf 7969903251635556663322) (lf 52232909840411) (lf 52232909840411)) (lf 3277083)) (node (node (lf 10403094675) (lf 8412616117599299239990) (lf 10403094675) (lf 10403094675)) (node (lf 55530505183301) (lf 7010429357724455305228) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859747) (lf 828755801064947750) (lf 1859747) (lf 1859747)) (lf 3293515)) (node (node (lf 4228112407) (lf 8265060189303468556360) (lf 4228112407) (lf 4228112407)) (node (lf 15638012101) (lf 1044917586854330388) (lf 15638012101) (lf 15638012101)) (node (lf 16175177901) (lf 972885284000301124) (lf 16175177901) (lf 16175177901)) (lf 125353386082344)) (node (node (lf 1433647) (lf 125358956118106) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400632900) (lf 972859988789952534) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1693419988264583256) (lf 1080981567373705302))) (node (node (node (lf 221195) (lf 16107044904) (lf 221195) (lf 221195)) (node (lf 4362575931) (lf 127552475889672) (lf 4362575931) (lf 4362575931)) (node (lf 6241869901) (lf 127554489204768) (lf 6241869901) (lf 6241869901)) (lf 3309863)) (node (node (lf 10256777031044682629126) (lf 126456051843126) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 125907571875973) (lf 7969687071156861091852) (lf 125907571875973) (lf 125907571875973)) (node (lf 13208400238163494748198) (lf 7453340380972290916390) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3277151)) (node (node (lf 6644080675) (lf 8412724213885960978504) (lf 6644080675) (lf 6644080675)) (node (lf 42336231399437) (lf 909808493555646484) (lf 42336231399437) (lf 42336231399437)) (node (lf 202317723713584) (lf 1071978769453793374) (lf 202317723713584) (lf 202317723713584)) (lf 1026920779927552054)) (node (node (lf 12819226795) (lf 630578722877046792) (lf 12819226795) (lf 12819226795)) (node (lf 52232775720983) (lf 1044931880639922198) (lf 52232775720983) (lf 52232775720983)) (lf 893021) (lf 15033524320)))) (node (node (node (node (lf 1597573) (lf 864791188308672552) (lf 1597573) (lf 1597573)) (node (lf 132503030833297) (lf 15570763899) (lf 132503030833297) (lf 132503030833297)) (node (lf 53332287348809) (lf 84664811520026) (lf 53332287348809) (lf 53332287348809)) (lf 3318163)) (node (node (lf 1187979) (lf 8412634126500250615852) (lf 1187979) (lf 1187979)) (node (lf 1581121) (lf 855785093397463048) (lf 1581121) (lf 1581121)) (node (lf 123710025195735) (lf 127556636950560) (lf 123710025195735) (lf 123710025195735)) (lf 3506491)) (node (node (lf 972878684649324680) (lf 15301640250) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 56630687883331) (lf 7453250294686092181516) (lf 56630687883331) (lf 56630687883331)) (node (lf 136905372803301) (lf 882806693846089776) (lf 136905372803301) (lf 136905372803301)) (lf 3391859)) (node (node (lf 26940786663433) (lf 9150611993433217990732) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449862223) (lf 7305766418486741418004) (lf 7449862223) (lf 7449862223)) (node (lf 811091) (lf 1044953874094030918) (lf 811091) (lf 811091)) (lf 1008916276754251848))) (node (node (node (lf 2483134469) (lf 13422362664) (lf 2483134469) (lf 2483134469)) (node (lf 1507506) (lf 6124985639985762959368) (lf 1507506) (lf 1507506)) (node (lf 14564384969) (lf 7453277323980437848090) (lf 14564384969) (lf 14564384969)) (lf 3162383)) (node (node (lf 3288604689) (lf 9150666019036560490540) (lf 3288604689) (lf 3288604689)) (node (lf 6644359235) (lf 7969885227341442498568) (lf 6644359235) (lf 6644359235)) (node (lf 17248821465) (lf 111063023042596) (lf 17248821465) (lf 17248821465)) (lf 3162439)) (node (node (lf 2214764557) (lf 8265123235300205346880) (lf 2214764557) (lf 2214764557)) (node (lf 48933166964745) (lf 7453367388276404027404) (lf 48933166964745) (lf 48933166964745)) (node (lf 7584194661) (lf 1044943977012838448) (lf 7584194661) (lf 7584194661)) (lf 3506557)) (node (node (lf 59926403964941) (lf 126458065109076) (lf 59926403964941) (lf 59926403964941)) (node (lf 6107619411) (lf 1044953870738587668) (lf 6107619411) (lf 6107619411)) (lf 8121147447) (lf 981901276328181844))) (node (node (node (lf 1237127) (lf 14362001448) (lf 1237127) (lf 1237127)) (node (lf 12953526455) (lf 693629111553441800) (lf 12953526455) (lf 12953526455)) (node (lf 104576584816600607743361050) (lf 91262015537184) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3490077)) (node (node (lf 12013756563) (lf 8486421108292781178934) (lf 12013756563) (lf 12013756563)) (node (lf 97926681079912863791333380) (lf 8191020978444014092300) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13134604257418382426148) (lf 7305703377987562766374) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3539277)) (node (node (lf 14966579355) (lf 8265096218100487585864) (lf 14966579355) (lf 14966579355)) (node (lf 14564270217) (lf 7010456383720266088468) (lf 14564270217) (lf 14564270217)) (node (lf 1957999) (lf 972886383511928902) (lf 1957999) (lf 1957999)) (lf 327691)) (node (node (lf 7449485359) (lf 9150612004428334268512) (lf 7449485359) (lf 7449485359)) (node (lf 119311307530437) (lf 909809593067274262) (lf 119311307530437) (lf 119311307530437)) (lf 141303956185305) (lf 14362435670))) (node (node (node (lf 1269899) (lf 9150404810258172526636) (lf 1269899) (lf 1269899)) (node (lf 532541) (lf 972852292208590856) (lf 532541) (lf 532541)) (node (lf 794717) (lf 909823886718533664) (lf 794717) (lf 794717)) (lf 3244331)) (node (node (lf 14429708439) (lf 918839882200645690) (lf 14429708439) (lf 14429708439)) (node (lf 125908377182341) (lf 101164465258508) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407277777063) (lf 7453376409769309945894) (lf 131407277777063) (lf 131407277777063)) (lf 3490145)) (node (node (lf 12013854883) (lf 125357748158536) (lf 12013854883) (lf 12013854883)) (node (lf 14832738507) (lf 7305658332095684329492) (lf 14832738507) (lf 14832738507)) (node (lf 132507192074417) (lf 7453376422963449479230) (lf 132507192074417) (lf 132507192074417)) (lf 12214919222)) (node (node (lf 16040583343) (lf 747674512212148236) (lf 16040583343) (lf 16040583343)) (node (lf 119311441748167) (lf 909828289865531414) (lf 119311441748167) (lf 119311441748167)) (lf 2105581) (lf 15301959780))))) (node (node (node (node (node (lf 548869) (lf 16107044875) (lf 548869) (lf 548869)) (node (lf 62125695672361) (lf 96765278027812) (lf 62125695672361) (lf 62125695672361)) (node (lf 122609976533143) (lf 7453340372176197894166) (lf 122609976533143) (lf 122609976533143)) (lf 17249018081)) (node (node (lf 81000834017446539126980612) (lf 1116987273641410604) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35738356244511) (lf 7969741112153366380552) (lf 35738356244511) (lf 35738356244511)) (node (lf 14832853205) (lf 111063023042592) (lf 14832853205) (lf 14832853205)) (lf 3457325)) (node (node (lf 14563860629) (lf 12885426234) (lf 14563860629) (lf 14563860629)) (node (lf 8412670172895966150788) (lf 792710503452672012) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870068535266394278) (lf 1044946175365038118) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3457381)) (node (node (lf 55528357437477) (lf 8265096220299510841420) (lf 55528357437477) (lf 55528357437477)) (node (lf 15906480325) (lf 7453250299084138692628) (lf 15906480325) (lf 15906480325)) (node (lf 16175177905) (lf 1044946176975650878) (lf 16175177905) (lf 16175177905)) (lf 1138746))) (node (node (node (lf 1597579) (lf 117653516009512) (lf 1597579) (lf 1597579)) (node (lf 8855301943827497320592) (lf 630578716770140168) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 66526426865737) (lf 909811792090497050) (lf 66526426865737) (lf 66526426865737)) (lf 3383707)) (node (node (lf 1433739) (lf 8855392013067104190508) (lf 1433739) (lf 1433739)) (node (lf 106115691389105) (lf 999900281473581064) (lf 106115691389105) (lf 106115691389105)) (node (lf 123160269373598) (lf 909818389160312868) (lf 123160269373598) (lf 123160269373598)) (lf 3350935)) (node (node (lf 85232590957989897410068490) (lf 8412616123096857378880) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 127007083520195) (lf 8191147079233580695564) (lf 127007083520195) (lf 127007083520195)) (node (lf 1080992019110461640) (lf 127555698294832) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3449251)) (node (node (lf 10994466657705893576714) (lf 8265105231896812109908) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 16175079625) (lf 8191237155624174780436) (lf 16175079625) (lf 16175079625)) (node (lf 2023603) (lf 1071984269159415896) (lf 2023603) (lf 2023603)) (lf 954875280248963148))) (node (node (node (lf 10000343173) (lf 13690830888) (lf 10000343173) (lf 10000343173)) (node (lf 34638307680279) (lf 8191020976244990836744) (lf 34638307680279) (lf 34638307680279)) (node (lf 15101272265) (lf 999900282681540634) (lf 15101272265) (lf 15101272265)) (lf 3326223)) (node (node (lf 1187977) (lf 7379562420672666271798) (lf 1187977) (lf 1187977)) (node (lf 13624729795) (lf 8781559980984648679432) (lf 13624729795) (lf 13624729795)) (node (lf 1876195) (lf 909831583300042788) (lf 1876195) (lf 1876195)) (lf 3342663)) (node (node (lf 1302559) (lf 9150611986836148224064) (lf 1302559) (lf 1302559)) (node (lf 13490512069) (lf 1044946173620207628) (lf 13490512069) (lf 13490512069)) (node (lf 7315497005) (lf 909831590682116158) (lf 7315497005) (lf 7315497005)) (lf 123154362793995)) (node (node (lf 90673421238059478307602444) (lf 9150593984532266614870) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14698602707) (lf 7305604289999667413014) (lf 14698602707) (lf 14698602707)) (lf 16712130775) (lf 1117009264881107028))) (node (node (node (lf 9740205138888510980100) (lf 1035953265466703912) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1581241) (lf 747672307484590088) (lf 1581241) (lf 1581241)) (node (lf 999920078253867162) (lf 792724797103849504) (lf 999920078253867162) (lf 999920078253867162)) (lf 3277089)) (node (node (lf 14295408787) (lf 8265105215404137693238) (lf 14295408787) (lf 14295408787)) (node (lf 125907840311491) (lf 1044917586317459468) (lf 125907840311491) (lf 125907840311491)) (node (lf 129757943210210) (lf 882806693175001126) (lf 129757943210210) (lf 129757943210210)) (lf 3490133)) (node (node (lf 4362346513) (lf 8412679177889687191624) (lf 4362346513) (lf 4362346513)) (node (lf 12175202411205714526218) (lf 747678904554356756) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16175194343) (lf 999910180299456586) (lf 16175194343) (lf 16175194343)) (lf 11543863340)) (node (node (lf 7449468967) (lf 126459138850916) (lf 7449468967) (lf 7449468967)) (node (lf 990910679573217476) (lf 7453232285785140805654) (lf 990910679573217476) (lf 990910679573217476)) (lf 1153058410315055288) (lf 14630469643)))) (node (node (node (node (lf 286739) (lf 16644137080) (lf 286739) (lf 286739)) (node (lf 91880723694654925561987088) (lf 909818392448942118) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 9076770979996205891734) (lf 1044942875756363798) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 17248821441)) (node (node (lf 7527046280383705464964) (lf 8043645201829859950636) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11732412989545260630046) (lf 828759097586614280) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14832804045) (lf 130854232637472) (lf 14832804045) (lf 14832804045)) (lf 3309873)) (node (node (lf 12416360585) (lf 13422362682) (lf 12416360585) (lf 12416360585)) (node (lf 47833655337027) (lf 828753600296828940) (lf 47833655337027) (lf 47833655337027)) (node (lf 9076870067985174806694) (lf 7453277332776530870314) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3285391)) (node (node (lf 88859811084653856798556166) (lf 116561923440716) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121509793800333) (lf 7453277320681902964756) (lf 121509793800333) (lf 121509793800333)) (node (lf 17248952497) (lf 1044943978355015748) (lf 17248952497) (lf 17248952497)) (lf 1008911878976176192))) (node (node (node (lf 7158066364012550996100) (lf 475176) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959873587) (lf 7305541231908302716936) (lf 3959873587) (lf 3959873587)) (node (lf 123709622509781) (lf 828753601236353050) (lf 123709622509781) (lf 123709622509781)) (lf 3260681)) (node (node (lf 783713206245867654) (lf 119858310889516) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 140750441922736) (lf 1044939576281907208) (lf 140750441922736) (lf 140750441922736)) (node (lf 1585320401457348696) (lf 101166881308708) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3473729)) (node (node (lf 119857170497674) (lf 7822338327135587500096) (lf 119857170497674) (lf 119857170497674)) (node (lf 1035937878814244998) (lf 909828289194442764) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040681643) (lf 7453367408067613327408) (lf 16040681643) (lf 16040681643)) (lf 3187075)) (node (node (lf 11611234467) (lf 8265123246295321624660) (lf 11611234467) (lf 11611234467)) (node (lf 123158994157712) (lf 8191246162823429537812) (lf 123158994157712) (lf 123158994157712)) (lf 135255098540210) (lf 1008918476045942860))) (node (node (node (lf 13221666949) (lf 1080980466318344232) (lf 13221666949) (lf 13221666949)) (node (lf 65424633159703) (lf 6493929528659879837704) (lf 65424633159703) (lf 65424633159703)) (node (lf 1794139) (lf 1044942876024799258) (lf 1794139) (lf 1794139)) (lf 3277079)) (node (node (lf 5570207763) (lf 7896107283534492270646) (lf 5570207763) (lf 5570207763)) (node (lf 15235375299) (lf 666609713080860684) (lf 15235375299) (lf 15235375299)) (node (lf 15504007363) (lf 972886377069330468) (lf 15504007363) (lf 15504007363)) (lf 3162443)) (node (node (lf 6375612447) (lf 9150666030031676768320) (lf 6375612447) (lf 6375612447)) (node (lf 13490512009) (lf 7231799298206673846292) (lf 13490512009) (lf 13490512009)) (node (lf 1941677) (lf 1071961177267748926) (lf 1941677) (lf 1941677)) (lf 116557292929064)) (node (node (lf 1062946280693907596) (lf 126458199326806) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8043744303020015894674) (lf 882787994900365334) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16577650871) (lf 981902375571374166))) (node (node (node (lf 13490004101) (lf 1080990361923141672) (lf 13490004101) (lf 13490004101)) (node (lf 94905178124558541550665770) (lf 891787497707929608) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1810525) (lf 909818389160312864) (lf 1810525) (lf 1810525)) (lf 3211559)) (node (node (lf 14295408773) (lf 8486511180285328752694) (lf 14295408773) (lf 14295408773)) (node (lf 112713432342661) (lf 7010456379322219577356) (lf 112713432342661) (lf 112713432342661)) (node (lf 61029808136231) (lf 999900283486847014) (lf 61029808136231) (lf 61029808136231)) (lf 3391835)) (node (node (lf 2617548835) (lf 8855419050058031251528) (lf 2617548835) (lf 2617548835)) (node (lf 14698504387) (lf 909808493555613716) (lf 14698504387) (lf 14698504387)) (node (lf 1974385) (lf 127557845844056) (lf 1974385) (lf 1974385)) (lf 981884783653765174)) (node (node (lf 12819243183) (lf 131956831289446) (lf 12819243183) (lf 12819243183)) (node (lf 990910679573102740) (lf 7305703369191469744150) (lf 990910679573102740) (lf 990910679573102740)) (lf 1007675) (lf 1117015861950873696)))) (node (node (node (node (lf 1138821) (lf 1080958476085461032) (lf 1138821) (lf 1138821)) (node (lf 132503030849709) (lf 104465953677374) (lf 132503030849709) (lf 132503030849709)) (node (lf 53332287348821) (lf 1044943975268007958) (lf 53332287348821) (lf 53332287348821)) (lf 3227907)) (node (node (lf 385041) (lf 109962706092076) (lf 385041) (lf 385041)) (node (lf 105565935485086) (lf 7969786148149640167432) (lf 105565935485086) (lf 105565935485086)) (node (lf 53332690034719) (lf 127556502716448) (lf 53332690034719) (lf 53332690034719)) (lf 3359035)) (node (node (lf 101165137297544) (lf 1117012562409111610) (lf 101165137297544) (lf 101165137297544)) (node (lf 56630687899719) (lf 7453232280287582666764) (lf 56630687899719) (lf 56630687899719)) (node (lf 136905372803303) (lf 7453376411968333201450) (lf 136905372803303) (lf 136905372803303)) (lf 3457393)) (node (node (lf 8486322024707295297670) (lf 119860458373196) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449731147) (lf 909828289731313684) (lf 7449731147) (lf 7449731147)) (node (lf 974931) (lf 7969903275824812474438) (lf 974931) (lf 974931)) (lf 12886040640))) (node (node (node (lf 2483101701) (lf 918844280247222312) (lf 2483101701) (lf 2483101701)) (node (lf 12282388643) (lf 5534689829625983565832) (lf 12282388643) (lf 12282388643)) (node (lf 136904298930391) (lf 828755800259641370) (lf 136904298930391) (lf 136904298930391)) (lf 3195149)) (node (node (lf 3288473613) (lf 9150611975841031946284) (lf 3288473613) (lf 3288473613)) (node (lf 5033730115) (lf 8191237149027105013768) (lf 5033730115) (lf 5033730115)) (node (lf 15101321433) (lf 972874282441244708) (lf 15101321433) (lf 15101321433)) (lf 3178821)) (node (node (lf 4093911067) (lf 116561118134336) (lf 4093911067) (lf 4093911067)) (node (lf 1646665) (lf 8191210129628363997196) (lf 1646665) (lf 1646665)) (node (lf 129757540335786) (lf 7453376415266868084784) (lf 129757540335786) (lf 129757540335786)) (lf 3416479)) (node (node (lf 26941055131661) (lf 123159530176596) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728595) (lf 8191264177221939052564) (lf 1728595) (lf 1728595)) (lf 2023543) (lf 1117004866834595916))) (node (node (node (lf 319495) (lf 1026938369496236072) (lf 319495) (lf 319495)) (node (lf 105015777091735) (lf 7969669054559328321544) (lf 105015777091735) (lf 105015777091735)) (node (lf 50033349713947) (lf 8191264180520473935898) (lf 50033349713947) (lf 50033349713947)) (lf 3375389)) (node (node (lf 10403111059) (lf 8855337975369133785142) (lf 10403111059) (lf 10403111059)) (node (lf 55531042054213) (lf 7231790286609372577804) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876069) (lf 7010528451209908797478) (lf 1876069) (lf 1876069)) (lf 3342667)) (node (node (lf 6375596055) (lf 112163608428616) (lf 6375596055) (lf 6375596055)) (node (lf 13490495625) (lf 693635708891643924) (lf 13490495625) (lf 13490495625)) (node (lf 15906676941) (lf 999906881764573252) (lf 15906676941) (lf 15906676941)) (lf 131950455947304)) (node (node (lf 3288719403) (lf 126458467762266) (lf 3288719403) (lf 3288719403)) (node (lf 102762974726248130400632852) (lf 127553415413782) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 206716307161204) (lf 1117010364392734806))) (node (node (node (lf 352267) (lf 16643981352) (lf 352267) (lf 352267)) (node (lf 4094124077) (lf 101164196855816) (lf 4094124077) (lf 4094124077)) (node (lf 761947) (lf 909820588183601184) (lf 761947) (lf 761947)) (lf 3522857)) (node (node (lf 10256777044239291965446) (lf 131953610063926) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 125908377247941) (lf 76968230125580) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108608643271) (lf 7969849215037097885734) (lf 128108608643271) (lf 128108608643271)) (lf 3318163)) (node (node (lf 2886000675) (lf 9150593976835685220424) (lf 2886000675) (lf 2886000675)) (node (lf 59928551710733) (lf 999880487445233684) (lf 59928551710733) (lf 59928551710733)) (node (lf 202317723697200) (lf 130857454469230) (lf 202317723697200) (lf 202317723697200)) (lf 1035927979182309430)) (node (node (lf 16040452267) (lf 76974068596748) (lf 16040452267) (lf 16040452267)) (node (lf 48934106488855) (lf 855785094336987158) (lf 48934106488855) (lf 48934106488855)) (lf 892989) (lf 1035953267681312868)))) (node (node (node (node (lf 1204359) (lf 1116992771199516712) (lf 1204359) (lf 1204359)) (node (lf 132504104607889) (lf 127556100513854) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526963769431) (lf 747682203089240090) (lf 66526963769431) (lf 66526963769431)) (lf 3449251)) (node (node (lf 1187975) (lf 8855355984270085161004) (lf 1187975) (lf 1187975)) (node (lf 35738356162593) (lf 882806691161735176) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025162911) (lf 127556905418784) (lf 123710025162911) (lf 123710025162911)) (lf 3522875)) (node (node (lf 118759605059720) (lf 15435874362) (lf 118759605059720) (lf 118759605059720)) (node (lf 98530627489893313900199942) (lf 7969759128750899150860) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132506789388489) (lf 891813893100847152) (lf 132506789388489) (lf 132506789388489)) (lf 3252619)) (node (node (lf 26940786647049) (lf 125358016593996) (lf 26940786647049) (lf 26940786647049)) (node (lf 15101173961) (lf 7453340371076686266388) (lf 15101173961) (lf 15101173961)) (node (lf 679987) (lf 1044957172628963398) (lf 679987) (lf 679987)) (lf 1026930675263766600))) (node (node (node (lf 4630618117) (lf 954875276826345512) (lf 4630618117) (lf 4630618117)) (node (lf 12349489300) (lf 6493920521460625080328) (lf 12349489300) (lf 12349489300)) (node (lf 16711885015) (lf 855785094605422618) (lf 16711885015) (lf 16711885015)) (lf 3211535)) (node (node (lf 9731940489) (lf 131952938975276) (lf 9731940489) (lf 9731940489)) (node (lf 13356277955) (lf 8191246156226359771144) (lf 13356277955) (lf 13356277955)) (node (lf 1153045214564942040) (lf 122058139484196) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3211591)) (node (node (lf 10478164998020239933460) (lf 119859653066816) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 48933166948361) (lf 1044942875085275148) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584194637) (lf 8191327243009885143088) (lf 7584194637) (lf 7584194637)) (lf 3539325)) (node (node (lf 26941055082509) (lf 131955623329876) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430150867) (lf 1044957169273520148) (lf 14430150867) (lf 14430150867)) (lf 7986798679) (lf 1008922873824018516))) (node (node (node (lf 1368199) (lf 14630469672) (lf 1368199) (lf 1368199)) (node (lf 1515703) (lf 828747002958528520) (lf 1515703) (lf 1515703)) (node (lf 121510733373595) (lf 96760244764704) (lf 121510733373595) (lf 121510733373595)) (lf 3522845)) (node (node (lf 14161240211) (lf 112162400469046) (lf 14161240211) (lf 14161240211)) (node (lf 112713432342723) (lf 1044916486805815308) (lf 112713432342723) (lf 112713432342723)) (node (lf 13134604253569890156580) (lf 7453277330577507614758) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3375445)) (node (node (lf 12819095703) (lf 8412670170690432434248) (lf 12819095703) (lf 12819095703)) (node (lf 15638012041) (lf 7453178241490100633620) (lf 15638012041) (lf 15638012041)) (node (lf 62129856897103) (lf 999907981276201030) (lf 62129856897103) (lf 62129856897103)) (lf 1138728)) (node (node (lf 3154468903) (lf 125359358771296) (lf 3154468903) (lf 3154468903)) (node (lf 117112149942421) (lf 972859988789985302) (lf 117112149942421) (lf 117112149942421)) (lf 141303956054201) (lf 1008926172627337306))) (node (node (node (lf 1400971) (lf 100067101294636) (lf 1400971) (lf 1400971)) (node (lf 499757) (lf 828753600028393480) (lf 499757) (lf 499757)) (node (lf 6241820749) (lf 972874282441244704) (lf 6241820749) (lf 6241820749)) (lf 3260715)) (node (node (lf 14429905047) (lf 954868679756480570) (lf 14429905047) (lf 14429905047)) (node (lf 8412670172896167502018) (lf 855760899175350284) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 135805324288199) (lf 7969885243834116915238) (lf 135805324288199) (lf 135805324288199)) (lf 3514795)) (node (node (lf 15235080355) (lf 126457259802696) (lf 15235080355) (lf 15235080355)) (node (lf 15906480331) (lf 7453232284685629177876) (lf 15906480331) (lf 15906480331)) (node (lf 17248952559) (lf 7969885257028256448574) (lf 17248952559) (lf 17248952559)) (lf 12214255627)) (node (node (lf 1450033) (lf 792710508083281932) (lf 1450033) (lf 1450033)) (node (lf 122610110881991) (lf 972878684648833046) (lf 122610110881991) (lf 122610110881991)) (lf 2105565) (lf 1117019160485757030))))))
set_option maxRecDepth 524288 in
private def p22940 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dc0ed826d035619f438f864d024e2ff45e98133021e2d4a093c15300ae092c73f409b9866054c66c826d03b6195433d87310d420a346374005800a33d46948c4b1a2a2ab46038151017605dc03a819d03b2015c0938e53034e13b433e867b0e3e1cc4316863f00ca01b404d8039062a35e2093c1b5198d00161478cdf19b22a146198be703b601dc13680530176054c0688005049a091c3278127089e11dc637829f026e05e468281a90cfa19ec38f87310c9a198c74a8e2d02d506a603b81db0c9105e60688077141a283c2298499035606a40bc8e908cab01dc32444998cfa19ec38f87310c9a18fc24c80f48c9f09b403b81db0caa1c3c33f8649835605c4653400582a602ec029826d00ee076c73f86490c9e1934397870f0e3e18a4002867f0d4606a4102828a800b014c03b8e410dee1a0400281aa851f0794147824b17922fc45f5807502a609b40bb81ab0cf61cc43508bd3051b0a7c146428f83ca0a3c5308c3d179202ec0ce8155001d0a3e0f2807502a60a3c0a981e50dae343a18dc2b306360fc42768d37066b018419a428f84da05dc0d5867b0e621a8414746d797d62a340ce86d68933126404d4d799af237346be46d78176003a353c6a70dad3a8e06580f29d430ca42074e4b8366392a321c643013518d631a80868da31af431446c183be388a347c6bf0c831cc4368421d843a02ba31ec09b0d1e03d2003c09b0c7a1904397871f0c521b040338007063d3a7e0f88e9c800b00140324e9d819202ba74dc24b001d3a6601980869d2f396433e4e7580a600dc0b88e750355191e323809a9d2b014c07a4e9385ce13a2748c1b91b793a3e31e809a9c4b38940c74e8d84da0a3238ec7370e3a1682745c053033600dc032428b84da0a2a716c3f10956128a33ac0b9033a0764007c0531c821bdc33a818d001e00147164e4180a618c43288e408d4b1c3c3524e898b1a08a2743c6f70d0139a612b8e688d771c7c35d46c78d4e1b1a31ac63501353a1631f809a9d0739dc1524e819cb218e273fc0d101e5069613681a49cfb11c41de849308b539ee24989de9cf309ec10282a48d331cdc34c4e778e4a1ab273ac68100261bdc30d4e7383da0642738c5d71cdf17ec39187370e69398603e8e609cdb041415646238c461b9a735cdf1096139a615382929ccf099c11e46ef8e6e1bba732c34d0761398e10682a08d5338f433e46978d2e1d0435447258e4e1c92322c64501351b8639b86e09bd319e46f4820e8c4f0a8431386969cc303540974e5f817e392a72ec72f0cf1396e38f86709cb31c7c3164e5580ae067472a40f980aa026c34780f89caf1d0434b468d8cf61a341084e55806a019231bc7310c6d1a2e34582109b7b16842fd8dbd0e3538a626e85a11c521c02729c07700ae05dc72281a70cde3946398867a9c9f015c72246358c7a1cbc31a4e4d816e06fc1084e4b80f601140454e498c82026a723c71f0d8139160bb818e9c870ae41fc83229c83019400180f28d1b1cc43464e3f810202ba30cc619013538f638f864c8d1f193438f86408c331864321461d8c3a1a3a71dc72f0c9138e60328e21813638843144e37868e0c0a30cc6190c9e03ca715c245052519b6715866c9c6b05440794e338e5e19b235ec72f0d7904b603e812c9c630a6c0f782b09c5f02841104e2d81e601943248e2b8e5e18a2714c7410e35389e30e86749c4b19d404d861d0c8904c603e81309c4705dc0c6413181ae04c2345c09b0d163886397863c9c3f028c14d471784c21792310c6210e2d372e0308dca9b9301246e4429580fa04c2149c295015a0a4a6fac4291be91a56175848f07cd189631286949c3b10cc2f3417f82fa05fc2d746238c461caa354c6a90545386e2dc85d49c33049409f4dfd9bfa1a5a30fc7250c3e1ab41504e17846208fa70ac1630951384e2e48e1184c2179a6fdc6051bf5383e07f840e8c4f189c3544e0d8546094c705c6a90d231d043484e0984d608fa703c1690545381624486029c07171c21f86091c0309a42f346e38e4e1b8a376c6ed0e82195a34ec6f10dfe1a726ffc7410dd937f63a087209bf7145c2f14df98a46178a349c61f0d26094a374c7410dd137de10f8219015d37d62ea8df3895e37c639287270df537be2da841907720f526f6c01900560c026f5c6070bd537a6397868a9bcf0284253432d80c20cbc2e5832c9bcb1b0c6f1c70f0c9d13fe19784f789ee13fc2d74de18b66138c6efc5fb0e0a1c9c39c4ddd80c20cb26edc5a30b5210326ecc5c50bd1375e02d835f00e137562ad86029ba714b429385c50b5d374602d80c500e10d6602d835900e110460f8856c86e302041b8440b882216942054dcf897212d43014dc781020b046e34dcd80c20d1c6e5c2bf065d372602d80c706ae01c26e3c37b06e137161a7832c9b870d3c1da4dc18bf60a8439a87370d5536fe22c85fb0dda36f63a087329b7705ec0d84db98b62175c26e87230e071cdc38141c1838236de2fd86870e321cea6dac55b1b6712343014db188e2116a6d7c60704ca04ae22485e681bf037c0954dad8b6210a42ed45d98b6216f42ec490384fa09e448143c587860f140174dab8a8208242bb48e78bde08bc141827504dd234e23885ed09260ef422c48cf91a6233c21488e691a7107c21088d28343062c0d045d58b6217526d4c3170681) (q (ReplayFast.packedGroup 6 0xdc314862b0c2a38ec71982b301ea063c1f8831d09da0cd468b4bb5987204cc63b4b8f8c5219520d4c013176a06a40cc819d14f51a8e061838b011906a600981a90d45095e72b873283532e3c5da825703520414025814901861cde71180bd018605dc02b81d700ee069c388868d0cfa3944276856f1cb238f4742806500da000c01c8337062a0ec41c48c0b1b161cdc38f4b8f802637a4351ca610e7630b20d4c73b02662dd2009c013187a31f40878133171d004e0098041987231dc0878133170d004e03b81d7176a015c0bb8dc5184e043c08a810916be06a462a8bc90196069c0a5867d1d0e38f407a83f107ee314435182b3185a01040094dc5808a02fc6fd8071021e0d7c0998bb8976b1cfc6194257800a1cfc6fd8257021e02f40a4817700ae075c03b8bb514f605dc0da87110d1a13b42b7855f158e07f60fe856c976b19147438dc5034d095e5da80bf04ad2ed65da8a430cd629ea2b2c6f70ac92ed60bb81d7008a042408a8bb5034e388e0d9808a976b05240eb867d1c7a396c72784ed02662ed45a980d101ea0fc41fb8bad069e0cca12bc0a101460a6c12282570ce629526fdc73f1bf637a270ec2bf066937ee0cc8c649bd337a439d8c649ad70e34047473d8e7a35aa6fcc53d0e8137a66f48a71021e321a6f4cde90e7d1a360eb868d034d37a65b78c650cd705dc0eb81b50cd6069a6e2c1b514f535e62a686028cd705dc33e866b1af136c66ef84e09af301040c4473f98de36c46bc873f150936c66378d85150a36c40da8ca69b87030c1c4808e9b770afc1824db183ae02f46538d8782e200dc0d38e9700c936166378d7999d6043c0998b7e8e8317ec35982a2858b0b1416185ae8e7f067c653473d83fa0a6239dc1d7006e06d40b881a70cfa19ac0c4473787e20cca339c6c10ce6378c694467983ae19e231ac0730c691cd602b8e2489ff018427f473180ee39d20d2c07703491cbe1ca8e428e4f052c751471f82963a5233ac14b0ce91c660398e988e23077c729406580a60192035c05300d5019e029806680db014c03644598bda116226fc5b309bd13862d984e0831b015c0c6408780e6021a0d3c077034d0c8602c832086cf01e41b3431f80b20c7a191c0590645063e02b818e81eb015407a40f780aa03da079c05501e50d9603c836487b716d41ed43d98b6a0f621ebc5b507ad06ae03b81aa8baf16c42eb426f8bde09ba22ec5ed08b9116e2f6845a8e1f17b46d842738bde09ca138c5ef04e1176e2d885da87ab16d41ea44e38b66138a26dc5b309b513762d984dc8d931c9c36447058e4e1c1237fc7370e691b6639b86d88d0b1cdc34246598e6e196230bc71f0c2d19ae38f866a8d9f1cbc74746138e5e184a35ac72f0d9d1ace35a86b28d3f1ad434f46898d6a1a2233bc6b50ced197e35a865e8dfb1bfc37e46f18dfe1bc2373c6ff0dcd1b6e37f86da8d9b1bfc366465d8dfe1972386c7190e191b2e38c86ca8e0f1c6438345a18e82168237bc6f70e211bd638786f48dd71c3c37546678e1e199a30ac7310c291ae639886b88cd31cc433445fb8e7e17ea39cc73d0bf51cd639a85fa8e671ccc2fd471b8e7617ea30dc7390bf5168638d85a08027186c00946178c2e004a30ac6150025184e30980128d83015c3604d2981a2015471a4d0580be39ca507c5ed1cf928362e38e1c8daf18146fc46a380c23712350c0c71b85024e03d8092811f01ec047419180be06420cbc05f032d064e02f8192832b017c0ca41b180fe06c2343c07f1b750cbe030832e82030174080408d80f60232045c07b0115024603d809080e3016c03840df80fa037a094c07d025104be03e812e86630184198433380c20cca340c5c51bf519ee1638ddc80d307f40574005800a01a46498c4b02662e7c0828d468cf337a40d346718aae180a034c00500d230f46908c7d0c5b04cc0828b8e80d300140348c3918ee04cc5c381051a211266269802e851b1c64343406989320014338806914c218b45af8105188501a60bb807703b601740a9826d00d206ac33d87310d4219e4082828d190d19e6136815303b60a345b74671986631bc0998b7f020a33aa316c0bb02ee01dc0ed8e550c521cbc33c81a7036a30b2034c1db00ee05dc13681ab0cfa1c7c338862d0c2e015c066813314e202ec0ce80351c8a004c03484ed05660c4419b832f1931195605d8e548c9f183c6d9449989320012326c5c70bc51926324813502662b6a324cb0302762dba24cc4990c7f042462144998212040c229cc87048f04cc5cb409b8c1e36d2002c005013633d46948c4b1a2a301c6498247026a2cd2145cb9f021e351a123cd47008a02fc625817701a2054403a81d900ae016c0d481a70cfa1c7c32680711b0e04541a980f51b0a0fdc6be41a9817e392a04dc09b187a337c6878bf100ea09b40f2817708a5026e04d8247035230e458e813518ed06a60d48bc915c604d45e941a982ee01dc0ed815504960a2c57981b7034e06a433e428b849605540bb807700ae076c13681ab0cfa19ec38f87310ce21a84711828b03320a7c632445383560a3e33e824d8e3e19340934247986604de58b813518dd026e04d8137008a02fc02d807106be346209bc1371792092c0aa817703b6091c0d4c71f0352310a123c077017e19f472581a68353015c3268ea302f3043c5af413782ee) (ReplayFast.packedGroup 6 0x1c41ae873b023508860f780b1054e08840e581ef016208a42c0853482a704dc03681530cda2a8c04b86a502060932336c097021e041435444538552180a0a9c13700da025c0bb815304da06ac33e8e3d024e19b4398810908a509360bb824d0d5305dc5568a5504da049c35481aa849b2cbc72f81b3034e19f46a3824d17f91cc6521813314e119b65e9813316a5054e5cf8133192501b6002806d02a6344468c828b854e07bc14b415380da34440368137051600140a9819b1959054e61c8d1502a6079474d8beb0e622c7409d866c8e631cc461c466d820a2e1a0c6c16f1d1619b40c64731818232b463b816f006e3a2c099862b170e19a4025808b03660622393c23104790a2e0368a8d008301046884247844a1834156406d826e0014145806d03de091c62c8c43054e0a5e0648e88848f091c14b873f165d0c361a4832e852f032415381ef04520a5c09a858d193d0a5e2c68b46848f077c14b862902ee39740d381b3061a321c12380c10e23012c045430d852e18a40ef81771cba069c0d980c103de0a9c110429783de3a2c14b82a719790a5e06082290b1a3342036c297189601b40a68c2680db0a2c14b8005026e1c441868af303be05dc03681a7037630b2388c30d188603040ef8c2d1b0e06cc0488c590e220e341c58602861b066c6164297826e0a2c14b819b061a331a388c2a90b1608aa186c1df02ee09b40d5867d1c7a049c1868bdc8cff162c301466b820a321a186ccbd18ca04cc0828b74852f1c4414b406d83be01dc02b867d1ca2396472d8e8500ca01b4727803900660cdc18a84ed167a372c5a04297826e0a2c14b830d1a8e0c346498133020a2e7a31fc54d0a6d0c6670582a0861b077c0bb807700ae09b40d5867d1ca2396472d8e851d1601940368e4f00720cdc18a84ed1992372c666429783be05dc14b8c0704da06ac33e8e591d162f7214bc1df0e7a003c12580d1198e077c007824b02ee01dc02b80371d1618a471d8e330d9e184c07a8e4f05660fc418c84ed066a35f2145c137000a0a2c14b8a610c7e19ac06281ef03be05dc03b8057061a088411481b3034e19f47288e3d1d0a19fc62b81630e62309c5af8291048a1c9a33fc39d0b02316a335c14b184d0c361538c42852f0c3405080c503de0a5c1538aa2861b19ac551830d146204d4538430d854e29c40f7830d0266072c521804b0d46180c2c782288cd719fc335873e9587131c272473f826a321a335c0830cd519fe33f873f1cd22cba39fc15f00b607bc39f467f8cfe19ac597467f8cfe2b1c0f781df02ee0c3456181b302c6069c33e8e3d17fa034407a8c871ace0fd40998d6502222e5a33fc04503de0a9c33f4ac7829205445e94ac380b61cfe03d80ae8517001406481370516312c530873f15e6309c398813d16bd1cfe61381df02ee397c0d981a70cfa38f439f863f8c7e2f2239fc05704961c9c5af8731821e310a145c13705161a9604181df02ee04d43248a71192609b40d5867d1c7a049c0818bd2851f07c42be82248517001409b81df02ee01dc02b87310e220a2c5568a3104da01ec18681ab039619f47288e3d1d0a049c52a805d015e0584561839d158e160434a428b83be05dc147828b008a19fe0468229074201c2145c17703be397c0d981a70cfe1a94388829d0e7e324c099828a8e7f077c746473d82a605446034731826e077c0bb80050e622ab4538826d026606ac521867d1c7a049c52a810515451cc60ef81770e620a3e1478b348e6307c472f81cb0a691c460a9814919250a3e324826d020606ac1478ae2861b397c0458a71009604cc52141a58b1e161c3014137986604dc00280c119d6341c0d281ef054e3a220d2c005018230cc637813316fe012c04581b30e222a1405c8149194e33ac01b8cd902e2014c03a8cf503c209b40d2867d1ca2396471e8e8500ce0c34068873c861b0cdc66c873105660c3467e8ddd07e21c7c39ec10517cd1cee02e815f015d1cde24786028e23361461946c18b1e180a009c1ef00251a562b6868d899a14da33cc431077e1a52316c2b5063d004e0b18e9c800b004c0028d208abf034c080431b82be01740344005802600146884179858a0c12018c4c70a6d00160098c43000a04d46fd40058026310c0098b2f1bf600c4009800502f22a8c0a4824706362ff4061815f033a012c05e808b02ee01dc0ec80570366069c33c868d0e2219f4728829d1cb63a14360855f048a1cf218dc0c3033a03c4123804b02921cda0bcc045017e004c047c07106be35a2009c013011e30f4592813518f9023e009803103b2023c05e862d18722bcc0bb81b7034e19f472c831b15e604f40bc462d8c5a1cfc09a819d0e762c32316c62d0e7f04d458e462d8e7e18b256dc0c71bad1cfe0cc8135161919ae08786488c5b04d4518810f15b619ac586408f811e309a18dca61033a06a60198064811f37ec63b403198661cfc66c4013802606a466f8c3d1a1e2a5463e8bb50172052403a8031011e18b45f8408f80ea034418d40318186077c0bb8057006200e46978389011e06cc0d387110cfa39442768e591d0a373403683151a6d0c6e0ef817700ae01943148e3b1c661b3c30980f50636393a5dac19b19690c762c485830c0506a600981a919b230e454681d900ea067405d8bb5170e04145f5815101a232b402b816f1d16))) (q (ReplayFast.packedGroup 6 0x8c080826d0d25073e2aa81ce8d272cf4407426d8d2609b434a42af8e361c1c26d426d8f1a1e1c34986f1050211bc300808100fe1e943b482af04da14d42be874a84db02940118101010201f4092826c8e97029c012819104f201f43a5875f0fea159c401474b8b6217bc040807f0ec21d2c3b5871b0e0e00c429b84cd0eea1ddc0c38bea855f17fc15747f5831630d23d2c7870ee61bc23c6c6f10d261e1c3c687a50ee71dcc3c0478d8d261a56300807f014e020434a426d8fd21e3413683c7080211b23c6c0810162121c3c687f49073073c3d9c0a7013a08a2129c2530c4a175a3d2c60100f601fc10d81ce8de30a4434980a5014e0a6c378479780621eca3c4c5ab04811bc637887698bfe39b2148c0a5014e0a4403d86f1020a324c03e8c3e8de301ec03e86f10f491a4e3c38693020e04343c487688d271a4c3b4c0a50046040466c87e884db01ec03f826d163e04ec5c446f1907e2dac09d8afe8d2702943b48787014e1a4c14887810de21dce14187968de303c4092807b00fa2d74577813d197a1e5a349c0a5004604043b48a610f0e1a4c30784bf092204943b986f10f991e9656a8c228de3049423b82790b6217bc1dd842708b61bc43d283a7073e20243dc878f8a7e1ce23c6c4250f991a4e052802302021da453087870f1a1a4c2fe8cd08f1b1e3c09287728d2703c413386928ee701ec03e877316c11a4e5c386928f13049403d807d18422bb409e8b5a8c4b189439646938b7a08bc13c812504e21a4c34d4773985204f457a4769814a029c14d87688edf1b9c39585d884af049412b82708ed7020403f854519911da63b485fd0f111da60828603055a14ec07680a50046040466c876f020a03842d887870bde1e343b5876904f211dc09283bb0e721974378813f08b605a424884bf0ee51e3641c87968edf04143c6876e8f131e2466f478d90721e3266fc1050f0220e43cb860f0fe91e2601180a5020a040466c878700fa03b43c4876b0ede04942128c2902d233443b44cd9810201f4663c3c708d51e26255883919a21e246634cd1814e020403f860d0d2b1a5429a4ccd8066019c7408718999300c43ba4cbd84ea32f23c7c76b084a1dca3c4c789084a1e3a663c07f00fa3114689826d1a9132f62de822f0506383265ac62307ad32b62e385e6994f188438d46dd8dba186a64fcb4107a9326638186ff0b32137256acb5d027a2bba41fc133026a2b5241cc07b107e20e4649cb29026a320241fc07d187e20e614187868c27213441f82d510710c3607f83bf07ce0c3420741818302060c2d7405780ae05bc309430d857e0c32643c397057213bc1914c7d81a218f263bc079072a1b3a632c0b7017a289a62dc0e9048531660ad8128989716341d847b184f60a8a3cfc05d18951e663cf879905ae1ec23cfc2d905a61e7a62bc27b0412370262ac57318a31884394424d849a0c7a625c06108152e160ec81dd1709310e22a8364987b1bf439c41f580fe07d40574c398a9a14ca0fcc1f9032130ce1e9842a985b1854315463d80aa18f20b8c1d702e206d40d34c2782b2035c0804c0b87fe0cca115c4790d5212ba111c22b0146088a603c4bf088e0ec25fec1ef05352fc62248dea91ff09f447f4beb898613725f3c3b9082e0f5a5eec4c31c512f4e24586029793122c30b4bb5878e119a5cfc0d502512e5e32c86f8970f0a041564b7f87820f9a5bac5490c052dbe163832e8613181430142ff85fe00741844b5f8e3618842bb4b53809a0e0c1608300968f16ac2744b418dce1ce259ec5c71c012cd623884b0965f121c1e083e8964b0db40584b1d8dc21c0c26d859d07a92c361e083ec95c7147c2724ac784ce090a556c2f115470efc1f54a8d85e20fba530c3bf07d1295617b84e88e7f131c298473d8c1e0ab2398c48906da119237dc65d0e711b7637183d68d8b183430146a98df21bec370872507ae165c2ea467389961324017421d88fa19ca10bc2170439140e23985028d4b39dc15141c58dba1a240e2467d9cde1752339c07500e619b613e866b82d2050230bc60f0c05140e1dd845c8a03015c3628e471c4e002e724800b031d135603c83970d9d1266244846a88c301340464359899a14c201fc0b706ea00fc31a432180720cec190824d8da2019a110c2211a720cfc696422186760cf469841ab808a02320a9c15901ae04a209bc46101bd049e06e812881e703140248358819b055412580f281630f1c242849d08c9025615f84071bb900c62a58030811f12f4301406d89aa1262035c5010a0616ba020c2cb059216ba002c06d000a010454680b918ed0106020800580da023c05c8c2700da023c05c8137000a01ac0588095190e0a9c082867317a502c60cd8c64812b01ac036808f017204dc0bb8097192609b40d5867d1c7a049c3358bd280d701b4047800500d602e464381ef054e0a5c64f406b80da023c05c813702ee025404b805719262dbc13680cd006a06ac33e8e591cb6185c1598c65033601ac7278337062213b41978c98811f01b40478a6102a601140588dd718b1054e57980b5184d023e036800502a6088404786a5021e0932047c221011e2a8c0f782a70cd9023e025810f0162023a339ce2b0ce519260e58d6a8443088432446a5946202d4538466d852e2b12126cb2f016a321a110c73100f607bc05880450442) (q (ReplayFast.packedGroup 6 0xed41d787f706f60e142b7837317720e4c15c850d1782079c27786d49a1f01440a58e38997b0ae41c980a909da12a425383f1089e32f41914d0797362eae0308bb08a1b15fc30145098a1a168c2844b9b866e1e8404f8b9b076a0ebc5d584150852108c20e87c70fae33d62478a60984b0e0456c4bab80be01845be858d171a2e960ce87590bb61cac37e84af08de0c725cdc33706762e5604f83af076a1a5467a8bab172a0df45d24b9580be2dec27781e70736027c1d78373076a15bc15c86d486fb0df418e4b93866e027c0308c25172a0ed41d7833b17262e6c67ac3850639309602e805b023e309419b87a100c211341f18cf519fb356419d8d6099eb027c19b83b500be163467a8cdf0676341a67ac05b00c20cdc34a87bd013e0ed42c6856f0152084c2548d568427018402f833b007233a46428d1f03ce02e403286310c3a05a41094c25882a0cdc21a8c2506760cdc04f83b5075e33d467e858d16b9341e673819d1a392d765ad8b5c99fb017c6788d59033a0e140d28d2699eb1e84115c75904561d3a280c501001a0c8a612c061184a357a66fc06100be33a4590858d1ac1309605484a7013e0ebc1da806109122c0618e8d6095e32bc4612813b16012bc609e813315e133662448cae99a30db42984cc9804200542a98551060532f6347836499630ae41b24c7d82a231f2657c0a9003e0a5251ccc931476288409a8a389927324c513813b14b9324e09e8133144930f60f381d9155615f45474c37985a019a61ac03900ce0b7435c862a89c715142714c2984360ac2611c0a909511f4e3ea85170fa5098e2e482630f5930062ac860297db0ee41ea4bc98b92098412d4bc3841a0a92190c2b506411e763c5820d0fa91e6e3ce841708461e6a3cec79d08321f425c4c19903362a5a5b4c0a900c201742548b69094d161e04f8586970f018402e83bf081d161e290858696d7369414b8d3e94b3018402e805b159229641fb8abe8f4309ac3d0805b16d62a9c3d08b6b00ba0184205805f1ada357c6008cef067a0fdc3cd8b870b8a17243e9c7d30eda062c3a84b879ada01846af805d18020fdc20580ab0bce17a436b86090faa1e2c14b8751041a34925b5c0a900c2017425484a70b8e2da61e3840e96c3027c1d78e050fef027c1da8553075d1e86225843f16c21784054805f095233bc5b087a1015212a42f080610d2a1f166af84ef1ae91e865b085e10152112c222843f0952027c0108015076a145c28e87a10f8a1fdc18282d71aad2d861358b6b015210fc254844b16d22d825b5c06100be1714266850a96d31e8c40083170fb12d860308d5e96bb017c02d8a7f19b6067c6524b5b833a066c6574b3d8ab22cae5a3823c84b7017c02e823104b52c86030805b1542067468f4695813e1a5222fc02106fa117c1b8450183b2140239ac1d90e692c7e15a8339063d2bfe35d86d295eb077405b8e4895df05fc0c846d586ce158c37b86d4859f0b3c2d74ad5817e01c2569c6a50bb52b3e391870309b51bb637681409007150c401483f84be385a401c2d509b51ff616b8b1c8fd70db41c840a5898a02923f0c6db0e11039e11a80e704811f7e17182f5005d1f762208b2e8f830134049468d810201fc34647bd9ab62aac19d8d628f5f29fc673833b19d11eb630485e48f532fb466d824b1a351e1e2d8842908fa19f2002c0050f0d1e06246860f1af1029628a84e4800b0294002880e832f065c27344e3830e138a052c2670c1202923b3c5c50bc91a562bd83b48b0f14741da4291892212ba0decc3d0961009621b8cac800b1e0413682670ece1a5400282910b0e00945e487de804b16c4053807b00fe009403e8477024a08bc13b85ef186e2bb45e181bd0bf61a7c138824b032230ba2c3c5fd04ce029c04e82b10b0e0892002c7670d2a099c00280a7010201fc3d487ad0f5e153429a85370c061334306856c8f5b1f04040807f00621fac03d8027002e0dcc04287dc8f53183c13380a5814e0294378c29b0559115e2ce824301c20f62002c7670d2a099c3fe848d090a11bc3008004832f16ac11e4005845e09dc2f785bd0b62029c040807b00fe009403e80310a6e13042668197000a1bc42a380850c3636f4576870508ae1ef43f082d909b51bc637887a91b7a0eec3d647fd88de180411785bd04ee16c42f7808100fe1f043fe84890fbe0eec01885370fd613042a28dbc8ffb099c3d780850f82020403d8027002e01fc01887eb0fbb0c1c16c8b2a8f9b1b9c1ea476b8aa2180a34ac76b0f9a0a4434a82910fd21d9c23e82770b6217bc3fe85450e6637fc50787dd052212ac13680a7014a020403f83bf094e10d42068ddb0b9614dc29c85490ad91ff6040807f00621ff23b5c47d0ece09dc2d885ef084a1e943b585bd0baa1c8c37f85450ff91dae212847d0b621dac3fac6ff0e46176a3d2c08100fe00c23cbc4c509cd1e3609282708eef2da45ad813515a51dd635484b08ee701ec03f855903a1073e03d807f0436073a3b4c5cb1d4110be245842f14c11d865b28135159d06d60dd81b516411d7e052808100fa33642548468836f2c240db8cb08e9716c473846f1810201fc2a287968d270eec1eb4291810201f424383c108d509b6136869305211a5609287e88d271e1c3b9826d84da008c05281010d2a1a4c21f880e8d2b18244074693814a) (ReplayFast.packedGroup 6 0x18402e805b0f3a2af452b83f90fdb1e7c3ec479d84560924248879d0c1612fa3cec4910f3e0cdc04f806100ba016c1d887ed1526294c1fa879d1af11fb6248879f07e61f623cec60f0f3a1d423e9c337013e0ed43e8856f08521f5c13287d28e93017402d81188e87294c53783f5095a1f42154c05b07e61f442568a748493017402d811f04560924154850d8156027c0d282288973363c19f8d9c8493124419b8603097e1fda115c337049208ac28687490e860cec19e84b90fda12d46c844b98e921d0c115850d09720cf419d8337013e180c1c38d93063a29662a683b08e871434030874314b236723a1c749067e08ac124850d0e8612d425c833700c229646c78603070f027c1c38cc9076129663a4822b049214343a184b5063a2962186c5cf061929663a4822b049214343a184b509720cdc523c09f1af20ec2522c42108321f1a38cc1bf0e323a04032474389720cdc04f80611b360cfc6c68d9f0ef21d0a25cc0ab00c2183c5228a47097234ec14b8d9e948f183c055833d09722daa522c60b066e027c02f805d00a202ec522833b067a291c0ce84b91b2230641d88cd319420dcc1c48037029618e45a44a4789723422522c06100be1ffc25c8d008fff06743ad418d853209140c647ed804200541f28799891a0c023a4c22b049214343a487990fda027c19b83b10ffe0cdc04f83b11992373a3ffc7ff00c2016c560833915711ffe25a831c8fdb027c19b83b1096a016c18e8aca8f87005404987a78aaa180a3ccc22b049214343cc87488c7307640b781bf0c6a021c18a86391cb6063a3ccc54d1b9d1d8e0a5816a8e930cdc055809f00c2016c5648abf0f3e296419c8acd156e1de43a485fd0c1e182c14b878b07621f5454c83890412074c3b14779804200541c283e506011d2602d8061157e2b2419c8ab7159a0cdc04f8743863a180c1c383b08a1b08ac124805b0a1a12dc0898aa68dab02ac04f82288d271e643d382d50f8519c623986928a1b08ac12486710a190dfe04f858306fe0ec2338c33b00c212dc338450d845612dc28646718226357a286c337097612f4220850c8c8b35ec1458d328a1b027c2868d951aae178418e86030ac70ec42ab852c8a1b008400a83050ce20c02115c22b0fe10aee39186e107b5092602d806104922ebc02e824f045609245d5805b00c2290402f8b7d066e027c1da858d057a2e32124c22b066e027c02f824906760cf415d8bbd17522e0c5df84b7076a0ebc3fb837306f60e145dc8cbd0fda13bc2868bc08577092419d833705762e5215ec19d0ea50aee19b824906760cf415d805f17762e045d38b710172158c1b9837b057a2edc5b18393057232bc22783650da639647458b768ac7008400a844106010af61c4813515b90aee02d805d049f12dc08c424980b629242b1824f066e0922127c05d00b610e408c424987e2016c37b8a3a81f313bc0f38e491c8e0c8c00882bd057603e412782490baa1684390456380b6291c02e8119096e016c6118a4684570cdc054809f00c2017c02e805b00a212ac36a87a10ac608ac5208a37148e29141da83af06e628ec0a58743089a1294247844f07820fb41bd83891486288403c8393057219141b280b50b1a1a543538a3f170a191a3a1c05b09560cdc1f88a490def017402d8a370296027c1da805f147a018452080510b1a1a5451f8a4b170a02f41cd84ef00120c8c00680110c7900263618e471bc6392400480f48c8b016c524422b8ac612ac36a806100b608ac55081131579158e25587a10daa02a4030805f00ba016c20a84290846107468887c70fae1ffc2058b87094e173c597877904562a0c0c5875884571e845d286d5066e027c02d822b076a2aa418e856308de37ca2b1c5630457044c11586d500b629f22b1c7a10daa1d0c19b809f00be017402d805114fe29441da814b0ade176c55487490d2a163461e8aab151e0e6c27780bd0c8a1bdc2b1422b8daa1e841158ba50e87016c535811314e508ae36a822b00b62aa43d0811304ce1d0c3c84b938b52168c207474380b610a4565422b866e027c36a83b50d2a163411581130e6b017c02e805b14fe29445558a8f02de052c1cd84ef033202f43a18734952f123c18e422b813e0cdc36a83b50b1a1e845c9822b0852108c3e3422b80be016c5438a97033208aa366c6cd0e551e460b4879097270cdc04f83af091e0ed42c487f70c052da6296852b098a13a22c2c0ab013e1614296855904491b565c986d502262da419b8b9b067a341c2ed872b0dfa12bc2378d13863a344a68ac4c309b5344e04f83b49a0f0cdc04f83b517360cf45b487a100be1d64683819b033e16346704d07995206742c68cb697371b543d08b9b174b10a421180ed0f8d2e6e5b483370f42027c030805f19fe0ed42c68ba51a712da636a8b930f422e6c0898d0716d234462148423083a1f5c3e385cb170d341e19b809f06760cf46c98da5075e0dcc1bd8cbd1b452da605480611b3612a42e58b6897371b545c98b9b066e1e84054809f00c2007c6cf83af1a0e10a4211833f0f8e363c1ef837b094e04a424c4d0780c2044c6ce4b9b8daa2e4c19d833d1736044c6c94b9b867a1e8419b8b930daa044c04f83af070a1fdc1da805f1a162e6c277850d1b4d2e6e3ff85db0e561bf423e84ae8dab0cdc04f805f1736341c19d8b831752)))) (q (q (ReplayFast.packedGroup 6 0x12f430185fd013e0e343e183b08577003c00184bb0cfe0cdc02d82bb149211241f0468b866e027c1d88551066e1a4a33fc08f001d177e0898a488b0715ec2b640f9866e017402d80f914b51406001800f066e017c02d8a7f151203e625d84bd0bc20a9a001c00f00c2017c00180f919d2044c5be42a787c2180a07cc00f0a0203e4109c4bd0976180a07cc003001e03e4109806102262db2109c00300c2321207cc09f066e0ed42b780f90072000c01b800f0456018402880b9029e0a9c67e8cdf0d2a16340328d63042618a41ce81e70e8e1b3a153c14f0172027c1da83af00c201440898bb1054e1a542c68bb3171a0e740ce80650c5231dc3678bad00e63092280c003001e0cdc28082bb00c22ec42b1c5e107c1140601b8337013e018467e858314b10f8604f85830ac50d060df808681f3000c01b800f00c235440898ba280070d0419d822b073200dc0078337013e018402f805b00a2177c0ab83f907c233f467380f9076a1a542c687bd1a3a13bc05d819d0a02000a07cc05f19ce286c50c83f902ae0e6420a80510746320c21c844901721f543a287510fae03e42ed8c510ae90f861158337001e00dc19d83410bbe017c0898b7b175219fc2f0848d08720f843a88b8a8cff2e545d445df80ba2fe40898b4e86830cdc115800f006e0cec1a085df022619fa2efc05d169e0fe42ef467f8cfe0d0419d803704560cdc04f805f00ba2fe467383b10ea2163468e467f801e0cdc04f863988720eba2efc399013e017c02e8051169e2dec5ca83b10b12055c25d858d0f862e2c56b80730005161e25d831c86830cec01b800f00c233f40898ba885530aa41804037801e0cdc0108015006e0c0404f82a988820eba01bc037001e044c007834105510f862c283dc8683123419b83e085530aa419b82d1045601741a083f9172a2d521a0c22b05520cdc1688b9506810f76229867f0da90d061a083730732027c02f805d17062d541bd8389076a2ee456f8079057200cc05983dd190e2f042c08b91033a07646878b7287bb1afc32083668683016c1cc805d146e0d041bd838902ae290c5108a49013e0ed402d805f147a014434a858d149628fc6438e4715e90d06039807914420e0c52142a780be01845be81d903ca079c5c68b9d17660a9c2be86d48577044c00742a9801e0cdc15484bb07c10aa63f8800f066e08ac248803700c2017404f83af02262d440ab837b175a0e541548387070a0f7423282bb086a0b4420a84b90fc6176c36683408973124c3ec42bb8bbe180a154c061013e0ebc089838915b201cc1c283870c06018402e8b5100be2df402d8a41013e0ed402885df0b1e11345c683f1000500de19b800f013e018401b83870552023c58083b485530cdc1c38037001e0aa4047805b013e0ed455486950b1a29dc39a8a6a855308ac1cc833700420054154830107120dec01b800f013e017c02e8051057635a46018cf1166201e40ab83f901660f841da84b90006349a25cc05f19e201746018021002a0c041bd8d6900a216046bb81e70012321a15dc337004200541548305006e0b44007841507c2027c1da85870b1a2d743a787590ea6176c23c82ba87c30e1c04742a9801e0f8c124c05d00b6045a01bc337001e008400a83e1070a0c02007c337013e008400a800f006e092415483850602122c1d742a980c2016c1548aa1067e3542154c33d06722a7a124c037001e0cdc030805b17322a946ae87790676355201bc00f006e122c3e4822b09221e7c007846f006e1214246848b066e008400a8301049209ac12f82a900be016c1dc83d70dce1cac15e87b70eb20b4c55a8cf90336332a15ec5bb0ba90aa63dd87cf0fae1db43d583bb0bb20b4c31183d4849309ac52287bb084e1f5a01bc00f066e027c1d785ff16c232bc1c5848f070a11bc11584910f3e017402d826b04ce092401b82a907f2295c19d8c0c85531f443dd87d70f161aa40b484b284930cdc3cd8a450f7500de0308c9b168604d4629400f849208ac19b809f00ba0144154800f06760cf415e84b917e6303460d80bb033a0c745ef83b117aa00dc1b98389029e18e457244b98456003c1fc84910fd90af6248879f00be01745f483f90fb1003e11584910f3e018402f805d001e33fc15e8be4801f08ac12482a9066e027c030805d00a2003c6098bef067e02ec0ce81d91812305c18e83b117b62f441bd8037029e30440328c770c51003e115824909221e7c030800f1a720af61fa87d8801f0764154819d017608ac0ab82490f3a0af4248879f001e3a6c122874300c235fc25f80ab0152183c14c42bd866e344c15e4003817606740ec86cf0c7a18a40018064857b12443cf82bd00be017425c8d411a161d4460d44b989221e7c15e8337013e0ebc1da856f00c2017c02e80511a72304c67f84b90176055c0ce81d906f60e246cb8b4300f20e5434581bf199d0af6030833d057a1f443e984ad19390af619e806100be01741fa841d17de0af45f247d380c2017c3e887d3095a31b23cec2a900c2092411584910f3e017c02e879d1aba2ffc6768d230ea30fe40ce87508f3b018411584910f3e017c02e833d17f633a4590874387ea1d42154c05d00b6047c11584910f3e017c02d879d14e61d0c1f982a90fa21f4c2568a668e87018402e805b0e8529ce19b805b1a262b2a3cec22b0922) (q (ReplayFast.packedGroup 6 0x14431e817307e20fe43208365089e129415d8acc82eb0cdc153809f075e0ed41c5805b063a29d40998a62811f023c03c8337013e016c0ba838b07020e3430182a7076a16245624175866e027c124408f80ea01e40398337013e016c5128a3108be28d418e837f011e0ed20b9c64b1d0a0c4c07a40578016093c0018337013e016c02b858f017612ec5b083af195e0e2c64940bb834a015e19b809f07620ed402b8099897612f46ea40578156027c112400b849e08440078003066e027c00a833b0016015c0e58c97013231e4324858d07ba12ec1da409980be072c63580cb013e19543148e3b0292325425b83af076a0e2c18e40578016003c19d8003006a093c19b805f00ae31d46358af9019a02cc62e8373031a319c0cf871880af002c007833b049e084419b80ab013e015c04c8c970bc2163414b8585076a12ec2294099866e0e1c066838508a6143202bc00b049e003c001817300ae02cc05d8afa80af0cdc066837b00ae0262066c09f004200541544099806a032c0288afb0132317a02bc0350196195431480cd160601e415c805715ed033606586550c5238ec066803500a2007c04c813b18c2316460e41738016003c19d87ff18f1002e007833b0006093c19b809f00a205cc25d83af076a0e141c5850100160c4409e8b2282e7003c19d8003049e084419b809f00a205cc00581750fee0ed414586c1066e027c0e583b5063a34d2188c58d027a2cfa145c337013e0ed4028800b01720a2c6f1862f027a3a2c0d28b0685170cdc04f83b500a2002c06580a902921c7c1f8813d09522d342c68b2682eb052c05c80cb0156008400a84ab096e1104188817506020e8c09e83e1029203345a68b3705162c9a1f0c0b90156027c71e8de30cca18bc0b58e8b053a08a458341758296032c0ba8e3d0cca05ac09e829d167e0a5c59143118956052c05c80ab013e00540e581751c7a378c332862f02d63a2c14e808d074608a46594175829203343228d9482e7003c19d8003006a093c19b8311088210e42248173013e017c00a808d07460e341c48b6919f505ce001805f07c2093c25b84150006032c007833700be0144010801506020dcc1bd8563027a27f44fd8b1716322c141c982b907f205243eb864b0ca6176c32086150d8e1c8c1b2817502e61cbc22885b90e390c4602f83111a2604f458d456380e601e458b450180be0f8609e8b128623027c1da83af00be0e2418e8cfa861f113c1b2400b829602e40658655033a07643148e591c7638cc38f83170626002a04cc07302de0264745830f185902660b7819b00e602cc74586291c7638cc02b80f5062202640c74323879e16ba127c00301c21d22115c2a509661bf4358420f870202320e5c387013e0e241d783b10c1608ac301418d870e02ac04f858d052e0ec41da83850c2d047602e811c8293055c1fc80f4801f000c0308149190a003c63d818d0396083a124c2a7075d083e04f80150119072e10781cb00c232741c583dc841f027c00a808a831b0184578801f015204a2007c00300c202a400f800f02522bc2007c003001e0524030805d17a2032c02f8c6d0caa18a471d80cd192218c430e81d9033a02ec04f8015011606cc107829d00be01846368c63015602a40c642118006038412441498422052c02e8061029e30540a48bc70006016c070824f00ba018419b809f075e0ed460b82bb99b20c72108c00f00060cdc054809f00c2007c10883af076a0aec19183e109120a5457843e180c20c7409e8b448647027c19b83b50fee0ebc1c0838b00c2180c18e81a50afe36840f380b900c201446cc8d3d09aa2e3a15dc09f066e0ed41d780610006017c09e8b1507160c7468142a789760f82108c0a9003e0184001800f04222bc414a8485027a2cb40708337054e0e1c59d833f1686158c5a242a780ba016c30184bd0231084604f8015011a1234070833700ba016c1f08118801f018402d8003066e0a9c55e8a6f001e12ec02d8061027a0f84517400f80b6018402e8a530006003c537814b019603d4328861d0c960cdc02d806114de027c1d783b50ade084401d8043145e0e24558421180b6018402e8a530196017c5418051027a28bc1c48ab10702084455d8a8b056e0aea108c09f002a022c0d9805f00c2016c54181c914f22a4c0cc81d9017a084215dc07702ee1852153c05b00ba105407081188457008400a848b0f31003e115800300b6017400780e1054e046419b84bd013e0ec42468a46854f000c00780e10b0e1d22007c3f100b6018402e8a5315420cdc04f800f157a0ebc1da822b0bc22a5c226422b80b6018456040378b520fb2007c3f5083a10843d087ee8007018402d822b001e000c15380370576044c52042bb866e0aec02d85de8577017402d8113146e28ec1fc86f6806f0a9c04f8337076a000c01b822b00c2017c02e805b00a200545508a7f14a22a7c1cc8aa902ae0fe415a86950b1a1ef454784ef06461b1c33f8a2d0d460c72153c003001e0aec280805b14ea178425e84bb066e0a9a33fc07303b202dc32345018576000c02d8a6a857714040018037001e08ac19b806100b6053c15d8aa1153e0e6455482b5097619fc34983e114591a4e02d8051003e01cc05a864703ca2a7409a8c5914bd19fe02d80611542017452883f9073202ac363832309da13bc2c18aaa87c3) (ReplayFast.packedGroup 6 0x2d6c547400180b20002519c8e51226239c49b4a318a7e19f2517c1f104511eae29f874a88eb1eac23a4021802a008402d8061060e0d82516c1eb044928ae1dd8473130d28a62e58506944f0afc19846f78b661bda512c18710ed261e4c38732944727740e34a21884a26ea50dc41f135128663068df705611c062e585af0493133c12446d788362722172c2e507d916862d087008cef151436b461f8412187a0d0c70b0cee068236bc5b318ad10ee2e3843b0dad27ee21d85e893bb1a2438549ab841236ac4d582a089e7062c27949cb805a0f3a4e3c0e107b527160208334936b038420a83d6935f07ec57749ab8c421aba4d3c20d1115265e2a884e68ae7081c2b9498d84c2385a4c3cdff08b525a613285e892cb08342b9495d841215ca4acc55115c523fe0fd81908e870ca43a146bf8b761afa3a3c5510e8d1c3e1dd870e91c3006c016830087c31b9c1f048378b7a16e447047f7936e10a44b147f5840a0a8234ac09d076906de3fb81b70d2a1fd2345c4790d151fde47f88370fed23fe4d389b50842257241bc41b084e25923ffcddd0a111fde4bb8419138d1fd64d5841d12c11fbe2de85b911e91fb61f685ad04811fae2d484e8814b155c05247e3889637623f0c6ff0d560a9209fc47d027d1f561de84588fa7124c47544d18b9a13442d7467d8b6219f23e8c5cb0b5d1f3e23e8483133111d64d88475131d1f3623b847d135d187e30f85d68f87151437f47bf8f9a1c223dec4cb09d11e762a182d90f391eae239847f132d1ab638286ac8f470b6458e47a1830e36e22f5c6050a4617aa3cfc523089617aa2d0c3b90b4113c618b84210baa1ca438684f08c9b10fc326479d8b6a327a1bcc3790fc21382167c5b90bad0b3616682ce8f37106c21289c48f3302141bc46db810a1ce436d83788f17120423e8483130d1de6241898c8ea705a43a041ff83fe07323a7c5190a111d1e262851109cd1d164ee841713951d0e2e585048e7f377c26e4735896237c42ea472f80061e8a38cc0c700e11bde29e87f48d9f3a0c2ea46cd8b7a175a360c5cb081118d63738708807700ec31a40a585da0292098c15902611afe20d867c8d531bf4259414582d20512351c0c904511a5620f842912b11a4e73b85d68d1710941ed4687870e047a33fc2d71bdd195617684e88c9305a4322c6a50bb1186617d84e88c2b14f42fd45df8e46175209fc16909662e5c09f41b78846109420b8968836b06d40db430d886a0c32034c07b00d1093e13c824e868300f41a0458f89121faa2c4c0c9189505d60ae81748b0f1834614458588f22f9a2b1c0c30c91157e2a5873e804b181c012450d808a2b5209bc15d026d140602586a2897b07cc343445f83ee02ba229c43d081509360c3854517d5001e0f681948003001c000800d0499114629e84da87c31cac70d43dd898e152c27343878abe0482048c0c301210dfe0b184a686fb09e447f432f84f22452189c48b07d10c462df85bb13e10aee0628228817f0b6416b883680d3016c05f8068855301141af8ad4835702fc0d542a782ba2e7a127c4771c310926268802e84230afc6ee41cb89f60cba0c6c60504d617920b9c54d09a60dac29840f98c161e9a066c15f0531023e2a184da801f16e42618acf0bad002e00587bf083e1eea005c42508361f42001c24f00ba016c005800f011e000c5268337013e0ebc19d80cd00ba0e145e740cd866e017404f83b5063a2f5a001c08f0016003c0018337019a0cec07c8173031a017404f83b5063a04f4573418d80ba1224657838515c204d45e2417381f20e2c19b833b00ba027c1da81cb063a303a07cc337013e0eba066c0030016017402d80cd027a288a066c00b011e016c02e8337013e0ed41d7838b063a296a047c00b001e000c19b808f067612ec25e805d0c060a9c1c38bcf027a2b82047c00b01f2084202bc48f07d9014623983bb07a9002e1278003001e002c02b808f00a102ee30f85da80a305cc19b80cd070a02ec02f805b00a204f453340518106016c09e8a6914e231940ec839300a205440aa8a5d14da007c62c405180a204f404180730196016c00f8619049629b462c8c9282e7032c19b80a900be016c02881cb019a28c45138a2906e601e41c982b90296092451580bd03b206340b983f107f219045198365096e0a2e22784a484930cdc06683850175023e02b824f066e023a0bac4630529023e1bd80cc80af002c1278003001e015c0ba82a9011e0cdc04f83af0702016c09e828b1469023e04782a9019612dc22082bb04921a2c109424980b60e041248399027a28ca124c05b049204f451542498196017c02d813d1452092451942bb8296017c02d8a8115222adc0ec80bd07f20e6431e42a9866e016c53a828b86fe027c10983af06fa0ed20bac00f049e002c04780570006032c02f805b00a205d45388a8515662a540a582b5008602f40ec81730c2a05bc53d418d829602f431e4175801e093c005808f00ae000c19b809f00b605d40c683af0fee0e442448caf1925063625d84bd0882180c2a68337013e016c1d8868b063a2ae20bac0cb066e05d4153818c8493055c1fc80bd03b218f20c6c337013e016c1d783b5071609240a5828b031a02f415d8a9a85170c7402f805b15360764544424980b60aec53a418d866e027c1d78373076a0ae41c980a900b6))) (q (ReplayFast.packedGroup 6 0xb4e1cb8366817f02fc4208613017e0b4c41d40bf817e184a55fc5ef157d2f1628f83dc97830a0c4964bbf872a310a37dc61b0b32136a339c6731735093e13c86fb049d035606a82949777012c0464b7580820cc2581c60116062d1e5a3824094d3182c5ba4a67887a3a82532c54d19a100b601681b103ee05ca511ca2314ca29a40cd8c6694cb067c0cc8a669447317c532819d18b9137651184dc977317bc13c867c976f154c3058db2976b148459b85e89543170c20d8aa09767290412042f985f2015a5d8c5991b712ebe12f8726975b277c29e89e2975705742524ba98aaa156c1d84ba781920ed25d2c3bf15fd2e8e21a8a6096070ba417e83e514751b6e13f85470db50bae1758b02973715642744b999a16092c60d4a998a322a625cbc3b905b211fc1ea4b9584f61f0a5c8c36d0c7d2e3e0778240971b030c0454a2b8bda16d45154367856e0d9a5c5c54d06b1185e1d88b8b076a156c30b4a2f8afa28ba0e5c2bf03952e2e1d8848d07692e1e2a781b0970b02e40334b8380120c7a582c58107691bd613a8b0489370fcc55e849b0dea1b0a451c15f0201072e1a481ca8eef15142a188a28cd319a43bb4b81929a247c14188f496ff23cc4a4828312392df644a887f050622225bdc5d911e52dde26184f496e72304459842511512dc60a583f701ed2db60598ccc845709f423e822a958317142b38ac096d718f40048b6580220c7a5b1ccc119e2066c5544007800e05ec3374b6191ca244c141893696bb2454475828312752d6e13e892c96b317bc48747178b921c5a5abc449087e128a5aac01b005a0c125a8c169049d1f461df87d0969f0ee420d83d685ef155c17b4b4d8bb237f44734a818c162f4a17bc48f05ee2a025a4c43501da33d25a0c5850b6a2d025a2c4850c0514162d385ab0a091fe629e87a50ff12d0e2a08c5684c308c4130823c8ec31d845ab4af795ee307409d8b648fc311f413c85ef02d21f8259dc13b15f12cde2d3823c861315541844037891e0bdc01b8340893300ac1e5849915ae11924eec47d13a524f623e847712791b460e880c1818202320e4c1c91cbd073e2a281c713ba13820abc1cf000903d6065815701e907663688aba831f07640c74b3581860e242304b3189860aba352c5bd0d492cb6266853289e717042794b2783f6001c2c84b2381aa05d20ffc2750506239c15081a303fd2c8614181918bde09d46e0417d832205f411e42a789320a9c2324b1d963a177a58dc55d0ae12c660258092962f08cc11e4b158ab21e5a583c55909cd2bfe24782f707cd2ac60c58ab095f70f0456645cf877e173c70743ef88820fba576c2b706ce2bfc16e4a6f809e0f9a337c4cd14dd19a65838afb15d906263378669031113ae2ab84ea9627159c1ac4b07827a2bb2575c13d02662baa54dc5c103162a6a582c8e70506189a581c48f07dd2bf62da84810dfd2b4657e8ad09603377400e807095fb2d6409a8b6695db2bf40998aec95f704ec6104af5804e0c0a578c267023d2b9e06880f4830306040d84ae5888212fa571c3f708552b861a3821095bf00cc0334add81420ec206dc0db0201131600c84c495b308bc1384ad782ba04a2262c02b060507ce262851309cd05ee0bd81f303212b561638334959f0d3c0384ab98a962ae2566c36d093107ee0fd819481ff03fc08f4acb81da090a564c4931669188e31182bc93f7171c4fd4ac5948200bc071823e84ab03b422183ea82ab094412a815501e92b06266850684bb097470b4abf84f21bfa34ec25d0e4d19ae117847d04f219ac14186571cae09c222dc69d08b505fe0bf8192957b0e6458f4abb87260ae418f41838362060c29840d781ae05d21b8c0c30702023400e83709573131c29947d98b9e1f6255bcd4f09de351255ac47b095d2ace0928a0e956308bc12843fb87720fea555c4291cd6386a39ac479084a1cd2552c4810cf92a861dc8a9f996a175254dc22f0506094254cc5550c1a086c2c845cd8b9a096a537c54914dd1f3624087cc94ab156c30c43418aae2952034c16300d102de05b83408b1f15342c74589869a162253bc48514ed2a5e2ac8a7a952b121c5bf4a918b9236ba004c0550011295e0a58a56951701d463e47c38b661f0a544c5b31931133e2678ddc950b08346e04a8381da0c4a180c04f06010c4e22083128d4b1a942eb44b182d211f425844bd8a6612f42874a8180f602041c84a7b8996139a526ca4d12a529e6672819b153929de24e8bb494eb0c5c4e84a738bda17bc48c4a7185d20f0c1f64a6f8ace14ca52cc08114b128a6411847f104912ce23c84b28fff1424514867a83e328a43ff41eb83d607c42994a6d83d606c2531c0a1075d29760568e2e94b7028c1d74a59858200ba52bc0cb01e9294e10d81d28feb09ec3fa4a51954a348c0ce8cec8ceb328c5658d41183619d46854a4d92460a0c47c4a4b898e13a2524c547108d08e62e682390b5d291e2a381c6948b0afc5204a43904220bc14188348fcb1f9453b8b5b194915a629b8569036129061198235005d08e611b8238947f01346e14a3582c2047a3f2c7e5146908e611c802e947b2fd41fc8d3c9477039c1208233005d1f960cf819914fd191614182750c8912e63f884b90fc928de5548d27033a33c23fbca3b146e1fda51dc9851382108c4f24a37884e10944bc4a3599b6) (q (ReplayFast.packedGroup 6 0x16f4055809f00be01742ec86cf0e5a05a435987f10542111c1148ce104962fca23cc1bd004200543be84a500b6017420d85d90e461b843f8858501c2046423c872b0dfa1b541ad87f100c2017451e84ae894b00843be841b037a005422386d5015602a402f805d19c22fcc12582991a5506f600a875b0f26083440240218e6a202a00ac73510161df400a8021037a10941d387f0837b120425285d90e461b840de851907421ed20dec06100b61d244e38360804300543be8021037a12963c98481082a111c2ec87f106ef1cac0b486a8837b1e4c02f83a707421fc43a6842502d21dba010c735002a0e843db40158f2609f400a806100be20042b3874e802b11fc2da877d001609ac0108415088e10f408987f1002a1e4c23f81691792176200ac7f1002a027c1b9808d0152018402f805d0fae1e443ac818b179628146368af916ce0fe40de813b18e60ddc60f84a508c631ba010c00b04d617041b983d100c2017c02e805b074e1fc408c80e10eaa0d84010899705a22e4c34587d70f221d6420b876f831631c2345c4250ede1a2a3aac3a70fe2017c02d851f0b1a318c51187590eaa1db62a18b1c8c47106c3118751890226ba39ac26b00150af60768118823b09d4614400b857a1e4c39a811d0fe21db43ba87bb001616ec5e7872b0dfa05a43a884b08eeb3184397476d8a161cba08ec2bd0f921cbc223811c8e6b0af439787a90f8e142e221811d81da047215ec7a910160af43f8872f08a7017402d8447023d0af63c98169057a1094397845304b616dc3a88734857b10943c9872f057a318c229850b0eda175439686b30f0609d414182a28ea31e4c030805f00ba016c5e68c8518d229ac13e87510d9d114e212847900c2017421e8453023a1244070877498c705a43c94c6180ba016c21e811e857b109423c805d00b60af41dc87230dc20f5c070811697931aa439547a997921ea260ccc1919751ea639780ab18c2148c04f82290f2602a402f805d053220143be875b041a1ea2630c72f13f602a402d844b0d0d30662778cc2970711dc55f4aed94ca16a43984a8795da140a4d7c41b17d9067e0cf8a868fbb03b43ee40df8782037a285c5bb0b7a1db2282c5ab0b4e16b428589af0a09047602d811c830314c429b81f703012bde0768ac690f309fc43c446189861182558c5c9183118961418ab10c4a0b3a574c04700e11d863b08af7027a04cc5744b6b889a06dc6b7400d96d600345c14af380e601e45794c5f840a254262ec205041a22f262cc5b30b6a26e260dc5bb18352fee1f98bfa849f09e412743cd879a0f2c01748558836109442a487384ce0aaa40cc873103208244194c57890a181c4d5c49d097d118638386cb0e1a137c1a1819b09e90e3e23f841b1355077e1c78460834f17bc491417782ee077c0d34c558a4227ea22fc07f08bd28be0ad8126851f1634064828f0c2e28ba629c0a107693146249896a85230a443984a5d817e35623bcc4810ef1220e13f8882848f02b4050815f048e297206ec12701ba02a424484991481019601a80b900c91a3e607868f1575137613d8545040a061c26e48b798a226742a388b698a315142a188a0989706bc0c24be586da2e2a175c44305d528ae5f282a28dbb16cc29e8abe86330a0c18c8a9a849f0eec09285ef14561b74256824e8d2f0a0c34b8c28988707ac35145cf877e2e8c21a85cf01ca0afc1f34af5884a19c200bc01715e91e5e28a8796987b14fc29e899e835b06b429a456b8ad60d6222dc481024a0eec22d8ad8835302cc0d4475388fa1d4a616c9f310ee08344a94087816a021a614c28315b1309623e89b69847210429e884283cb1a6456c41e183ca078466a4c218b4e103a06cc0d9114530761b3846a81bb03740974c1b8b7a23aa075c5c311f1039607280eb005d25762a0895c8f47150c3d14a678b96299a07bc14b01ed12661b484988cdb11f43364c0f872632c25d5c443181d2c160648b049627156c7024ac18a2e2b02172c48f05c92b7e0598ade8b9f10d42e74abd87e62af2556c4311559294e2aa8a529587152c5614a318a922c4a4d5c5b914611afe2da86be8ad315242b444f184f626aa09fc27d027d13462dd84f086f3150c1bc4237846e13425bac2bf05920fb2573c463175505460a88ae68b47168c2d58b7497eb18245fa46358986106c31a4be7857e38da58ec47b05b2109458e4a8d81da2e8a506c443151908ae0b4822a886710cc5f38a0c983311147084c178b860c5c261818b09e930563998e5715b1304e2e08ab0982339ac15e46358c6a2fb2607c0eb05e60faa2b8c53f0ae1261e23b8125130d303662a85d6938f0b444e347a388fe1e8a604c4c309e5095e1178256950b09f454246358c6a136a3f1c18b1a0506fe28d87e2831304944ec403d833205bc0df803d0311071e13f8085090636dc0e34c038b6616d44af4bff8a6e14c40fb856c97fb18145e84bf983de08940508bfc97eb09a45f5c23d0b4e179a5f4c12515b12f9e1df8a6107ce013c18182bf020a103a5f2ce0b04a12f7e1408ad897b7152c525471d8bde08bc38e4bd7878e1cc25eacb910b522b325e9c26517a310fc6564bcf883e0af25e3c417172d13f64c28979083e25aa153c3c106da0a9c1f641fb89fa07ea522c2ed09d520ee13f8279110d184e0308a4486cf04a4097815d08c9) (ReplayFast.packedGroup 6 0x9e447e490b8aaa2a02484c2c5009e0c1a480c5af058a0f7c18048fb96fe15145be48d991b225ac20d896291b3108421389ac91af11dc48c48d588ee2772468cdfd04e50be611980e505f215d2463cc1b0e95204613c827f1021221613c827f1109230e13c827d1201228e241899e90ab047c42a88a28f23120c3c848818246050242ac12101a6047a3a4c0ed04811b5e3a484250dad212e07182408f372b445758b3b183d177e24085de89fb1e6c27e48498b5608cc11a84bd12b1202e13e827f1121201613f8888900328bc0ad87ff973e08fa3f8c2f305c215d23efc8df12660a0c48847d981fa299a3ebc247055a058c20947c991e2109447247c782c6057c20547bf8902120c4c747bb81d215d2349c443152903ee28280fb0d251ede0b48e788f6b122c54647a9824a09ca3c9c48312ad1cde2ad873683130624490479188ee26523c6c59b07a91e0e13f827d10251df62428c1c8eeb108421389a88edf044c156476d879a11923b5c84f083621623adc55903a51b5626486d48eb30324112475781460eca26ec85509b91d56524881a87570eac39d474f925e151c446474d884a106c4c84749936e107c4d647198926278236ac4cb01c91b3e21a8ba4874b0e94057469b8a8a186a324c27d04f209fc44045df89062622284c11b023e011c38c4507878216ba27eca1b13651376424841f10951366254815d08d5133e28484cf0a0d12e64b3841b12bd11c653783e8859f11c425c41c78a8e071a12dc27d15f9095e4c2811991b6046412d8157121e1d3457b897d0b7a18342d889630902095c3fb85d517721c8c29d85430dc2255c702897305030eec167425792c625f412b841b12d60e8c17f895705b21924030826709b2056c620425784ae0a04030425792c616f42ef86990dc22b64324896b172e095a12dc1190e6a096c46d8b5b0b622d64487897d125a1a6c26e897909fa1d4c0b483bf0a861a5c4ab8123024a2b344b9469b8b7a2d641d189570a86120c3a5425b91b6096c5ad890f12c624b43fb841b12d61924614869b0e4a1d22324c123024a29dc4b9425b96b61cd408c88db04b61376496864912f1096e46d85bd121e25f44b184811772150c12bc3a312ad04664c2825715ee236c48786cf0e6a096c20a81190daa1c8c3a441198e6a0a4c12b84dd01da14b408c425b8e6a236c2de890f0d9e095c2ea87230d322b6412d86d58d322b644c1892d0dba04e609c86a484b71b543ee825a8e7b05ec3ff46cf84ae243c13a8af712591b1630782b084af26143a682570e7a105448789630fee106c24286c50d9e25aa39ecb5912fa236c4c189630b7a14f455246c591b6258c49687f708361d244b5872314ee1a6436246cf8c1e26aa12bc9850e9a095c367890f0e7a300c5ac897d11b6260c4b987f70a7a04943998e5717be0182367c8db0b7a300c367897c8e9b09e448746cf96b2260c4b189730baa14f42398e6e84b704944b642578e6a2d6c12b873d16b61cd46018b590e921c8c34c86ff04b614f4367890b17d225ba367c8d711861b3c36e425b8e6a249c48488d512da08bc12d425798062d644b0897b130223644868971090214f412b47498bae16f446d4119974204f40998b39189a14340a981188e7b120423b895a8e6b129446384a5178223ea252c90f0506236a1acc4a506b113fe2d982ae8083010427f41a183420932397c47d0e9512e620f84b88ddb1bb422e470181da20fa378c0ed1c2d1b565ad8909124e25d446a828302d21372367c47711a11b160918c2889bb25ec49386a511a9117e04284dc8003000422f43cd80020f322e7c0010b9d039600080e48d5300045d94673800219ca124c00104911a4e00087008d170004581464f800238fa2ecc0011d3d08e600082388b9b00045624585800229622bac0011481142e0008a3a89b3000450c44bd80021f7a0fac00103e9085e00082168027000400940af800202ba017c001005d0f1600083c48973124c60844a58cf6143a23cc2d90c6911462fc82d908ce16542cb87bf08a1023e23f82d90eda16542cb87bf011d119e3d185de88a7062c51543ed899a12f21f0c2830ea50e6e70989b513190b3e38e84d900a10af639182ce84bb16f43a5425b84ea1c8c34c878c849700a44e541bd81261f0402583ec82cf1f045ed406d800201b2055c54d1c0902a60d181c2813f00e405c8c36802b17b46df4001802a1cbc000844b17e90186133873c80bf155c3274015802a1d6a02ecd5d19da13bc6b8401f8b5a308200ac72f002a1fc400082670a16027c20a801f04ba096c2e680e110161f643e4880107c2161200fc0a90002099c00f85ff01561bc202dc5a71ccd007e000826700b6005403080a900be007c254823d025216b423384b919de066c65f405b8002017402d816704ce045a0b3c09f0226016c1ad8aa8813f000402e805b15e10186000826718c100862a986c4802b114c1338000801b1214534400b890e2c32001c60b0ed50006005825f0e5e00043e4805d00b6110c15e40018efa005401081bd08f212943c985bd04fa000434982a4800310943f885bd0bae02ac04f82290f2605940b3827d0006018402f805d0e461ca439686210d660a84144800114162f8466e8afd001a14ec1cc8dcf19c50006030805d00b6092c5278bef17b200040cd839b0aea1d5a252c79304fa))))) (q (q (q (ReplayFast.packedGroup 6 0x13040d8461b8902309222cc4590faa0eec4d445b98b62097430d874b0e0a16542dc883709b60b6446e4617823a185c473461f8b62187c2c98b428c4b159c26687428c2f068c0918bd48c1f267c2a388b8830b16cc5984081898e061404044d393e629340d389ed09a62302304c2750dfe17ec355869f03fd15f6483822f119915a62eb87230e961f0c29e88be86570cac48144d38cee254a228cb6116ba188c526437d88ee24fc46b828311d90cae1be832b11850cb6269832c857b2dfc47d8451057914e651a868685fb0bf4312450185f61b52269c27704f62412196c88704ea224a0f8c32d0a0227a2016c4d3005a07c229ac91b128a0a0c47845338bda23b222dc45b0a86151444c45018a7a150c4d041cd8da2073222dc8a50a8e2622228c48116c10af65268b8115120af21f4ca4d084e2d821d5c9e513a226945e389c086ff17bc5018911010a22220d8c54d0c7e06c4298436f888a0fa41b5c5ff0bcd0cb629f853d13390cae22888fc80e32cd456e85d900e10ac62d9873e855715242b48530844f02b40508226843f17b42f78916843726fc21289e2843339ec4ea421586de1df20f8c36b0c7d07b60f685410a7e14f444e41ed83da22d42a3899a83db150c2a2889e82af27944ed849313a103fe45f88b90dba222202dc26700b503262a884e880e3153c0e9405b80e2016a04ec50d0486074c0238dd080b7032404e826700b610e407f40c9813a099c36280c90436001410c809d0c1e099c02d82ad08720eac08f40c9813a183c13382b1013a183c0f68db504ce08f402d8025042a055c06481f1167a1dcc21c832d0f8e07da0f8c2670a5a0bfc2808a5c83db099c4c3809c82af018404e40c98916032204ec69d04ce055c04e860d056102760ab821b03da02745b7821f0aa6099c11e85ad0b4e16ac0c041ed82ae099c04e805b0656172c11e85ad0b5607b42c68b0503e1055e5d3826710e50276133809d0c1a0ac4133809d0c1a087c2a98e050436016c121823d0b5a169c22d87d7094d027604e821f04ce016c121823d0b5a169c074845b0aea12645d3837f0555027604e800502ae185a22dc45b0825140611e8b630466341210fc21f0759116e0838408865b2634309421f865a087c1d7432d8c1a099c15840c9819206941d8429b848216ac58341ed83da2bba147c27f010a291a05fc0bf147109a615f832c848f13343e841fd80560c120fcc68b0ee907de34e829a80b72bdc02d40d98ace28c439e866e818336245cc8674817f1d840cd879a811705ec0fd8ab881032f6c2c2803080bf116c4b9405b90aa017c306854904ce020406c80e90d3a399c02d83dd0a02091c15882ad0b5a169c2d5823302ae2004226821f1a0a06042e6878101162d8c16080bf13550206133805f1cce2b1c11a823301d218342a48587056215f4536808080bf1a741338e67158e08cc07481f700be0f743ac8d0516c62dac3c0806105fe030405f88011355017e0fb852d04ce017a0fbcac701d2399c11982350b4e099c30487ad17ea1dbc0fb852717b616140fe855e83ef2b1c5fa86090ede09a40f782671cce169c3d682330b5607dc33d84fb0a622e1c29c41f7958e2fd4304876f04d2399c119869d03f2099c2d387ad0b560a3c28741b183ee06c2040c5330a6a0204036426984d2182415845018c1a294c28087a6833f067c5c48a7d033a32da0cfcce1033e32a24d5cc97189e04d459f40d98c1a099c06c82ac8377329458781bb19a9265e68f8d1d06762a3a4cacae9048521ce43982aa818b099c06249878c1e2602439cc531c3e0ed242ac26700e11d6613386c510e6113442a424790aa091c15540c58d8a01840f7875880e31c9c121804700e2028c05080c5053621ca02fc23d0466090c39380e900be261c1d684eb0e4a0b9c00285cc80bf113425b860f0d8a12ec02f80c9180d091e08f82470d0d093e2da824e847f25cc628897881b308fc06c8116932302e40b5498d809e090a112c6170449016e133805b0f59261e133885500c126061588bf9055925ee24088e48e4b258c3b98b3d047a03a436a46fb8bae1c8c39287030df525d6493874a907301fc03d883885031b8414049718bde09721ecc7030dc2136c2ce83d889671094259496f80fe01ec0e8496d8a1a29fa09cc28302720472352c6a502d2277a4b3c481126d258e2ad824112c616ac74947eb81c203a407187eb07b5258e3b982410d5216ac52a43eb8ce20fac02847ff824e1ffa4b0c279120d257e454841b1159039e07680e68fdb26ec20d89cc8eeb29c43f682fd0a1512e63ba84b892b71dcc59e823d05c60bd42ba490d8ea22d3c16880e10f131e245cd47eb85a219ca1f5c2d101c22d1a073c90d0ee6039c1208a7105fa15d2178c0ed08860bc450683eb0c021faa36ac2e70ae913ae2ab8b6909d5147e28f8a4481f3121407c46458aea08f2312c2e90ae90d060ce8d1a85ef189408e403786820bdc36a80368c4b04cc32240e781ce19cc5cd85ab171d0be62d682f88233174c08c408f884a023a21bc43718ad16ee2dc862481d716ec07549278b26249a24cc4890931256603a8af284b316c462c40d984b20362172c3c305c924be2f789868df716cc37d44338b8e10ca36dc4830db5249e2f88bb0854f1224153449b8732126a486c7730d1519ce3b98672910709e444148fd84fa) (q (ReplayFast.packedGroup 6 0x1b8435985d308a2236401880a90902060a054c8a90fea24da018c85d0c46214a006c00d006203040bb860f015203fc089810482ef09e4402411395ee1efa082c1050bde1d2c2ca85bd0562061c43f4105918a22242de818712e903fe3078885114603ce48e897111e502a6408860f0151030606080f308de2a343df40f38c9203cc2f7860f0e9616542de88df119a23cc22f887e81e7183c324891d120e2314488888908be16f42cc874a8183183c32480a9908e2084417848312e101b62ba8e66806300341f8806d0062016c7338267046608d442484bd01fe2caa018c7bf0b6219240b38bdb07ba0b4404580c10bde03cc08288df119a21fc04282050db6151c1b185fb00621a2405441058bde16f411785d70e961c8c390872d0d321a44359811304a609bc138825102a2192c72881770fea0412089cb7d050604162a3893281e720843aa825c818319244178907118a244444482050a8e021412e89f913fa28040cd80f313e901b600680ed0d162a32006c06d034e20ec0068235046616ac2d689a511821b54042810513da092c2d9811313820b640c08ac701822c6407483ab1616161437382ab0f1e27ca0c0c293149a2c243e08cc4822727b42d989a51182151c0d3883b15ee03b4526895306261d4c4f2410580da269446085470daa274441d800d046616ac08289c10b6a044c0d38ac7018203845a089e48227269446080850a8e21dc36a88f9034e0a4c5268953150a27cc2a8874709d2064c4f887c103162c42082c74d00190306133805b074e261a036c0c1158e0384082806d0f7e0cac2f783230c1e231a060c06d020a183c3df82930c92306c06081130e950416036800d0b5a2bdc07686490626041412b8c1b0c1e1f3c2eb874b0e4616642f78703123a200c48841058b5a1dda036c00d046a08cc2d5806d00b6099c25e884909d203fe2fe898080db00343a68c1b046a08cc2d585a70b5a1924149816717b60f742a582d1097a022c0c0836301fe1d1c1ac82230a5e175c22887230dc21efc46c806d0b821f440828751036a22b207fc36305a2192460d87bf11b2175439187210d321b84348806d11b21efc3aa80ff03070f6c3a8810f922a24ec17b88ea81ff1d3c4de891315362392040ca7919710036425800d04821d2407f8e6701d209240408b19052629344d288c10496021458440ff8e92090458c80e1001a399c07482490102192460d87bf0c1e03fc33781a3021e0e9c36b82cc821f19240f6825681ff1efc19585ef0c1e192460d85b101fe1bfc06086ab021d02065ed854b07ba1e5c04588e1120202042c284f90ad6060a195c913118a2a8448a42cd8baa19f439186e105990c8e44187d715420cba07fc5b10baa1c8c37080ff0dfe0b362f7859b07ae244a07fc5f904fe03fa15ec47710bd092e4f68a25118107b660d829311b21754391869914661ff45bf837f0e95044e2f78a09105e24740c38888821f19d44af861f0fea1daa060cb7f16ba2d8422886bf05b217bc488406d8baa1c8c36c874b0bde22243cc8910801b399c12085d1018201b4125810f022616840068a4d034e1de445b864904b207b2089cb1905261924089837f18360384006878b08b61d2a087c649021d092e2e88241098e2f6c4808bdb01df0d541ee406d81de01b428341ed89ba0f84102879c82272dfc5b0811305b21f7a089cb7f11f62e045ae8b610f7e18d2087c10f0ef2134a087c1ed0a4a09641498c1b0bae1c8c0878a1f0f7e1bfa087cb7f16fa2d745b087bf057a061c20d832a820b3434655819919ad03067338323048217443a480c101d201b416640c1848217442928223121203a403685af0496064c4e2823d03da0a4c3248a73020a044c087847501820d8426985b909710c8e12085d101da0c8a166c5af079e092c16682aa88f31f5440c43238a96131c191438f8aae1954273432b8eea1e6c23c832b0bde1bdc1c74801821a104a3f8c43515451f8e13e87528f3b09646e0879c8fab31744a78c5d0fa900be07180e9005d195632a852a8eb315043ac44eb814a186417384ea88f321a423c88428f3728a43cd47d18fa2262c2a388a68fa3150429f88988d2f09d434b47758eea1f4443442538b7a08bc12947d784f221e23eac20711251f4629f8c228f3b24d44a38943126224e41dc84170f391dbe28a8b1489bb13743b747c7830e0ac23cdc79b10511eb658b81928e8b1d144dc47a385062a1223cc84f10b211e4437438f8bde2134433885710d2210413c838e8f37209441588270eea11e441147778fe209523bac54318450796391812503c91d363d282fd17b5168612c89471066241449a85ef0b41116e22d877509fa150c3a647758baa1c8c3708b4f0eea22ac3d1889a8eeb15142a389928e87152c0c9808b14f517063a188170a8e210a1f0c8870bde0f822d0c8931196252c49c8905045e170426185a104990f86324887d110e224c1f088b089bb1374431885b082e21423b7c86b10b620b44228851077217bc3ce4761862e1f8a1e2c3c506251d661038c0c8043122401042e985d2228429f88bc8e87150429f88148e7f09f413c89048e7b29d44c24323864613a230cc5570b5618642ba46d589062692368c5b31b611a1e0d781cc8cef17bc3a942e98a8e15044d040e585d20392191c2c50645183e3bb860e8ceb24ec20d89368c7f) (ReplayFast.packedGroup 6 0x1c8c0c18021001a07940f581cd14e6060602d84890ebe0604036c49900d907ae34c805b001a16cc26b85f50a7a2eb44df821b11ee07ac4ec8281124107ae404855b03020db40bf89210a6e08bc0d181af04e60f340918acc83cb016c1d0800c8043060c01081778b2a164c2de887f11e21f5c410854508fa1f1a010caf702ee060c01081b5039a17bc2f98105820a20ba0e6c74b09021cbc4db41b58be217d42b440218306003401087cd036906e60c3804c836b175c39185d30b6629cc3a587c311522dcc43f8889050222ba0cfc48f07820db41538c1d05a200a431f84da832715143a541838f0200320c0c08905de163a0bfc5a9052103e613e896081e7159c54c40a985ae02a2026c5ed10bd0036018800d133e2ebc006803102fe03cc02680f90b6225240c089de82ff0134018800d118503ce5d7800d006203cc2ef87dd0f2103ce018800d01e603e65d78031009a00340bf85f701f22dfc35288f281f32ebc29f85f7001a013401888f30c1e27ac2de80f90bae2dfc48e81e513a906065bf8677123905fe0268031129200365d7800c82bf133411c400d801a09f4006804d12c100360c0815f11be16f42eb87230e5a1a6435987b911be174c006817f122106060af804d1265057e241815e82ff153c0ff415f8a86057c16882d905aa05fc12e85ef16b2244c3498a7282ff239446285ef0e96306c07687f082bf16c437d85950b260aba0aac12511a1049e28c8624813f014c04f410f88ee1bb206ec279125d023e03e80dc809b2bdc0264061957e246a026c10f024e01843e7869d00622b1c070804d011e237c4cc89a3122216f42128c3d1771023e2a1808f05b21f241ec87230d99049e03087cf0d3a00c447989eb13be26ec2de8c3d084a2ee448e410f821e04561338586809b01342de88e480c312ac02d826700c2045422381ef03ee051c0af8163023e0d3c1af8dc91ac235646b7849b1ae5045613386c4821f1a74087408f811e119c2de88f0821f00142e9800c821b16143b6405f8dc2017a067c0cf083e10a44b540cf92f210844e440c188f62d7a05fcb5d0e6a0c5c5c0409d82d22492045ccb919ca066468d407186da2ffa02fc78d0dfd01262418798806300c43b980490e8e01c42d685a70b5608c44248b9b05fa372c045850100bd022e2e9805b017e105407188d9084e103c46d890f01e2094a02fc071046200c43b980491092016c3a385ad0b4e05fc2ac805f006201c40248773109216ac5838b9b05fa0304600846f0486027404540c18ab215e42c5855f16a6074a045c04900621dcc038884900b61d1c11887ef0baa1c8c37086990ab216ac5cd8dcb05fa0b442d685a702fe038c0458193121a0f6c1ea859d019e0304087840f081212840848217033d03062e9805b04621fbc2ea87210d221ca438682930b4e08b42d6856f021a045422684130942049c10b8a23018204cc6158c3b033230c2060c535018203960b488cc813b00c402480f9011701243a3807104621fbc2ea87230dc200c43b985ab17360bf4424805b0ab2038c1f5818080e300c40248241013a1d1c5e28071175e022c071842711b625fc41e890f0b7624b2071c913126e26f442985bb11c9027602d8a530752147c5dd408b806208f41208bdb0bb61c8c34c86e100e20274173825f07ba131c12087730116312c017409d809e15643df81cd175e1fac0d18a3280e32f6c02785590ee600dc34380e4809300c43b98049173616ac26484cb005e0902024c0310092016c133895a809b1efc489898f137e17bc13c87aa809300c45d783dd098e055428a808b0ee6174c024804d009e169c275861300e2143a02fc23b013a0a4c01880e70ab2176c39181930dc21efc04087eb16c10136071804f160e1dcc625802f0b0a0b1427c855e809300c40738b0702aa145441f804912c609042ac877300be0134621875a817f0fa439a405f8ba61efc46c87f7082a08d42d685b10d52184c10a86c114e6124405f84270e6a236c5ad805f121d02fe4c7893710a626fc5b0853f1509012601882430bb620fc583808b12c609040aa851501ce15643b98183009201343ad81eb0452028409380bf03271cb435987230d32208441781ff1069060e2e987bf0bb61cac37e87290c421c8c3708699046a08cc2d3822d0b5a0b440e686130b0a068c2878a330aba01445f683d50b2e06043be81830326124440084088327064c4f18ab51345064e2b889571bea26620c1c451122a0cbc13741818e5a1acc391869911da24640ff893e82ab00c458385590ee6174c1c7852b05ea0b8c35481cd035e00ba018cbaf0061044e3058b4481ff24dc45487b7136d02ee2bd8dc70abd00c63d285d3001a155c018805b05da099c59540a9884e0142018c5d30f4a003401b8bdb05a20bb401880bb0152233443f88e511b6109c2ed87230e5a1b8435980511cf223b40b48b2511e102a62e987a5001a00dc5ed82ed01760b44018802d0c32131c2de85d70e461ca4390872d0dc21c3434886b3015203fc2138897125a12943fa40ff806e02a41f8848107aa0f6c1db859d0b3e033c2d785cb071e15bc0608251031625343fa88ba81832e0439a818b09e613d40aa81e9062a159432840a996c202a205dc649106a206c410882f10a620f424085bd0bde0a0c213867d017606e45a640319836175c391872d0d32))) (q (ReplayFast.packedGroup 6 0x2c3c09e8b79014208ee09a8b9f185d08e609a8c2e846f06040838be2846b29ec47f423184d6346a114c2830c4e185a112c6050ecd086e356824c8343081c0c381a0843317142f1421589160fba108c3f306722af436186eb0859082e1f881ff889e128a0fec05b0525067e21f819e831f03b40c7836e8257181c09541f78a8215ca0f7c26b004907b613586f082ab17140aa41998b8a063628b818c831f16b4704416f80b201e41c98e48807b05bc01e8199031d07ae1938504839b2a9c22a8a5e837308644e6404d877201320dac76f00b506b60c3881e833f171c2f4419389f60cca0c4c0a1015a163414b835b0449060e047823c830338ec35e83f907322d940a4417f8c0e36d20bbc01903f905ce674839919dd055628985e482730bec5ed41238ab21ef206cc0d9061904760d181c0820b0b4456140ff8a82329c2b940f98b46289c27240e38896016a06cc3bf046e173a055c1ad0155033e33d8211072102a64d282d9138101c639e89f0809b16cc5ee403f8266283a01dc4cd01b1008671882ac803715143e3400f801e174c010800d007e006c3088b1302ee00ea01fc02101f2003c2d98a73007e01342de85d70e461cb434c86b300e214f405486fe80e324840c4811c809b008407c8a73007e003c2d988f7104223b429e820d08ee2d7a01fc00f004223342de804c8037008400d84cd001e00345328b91164a15740d18c1b0bae1c8c39486990c4201c40678617105e00fc49040cf8d3203e44a889070afa1b74139896702462bea038c8f7119a208401fc53d12c900ee010800f0bae1ca431087230d321c0c006801b099a2e440d18a650aba03e40da819f146600ec01f86170902041201fc951106a1d6444a403b91ee23344ae887e803700fc010800f0fde175c39086910e46003407c803b003629cc46a804d0e9614f4038401b8042174c007803f0c220034589801a807f0034010800f0fde175c39686b30e421a4439180f9007600fc539804d00e214f43a580a9857a0df4731407190ea27bc54d8920809b254449f853d08ee1d2a01fc54d00e216a46e7873080771c0c2d988f711ea231429e8d150dba2e0c168897b054e23b200dc02101f2003c3f785d70e461a64381800d009a06d400d803b14e615a409c88d68077175c39186990a9a01c430b84c111121e84417401b91ea21fc1268820801f0034010854d06e6135c007801b03662edc01f868d0ace28c4337817306c6068c1d0811901f2038c06784290bb61c8c01d86990dc21bbc5a689190152234c48981cd05f2091a067c5d311e2246c5a680cf16921fda071c0f9127e2514483857d02aa36b201fc02101f21fbc2eb87230042003400d8bb7001e03fc071803f0e421a44010817f0e5a1acc703872b0dfa1c8c34c8021001a0a0c0b48919059e073433c84b316c105fe0bf89e0807f1cb435987230dde1b8432c81b311e223b43bd816905460a9416781db11d619e44628b610f920494143870f0a0601443368495007d038e00680210b66253449f89450986233437787ef120e2acc38e893b077619e407140ff801e0084006801b176e23543f785d70e5a1acc394870d0e461b840d9837309ae046407f803b03022e0470389e08303003401087210d222edc0bf842906ed05fe29a88651826246a01dc8d50e5a1acc39586fd0e46196447888ed10421dec462842902d22d4409284b115a60a940a08495092e0a14105803a81ff253441a88cd127e305c054893b1692038a00dc00d0742006a026c94d106a093444a401b801e0084006801b0cde0e8c0268649034605dc46a85d70e461a6407f88e7111215145ca81b9151103fe29987c310fd01360108649004224f449f889502ee17b40c9401b801e1fbc2eb87230e061b84394870d02fe060439686b303d6013400d88ba809b23543708021001a013444b88af103602a460b818301fd01363818b95049a01320f5c7ef0bae1c8c38186e10e521c340f681818fde008400681eb03de06040fb41ef911e222c44888130152305c4468183969222b20bfc3a30019003e00683a1001a0db4518800f03062c4c0d684d702321fbc2eb87290e1a1c8c34c800d02fe07bc30b8915123e305c41741ef82fe135c08c87ef0bae1ca43868021129a008441a8c17127505fe00684990662135c08c85d30a521fbc2eb872b0dfa233c47588f509860084149800d06da153426883170aba360c298853508fa05fa007c021001a0db451887ef0bae1c8c381800f03fe06063c1824d1015003e0f7800d06da28c41d187ef0bae1ca43868215112e206c45988bb001a003c2fa8c0902d215740c08aaa842b008444a41ff86da28c41d185d70e5a1acc39187030a8a07dc007801b90e21edc4f0400f86da122400782d10b1e2e3400d8019055616a460e41f78a8a20d40c3824d124e24a43c3894083df0084006836d14620e8c3f785d70e461c0c0f581ed90fe1fbc2eb872d0d661c8c3818821049a39e40b488ee83d7232443d824d103906b61b684890ebe0f1c663873102ba15342bf81ad074907365ae8be91229060e30580aa830312445764021801a016c01085970b7a306c33c897b11ca0e7c3e485db0e461b840f283d680c3399c3dd8ac680432bdc0068021030607342fb85f90bae1c8c0c086e10b66018455f891912262bd40f2c0e1158d07362eb872b0dfa) (q (ReplayFast.packedGroup 6 0x339c0208be3002200cc0818a7f007233b419f837307460b7426b8dd30522013e2d3812a808f0284008839f17762c3c0208be318d204d40a98c2e808303c40208a7f008e002467480a1159d01060198040809700e45c24009800600440508009009e2c3c025871100d62f8c06983a30ce605fc1cf829080d70024008803319da000c673833907ee01ac1cf896a80d700cc07880090142013c58787110ab60c2c0088dcf0815013e004803319da000c6738339061600441cf804f17c60fdc4b5840b093a127c06a806a809f0024008800301061234027854d072100260198ced0006339c19c80a117762c3c0048ceb06ea021c5f1810314fe2b7c137862907e61ad46778c0f18d205841294087801233ac1c980a117762c3c0018ce706ea00cc676833907ee18b434786c3089e378c0a88e61185d00260508bbb161e0c2c0278be3001205cc6348135164630ba027c03319da000c6738339020629fc56f86290d7a2af467780d700d500260198ced0006339c19c801109560fdc31686c30dd6003421640038022000c242804f19d2021c004809e810f0264027c011000612341f28601009e0afc18383010692065a004c0a10006077c5878011090a00cc67684ab07260ae40438a7f02062f8c1fb8c69063e052c05a86c3001204d46f18667185e2dc43b180d50512056c67240878142000c0ef8b0f006633b4008826f07e612d46774003806633b40018ce9166a2c3c0438ceb016629fc13783f307ee33bc5f18161047631a2059c0b3000633a40438b35161e00cc676801106ae040c5f18c6907ee25ac09a80b10816127c12840b380060266674803319da0cf40684087800633a40198ced1b9229fc19e8dc914fe0b041bd8b35161e000c674804f15be18bc375808707a20c040778306810f00cc676801109562b8c2158be307e6034c677817500d5000e019801115c20d1c012828307be000c1d18aff0521000e1a3804f002202845f38003076100ce08380f70066339c1f18282806704340508011022229fc04c8b0f006602cc0398053095612ec25b8c6919de053c09f8ceb072a0adc1ba8135185e01f40b6899103061b4c3538e590c76021c3234183853a33ac1b2844f01aa056c672829f19b60694113416d816600cc09a8c2f00fa0dd40a780530142199433186611cb218dc63b80878352021c0ea820119e202bc0c48cda827f004408380f7087219ea086c0a10022041c1a58ba90425026605080110e2202645dd410781ee004425d84b718d2041c673804f166a0f8c5878183060237b44708027021a04bc11c4107802231a425b8cef022229fc05c8ce9067600e403382370c5103de223801081a3372453f40b78ac6084a04fcdc719d5027667981dd19b501ae617813518d1004604e80a100220e045dd4011802201ac53f835f19e101ae587806b19ce004419b8cf1069a33a415a809f0166018c0508ca50fca16341d9837316da061c61a409f802233c419b8b0f15be18c430e862b0c6e028465280b707660dcc04f40b78ade16342bd8cdb19e60774726409f96da02dc0d981bb145a336a04ec09d013e041c676409f99e202740818a7f00d6339c67582b700220cdc1a68ce90726027c5878adf06ea097c31483f107e61ad4677836502c20a2a04fcceb00220d34674839300d6339c050809d020629fc01c82b7066e2eec6348373170a18a435e86b5157a2c7c1b2820b19dd0276675806b19ce004419b8be319e20d6c1a6835f19da33a453f83f700722aec3638633170a31a2035c01106aa33c2020c063023d0046634821102220044143804100d61ebc1528cf10a2e10fc1994041850e339c050837317760104587406b8422016c0838be3002210fc4b5806b013a2552035c28719ce0fc403582b504e101ae076821107e203a40888a7f050e339c01c80b900ce18ac35c86290d6a105430d80e105b60ee41eb86df0dd2027c674867b19d60344617808f00d608fc1ca830e80d733a41f8841519de0fec60581370b6e01ac27b84ce81a31ad471d8d29177e170c1fd409f8422044453f828719ce00e405c80670c521ad4008818119de2d5c2278489181e1d7c6758ae706d230bc017807501a205b404f404181420dcc1ba8a6314b6193c6754011842210541438ce701da11341f88111020e31a453f8be3017200e40208067002218a471d80f702a20914070805b001e24ac09f897680830a9410880ed18d2041c5f1811114fe02e422683f1050e02843d78cf107fe15ec2c683af008233bc6798cdb073a07745458c2f01d2023a008c03901720fc405080670c5218ac71d86b90e3e004415182dc852314b4678421181da08443fb8cec842308441538290842333bc10882a7995a1814152c0a1076908462e98ced050e339c63484ad054a0844340833319d10a961438ce7014212b41088ce90cf633ac15b83950d4229fc01c833f0172019c11f8629089e1ad41b282a386e60eba148c4a902c21422143c0a1075e31a40c1c38903062c3a142c58d0fc9060e0278135030630ba141c285009e0a0a142c04f0f4a36ea141c2bf0c890a061f88ddc84e333a415b867b19d509be19e825f83b22b7a12ec133185d094e09a844f04a30354617404186a2100c1fe80408497052c124c10b17c5072e19f833d19ce33c40e58ce8848f054c5f14243827a2de2050cc690186) (ReplayFast.packedGroup 6 0x9e0088025004e2f8c08580250976004c0018b7901ea339c021803319d600041ca814f092201e453f80531c9239640988067016211943d783cb1bb9009e01280110976004c0018b79006633ac0008395029e01e4065863d07e20fe46748ddd00560b241b34011814200441da40098f5e042c00480868023000c5bc801102b2298c5f1813d161e011c0018b79019601541b98013006633ac07a8ce7056e00041ca814f00f218f474283f107f2190467483651bba124c17289b680230094009800316f203d46738043006633ac0008395029e01e40138011161e011c02b8a7f00a6392472c8e3d00ce1ebc67880990666145c226405780220432023c0b912d9009e0018b790142002c06f829500ae00640468040804b000c5bc8133185e054c03540138002028401283f1002629fc0138035160233a201ac0090001009e1a7835d19d20fcc6764013804a000400980d519d20fcc0418cec8027018c01283f101ea00cc05080270f5e33c4199801309f62e2c732402781ea018c01283f103aa000c6738001014200d46748ddd004e02bc0698116806b000c5bc8043012e019c31481d5006633ac1ca8321030213b45f1803519b6011c2c0856c808f33cc2b08cf10026260a012c09700062de407a8ce7008600cc675802517c6011c53f806501a201a467487af016501a60ea80a1080a377419980270e7633c467284fb03d233ca032c00316f203d46738043006633ac0008395066e019c314862f0d7a1bac3168ce9069633b42568c32808f00945f1800316f202840238cd503c2078c6728cf3063601f403d8aea808f00945f1803519b6000c5bc813d03922c3a01ac0a103b6075c0ee8ce519aa33cc03f831a804b03d4673800316f2000452b802514fe0044587850d00062de4065803319d60e5419b834f01ae33a2012cde30c5e38f4332809703aa000c5bc80f519ce010c000814f0142019c032833719e2004c1da84ab02d60a74101829719b5004e2c6857b013900060198ceb00062de4677804700260e4c1cb8ce919e601a405a8a7f006a2e143148e3b0002339c1a38095057e2f8c1408a56800333bc023803319d6004c1c98ce9072e33cc0348ced00062de405a8a7f006a2e1431586b90c52397405083d3056e0b6c1ba8b0f026601ec617815d0002176466a802519b502d66778047006633ac009839319d20d3c0358161080e37740158baf020101ae001811a80d3000c19b8cf10326101c08d401380d233cc0238ced0026072c53f80b501dd004e0348cf3002633940a68cef006633ac03c800316f202840358a7f006a02e408181e1020e0002035c01100d5040e029813480d303bc0348ce719de02840888337147e0e240814111802633940f4814d006633ac03c800316f2044453f8053006a02e409ace21170904460348ce719de028451f838906ae040e5d48dcf075d01a60098ce503d205340238ced006633ac03c800316f20f4c0258a7f00d201545f1813d161e02d4081803319d60adc0018b7900860b6c35b86b506ca113c0998131185d01a60198ceb00f2011c676801319ca05340f4804b14fe000c5bc8069008202d619b850c80d300cc6758079008e33b40098ce5029a07a40258a7f00d202d4035cb0f055233c2034c03319d601e40a681e9009629fc15b800316f20f4c0218e490d760b6c1b9837500d5012e029833f017238840254013808e000c090800316f233bc0098cf300d20102009c00301ea33bc0b180a103ea0444009807d00f619a2088c03319d63354673800316f2336c6528171027a1a0c58786a705a6040e1b981aa81eb000c5bc8b350081011e0238cef010603d40018b7902061ebc09e810d8a1a2c3a081ccef010612dc05083af076a0e1418e8cf0808f33bc041800316f2028402384b7075e0e2402040478106011c02cc0b5017225b45874047806633ac07a8ce907260ae4041804719ce12dc081862b00062de4021805900f202840338a7f04963a140ea80ef00f602bc083c15d04b9040e320803319d602841d7837303fe0d92023c0f519d200cc675800316f20fc42008abb008e2f8a07ac003014203d207bc4d9094503d61ff84b706960ebc1da8ddd1816128c2448b75089a03c628b8224806731a401980ef80222c3a019c3810065011e6f28a56806731a401980a1008e0d2c31c867a81af05241fc86530d8e18b2019c033161e034402280a1041d03561a5834f01a1034e0018b7902b2097463440d180060482059c1d900cd027e1c283af09160bfa04cc00316f20fc420280f517c5021e52b8be2808f011c53f803300d706ac5874047808e33a40018b7900c601ac314813d161e0dc459a84630f5e33bc0c0824681070d6c678406b8172000c5bc803500c602840328067066e0ec41428cf0808f000c12e8b78808304f45874039889e371a019c01118d100960b88ca48023000c121400987e60fe41248cec800700240208be30006339c0198ced020629fc19f804b18d100260048ce900822f8c0018ce7006633b400884ab0c5e1bac02380391bba0fc40818a7f067e10b4008800919d23774012800d074600c41484039808e18ac35c8629001233a40208be30006339c0198ced01420acc16582c7059233ac0818a7f00b631a4029833f017233c401c8bbb1cca1624587857b19b60dd467981dd124a059426a40398006)))) (q (q (ReplayFast.packedGroup 6 0x16c496408d8a92023204cc06700a5023602d8223016e2ebc02d80530e6a0232029c053130a2ebc08c407980ee01e204bcb25015501fe43b818713d901e654b829b09ce1324017406384d6018a03bc58d00ee2cd43ad4077819213240918773005e1e22027ca21008e277a025c04f009501ae4e089e50132248a034c5c70792103a00ccc5b0c89000e00c800280c7181428e80c0804705542fe81f2801318143cf40078012276c130885f11da00244ed800712e609ac0df8076801300c44ea85d3012d001e00489d5000e025a004c0070062276a003c33700b624fc01184451362001c4ea807f0011008e00485c5004609ac095402390be2fd449f80090d0227641068023066e09ac5d38d228013002403483370a4e01ac03188ec80d72754131893f000e07b44d84069801227544eb885f0046181403188ed15222f4c558861b138626c42df831700d219fa031c85f13ae062c122809c8013275c42f83370012276430285510a3a1c5c3268b2711da270c07c87608013217c4eb806313a62a44476818b0e860022031c56f10be008c19b84ab00d601e44578541040e15dc38980631c0610fc49f822304f6284c50886ff075a1b3c30d406390be275c45782070a8215dc38a86c9095615bc011833713860c5c6d4834505a2018c1998ba7016101e603584ab0ade217c19b83ad01722fd403c40b98bc21c9203cc93f041a24fc2558023066e2e9c0b48c7e80d7275c0358559095615bc19b84c715860eb41bd8bfe80d715bc42f8023115e150410385770e2a1b2403589c3020a36a2035ce03087e088c6a040238046276c2138429084226c44e987b51385008e20a8bf5127e008c4ea80071362019e1358aca8047008c4d884230832274c0f789c28047217c20a8bf5127e008c476806b138610744e986070082019c4ec89d7041a09f418c8918804710543f48a910b92099401189d30bce108c20e85ff136203644e1400790be011c4ed807904c223b400389d703160276135801080f301e404bc04713b501e64ec885f041a14f42d98481123202744768a910fc2274a03bc02513ad01d61338010804f09e4013407384ee03fa027cbaf009e003c01887fa809f02e43ca804f0eca1d7413e807500e601dc1028079012e070c2fa81410cba1ac473c4079840a01e4406807702d2032c06986f51235034e049880c81971dc4049c6070892024a04bc28d0d5e39e203cc2611019013e04b880d017201d403c807301ae1f9c3ca87f308ee09f406587cb0a061bcc32f814301c209ac0278e088197203406b87f30c0e02e43ca827d012e1f9c23b807500f201cc24580cb0fb60ef422e86f30cbe050c07080d281af02e406b827d0f29035e04b880d017201d403c80730fce1e540b4810f07760ef43e587db00d7171c03540978f0a035c40687f30c0e121421b826b012d035e06b8275101a01d4039807708fa08740b4866b0cb6195c32e86e31cae1ac4139859f01be1f2c3bf839b0eba18145e1880681bf1c043bf40d781721e5206ac5b30c29034e2458441042a0c4c59a8dc7097e04dc4ac40d184660902060cb370bc902e6406807b81c62fd2023cbaf001d005e0768435017a0efc55180d301aa02f455183bf0e02034421780d301ae005c06f8109008e0afc18180c1042e2e9a023c6c10526095c29480b9008e01ea06fcaa3017a0efc06880d301ae02f455184c5165e0a5433440d781fa035620582690819034e597842f1bce02f41d740d181da2cd43f840cb8e6e02f46008432818310d41df84710c02074a05cc0b9149902f61df8255151a0b841df8bab0c020f944b7850a8037130c00d40bb81d62742034c0690dc902e60078b7e816f20f44c18207134d02d60928696807f00fc56440b384361fd2058ca93044217844cb40af82d220c2050c1fb046901262a38048813b17bc3d1405f8b6a017a04cc473049d025e5f88449152212fc29c835f15b6142400c81610201025629f80c0812709ac5f5408d852608c2043c125123500ee288803a8107088c69e407f8a9607ca03ecb1b17c901ee5de8b4b027a328a012c7ad0049001e30285170a92159c56080070b2101ae135818e80d30b5c23040678a260862032c48b15c901665d7829280af2ebc5264055899213a2029c0311309011e557833d1b0501161a08a9c80831544263860b0c06121427380bb09d100d60cd8c188067254c0b489e4804f16cc39c84ff0dce115a012c18b0001008e2e48968803b14f400e8baf11e5007629e8245003a2dfc011853d129216f42ea872d0d6614f42fb8e6310d9008e29e87ec803b14f400e85bd0bea26ec4e683b903ca2a7a00ec4b9073e13f2009c605195900463d68000801309ac000400384ce00ac01180290b9900066348001029e00cc675800316f203d4673804300260094004833706ba0d2c53f8ce90172019c72c816e8013000c5bc8041004a004c07a8001029e00cc675800316f20044674805902de009c71e8008802300441e88025002600cc6758001072a053c03c80a1003a101404c8be31bc601540238642804f004c0018b7901ea339c0218001029e00cc675805902de391c72c8067157600d453f401d9bba0074022808d0716009a022c38d1752024a013c2130c060ed4302844c8023000c5bc825d004a000c5bc8011027a2c3c01380b9017a29fc66d8045016d) (q (ReplayFast.packedGroup 6 0x2edc30d809b005e03bc00e8031009e02ac2da8205003628c4337811b034617b40e0874700fd006e05580310c36026c01780ef0202017c08180eb0035017e02780310c36154c00e851f00ee1fdc355805f05a2292a03bc51f0156041c73c402f815600c4046804f0b6a026c102801d01d601f43f08055008201fc0e3401d805e00742a38030803b007404640578a860232017c01d005e02340148096805b034403c40298a86040c03b83dc803b00b40148115003a00ee02b8102805300740818545006100760168041003a14ec1d0805b175e034403c8029013600cc02880b500f900a62638028805b00bc04b401d805e025c020851f089a06dc00e802d01422ebc02d803b01b202640a08293020233dc6bf818b0272032a00ec7a50a760072017c53f011a14ec06a853d020600bc00ec123003900a60888028805f15bc0a4401d92c600740174123898e048c0d7814e82ab059c5004151940e071a09fc719139d03ee08d8a30817b014401cc2670019005e03380bd00b603ec5a480ed004a03e400b87f105a200e207dc0bd16921ed41d6403980ce03ec0818ba30fe2045c2f68039030a04fa0a7c1d1070614da00bc0fb00ce03cc00b80dc81f703b403380d103f100863068020817b0bc407683bf086202f43b4870104da053c28c80fa817b019c05e814b029e0e9c03381030202130c05b80bd01ba0efc57b815105a209520a8c4e10e161acc0558031013600cc73c414f81da053c2188a61022e17b4033802515460b4455680bd016e03d457b80ef02a2034407d41518206061408040fb88622a8c1798701077e0ca407d8768829f10c4530811700ce0efc5518aad085e0d2429286c10fb204c20a6c60900a1052e03f8030829300c42a08096821704940854017822a005a036c11700d9051604680850061050e02a849300e900a608d80d3036204ac036802915ad050603180aa827f28c408040538686014a09ec33b00a504e618b8052826b107402941338846014a098c44f094d04b6227812c825f113c097400788d2001a095c46b000d049e236800682370db4003411986d2001a08bc487000d044e242800682230f1c003410d88fa043204cc0990e85043e2548cc7094d043613e8144821717bc60a4109975e0362012c10b021211dc012410b8902013a084c47d00a9041e02d8032820b01543f1809a804b1f74003400d801a0092081c00d13d9015e006805680070034001407f801a01fa05dc00d017500ce0068032820300344f84071801a01c207fc00d035902a600680a881f3003439f40f5801a0ba2079c00d03e103be006832c81d700340d340e3801a11e206fc00d1859037600688b681b3003452640d5801a1fe2068c00d101d032e00688e88193003447140ab801a21da04dc00d12a5025e00689f2811b00344d2407d801a248a03ac00d13a1015600689e480a3003447c404f801a2702023c00d10f9010e006885a80630034460401d8aae0b9c02a400f8782001a006cbaf00620034065804711e6279c03a80aa801b00340078031008e2ebc06480cb0ba602dc00e8097011a2dec39187290dde18840218b8b0aba28c406840438c360d8c1b680070372116200ec031008e2ebc064839f0062011c5d780c9016e0074023804e803b153400785cb0062011c5d780c906520fb42ae812701962dec394862101a1003e0188047175e032419b800f001a02dc04d861b003a247447989df13761b3421287230e561bf425786ef0dc210941b9804709222f5c003849500a22bd40218125150d00760188047175e0324007800d016e026c2e9808d16f61cac37e801d0c3612bc4ef401d8062011c5d780c9001e03cc00680b70136174c0468b7b0e5218840dc89eb003a01f2007cbaf0062003a068c8b903ee27aa062c0410189032e023803110d9002e005800681430cc433d8a30812f0e7c065406d88ca001a007c00f01410096122802513e101ae07680d10789015e4a9887704fa015c589836d124601ac0198611012e28c44e889f106222ebc47c8a4d045e114a035c92312a609f42ad8113185a08a4035405792a621dc2d98007043e11dc036848d14d227cc29e8057150901b600389530066248c092869700d72ebc47c4003901e01ac036800280d7016c05b89c109020bbc044869d14a623e44f9855b011207440d181a7124604e413c822f13da163c06a80070d3e1ea2001c05b016e270400383bb0b6a203c491812504ce0e7c00180190e4a161c09782df13da27cc620853d00d603741e98157087a311206bcd571aa6115462040cb975e032a069c489000d032e018800f0193016c050c0ab11e502662a580a10131030616a83a700a502e616b8052816f03b417540b1812227fa055c245001e2524122800f015621b42dd891c815716f4122800f0bae1cb435980ab11862dfc15040ab8b7a091400785d70e461a6443689e7041a27ac33781a311ce247203ac18b00e902660bd8b2c811b13f43a240538156014c046860704d611242f385c512fd02365d7805b125a02c402985c5031a0264046897d0b6620f446d8983041a14f4590890e811b02c404681f300a5026604c861a816325fc055c4ed175e20f446d818b175e0274029408d907a023402986010612260c02d80ab041a24b2055c08d0ab2016c5d7873512fa16cc2ad853b0156243c3c981908157) (ReplayFast.packedGroup 6 0x3e007818b027d0076001801d1c0602b400a813100160a4c6a58003087e002c6a48015190212b4478401d815a0054098800b002e352c00dc293003301ec001400b800601ec00540178fa623c2005cbaf0006002c01180030036005c005806314862e0400e87b30446104400c8b3d013a0afc01a401d8006005429a806716c2290c005801b003a04cc00b87ad00060004528819d087e02fc1998d1e803b000c031895b0a4206fc11187ad146d006e001806716c2002c00a8535000a3154290844b003a2d7200bc00b00362cf44ad823d0ee6140400b401b8006002c0318a4304462df400d8a8e802f000c0058063004d002e00180670006290c5bf801f16c202e400b8b5d002a14d409a861b17da1b9438384e316fa1b8437c86df1bfe00845c080f1004a35646aa85dd0016000c0108b8101e2007c013c0150759002e09a80150d2a375400c80d3005604bc005402580062dfc00f8b610172005c5ae80150a6a04d430d8bed18b61b8437c86df1bfe00845c085c516aa05dc17f830502f21614161808f004a034c0954025826a0054005c03f0015005e00180211702007c5bf80150a6a005c5b0813301722f4421f85ff1aaa26345aa81771b760c142c283c900d21b0407e8153021d0086001801f09da0084293860517a2000c00f8b7f148600540338b5d0b7e14d409a84ed017e130c30d8b6101720ee41ea86e50e0e1b2c38684df00a6066c5bb402180062dfc00f8067033e2d8405f80b91ac2289c6ac401f80062dfc5218015003e146c2918b8100422d7400b861b0022062c2d988c5119a23dc01285ef04ea14f45af4025919a083447b40218006005429a806716c2105c225801f0a362e04521809d03160394644401f800627ec5ae80150a6a019c2258b61003b105c6b7401b840e317a00ac0930005003e42e849310c9002e0ff805b175e2d845ae8535026619c42498c470dc2049437c84b1120d001600280c71329001613580038006002c073800b000a000c00b82f1001e0104018809b00ea02ac02a8205026a08aa007c003001600dc00780f5000a088c07180ef004a02340188097010a02c45af400f800a088c071800b028a0552005c01b00aa001407c80250206005404685430006005c03a800b0b6603ac03e87331bfe2acc08b800f003a110c1f3401d803e005404681030a86006c02a8025000a03e42d980eb00fa000c00b80750e6637fc559800f05a2002c17082f300661d0406c871b0e0e03440af805e8037002c1d3801a801703ac005801d002a040c2d9800500ae0412005c00b0036182c03280028017005400d860b0006122c0028baf05261e9c00b801d001600841e181371bba31240768091173a04ec59940219506000a00dc021002b000c00b80150036050c0ff80b7001600145d780ed05ca00741498ddd1b01006e001801b002b00a41d180150ab6001400180b7091e005c0138839019e02240354029800a0162013c00b003a14b46c14015800603b417280b7002e37741d1800b000a038c296808280170054046800b004e001407581030b6600a4001801d12160412013c0150043007c00280f901e6009400180210e020362010c00501d6040c2d980df1b81007e002809a801700540058031000a040c2d980e3044602340a581508017002c00a80dd000a03bc01281030006026c04680310296021400f80210202130c1bc86d109c2073c1b185ed0e120a7c08b800f004d007e018808d010a052c002809b020616cc0608033003e071c10280aa803f000c2f68117001e06f44fb400b802a037400280ef020616cc001801f013602340188085029600b416880c100aa00cc3f187b10bda1aac005865901c20432016c0050136040c0108101016602aa013c65d110204aa010c085146219bc1b181a3038a012200fc015000a03bc04d808d012e00c410482a10d561a140a5828e802b007c00e80150062001404d84f1012d005600f800501de000c05b80250206005c0108031002a040409c824d0085005608185450b66000c00b8a3107460d8c08d8143002a0ef403a40218e0a008400280ef004a040c2d9869b0061008600180b7002e17b407d8070803f001401d401d800a042200dc48f002e003c08d80f70236003c036400595ee000e00d804f0b6a02ac0018031004a007c002401b8156013c2da8005000600c4103801b00b6007401080a50a2a023413380c5143a015413f80948043008402880ab0072006a00ec02100a202ac0018031000a040c00e81a102010076001814b009e16d405580050062081c012801d01d601f413b84cd023a000c0a581030aba009400e8c3901523782010c69d0035007e075807300f9003605684a8800702ac00d869d003600340da81030006013c04680a908fe013c00d801d04ce03ac013807c801b02f400d40038006006a002c097005a02ac00d805b022a1a74002823d1092040c11680eb003e02ec006802100c1003600e8101001a0324065804701fe0132010c51903d5007e00d805b087a045434e80051cce0184192801f01fa0082016c2670037006c04b804f013609f400e80eb04b61aac5d780d91cc602aa00dc07d175e00bc00d802d04b2007406c802501f2042c028402f805e013a016c555005900be2da801b005e186c0758555003a2ebc0a6809a80bf3454080402f8c16044c3d3401b805e))) (q (q (ReplayFast.packedGroup 4 0x2c0078c27019a30fc6a38d4b08aa049c00385a506d5003e009801d002213b4005801f001e35245fb83f51a95003e001800d032a00040f38ad517ea005414c83351c3a051c0ad82c9024e035c0078d6d1ae6359c6458353072e012c0e6400f801e005a00fcc051aea0fd46b8401180062fd400684ed032a00040058015156e033470a80108027000c27680130896000c00685eb0ad9004e009800d09da0654000800b002a385455b834d1a99004e00a8013003a272400f8021069a35ca010c4ad069a35ba00fc34d1919007622580028027000c00684ed032a000400a87c51392112c000805d095a32142778c8e8023000402e87c507ea2fea006c01b0006019c00880ad0146002c00a801f0026352421f800d076a000c0058005153a018c0cc83331a8a04f46a182ff02ee027c1bd8129000d004e0018005015a105400e811f00260e1a00fc003001600546408011015a029c004844b037e35240108bd10222007c2ff81210ffe03a4095875702321912010c011015a002c00a800d1a9612b44e483f507e62fdc6a28c2701b62b54093401f800601bc56d819e803b028c00a83b480230044056801b001600540988d4b003e00740968c81004230fa008c01f00210086001800b002a003c21f8d49095a021a00fc003014600540df80f10769) (ReplayFast.packedGroup 3 0x4078805b002a1a8c1da80c300162ca468d803d197100160068195000207f4005800500b6001c6a68297008a21c2003c00d001613b40ca8001000e07f40088333001e2ada008c00703fa003427681950002002c0088ab716de3534009855f0a4d004e5fe80028023000c2768bfd0ad9003e00584ed0b063532003c003000e380c149800309da001c00789fb001a0654000800b069a2ada007c003087600342b64007800613b4006801d0bd615b400e8013001a13b40ca8001001600540088ad5000e38542548d4f1a92351c70e81471902079c1cb8d43009635341a98a9c800f000c2768013003a004456a8bf5001a)) (q (ReplayFast.packedGroup 1 0x19c00c844b0c362ed4007808b05760202007c86110ea20c413e8867015e37e2004c00300120002002c003037e0006006817d000a07f4003800d0006) (ReplayFast.packedGroup 0 0x1826b0e4e006c0018001000e00340058015142a285c00281950012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22940 : (runProg 6 (evenMask 217) (s22940,get4 s22940 0) p22940).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 30] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6537 := (m.poolC false [27, 33] [57] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h52 h63 h64 h76 h80 h82 h84 h90 h93 h94 h103 h104 h117 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u78 := (R u14 Z652 14)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s22940 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4706 u63 63) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1183,Z6059,Z1183,Z1183⟩,⟨Z2222,(R Z7254 u28 28),Z2222,Z2222⟩,(R u126 Z3207 126)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5222 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1553,Z6810,Z1553,Z1553⟩,⟨(R u62 (R u14 Z2367 14) 62),(R (R Z7444 u28 28) u80 80),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,Z3524⟩,⟨⟨Z545,(R Z5515 u93 93),Z545,Z545⟩,⟨Z1760,(R Z6939 u80 80),Z1760,Z1760⟩,⟨Z2651,Z7615,Z2651,Z2651⟩,Z3775⟩,⟨⟨(R u65 Z854 65),Z5705,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 Z1954 104),Z7104,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u104 Z2914 104),Z7779,(R u104 Z2914 104),(R u104 Z2914 104)⟩,(R (R Z4368 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1229 u84 84),Z6713,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2250,(R (R Z7297 u28 28) u80 80),Z2250,Z2250⟩,Z3335⟩,⟨⟨(R u71 Z320 71),Z5266,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z6841 u28 28),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2440,(R Z7483 u80 80),Z2440,Z2440⟩,Z3608⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R (R Z5585 u63 63) u93 93) u127 127),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1788,Z6983,Z1788,Z1788⟩,⟨Z2706,(R Z7691 u28 28),Z2706,Z2706⟩,Z3858⟩,⟨⟨(R (R Z992 u28 28) u52 52),Z5750,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u104 Z2068 104),(R Z7143 u52 52),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u57 Z2948 57),(R Z7832 u52 52),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4494⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5142 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),Z6741,(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨(R u76 Z2281 76),(R Z7354 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3385⟩,⟨⟨(R u71 Z363 71),(R (R Z5312 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u65 Z1692 65),(R Z6867 u52 52),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2507,(R (R (R Z7529 u28 28) u52 52) u82 82),Z2507,Z2507⟩,Z3645⟩,⟨⟨(R u14 Z676 14),Z5633,(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R (R Z1839 u40 40) u52 52),Z7016,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u62 Z2787 62),(R Z7728 u52 52),(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3881⟩,⟨⟨Z1098,(R (R Z5788 u63 63) u127 127),Z1098,Z1098⟩,⟨(R u121 Z2115 121),(R Z7172 u52 52),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z3033 57),Z4564⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5173 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u90 Z1424 90),Z6773,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2334,(R (R Z7402 u80 80) u82 82),Z2334,Z2334⟩,Z3469⟩,⟨⟨Z440,Z5468,Z440,Z440⟩,⟨Z1740,Z6909,Z1740,Z1740⟩,⟨Z2585,Z7584,Z2585,Z2585⟩,Z3708⟩,⟨⟨(R u71 Z749 71),Z5670,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1868,Z7064,Z1868,Z1868⟩,⟨Z2832,(R (R Z7752 u28 28) u52 52),Z2832,Z2832⟩,Z4196⟩,⟨⟨(R u7 Z1143 7),(R (R Z5846 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2173,Z7216,Z2173,Z2173⟩,Z3117,Z4628⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4728 u63 63) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1197,(R Z6367 u82 82),Z1197,Z1197⟩,⟨Z2236,Z7265,Z2236,Z2236⟩,(R u126 Z3303 126)⟩,⟨⟨Z292,(R (R (R Z5234 u63 63) u93 93) u127 127),Z292,Z292⟩,⟨Z1558,(R Z6816 u52 52),Z1558,Z1558⟩,⟨(R u126 Z2382 126),(R (R Z7449 u28 28) u80 80),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3534⟩,⟨⟨(R u76 Z580 76),(R Z5526 u93 93),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1764,(R Z6950 u82 82),Z1764,Z1764⟩,⟨Z2662,Z7627,Z2662,Z2662⟩,Z3782⟩,⟨⟨(R Z885 u26 26),Z5711,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u104 Z1963 104),Z7114,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u104 Z2921 104),(R Z7792 u52 52),(R u104 Z2921 104),(R u104 Z2921 104)⟩,Z4432⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5109 u84 84) u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1233 u84 84),Z6718,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2259,(R Z7303 u80 80),Z2259,Z2259⟩,Z3351⟩,⟨⟨(R u71 Z327 71),(R (R Z5276 u63 63) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1650,(R (R Z6846 u28 28) u52 52),Z1650,Z1650⟩,⟨(R (R Z2452 u103 103) u127 127),(R Z7497 u82 82),(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,Z3614⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z5593,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1799,(R Z6992 u28 28),Z1799,Z1799⟩,⟨(R Z2716 u84 84),Z7699,(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3862⟩,⟨⟨(R Z1047 u53 53),Z5755,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u104 Z2075 104),(R Z7150 u52 52),(R u104 Z2075 104),(R u104 Z2075 104)⟩,(R u121 Z2961 121),Z4516⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5148 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1355,(R Z6746 u52 52),Z1355,Z1355⟩,⟨(R u76 Z2287 76),Z7363,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3422⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z5438,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u65 Z1700 65),Z6878,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2541 121),(R Z7540 u82 82),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3654⟩,⟨⟨(R u7 Z707 7),(R (R Z5642 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1847,Z7031,Z1847,Z1847⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z7737 u28 28),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩,Z3967⟩,⟨⟨Z1105,(R (R Z5801 u63 63) u127 127),Z1105,Z1105⟩,⟨(R u121 Z2123 121),Z7182,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z3048 121),(R (R Z4586 u63 63) u127 127)⟩⟩,⟨⟨⟨Z164,(R Z5180 u84 84),Z164,Z164⟩,⟨(R u90 Z1433 90),(R Z6782 u80 80),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2345 u125 125),(R (R Z7413 u28 28) u80 80),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3489⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z5479,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨Z1746,(R Z6918 u82 82),Z1746,Z1746⟩,⟨(R (R Z2611 u82 82) u122 122),(R Z7590 u28 28),(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩,Z3716⟩,⟨⟨(R u14 Z774 14),Z5678,(R u14 Z774 14),(R u14 Z774 14)⟩,⟨Z1902,(R (R Z7072 u28 28) u80 80),Z1902,Z1902⟩,⟨(R u117 Z2855 117),(R (R Z7757 u28 28) u52 52),(R u117 Z2855 117),(R u117 Z2855 117)⟩,Z4320⟩,⟨⟨(R u7 Z1149 7),Z5860,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2185 u122 122),Z7223,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R Z3121 u122 122),(R (R Z4648 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5059 u84 84) u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1205,Z6517,Z1205,Z1205⟩,⟨Z2240,Z7272,Z2240,Z2240⟩,(R Z3315 u127 127)⟩,⟨⟨(R Z297 u78 78),Z5242,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1600 u93 93),Z6831,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2401,(R Z7454 u80 80),Z2401,Z2401⟩,Z3572⟩,⟨⟨(R u76 Z587 76),(R (R (R Z5541 u63 63) u93 93) u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1768,Z6962,Z1768,Z1768⟩,⟨Z2693,(R Z7646 u28 28),Z2693,Z2693⟩,Z3824⟩,⟨⟨(R Z964 u84 84),Z5718,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1975,(R Z7126 u52 52),Z1975,Z1975⟩,⟨Z2926,Z7812,Z2926,Z2926⟩,Z4462⟩⟩,⟨⟨⟨Z35,(R Z5122 u84 84),Z35,Z35⟩,⟨(R u121 (R u90 Z1265 90) 121),Z6725,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2270,Z7323,Z2270,Z2270⟩,Z3357⟩,⟨⟨Z334,Z5296,Z334,Z334⟩,⟨(R (R Z1658 u80 80) u94 94),Z6856,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R Z2477 u64 64),(R Z7513 u82 82),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3618⟩,⟨⟨(R Z651 u93 93),Z5606,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1815,(R (R Z6999 u28 28) u52 52),Z1815,Z1815⟩,⟨(R (R u117 Z2766 117) u125 125),Z7708,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,Z3868⟩,⟨⟨(R Z1070 u93 93),(R (R Z5767 u63 63) u127 127),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u104 (R Z2079 u103 103) 104),(R Z7156 u52 52),(R u104 (R Z2079 u103 103) 104),(R u104 (R Z2079 u103 103) 104)⟩,(R u62 (R u57 Z2966 57) 62),Z4530⟩⟩,⟨⟨⟨Z88,(R Z5155 u84 84),Z88,Z88⟩,⟨(R Z1363 u28 28),(R Z6754 u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2306,Z7377,Z2306,Z2306⟩,Z3428⟩,⟨⟨(R u1 Z398 1),Z5446,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1712,Z6888,Z1712,Z1712⟩,⟨(R u121 Z2548 121),(R (R Z7555 u52 52) u82 82),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3663⟩,⟨⟨(R u7 Z716 7),(R (R Z5651 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1852,Z7046,Z1852,Z1852⟩,⟨(R u126 Z2809 126),(R Z7741 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4154 u84 84)⟩,⟨⟨(R (R Z1127 u82 82) u94 94),(R (R Z5816 u63 63) u127 127),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2136,(R Z7195 u80 80),Z2136,Z2136⟩,(R Z3069 u127 127),Z4594⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z5186 u63 63) u84 84) u127 127),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1470,(R Z6787 u80 80),Z1470,Z1470⟩,⟨(R u62 Z2351 62),(R Z7419 u80 80),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3501⟩,⟨⟨Z493,(R (R Z5493 u63 63) u127 127),Z493,Z493⟩,⟨Z1752,Z6925,Z1752,Z1752⟩,⟨(R Z2634 u52 52),(R (R Z7595 u28 28) u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3739⟩,⟨⟨(R u1 Z817 1),Z5685,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1919 u103 103),(R Z7079 u80 80),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R (R (R Z2899 u40 40) u52 52) u64 64),(R Z7765 u28 28),(R (R (R Z2899 u40 40) u52 52) u64 64),(R (R (R Z2899 u40 40) u52 52) u64 64)⟩,Z4343⟩,⟨⟨(R u71 Z1165 71),(R (R Z5868 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2189,Z7242,Z2189,Z2189⟩,(R u62 Z3181 62),(R (R Z4670 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5071 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1217,(R Z6537 u28 28),Z1217,Z1217⟩,⟨Z2244,Z7287,Z2244,Z2244⟩,Z3324⟩,⟨⟨(R u7 Z314 7),Z5258,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1604 u127 127),Z6836,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2412,(R Z7468 u80 80),Z2412,Z2412⟩,Z3591⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R (R (R Z5565 u63 63) u93 93) u127 127),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1776,Z6968,Z1776,Z1776⟩,⟨Z2698,(R Z7676 u52 52),Z2698,Z2698⟩,Z3830⟩,⟨⟨Z971,(R (R Z5737 u63 63) u127 127),Z971,Z971⟩,⟨(R u7 Z1995 7),(R Z7133 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2942 57),(R Z7821 u52 52),(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z4470⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5128 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u121 Z1277 121),Z6732,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u76 Z2275 76),Z7337,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3375⟩,⟨⟨(R u7 Z339 7),(R (R Z5302 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u1 Z1672 1),(R Z6861 u52 52),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u104 Z2488 104),(R (R Z7522 u28 28) u82 82),(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z3633⟩,⟨⟨(R u14 Z656 14),Z5623,(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1820,(R Z7007 u52 52),Z1820,Z1820⟩,⟨(R (R u117 Z2771 117) u125 125),Z7714,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3876⟩,⟨⟨Z1080,Z5777,Z1080,Z1080⟩,⟨(R u57 Z2086 57),(R Z7161 u52 52),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3020 57),(R (R Z4552 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5162 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1379,Z6761,Z1379,Z1379⟩,⟨Z2316,(R Z7386 u52 52),Z2316,Z2316⟩,Z3452⟩,⟨⟨(R u65 Z427 65),Z5452,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1729,Z6894,Z1729,Z1729⟩,⟨Z2566,Z7572,Z2566,Z2566⟩,Z3672⟩,⟨⟨(R u71 Z742 71),Z5663,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1860,Z7055,Z1860,Z1860⟩,⟨(R u126 Z2816 126),(R (R Z7746 u28 28) u52 52),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4182 u84 84)⟩,⟨⟨(R u7 Z1135 7),(R (R Z5836 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2161,(R Z7204 u82 82),Z2161,Z2161⟩,(R (R Z3094 u28 28) u64 64),(R (R Z4618 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5208 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u62 (R u14 Z1510 14) 62),(R Z6799 u82 82),(R u62 (R u14 Z1510 14) 62),(R u62 (R u14 Z1510 14) 62)⟩,⟨(R u62 Z2360 62),(R Z7436 u80 80),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3517⟩,⟨⟨Z519,(R (R Z5508 u63 63) u127 127),Z519,Z519⟩,⟨Z1756,(R Z6933 u80 80),Z1756,Z1756⟩,⟨Z2644,Z7608,Z2644,Z2644⟩,Z3759⟩,⟨⟨(R u1 Z830 1),(R (R Z5692 u63 63) u127 127),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1949,(R Z7097 u28 28),Z1949,Z1949⟩,⟨Z2909,Z7770,Z2909,Z2909⟩,Z4362⟩,⟨⟨(R u71 Z1172 71),(R Z6047 u82 82),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2207,(R Z7249 u28 28),Z2207,Z2207⟩,(R u62 Z3193 62),Z4688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4708 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1187,Z6067,Z1187,Z1187⟩,⟨Z2223,(R (R Z7255 u28 28) u52 52),Z2223,Z2223⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨Z247,(R Z5225 u93 93),Z247,Z247⟩,⟨Z1554,Z6811,Z1554,Z1554⟩,⟨(R u62 (R u14 Z2368 14) 62),(R (R Z7445 u28 28) u80 80),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,Z3525⟩,⟨⟨(R u76 Z574 76),(R Z5518 u93 93),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1761,(R Z6940 u80 80),Z1761,Z1761⟩,⟨Z2656,(R Z7616 u52 52),Z2656,Z2656⟩,Z3776⟩,⟨⟨(R u65 Z856 65),(R (R Z5706 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1957,(R Z7105 u52 52),Z1957,Z1957⟩,⟨(R u104 Z2916 104),(R Z7780 u52 52),(R u104 Z2916 104),(R u104 Z2916 104)⟩,(R Z4386 u93 93)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5104 u84 84) u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1230 u84 84),Z6714,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2253,(R Z7298 u80 80),Z2253,Z2253⟩,Z3337⟩,⟨⟨(R u71 Z321 71),(R (R Z5267 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z6842 u28 28),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R (R Z2448 u103 103) u127 127),(R (R Z7484 u52 52) u80 80),(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,Z3609⟩,⟨⟨Z599,(R (R (R Z5586 u63 63) u93 93) u127 127),Z599,Z599⟩,⟨Z1791,Z6984,Z1791,Z1791⟩,⟨Z2709,(R Z7693 u28 28),Z2709,Z2709⟩,Z3859⟩,⟨⟨Z1023,(R (R Z5751 u63 63) u127 127),Z1023,Z1023⟩,⟨(R u104 Z2070 104),Z7145,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u121 Z2955 121),(R Z7838 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4510 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5145 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),Z6742,(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨(R u76 Z2283 76),(R Z7356 u28 28),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3386⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z5419 u93 93),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u65 Z1694 65),Z6871,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2509 57),(R (R Z7530 u28 28) u82 82),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3647⟩,⟨⟨(R u14 Z677 14),Z5636,(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R Z1842 u52 52),Z7018,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u62 Z2789 62),(R Z7733 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R Z3903 u84 84)⟩,⟨⟨Z1100,(R (R Z5795 u63 63) u127 127),Z1100,Z1100⟩,⟨(R u121 Z2117 121),(R Z7178 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z3034 57),Z4566⟩⟩,⟨⟨⟨Z141,(R Z5176 u84 84),Z141,Z141⟩,⟨Z1427,(R Z6777 u52 52),Z1427,Z1427⟩,⟨Z2336,(R (R Z7404 u80 80) u82 82),Z2336,Z2336⟩,Z3470⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z5471,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1741,Z6911,Z1741,Z1741⟩,⟨(R Z2586 u52 52),Z7585,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3710⟩,⟨⟨(R u71 Z751 71),(R (R Z5671 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1871,Z7065,Z1871,Z1871⟩,⟨(R Z2848 u53 53),(R Z7753 u28 28),(R Z2848 u53 53),(R Z2848 u53 53)⟩,Z4218⟩,⟨⟨(R u7 Z1145 7),(R (R Z5851 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2177,(R Z7217 u28 28),Z2177,Z2177⟩,(R Z3118 u122 122),Z4642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4730 u63 63) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1199,Z6407,Z1199,Z1199⟩,⟨Z2237,Z7266,Z2237,Z2237⟩,(R u126 Z3304 126)⟩,⟨⟨(R Z294 u78 78),Z5235,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1574,Z6822,Z1574,Z1574⟩,⟨(R u126 Z2386 126),(R (R Z7450 u28 28) u80 80),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3545⟩,⟨⟨(R u76 Z581 76),(R Z5529 u93 93),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1765,(R Z6951 u82 82),Z1765,Z1765⟩,⟨Z2663,(R Z7628 u52 52),Z2663,Z2663⟩,Z3783⟩,⟨⟨Z926,Z5714,Z926,Z926⟩,⟨(R u104 Z1965 104),Z7120,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2922,Z7797,Z2922,Z2922⟩,Z4434⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5110 u84 84) u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1234 u84 84),Z6720,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R Z2264 u12 12),(R Z7311 u82 82),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3352⟩,⟨⟨(R u71 Z328 71),Z5279,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z6847 u28 28),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2454,(R Z7503 u82 82),Z2454,Z2454⟩,Z3615⟩,⟨⟨(R Z647 u78 78),Z5596,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1805,(R Z6993 u28 28),Z1805,Z1805⟩,⟨(R Z2717 u84 84),Z7701,(R Z2717 u84 84),(R Z2717 u84 84)⟩,Z3863⟩,⟨⟨(R Z1049 u53 53),Z5759,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u104 Z2076 104),Z7151,(R u104 Z2076 104),(R u104 Z2076 104)⟩,(R u121 Z2962 121),Z4518⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5150 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1358,Z6747,Z1358,Z1358⟩,⟨(R u76 Z2288 76),Z7364,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3424⟩,⟨⟨(R u1 Z389 1),Z5441,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1701 65),(R Z6879 u52 52),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2542 121),(R Z7542 u82 82),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3656⟩,⟨⟨(R u7 Z710 7),Z5645,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u104 Z1849 104),(R Z7032 u52 52),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7738 u28 28),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,(R Z4132 u84 84)⟩,⟨⟨Z1118,Z5805,Z1118,Z1118⟩,⟨(R u121 Z2126 121),(R Z7189 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z3058 121),(R (R Z4587 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z5181 u84 84),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R (R Z6783 u28 28) u80 80),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R Z2346 u125 125),(R Z7415 u80 80),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3491⟩,⟨⟨(R u76 Z481 76),(R (R Z5480 u63 63) u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1749,Z6919,Z1749,Z1749⟩,⟨(R (R Z2612 u82 82) u122 122),(R Z7591 u28 28),(R (R Z2612 u82 82) u122 122),(R (R Z2612 u82 82) u122 122)⟩,Z3729⟩,⟨⟨(R Z783 u12 12),(R (R Z5679 u63 63) u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u117 Z1903 117),(R Z7073 u80 80),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2864 117),(R Z7758 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩,Z4332⟩,⟨⟨(R u71 Z1158 71),(R (R Z5861 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2186 u122 122),Z7232,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R Z3123 u122 122),Z4652⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5060 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1207,Z6519,Z1207,Z1207⟩,⟨Z2241,Z7274,Z2241,Z2241⟩,Z3317⟩,⟨⟨(R Z298 u78 78),Z5245,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R Z1601 u93 93) u127 127),Z6832,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2402,(R Z7455 u80 80),Z2402,Z2402⟩,Z3575⟩,⟨⟨(R u76 Z588 76),(R (R (R Z5550 u63 63) u93 93) u127 127),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1770,Z6963,Z1770,Z1770⟩,⟨Z2694,(R Z7648 u28 28),Z2694,Z2694⟩,Z3827⟩,⟨⟨(R Z967 u84 84),Z5719,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1990 7),(R Z7129 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2938 57),(R Z7813 u52 52),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z4466 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5125 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z6728,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2271,Z7326,Z2271,Z2271⟩,Z3359⟩,⟨⟨(R u7 Z335 7),(R (R Z5297 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1659,Z6857,Z1659,Z1659⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z7514 u82 82),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3619⟩,⟨⟨(R u14 Z653 14),(R (R Z5607 u63 63) u127 127),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R Z1816 u103 103),Z7002,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R (R u117 Z2767 117) u125 125),Z7709,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,Z3873⟩,⟨⟨Z1076,Z5768,Z1076,Z1076⟩,⟨(R u104 (R Z2080 u103 103) 104),Z7157,(R u104 (R Z2080 u103 103) 104),(R u104 (R Z2080 u103 103) 104)⟩,(R u62 (R u57 Z2970 57) 62),Z4532⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1364 u28 28),Z6757,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2308,Z7379,Z2308,Z2308⟩,Z3430⟩,⟨⟨(R u65 Z415 65),Z5447,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1723,(R Z6891 u28 28),Z1723,Z1723⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7561 u82 82),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3665⟩,⟨⟨(R u7 Z719 7),(R (R Z5652 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1854,Z7047,Z1854,Z1854⟩,⟨(R u126 Z2812 126),(R Z7742 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4162 u84 84)⟩,⟨⟨(R (R Z1128 u82 82) u94 94),(R (R Z5822 u63 63) u127 127),(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨Z2151,(R Z7196 u80 80),Z2151,Z2151⟩,Z3071,Z4602⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5190 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1472,(R Z6789 u80 80),Z1472,Z1472⟩,⟨(R u62 Z2354 62),(R Z7420 u80 80),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3503⟩,⟨⟨(R Z514 u12 12),(R (R Z5498 u63 63) u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1753,Z6926,Z1753,Z1753⟩,⟨(R Z2635 u52 52),(R Z7596 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3741⟩,⟨⟨(R u1 Z819 1),(R (R Z5686 u63 63) u127 127),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1924,(R (R Z7080 u52 52) u80 80),Z1924,Z1924⟩,⟨(R (R Z2900 u52 52) u64 64),(R (R Z7766 u28 28) u52 52),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩,Z4344⟩,⟨⟨(R u71 Z1167 71),(R (R Z5872 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2194,Z7244,Z2194,Z2194⟩,(R u62 Z3182 62),(R (R Z4671 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1223,(R Z6539 u28 28),Z1223,Z1223⟩,⟨Z2245,(R Z7288 u52 52),Z2245,Z2245⟩,Z3325⟩,⟨⟨(R u7 Z317 7),Z5259,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z6837 u52 52),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2426 u63 63),(R Z7470 u80 80),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3593⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R (R Z5571 u63 63) u93 93) u127 127),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1777,(R Z6969 u52 52),Z1777,Z1777⟩,⟨Z2700,(R Z7688 u28 28),Z2700,Z2700⟩,Z3833⟩,⟨⟨Z973,Z5740,Z973,Z973⟩,⟨(R u7 Z1996 7),(R (R Z7135 u28 28) u52 52),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2943 57),Z7827,(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z4478⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5132 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u90 Z1317 90),(R Z6733 u80 80),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2276,Z7344,Z2276,Z2276⟩,Z3380⟩,⟨⟨(R u7 Z340 7),(R (R Z5306 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u1 Z1674 1),Z6863,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u104 Z2491 104),(R (R Z7524 u28 28) u82 82),(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3635⟩,⟨⟨(R u14 Z657 14),(R (R Z5624 u63 63) u127 127),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1822,Z7009,Z1822,Z1822⟩,⟨Z2772,Z7715,Z2772,Z2772⟩,Z3877⟩,⟨⟨Z1082,(R (R Z5778 u63 63) u127 127),Z1082,Z1082⟩,⟨(R u57 Z2089 57),Z7167,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z3021 57),Z4554⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5163 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1391,(R Z6762 u52 52),Z1391,Z1391⟩,⟨Z2318,Z7387,Z2318,Z2318⟩,Z3454⟩,⟨⟨(R u65 Z428 65),(R (R Z5453 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1734,Z6895,Z1734,Z1734⟩,⟨(R Z2581 u52 52),(R Z7578 u28 28),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3677⟩,⟨⟨(R u71 Z745 71),Z5664,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u104 Z1861 104),(R Z7058 u28 28),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u126 Z2818 126),(R Z7747 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R (R Z4186 u63 63) u84 84) u127 127)⟩,⟨⟨(R u7 Z1137 7),(R (R Z5837 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2162,(R Z7208 u82 82),Z2162,Z2162⟩,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z4619 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5209,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u62 Z1515 62),(R Z6800 u82 82),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u62 Z2362 62),(R Z7437 u80 80),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3519⟩,⟨⟨(R u76 Z523 76),(R Z5509 u93 93),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1757,(R Z6935 u80 80),Z1757,Z1757⟩,⟨Z2645,(R Z7610 u52 52),Z2645,Z2645⟩,Z3760⟩,⟨⟨(R u65 Z849 65),Z5696,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 Z1951 104),Z7099,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u104 Z2910 104),Z7773,(R u104 Z2910 104),(R u104 Z2910 104)⟩,(R (R Z4365 u63 63) u127 127)⟩,⟨⟨(R u71 Z1174 71),Z6049,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2210,(R Z7250 u28 28),Z2210,Z2210⟩,(R (R u62 Z3194 62) u64 64),(R (R Z4691 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4726 u63 63) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1193,(R Z6299 u80 80),Z1193,Z1193⟩,⟨Z2224,(R Z7256 u28 28),Z2224,Z2224⟩,(R u126 Z3301 126)⟩,⟨⟨(R u14 Z267 14),(R Z5229 u93 93),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1555,Z6812,Z1555,Z1555⟩,⟨(R u126 Z2377 126),(R (R Z7446 u28 28) u80 80),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3528⟩,⟨⟨(R u76 Z575 76),(R Z5519 u93 93),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1762,(R Z6946 u82 82),Z1762,Z1762⟩,⟨Z2660,Z7620,Z2660,Z2660⟩,Z3778⟩,⟨⟨(R Z859 u82 82),(R (R Z5707 u63 63) u127 127),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R u104 Z1961 104),Z7106,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2917,Z7783,Z2917,Z2917⟩,(R (R (R Z4419 u63 63) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5105 u84 84) u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1231 u84 84),Z6715,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2254,(R Z7300 u80 80),Z2254,Z2254⟩,Z3339⟩,⟨⟨(R u71 Z324 71),Z5271,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z6844 u28 28),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R Z2449 u103 103),(R (R Z7491 u28 28) u82 82),(R Z2449 u103 103),(R Z2449 u103 103)⟩,Z3610⟩,⟨⟨(R u14 Z609 14),Z5587,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1793,Z6986,Z1793,Z1793⟩,⟨(R Z2714 u84 84),(R Z7694 u28 28),(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3860⟩,⟨⟨Z1044,(R (R Z5752 u63 63) u127 127),Z1044,Z1044⟩,⟨(R u104 Z2072 104),Z7146,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u121 Z2956 121),(R Z7849 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4512 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5146 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1341,Z6744,Z1341,Z1341⟩,⟨(R u76 Z2284 76),(R Z7358 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3388⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5430 u63 63) u93 93) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u65 Z1695 65),(R Z6872 u52 52),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2535 121),(R Z7531 u82 82),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3649⟩,⟨⟨(R u14 Z678 14),(R (R Z5637 u63 63) u127 127),(R u14 Z678 14),(R u14 Z678 14)⟩,⟨(R (R Z1843 u40 40) u52 52),(R Z7020 u52 52),(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R u62 Z2790 62),(R Z7734 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3939⟩,⟨⟨Z1101,Z5796,Z1101,Z1101⟩,⟨(R u121 Z2119 121),Z7180,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z3046 121),Z4570⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z5177 u63 63) u84 84) u127 127),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u76 Z1430 76),(R (R Z6779 u80 80) u82 82),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2342 u125 125),(R (R Z7405 u80 80) u82 82),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3471⟩,⟨⟨(R u76 Z470 76),(R (R Z5472 u63 63) u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1743,Z6913,Z1743,Z1743⟩,⟨(R Z2607 u122 122),(R Z7588 u28 28),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3712⟩,⟨⟨(R u14 Z761 14),Z5673,(R u14 Z761 14),(R u14 Z761 14)⟩,⟨Z1893,(R (R Z7068 u80 80) u82 82),Z1893,Z1893⟩,⟨(R (R Z2849 u53 53) u63 63),(R Z7755 u28 28),(R (R Z2849 u53 53) u63 63),(R (R Z2849 u53 53) u63 63)⟩,(R (R Z4251 u63 63) u127 127)⟩,⟨⟨(R u7 Z1146 7),(R (R Z5852 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2180,Z7220,Z2180,Z2180⟩,(R Z3119 u122 122),(R (R Z4646 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4731 u63 63) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1200,Z6425,Z1200,Z1200⟩,⟨Z2238,Z7268,Z2238,Z2238⟩,(R u126 Z3305 126)⟩,⟨⟨(R Z295 u78 78),Z5237,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1577 u63 63),Z6823,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u126 Z2388 126),(R (R (R Z7451 u28 28) u52 52) u80 80),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3546⟩,⟨⟨(R u76 Z582 76),(R Z5530 u93 93),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1766,(R Z6953 u82 82),Z1766,Z1766⟩,⟨Z2664,Z7634,Z2664,Z2664⟩,Z3789⟩,⟨⟨Z938,Z5715,Z938,Z938⟩,⟨(R u104 Z1966 104),Z7121,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u104 Z2923 104),Z7800,(R u104 Z2923 104),(R u104 Z2923 104)⟩,Z4440⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5113 u84 84) u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1235,(R Z6721 u28 28),Z1235,Z1235⟩,⟨(R Z2267 u12 12),(R Z7314 u82 82),(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3353⟩,⟨⟨(R u71 Z330 71),(R (R Z5284 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1655 u80 80) u94 94),Z6850,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2461,(R Z7506 u82 82),Z2461,Z2461⟩,Z3616⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R Z5597 u63 63) u127 127),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R Z1813 u103 103),(R Z6994 u28 28),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2718 u84 84),Z7705,(R Z2718 u84 84),(R Z2718 u84 84)⟩,Z3864⟩,⟨⟨(R u117 Z1053 117),(R (R Z5760 u63 63) u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u104 (R Z2077 u103 103) 104),Z7152,(R u104 (R Z2077 u103 103) 104),(R u104 (R Z2077 u103 103) 104)⟩,(R u121 Z2963 121),Z4524⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5151 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1360,(R Z6749 u80 80),Z1360,Z1360⟩,⟨Z2289,(R Z7368 u52 52),Z2289,Z2289⟩,Z3425⟩,⟨⟨(R u1 Z392 1),(R (R Z5442 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1703 65),(R Z6881 u52 52),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7546 u82 82),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3658⟩,⟨⟨(R u7 Z713 7),(R (R Z5646 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u104 Z1850 104),(R Z7034 u52 52),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R (R Z7739 u28 28) u52 52),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,(R Z4146 u84 84)⟩,⟨⟨(R (R Z1124 u82 82) u94 94),(R (R Z5806 u63 63) u127 127),(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨(R u121 Z2128 121),(R (R Z7192 u28 28) u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z3059 121),(R (R Z4588 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R (R Z5182 u63 63) u84 84) u127 127),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1461,(R Z6784 u80 80),Z1461,Z1461⟩,⟨(R Z2347 u125 125),(R Z7416 u80 80),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3498⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R (R Z5487 u63 63) u127 127),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1750,(R Z6922 u28 28),Z1750,Z1750⟩,⟨Z2613,(R Z7593 u28 28),Z2613,Z2613⟩,Z3733⟩,⟨⟨Z811,Z5681,Z811,Z811⟩,⟨(R u117 Z1905 117),(R Z7075 u80 80),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R Z2876 u103 103) u127 127),(R Z7763 u28 28),(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩,Z4334⟩,⟨⟨(R u71 Z1161 71),(R (R Z5862 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2187 u122 122),(R Z7238 u28 28),(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u62 (R u57 Z3130 57) 62),Z4654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5062 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1210,(R Z6533 u28 28),Z1210,Z1210⟩,⟨Z2242,Z7275,Z2242,Z2242⟩,Z3319⟩,⟨⟨(R u7 Z302 7),(R (R Z5246 u63 63) u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1602 u93 93) u127 127),Z6833,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2403,(R Z7465 u80 80),Z2403,Z2403⟩,Z3579⟩,⟨⟨(R u76 Z592 76),(R (R (R Z5558 u63 63) u93 93) u127 127),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1771,Z6964,Z1771,Z1771⟩,⟨Z2695,Z7654,Z2695,Z2695⟩,Z3828⟩,⟨⟨(R Z968 u84 84),Z5726,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1992 7),(R Z7130 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2939 57),(R Z7815 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4467 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z6729 u52 52),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u76 Z2272 76),(R Z7330 u52 52),(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3372⟩,⟨⟨(R u7 Z336 7),Z5300,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u1 Z1663 1),Z6859,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u104 Z2482 104),(R Z7516 u82 82),(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3620⟩,⟨⟨(R u14 Z654 14),Z5615,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R Z1817 u103 103),Z7003,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7710 u52 52),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,Z3874⟩,⟨⟨Z1077,Z5772,Z1077,Z1077⟩,⟨(R u104 (R Z2081 u103 103) 104),Z7159,(R u104 (R Z2081 u103 103) 104),(R u104 (R Z2081 u103 103) 104)⟩,(R u62 (R u57 Z2971 57) 62),Z4534⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5158 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1365 u28 28),Z6758,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2310,Z7384,Z2310,Z2310⟩,Z3446⟩,⟨⟨(R u65 Z418 65),Z5448,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1724,Z6892,Z1724,Z1724⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7568 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3668⟩,⟨⟨(R u7 Z722 7),Z5656,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u104 Z1856 104),(R Z7051 u52 52),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u126 Z2813 126),(R Z7744 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4166 u84 84)⟩,⟨⟨Z1129,(R (R Z5827 u63 63) u127 127),Z1129,Z1129⟩,⟨Z2157,(R Z7198 u80 80),Z2157,Z2157⟩,(R (R Z3092 u52 52) u64 64),Z4610⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5191 u63 63) u84 84) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u62 Z1504 62),(R (R Z6791 u52 52) u80 80),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u62 Z2356 62),(R (R Z7421 u52 52) u80 80),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3505⟩,⟨⟨(R Z515 u12 12),(R (R Z5502 u63 63) u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1754,Z6928,Z1754,Z1754⟩,⟨(R Z2637 u52 52),Z7599,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3754⟩,⟨⟨(R u1 Z821 1),Z5687,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1931,(R Z7089 u82 82),Z1931,Z1931⟩,⟨(R (R (R Z2903 u40 40) u52 52) u64 64),(R Z7767 u28 28),(R (R (R Z2903 u40 40) u52 52) u64 64),(R (R (R Z2903 u40 40) u52 52) u64 64)⟩,Z4348⟩,⟨⟨(R u71 Z1169 71),Z5955,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2196,(R Z7246 u52 52),Z2196,Z2196⟩,(R u62 Z3191 62),(R (R Z4672 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5089 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1224,(R (R Z6563 u28 28) u52 52),Z1224,Z1224⟩,⟨Z2247,(R (R Z7293 u80 80) u82 82),Z2247,Z2247⟩,Z3326⟩,⟨⟨(R u71 Z318 71),Z5262,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1606,(R Z6839 u28 28),Z1606,Z1606⟩,⟨Z2428,(R (R Z7472 u52 52) u80 80),Z2428,Z2428⟩,Z3595⟩,⟨⟨(R u76 Z596 76),(R (R (R Z5576 u63 63) u93 93) u127 127),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1779,Z6976,Z1779,Z1779⟩,⟨Z2703,(R Z7689 u28 28),Z2703,Z2703⟩,Z3835⟩,⟨⟨Z976,Z5741,Z976,Z976⟩,⟨(R u7 Z1997 7),Z7138,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2945 57),(R Z7828 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4486⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),Z6735,(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨(R u76 Z2277 76),Z7347,(R u76 Z2277 76),(R u76 Z2277 76)⟩,Z3382⟩,⟨⟨(R u7 Z342 7),Z5310,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u1 Z1675 1),Z6865,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u104 Z2497 104),(R (R Z7525 u28 28) u82 82),(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3642⟩,⟨⟨(R u14 Z663 14),Z5625,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1827,Z7010,Z1827,Z1827⟩,⟨(R u62 Z2783 62),(R Z7716 u52 52),(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3878⟩,⟨⟨Z1086,(R (R Z5782 u63 63) u127 127),Z1086,Z1086⟩,⟨(R u57 Z2095 57),(R Z7168 u52 52),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3022 57),Z4560⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5164 u63 63) u84 84) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u90 Z1421 90),(R Z6764 u80 80),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2320,(R (R Z7398 u80 80) u82 82),Z2320,Z2320⟩,Z3456⟩,⟨⟨(R u65 Z430 65),Z5459,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1735,Z6898,Z1735,Z1735⟩,⟨(R Z2582 u52 52),Z7581,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3679⟩,⟨⟨(R u71 Z746 71),Z5665,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u104 Z1862 104),Z7059,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2825,(R Z7750 u28 28),Z2825,Z2825⟩,(R (R (R Z4187 u63 63) u84 84) u127 127)⟩,⟨⟨(R u7 Z1139 7),Z5841,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2164,(R Z7209 u82 82),Z2164,Z2164⟩,Z3114,(R (R Z4620 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5220,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u62 (R u14 Z1516 14) 62),(R Z6802 u82 82),(R u62 (R u14 Z1516 14) 62),(R u62 (R u14 Z1516 14) 62)⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z7438 u80 80),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,Z3521⟩,⟨⟨(R u76 Z526 76),(R Z5510 u93 93),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1758,(R (R Z6936 u28 28) u80 80),Z1758,Z1758⟩,⟨Z2646,Z7612,Z2646,Z2646⟩,Z3762⟩,⟨⟨(R u65 Z851 65),(R (R Z5697 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u104 Z1952 104),Z7100,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z2911,Z7776,Z2911,Z2911⟩,(R (R Z4366 u63 63) u127 127)⟩,⟨⟨(R u71 Z1175 71),Z6051,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2217,(R Z7251 u28 28),Z2217,Z2217⟩,(R u126 Z3201 126),(R (R Z4692 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4727 u63 63) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1195,(R Z6359 u82 82),Z1195,Z1195⟩,⟨Z2233,Z7259,Z2233,Z2233⟩,(R u126 Z3302 126)⟩,⟨⟨Z270,(R Z5233 u93 93),Z270,Z270⟩,⟨Z1556,Z6814,Z1556,Z1556⟩,⟨(R u126 Z2380 126),(R (R Z7447 u28 28) u80 80),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3531⟩,⟨⟨(R u76 Z576 76),(R (R (R Z5520 u63 63) u93 93) u127 127),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1763,(R Z6948 u82 82),Z1763,Z1763⟩,⟨Z2661,(R Z7621 u52 52),Z2661,Z2661⟩,Z3780⟩,⟨⟨Z877,Z5710,Z877,Z877⟩,⟨(R u104 Z1962 104),Z7112,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u104 Z2920 104),(R Z7785 u52 52),(R u104 Z2920 104),(R u104 Z2920 104)⟩,(R (R (R Z4420 u63 63) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5106 u84 84) u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1232,(R Z6716 u80 80),Z1232,Z1232⟩,⟨Z2256,(R Z7301 u80 80),Z2256,Z2256⟩,Z3341⟩,⟨⟨(R u71 Z325 71),Z5274,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1637,(R Z6845 u28 28),Z1637,Z1637⟩,⟨(R (R Z2451 u103 103) u127 127),(R Z7495 u82 82),(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,Z3613⟩,⟨⟨Z625,Z5592,Z625,Z625⟩,⟨Z1794,Z6989,Z1794,Z1794⟩,⟨(R Z2715 u84 84),(R (R Z7695 u28 28) u52 52),(R Z2715 u84 84),(R Z2715 u84 84)⟩,Z3861⟩,⟨⟨(R Z1046 u53 53),Z5754,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u104 Z2073 104),Z7149,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u121 Z2957 121),(R Z7851 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4514⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1353,Z6745,Z1353,Z1353⟩,⟨(R u76 Z2286 76),(R Z7359 u28 28),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3390⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z5431,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u65 Z1698 65),Z6873,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7533 u82 82),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3651⟩,⟨⟨Z705,Z5641,Z705,Z705⟩,⟨(R u104 Z1845 104),(R Z7025 u52 52),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u62 Z2792 62),(R Z7735 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3947⟩,⟨⟨Z1102,Z5800,Z1102,Z1102⟩,⟨(R u121 Z2121 121),Z7181,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z3047 121),Z4582⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5178 u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z6780 u80 80),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R Z2344 u125 125),(R Z7412 u80 80),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3472⟩,⟨⟨(R u90 Z476 90),Z5474,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1744,(R Z6915 u52 52),Z1744,Z1744⟩,⟨(R (R Z2608 u82 82) u122 122),(R Z7589 u28 28),(R (R Z2608 u82 82) u122 122),(R (R Z2608 u82 82) u122 122)⟩,Z3713⟩,⟨⟨(R u14 Z772 14),Z5674,(R u14 Z772 14),(R u14 Z772 14)⟩,⟨(R Z1894 u53 53),(R Z7069 u80 80),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2852 117),(R Z7756 u28 28),(R u117 Z2852 117),(R u117 Z2852 117)⟩,(R (R Z4252 u63 63) u127 127)⟩,⟨⟨(R u7 Z1148 7),(R (R Z5856 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2183 u122 122),Z7221,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R Z3120 u122 122),(R (R Z4647 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4732 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1203,Z6427,Z1203,Z1203⟩,⟨Z2239,(R Z7270 u52 52),Z2239,Z2239⟩,(R u126 Z3306 126)⟩,⟨⟨Z296,Z5239,Z296,Z296⟩,⟨(R Z1579 u63 63),(R Z6829 u28 28),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u126 Z2391 126),(R (R Z7452 u28 28) u80 80),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3550⟩,⟨⟨(R u76 Z586 76),(R (R (R Z5531 u63 63) u93 93) u127 127),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1767,(R Z6961 u28 28),Z1767,Z1767⟩,⟨Z2665,Z7637,Z2665,Z2665⟩,Z3823⟩,⟨⟨Z940,(R (R Z5716 u63 63) u127 127),Z940,Z940⟩,⟨Z1968,Z7122,Z1968,Z1968⟩,⟨(R u104 Z2924 104),(R Z7801 u52 52),(R u104 Z2924 104),(R u104 Z2924 104)⟩,Z4444⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R (R Z5114 u63 63) u84 84) u93 93) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u57 Z1248 57),Z6724,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2269,(R Z7322 u28 28),Z2269,Z2269⟩,Z3355⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R (R Z5291 u63 63) u127 127),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z6854 u52 52),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R (R Z2475 u40 40) u64 64),(R (R Z7512 u28 28) u82 82),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3617⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z5598,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R Z1814 u103 103),(R Z6995 u28 28),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2761 117),Z7706,(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3866⟩,⟨⟨(R u117 Z1056 117),Z5761,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u104 (R Z2078 u103 103) 104),Z7155,(R u104 (R Z2078 u103 103) 104),(R u104 (R Z2078 u103 103) 104)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4528⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5154 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1361,Z6753,Z1361,Z1361⟩,⟨Z2295,(R Z7375 u52 52),Z2295,Z2295⟩,Z3427⟩,⟨⟨(R u1 Z396 1),Z5445,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u65 Z1704 65),(R Z6887 u82 82),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2547 121),(R Z7548 u82 82),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3661⟩,⟨⟨(R u7 Z714 7),Z5650,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u104 Z1851 104),Z7045,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7740 u28 28),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,(R Z4150 u84 84)⟩,⟨⟨(R Z1126 u94 94),(R (R Z5810 u63 63) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2131,(R Z7194 u80 80),Z2131,Z2131⟩,(R u121 Z3060 121),Z4590⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z5184 u84 84),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1469,(R Z6786 u80 80),Z1469,Z1469⟩,⟨Z2348,(R Z7417 u80 80),Z2348,Z2348⟩,Z3500⟩,⟨⟨(R u90 Z486 90),Z5489,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1751,Z6923,Z1751,Z1751⟩,⟨Z2632,(R Z7594 u28 28),Z2632,Z2632⟩,Z3735⟩,⟨⟨(R u1 Z814 1),Z5684,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1914 117),(R Z7076 u80 80),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2878,(R (R Z7764 u28 28) u52 52),Z2878,Z2878⟩,Z4340⟩,⟨⟨(R u71 Z1163 71),(R (R Z5867 u63 63) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2188 u122 122),Z7241,(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R u62 (R u57 Z3131 57) 62),Z4666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5070 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1212,(R Z6535 u28 28),Z1212,Z1212⟩,⟨Z2243,(R Z7276 u52 52),Z2243,Z2243⟩,Z3321⟩,⟨⟨(R u7 Z305 7),(R (R Z5257 u63 63) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1603 u93 93) u127 127),Z6835,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2405,(R (R Z7466 u52 52) u80 80),Z2405,Z2405⟩,Z3589⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z5564 u93 93),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1773,Z6965,Z1773,Z1773⟩,⟨Z2697,Z7667,Z2697,Z2697⟩,Z3829⟩,⟨⟨Z969,(R (R Z5731 u63 63) u127 127),Z969,Z969⟩,⟨(R u7 Z1993 7),(R Z7131 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2940 57),Z7819,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4468 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5127 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u121 Z1276 121),Z6731,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2274,(R Z7333 u28 28),Z2274,Z2274⟩,Z3373⟩,⟨⟨(R u7 Z337 7),Z5301,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u1 Z1666 1),Z6860,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u104 Z2485 104),(R Z7518 u82 82),(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3632⟩,⟨⟨(R u14 Z655 14),(R (R Z5616 u63 63) u127 127),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨Z1818,Z7006,Z1818,Z1818⟩,⟨(R (R u117 Z2770 117) u125 125),Z7712,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,Z3875⟩,⟨⟨Z1079,(R (R Z5773 u63 63) u127 127),Z1079,Z1079⟩,⟨Z2083,Z7160,Z2083,Z2083⟩,Z3018,Z4546⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5159 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1373,Z6760,Z1373,Z1373⟩,⟨Z2313,Z7385,Z2313,Z2313⟩,Z3451⟩,⟨⟨(R u65 Z424 65),Z5451,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1726,Z6893,Z1726,Z1726⟩,⟨Z2560,Z7569,Z2560,Z2560⟩,Z3670⟩,⟨⟨(R u7 Z723 7),(R (R Z5662 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u104 Z1857 104),(R Z7054 u82 82),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u126 Z2815 126),(R Z7745 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4178 u84 84)⟩,⟨⟨(R u7 Z1132 7),(R (R Z5831 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2159,(R (R Z7200 u52 52) u80 80),Z2159,Z2159⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),Z4614⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u62 Z1509 62),(R (R Z6796 u28 28) u82 82),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z7428 u80 80),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,Z3515⟩,⟨⟨(R Z518 u12 12),(R (R Z5507 u63 63) u127 127),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1755,(R (R Z6932 u80 80) u82 82),Z1755,Z1755⟩,⟨Z2642,Z7601,Z2642,Z2642⟩,Z3756⟩,⟨⟨(R u1 Z823 1),Z5691,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1934,(R Z7092 u82 82),Z1934,Z1934⟩,⟨(R (R (R Z2904 u40 40) u52 52) u64 64),(R (R Z7768 u28 28) u52 52),(R (R (R Z2904 u40 40) u52 52) u64 64),(R (R (R Z2904 u40 40) u52 52) u64 64)⟩,Z4352⟩,⟨⟨(R u71 Z1171 71),(R Z6043 u80 80),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2198,(R Z7248 u28 28),Z2198,Z2198⟩,(R u62 Z3192 62),Z4674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5100 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1228,(R Z6595 u52 52),Z1228,Z1228⟩,⟨Z2248,(R Z7294 u80 80),Z2248,Z2248⟩,Z3333⟩,⟨⟨(R u71 Z319 71),Z5265,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1614,(R Z6840 u28 28),Z1614,Z1614⟩,⟨Z2434,(R (R Z7477 u52 52) u80 80),Z2434,Z2434⟩,Z3596⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R (R (R Z5580 u63 63) u93 93) u127 127),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1787,Z6978,Z1787,Z1787⟩,⟨Z2704,(R Z7690 u28 28),Z2704,Z2704⟩,Z3854⟩,⟨⟨Z982,(R (R Z5742 u63 63) u127 127),Z982,Z982⟩,⟨(R u104 Z2067 104),Z7139,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u57 Z2947 57),(R Z7830 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4490⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5138 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z6737,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u76 Z2278 76),(R Z7353 u28 28),(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3384⟩,⟨⟨(R u71 Z361 71),(R (R Z5311 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u65 Z1689 65),Z6866,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2503 u80 80),(R (R Z7528 u28 28) u82 82),(R Z2503 u80 80),(R Z2503 u80 80)⟩,Z3644⟩,⟨⟨(R u14 Z675 14),(R (R Z5631 u63 63) u127 127),(R u14 Z675 14),(R u14 Z675 14)⟩,⟨Z1833,(R Z7014 u52 52),Z1833,Z1833⟩,⟨(R u62 Z2786 62),Z7727,(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3879⟩,⟨⟨Z1088,(R (R Z5787 u63 63) u127 127),Z1088,Z1088⟩,⟨(R u121 Z2112 121),(R Z7170 u52 52),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z3032 57),Z4562⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z5171 u63 63) u84 84) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z6769 u28 28),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2330,(R (R Z7400 u80 80) u82 82),Z2330,Z2330⟩,Z3458⟩,⟨⟨(R u65 Z431 65),(R (R Z5463 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1739,(R Z6899 u52 52),Z1739,Z1739⟩,⟨(R Z2584 u52 52),Z7582,(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3707⟩,⟨⟨(R u71 Z748 71),Z5666,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u104 Z1863 104),Z7062,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2831,(R Z7751 u28 28),Z2831,Z2831⟩,(R (R (R Z4188 u63 63) u84 84) u127 127)⟩,⟨⟨(R u7 Z1141 7),(R (R Z5842 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2171,(R Z7211 u82 82),Z2171,Z2171⟩,Z3116,Z4624⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5221 u63 63) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u62 (R u14 Z1520 14) 62),(R Z6808 u28 28),(R u62 (R u14 Z1520 14) 62),(R u62 (R u14 Z1520 14) 62)⟩,⟨(R u62 Z2365 62),(R Z7440 u80 80),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3522⟩,⟨⟨(R u76 Z529 76),(R Z5511 u93 93),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1759,(R Z6937 u80 80),Z1759,Z1759⟩,⟨Z2647,Z7614,Z2647,Z2647⟩,Z3763⟩,⟨⟨(R u65 Z853 65),(R (R Z5701 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u104 Z1953 104),Z7101,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u104 Z2912 104),Z7778,(R u104 Z2912 104),(R u104 Z2912 104)⟩,(R (R Z4367 u63 63) u127 127)⟩,⟨⟨Z1182,Z6057,Z1182,Z1182⟩,⟨Z2220,(R Z7253 u28 28),Z2220,Z2220⟩,(R u126 Z3202 126),Z4702⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22940 ok22940)
