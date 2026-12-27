import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s32577 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3441023) (lf 118759067811888) (lf 90117)) (node (lf 1315106069256880132) (lf 9150422815860589019164) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 57729259970569) (lf 1080992560946430016) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407411962027) (lf 7453178237092054122508) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1138699) (lf 109963243479112) (lf 1138699) (lf 1138699)) (node (lf 97318390292645) (lf 8412616112101741101100) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731147) (lf 8855491117547673960538) (lf 7449731147) (lf 7449731147)) (node (lf 958549) (lf 7674584206371291693076) (lf 958549) (lf 958549))) (node (node (lf 14026940553) (lf 131950724382784) (lf 14026940553) (lf 14026940553)) (node (lf 101716973625493) (lf 1117004869854494796) (lf 101716973625493) (lf 101716973625493)) (node (lf 118761551708308) (lf 7231799291609604079624) (lf 118761551708308) (lf 118761551708308)) (node (lf 3293463) (lf 118757322981398) (lf 3293463) (lf 3293463))) (node (node (lf 120409073901723) (lf 100067638165528) (lf 120409073901723) (lf 120409073901723)) (node (lf 9371806279240076607646) (lf 8265123229802647207990) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 17114587343) (lf 891813890416492552) (lf 17114587343) (lf 17114587343)) (node (lf 3244369) (lf 936856485370658884) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1335431) (lf 119855827861528) (lf 118761215950928) (lf 1335431)) (node (lf 10846928735012479320070) (lf 9150539909450900865052) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 972891882211803272) (lf 8265123239698251857992) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16175194347) (lf 7010501415318493364236) (lf 16175194347) (lf 16175194347))) (node (node (lf 81000834017446539126980612) (lf 136351522422795) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449468967) (lf 9372062976718496792620) (lf 7449468967) (lf 7449468967)) (node (lf 62127843418185) (lf 9372063014101892137072) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826438225983) (lf 855765300040679444) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14161240211) (lf 1080973870792310856) (lf 14161240211) (lf 14161240211)) (node (lf 855785096552530070) (lf 1053965470187470944) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 118761350283414) (lf 7674539163777948139528) (lf 118761350283414) (lf 118761350283414)) (node (lf 3195173) (lf 7674638252865355120666) (lf 3195173) (lf 3195173))) (node (node (lf 10537361549) (lf 1080963973643681816) (lf 10537361549) (lf 10537361549)) (node (lf 1613893) (lf 9372062982216054931510) (lf 1613893) (lf 1613893)) (node (lf 1013431976446263456) (lf 7453367386077380771848) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3375457) (lf 972874287541518372) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630618117) (lf 981870490002604060) (lf 972891881472655422) (lf 4630618117)) (node (lf 828759099600830600) (lf 819754099771097132) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 129207314800843) (lf 9372026963314640552008) (lf 129207314800843) (lf 129207314800843)) (node (lf 9372026984762365821102) (lf 909828289194442764) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 385031) (lf 1144014369366392843) (lf 385031) (lf 385031)) (node (lf 62126769446957) (lf 981886985428484154) (lf 62126769446957) (lf 62126769446957)) (node (lf 132505178579089) (lf 1071961172771455038) (lf 132505178579089) (lf 132505178579089)) (node (lf 3293443) (lf 972862191973908502) (lf 3293443) (lf 3293443))) (node (node (lf 7822230220957683957892) (lf 1053962168901124186) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819325099) (lf 8043618185729653817398) (lf 12819325099) (lf 12819325099)) (node (lf 1558297154224275530) (lf 6272631650169745866760) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178801) (lf 972891879056736282) (lf 3178801) (lf 3178801))) (node (node (lf 10671579287) (lf 1117012562409111576) (lf 10671579287) (lf 10671579287)) (node (lf 125908377215173) (lf 7822338323837052616762) (lf 125908377215173) (lf 125908377215173)) (node (lf 13134604255219359170596) (lf 8191291192222633558024) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3441003) (lf 855775195645329446) (lf 3441003) (lf 3441003)))) (node (node (node (lf 73735) (lf 981879282806915083) (lf 972891882009526342) (lf 73735)) (node (lf 102816082649251) (lf 8043600165833586163756) (lf 102816082649251) (lf 102816082649251)) (node (lf 114912724082885) (lf 9150566961834990714964) (lf 114912724082885) (lf 114912724082885)) (node (lf 974965) (lf 1071975467966119948) (lf 974965) (lf 974965))) (node (node (lf 1695903) (lf 1116994971498381370) (lf 1695903) (lf 1695903)) (node (lf 12550840499) (lf 139650057355328) (lf 12550840499) (lf 12550840499)) (node (lf 14295916739) (lf 8781280757807751200776) (lf 14295916739) (lf 14295916739)) (node (lf 3244301) (lf 855785094336987158) (lf 3244301) (lf 3244301))) (node (node (lf 153933305774088) (lf 1144037459110920203) (lf 153933305774088) (lf 153933305774088)) (node (lf 35738356244511) (lf 7822320307239519846454) (lf 35738356244511) (lf 35738356244511)) (node (lf 53332690034719) (lf 7305676339897124077576) (lf 53332690034719) (lf 53332690034719)) (node (lf 3522881) (lf 891806195445710890) (lf 3522881) (lf 3522881))) (node (node (lf 2885984291) (lf 981883685282988060) (lf 2885984291) (lf 2885984291)) (node (lf 1468216364241534982) (lf 1026930672914726976) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 15973531814) (lf 7453151215494289850380) (lf 15973531814) (lf 15973531814)) (node (lf 3449251) (lf 8781505956480817807402) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 155659) (lf 9059893259) (lf 909831590682116158) (lf 155659)) (node (lf 12148121765) (lf 1116978477548437532) (lf 12148121765) (lf 12148121765)) (node (lf 110514274869385) (lf 7822338331533634011208) (lf 110514274869385) (lf 110514274869385)) (node (lf 130857656139946) (lf 693631315408535564) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 614411) (lf 116560313245780) (lf 614411) (lf 614411)) (node (lf 11879686285) (lf 8855355984270085161004) (lf 11879686285) (lf 11879686285)) (node (lf 14027448523) (lf 9372063002007264231514) (lf 14027448523) (lf 14027448523)) (node (lf 2039929) (lf 7674611227969055965204) (lf 2039929) (lf 2039929))) (node (node (lf 1204243) (lf 139646432968715) (lf 1204243) (lf 1204243)) (node (lf 34638307581975) (lf 1026937275353432148) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967054547) (lf 972859992011096072) (lf 14967054547) (lf 14967054547)) (node (lf 3490073) (lf 855771900465889306) (lf 3490073) (lf 3490073))) (node (node (lf 8043618172539944263818) (lf 112162266251288) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 21475369008) (lf 9371927874227233570870) (lf 21475369008) (lf 21475369008)) (node (lf 193520556818512) (lf 999900281473581064) (lf 193520556818512) (lf 193520556818512)) (node (lf 3391829) (lf 118760544665670) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597579) (lf 131950455947288) (lf 122058139566174) (lf 1597579)) (node (lf 1499303) (lf 9150566931048665137180) (lf 1499303) (lf 1499303)) (node (lf 58829979623499) (lf 9150566955237920948296) (lf 58829979623499) (lf 58829979623499)) (node (lf 17114734831) (lf 828755799320117260) (lf 17114734831) (lf 17114734831))) (node (node (lf 112710479093893) (lf 139650057461886) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819243183) (lf 918834391621926966) (lf 12819243183) (lf 12819243183)) (node (lf 101553901283135817486237712) (lf 87971265945626) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1720444884026638398) (lf 7674737328758622568468) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 46730922074117) (lf 981896878281670732) (lf 46730922074117) (lf 46730922074117)) (node (lf 12416639157) (lf 1053967669210726500) (lf 12416639157) (lf 12416639157)) (node (lf 14564368585) (lf 747685508200841224) (lf 14564368585) (lf 14564368585)) (node (lf 3227943) (lf 909828290133966874) (lf 3227943) (lf 3227943))) (node (node (lf 720662262378037388) (lf 1053944574500093976) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 55530505183301) (lf 1026922976333267002) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876195) (lf 882780300735184904) (lf 1876195) (lf 1876195)) (node (lf 3514795) (lf 7231979450987862016036) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9463472261) (lf 1080949681804935196) (lf 1071961172301643838) (lf 9463472261)) (node (lf 101166882275464) (lf 954862088592457772) (lf 101166882275464) (lf 101166882275464)) (node (lf 8634058124478226456714) (lf 9371900864724097204300) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 62129856716849) (lf 972881982512414732) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1187979) (lf 900822189115768890) (lf 1187979) (lf 1187979)) (node (lf 11216124835161333678096) (lf 1080966177230815290) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 132506252353681) (lf 720652915320127496) (lf 132506252353681) (lf 132506252353681)) (node (lf 3416479) (lf 891800697216483350) (lf 3416479) (lf 3416479))) (node (node (lf 30238650343447) (lf 1117012563684425818) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015911276699) (lf 9150422830154240180278) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245066955) (lf 8191093033839028895752) (lf 122610245066955) (lf 122610245066955)) (node (lf 3424567) (lf 999917874867585050) (lf 3424567) (lf 3424567))) (node (node (lf 14966579351) (lf 1117024657037197336) (lf 14966579351) (lf 14966579351)) (node (lf 125907840311429) (lf 9150539925943575281722) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369781444) (lf 999873891047030792) (lf 15369781444) (lf 15369781444)) (node (lf 3162479) (lf 118758396723238) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1122439) (lf 1026915282369413164) (lf 118760544206918) (lf 1122439)) (node (lf 8633913991695816810634) (lf 837764092986343468) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 114362968260804) (lf 9150611997831264501844) (lf 114362968260804) (lf 114362968260804)) (node (lf 974931) (lf 765699907515662356) (lf 974931) (lf 974931))) (node (node (lf 1140957193) (lf 112155286831115) (lf 1140957193) (lf 1140957193)) (node (lf 12282388643) (lf 1008916279774150728) (lf 12282388643) (lf 12282388643)) (node (lf 1728659) (lf 7010429355525432049672) (lf 1728659) (lf 1728659)) (node (lf 3162383) (lf 118759605059606) (lf 3162383) (lf 3162383))) (node (node (lf 50031738707987) (lf 1080992562489983082) (lf 50031738707987) (lf 50031738707987)) (node (lf 69823350956063) (lf 8633977046484216512566) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101321435) (lf 765686710423339016) (lf 15101321435) (lf 15101321435)) (node (lf 3227975) (lf 891809493980594224) (lf 3227975) (lf 3227975))) (node (node (lf 12013838499) (lf 1080962877085319196) (lf 12013838499) (lf 12013838499)) (node (lf 1646791) (lf 954875276826345536) (lf 1646791) (lf 1646791)) (node (lf 66527500738633) (lf 666609717644263436) (lf 66527500738633) (lf 66527500738633)) (node (lf 3187075) (lf 118758665158698) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548899) (lf 12080701464) (lf 104465953521726) (lf 548899)) (node (lf 15369412773) (lf 8043681221830785957916) (lf 15369412773) (lf 15369412773)) (node (lf 119311039013061) (lf 8855355999663247949896) (lf 119311039013061) (lf 119311039013061)) (node (lf 1957999) (lf 855771899526365196) (lf 1957999) (lf 1957999))) (node (node (lf 1663115) (lf 123157383045216) (lf 1663115) (lf 1663115)) (node (lf 3288719403) (lf 9150566939844758159404) (lf 3288719403) (lf 3288719403)) (node (lf 13893198023) (lf 9150666047623862812768) (lf 13893198023) (lf 13893198023)) (node (lf 206716307144808) (lf 855785094202769428) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 10134659219) (lf 954873081225707592) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957911) (lf 1144030865665278036) (lf 101717107957911) (lf 101717107957911)) (node (lf 14967054487) (lf 6125012661583527231496) (lf 14967054487) (lf 14967054487)) (node (lf 3244315) (lf 936836693758705690) (lf 3244315) (lf 3244315))) (node (node (lf 15944730714125) (lf 125356405981208) (lf 15944730714125) (lf 15944730714125)) (node (lf 13356277955) (lf 8855464076158700388406) (lf 13356277955) (lf 13356277955)) (node (lf 23623114832) (lf 7305766411889671651336) (lf 23623114832) (lf 23623114832)) (node (lf 3539285) (lf 14496825448) (lf 3539285) (lf 3539285)))) (node (node (node (lf 7158066364012550996100) (lf 139647037456408) (lf 7674728344649111994430) (lf 7158066364012550996100)) (node (lf 11208532105) (lf 8855464061865049227292) (lf 11208532105) (lf 11208532105)) (node (lf 99740291233317385788735498) (lf 9150593976835685220424) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 140203907735727) (lf 8191120057635816423436) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7527046280383705464964) (lf 100064886784054) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040452267) (lf 1026920782679015478) (lf 16040452267) (lf 16040452267)) (node (lf 132505178595533) (lf 108862389526598) (lf 132505178595533) (lf 132505178595533)) (node (lf 17114579134) (lf 972888580119150612) (lf 17114579134) (lf 17114579134))) (node (node (lf 117110136283283) (lf 981901276328181844) (lf 117110136283283) (lf 117110136283283)) (node (lf 136351858475188) (lf 1080992565509881962) (lf 136351858475188) (lf 136351858475188)) (node (lf 16711885001) (lf 855771899257929736) (lf 16711885001) (lf 16711885001)) (node (lf 3162411) (lf 7674701303260138422298) (lf 3162411) (lf 3162411))) (node (node (lf 6375596059) (lf 136347495432216) (lf 6375596059) (lf 6375596059)) (node (lf 112713432342723) (lf 7822320309438543102010) (lf 112713432342723) (lf 112713432342723)) (node (lf 1925347) (lf 8191246156226359771144) (lf 1925347) (lf 1925347)) (node (lf 3424613) (lf 891802893152731172) (lf 3424613) (lf 3424613)))) (node (node (node (lf 10000375941) (lf 819749699509993516) (lf 7674755369545411149892) (lf 10000375941)) (node (lf 32438613270563) (lf 1053941280394788908) (lf 32438613270563) (lf 32438613270563)) (node (lf 44535388921925) (lf 8855464088253328293964) (lf 44535388921925) (lf 44535388921925)) (node (lf 1657386792661942320) (lf 891789699013197836) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1695889) (lf 954865384912748602) (lf 1695889) (lf 1695889)) (node (lf 11879686289) (lf 112162266251328) (lf 11879686289) (lf 11879686289)) (node (lf 8855446076609906966672) (lf 828739306377019400) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3383707) (lf 87970997403670) (lf 3383707) (lf 3383707))) (node (node (lf 10256632915856606773254) (lf 1026943867054456843) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1532077) (lf 954863182198341686) (lf 1532077) (lf 1532077)) (node (lf 122060489244874) (lf 7453232278088559411208) (lf 122060489244874) (lf 122060489244874)) (node (lf 3473723) (lf 855774099891798052) (lf 3473723) (lf 3473723))) (node (node (lf 88521290514576) (lf 9150359765465805717532) (lf 88521290514576) (lf 88521290514576)) (node (lf 8412634141899923931268) (lf 9150611983537613340730) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369535652) (lf 6051198665889813790732) (lf 15369535652) (lf 15369535652)) (node (lf 3408241) (lf 792726999885283370) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1122313) (lf 1116987274916986924) (lf 999917878088810570) (lf 1122313)) (node (lf 26941055131685) (lf 9371783753541599313964) (lf 26941055131685) (lf 26941055131685)) (node (lf 114362968211596) (lf 9372026969911710318676) (lf 114362968211596) (lf 114362968211596)) (node (lf 679987) (lf 891800697082265620) (lf 679987) (lf 679987))) (node (node (lf 5435957257) (lf 119852807749643) (lf 5435957257) (lf 5435957257)) (node (lf 6863008549520194945170) (lf 1117002670831239240) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1531287650685304900) (lf 972858892499451912) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3293455) (lf 8191210135125922136086) (lf 3293455) (lf 3293455))) (node (node (lf 85232590957989897410068490) (lf 1144042956669141003) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 140200551866527) (lf 8412634131997808754742) (lf 140200551866527) (lf 140200551866527)) (node (lf 17114603743) (lf 7305703361494888349704) (lf 17114603743) (lf 17114603743)) (node (lf 3195211) (lf 14497022112) (lf 3195211) (lf 3195211))) (node (node (lf 15235080355) (lf 819740898383806492) (lf 15235080355) (lf 15235080355)) (node (lf 44535120453701) (lf 1117009263874179136) (lf 44535120453701) (lf 44535120453701)) (node (lf 1621361844068098120) (lf 6493929530858903093260) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3416479) (lf 7453340386469849055280) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204357) (lf 9060220952) (lf 936857586492899398) (lf 1204357)) (node (lf 10846928735012479320070) (lf 9150485866255372320796) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 972891882211819716) (lf 8412670170690432434248) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 13503584177088541573166) (lf 936836692819181580) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 42333143932933) (lf 128654941184106) (lf 42333143932933) (lf 42333143932933)) (node (lf 3154468903) (lf 8855464070661142249516) (lf 3154468903) (lf 3154468903)) (node (lf 16040714439) (lf 9372026978707803340900) (lf 16040714439) (lf 16040714439)) (node (lf 16711876792) (lf 101165002719252) (lf 16711876792) (lf 16711876792))) (node (node (lf 10403111059) (lf 1008916276754251848) (lf 10403111059) (lf 10403111059)) (node (lf 105015642841255) (lf 1080983769416859738) (lf 105015642841255) (lf 105015642841255)) (node (lf 14161600663) (lf 7010456377123196321800) (lf 14161600663) (lf 14161600663)) (node (lf 3391773) (lf 6494019610548032061466) (lf 3391773) (lf 3391773))) (node (node (lf 156132597465100) (lf 139650057355288) (lf 156132597465100) (lf 156132597465100)) (node (lf 13624729795) (lf 9150639002936354357302) (lf 13624729795) (lf 13624729795)) (node (lf 123709622460577) (lf 8191210127429340741640) (lf 123709622460577) (lf 123709622460577)) (node (lf 3490139) (lf 972870989006585892) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2483101701) (lf 98966516621340) (lf 891817186803892286) (lf 2483101701)) (node (lf 12416589989) (lf 9150638988642703196188) (lf 12416589989) (lf 12416589989)) (node (lf 120410282221763) (lf 9371972920119112007752) (lf 120410282221763) (lf 120410282221763)) (node (lf 140203773485263) (lf 972874285930905612) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 647185) (lf 1080963973643681803) (lf 647185) (lf 647185)) (node (lf 1450033) (lf 1144014372990861366) (lf 1450033) (lf 1450033)) (node (lf 123709085556937) (lf 93466340950058) (lf 123709085556937) (lf 123709085556937)) (node (lf 3195139) (lf 118757188763668) (lf 3195139) (lf 3195139))) (node (node (lf 810733704834072708) (lf 1080980468130512980) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1414164371814629402) (lf 1144046258828066928) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 136904298930377) (lf 936836692550746120) (lf 136904298930377) (lf 136904298930377)) (node (lf 3326251) (lf 7674728324857902694426) (lf 3326251) (lf 3326251))) (node (node (lf 10805829787) (lf 1117004865827602456) (lf 10805829787) (lf 10805829787)) (node (lf 125908377182403) (lf 8633977048683239768122) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772442787) (lf 972888579313844232) (lf 15772442787) (lf 15772442787)) (node (lf 3309929) (lf 101166210678822) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13221666949) (lf 900814488306286603) (lf 936856481612562500) (lf 13221666949)) (node (lf 90067113590792198824411146) (lf 819749694476828716) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1495239061920104516) (lf 9150666036628746534988) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16175186096) (lf 972891878117212172) (lf 16175186096) (lf 16175186096))) (node (node (lf 1302663) (lf 1053944576715079738) (lf 1302663) (lf 1302663)) (node (lf 1080961229026328720) (lf 125356405981248) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 6107603027) (lf 7674476113383164837896) (lf 6107603027) (lf 6107603027)) (node (lf 3293449) (lf 7010528442413815775254) (lf 3293449) (lf 3293449))) (node (node (lf 819742003734659206) (lf 1080987063388209163) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1417373) (lf 1080963973643763766) (lf 1417373) (lf 1417373)) (node (lf 999919527894007962) (lf 6494019600652427411464) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3375425) (lf 891803996422455334) (lf 3375425) (lf 3375425))) (node (node (lf 123156108132496) (lf 98966516006940) (lf 123156108132496) (lf 123156108132496)) (node (lf 12027628456416746422278) (lf 9372062984415078187066) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 16040648871) (lf 828743704692031500) (lf 16040648871) (lf 16040648871)) (node (lf 3252619) (lf 7305766430581369323562) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9731907717) (lf 102266661453835) (lf 999913473465630800) (lf 9731907717)) (node (lf 1351106279510458404) (lf 7527172396562072010796) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6376005711) (lf 9371954915616207143002) (lf 6376005711) (lf 6376005711)) (node (lf 1728691) (lf 999887088139354132) (lf 1728691) (lf 1728691))) (node (node (lf 11879456909) (lf 125353654517824) (lf 11879456909) (lf 11879456909)) (node (lf 12148170901) (lf 1008918478797406284) (lf 12148170901) (lf 12148170901)) (node (lf 119311307530437) (lf 720658412878348296) (lf 119311307530437) (lf 119311307530437)) (node (lf 3162391) (lf 972886381230080022) (lf 3162391) (lf 3162391))) (node (node (lf 120407060603027) (lf 98966515712024) (lf 120407060603027) (lf 120407060603027)) (node (lf 1144019321196298414) (lf 8412670160794827784246) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 14967070927) (lf 8191147077034557440008) (lf 14967070927) (lf 14967070927)) (node (lf 3342667) (lf 936853186835775550) (lf 3342667) (lf 3342667))) (node (node (lf 1351717) (lf 9150404801462079504412) (lf 1351717) (lf 1351717)) (node (lf 44535120453641) (lf 1117015860944044096) (lf 44535120453641) (lf 44535120453641)) (node (lf 1630363545429098538) (lf 6125012663782550487052) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3539325) (lf 972886382974910512) (lf 3539325) (lf 3539325)))))) (node (node (node (node (node (lf 155653) (lf 3473791) (lf 1071975470382039088) (lf 155653)) (node (lf 12148056227) (lf 9371783744745506291740) (lf 12148056227) (lf 12148056227)) (node (lf 57729796874249) (lf 1117021358502264896) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407411765419) (lf 7674539165976971395084) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 106507) (lf 109963242962955) (lf 106507) (lf 106507)) (node (lf 11611234469) (lf 8855337969871575646252) (lf 11611234469) (lf 11611234469)) (node (lf 6375989319) (lf 9150639022727563657306) (lf 6375989319) (lf 6375989319)) (node (lf 8523817079) (lf 6494001592850987663380) (lf 8523817079) (lf 8523817079))) (node (node (lf 11879587985) (lf 136348502523968) (lf 11879587985) (lf 11879587985)) (node (lf 12148056213) (lf 1144026467618766924) (lf 12148056213) (lf 12148056213)) (node (lf 972894631594852500) (lf 7305586267904576503816) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3326231) (lf 1071975468637208598) (lf 3326231) (lf 3326231))) (node (node (lf 120409073868947) (lf 102266661453848) (lf 120409073868947) (lf 120409073868947)) (node (lf 175926223028272) (lf 8412697182392592056374) (lf 175926223028272) (lf 175926223028272)) (node (lf 17114587295) (lf 909828288926007304) (lf 17114587295) (lf 17114587295)) (node (lf 3293521) (lf 118760410447940) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1597575) (lf 123154362794008) (lf 114361558171728) (lf 1597575)) (node (lf 1368227) (lf 8412697168098940895260) (lf 1368227) (lf 1368227)) (node (lf 1663051) (lf 8412697192288196706376) (lf 1663051) (lf 1663051)) (node (lf 140203907735787) (lf 7453223273088327909388) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 81000834017453136398098442) (lf 136351522578552) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 7449600047) (lf 837769598329110582) (lf 7449600047) (lf 7449600047)) (node (lf 62128917192781) (lf 666609718516678668) (lf 62128917192781) (lf 62128917192781)) (node (lf 1720444884563640414) (lf 7453367392674450538516) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 7748434236364146507923) (lf 1117002667811340360) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 828762948696850582) (lf 1080987067951743072) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 122060287819926) (lf 972862191034384392) (lf 122060287819926) (lf 122060287819926)) (node (lf 3227941) (lf 972874286870429722) (lf 3227941) (lf 3227941))) (node (node (lf 10805813397) (lf 1116992771199516696) (lf 10805813397) (lf 10805813397)) (node (lf 42336097181763) (lf 900822184887844922) (lf 42336097181763) (lf 42336097181763)) (node (lf 123709555343520) (lf 7674728314962298044424) (lf 123709555343520) (lf 123709555343520)) (node (lf 3408225) (lf 792723701350400036) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2483200005) (lf 1026906486276390940) (lf 8191291221909447508030) (lf 2483200005)) (node (lf 101166882275492) (lf 98967589748780) (lf 101166882275492) (lf 101166882275492)) (node (lf 129207314768067) (lf 9372062992111659581512) (lf 129207314768067) (lf 129207314768067)) (node (lf 1974385) (lf 101164465848332) (lf 1974385) (lf 1974385))) (node (node (lf 647199) (lf 1144014370239397942) (lf 647199) (lf 647199)) (node (lf 62126769446929) (lf 1008908583192756282) (lf 62126769446929) (lf 62126769446929)) (node (lf 132506252353737) (lf 5460866824533992112136) (lf 132506252353737) (lf 132506252353737)) (node (lf 3318163) (lf 8191048005539336503318) (lf 3318163) (lf 3318163))) (node (node (lf 954862087519248516) (lf 1080983766396960858) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12819325083) (lf 8264979114614571089974) (lf 12819325083) (lf 12819325083)) (node (lf 1558297154224275482) (lf 6493992579054663139336) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244337) (lf 8191291202118238208026) (lf 3244337) (lf 3244337))) (node (node (lf 12819095707) (lf 1080989262411497496) (lf 12819095707) (lf 12819095707)) (node (lf 117111478853765) (lf 8855355991966666555450) (lf 117111478853765) (lf 117111478853765)) (node (lf 13134604253569890156580) (lf 936823496263729160) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3457387) (lf 7674737338654227218470) (lf 3457387) (lf 3457387)))) (node (node (node (lf 188423) (lf 981879286095626284) (lf 8191291226307494019142) (lf 188423)) (node (lf 129205167022243) (lf 8855256905078282829868) (lf 129205167022243) (lf 129205167022243)) (node (lf 114912724082829) (lf 9371927890719907987540) (lf 114912724082829) (lf 114912724082829)) (node (lf 958563) (lf 972859992816402452) (lf 958563) (lf 958563))) (node (node (lf 1695919) (lf 1144016568389681163) (lf 1695919) (lf 1695919)) (node (lf 12148170915) (lf 918844287226576968) (lf 12148170915) (lf 12148170915)) (node (lf 14295916691) (lf 5682263782215928414216) (lf 14295916691) (lf 14295916691)) (node (lf 3260685) (lf 891813891356016662) (lf 3260685) (lf 3260685))) (node (node (lf 1269787) (lf 1080989264223535204) (lf 1269787) (lf 1269787)) (node (lf 69823350956091) (lf 8043681236124437119030) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825498701855) (lf 7453250292487068925960) (lf 69825498701855) (lf 69825498701855)) (node (lf 3547567) (lf 909820593955225642) (lf 3547567) (lf 3547567))) (node (node (lf 2886000675) (lf 1008905283047260188) (lf 2886000675) (lf 2886000675)) (node (lf 13490512067) (lf 1080973869248479296) (lf 13490512067) (lf 13490512067)) (node (lf 130857051930790) (lf 7674512144379207122956) (lf 130857051930790) (lf 130857051930790)) (node (lf 3473785) (lf 7674737340853250474026) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 286731) (lf 136348770959367) (lf 936853188446388286) (lf 286731)) (node (lf 11611185285) (lf 1144000075715313692) (lf 11611185285) (lf 11611185285)) (node (lf 119311039013063) (lf 8043699260418551283784) (lf 119311039013063) (lf 119311039013063)) (node (lf 130857655943338) (lf 8781343810401557757964) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1155211) (lf 116560313278548) (lf 1155211) (lf 1155211)) (node (lf 11611185293) (lf 9150503889449974857772) (lf 11611185293) (lf 11611185293)) (node (lf 14027448519) (lf 8634103170363527299168) (lf 14027448519) (lf 14027448519)) (node (lf 1693419988264583272) (lf 972870987932844052) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1543675923) (lf 139647305891904) (lf 1543675923) (lf 1543675923)) (node (lf 11437512784544503578662) (lf 1053958873117704276) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14564352199) (lf 8191029983444245594120) (lf 14564352199) (lf 14564352199)) (node (lf 3522841) (lf 882793498230161434) (lf 3522841) (lf 3522841))) (node (node (lf 8043618171440365453450) (lf 116560312827928) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4765294659) (lf 8412724203990356328502) (lf 4765294659) (lf 4765294659)) (node (lf 23623114846) (lf 101164197412872) (lf 23623114846) (lf 23623114846)) (node (lf 3424597) (lf 108862389420102) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1335443) (lf 131950724382744) (lf 130854232637544) (lf 1335443)) (node (lf 12282290339) (lf 8412724189696705167388) (lf 12282290339) (lf 12282290339)) (node (lf 99739700883462732043010058) (lf 9371927884122838220872) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194319) (lf 7010528436916257636364) (lf 16175194319) (lf 16175194319))) (node (node (lf 112711552835717) (lf 837769590141796363) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040468655) (lf 954863188640956470) (lf 16040468655) (lf 16040468655)) (node (lf 101553901350691461298487312) (lf 936833392740794394) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 140203773386943) (lf 972886381095862292) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 83418980732527781374738436) (lf 1053954472319729740) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 136901614297269) (lf 1080989266974998628) (lf 136901614297269) (lf 136901614297269)) (node (lf 16711885013) (lf 765699906710355976) (lf 16711885013) (lf 16711885013)) (node (lf 3260711) (lf 118759605092378) (lf 3260711) (lf 3260711))) (node (node (lf 1302559) (lf 1080966172666970136) (lf 1302559) (lf 1302559)) (node (lf 55531042054213) (lf 1080966172667019322) (lf 55531042054213) (lf 55531042054213)) (node (lf 15772459235) (lf 7453376393276635529224) (lf 15772459235) (lf 15772459235)) (node (lf 3539297) (lf 7674701308757696561188) (lf 3539297) (lf 3539297)))) (node (node (node (lf 10000343173) (lf 1116978478823964700) (lf 7674737355146901635140) (lf 10000343173)) (node (lf 101166882259080) (lf 981883686356729900) (lf 101166882259080) (lf 101166882259080)) (node (lf 8634058123378647646346) (lf 9150566957436944203852) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 62129454063665) (lf 855760901994168332) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1187975) (lf 900822189384204346) (lf 1187975) (lf 1187975)) (node (lf 11879702701) (lf 1116994974249844794) (lf 11879702701) (lf 11879702701)) (node (lf 8855446076609906966728) (lf 6051162634893771505672) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3449251) (lf 936836693490270230) (lf 3449251) (lf 3449251))) (node (node (lf 84022336846697872777953286) (lf 1144034161180262490) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015911211163) (lf 9371783759039157452854) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245066907) (lf 8781388844198808289288) (lf 122610245066907) (lf 122610245066907)) (node (lf 3359035) (lf 118757591416858) (lf 3359035) (lf 3359035))) (node (node (lf 14966841503) (lf 1144050653250650136) (lf 14966841503) (lf 14966841503)) (node (lf 125908377182341) (lf 9371900854828492554298) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369781412) (lf 5534689831825006821388) (lf 15369781412) (lf 15369781412)) (node (lf 3285391) (lf 7010555475006696325162) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1237127) (lf 1053936880133685292) (lf 999907975907491910) (lf 1237127)) (node (lf 8633913990596238000266) (lf 7379535393577343860780) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 936861435992506508) (lf 8855491114249139077204) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 974899) (lf 101165808386068) (lf 974899) (lf 974899))) (node (node (lf 3288473613) (lf 116557292929088) (lf 3288473613) (lf 3288473613)) (node (lf 12282388627) (lf 1026930678283665480) (lf 12282388627) (lf 12282388627)) (node (lf 14698569923) (lf 7305577260705321746440) (lf 14698569923) (lf 14698569923)) (node (lf 3211535) (lf 101165136936982) (lf 3211535) (lf 3211535))) (node (node (lf 85231410240267290920763402) (lf 1080992560946429963) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823216705591) (lf 8855337975369133785142) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202833862875) (lf 8781415865796572561416) (lf 140202833862875) (lf 140202833862875)) (node (lf 3260743) (lf 104465953980478) (lf 3260743) (lf 3260743))) (node (node (lf 15235063971) (lf 1116991674104348700) (lf 15235063971) (lf 15235063971)) (node (lf 1630403) (lf 1026932871938015296) (lf 1630403) (lf 1630403)) (node (lf 66528037642313) (lf 8781316788803793485836) (lf 66528037642313) (lf 66528037642313)) (node (lf 3219847) (lf 1071975469979385898) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 77978150488493595035746308) (lf 12080734232) (lf 891820490707484740) (lf 77978150488493595035746308)) (node (lf 15369281669) (lf 8265042150715703230492) (lf 15369281669) (lf 15369281669)) (node (lf 114912455598217) (lf 9150503904843137646664) (lf 114912455598217) (lf 114912455598217)) (node (lf 69826572574827) (lf 882793497290637324) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1155085) (lf 125356406268004) (lf 1155085) (lf 1155085)) (node (lf 3288719399) (lf 8412724198492798189612) (lf 3288719399) (lf 3288719399)) (node (lf 14966972619) (lf 8855491123045232099428) (lf 14966972619) (lf 14966972619)) (node (lf 2040024) (lf 891813891221798932) (lf 2040024) (lf 2040024))) (node (node (lf 10403094675) (lf 954873077803057163) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091751) (lf 1008926175378800730) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564253847) (lf 6272586614173472079880) (lf 14564253847) (lf 14564253847)) (node (lf 3277083) (lf 118757994479642) (lf 3277083) (lf 3277083))) (node (node (lf 156132597514260) (lf 128654940913688) (lf 156132597514260) (lf 156132597514260)) (node (lf 13624713411) (lf 9150611981338590085174) (lf 13624713411) (lf 13624713411)) (node (lf 123710025179345) (lf 7453340364479616499720) (lf 123710025179345) (lf 123710025179345)) (node (lf 3359067) (lf 130856380530798) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1089541) (lf 774704907143184412) (lf 972885284402790462) (lf 1089541)) (node (lf 12416589991) (lf 9150611967044938924060) (lf 12416589991) (lf 12416589991)) (node (lf 113813212455107) (lf 8634103157169387765832) (lf 113813212455107) (lf 113813212455107)) (node (lf 17114718443) (lf 765688909446594572) (lf 17114718443) (lf 17114718443))) (node (node (lf 7527046286980976582794) (lf 900819990092513334) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12819226791) (lf 1053942380443287606) (lf 12819226791) (lf 12819226791)) (node (lf 123709085573321) (lf 792727000757698602) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203706269886) (lf 972891878654083092) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 117108525670533) (lf 1008922873824018516) (lf 117108525670533) (lf 117108525670533)) (node (lf 1531963) (lf 1117021362528911466) (lf 1531963) (lf 1531963)) (node (lf 123709622493385) (lf 882793497022201864) (lf 123709622493385) (lf 123709622493385)) (node (lf 3195179) (lf 972881983451938842) (lf 3195179) (lf 3195179))) (node (node (lf 4228112407) (lf 139646432968728) (lf 4228112407) (lf 4228112407)) (node (lf 117111478853827) (lf 8043681238323460374586) (lf 117111478853827) (lf 117111478853827)) (node (lf 1859779) (lf 891787499989942280) (lf 1859779) (lf 1859779)) (node (lf 3457381) (lf 118758262505508) (lf 3457381) (lf 3457381)))) (node (node (node (lf 11074117765) (lf 837764092583575563) (lf 909834883848290372) (lf 11074117765)) (node (lf 58827831877675) (lf 1116991675178090540) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388921869) (lf 9150611993433217990732) (lf 44535388921869) (lf 44535388921869)) (node (lf 1657386792259289136) (lf 7674755338759085572108) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 1302667) (lf 981886982677020730) (lf 1302667) (lf 1302667)) (node (lf 16174686381) (lf 116560312827968) (lf 16174686381) (lf 16174686381)) (node (lf 8855446076609906933904) (lf 7010393326728413020168) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3178761) (lf 6272631657866327261206) (lf 3178761) (lf 3178761))) (node (node (lf 10671546515) (lf 1026943869671735392) (lf 10671546515) (lf 10671546515)) (node (lf 1532061) (lf 981884780365217846) (lf 1532061) (lf 1532061)) (node (lf 122060489244826) (lf 972868788104249352) (lf 122060489244826) (lf 122060489244826)) (node (lf 3506491) (lf 891802896910827556) (lf 3506491) (lf 3506491))) (node (node (lf 1008894837821505680) (lf 9371720694350722990108) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 8412670170696942895236) (lf 9371972912422530613306) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040878279) (lf 6124985642184786214924) (lf 16040878279) (lf 16040878279)) (node (lf 3457393) (lf 118759605223466) (lf 3457393) (lf 3457393)))) (node (node (node (lf 9739988966106397196292) (lf 1144008871808172043) (lf 1071975472126869578) (lf 9739988966106397196292)) (node (lf 26941055131661) (lf 1080958476085624876) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695823) (lf 9372062998708729348180) (lf 1695823) (lf 1695823)) (node (lf 13651122103079349665842) (lf 909815095591780372) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 5436219409) (lf 119856096297024) (lf 5436219409) (lf 5436219409)) (node (lf 12416622771) (lf 1144024268595511368) (lf 12416622771) (lf 12416622771)) (node (lf 1531287650685304852) (lf 8191020976244990836744) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3326223) (lf 855766399552307222) (lf 3326223) (lf 3326223))) (node (node (lf 87421711769747) (lf 1117024658312331376) (lf 87421711769747) (lf 87421711769747)) (node (lf 140200551833775) (lf 8855355989767643299894) (lf 140200551833775) (lf 140200551833775)) (node (lf 15101321375) (lf 7453277314084833198088) (lf 15101321375) (lf 15101321375)) (node (lf 3244363) (lf 12349341800) (lf 3244363) (lf 3244363))) (node (node (lf 12013887651) (lf 7379517370382741323804) (lf 12013887651) (lf 12013887651)) (node (lf 57729259987013) (lf 1144030862041055296) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925227) (lf 7674521151578461880332) (lf 1925227) (lf 1925227)) (node (lf 3441021) (lf 855780693203468336) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1335429) (lf 109960223064088) (lf 118760544862278) (lf 1335429)) (node (lf 1324083581831888902) (lf 8265060165114212745244) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 936859236700815496) (lf 8634031099575349706824) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13503521126143666798638) (lf 118757994364940) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 42334217805837) (lf 131953475846155) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228243499) (lf 9150611975841031946284) (lf 4228243499) (lf 4228243499)) (node (lf 16040845519) (lf 9372063007504822370404) (lf 16040845519) (lf 16040845519)) (node (lf 3113076) (lf 7231979442191768993812) (lf 3113076) (lf 3113076))) (node (node (lf 12013723795) (lf 1008916277022687304) (lf 12013723795) (lf 12013723795)) (node (lf 105015642841239) (lf 1117012566435889242) (lf 105015642841239) (lf 105015642841239)) (node (lf 14966907031) (lf 7231817306008113594376) (lf 14966907031) (lf 14966907031)) (node (lf 3440925) (lf 828755800259641370) (lf 3440925) (lf 3440925))) (node (node (lf 88521223397525) (lf 837769590141796376) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161633475) (lf 9371999931821271629878) (lf 14161633475) (lf 14161633475)) (node (lf 123709958062288) (lf 855758702970912776) (lf 123709958062288) (lf 123709958062288)) (node (lf 3277151) (lf 765702103586127908) (lf 3277151) (lf 3277151)))) (node (node (node (lf 4630585349) (lf 837755301926486044) (lf 972888582937722942) (lf 4630585349)) (node (lf 11879620745) (lf 9371999917527620468764) (lf 11879620745) (lf 11879620745)) (node (lf 129206375243971) (lf 8855491107652069310536) (lf 129206375243971) (lf 129206375243971)) (node (lf 140203773485231) (lf 792710507210866700) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 253963) (lf 1080963975456096310) (lf 253963) (lf 253963)) (node (lf 35737416622125) (lf 102266661503034) (lf 35737416622125) (lf 35737416622125)) (node (lf 132505178579145) (lf 855780694075883568) (lf 132505178579145) (lf 132505178579145)) (node (lf 3227907) (lf 1071975468502990868) (lf 3227907) (lf 3227907))) (node (node (lf 954848892909928580) (lf 1117009265149542484) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1414164371814563866) (lf 1144050656874578040) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1117015867454554312) (lf 118757994332168) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3375405) (lf 882790196339834906) (lf 3375405) (lf 3375405))) (node (node (lf 10805829783) (lf 1117009263874179096) (lf 10805829783) (lf 10805829783)) (node (lf 117111747322053) (lf 8855337977568157040698) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876069) (lf 8191264170624869285896) (lf 1876069) (lf 1876069)) (node (lf 3342697) (lf 7231979452087373643814) (lf 3342697) (lf 3342697)))) (node (node (node (lf 13221798021) (lf 918828891043889196) (lf 118760409989188) (lf 13221798021)) (node (lf 90068884478223274941366282) (lf 7379517379178834346028) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1495239061920104460) (lf 9372026965513663807564) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 132507124760752) (lf 8781587004781436207116) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1433735) (lf 1080966174210916410) (lf 1433735) (lf 1433735)) (node (lf 1466419) (lf 128654940913728) (lf 1466419) (lf 1466419)) (node (lf 6107586627) (lf 972854494452875272) (lf 6107586627) (lf 6107586627)) (node (lf 3326217) (lf 7674611229068567592982) (lf 3326217) (lf 3326217))) (node (node (lf 13745439023113) (lf 1117015861950873696) (lf 13745439023113) (lf 13745439023113)) (node (lf 102266662387868) (lf 1116992771199598646) (lf 102266662387868) (lf 102266662387868)) (node (lf 1826911) (lf 828755799051681800) (lf 1826911) (lf 1826911)) (node (lf 3408193) (lf 118758397181990) (lf 3408193) (lf 3408193))) (node (node (lf 123156108116112) (lf 900818891990171676) (lf 123156108116112) (lf 123156108116112)) (node (lf 12027628456416746422278) (lf 954873077803057216) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15973761222) (lf 7010429357724455305228) (lf 15973761222) (lf 15973761222)) (node (lf 3375481) (lf 7453340383171314171946) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13490004101) (lf 102266662117434) (lf 122060287049822) (lf 13490004101)) (node (lf 1351106279510458380) (lf 7822320301741961707564) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7449747535) (lf 8855464095949909688410) (lf 7449747535) (lf 7449747535)) (node (lf 15168323762) (lf 87970863185940) (lf 15168323762) (lf 15168323762))) (node (node (lf 14026940557) (lf 128649974513675) (lf 14026940557) (lf 14026940557)) (node (lf 99517816152213) (lf 1026932877306921036) (lf 99517816152213) (lf 99517816152213)) (node (lf 117112149942421) (lf 6272568599774962565128) (lf 117112149942421) (lf 117112149942421)) (node (lf 3211543) (lf 891795196571336726) (lf 3211543) (lf 3211543))) (node (node (lf 120409073885339) (lf 1116978477548142616) (lf 120409073885339) (lf 120409073885339)) (node (lf 1144019321196298398) (lf 8855392018564662329398) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 17114587355) (lf 8781442887394336833544) (lf 17114587355) (lf 17114587355)) (node (lf 3457357) (lf 118760007794750) (lf 3457357) (lf 3457357))) (node (node (lf 55528357404707) (lf 9371765730346996776988) (lf 55528357404707) (lf 55528357404707)) (node (lf 57729259986953) (lf 1080989262411497536) (lf 57729259986953) (lf 57729259986953)) (node (lf 1630363545428901930) (lf 6272586616372495335436) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3359103) (lf 891809490222497840) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 286725) (lf 3506559) (lf 882809992917844030) (lf 286725)) (node (lf 15369281699) (lf 900805692213428252) (lf 15369281699) (lf 15369281699)) (node (lf 114912455614661) (lf 1117024657037197376) (lf 114912455614661) (lf 114912455614661)) (node (lf 129207851638955) (lf 972862191302819852) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 221195) (lf 109963243511880) (lf 221195) (lf 221195)) (node (lf 11611234445) (lf 9150485875051465343020) (lf 11611234445) (lf 11611234445)) (node (lf 7449731143) (lf 9150666044325327929434) (lf 7449731143) (lf 7449731143)) (node (lf 8121147447) (lf 972868788909555732) (lf 8121147447) (lf 8121147447))) (node (node (lf 14027071633) (lf 136348770959424) (lf 14027071633) (lf 14027071633)) (node (lf 828761849185206420) (lf 981901279079645268) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 117112082825364) (lf 7453160220494521352200) (lf 117112082825364) (lf 117112082825364)) (node (lf 3408153) (lf 765699907918315546) (lf 3408153) (lf 3408153))) (node (node (lf 6862900449933387776138) (lf 12080119832) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 21475369022) (lf 8855419040162426601526) (lf 21475369022) (lf 21475369022)) (node (lf 9371954918371161129118) (lf 936849886690279432) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3342673) (lf 107762877792324) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1204363) (lf 125353386082328) (lf 122060287705182) (lf 1204363)) (node (lf 12282355879) (lf 8634058096983858167836) (lf 12282355879) (lf 12282355879)) (node (lf 50033081294923) (lf 8634058121173113978952) (lf 50033081294923) (lf 50033081294923)) (node (lf 132507192090831) (lf 972867688861040652) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 112709673787525) (lf 139650057429118) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879702699) (lf 100067638247478) (lf 11879702699) (lf 11879702699)) (node (lf 62128917192777) (lf 87970326421516) (lf 62128917192777) (lf 62128917192777)) (node (lf 1720444884563640382) (lf 7674728321559367811092) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1220629) (lf 1117002668079775816) (lf 1220629) (lf 1220629)) (node (lf 855785096552431766) (lf 1117015864970772576) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 122059885166742) (lf 8191047997842755108872) (lf 122059885166742) (lf 122059885166742)) (node (lf 3162407) (lf 8191147086930162090010) (lf 3162407) (lf 3162407))) (node (node (lf 10805813389) (lf 1144014369366392856) (lf 10805813389) (lf 10805813389)) (node (lf 55531042021443) (lf 954865381221597242) (lf 55531042021443) (lf 55531042021443)) (node (lf 1859683) (lf 972885280778911752) (lf 1859683) (lf 1859683)) (node (lf 3440993) (lf 855785095276511268) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4630683653) (lf 1053928084040663068) (lf 936853183077679166) (lf 4630683653)) (node (lf 96768164659336) (lf 900818893063913516) (lf 96768164659336) (lf 96768164659336)) (node (lf 8043708269824413548682) (lf 8855392030659290234956) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129856913489) (lf 7231979437793722482700) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 647215) (lf 102258876825611) (lf 647215) (lf 647215)) (node (lf 11215908654132681342992) (lf 1026922981702271034) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123709085524113) (lf 5534653800828964536328) (lf 123709085524113) (lf 123709085524113)) (node (lf 3326211) (lf 101165808402454) (lf 3326211) (lf 3326211))) (node (node (lf 1237015) (lf 1080983764853276683) (lf 1237015) (lf 1237015)) (node (lf 12550824091) (lf 8412553067204515938358) (lf 12550824091) (lf 12550824091)) (node (lf 1558297154224209946) (lf 7010501413119470108680) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3309873) (lf 936833391868379162) (lf 3309873) (lf 3309873))) (node (node (lf 14966579355) (lf 1117018059967332376) (lf 14966579355) (lf 14966579355)) (node (lf 125908377247941) (lf 9150503897146556252218) (lf 125908377247941) (lf 125908377247941)) (node (lf 13134604255219358924836) (lf 999917873659625480) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3506539) (lf 972886382303821862) (lf 3506539) (lf 3506539)))) (node (node (node (lf 319495) (lf 1008900880973791243) (lf 936857581124190278) (lf 319495)) (node (lf 6862972516324592599178) (lf 9150404810258172526636) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 112713566560397) (lf 9150593983432754987092) (lf 112713566560397) (lf 112713566560397)) (node (lf 958515) (lf 720660612706942996) (lf 958515) (lf 958515))) (node (node (lf 7600842271574581133446) (lf 1144016569262653498) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12148170899) (lf 954873084245606472) (lf 12148170899) (lf 12148170899)) (node (lf 1794259) (lf 720657313366704136) (lf 1794259) (lf 1794259)) (node (lf 3293453) (lf 909828289865531414) (lf 3293453) (lf 3293453))) (node (node (lf 50031738724379) (lf 1117018061242564708) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823350956087) (lf 8265042165009354391606) (lf 69823350956087) (lf 69823350956087)) (node (lf 12913288357932668928030) (lf 972870987127537672) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3162439) (lf 118758665617450) (lf 3162439) (lf 3162439))) (node (node (lf 11208532131) (lf 1026919681556774940) (lf 11208532131) (lf 11208532131)) (node (lf 13490512067) (lf 1117002666804314176) (lf 13490512067) (lf 13490512067)) (node (lf 66528037642341) (lf 972858892767887372) (lf 66528037642341) (lf 66528037642341)) (node (lf 3506553) (lf 891806191687614506) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 548875) (lf 94567060045848) (lf 118760007991358) (lf 548875)) (node (lf 15369347237) (lf 7527172387765978988572) (lf 15369347237) (lf 15369347237)) (node (lf 114912455614601) (lf 8412634141893413404744) (lf 114912455614601) (lf 114912455614601)) (node (lf 129207784521898) (lf 765699906978791436) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1269899) (lf 119858848129114) (lf 1269899) (lf 1269899)) (node (lf 792728653582860428) (lf 9150539918246993887276) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966989007) (lf 9150639026026098540640) (lf 14966989007) (lf 14966989007)) (node (lf 1693419988264583272) (lf 7674638249566820237332) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1812111379) (lf 918844284475113544) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091763) (lf 1080980470881976404) (lf 105015777091763) (lf 105015777091763)) (node (lf 14564352151) (lf 675614717875765256) (lf 14564352151) (lf 14564352151)) (node (lf 3162395) (lf 891800697484918810) (lf 3162395) (lf 3162395))) (node (node (lf 8043618172539877081226) (lf 119858847760408) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 5033730115) (lf 8855446061760190873654) (lf 5033730115) (lf 5033730115)) (node (lf 193520556818512) (lf 1071957875511640072) (lf 193520556818512) (lf 193520556818512)) (node (lf 3473749) (lf 118760813101130) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1597587) (lf 136348502523928) (lf 7305793463174249873470) (lf 1597587)) (node (lf 11879637157) (lf 8634085118581622439964) (lf 11879637157) (lf 11879637157)) (node (lf 99740291179273090748661770) (lf 8412724213885960978504) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194287) (lf 7453250294686092181516) (lf 16175194287) (lf 16175194287))) (node (node (lf 6346382602072256233604) (lf 837769595577647158) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11745452199) (lf 981884786405228598) (lf 11745452199) (lf 11745452199)) (node (lf 101553901350691461298454544) (lf 999883787524096026) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17114710238) (lf 8191246162823429537812) (lf 17114710238) (lf 17114710238))) (node (node (lf 10182981046450943836164) (lf 1080976070084001868) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16711622839) (lf 1117018063994028132) (lf 16711622839) (lf 16711622839)) (node (lf 15101272265) (lf 792721504474628104) (lf 15101272265) (lf 15101272265)) (node (lf 3309863) (lf 101165405372442) (lf 3309863) (lf 3309863))) (node (node (lf 2080595991) (lf 1116994970222805016) (lf 2080595991) (lf 2080595991)) (node (lf 55531042086981) (lf 1116994970222854202) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789635) (lf 7674737322161552801800) (lf 15369789635) (lf 15369789635)) (node (lf 3375461) (lf 972881984123027492) (lf 3375461) (lf 3375461)))) (node (node (node (lf 11074084997) (lf 98967589584907) (lf 972886384317087812) (lf 11074084997)) (node (lf 1400875) (lf 1008905284121002028) (lf 1400875) (lf 1400875)) (node (lf 8634058124478159274122) (lf 9150593979034708475980) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1657386792662138960) (lf 7674737324360576057356) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1302673) (lf 918836587893719098) (lf 1302673) (lf 1302673)) (node (lf 132503030849709) (lf 1144016572014116922) (lf 132503030849709) (lf 132503030849709)) (node (lf 8265082710607389065360) (lf 6272523563778688778248) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3482023) (lf 118757994446870) (lf 3482023) (lf 3482023))) (node (node (lf 10256524826167014998022) (lf 1144034161448697946) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 855786745484361882) (lf 900819985864589366) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610245001371) (lf 7010510420318724866056) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391803) (lf 1071975468905644058) (lf 3391803) (lf 3391803))) (node (node (lf 123705863954589) (lf 810742501396021276) (lf 123705863954589) (lf 123705863954589)) (node (lf 8412670172896167502018) (lf 8412724206189379584058) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 125909249589412) (lf 5682263784414951669772) (lf 125909249589412) (lf 125909249589412)) (node (lf 3309935) (lf 7453277332776530870314) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1368199) (lf 1080958477629521964) (lf 972891882277961802) (lf 1368199)) (node (lf 8633913991695749628042) (lf 8412553061706957799468) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114362968260748) (lf 9150639019429028773972) (lf 114362968260748) (lf 114362968260748)) (node (lf 811091) (lf 855771900063236116) (lf 811091) (lf 811091))) (node (node (lf 5435957261) (lf 116557561364544) (lf 5435957261) (lf 5435957261)) (node (lf 12550824099) (lf 1053952276047937608) (lf 12550824099) (lf 12550824099)) (node (lf 14698569875) (lf 7453151213295266594824) (lf 14698569875) (lf 14698569875)) (node (lf 3244303) (lf 7674701301061115166742) (lf 3244303) (lf 3244303))) (node (node (lf 85232590831888008332066826) (lf 1080992562758418538) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 140200551866551) (lf 9150485880549023481910) (lf 140200551866551) (lf 140200551866551)) (node (lf 123710025195679) (lf 828759097586614280) (lf 123710025195679) (lf 123710025195679)) (node (lf 3293511) (lf 108864000491590) (lf 3293511) (lf 3293511))) (node (node (lf 11476983971) (lf 1144013271868620828) (lf 11476983971) (lf 11476983971)) (node (lf 1695943) (lf 1080976068271767616) (lf 1695943) (lf 1695943)) (node (lf 1621361844068098148) (lf 6051207673089068548108) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3375485) (lf 855785096081817648) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1106053) (lf 100064618266648) (lf 107764488405060) (lf 1106053)) (node (lf 8412526040113556504708) (lf 8412616103305648078876) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 119310502109321) (lf 8043735289215570313288) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129856929871) (lf 891800696545394700) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 24740957921293) (lf 125356406300772) (lf 24740957921293) (lf 24740957921293)) (node (lf 4228259887) (lf 8855446056262632734764) (lf 4228259887) (lf 4228259887)) (node (lf 16040714443) (lf 9150639028225121796196) (lf 16040714443) (lf 16040714443)) (node (lf 2039992) (lf 936849887495585812) (lf 2039992) (lf 2039992))) (node (node (lf 12013707411) (lf 954873081494143048) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091735) (lf 1026940573888315482) (lf 105015777091735) (lf 105015777091735)) (node (lf 14967005383) (lf 6493947543058389352456) (lf 14967005383) (lf 14967005383)) (node (lf 3293467) (lf 999887088542007322) (lf 3293467) (lf 3293467))) (node (node (lf 156132597514252) (lf 131953475846168) (lf 156132597514252) (lf 156132597514252)) (node (lf 14161584323) (lf 9371972910223507357750) (lf 14161584323) (lf 14161584323)) (node (lf 123710025179297) (lf 7674701293364533772296) (lf 123710025179297) (lf 123710025179297)) (node (lf 3391835) (lf 7010528450110397169700) (lf 3391835) (lf 3391835)))) (node (node (node (lf 872488965) (lf 98966516588572) (lf 882809987549134910) (lf 872488965)) (node (lf 11879637129) (lf 9371972895929856196636) (lf 11879637129) (lf 11879637129)) (node (lf 120410416455883) (lf 8855464086054305038408) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943823) (lf 8781415867995595816972) (lf 16040943823) (lf 16040943823))) (node (node (lf 7527046286980775231620) (lf 1026920779659116598) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040452263) (lf 1080963978207559734) (lf 16040452263) (lf 16040452263)) (node (lf 132505178595529) (lf 909820591069544490) (lf 132505178595529) (lf 132505178595529)) (node (lf 140203706269886) (lf 936830093333495828) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 117110136348821) (lf 1026937272601968724) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638576050203) (lf 1144042960293183594) (lf 34638576050203) (lf 34638576050203)) (node (lf 136904298930389) (lf 891800696276959240) (lf 136904298930389) (lf 136904298930389)) (node (lf 3244331) (lf 8191210137324945391642) (lf 3244331) (lf 3244331))) (node (node (lf 6375596055) (lf 981894675969933336) (lf 6375596055) (lf 6375596055)) (node (lf 117111747289283) (lf 8265042167208377647162) (lf 117111747289283) (lf 117111747289283)) (node (lf 1859747) (lf 8781541966586139164680) (lf 1859747) (lf 1859747)) (node (lf 3506533) (lf 855785095410728998) (lf 3506533) (lf 3506533)))) (node (node (node (lf 13221601413) (lf 837764098019508268) (lf 972891881875308612) (lf 13221601413)) (node (lf 58827831894059) (lf 1144013272942362668) (lf 58827831894059) (lf 58827831894059)) (node (lf 42336231399437) (lf 8855491109851092566092) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507191877809) (lf 909804097522712588) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1433739) (lf 1026922976333217803) (lf 1433739) (lf 1433739)) (node (lf 132503030833297) (lf 119858847760448) (lf 132503030833297) (lf 132503030833297)) (node (lf 8855446076609772716176) (lf 7305541231908302716936) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3211529) (lf 6493992586751244533782) (lf 3211529) (lf 3211529))) (node (node (lf 12282159251) (lf 1053965465221333003) (lf 12282159251) (lf 12282159251)) (node (lf 1482925) (lf 1008906378532094006) (lf 1482925) (lf 1482925)) (node (lf 122060489179290) (lf 8191102041038283653128) (lf 122060489179290) (lf 122060489179290)) (node (lf 3522875) (lf 118758262964260) (lf 3522875) (lf 3522875))) (node (node (lf 123156108132508) (lf 819754098697355292) (lf 123156108132508) (lf 123156108132508)) (node (lf 8412670172895966150788) (lf 9150639005135377612858) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040878247) (lf 6272559594774731063308) (lf 16040878247) (lf 16040878247)) (node (lf 3482023) (lf 101166479114282) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9740205138888510980100) (lf 100067638165515) (lf 118761215295568) (lf 9740205138888510980100)) (node (lf 24741897609229) (lf 1116987273641459756) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465227) (lf 8412724223781565628506) (lf 5436465227) (lf 5436465227)) (node (lf 1859795) (lf 936836693356052500) (lf 1859795) (lf 1859795))) (node (node (lf 9731940489) (lf 123151745286155) (lf 9731940489) (lf 9731940489)) (node (lf 101716973740181) (lf 954875283268862028) (lf 101716973740181) (lf 101716973740181)) (node (lf 12544308434414017740820) (lf 666607518621007880) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3195157) (lf 882787997316579350) (lf 3195157) (lf 3195157))) (node (node (lf 120407194837147) (lf 1144046255204073483) (lf 120407194837147) (lf 120407194837147)) (node (lf 140200551833759) (lf 9150503894947532996662) (lf 140200551833759) (lf 140200551833759)) (node (lf 140202833862863) (lf 7674638242969750470664) (lf 140202833862863) (lf 140202833862863)) (node (lf 3260747) (lf 882809991307231294) (lf 3260747) (lf 3260747))) (node (node (lf 15235113123) (lf 8412535038512355262492) (lf 15235113123) (lf 15235113123)) (node (lf 40136939708425) (lf 1080983764853276736) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076604459) (lf 972859992279531532) (lf 61030076604459) (lf 61030076604459)) (node (lf 3473789) (lf 8781505959779352690736) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1597573) (lf 112159246352408) (lf 108864000032838) (lf 1597573)) (node (lf 1324087979878400006) (lf 8855355975473992138780) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 972888033719779464) (lf 8855392028460266979400) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 110621361578709332567638062) (lf 999887087602483212) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 80999653353768227677749252) (lf 131953476067440) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449468971) (lf 9150638997438796218412) (lf 7449468971) (lf 7449468971)) (node (lf 1712209) (lf 9150666053121420951658) (lf 1712209) (lf 1712209)) (node (lf 2089087) (lf 7674701299961603538964) (lf 2089087) (lf 2089087))) (node (node (lf 14161207443) (lf 1026930675263766600) (lf 14161207443) (lf 14161207443)) (node (lf 105015642742935) (lf 1144034164200161370) (lf 105015642742935) (lf 105015642742935)) (node (lf 122060287918278) (lf 7305604282303086018568) (lf 122060287918278) (lf 122060287918278)) (node (lf 3490077) (lf 972870988335497242) (lf 3490077) (lf 3490077))) (node (node (lf 10805813403) (lf 100059853537304) (lf 10805813403) (lf 10805813403)) (node (lf 15235375299) (lf 9150666024534118629430) (lf 15235375299) (lf 15235375299)) (node (lf 123709958062240) (lf 8781505937789120135176) (lf 123709958062240) (lf 123709958062240)) (node (lf 3318163) (lf 7010555471708161441828) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409392645) (lf 900805696709787676) (lf 909831585313407038) (lf 1409392645)) (node (lf 12416491657) (lf 9150666010240467468316) (lf 12416491657) (lf 12416491657)) (node (lf 129207314784459) (lf 9150639012831959007304) (lf 129207314784459) (lf 129207314784459)) (node (lf 17114718415) (lf 855785093665898508) (lf 17114718415) (lf 17114718415))) (node (node (lf 385035) (lf 1116992772475125814) (lf 385035) (lf 385035)) (node (lf 62126769446959) (lf 900822192135667770) (lf 62126769446959) (lf 62126769446959)) (node (lf 132506252353741) (lf 104465953628222) (lf 132506252353741) (lf 132506252353741)) (node (lf 3252619) (lf 999880488116797460) (lf 3252619) (lf 3252619))) (node (node (lf 954862087519248530) (lf 1026940570868416602) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1414162721943142426) (lf 7379535399074901999670) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1794139) (lf 999887087334047752) (lf 1794139) (lf 1794139)) (node (lf 3391789) (lf 972886381498515482) (lf 3391789) (lf 3391789))) (node (node (lf 12819112095) (lf 1053962166686400536) (lf 12819112095) (lf 12819112095)) (node (lf 125907840344261) (lf 9150485882748046737466) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731139018789) (lf 909801898499457032) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359083) (lf 7674701309857208188966) (lf 3359083) (lf 3359083)))) (node (node (node (lf 7231862348606289805445) (lf 918828887084204043) (lf 999906876395864132) (lf 7231862348606289805445)) (node (lf 90068884532267569981440010) (lf 7527091331768779194412) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1495237412451287052) (lf 9372062994310682837068) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132507124760752) (lf 999917873928060940) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1695879) (lf 1080966172666970123) (lf 1695879) (lf 1695879)) (node (lf 3959873587) (lf 131953475846208) (lf 3959873587) (lf 3959873587)) (node (lf 1745107) (lf 8190984947447971807240) (lf 1745107) (lf 1745107)) (node (lf 3178765) (lf 7010555464011580047382) (lf 3178765) (lf 3178765))) (node (node (lf 153933305790484) (lf 1117015862219309152) (lf 153933305790484) (lf 153933305790484)) (node (lf 1564735) (lf 1144014369366474806) (lf 1564735) (lf 1564735)) (node (lf 53332690034767) (lf 7010528434717234380808) (lf 53332690034767) (lf 53332690034767)) (node (lf 3440961) (lf 101166479573034) (lf 3440961) (lf 3440961))) (node (node (lf 1335331) (lf 918833290499686428) (lf 1335331) (lf 1335331)) (node (lf 1468213065706651654) (lf 981894675969933376) (lf 1468213065706651654) (lf 1468213065706651654)) (node (lf 15973761190) (lf 7231790286609372577804) (lf 15973761190) (lf 15973761190)) (node (lf 3408249) (lf 972881984525680682) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13490069641) (lf 12080119819) (lf 1071978771601277022) (lf 13490069641)) (node (lf 1351104630041640972) (lf 8043681230626878980140) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5302214727) (lf 9150612001129799385178) (lf 5302214727) (lf 5302214727)) (node (lf 991349) (lf 6493992585651732906004) (lf 991349) (lf 991349))) (node (node (lf 10805715081) (lf 131950455947328) (lf 10805715081) (lf 10805715081)) (node (lf 12416622757) (lf 1053954475071193164) (lf 12416622757) (lf 12416622757)) (node (lf 119311307415701) (lf 6493929528659879837704) (lf 119311307415701) (lf 119311307415701)) (node (lf 3227927) (lf 972891878788300822) (lf 3227927) (lf 3227927))) (node (node (lf 102815008776339) (lf 98967589584920) (lf 102815008776339) (lf 102815008776339)) (node (lf 1144019321196232862) (lf 9150539923744552026166) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 14967070879) (lf 855785093397463048) (lf 14967070879) (lf 14967070879)) (node (lf 3490125) (lf 104464342908990) (lf 3490125) (lf 3490125))) (node (node (lf 1315075282931302404) (lf 837755296893321244) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 57729796874309) (lf 1117018059967332416) (lf 57729796874309) (lf 57729796874309)) (node (lf 1630361895557480490) (lf 6493947545257412608012) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3383707) (lf 972888581998198832) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 548869) (lf 3539327) (lf 891817192172601406) (lf 548869)) (node (lf 125905692565667) (lf 1080949679992602652) (lf 125905692565667) (lf 125905692565667)) (node (lf 119310502125765) (lf 1144050653250650176) (lf 119310502125765) (lf 119310502125765)) (node (lf 130857656139978) (lf 8191048000041778364428) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 352267) (lf 112162266767436) (lf 352267) (lf 352267)) (node (lf 97318390243469) (lf 8412634126500250615852) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449862223) (lf 9372026973210245202010) (lf 7449862223) (lf 7449862223)) (node (lf 8523800631) (lf 7305676346494193844244) (lf 8523800631) (lf 8523800631))) (node (node (lf 14027202705) (lf 139647037456448) (lf 14027202705) (lf 14027202705)) (node (lf 1499191) (lf 1008922876843917396) (lf 1499191) (lf 1499191)) (node (lf 118761551593620) (lf 7674521149379438624776) (lf 118761551593620) (lf 118761551593620)) (node (lf 3424537) (lf 101165808435226) (lf 3424537) (lf 3424537))) (node (node (lf 8043492070650799079562) (lf 109963242962968) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 175926223028272) (lf 9150566945342316298294) (lf 175926223028272) (lf 175926223028272)) (node (lf 1843297) (lf 118759604944904) (lf 1843297) (lf 1843297)) (node (lf 3375445) (lf 936857584882286662) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1335435) (lf 125353654517784) (lf 14497022056) (lf 1335435)) (node (lf 1433767) (lf 8855419025868775440412) (lf 1433767) (lf 1433767)) (node (lf 50032947060803) (lf 8855419050058031251528) (lf 50032947060803) (lf 50032947060803)) (node (lf 132507192090799) (lf 738667311682322444) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 112710479126669) (lf 139650057355275) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879702695) (lf 900819993112412214) (lf 11879702695) (lf 11879702695)) (node (lf 101553310987325458780586000) (lf 87970863292436) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1720444884563509310) (lf 972885281584218132) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 46731190542357) (lf 1144024265575612488) (lf 46731190542357) (lf 46731190542357)) (node (lf 855784546461073558) (lf 1144037462735044704) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101272277) (lf 693629116385280008) (lf 15101272277) (lf 15101272277)) (node (lf 3211559) (lf 891813891624452122) (lf 3211559) (lf 3211559))) (node (node (lf 10537312397) (lf 102258876825624) (lf 10537312397) (lf 10537312397)) (node (lf 46734412161093) (lf 981886979388473402) (lf 46734412161093) (lf 46734412161093)) (node (lf 7181475939) (lf 8191237149027105013768) (lf 7181475939) (lf 7181475939)) (node (lf 3490145) (lf 101166076461092) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630814725) (lf 1080949681536499740) (lf 118760007335998) (lf 4630814725)) (node (lf 101166211170440) (lf 918833291573428268) (lf 101166211170440) (lf 101166211170440)) (node (lf 8634004080183119200394) (lf 9150539935839179931724) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129856913457) (lf 7453340366678639755276) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 81605370723245044590002182) (lf 102263910039610) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11216124826914795126800) (lf 1053944579466543162) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 132505178546321) (lf 5682227753418909384712) (lf 132505178546321) (lf 132505178546321)) (node (lf 3350935) (lf 855771900197453846) (lf 3350935) (lf 3350935))) (node (node (lf 30238247673875) (lf 1080983766665396314) (lf 30238247673875) (lf 30238247673875)) (node (lf 12550758555) (lf 8855274924974350483510) (lf 12550758555) (lf 12550758555)) (node (lf 1558295504352788506) (lf 7453223270889304653832) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3408183) (lf 8781587012478017601562) (lf 3408183) (lf 3408183))) (node (node (lf 12819095703) (lf 1117021358502264856) (lf 12819095703) (lf 12819095703)) (node (lf 117111747289221) (lf 8855392020763685584954) (lf 117111747289221) (lf 117111747289221)) (node (lf 125909316706469) (lf 118756383457288) (lf 125909316706469) (lf 125909316706469)) (node (lf 3539307) (lf 891803992664358950) (lf 3539307) (lf 3539307)))) (node (node (node (lf 581639) (lf 1026915279751708683) (lf 999917877820375110) (lf 581639)) (node (lf 8633859947400709554314) (lf 9371765739143089799212) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912724033677) (lf 8855464092651374805076) (lf 114912724033677) (lf 114912724033677)) (node (lf 974947) (lf 972862191839690772) (lf 974947) (lf 974947))) (node (node (lf 1187857) (lf 109960223064128) (lf 1187857) (lf 1187857)) (node (lf 12550856883) (lf 981894682009878600) (lf 12550856883) (lf 12550856883)) (node (lf 1728707) (lf 828743704423596040) (lf 1728707) (lf 1728707)) (node (lf 3326221) (lf 936849887629803542) (lf 3326221) (lf 3326221))) (node (node (lf 50031738740763) (lf 1144039658134208523) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823350956079) (lf 8412616117599299239990) (lf 69823350956079) (lf 69823350956079)) (node (lf 12913288357382577569822) (lf 8191120055436793167880) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3211591) (lf 855780696961564720) (lf 3211591) (lf 3211591))) (node (node (lf 11476967587) (lf 1053941279321047068) (lf 11476967587) (lf 11476967587)) (node (lf 13893181639) (lf 1144024264971190336) (lf 13893181639) (lf 13893181639)) (node (lf 62129454227529) (lf 8191020978444014092300) (lf 62129454227529) (lf 62129454227529)) (node (lf 3539321) (lf 999917875941326890) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 286739) (lf 94567328481304) (lf 999903583229689918) (lf 286739)) (node (lf 12148056197) (lf 7822320292945868685340) (lf 12148056197) (lf 12148056197)) (node (lf 119310502125705) (lf 8633995070778330677320) (lf 119310502125705) (lf 119310502125705)) (node (lf 1071985919098699946) (lf 101165808320524) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1400971) (lf 119858848161882) (lf 1400971) (lf 1400971)) (node (lf 1433647) (lf 8855419034664868462636) (lf 1433647) (lf 1433647)) (node (lf 16040730831) (lf 9371999954911015813216) (lf 16040730831) (lf 16040730831)) (node (lf 206716307161204) (lf 972874286467776532) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1812127763) (lf 954873077803057159) (lf 1812127763) (lf 1812127763)) (node (lf 101717107957927) (lf 1117009267901005908) (lf 101717107957927) (lf 101717107957927)) (node (lf 14967054535) (lf 6051225685288554807304) (lf 14967054535) (lf 14967054535)) (node (lf 3195163) (lf 909815095994433562) (lf 3195163) (lf 3195163))) (node (node (lf 1286173) (lf 123157382692888) (lf 1286173) (lf 1286173)) (node (lf 5033746499) (lf 9371954895824997842998) (lf 5033746499) (lf 5033746499)) (node (lf 193520556818512) (lf 7231979435594699227144) (lf 193520556818512) (lf 193520556818512)) (node (lf 3490133) (lf 114359947558992) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597603) (lf 136348770959384) (lf 7453367415764194721854) (lf 1597603)) (node (lf 12416508069) (lf 8855446047466539712540) (lf 12416508069) (lf 12416508069)) (node (lf 99740291233317385855918090) (lf 8855446071655795523656) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 140203907735759) (lf 972870987395973132) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7526974222789667537028) (lf 100059853537291) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12819226795) (lf 1008906384169500726) (lf 12819226795) (lf 12819226795)) (node (lf 123709085573325) (lf 104464343015486) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114710206) (lf 891794097059708948) (lf 17114710206) (lf 17114710206))) (node (node (lf 117108525670547) (lf 1117004867103031372) (lf 117108525670547) (lf 117108525670547)) (node (lf 16711622837) (lf 1144039661758300260) (lf 16711622837) (lf 16711622837)) (node (lf 16711950553) (lf 101165808287752) (lf 16711950553) (lf 16711950553)) (node (lf 3326247) (lf 7453340374375221149722) (lf 3326247) (lf 3326247))) (node (node (lf 4228112411) (lf 1144016568389681176) (lf 4228112411) (lf 4228112411)) (node (lf 55530505150469) (lf 7527172404258653405242) (lf 55530505150469) (lf 55530505150469)) (node (lf 15369789603) (lf 972886380290555912) (lf 15369789603) (lf 15369789603)) (node (lf 3391845) (lf 7674737337554715590692) (lf 3391845) (lf 3391845)))) (node (node (node (lf 13221568645) (lf 98967590363180) (lf 891820485338775620) (lf 13221568645)) (node (lf 32438747504683) (lf 1026919682630516780) (lf 32438747504683) (lf 32438747504683)) (node (lf 1679437) (lf 9371954907919625748556) (lf 1679437) (lf 1679437)) (node (lf 1657386792662138928) (lf 972886380558991372) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1433745) (lf 954865381221548043) (lf 1433745) (lf 1433745)) (node (lf 16174686383) (lf 109963242963008) (lf 16174686383) (lf 16174686383)) (node (lf 8855378520966094717072) (lf 6493884492663606050824) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3514795) (lf 999887088273571862) (lf 3514795) (lf 3514795))) (node (node (lf 10256632912558071889926) (lf 1026943869403299936) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1532085) (lf 918834384642506806) (lf 1532085) (lf 1532085)) (node (lf 120410684874907) (lf 7305658325498614562824) (lf 120410684874907) (lf 120410684874907)) (node (lf 3440955) (lf 8781650062872800903194) (lf 3440955) (lf 3440955))) (node (node (lf 123705863938193) (lf 7379472334386467536924) (lf 123705863938193) (lf 123705863938193)) (node (lf 7822338331541218279556) (lf 8855464078357723643962) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 125909249589412) (lf 720657313635139596) (lf 125909249589412) (lf 125909249589412)) (node (lf 3342703) (lf 972874287944171562) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1630343) (lf 1080958477897957420) (lf 936859780147445834) (lf 1630343)) (node (lf 1417261) (lf 9150422824656682041388) (lf 1417261) (lf 1417261)) (node (lf 112713499443340) (lf 9150666041026793046100) (lf 112713499443340) (lf 112713499443340)) (node (lf 811059) (lf 882793497827508244) (lf 811059) (lf 811059))) (node (node (lf 3288473609) (lf 119855827861568) (lf 3288473609) (lf 3288473609)) (node (lf 12550824083) (lf 1080973873812209736) (lf 12550824083) (lf 12550824083)) (node (lf 1744981) (lf 7674512142180183867400) (lf 1744981) (lf 1744981)) (node (lf 3260687) (lf 972881983183503382) (lf 3260687) (lf 3260687))) (node (node (lf 85232590957989897477251082) (lf 1117021359777448042) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 140200551866543) (lf 9371846809433940754486) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101321423) (lf 7010555456314998652936) (lf 15101321423) (lf 15101321423)) (node (lf 3342663) (lf 114361558630480) (lf 3342663) (lf 3342663))) (node (node (lf 12013854883) (lf 6863008536317934354460) (lf 12013854883) (lf 12013854883)) (node (lf 1646665) (lf 1117004865827602496) (lf 1646665) (lf 1646665)) (node (lf 1621357445551784008) (lf 6272568601973985820684) (lf 1621357445551784008) (lf 1621357445551784008)) (node (lf 3391869) (lf 7305766433879904206896) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1138821) (lf 102263909990424) (lf 909835988728627270) (lf 1138821)) (node (lf 1368103) (lf 8855337961075482624028) (lf 1368103) (lf 1368103)) (node (lf 119311039013001) (lf 8265096218100487585864) (lf 119311039013001) (lf 119311039013001)) (node (lf 69826572574767) (lf 909815095054909452) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 42333143965709) (lf 128654941151338) (lf 42333143965709) (lf 42333143965709)) (node (lf 7449485359) (lf 9150593961442522431532) (lf 7449485359) (lf 7449485359)) (node (lf 14966972615) (lf 9150666049822886068324) (lf 14966972615) (lf 14966972615)) (node (lf 16711876792) (lf 118759605043220) (lf 16711876792) (lf 16711876792))) (node (node (lf 14161191059) (lf 981894678989979720) (lf 14161191059) (lf 14161191059)) (node (lf 101717107859607) (lf 1053962171652587610) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967005335) (lf 828747002958528520) (lf 14967005335) (lf 14967005335)) (node (lf 3375389) (lf 87971265839130) (lf 3375389) (lf 3375389))) (node (node (lf 1279038238836817932) (lf 136351522422808) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15235326147) (lf 8855491097756464660534) (lf 15235326147) (lf 15235326147)) (node (lf 123710025113761) (lf 972881982243979272) (lf 123710025113761) (lf 123710025113761)) (node (lf 3440987) (lf 7453250307880231714852) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1409359877) (lf 98966515712011) (lf 7674737351848366751806) (lf 1409359877)) (node (lf 12416508041) (lf 8855491083462813499420) (lf 12416508041) (lf 12416508041)) (node (lf 129206509478091) (lf 9150611991234194735176) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040943791) (lf 7010555458514021908492) (lf 16040943791) (lf 16040943791))) (node (node (lf 253969) (lf 1080963975187660854) (lf 253969) (lf 253969)) (node (lf 16040583343) (lf 1116992775226589238) (lf 16040583343) (lf 16040583343)) (node (lf 132506252353743) (lf 936842188833816618) (lf 132506252353743) (lf 132506252353743)) (node (lf 3187075) (lf 999917874464931860) (lf 3187075) (lf 3187075))) (node (node (lf 117110136283269) (lf 1080980467862077524) (lf 117110136283269) (lf 117110136283269)) (node (lf 1414164371814629418) (lf 1117024661063794800) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 136903762026697) (lf 909815094786473992) (lf 136903762026697) (lf 136903762026697)) (node (lf 3309867) (lf 8781505947684724785178) (lf 3309867) (lf 3309867))) (node (node (lf 6375858207) (lf 1080976068271767576) (lf 6375858207) (lf 6375858207)) (node (lf 125907840311491) (lf 8412616119798322495546) (lf 125907840311491) (lf 125907840311491)) (node (lf 15772442819) (lf 7674755336560062316552) (lf 15772442819) (lf 15772442819)) (node (lf 3178857) (lf 909828290939273254) (lf 3178857) (lf 3178857)))) (node (node (node (lf 11074183301) (lf 94562295316491) (lf 8191291225207982391364) (lf 11074183301)) (node (lf 58827831861283) (lf 6863008545114027376684) (lf 58827831861283) (lf 58827831861283)) (node (lf 44535388872717) (lf 9150639015030982262860) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175186128) (lf 8781559983183671934988) (lf 16175186128) (lf 16175186128))) (node (node (lf 1695883) (lf 1026922978950807610) (lf 1695883) (lf 1695883)) (node (lf 16174686353) (lf 123157382692928) (lf 16174686353) (lf 16174686353)) (node (lf 1728595) (lf 7453115184498247565320) (lf 1728595) (lf 1728595)) (node (lf 3227913) (lf 6494019608349008805910) (lf 3227913) (lf 3227913))) (node (node (lf 12282224791) (lf 1080987064931844192) (lf 12282224791) (lf 12282224791)) (node (lf 1482909) (lf 1026920777310011446) (lf 1482909) (lf 1482909)) (node (lf 120410617757850) (lf 747672311913824264) (lf 120410617757850) (lf 120410617757850)) (node (lf 3350935) (lf 101166211137574) (lf 3350935) (lf 3350935))) (node (node (lf 1008894837821505680) (lf 837768497206870044) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 8412670172896167501956) (lf 9150666026733141884986) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15235342503) (lf 6493920523659648335884) (lf 15235342503) (lf 15235342503)) (node (lf 3424627) (lf 7231979454286396899370) (lf 3424627) (lf 3424627)))) (node (node (node (lf 9740205143287027277830) (lf 100067638861878) (lf 1071975472529522768) (lf 9740205143287027277830)) (node (lf 26941055082509) (lf 1144008871808335916) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465223) (lf 8855446081551400173658) (lf 5436465223) (lf 5436465223)) (node (lf 1859763) (lf 118757994430484) (lf 1859763) (lf 1859763))) (node (node (lf 10805715085) (lf 125353386082368) (lf 10805715085) (lf 10805715085)) (node (lf 12148170917) (lf 981896881033134156) (lf 12148170917) (lf 12148170917)) (node (lf 1531287650685190164) (lf 5682272789415183171592) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3227925) (lf 7674737329858134196246) (lf 3227925) (lf 3227925))) (node (node (lf 102814874558611) (lf 1144050654123114616) (lf 102814874558611) (lf 102814874558611)) (node (lf 860289795624386718) (lf 9371864823832450269238) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 140202833862815) (lf 972874285662470152) (lf 140202833862815) (lf 140202833862815)) (node (lf 3293515) (lf 891817190561988670) (lf 3293515) (lf 3293515))) (node (node (lf 8338730055520019054755) (lf 8855256896282189807644) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729796874311) (lf 1117012562409111616) (lf 57729796874311) (lf 57729796874311)) (node (lf 1630363545429098570) (lf 720660612170072076) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3506557) (lf 7674737344151785357360) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1204359) (lf 116557292929048) (lf 111063023288394) (lf 1204359)) (node (lf 1324087980348203014) (lf 9150503880653881835548) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 972891882211819656) (lf 9150539933640156676168) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 13503584177088541343790) (lf 87970326315020) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 81000833945388945089052676) (lf 136351522422791) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228243495) (lf 9150666019036560490540) (lf 4228243495) (lf 4228243495)) (node (lf 53331750395977) (lf 9372063010803357253738) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826975096895) (lf 972881983049285652) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 12013756563) (lf 1026930675532202056) (lf 12013756563) (lf 12013756563)) (node (lf 855785096552530086) (lf 1026943872423198816) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 122060287918230) (lf 7453178234893030866952) (lf 122060287918230) (lf 122060287918230)) (node (lf 3522845) (lf 7010555466210603302938) (lf 3522845) (lf 3522845))) (node (node (lf 10537361557) (lf 1026920777309929496) (lf 10537361557) (lf 10537361557)) (node (lf 8338874188302428700867) (lf 9372026953419035902006) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709957996704) (lf 7305793433487435923464) (lf 123709957996704) (lf 123709957996704)) (node (lf 3342687) (lf 7453277329477995986980) (lf 3342687) (lf 3342687)))) (node (node (node (lf 2483134469) (lf 918820095219302428) (lf 8781560010671462629438) (lf 2483134469)) (node (lf 12416589961) (lf 9372062967922403770396) (lf 12416589961) (lf 12416589961)) (node (lf 120410416439491) (lf 9150666034429723279432) (lf 120410416439491) (lf 120410416439491)) (node (lf 17114718383) (lf 891813890684928012) (lf 17114718383) (lf 17114718383))) (node (node (lf 647179) (lf 1144014369366392839) (lf 647179) (lf 647179)) (node (lf 35737416605713) (lf 954865387664212026) (lf 35737416605713) (lf 35737416605713)) (node (lf 123709085556881) (lf 909831586185822270) (lf 123709085556881) (lf 123709085556881)) (node (lf 3260675) (lf 7010456384819777716246) (lf 3260675) (lf 3260675))) (node (node (lf 954862087049461892) (lf 1026940571136852058) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12819325107) (lf 7822257256844736544822) (lf 12819325107) (lf 12819325107)) (node (lf 52232909840411) (lf 87970057879560) (lf 52232909840411) (lf 52232909840411)) (node (lf 3457325) (lf 972888580521803802) (lf 3457325) (lf 3457325))) (node (node (lf 14966595743) (lf 1080983764853276696) (lf 14966595743) (lf 14966595743)) (node (lf 112713432342661) (lf 9371846811632964010042) (lf 112713432342661) (lf 112713432342661)) (node (lf 13134604255219359170628) (lf 972891877848776712) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3391851) (lf 972881984257245222) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1105927) (lf 918828891312324652) (lf 972888583474593862) (lf 1105927)) (node (lf 129205167038635) (lf 7822239236948668891180) (lf 129205167038635) (lf 129205167038635)) (node (lf 1495239061920055308) (lf 8855419056655101018196) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 16174940336) (lf 118756651892748) (lf 16174940336) (lf 16174940336))) (node (node (lf 1433759) (lf 1080966174479351866) (lf 1433759) (lf 1433759)) (node (lf 12282405043) (lf 136351522422848) (lf 12282405043) (lf 12282405043)) (node (lf 14698586323) (lf 630578721601978376) (lf 14698586323) (lf 14698586323)) (node (lf 3195149) (lf 7674638250666331865110) (lf 3195149) (lf 3195149))) (node (node (lf 153933305790472) (lf 1144037459715145824) (lf 153933305790472) (lf 153933305790472)) (node (lf 35738356244535) (lf 7527172402059630149686) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825498701915) (lf 7231889363602151653384) (lf 69825498701915) (lf 69825498701915)) (node (lf 3506497) (lf 855777398426681386) (lf 3506497) (lf 3506497))) (node (node (lf 2617548835) (lf 954862087518715932) (lf 2617548835) (lf 2617548835)) (node (lf 1468216364308684806) (lf 1008916274136809536) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 15168225446) (lf 7305577262904345001996) (lf 15168225446) (lf 15168225446)) (node (lf 3424633) (lf 855777394668585002) (lf 3424633) (lf 3424633)))) (node (node (node (lf 900799099506311300) (lf 12080734272) (lf 130856380121192) (lf 900799099506311300)) (node (lf 1351106279510409228) (lf 8265042159511796252716) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6375989323) (lf 9371972930014716657754) (lf 6375989323) (lf 6375989323)) (node (lf 958565) (lf 7453223277486374420500) (lf 958565) (lf 958565))) (node (node (lf 11879456905) (lf 131948912050187) (lf 11879456905) (lf 11879456905)) (node (lf 12416622741) (lf 1080976072835465292) (lf 12416622741) (lf 12416622741)) (node (lf 118761551708356) (lf 7010438362724686807048) (lf 118761551708356) (lf 118761551708356)) (node (lf 3277079) (lf 936831192845123606) (lf 3277079) (lf 3277079))) (node (node (lf 120407194820755) (lf 1116987273641295896) (lf 120407194820755) (lf 120407194820755)) (node (lf 1144019320927797406) (lf 9371900852629469298742) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 140202699612319) (lf 882806691161735176) (lf 140202699612319) (lf 140202699612319)) (node (lf 3178833) (lf 891820489096872004) (lf 3178833) (lf 3178833))) (node (node (lf 10773348923200854310916) (lf 8855274910680699322396) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535120437257) (lf 1144039658134208576) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407411962059) (lf 7010456379322219577356) (lf 131407411962059) (lf 131407411962059)) (node (lf 3408255) (lf 972891880533131312) (lf 3408255) (lf 3408255)))))))
set_option maxRecDepth 524288 in
private def p32577 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc2477247798eae1de2396c4bb08d11c363f4870c8d83004c360872ca38b00b41ea51c3811a07148dd51c1837603928dfc3e90a4144f61fb913ca13b023c84e50ab809e42aa10dc06504351bbe03491be818f1bbc06351bf8a5a01fa8dec107091603928ddc10713fb123407247258e4a02824f7c9ef06ca27f28dcc2cf01c946de261865ea36b0e3c89e51b3810e1af28d8c7650da546be3b18761071146b63878766a357043c0d686bca3170e3c8c55145a28a031a891c299224546a63b387718fd61dc28d3c08f054a0392224c09108911ba603080c70dd21fa43698075000a449a16ac2d501c94696201890ca3470c741c0444d812211328d0c06d054e03928cfc4bd0cbd466e0d78085233546761848218a337043c8ccc3090d79465e01a80a0a32b1b5c39a519381de11f48c443db88ea01841c783daa32301841edc3f907b5458e14c91628de71bcc063518f8d42159a8c6c0c70dd21fa43698074a31717d4218518987f61da60308768a30f1ba40635127a24e086a8a5c057060204e2898c061226101de0308076a26300e4039421980c2452c3ce872d0432003c0029130a297018436c8701229545168a2821ea30b451c38851378026031c89b86b88e6f1e7439b5183838e0c7a8c0c0e309a51dbe3ab876e8e4b1c9406346eb8dd6031a89cc335018e44e40b5477f818e12b43bf86e8a2ff0aac32b517da2e60e2212cc33504b145ee0e1917985520df28bbc08704b1442633e9108a2eb0d8c1c151578ffe1d363f8874c8dcb1cdc3ce86e4850f022c07c828722ad45ce3ef875c8d871b0c3c246c18f3a1b02346c68d0fdf1a6c3ee87f10fdd45c61f485248d1f19f426c868ea2df13542c551098d061a323cac7f10f291d2e884874a8fbf1f843ef46f18de2031a3c4c7f10f11443e1c1910f0e9545b616e836b067145ae24780e4a2d3126c2c246c781ea1b1a8b3c06b038e0c540ac47318fd21cc28b2c5930a41458e063914522451ca63ec87288daf1f6436b515f80ca457a35ec0630d791bf63fe874a8ddb04142cc81d88d7b031c37686bd0dfa05428b0c04b21a1457e01b80728dbf1fac36f511fa23e0b1a8aec7fb0d4d456e33e911ca2b343242e0515780a602b28a7c08700ca078c8a7825b0e4e1cce3f58732a28b4514394514380ca453a392c6e90fd21b72363c08b009202b2361c0c70d8e1bca35bc7250e5a1adc36186d30eda450a8aac6ed018d1da606386e90dda1adc35e86d30ed2450e8a18074a2a71f643b451518e5a1e743b6514f83c6086a8a6c38f07c1452e039800302954526048848901c9451e3ec86fca28b1f6437647458d861d128a1c00707b51be63f486f88e271f2c3895141880a0f4289fc7e90e491c3e3f5870e8ecb1fa43b2513d818e1bb435e876907b144ee06391398e1e44de3f586ea831302340c45135818e1bb435e86fd029944ce08881588dff1bfc3e5872aa263052c03986f90fd21b4a37ac7eb0de944960479124a18f0244863512f8d861cb2896c5a7225717dc88ad1150f7944a63ff87bf8fe21efa893c72d018e1b0c3785125855e09a20c6c08d0319448e0f18218831b04640c65121858a447e06387410fd21ba23e9c64f0d9b1b343e95107893a11a21bdc08d03190de61bd80df06f1439631486ae8f2712942f590e483e30eec27f41ef83de07c433d46cf894a162229bc5370d251a3e279878f0d1e1b3c3f246d1a20e1b443a58793067219c42a1511d8ff6429288dc1650325429634186a68d931b243f790a4a1db43b43a546cb8fbe1b2c3ae8382a2330ae41c151018d36163488087eea22f1b3c3d3858a8ff71fec88ac6d10fdb1fb434d5113a1f61e8a888c1eb0061443e3688758a21b1e9c367875f0709442e34386a6a2131b44883c75907091e2e3c586cb0fe71fcc34d51058b12440e3c491018fe21e8a87fc38521fb1d6c87dc6c90fde1a6a87cc49d0cad1f5e33e868e8ce71f5c339471b8e3643de3f0878aa1eb0484879c11f0cf51c263678708a1e31e643d48752a1df1ff43c950ed8ffa1f6a875c1f50562099a874c2af04c9439e1568266a1cb1a2c2c484d58fbe1f843d244cb8996034426a50e38d0e0d9418550e1803200b41e7428383ce0a0c13250df8a36145409142fb85f6045409c50b1873242c286ec09109220e6422650db822204e286ccdbf07ee36ba86bc2c721ab1c943f48740a1a7034407081d2a1a301a407e807ea19f1dac866c7cb0dfd432e06b80dd0061171633f85c521931a6c3d887e10fe507ae0f481eb0cf5431e249844ca18b01a4082841700fd430e07e81bb03a1430632b865f055642fe24d80e4a17b19d428f50bb8abe163285cc0fd00d2105403f50b7822204ea0edc0cb01b2075a0eac1db019a075285ac5390d3142ce08182d88eff1fa43bf50b18122124422250af84221742854c091072642a2856c1bf0b2e12342c250ab80d20404209807ea15311842448444a14f1a6c1c187ef0fe21d6a852c67d0d35428e21490a18a82427e34d87930ffa1fb284ec2b104d1426e0f68264a13310a42fd50978fba1ebe3f887aea12b09e4849c69b0e7e1f543fa44c58852151a259c4b3098a0392848c6a5211f1f6c846c7fd0ff5422e0908186a11319f4342868ea10f13842718030a10b0b04329508385ba0d7c19b5081858209e2345c67d0d15313625084a51899) (ReplayFast.packedGroup 6 0x4b3e3c487af0b7e19b427852cd89be1412965c36306754b261e285048bf71fb43de85fa8a07137428152c78986168a962c6c50f8617f2961c6750b96172402d8395079d4b061028030a57f137428052bd85be0c1295dc3c50b9d4ae687b874ea56f16ac30352b5887a1542959c17b0aa54ac62d78030a55f157c2a252ad8f1e1f943eb52aba1ee13ca954c6830fad4a9e157837ca54b1f7c27986690fad4a8e33385bea54304cc282529f8b5e16b4018529d8cd61f5a94dc49d0b114a6626f8550a52f05ec94ac4e50aa50b562b8859e859b0b3416a52938c620392948c5270b354a3e8b98384a51b149c2ce528b839e0734072528982060742943c2c104f54a1639f8750a5070e8423452818dfa1c5a93fc25f0c1149f638f869aa4f716ac2e552798af61ac222dd0f908b549de3118656a4eb0224041926ea4e71df433f87f4a4d302240439268a4e31fbc3eb526f8946116a936c08501060652935c7df0fad49a62d385fc8a8f13642a3526780ca1db48a9912f22aa002c10d4f35811603dc0724ef180aa02ba761c449089a0e4c2384ebf9d7e06b47784ebf9d863afc0da8f349d8706cc0d781b71d85489e08292269de306c40d78ef0a4cb0e3c1fd926387b246c68d880749b3b36746b782a31af527f60df810513f9433e03187d9219e0542930c03b01de100403a525f8b62181a6cec297052a367292ecd3701d2385a92dc049015d496608c91d2a4af15e492ac4e50aa1494e0e081190309494606880cf0b621902927c6450c35493608f82e103091c8e33d81eb006216b410a414b83660c240a546f789ca15a42a84201822606e40cd8184808303b40208457014104b637b87230d760804096524b8caa482e9058640a3b316e48ec52498ba619ea90bc1b1242d44e62b8859aa013021c14d91389dcb3b94804524789ba13fa922c62f0d594836906821c9caf11ec72b52438da611e43d4524180d6071c072523f8b2e076291ec5710d6148ee0e48158a47318e435652379a6e0d4c0e852358b561722919c6230c1548c632a82d8a45f1c048979122a38301ac8e0522d889e027a915c0e3099948a629e8170a44f165c0eb522583960dda911c335035e05aa910c2a9039646ea85fc1cb217d487e320921d8b62183290dc52909ba07c290cc62501c9485e24187f8a42b1d5c39751db838e01ac8ed5213a3c20f4a908c31b0cf5483e14986470c3542fe15b90be874b16ac3064201874a0802906d15107bd482e2d885dea4130c1c1bb520789161332902c33924071bf43f6520187220f3a8ffc02f07a147f600383d8a1af0a4c32390d7043547de8fb8376a3f706f40ec81d106a60d5c1bc837706620adc35685950d2547e60f58214a3ef0adc35651f5835a043c0a651f38976197a8f8c6ab056e0dfa8f7d0c90b8547b68778540a3d70ccc1bb46d78dae01ca8f4c39107a1479e07d8467016146568ca8072a3cb451c0a651e38ec20e128f0c397072a19ea8efc1a503a147761bb8379056e47562b886aca37b1b4c37c814ca3371e9c2c45197820a13328c9c45923231df43fa518f8e5643340a8518b8222452a39ac735230f1ca4891514f80a606948ea514d834a02b28a2c21f224f45441ec47fd821e0542392c0830e491fe603291268fef01948a247f18112464a35bc0670d6d096604382588fd702248c547e9890e463a3f0c29f23351f6623f914c8fab01bc8de47cf88ee46423e6c083232d1f2e14c914e80eb018403a407380c201ca2e1c67f0b8505ae042816a8143020c050425b810e096a0b6c08502d905c6042817087bb019c1ee409d81060272216c08908590f6603383d887c3019c1f043df80ce0f7a0b7c08502dd0876032821c84430194110421f80ca087a0a8c06302a10536031814c829f018c0a7414b80c6052a215c089085510be044842e813f020c04f40a38106028a3e4c4a308b113de34084f689eb1a0427a44f38d0213ca12ec08704b910c604484308d2319f434844f18d0213c22dfc67f0b7d170633f85c08ce71f8433947498fc21d22383c7e10e0d1ec63f087b08e7b1fc439e47198fe21c6235dc7d90d751c8e3ec87228def1f6437b47a98fd2461a3b1c7e90f911d863b187608eab1d8c3aa471f8ec61c7a385c7630e151e9e3d487a68f331ea43cc478f8f521e3a3bec7a90ef91c763d4871c8f871f543e1477b8faa1dea3d9c7d50f651ef63fe87bc8eaf1d5c3e747bb8eae1eea3cfc7570f3d1e163ab87848f3b1e743e647b98f3a1ee23cdc7cb0f351ae63f586b88e431fac390469b8ff21a6a3fac7f70d351b163fa869a80271b1400946bf8d7e004a35dc6bb00251ae635c8012a247019489150eb811e43aa873c08f21cd43a604790e885f7015c17d4283811e0a0a222c091088902d604580b48163022c05844478122111a225c091089509b6047826c84cb023c1324267811e099a134c08f04d1426e047909a84d7023c135415980d6056203fc06900fd02be04580ae815b022c05640b3811602ca845c08d2115061e0468186830b02340c2418b811a062a85cc04f2171476e15b916aa26706ec0359132a3b316dc018473f8faa1cfa8afc0ef22bd475e07b81d0a3ab03dc045828b0159474e03581bb02b147462988692a39f385c0c88e72a39b166426951cb837e16540e951c98b0a471e27285569f6f188c3594ee59f6e)) (q (ReplayFast.packedGroup 6 0x50e0cf8142908f1a14334867d247a47542b8835d056e211c895886f11be236c5a38bab178e18f41ba80e510da2eec49b8bc3097e167c94589ff125a26aa49bc669277521be91e91d5056e1a141b688bb06e222dc31e80e50cfa15c449b89f72516167c43784bf16e524de342923d22560db45bd8b5906ba19a44d0892d824e0e1427990f70eb921be8ea8b970c22199c5fa87ed0f7a4fd2436c52d0b364c4c2594847a47a1a148ea8847172e0dd4902835d0cd619f43198c8110da4d8451b486da47a475415b863d0c6625a44b680e50ae219a4945912b0b3a167c635852d097e30ec9dd8c54908f481491e835d0d0a19ac33e9349108e2e145318b5927ee05943a58338908f475431e912b247a19ac33e835d269217cc90291d50c2215c43349211108e022c437894712722fd4496846f074213c41ac878710921bf49d34847a47a15c48ea82b7240a17cc1ba9211225619ac33e835d26921844423894323aa19f4308912b126e0d644364943951e2fd4544493798be2fd4622486d8cfa47543088943247a0d74342866b0cd221b4093893709e64ae45034943937e2fd44db49378cfa43fa436ca2717ea2872423c33327de12fc0728015003e24dc436894326260dec1ac85990276211c4148165276d4fbe2cf846d1e6a03dc436835903a1484622690dd0b66139c9088524a40b48f41ae85710cd619f494a816324092e5e3198b96a76712542ff839d088d44ae2b891d5247a149c9cd9351276644cc18d84dd24921472600d28b0b3d2fd63338429225529ce9f78752940f281c91e835d0ae22fd45ac929506da058c19c8baa940f48f48ea835d16b218cc1b68c0117560cdc19c825302ca29cc1ac8a06a7ef0d644fb53f5a3aa18445c286330dee2e5c21185f6a7e726444f281271611222641a812711114fc63ee87af0b7d4fbe3cc8542a7db18a435653eb89ba19ea9f4c32d0d2d4f9e1d593e58b4e16fa9f1c3a90bd216fa9f0c1bd26114f7e2f393dd87564b3a9edc5a90b914b6e2e585c900b64b6a9ecc09b27af1b143bd845ea5c7169c97185f6a7ab00c48438501025e07428c8c55f0a811f268c887c8a38b00648e253d386ca0e129e8c05501694876048808f24394f3e15c864ea79b03a401a8724a7970fa42ef458d8ab616329e4c35d0d5d4f1e34082dd06d64d229e2c4a10c994f0e33a85248d3314c434c53c1812202342aa53bf85321ea29dec4a322014eee1d3878aa773444c2c553b7824e39929dac52f0d314ece26e85710a3d4ec625c85a2a743024404783a5011600a400b93a0a75f0eb42df53ad8f1e13c29d5c6210cb14ea610885caa74f059419c53a58cfa49c29d1c35d24794e86237846d09720f4a9cfc12527194e7629984fea737149c95f539989024e5e30f879d0de1109e33e869a884b109421391369f3b09d41388e369c4338841398f9ca72b024404584bd08d94e4e2d385c0a723094c9bb538f812202342b58554a6ef023c9bb938f032239a29c7c08b011e38329c6c67d254b1fd43f9878f25494e2e26c84f2a70702440469382a71320e4409812711154e1e9ae8948a70b169c12984290bf94e0e26f8556a703034c0128158a6ff0a34438537d8d8a1b34326537b84a60cf42fc93798f861d423e9c7d30d894dde047808d1e094dd63e185f8a6e7094c782490b86d6242a932c47d24c94dc62d4867aa6df094c88ad1150bf14db6048808d09ca15ec2ac536b8122023c919536981160234708ce111e114d9e74f81911c91384673681911c214d9684f8542a6c70234783536182ca48129afc4d308d94d76048808d238d4d6e1b1915aa6b30d7c87f53578d024c7a9aac4d925574aac3f9478b8f1613c29a9c65121f61f429a8c5710b394d3e33e868ca69b064470d534b80aa02c29a4c2530fda1bf419b534783e607d433d47958f2a1e8c2c55345810e0a443785343a5be0d64057534188fa0e3c1f091a908614cfe08384d0a67b12041c783e0a6774a542265339811211fc3d45337853e06dc8aa4cc981d6332299ac1c306960612999c103266306f4072532f878e4a54222532d820606fc072532b854a0a04994c1e704c94c9e026807ea64b0d5c0e8531380d64c4a2e1c5a70b854c8e22984511bb94c8633e931f8fde422298ec2c1214d4c6e32793198d9a1f8a98bd28f21114c5691681d8a62701bc291531189321ab28d8c10501ee378a72dc47707f2395e8d883de9ca7395c72d84811ca54c3e28785d30d594c3628785da8dcb09cc3724e5788ea395a39cc7570e711b9604e86e522ed4c2e0d6810f02d548b62978692a44f03a401a92270b2e13340c7922ca613023c15780e4a60f042c0878dcca60b1d6c1c2513580c644d2981c27303c645da8f2c1ad23ca1c440b5530180b600c297fc1e104ea45da97ec5b30cf5096e14881e104e2096a97dc48507b14be632482c8a5ef070c1a582af06ed4bd6293852d079d3f8612986131fc14bce2c587a71009200687b8800a5e31a0c34741438226061209ec143003204f2977c6130d494bb61de85c88e331c643d152eb86c61a6c3aa833aa5d3137c27f52e781f61342972c6810d894b8e2df87b10f810f5e3c584f6879b0f3400e83d6a5c31b143668652a5bf03ec05852dd80aa119496dc393079d4b662af858aa5af137c28052d5887a1bda969d19108b94b4636487dd2551) (ReplayFast.packedGroup 6 0xd4c09c4d8b87f6408a499cead1266163a69ec4fd190124ce2938c808b1f24cc7c7858f1d5a5024094895b07de0374065806f00da01a42f08d3d1afe506c6d483f11b86505c2694d7f9b160fcc6bf4933a31e3e3c0349069126636941f98dc69267163c094895b126601a48348dc51f1e0fbc0378023002a0e841e7940521b24182a02c44f00d2037406584d308c234ac6dc50698b1e04a44ad8f8f07ea0fec4999061a80a1a427c7c06f00d23e3c830941d1b5e4136826840120d1507609483ef0a754186756906128125072a0fc06f20c950762c7812912b601bc034941b1b6541869238f8f9d5a3e3c24e812900de01a48308d3d87de34f27c7c12907de507429d83ef1f1d50762c78ead0252256ca0e806f09fa0f144a785e920d150761f780dd019613340118015079e13f4037806920c336bc75ed061080641a2756c06f00d23af46758ead1d523abe2018eaea80b1f743c484f69d5b3af42c78eaca80713742824ead80de3ab47578eab0b2604a4a0d895a9d7b500c1fc83fb1d723ad475e85932809500ea01922d0251500e034940319e5506e2f48a37129d500e0348cf12806164ca0d540380d233c4a01941ba7de33baa01c3ef01ba032c266844f09a601a429d84dd0a0a1184676806900de34ac675458f8b0e163a40ec06d00de01a46a7806b1a06036c00f801500420bfc09c833106a60d640cf830704ca34746b0922f0ff9163ea01881d0252163aa0cc3f31b45505e0368069003e0054010865505fe04e41ac8245146e08522c7c58f0f4a1f7c3838161151f20b434885e9151d50566228d3ea82716a42e554118cea14828cec29f23395026a0483ef025234f4a0683f5281550261f7840107f650227c7c0dd019601bc833906109a62d647c7540980de5042a01d40307de01bca04940d08025046a088c451f115046094806f1a7a503e6228f7ea81b01bc6228f8aa8130fd41fd9409281731147c2540987f6500c1f781291a7a31147c85403a806501e1fd9405988a39ea695c38f08fa037406c8b590b0a14f469583e0a80701bca00cc451ce14ffe7498e9987f63a6280ad01b07f6409a809d01308020fd480e5013a0260fec80a53fb801a0f828d4c0d9003e00540cf8143069e05028d1c40320393c3678681911c2920768cd83ff23520fbc094806f103a31148d18d3d1efd207640e919b080646a4037806b27f6056c77d53fba352466c201806f1d5d4fc6037806b1d92056c73848298b4e20969f88690903b466c1ff84032352127c25283ef025201bc416881d0d221f743ed87af211a20a49fd8824a593137496453fba0d2413c1e2853a905320a49fd86110c5220c49fec6830d454fee037806d0bc616942df53f9887a181a9fac1d91a6949c60ef89fea3530fe48cdcc4526c134f627e853a9a5746a42154d298d0649c262fc681122d2e5e06c801f172e061a5e3c67d122f1fbc3484013802622263b783e09023036406581d91a5504a6349888901b2032c037806b10220764298852b27764fd49d389191222162c3d187a10f12423469480f1178e1a5462f857b122e4e2c0ad81291cb63b225e3c927178e442a694c0d901960764037806d00d601a469e8d2919f20c248cd53a781b2032c0ec93a6a7ef01bc0348d8107ee362a9f7c06f00d24fba9fac0d90196076445993a7a74e4d829f7ccf507ee33aa9ddc32d0d29498e008800524c5466e8cd8d30a76f01bc03580691a1a0fdc68153a780de100c1fc8f8aa6c301bc0348d3f07ee34d2908c149028e44da902c3f907ee37228d1c06f07f23e22444c8890d253e3e06e80d900de01ac7c78584a33747c42f0518f80de01ac26e85209a7b0364065806903b234f27c7c4e50a412226408852b188a2224765cc811a5701ac5c280691a5d320600f801518d52e16735815b1d8922264088b850a623114295806f00d62224640815b1d923b441fd832f110132065c288110a62037429580cb188a3b2c640888909a6190c344806f1ce239ec1fd89111232163c3d187ab11ce17c43c487610f7613dc1c486db24c122267658c4500d2339462280db01b201b40358069004234a467c810b065e22241ac835304ca0df46958d310532078c0d983091f03463c1104c8180d2320469c4ecb803e005417f813e990301ac00f80151d96056c5fa8e7498d704ec1ab813e98bf007c00a8c6b17ea317a635c06b1d9d317e0ad8e7898ab01a469e4c4581b2032c0ec4bf5865e04fa5e3c92706ca239a402c8050d4d20464088694900b466c4024bc387062eae3b0880690230cbc4084b85970a036406581d901ba01a469c8b5923a2134a5c2c695065e2e142988880970b14ac06c80cb03b22e125cbc35306f52e161f780dd0196008c00a8a3716b20f4c2698f8108023e3a5acc06f00da18a42f04b4787f63bfa547ca371049298e4448810946f01bc0368a278b52177a503c6030c0a176a4ffc2930ff11ade35b821a937f09b41a88266936f077c4d5c2a10435012602480f500fd25b62d8860e8e2b18d42d885da8dcb0acc8d146e3872611122a5c54b06f5027619a8273013a05ac001800f0dc9027638a87130e6e1b8c12c8005013925a629f81708dcb0a4437247fd835a1ff24a1c063036a1bc249bc4e7073a19ea496c05907a20f5427e841e91b706cc0a8486f886a495a2e7c3cb00ae173a436d28f0d21))) (q (q (ReplayFast.packedGroup 6 0x63c23b806d00d2354c08580db01b2017c01081a5033a0d641a98cdb1a46099404180ed035a359414c9009235648246cb40b18dae3112039c06f103a052c8098289103a163c035806f02963b8c0ad80b1006e0fbc06e80cb203a100c80c8599099a113c2338e3f01d201cc36a86df013e063c0ed4289903a01bc80a814b816220742c7806f051220247fc8809101a02c42c7881d190201bc065801502964d0c75e4c81990204941f7806f1d7a393c66a815b01de037406c80cb00de01b402f8fc520be0a4c8af86d30daa1b7c9138cb120cd3356011801508c242a496b83ce996306d499c4c8180de01ac77c48098b1e207405884ef051201bc0368c8102b6042c4048c450b2a32c42018fc31fee418c8af81b5237932c60ad806f00da017c7e390651ff641ac14980f122be06d49214c8180de01ac640480d81622074037904d09de0b1237ac2c107111b5e2cb931289df166462242c599de0ffc2009064851301bc09283ef004600541628289209a0f3c1e885010cea0e8e11c85ca858b0364065828903a20d640378ebd01b6032c16c84bd18890a26095806f01b60364065806b004231140e8859906a60d641328239058a100c77b8faf1c9a0a247f142c580de01ac77d8fb11fca3944144c15b04ea20320a5cebd08ce4132095c0d90196477a058c81d0b1e01bc7b6814b1ed204ac144806f019600540588ceb1f1504ae037806b1d92042c0368f59024a4fc401b83ef00be008c00a8e15010603a416286d70dc2027c22782391ea644c40ef86d50d721bd41d1812b1efe13bc1e746d780de3854074812527e21b5a162c06f1c2a03a40358ec900da3d6409293f1006e063c78682c51eee06cc8ce42c5803e03640c2833300de4cd47b082c504ea08e47a942c580da01bc7ac81e3053203a48ca91768297163c037806b1d92042c0368f59024a20749f880d9003e457c14986d30e621be40a58f7719aa063c1628e151e1a4cd40c28f6106664c0a162c58f103a01bc66a818f00d63b24085812527e201b47ac915f0da61be40a586d90e8a0a4c07780cb002a02b413782c5070a1d846584ceb880610047c384671efd32c60378cb10d353356037806b1d92042c09293f100da3d648af86d50dea1b7c077803707de04ac2778cd51f0e33ac7bf84011f1533ae0378023002a0f3c2278467013e385266ac06f08063e2a640cef708063bea36bc0370dad207603780690b1e360440e8d34911b021c0f186b8903b311403780691b5e16640358d030b2a36c40da881d1b5a11e4640835706620c1c4464c8181b2032c0e8488d80da01bc0348d4f01b60364065805f004207440d2835306b23354132808301da458c6b0481d80d201bc6d685951b6211e40368d4f07de036c06c80cb00be008c00a80210a6a3abc1e7844f03a2063c0d2835306b233541328083007a03b404f8d61277e1b722c7c06f00d240942c7888d1d5235fc80b8ceb190214ac40e501780d2405c6228d32a02f01a41f994149d6b500c29d4d7f911a163c03780691afd3abe03780691d6a3abc6cf4eb59d2636a41f88dc29d5322342c7902500de01a47548d9f1a6a1664757cdad07fa36ca754c0691d5234cc2cc8e931b513aa603483f31d52166469f4ea987e60fc40348dc29aff35fc6c04e9980de01b42ef4e9387ee5062673c3f11b5122366738401111a40947498e990b3201bc7c54e9999ce1004446940c9d27339c20083ff111a507a67ac2770141339e446858f00de339c677d04b0806413a673c06f0b1e2234673940e99db0d4c1bb4ce780de163c44690250b323dfa671c7e30d2122361fd83f907ea163c82c902507ea163c1fd888d0b323e12446c3fb07ea502c2c7d02507de03740658023002a339c2c783cf09fa338c1fc83fb111a3ad2671c06907de008c00a83cf09fa037406593ef19de223697a84cc8b1f0fbc446902519c613f400f8015027e0c0401183d30b1e156c7494ce399ce409467a8ce319da0fec75a85991cf533b60348cef0b323392671ccf50b1e339ca038069089e120c02f8cef08c233b41c787d90ece1dc4215853d0a7e2e5c6714cf599ce01a41fc83f719e91b0e36184aa99cf01bc0348ce71d323aa47578cea9e4f077c1104e99911a40942c7855b07de008c00f801509fa0f4c09f83011d2734f42e54d8b84a6420a69ec06f00d64f0a673d02519ce34f403785991ce1339e812806f1a7a5002446c3ef0b1e01bc01180151b1644d41e783d308c2339c74991a900d201bc80b855b00da3c9c2aa853f048e08444464ce79b160fbc89a80690b1e3a646738069004600541e784611b06113c1c780690906017c3ec87670ee210ac29f91a91a2d3a668128d3d1d3144d6034902500de13f49ff8ce69b1701a489a91a31b1636128d1d13507f24fda89ac06900de36048d19018a0c319e429250258b1e3e3e2ad93129d5b03bc14987a9226a1b4c00180729267007c00a83551f1d163e830940907f23ab42c78933204a4084a0285a2a83b078c3fc50259d5a163c4999061281240941fd8f90a8370a6497f50258b2e5014812541787f60fe483a5409926641840378ebd0b1e24cca04806f0b2e3e228a1c299228550260379066a0c324cc830806f00d243646e35405803e005417f81a3027141862c7893320c24c4a834d15307c1418603485971a753e3e1ac81389b8b) (ReplayFast.packedGroup 6 0x4a5c4f34ff99ff2099a7a9c09b1ea5511e3408a5116522bf41d692d381364b4a75ec09b1d795116853861105721962a21c36521fd510630886aca87f08a42ef543d9a522cd2a1dc78f09ed4b3e98f8ab8a0bf4b3c82f5439888e50de24484950cad46be8d787c6a86b468c223543382c64a52a18c4ed0306154aa17c489088d50b624e865ea8570db43585429824e2612a13c49f103950962f49062a8470b9c97e51f1a3e22cd2a10c3990922111aa0fcb2d1fc62ccaa0cc419009e107a8f1d1e3100d505e308912ca82b43ac58d540f8b4e4562a06cae120c62b7aa05c12f006150262f285e915dd501e2f285e9142d5016226848908e13be6048803102723be2a01c0e106fd50060c380e108994ffe2f285e718794a861e392a0a7ef19f433f8b2ca7e308042ce53a787764e9c0898504a7df12942c853bf86be4c5a491c0211245239e01088e6a76f0d9498b53a787764d9e09c8504a6c311349a6c0e102b14d0e015802d04da038c226524f81be0384927533983860df20a5c14b07114cde016801d027d4cd62738030a6670ae41c4517da2fa1f5a98cc4bd0b354c3628e93038cea176a97cc68706ca1a9296bc2290bc1498e1ce844ca4b71254158924ea3470e748d14ff9854a3fe2927c26d005e1132921c6750a39489e2f5868aa4130ef49ed5205838204640c351f186ca2aca8f2c3a127b5477e3c98aeca37b4a3c3eb51ab820a134a8d4c49d0511468e1c985c8a33b179432749178bca245a8cdc7dd0d21465624a9191926e11328b3c685269d458e27481110a49427e84f914ca2bf1f44326514d89b2464289ac03105de340e274867a99df33bc681513189d205542925113991a157c64150eb8abe4ee2873d0ef0f411a3e093868ea1b312f476150cf81be076226ac4d50d2142de8f1879090071f0c40186a4a13712ec1de841aa11f19f43408b0ea0f706e4072506b879211c2833c6110cb1418e87d905f8fba4422826d27d032522060108880a04b08342e8501d841a172a80bc2b10cb540561f485e0a0271c6c0c9491180422442804c5e727cd3fee252881c9ff30ac432c47198b221c640c94ff785a6197a7f2d1570d493f8e33f8fc78b4e4b127e2c6830d0a2ae27e1d0891571027614a809c9f6319f493e4f9d835e4022710cf9d1c413ebe07992f89f1f019499b4e5b81e2396a7c5c1b5219d3e1e242924e9c9b19dc7264d33893a34ca67ac03f19e92236032888c9d270fec7494969836225a27c2c2a926653dfe08791e484b30a6c12c47eb88fa1faa3f4c1b70fd11f6603387d88dc3071437046e5838e1b92664c0ef19913db61b2910a9ed3072c8f847cd81d21f322a5c1c50a950a0e15782829ec318048754f59855a426a7a9d09304f93bee224844709be3be61c985049def08fc32d4ee38a52491a764c4a30b113af693e81949d5f05ec6404ea9a61a1a4a13dd09304f53946173831e9c9f14b42cd4e4d869a0d448754e3f81ee453270ac6770bbd36be98c86909aff03bc35b4d698cf20c8a6b2c0fb01651ade93186b69aaf126c0e586ab0b09354e2bd92949a9f015c0a04d39875a170a69bd3671e6534d69a68f129a670fe41624d2b8b52176a677ccef21b1340e6e38cefa82e3af2675c51b0645152e090854a99bf077c14f822099ab03d492d4cb1809642da640c4df0aa52d1e076847b0e492a3e33d91e1104716d401841ed83da439a3bfc6ad06f91b86249854d0b09163e08c916689df16dc21d8606825b0a54079864b0efd02c602a80ac80e7021408781ad226d0116022812c80830e2c23b80410dc2454c1ec402180d601cc01080b109de0fec78044ef80d601a468440b1816231140358069004201cc67c806b07f20fec77f83fb00d613bc76840b1804201cc058858f07f616640358ed08b1f02c42cc806b00d2008467c40b180d6008403480b1276e341a058c073004201ac1fc8b46804301cc2c783f507f20fec0109059016213bc2c7807307f60fd40108f848b1f0084058858f00e601a45478c81093a16644114c8180423aba411c82307e634ca547c12507de3ad4094812b9d32156c69e405f89b213c2010c021016201cc2c7805f07de008c00a812b146e0f42095c3ef02b604ac27c812501ba032c037806b00d2113c9cd8525188a34e423084d31a5634da095c023002a04aa411c0691b8613bc69f405f8162017c29580b100be00841d0806f00d6207c29788230252156c29284d709e21e24444c7a30b21017e1f78023002a017c095ca3707a5017e010805f10460a24547405f80be163a04fc6a3211e1f5a010c02100e6027c03983f707f201a40958cde90431c9c10d409f87f24d82010d3a70b1e01cc058802100bf04949cd4021807a0fbc1fc8023002a0f3c8cd844f01da020c1fb847701b60364065806d00d2017c01093611aae165490281b503a2063c1ac8353013e099436e93bf1ad120768898590901b18842f0428386820a0a404d1770e6e4d12381c30725ed02c6404858f0162056c03983f5021604947c7880d273615a440f882109b213c43c390ef0a82150c23e838f035a05344448702901b01cc1fd907a90133e3c40480b10b1e056c094882c901320242c780b102b6208a404c07301620fec1fc86d78d220a263f287a70b21076e1c4859102971e9c3af40b180e601a42c78d3b016236fc06c80cb03a2)) (q (ReplayFast.packedGroup 6 0x8c42f054398bbe1254a11c2b50c81507e308864ea82b16a42e650fda1fa0e22515c4dd1455324e64985e50bd630ca649cc930bd230eaa06c6830d0a2e6aa01c1590a490e762f4934e8047008c86c839c8047008c59993ed280319f4a1e53ad893e4f629d3c48928694cce1e285c89f633ec40c952c18b5e1722948c67f1449008e1ce802321b314ac3494a2b8a561472011c023145643640118423252250ec9fb92c116594a4686c8b2500462ceca1d93f72829464e2da867aa1d7014407c80aca1b34fb41a9839d004628ac33e8423287643ac8968fe30c2209348c9929109c2436422680e328054a461ce8657091242a42268505235f00b400e8138a327108c0118a2b287643ac33e912d235e1224226839b284543ae33e8b15165e43ac58f516f8cfa4c7c5ca5119893e162286cc67909c2138ca00834ca13f45bc3eb4efb893e464a757c09b03291ce62d782050b95008e0118739073a224e1e293da8e7350e4011445d8b5e081c2e54023873a3abc1a884df0aa6008c0b1842314a627ac59693f70fe61fd4a0f87b10e3a064c0ca812504ea14141d085c2804719f41ce84df0aa63abc01189e50fe61f7c9f689ed0d06117439c89db0bd21a2a22ec4230cfa44b430894210bc219f4114945480470d441ce8eaf09be154c0c094310666108c011845d0e722b3c56c85e90cfa44b430886ad28191ce61dd93a709761414028847088bb19f426f855303023abc21187f30fbe117439c912d0c221ab444984bd0cba4a242cf4893a5522c9a39ccb1f097a4a4222ec67d0fea1c743f987b10fbe137c2a98163286202442118193024a14141d083c70776422422e912d27ca184488c85e90d5a2bca22ec89315620b9c54740238cfa058c321842300461fcc3fa87b10e3a1df486c845d032a064c84f8125225a3f8c2828efb053a0e8423991190b86187c39c92fe88bb2b4422e8a4280474ccc223802f0046007477c533381a212240e8859ea1b3293457c845d813611740cb83a1024a141284fcafb0136293a71fc3851756442a511c4df08b7016c02b8504873b288c585845b2876288c22d8b090cfe4374211839c981f468c2254a3b85ce0d3219fc33f0cf5288e9f68a228f6b4f949d687b4945b1a0487d4a25a1924f92511c45b1456116c51190d9084628ec1a98681145a427c5124a3b86a628ea51ac3ad0756303a515c3511c7d288e86c845b06a250ec71f842306a6288c99989d894471a045158a35213e288aa1bc05b07a5509626c878aa29b08a472850d988b650ec86c4e3fa86e38fc25e8448a1b3509422d835121b138fea1b8e3f089143663408423162e2cd4a2387ed21de453459084bd1c7f167ca1b844d1c7e4362a34c1271331509622d868121ba108c3f990f7287650941ced12d0c22195c244844d073a176a71fc01d1c7d519e33b85daa877468ca1b844ca84b063c58a84d927e613ca960d44122594ac63dc876ca13750ec3da49cd86e21ac222dc45b1223354c1a186b08e470b5c32f445b88b6509494b89de88b72734a12809106a2116ca18909b122210e487c92b108c2172433a867704261c8a958c91121f2063c32f8287258211c287cc5d10b960f2495849cda84a116c87c84bd08462b4c58589cd161143e6a12842321f1518e24e9462a1f32c2c5848b070cfe44b430890f8a23318443fa87a70d361d842c893b9093a1a8488c865aa2ff45fc32f546597864be284dc353213551261fe8e7aa84b50942729295068a4dc284dc3bd097611c42e486c70cee426c0379448a5830f24960543f8b5250faa24c3bd08e217242e8867500a61c8aa14c0df03a127362d389cc8f171a043c55425a85250941a989d8a84b50a4a249425285251942119332a8cb4a5c3408a33146a1a6c3b093bb27a627d2a31c3890572197aa12d429289250a422d8423284951563f987df21120d4c4ea52cf8d024b3aa12d42528a9273632b865f0c220ae44e654258d020d4c4f6912d284a1844a2d89daa8ab0d4c4f25429a852116aa25c4bd0b3d51163c8870b02c150a63409429166a43ec3ff944b15662b6c8f8944525f1512e59486810d361d84a2593bb1665512ea128aed23e60ae41c48adaa84b1a04a1254298846512ca2a94630d02108c89687f30c2243dca2d8acf075650a427b546388462b64a2ad33328a9518633c834ca8ab1a045978ab106ca51528dcc2d72371517e3508ab8a8bb0fa428e544ba8962b64a2e93bb15bd51762118681225a1fcc30887b128b62b3c2f493e6a897108ca2593338d0244b434d86110ec24ccc32c545b8976195aa2cc4bd0cad43e687c881ca897512c9dd8b2ca8971a243408b2f1a522cb28d7c6110cad3f1e29c869295eb474457649cda35e17da22dc353139a277c4e68b0b287227341a8842314922bd4584809b0cfe44b43fa86110efa116a4e6c35306a2512c4e64d398c224be24e6d421139a34e48d1844709121254a2c4d398846279c4ee89e5075a1a043fa87f31f8e1df43d8845d04ea34e2a25c3512896108ca1c9446a8b3504c2f0822d0cb5515e0fc9412a897512ca1cd1a32871515687f8ad8a8a7026c22e54518d2a513e1198658a8970d44a25544d8986195aa25d44b084650843408091225a184432b85e10cb21224083844723420e6c0c08552a8971a0457d8a4f01361a6c38f9433032950b615c942ca893) (q (ReplayFast.packedGroup 6 0x6fc0d450e1a1c24f6aac5c1a92af2562aaccc4d909e9565e1b190a6ab1706a45c28163132e266495487dd0fce562c3b083832a0a266e1b1899aa1c34384a0985a90452177c1099200a1c343841a99413042608141e7959585e24782ac9c5510aae495c0e280e4ab231884316826ca19f033c867558f80b204faaadd35d2ab600c2ab3d567180d56360de81a8aaeb032c06e84ccaae72c1c02f8b129fab0b7c97e427984a609e27d3c569252934be7d38e4304ea3f525c2cb851a5d55c61dc84e10a0954d63108608a01f18442ad86a89f9f5534ab8956f03ce55ca7d0c5ab0c423e7e3048f979eb21772711ce231f3e09cc7cb4f99aa6a2d6c8078bac9f2b38847e58e2b04ee3e52717c0912ae938967128fcf1c7209d47d04e259c4a09c413b8e2e9c4b38941398f9894af0d941b18a56ab171d3455d916d154956261af8ab8ab0f19f487e552782f2549aac2c2a504d1560e29d851cab030a941558608aaff16aca09862126561822a60c0cd298155f67f68e3d04ee3e92abdc1e704d555e60e0811902b155de0e1837a903755b440d5575872600c2ab9c0e304c955b6ab68e76aae316ac304860d0c4a55be8d18444aadb3b340ad8d3aaa9f553c529556b87361112ab4c4bd25bd559e5ec835f174155960e5858501c60df2ab1c363070955362d592b70c1a079caa6556185be0c7aaafc2df0cf52d565a9855f16a955762748122aab713b40bc9559294a155aaacc5510aa6111c0bc90caaaaf05d42a955438cbe550c32c55558072396aa9dd5410cf532265a4953a98bb2e8464f8c5d191210a47724b4186c62cf23edc6830fae027c3ed855b211a49545a055538f7a17e2aa8c0cf019a0df2aa7cacb04a62ccaaa6c60d0c4e0992aa5c2e305ca00c2aa0c2e92a81479e02a91e6aa930c4433d55478a1a19ea7bfc3351efd55162b9859eaa87123c266554185d600c2848c683212154fe7f49047066a3d2a04fc683013d3ab60328eacaa7b19a4278553b975a0dac5ad4c4f971e313c7724c8f893e1642353c3630d4e455c19d4c4f991e313c2148c78aa7305cc072553789d20bac33d4b418d4a2d043514fe5a10e00c409785009687355c2c281c9064d2d0697c83631686157c5a04ba586c63f9419d49af86be26ba5a8cba506d62d425a4c36506c62d22a9acbf70abe2fe2a99cc41093e316aa98c115022e19eaa97c0d101c20762807c36b201d54b60ec81a8aa5716ac80e552989424b82a8fc49f2a3d52ce2af94b2aa4f13b42a9552582ae1492a91caa52a430dac55d4aff95fe127c577551f874e4152a8ec4d308e1546e24e9352aa330b0433f90fcaa2f11b47618433218d54561d58a24aa27148491d851c973f1a0c3428b9eaa23033c066837eaa1f2cdc2f38af0aa1b169c2fb550b84924c9c121550987d214b420e55078a5a5382935d26b0fe554161b28382aa0719fc48b55018ae24fb29d8c52d27614ed62b893b524794ace2b592b2a82f19fca0b91d4a2bf1ebc8af53b58a5e4ed42ce81cf23f553fe5d586a4a3c70d948f192f8a9fb0d9498e54fb8ff64be2a7cc3ad29f10dbe1b786310d5d53e61d58c0a895f12fc25780e4a69b52e49a654f78cfe4ee2a7ac5e9159d53ce1f585daa9e319ec411c5b310451cb61dd872ca93b16d4a4e54ef876a1412a76c67f263d338e67185c0a9d7156c9dc54e98a524afaa73c35d21fd5396101820f0061538e11485b307ca177aa70c3e90831537e39e875aa94f139c97e51298c26529c89485f8a9bb18a49f686592442195a935c7b124d6199c2e04ce38f66338a84bd0970d2120261488808a72703cc3248297223d47b616b84c70cb5425e84b93928f5b47b43d6546586ca184ca324bc385822f0aa6dc55b22b953663d887a4a9af14ac95f52f3a5e61a9aa6ac3e925ad534e251881ca9a30d7498e54cfa1f61d6c37a54cd8cfe43ea401c8032997169c2fc470b8e161eaaa0fc2c1263a43ec1ae87d1283e1abaa64c4a50bce4f7c8af53758cfe3fea864c6c50b4e4dd22e1d0c90b85531e2148458a81f19fca0747b5875a1ed2a62c51f0a42125c2c254c389421162848d0910fad530607084cc9d5316a475454bf8c22156c35654bd8d022072a5dc2c126a6429c9e4c6112791441e21191069ca308a41948e50a973124c22454b789ce19ea98dc6132635418e33e90628fa70b043e9535385824d4aa5ac32f0d2952ce1d3849f2963441402f54af8ab651061ae86b0898b10a426285450cda156ca2085f6a95b0e9c3c554ab8c264be29f4c53127d152a6160864ea94f184c34386a2a94b124c22354a38b52526aa50c62f096a195aa4fc3e9083d527611185dea8f7079ca3d549b87d2176aa4cc55b0d61525e2d493caa92b156c9f65493803600bc1e75491809e0912a47c2130ba152362bd9296a0d702a4835548b803a02a41e49404a26744cc28f535f8116024406480d726bd522625184a515c5521e22494858926125435654238bbe508c2ed5483966217ac57642ef95d217ac59142ed85da0bbc018534da1ba11249a68524a90312948425405a80a11baa3fc46f01f6134aa3ec2c1070551ee1528266a8f31fb487784c4a8ef0e4c22354758c264ff2a39c2ed0b5e19eaa38c22f0d2951be2f58690a8db1fec351546b8ff64ff2a2ac2290b521772a23cbc30d494c6e98d9108a87b4be41b28bc2a877) (ReplayFast.packedGroup 6 0x3aa4356561b878a13faa96c49b2a59586631986acac2f160c358505f874e17a482f56158c661772b09c4e52ad558461ea853307a1583e0d68cf8ac1b1ab491086aeac17137495f84ff00b2436a3d6c4d90b4e0eb42df84290f5958269cd85272c0f016427f560586d60b7419b5603893657b2af7c681131554d62d895349c1f57bc70756018226045c2a955ff8c42497aafec08f056254e2afdc29f043d451614f9144abf35274ae48030abef121435b4a4784ea115452355f581d201d29e9c2b104d9443e841835f221d2eae5d593d2abe7166c082859cabe314d43494f0b8bca2892709cf0b0322384aaf7c1911e0d3c5e0c88f1690d3210c434827526ed57b615b8640abd7043c0b655e9a68e09926c4c53f1b1136c66d8853f1b55579e29e8186abcb4d1c87455e38d56178aa3bc48928ed578604d897eabaf0064aeb55df85ba0ce2aeec1c50309576e29385a2abb3021c0428dfaabaf00b41e85595805e00b4aca55d5809604faae9c0fd03b157464db872f0f7617baae7d26707b25736006888d80221fe2410c88d1041572e21e8556ab8f15ac2a94a8988ea12a2543c07d083d297602d8214948f291c42dc85b296a2a2a42dc85b14b929e61b2909094bb4c8452e485f824e13da42dc85b15160cac34a485b86520b7c42d885f04520c7c19181c71dd22a1c2f285e9151229e4a7195c702aa5392ae4c5b307d6177aae3c34f04860b3ca6e837ca4d719fc93547918f221e243b087a32b8b0e24a168590a88b511427b55c38d5a15ecae0c493088956fe33c851eab7b08a4addc5b10bb956e684384feab6f110c2a855b589d21482a20c05b1c5d4b9e23192e6a2ef15ec92a50c9a1f64ee43ad855b28820e12711c24d04ea388a6bfc67f21911afe1498d7e818306e40c240a3871e11f40338089035a1bcc37587790e661b7c215917702ca028a023c38d008e1afa009c0c5018202f4009518d80c24632ad9c47d071e0f62ad8c26904ca07d430355af836a0542057c0fb0912118c057801d088956b62d58608ab57188c32c55a98c461822a4cd4990b15569e10a8244ab4b03bc03a53cf8ab6162a93fc35d2b393b3e2d8927e98ab01ac62a8e7902b63b3a4afc95f064d338e211860692bf0d748ad495b87ea41624abc74d0671253e037806b09ca15ec29249199232256c037806d00d2178474c8a370c22169469e894f0ab6257c4ab85e519c61a440fc87e3048a1b349e74d3f82b634faad1c06d00d619dc19149198252156c01089190a624c4aad0c2dd06be0c2aacfc623256d5676037806d00d6177c33b8326ab370e8424e841a92bf01bc03685e116b2184404f895eab170f049ed46c183be1b0466f4faf852e3eba92dc60324b533d60758cf4a423018c9084425811210929ccc08927314cbe1c9932eaaeb12f4310844687af1a041eb556d824e4aaaab4c6ad056e1ac2ab2c20d2825556e025807eaab318fc3575545a9ba4392aa1c5770b3d54e6082916aa5274a3c345462f8c5e4a4a38dc4d9024e13cc38d911aaa5b0aac99653a98ad6167a774c5a927513a5e74b8d8702b63ba2a90c55f2215531602a80590351523e06780d10c81438606f80e10c8123263048f590bc5206e1ab83590fb6206c1a984bd0cbe195c15c861121c2239c4918021124e2324341934b86c6511a870c7db103612f432f82d722fe195c9ca90e10ade43ce24a859f034a11b2870d28b2a8a039240dc7db189e1ce440d83c516aa172433a8505025e3cac44080309e57022c048846e90371f6c627853b1e56007c034806b0196036409f81d90042206a795cf2b27b53f4e04680910aad3cae2d48f2a9f430554a084f7f85ae090a795cf2b0fb61ce462783b721c213b40bc8557086a11848bf9527004a15f49a54f2b86a61ce47d0826b21e6172c3ed8c4f076e438429d818f09d23cac08d867a9e5713a4012851f298a559406681bf264e19eca9895412ada0cc47958fd31dd23dfc8064321864208bc193534b8e460392879c7390fb6313c1db90e1024204640b9853b29893e861a98fa0a1c300c4ac78fcf811a022c06480d32a593e66046809101a647249e04cbd866a14fc4694c5d87da18ac2ed4c4f8792523a607c0a708d92e5e38891470ff91f6e1ac87da96ab16b41dc85c8813b03ac04e47db8e720d4c87087db16924f6c2d48fa107722d5432c865f0c2218ac31684c92ad250d45cb8c0f034616742ad8c4f1d323f92627c8a3013e22a2607c73916924f6c1dc865f0cb218ac31684c92ad24afc5cbc4f909fa164c2cc9559035256740468b972a712d5687093db07722d243ed873916aa303c4408fe4981f0324aa14b5596aa18ac9ed90e109fa13e43ed83b90b522d2439c865f2a8655d496f9197019200c487981a896ab1f6c32c4b498796523a3edd0e1282608e43ed92bf03463dc23edd0e10a4e4f6c87084fd282608e4116823b040a0b5c9a583cb077216a47e782cf05720d4c74c85dd2ab6177c3088c0f0a1e144cac581d9037a566c3ed8c5d1f322d2465e90a68fb719f43ed8c4f15e64e9440e8685093e2dda3edc09f21221f6ca908b54ab1706a4ac59339064956762cc859303524a640468b970061566e192822d0b9619dc190554d8a4e13fa7e7c2cf05ae43841a985ab0b92172c1dc83cb269608147e7954d088222049c18fe51c5e039427e952702f2))))) (q (q (q (ReplayFast.packedGroup 6 0xf4c2c9829d1abd05363ec93830122022c0148017011a0cd46638d1f029a3f1c34983d30b26346c14ec46b1d260a72428c7d901ae034c048808d23924e0c0488029002e023c0468fc70d260f4c2ab85930cf23a4c1a688ca8fb3035c069922d0b09025e0fe8695270220840458025011e023404b8cdd1a4a359c19a829b0fb21d9c399870f25fe4c2c6a4818f0322452c67947d9812236ec1c7847d07c1025e0d980910052005c047808d0906025c68f8d63066a0a6c3ec83e107be0e2c1f78da114560f4a3ecc091011e358c0458cd70906019c040876722a61ccc8aa92ff01d6351c11c8d72812f022c04687d90ece1c3c4288097198e0cd4087896890a31f643b5879b219a120c0d9808f011a344c087853f0ffa33241b58566812f1f648a984830366019c06b80d50102023414d809722aa03ac0768d151a4208cc92585e0904302440458081011e02346698d931a3235744108cff012e3662410c0911b26022c6698029002e05347e395f10d260f4c2c98e931b1e11ac14ec4551219053604880d701a602348e44097835a043c1c7847d0a7e3e2c3ec93410ece1dac3878771219a25a40b6842b029a095412b8097013248420fec32d101100fe0098d710122023c0468977007e28ec4708229120a0d8c6c98d5d1a9a11f41c78ef1228500fe14e801312ee35c445e890506ca02446c9838f08fa023c6ae808b19a60f843b3876d0e4244bc8a18d4d045e08cc6a28e21007e07840fe429d802625dc40488bd120a0d946be40139ae23604009829c901308a42ef86b98cee0c7a2fbc29903c600fc410429da1ca0a7434a832f112a22742f391d111090a764b2896f114625cc2f389050bee0ca414e45f7811a0d3c47080670122022c040808f117a4e041af8cd31b26346467f8d5d08fa0e3c087825304ae0f64438876704121ae401f8d44853b0354064822906aa0b6412440139b02004c34a896f0122023c6ad8d83053a17d46c6429d802602446c1808d1a2e1a5435593c11b122522009cd710bee338434e806701aa034c0648025011e02344048013065a0ddc4288333045e08cc0ac8cd90d560d4c0e8829d1a2635646b5960f052e33d214ec1e11a1e352c6a1960f053a33d6323939899b3003c0468cc903c2343c4078d489993023c0468d131ace203e3ec91ad12d1202634988510466034c0458809199e332407986ed19b1202607580ed1aea1bb4696401399c20e3c23e806701a6022c012808f011a20246898ccd19ea004c35585e11ad608bc6a08233007e05646ac8cfb052e01ca009c08f19c220240468d1319ea022c666838f08fa019c069802527da203c1178d41007e05640098cfa99eb0c1c18983150bc233ec355810f1f16359a404cce1071e11f440488518bc218a4407c0d501a6032400b8027065e0cb41bb835105b2569a404c06701aa034c0458025011e0234189822f06ee08cc0ac828d101234546678d4319fa00fc009c10f002601ca404c08b101209cc1388cca9013034c012815906660324407885110120d4c0a481d119f1338634980d501a603240488ce119ea0c4c91b837699eb023c0488d63011a347c0408d510bc20a640f186ab242e36ea670c0910116335c06980ed24ba1bb46db45f79b0235c4048808b0102023c046896512de169c67086110d5618a44b985e719ea347c66b8d630bee36ec3df81b109061f446bc8d510532078c3fc80eb01da19426bcc0910116023c11782331c464dfa67acd8112de338435593c11292022c23e838f07b21d9c3b686df225e36ac8a184291b6214fc66e8d55045e08cc6a48cf51af136c6045808d1a22331c11782331a1e33d468a4dab8122023c0468d131ace14fcb204ce18116023c2f0822f04660a344388dab19c217d46bdcccd1a8209dc6ac4ce199c235ec13b8d4a9b570244045808f19ae388c6b14d818b6258726b8d3f51b02023468e808f1ac203540648db11b6a36ac35586291b2225cc19a88e106a2241416c8871058235c26dacdb11b6a023468e808f1ac2584447096472c930cd46c85611ac220b8445156118cf616c4b08896e9b6b035406986750cf236ac2ef8db50d5659226dac08d1a3a023c6b08d91069a36d2b24c31306fd591e06a80d306f936d619a88e09b57023c6b080911b5636d42ed85f50b6225bab21c09101164e3c4a48429125e12e42365611811e35840488dab0bea36d44b280d701aa590c90f93952c2224bcb2289250752367a9fac0d3019248b49fa56458052005c49783d508524e0c4a456118052005c2619395083e584420d564381ae034c048808d239236c60468d1d012236c2b20c9492c7f13942ac4db18aaa36c44a4563d805e00b4178559184520b4c1228049051a197c32c81012b22006c03f563b805a13acaeec5572bba1542b1cc08f01220e92103c5af040e4aeab1bc57b0d5953fe1b194ff2ac5053e085814ea2a3118c07d8489099d3bc68a883e081eb107420f80f508cf119c778563583ce5102949c685252549162c09244ac6718449fe46318c621962b18d52d0cad58be316865881eb03ec07a841e9f7316c43044eeb9f723bac1849010ac5b16c431986088d1b19fc346562ba77616c431996192c2a1824357822706824892b14c50f0bc1589ea988030ac4b4d1c1335623a7920e0ab10c5b12c3f0fa4b0ec6330bb547fe00d91fe9d53) (ReplayFast.packedGroup 6 0x354069816d06fe0ddc349930f0a160cfa0b6c095002e009409d814d019201fca5a938901a6075c014801302da0b4c34a823919ca504c1e984551e56481c21591a504b105b604a8017004a04ec06494b5271203b406981d700260354048808d05b20d44349850b0a1e1564048808d1cda39e47328cbd1ce503b606980c903ae03b20a6c3e90025025e13a82731cf902569168097012a21c40a69395125e023ca9a896f11c2094c0b6894908525404470890501aa034c048808f12ee0df41b18fda83fb04e49cd416d811a3e9a074c2d30cb1025e06a80d302da07f4074921d12de24144b980d501920244047809711c217dc128801307d21aa239dc67f22591aa635480128bef4e3c4a480e9012e2384009921d12de25cc2fb96430d5324942f391d512ca174c80e45f7920a25cc06a80c9011e023443882d90582094c78c816510960d5c451416d81d24874482808f011a28ec470923d02d9094643882d90582094c7e6416d92de25cc06b80d5012202344bb86410c260d8c660903f1e6e1fec309808d0d5214fc7d3894881d322f40b69639049e259430886330cfe03a44bb416d92e6004c06a80c907d224942f389650b524074438890505b20b040b6923d22560d7449d8681263905b6482896f117a25cc06b80d501a625dc320837f0c260d947fa40e9a9f62412009c16d296a004a039c073121622c2039c73706be230a009c16d069e004c038808b011e23842fb88bd00e60d544388775120a0d7c127896f04a603a4715424f8122023c4b640e9806a03a4048808f1fb649947ec4073802601c40b685f7069e0d549c088bd11c2018406a80c90122022c047808d10e21dd4482835f0e7625cc16c82c11e3e3f2c7f78e371fe23b74128824f08fa0e3c074803500e51cee308808f2a6a18a44b7897704a658148ab92f88bef0d3c470832904520d542f085df0492091c43886110b4a16c415c81f912de09e412995530e7505b6009816d1145117e04d845e84ab056c748416d81a600940b680c9002e17dc09c81d104aa023473245f7804a022c00b808d0bed1cde1b18365115905b60458025002e02340b685f78bee06a486c813e8bef034c0649314858b0fec162416d81a603240e8816d04ab43649c4416d802e009409c80910116023441c80eb239e022c6e780e9006a4992076c08f1cd1026646982531281004e04c943f002502660098099282608b451340eb9e1a39c204cc013013203540698377069e147445140a39af6028c6658271199d028e13982751a85026600996390122022c040808f011a03b43b9880b117a25bc4828737270223842fb835f1a3235746698d931ade33fc12a825304ae03ac23e838f035a043c05180c7226e10a4389809902d91cdeb1c808b011e0d4439b8871282608bc6ad8cd104e635b23b9c51d002517de047808d1ac2592468e451d8b52177ca389412828f08bc51340ed944e08c4a094013802603b40a34209829a23820a3c0d3004a056428e882f117a0244045808f011a1ddc10482b9047608d411f8e151dca0d3448288e106be443c8038ee11c7a3ed47d2838f028e17da104c51d12ca1ddc3b989730116023c3ec828d0412228a3ecc8bd0116023c438814d11c224141af82c11f963fb411e8e208eef05343bac0d501a60dda3b9c08f117a022c872890512ee0d943b9823504620a347ca88708ee719fc2f0861129f51cde2f0808d1c9a177a28ec0170192474403f4517802e032403f80d3011602340d491b72ba51156045808d0352024473f8ea30b7a21a46f0442b81164c8c12c436d84e2375a14ecdd10b7a377212cc091011611ac0478e811d12378c5238ea481db4eec00980ed04b2228c19482292ac1096606a80d303fb0df40a6c34f114503b607693bb10120ca445140eda7762594048808b011a08a42f085df0c521aac33a89730ab2179c4a489250a3a14a420b84151276509423583ad125d025e047808d06da28ea04ac355114500fe048808f0c19004e0a68097012a05149e185df007e004c06a80d301d90536009803f01aa034c048808d0aae19d42ef80ed84520dfa04ac09526ba025e0a680131ae2035c0698029002e16143ec816f012e14b42c983d31d26249204bc96501da025a0b7c4dd0a4e14820a6c01301ae034c01485170a224d742c287d912ca03b404b84ff257e24b48568d3a81db4e544b985e7124a12e420f409792762594014801707aa24bc1d68da4812b00fc0098091011e023404a8d131ac633ec6b3853f01d9025604a8013007e0354069809706fe024418a8d82812f004c01f8d71012e03b606a80d306fe02440468315063a177c33a85590d2a252204bc38f08fa0354069808d07c21db4897837f060e0c748918d110a7e355204acd711a160244682838f011a33dc241853f0116331404b84310856113c22a80952c8a340204bc48320d21dca04ac0911a0a022c6628029002e113c22a8d0107a214dc1ea403f802635c40338091011602040148017011e023401f81fd270220840a68ebf012e33dc6628cfb1a16341429f829b09060e3c0768d07012a10ac22784550d26340420883d0812b0a6c29f83350eee1dd43bc87370e261bcc4b4816f012a003c12c40ed80ce03b489e414d83fa4e0441080d701a6024404687d9270621440a691c9011e02446b1808b199a00a400b8fc70d26)) (q (ReplayFast.packedGroup 6 0x4ecc2609250917b06ac6e791d3023237340d881af1bce376c8fd80cf2a220ddc2b8835303a922ee2898de49163004c32286471bc6375c15487d4915b0e2c24283e0913b0d041ac90e8910f1ff48c2930a90d70b5c32f8101049521a65ca8bff06be2f4a431c86316ae0dac5d4486386ca0d8c5a2485b8a1619ea42ac85514b229a41b58a7690ab295c533835f14e1214641d89af136520ee41d89a4909f3224ab34849909209d41388df0909337b41398ed4908b055c28f48439c1e39aa0a0c059028111462288a889083070c091483f87260f4a41ec6212b7520ee4cd899c905f51a44f6480d8d2620bc287880c9067161407680e4905f1a54310944e9057047c0c248278202556a40bc365168120265bf8bcb06be2fca400d5810ff7189c32c414b8296162a3dbc80100bd1cde07f872d809e01fa2fbc3f919cd0966287869283af4b6c1e641a3803600bc1e9416d8cfa429a0a6c2290491026616e835f269101ce2518590807f00fc33a8fd28027022c04681a302da58e404c80130bee223c44c814d035220e42d49377203a094c42740138132004c1a788d306ae20ec03988c6802702640d18013111e21ec9c18353271220e439b887e8133009400b853d03ae17dc43d8dc50131075e29e81d70bee02660d1808b011a06a40b696390132096435445f79dd205b228bc2c1221d075e04c81d70a2e22741ab88488a2f075c0b68013004a005c2f58c6b0a2e562c4424517826a20f4104c211078250520ebc12502ca3ec4009416d813205b428b87b7069e075c00985f70bca1cb44248165034619f410490fb0eb64d8c1c2832906be22ea396c3570f6d17de04c816d0a2e1edc0d180130cfa022c04685f7108606a4092813526aa1cb22fbc0130132258c33e90fb0eb61fec404812504120e242fb880b8c962072404c0130cfa02643db834f03ae05b40e985168ff7004c33e809902da145c3fa878f104e1cb43ecc4d9024e13ca0b6c0990f6e0d3c0eb81a30026022c0469383029a06a439687d90bca210c0b688268fb3022c046814d035220ac0b688488f6f0264009889d0bca2252396c0131272179449a409981320d5c0d1808b011a02640d4814d002619f40128017111e0d6409f884f06a621ec43f87d91132094c36287ed0f861bf484188770e5a225419f888721321dce30894548e5b1f6444c8013012217a49c288850e5a221a39bc14d2706222c40986890cfa023c0468e6b066205b443d94e7147505b60a693770666053406a80d3011602340938e65066a38449b6837c80e7068c1a7814d00e64e0c4688817024e0ca47354073829a0354069837726d21cdc039936d11c901ce0a680d501a60ddc9b4936d00e502669ae81a302da1dcc3db87d9069e004c33e8091011a0d54419809910b621ac428886281330264047808d1252233440487fa8133022c046809b013220bc40588d88133022c0478098905f026c048808b105d20ce420883b108620fc42288330b4e10a412992c48fb3023ca9a47b782da068c0128017011e04e4a9a86a88ee705b40d18025002e58e43b981390d511dceb1c816d03460244047834f06aa1edc3b9834f0346024404687d910b621ac428c855104310a40b28f0e8fb30d3c0d1809101161f64404809b10422364417c4291c2d20860d1808b011a202e0b28df690132334129892a8fb30d3c047808d0fb223343fdc1651e091f66048808b011e023404d8e2d1bf610a40b288d88f6f0d3c045808f108224a4431809b013302647064773907620fc42288330852094c7b146a9911e20e4443889908521aa20b6c1a300261a240458025002e02349ca8773107204e43bb87b7112a0cfc29d84bb02d91ede00980910bd22214396888b27124e323b9c091011611b4009939509761dcc24e867d10391dde69a8e768ee7004c48d85e91dd2254a354c091011602348e78f0e8bef4e6c4a9433f878a3caa12cc013113a17942f58895241222120d1c1a304b2004c44e85e5112a16a480e884f10fe0b0419f45178026251c2f2893e88ab0fa4a1f41a381a603240ec82590026068c15c833f8cfa43f443f41a381a603240e8833f04b2005c01381a306b208520d1c0d3019207440d180d30192074412c85170496004c344833104520912215c5330a010cfe19f825908561d6c43f93a3070910ae3648012867f034c06481d1272a09649ae80130d1219f43ed91b705724f6c1d083c121fa23cca1288ec84b3034c064932484a319a49d24209802623e42f2890083af004c46b85e511bd074e93e911a812b2eac7b64013802602549c3414da706009400b8c6a812b004c04a884b06ae004c45140958a7a004c04a895d01ae034c064808b004a005c046818f03a608244b7814d12ee16142af8e1d1e2a06440b281d71cf10826009809501a603240c781d3011e02341048f0511460d3c470825306aa21c2104c1650411075e470834f027105b6048808b077a11aa0a6c633049d03b606b8f9880271a5404a80c90026005c06981d9011602340d480250d2614ac5fa4013a1b24eec00b802502760534064807f00260254045802702da075c32186930d2a142c197938901da19642ec85d3048a19ec1788351109e08542dd85ed0f6e44fc8a18e8304e6374a0ebc0d30192075c06b84d3296a005c012813b019201fc9c48ce51cea100c442416d8026) (q (ReplayFast.packedGroup 6 0x3c60788720817302e439040ef83fe373a05ccde90f76374c05c81d71b9e06ec6e581bd1bb60e2c6ef80ef1bae038406682a31bca37ac20585990bdb1954269438b86120fec8a280112419075e05c87bb1ba606ac0eb8ddf07f6573c14f894083af1eec6e985ed1bce02e40d581d71bc202246f2838b1bb63e3c39486d50a26372a36ac29f0612088400786bc83af29c41cc87bb1ba617b407080df03ae377401d840100ea1b4c89f91431baa087c86e933b09ca06049a3826c843f16c430185dc83af1184a609421273616c40eb40b981c2033436a8deb0bda379c241847f1bbe37841cc80b907de10046ee8461298255d426740b98daa37ac05c85ed1bce120c6ef821f0da611fc6f0839900ea3794019803b0816377423092f52981087e89f870d018a1eec6e991430436087c6ea81dd001e24b46e5830912830e2c6ed492d8356038406f81c1039237346f3847f1bc20e64301826d089a0ccc91448e58bda379a3ddc1ab1b9e07fc0dc81bf037a330c6e68de71bb60a8c0428deb1bb208cc1178de91bae37440778295007223948c684830f7523961fd87bb8bb2377a3b5c0ef0e43373c0ff8cc288a30a5c22845ed837e373a2c7c79b0ed50a8e1518dd30542163c6e58dcf037206fc0de93071bce376c184821f0e564334ad742a38546372c2c7c1bb1b9d158e24284871bbe143c6f342a3871603cc1518085125a3732151ccc31bb60a8c6ec8dcf046606fc6eb8de91bce03bc32384870d42250c3ce861e895b375c254c2331bb1114632382c8871706f46e7436d80de004c0729309051e0acc1548dd51ba6375c04381e3043603bc4ff872f09521d5c201920f1bc617d44728de0853b0a8423984970916124430f8de71bc6378420180f111ae158c256423b8206470210ec2351282375a0ffc04d01e708dc6ec404d9bd203f46e9804d1bca42e40798ddf081e163c86893271baa00cc6e8829d03c607fa079cde5135e379c85c8ddd009a374c6f4801301fa01a41f9838b09060f643b69153225e1e048a18dd5056208746e581bb238254e424a8de31bc2254c6eb80f30c96114210ecdd31bd2379485c8ddd07e60e2c4d78de709060f643b6912f228637543b590cd009a08741848dd91bb608f411f81bd1ba2266c6eb421d843a003cad741ffa2861c9c3908dd903fe08fc1b6404d809a42e46f2404d9bca37ac4b18ddd1bd2374c0268dd1053a2eac4db83ef07fa1cbc6f187bb0b3217b43448eb4809b37a407e804d264e43142078de30476377a4b1cde90c8e258a5d5cdd1053a57422c7c49901fa01a404793e10562376c07291c1053e06e46e58dcd06121ff4380912f1e4e163a4cdc2b1011e03f403495fd1bc6266c0724ba99bd6192423d80f3051e22ec6e5806303662d146e982ad1baa4d143ce861f0d42111a5a2c1b300c60c2449d91550d7a1ca40078220927700240058f808f071924079828f05660abc6e98dd50f0637448a190d512751cc614782a70552374c6ed86ff83c60c2411086ff0ff91b5624284871bbe111e52c8de684b7096c66180fd1b9d096e0f081f90bb2377c6f480e701a200e41fd807524ca1b4c36a86d91bc21cc45a087210e8a375c148827104b607fc16385f3053a192c1c98de308c2111a5a0c1031b9d2a260ac8dca94ef1d942ec8ddf07be0fec6f44a7188163792534cdd9045e374252cc50f1bc9295e2f9826c8b1f163c6e84a4787f2378c2c98de49457478498049af837e1654ae9499d87ee37a24cdc1df052603cc24d84951bce37846e7808908ee019c49f95b30eda454c8979155044206d40d883071b9649646e6496d81fa46c4661893f007217ba4b2c01921a117be07880748477379485c8ddd071637ac1b486451bae08ec2f749639bae254e11f8dd8928f03cc32584ac92830da46f4493f87f20fc46618de52172377249dc271058d24e618b8dd88bdf377414e83f325f64ac42f749358bea4d02496c1b91b9d24ae043941c8f0724343c1491b802226aa486c0f305420fe4afb490b88c251da480c0131bd118662308ddc895302dc8a1872f0eae18642fa84a91bc118661ae86470526483c30c84870d3a379c0e5890b03c637541578901043e0c1c1bf490b8c8e0a4c651821b0e5e1eec88e85f092031cbc3dd915b0be123e6323829311e6021c042800b1baa373486b821b06960abc137872f04d21d5c2f9861a91e70a4c3fc927103c63744141c2831ba912a60d580c30952127447288eda362373a472c49100de191c14993091baa078c8a190d70e5e44fc13887570da6374430d85f3284211846ee92610f07330c2c7c23d1bb112a60618de306d2377c25487830b1e376a3c1c1b7035e379c2a68dcc89530e6424886472162113422785f30952483c3ce87828b1f378c1b48ddf0b1e37340d681b111bf372c46cc51b1bcd163e2a68de7036a372c2c78dd891af022423a86e891a7485410d4743917a37621b4c7431f5e0fdc14b864901e611dc0338ca311a60f643b691530f721e743c085ef0be23e1c30f84ad299a1fb43ff87bd24d245541b485632149234e324829701e60fdc23b8067001a0f7c3b691530f721e743c091550be2187c25683690ac6456a3a1c3f708ee1d0c8a983de91a3375c14b80f307f257dc6e988cb919623361178dd8919755546e848c78a223792461c477090a378c6f590bf0d56) (ReplayFast.packedGroup 6 0x1c4e3b5892a8e1b101c18380651b9600b400c801f004a00ac0268de50ac637ac2ec85d31ba60c246ed82b70dcb44d41bb456780ca372c00f8025009a48840838ddb23420c246e944ad86963752203c4070863378c0268430880f111c07884e900ca372c12d8109036a11e435e8085127637346e9811f053d0976ad28005044108ee0da8446823b2d040724119892e12446f3853f1bc103ce388872903c6031e184822080cb096c084802d0232046c08e8dcd010a031c079823b1bd60aac15b82b1056a375c6ed8dd51ba61dac19a806504ba377c28d8de70e1a37844b4847f22750976063823b1bd60ad46e982b11baa078c12d821b018e08ec6f582b51ba6019408c8dcd056e376c1588dd5066a078c1558dd70ed603cc071808504b6042401687270e521ccc387915504ba05c423e85f3080d08ee063823b1bae0a941538dd51ba612b43939142895b04646e680c70476375c1548ddb054a375419a82a71ba6078c07980e304b6042401687330e1e09740b885f30bea101e29e844d1bc108ee11d82ad9176377a11dc23b1ba603bc66180610232373406382b31bb60ab46ea876b019e042402684851f3a063c0e88dce84771dac4638de7090e03cc03281191b9a021412d8766802300444d540f3823237340d8842c818f04646e685671bbe031c0d888d8818f009400f804d080e03946e791b1018e37ac11d8dd708f6039c2568ddb01e6374c08c8dcd010a23ca2b3c0c71bd6009400f804d080e03940798dd304b6159c6e7401180220f822b3c0e703fe46c4217c93f2bee330a063c04d095a376c063815506fd031e012801f009a101c07280e7095a376c0798dd300ca04646e68085023a046c12d802d0d3a1aac33d8de7036210bc6f0847f0a7e031c3cd8566885f17fc446440781e6374c30d84071baa078c23981191b9a021412d842f1bbe125c6f381b10ff110be3728de301e6374c30d84071baa11cc03281191b9a021412d842f1bd6126c24a8de71bc206c44ce91b4885f078c23981191b9a096c00c89ab0e5e24ac3b781b1085e379c1c784931bc11b9630d84071baa11cc0798dd30232373412d848d1bce06c4495461b809a03c46f184319b9e1bb46f24407895a376c2038dd9062a22f2203c47301e6374c03281191b9a021412d8019018e1bc48aa86f30e2644bc8a987790dca37ac20384910912377c6f1891b085f11cc06883d90f9e0fbc03f8cc2880f04646e6808504b611cc0798dd300ca031c38986f30ef21b94084802b1bc2101c136833312d210b64638de6880f37846f58473010a096c03286f30ef245548a986f10f3a17cc95b84070a7e379c24b848d1bbe378c1c7861b07b21284216440788e600b400c8431085e0e3c1c6844f1bbe37741e884071bc91b9623981090056126424d84951bbe379c6f0853f12d20e3c37244ad81e6374c03281191b9a021412d8109005606bc256858f0f761c4c39084730932126c24a86f31bbe379c6f087790a7e25a41c783350ed210c2390c7bb0e2612b42c781191b9a03cc6e9811d023600ac9248ddf11ca1c846ea48e5835e096c084802d03c60cd4495914302e211f4393853d1bc21ccc22685f304b91c8639089be911b154c226470d8e1a19ea3ddc4ad0b1e04646e681af01e6374c0328085023a046c12d80c70f76379c44684770a36377a446c4ad023237340d7808504b603cc6e980650b1e031c012801f009a11cc3f4c8ed01c91eee24192491bbd163e00f8025009a039c07880e5091e378a256c1191b9a007c012804d1bd612b407380f101ca378c245848d0912377c6f38de10a7e163a3b4c5f3137e37522c7d33d0b1e1fa2256cdeb023237340d780f31ba60194042825b095a1d9e8aa91531176377c3a1c88d07c112b608d8119090e12146f390df1bbd03ce49c811d023603cc6ef829f8bae19ea079c11d02360d046f581191b9a096c25680f319860a7c2428109005603c46f18489091a37846f38de9071e14fc1fd83d9126a1d9c6ea870f0ee225a4372c4310666295a14fc0f3053e330a256c11d02360d046f5801f004a013407284ad198608740808de2895b009400f804d01ca039c08e811b0232373412d829f868237ac24280851bd20fec3a1876884b70094147801f009a096c2568deb053e18d40728de90dca377c06280ef19860fec1ef8dd91b9e1dbc11786db12da3742372c29f0bb237ac256c4ad053d096e14f825b1bd612b614b84ac84b7096c24c8ddf092a37841c7849b1bce123c6f1829f018a04240168019003e00946f483f707b21d9c38786e506660bb44b4834102423732372c25b0c7a12546f0849b1bce12646ef829f051e0424015804d04da375414d8ddb07021b941838f8b1b95096e14f828f003e0094015804d01ca1eec1368dd504b629a23ddc025003e0a7c016801905da13a41a0c5d50cf50a7e6e9829f0532376c6ea83411ba60134147829f1bb60a646ea82a11bd600ac13686012a6e0dda390c6010cf51c3624a85ff26751ba60db88bd062a376a14ec2a104361cbc3c2875705391b562ec87cf1bbd02e6155916a809b1b54661804d07de02e46f180cd00fe013c6ee83fd1bd11b5602680b91bc60e2e2018de8809b02e46f1804d08f22392151ca591bbd075e45d8dca809b373c05c8de301e21eec6e981ab009a06e40de8cc31b9a376c042829f0dd1)))) (q (q (ReplayFast.packedGroup 6 0x45246f081e30362377a0f1c1791bc601b4026848b03c506c60bc8de300da01340d88de7091a078e48080e4836305e46f1806d1bd201940778cc3009a004c072848f1bd60a5c3f8817782ee37620bcc06d009a37a400980e51bd205e41f68dde82f311cc0778cc30806019402683691bd612546f083db22a61e044a3858703b2373a0bbc6e9036a372a032c0651bad048623084ce823b0fe42f740659bd203bc661806500da01bc30d8dd31bbe0fec6ec82391ba2077c01c80750da61d9489f821b018a0f7a032c0651bd6004c02681211ba6178408e91a701ca375430d82a9010e450c6ed87291bca143c2b18f8f1bcd0486009804d23420fb46ef822d1ba2186c0778cc307f600e42398e56823b0a8400980ef1986013407184730c3603c46ef87d5092e12446f18de71bc2191420188d7053a06c40db81e31b9a376c6ea834b2656077c6e840f187f61ada032c01301de330c02680650556378c07280f108e6126424a849b1bbe37846f383db01121db48a9912f24ca00e46e8822d1ba63e3c8a182831bb502e62878dde816f0564286954880cb041c05c4011805a101c6ef80111b9a047c090806508e61214241847d1bd6379c6f0854d089a17fc33d4065803e0094026811d1bce019405b8deb093603944768dcf080e377c0bc8dd3127e009400f80b71bd604746f3952d1bae07fc35f8cc2816f019408e8de7003e00446e680b71bae470c6f184071bbe05e46e9817704b6373c0ff842e816f101c6ef81791ba604746f38065003e00946e781ff13fa330c4868de280cb05e46e984071bbe01946e5825b043a02dc1538deb168a376c15482af1bae37543c191431bc61cbc3b7933d115a37848548ddc816f038c0bc8dd3023a379c0328dcb021202dc078876b1bc6375c2b382a502a248bc6ea42a782f2374c0328dcb04b6042415b82b11bb637540d98309236508760bc8dd3023a379c0088dcd00ca372c12d81090a9a3784044821d054e37ac15b8ddb03664662153c21d0022373408e8de70a9a378429e81791ba6101c6ef80651b96096c5a293411bb617d41578dd4843b038c08e8de700ca372c08480b701e21dac6f18dd70ace0aac15281511bd6375437d8771043905e60bc8dce843b00446e684071bbe14f42a687eb1bc105e60ff8cc3043a0a9c15982b51bd6033c08e8de7002237342038ddf1bca472c46881791bc61abc856421d80223734090811f043a0d046f5421d8702087466184071196377a10ec407043a377a1c0c11d1bce007c0128de313fa373a0bbc01f004a013407380f101ca12346f1411d823a374c0328dcb036a101c6ef825b0952375c6ec876b046e08bc0bb8cc31ba200e403a86db231a1dbc9fd4177846e37a41fd8cc2823b373c1c08dd7071e01946e5804d02ee04743b3830706120ddc6ed438f80ca372c08482a5055237546ed8309245e56ba0bbc0111b9a05dc1c08dd7020601340e843818ed604760328dcb036a101c6ef825b01e7499cae683e08023101c6ef80651b96018c12d8085035a11446e9811d1bae1dac0088de709061bcc3b7874280230e3c6ed8025003e11442038ddf002211f46f088c30bbd00460088deb071e376c3558025023a375c079801f009a01940b1802d00320f64183838105da55721ecc08508a2374c0328dcb035a04746eb876b04b61fda1c7c11d0ba6375a08ec0111bd6007c012804d0556163c08e80111bd601946e581ad010a101c6ef806304b611cc24a848f0de637846f1876f071e26741ec45d381e61dac2288dd300ca372c3f084071bbe007c012804d0e1903ce3b580111bd611446e980651b9606b42038ddf04b60424016804d01c60adc1588ddb1baa0c2419a80f30ba605c4241847d08ee14f46f38de11bc6113431d916909d24592008c4511ba601946e581ad080e377c12d848500221bc46eb876b0ef20c243908dda8de300440328dcb054a1cc46ea4011880e377c2288dd300ca372c084801f004a01343b4801101ce03c43b380e51bc60c2424684891bb6379c6f091eb101d00462038ddf090a11446e980651b9606b4042806304b61bc4379912f0ede00423bcc4071bbe12142e94769880e377c24284511ba601946e581ad010a096c18387f70ecf101c6ef80651b96042400f8025009a039c07880e51bc612342448de71f163782228c4511bd1174e0328dcb010a06b4084825b0d7911460b184071bbe019400f8025009a114415a85d30e1b11cc23b87e88ba70194203816308a20ad42c780651b9606b404284071bbe096c6ec82372312330a228d4670bb619d4091440780ca372c031825b080e1c342e98dd30bb237ac6f486e51b9a02140d687690de21d143ce87671bb612a46eb864708a20d9430f476780ca372c031870d0ba6374c3728dcd035a096c0428de90bb237ac11385d7080e0c1c0168019003e0094015804d116244d43b347698ba6374c113801f004a013407380f101ca122c6f1476787021a74356861f092e1d5c07280e70de51b9608f8121053d174e0328dcb047600b4012801f003201946e584070612376c12d870d0e420c1c02685d31bae0ddc17687d51bc603c44958dd525ee55722e9c7670ba6096c38680651b96101c1848ddb0e420c1c0168019003e0094015804d0dc91d9e3b5870d00ca372c20383091bb637ac47c8de88e430aa41578dd71baa) (ReplayFast.packedGroup 6 0x31da079c5832a4903c609389e281df2c3409389e8818f2c1409389e081872a7c54b84a3151500260048e3b1c4e09c471940bb9dce3a540ad8d8481731b7436987410f9a57d425082c6815b1374b0d40778776141a03ac6112b5901961098e2f0b9101361299604807710f4306403988d211bc019c0fb0159004615b9330801f20ec428836506d6269a006c3090d8100260048fd104ea3e8a004c27704e63e6a003c1c32b19001615592308007015471740019b9e000400181031bae0a5c6f582931ba603140778cc3001a000c0818dd7000a377c00082931ba625b4534400580020a5c6f582930bb2374a000c003000200146ef8dcf236211e42234005800611dc4764001800a374c000800301de330c6ec8dcf062608bc6e89511000e00243568ddf12da003653b86d28013001c00080051ba6000c6ec83132a2217643564007800200146e9800301de330c6e781031bb20c4c8d88de51ed237ac46880b8800b00146e881df000e1b4c89f821a800f00146e880ef198600e400180e700ea373c1c591b0800b000c06580ef198600446e791b100121b4c01d8ddd000a1cbc897876f000e021c0448dd52c6a3782003c0ef1986000c0038dcb1b9e46c46f280e71286379c2878ddf07f247f408e4005800603bc6618dcf23620024369803b1bba016c10d80ef198600ec6ee80030196032400881dd000a00c408e83911bbd002600080ef1986002400180e700c244fc00687a901e6448c141400d810e02140058dd51b9a1c0c11040098012375c00080071b96000c06780ef19860134006800f035a06d46e68de71b9e46c401986d3227e01946ef890d1bd63da4355830706fa448c2564065800e08ec6e540338006001c6e58dcf236206d46f380e701de330c03b893f0545003e0048dd7000e372c0778ead198500360038dcb0006039c0778cc3010e021405d8dd51b9a1c0c10c40099682000a000c00301e2000c07380ef198601840038dcb1bb606cc00091550e52451c0048dd30612031c00788da8013001c6e58ddb036603bc66180610006039c00087a90da600246ee800d006600e46e881e50006032c06480ef198600440188e2f072237846ef87f11bd100360038dcb1bb606cc0778cc300c2000c07380010f521b4c6e78119236100066ed80071b96000c0658011010e02240058dd51bc200046e881e72882377400486d3227e031c4668dd28013000c0778cc3007623b2000c009000e372c6ed80011ba60c2466f872b219a236a000c00300ca373c8d8810501de330c00680010572039c6f4864b080601d436986d90eca1d8c3a287b90daa0b242f88deb0cb6187c9db88b880cb376c00180651ba6030c476800900020c1c0038dcb02321b4c37c88da823303bc661800301ce0e2c03a40f19682375a061c0071b9606cc00180e701de330c03087a90da610c4061803b1bb9030e0038dcb036603bc661800301ce032c06480111bb20c3c0618dd100720e2c8c640c383ca28aa032c003000e372c6ed80e71689001e0018b41055a001c3698de50a2201946f34007802201340ac8dd70186374c183842d052603bc66180030906373c8d8893f023a0974003912681870044026893902b101962418765000603bc66183df07f223b2001c0031bbe0194061849702ee379a061c1191bb6019407880031bbe01bc0778cc3009a030c6e581ad036a37346f3808d217e05246f5411980ca000c0eb8dde80cb078c6ea808f0362378c07880031bbe01bc03281791ba60a4c0778cc30ed60184026811922aa02246f08491043904660f18dd5011e06c46f180031bbe01bc032804d0232087698480e51bb60ac45d441198e5203bc661806100ca1dac07881791ba60a4c0018ddf0922378404486eb0e1e038c0f18dd5009a08746ed825b0d3a0dfc953830706660d2c1108dcd001e04640b8425b80ca05e46e982930ed603bc661806101e2000c6ef84911bc2022437987570362378c24c8deb0c92447c13780e303c6375430e8de50be6142cb12421d80ca05e46e982930ed603bc661806101e2000c6ef84911bc20224379879f092e379c24c8deb0d4215946e785872a5d078e078806502f2374c1498712807700ec1ff85ee836303c40018ddf00de01940bc8dd305261dac026848b036237a400980e50562375449581b10006377c037848b009a37a400980e5056e376c0ebc1b3036e237a0d8c1790006377c0328deb0362376c0788dd305261dac5a281d68363000c6ef848b01e203bc661804d02930db46f440f19bca11cc0018ddf00de01342b18deb01e2379c23c847f1bc6378420591490c5a47346e740f1800602e2061c2ad000703c4061800281e70c1c008804d02922a22078c0ef198601943b581791ba60a4c0788de88007000c03580f308fa120c6f081b11bcd03ce03281791ba60a4c3b580f2836306c46f1848d01de330c026914903c60fbc1fa8a470c3213320f1c06502f2374c14980ef19861dacafb8deb056237548a1872f227e1dbc36983dd000e5692001c1b11bc601940bc8dd3052603bc661876b1b96078c6f58de900260fec07884831bce373c2cb80031bb6311485f41ffa8223a62001c3092bf61cac89f90cd0da6236c00195a483c701940bc8dd305261dac24280f2836301940bc8dd3052603bc661876b07f211dc35b4179844e01b402681791bc6)) (q (ReplayFast.packedGroup 6 0x294433e8adb263e4d4c3b98ab284b30de48084207830e2c841038afd04b2127c57a4259a1b22c2c3408187103a2c82103d1d115da061c1038259165219fc5908adb21f61f442f88b31094a179c84284f28be30964594867f040e0d4c87d8897113217c4aa28b348be31d6c563956315b509668e8820706a62b1c0c38b2115b6225c44c8259166217c459a8363070a1d7c3d3858b0b22156c2af849d162e41ac27285512a4e468c01881eb21f117c644c88972a89141e1e28b550b9219d42d785052542502a279c35914a10eee1dd87aa84b32bb40c38b21094a52f44498b0a840f061c5908adb0daa2cc436991d115da12942c887ab0ec217c44f388971132096427983c52c36081c28386750b9e421a279c18703aa264c4f38b0b027a049c73b4259830e2c8457684a50b221e8c3c489930a562c2c09387d909e61c6458b866902c64a546a9855b04b11b4e36a8b31165219fc0c38b210da6207236ac6d516522b6c0c38b210f221a54349818703aa264c4f391d10a562bb4585813d024e39ec27b84010742339411e85d08dab2b6c0c38b2113ce264c8e88aed0d261e442958b0b0756217a369c4a515e91b062af88048d474f748cd461ba1c6085c2ee4147828e504a2d0c1630aad163e59885e50c36520a12cc259030e2c8459a8adb0b42163c59945a18b42159a2c7cb3527762acc8f88e3e8acf4aa404f87e50c221e9c94d865a84b3159c59482591666163c598818716420fa48ef425984b2163e2d48a270bb60ad435f45679662061c590856715da12943c98b330d2614ac2c48b0b27be1e8a2b3c3e90cfe16ec59a86c10ffe1a8c30892d70b1e2b6a0c3c1870acd1b06a668b288b1f2cd48f8915c8acb05949b241878b1e15940c38b310cfa163c2ad869d20c6179459485d314a22b6c98e90fb23e21ffcb1994548d7f126c32046b78b524aea2e9cb310bca174a327c3e9261918762f290628b1f163c2b6852f0c3918c6340956c8c3b187456d461fa3ca4f6230ec1870c3a187c3498b328c3f2cc433e85e516525594a678a508c3b163c59a869320c62cca30dd20916511866974890b253117c637a8a508bdf489c3ef86810fe5163e2f7858f0bde061c296923d29060d744368ada8bdf1ac444c88972be616742cd86ad0bdb123c00845d3aaca2ca22d0c2b922f9163e2978b328adb50045994187830e4fb4a008567a45a2cca0c3c573030e15a458b41879132159c25b88970ada0b3425e8afd09862bb40c38b0b074e48b4599855b00be1e1c8468571166a419c9fe456d8ace12f457e81871616130c24e922d14a215c457683a7166619f459a905f27b22ca440d89e6873b0dcc35741878ace130c57684bd0b2648b459985690ae215cc9cd84dd166a13fc34183a1030e1f6c1ce8b28830f48b45998567097a2bf458b85970b26127433e89e7030e4f645288351158e059478945678cae18449168b330cfa156c2b8946b166915962b88b348ac757cc267859a895b0f341e9805508d912a624785ec8933564c22080e5090b15f4aab427f8136424c13f44838c66497a23fc67f0d02306223cc5b10b6a09b2239c28d06a24f4a228c5ab25da206a223c61322be4f92218d6310cbd10be2cc919685930b244248dee885b44cc2ce4407820607621f7c5210222544a1f0c16506be446c94095de87bf1a0495543dd8cfe43fa1edc4a325c10f6627292b4807700ec33a95ca87771d84ab1438fa1f60e2e3ad956287034764306436d8bce179462142b3a7760acc2f043698aea0d2e31e86ac823b124c08e430f80b24cdc1e942c98126212476982771dad0b1e00d802b02750ace1599224855b033ca1442a7805600bca4990f907a50a8e02c9212854354f43eb429da3ee1ac214bc35f06d62f9a149c11726690a0e2fc9379066d061e089818684e307547b8425daa9619ea12dc58b21ce150211dc55f0f2a150a110c56d2aad0876017826504d60ac4277421b8b7200ea10cc34b0a95079631186ae83c70d7c94941dd859e18c20ebc627243105de1e38504823305dc08c86851702515463a94d5184206c62f48bc682f319a4955417782ee04648ea417782321a0c63c86830d0a2e24a6a8683036231fc3338c2b0bd220941d5817702f106d62d994f283631a0c3429455171105de26e8c6282331a0c08c8c790d0605dc58e417987420eacaa68c6282ef1a0c0bb8179190e17947748c7e82f31a0c4a686851712252c316862b065205e20bbc6850d062e24194868302ee321c315862d0d0a2e244a6894b02f30b7c114831f064657240aa924129ca3dfa0bbc6850d062e2416f894d02ee18dc31a817904520c7c191834f2aa249020bcc6850d060ca45c441778c861a143418b8905be523c0bb8c2b06521a0c296894d0d0a2e244a583e904520c7c2ef90bf248505de34186851712184434887e30d9a193c19482b907de08a4a85414988e211b408ec393089904665e3811d0c52046208ec6330d0a17942f5811d18422e0422a8c74823b17940a485eb0d0a04742bb86b106ea071c5b183e90a5a148a0a4ca371279047631e863f0bd61794009867d01ca05242b8811c8293004c3428b6307d214b42598a86823b1ac41ae866b285604742598c251766308cab2934914f904760728c01225619a40a4852d0239052633485a101fa527c08ec9b5182a55b45084119908e) (q (ReplayFast.packedGroup 6 0x14b4297806506b20d541a8876701d22c445728b0f0ae21ac41ae886d0bd64fb458640e98ee2298c105882f024e4e242b886ad0d6226344c18987056e0d740b294250f020dd44c080e92bbd1e061d083a7131212bc2cf91d708e11dc63b88acd13062b042b886b10fb20d7485b47718b0e1dcc2b886b106ba1dc458d871b132d1dce58e871b13311dc63b8811923791dc69c581650f0e1e3c37e87e5253a0ce23b3c28d0a5a14bc1ac835513da27ac4ed85710d621d9c34885eb27da27a23b3c35d251d11962f58bc6851b01941ac835513b2149c56a8ad3130a13643184185824e4bc2032c35906aa0d443b880650ede2b849688ade82430d64af9859d03720742032c06506a20a341ac876f06aa04840c2846504da049c3abd2d11621061609080650ee20d541a8828d211e0d643b7818488cb27b436989d684db4b444cc4185851a4b449528b1082430d643b8835100ca0a342328355041614b4491813d1f4e494c2b486f70ede139459d87570a4a0e643b382292aca04841939551038606140e880190dde0f4c3d48af08417265c4f58127161d0486032835509ca0d641a88fa724a615a429682e90dee14941cc8491051a04f47e9882b023e550406f80cd0eda082cac89151099e048402e92d5047e09b23b3d2530f2220ac0e1822906491d5e09e8379066232244cb8e9124a63b847b5815b018225946be446586a201941ac8778851b149c3b3939a82ff0d941b18aa28157562456640658156139403285530ee20d441ac8355051a05fa1ddc5e910510a363b7867d0ab61e7a0bfc76f167502ae032877106aa4b4456f84e50aa6156c3b8835106aa02ac565406582fe4b440bf867d06a20d643b790fb0f4601942ad83550b162c9a0bfc35906a21dc43b7835516760d44032855b0ee20d545658adf01572c941dd858a80cb13941ac835124a614941f4835906a21dc43b7835500ca2cec032835906a255943b8876f06aa1dcc0d88af280cb0d641a892532aca139403282e90aa214941cc806f0a3e1dc47e983550eae02ac0fc820b2a7600c42d296011d6a0e8496893f723de2cb2055c4e506b20d4492980650a3e1dc4ac8853b09ca01941ac835124a60ba42a8852507321244037851f0ede1dc47e980ab2c020bac0bf8eb50f3611948bd92a7051902ae1ac8351030a00c406680ab078e54723abc77106aa0d641a892532aca4fdc032822909ca154429284232842087ca9a92d1165a2c0459b8b2515e20ea43e442cd8cee1772032c4e50aa20d641a892530a4a0e6428f87710ede0d5416681b902fe0194a1087810b62216c178801b0eae4d9c29d47c79f821f2c7ef478186f214a43c04065859a06e41a883590ede0de427292530a4a147c3b8835500ca486c3c0c40f027a0cc45c287808f83480c8b640e9a1da4222032c4e51fa615441ac835124a614940378399059a05fc03292b506aa061c3ed835906a213942a8842302c61dbc3b883550ee603a4308950d0f821f1c3ef87550fd63f0c59d47eba5522adc5658c892bbd1fa61af95de8fb7139495a8355030e0d441ac876f0aa2108c3b887da80cb43e42d4845d00c91f6e3b987e10e761f6c5e38b3a8fb7184c5e38b36859b13942a8835906a2494c292849100de1dc43b78fd306aa20ac33d83e90b52492414f82cd0fb61dce3b98ac48fb70de43f087db066240ac8148eeb28bd1f86a04950e8fb70de419887cf83aa3daa3ddc36306be27ea3b8c35906a21dbc3b847b9945a1e8c647477186b20d541a891d121b21a5491687b90ee21a04516875b0f461eec34d871f0f9e2c9cab18ad68f9f1f3c4cc956313091f3e093858b0f26064a3ddc9ed2ac627623b8c1d5027a13945698b1106c643fc33f8caf194e4fcc3b893708f732afc0ea813d0d02260c4eb8abd1586049c40e944907ad1ea673d8e6f080233923cfd3b9164d1e7673d8d3f1da10b3616686588f370a7c19347738ec62cb23b7c4e50af6354c3b7877324a64c3c29247958e121e9c0b084030b211de62b487788ee713942bd87731aa51e4e2ad94328f230a7c19147838d62070c14e4781801e3daa136c26d05191de627292950ee7494c28f4771861a0de23b7c4e50af6354c358867b038620aa3b6cfa70ad203042cf476b8a22494c94a47638ec62cba3b4c86310d11d9e7d3856927e11d9631196368ec71b4c56c47578cee01bc1e88e2f03d2172a3a2d40714611d0e2c093108e83047c0c5473186d6442a2f6c1050bd917de1fb85f68e5f10e4b1d472b837e48fa374c6e921c902760d7809c8953041c2544005820e0012394c1bb0dd91c8635596028e3316c4b0a471389124b9a386c417104d1c0e04195d883831374b04418d83820632233c0fb08cd1bce3408efa80830fc402046f189362d0a23dc47b27251ba65ac94dc8aff15fc4e642e985d2464a36ec67d16351b6e20292068db3015c8884121891204822a6c54d218d06de0db86a1272d1b56099812f104515b61de846889e70e448a044d589aa162a103c67d0fe64d3c3d8866727c5061e1038b33030e2c8433e94eb0ada13cc9f68b308adb081c2b646d3aac645cc95446a38ce20ce22f8c5e90d45174e2c491070a8113ce27982071666163c26a81871642164403984a515fa4824576458f840e2ccc33e8917165113ce0c38b210c86081c599858f15fa128c2f28b290ba6) (ReplayFast.packedGroup 6 0xa7c57b8afb15f217a40d981ab16050a7e33e8207284e2c7a142c67d06aa0d4457589172b222bba0c5c355029e0034344806506b20494a74835126420a2c14a81d509ba14141d0802d0726062c1428187053e2b9c4ed882115c50a7e33e83bb163e509c57d4295959e2b441038ad8850b0d541ac800d024a53a433e828513b6278ca1389dc850b049426e850507260e5c306828506a201941ac802d03160e448f08355001a1a24990814f05160754a748295053e1d8a103c5e9040d0a7e0928e0f061a0c44708852506c6156c5938af30bd2135214ac393072e18cc303428f9e2e387a145c1d529d2220426e85052ae24b241e5828f051658e4354428f83aa53a45578aa7155a2aa419889d5093e05947838f6f29820622145c4dd2a824dc20d9c55f26b506ae348886d0fca0d743d39498829f04941aa83511576053c95f852902970d441aa8065001a2b0c5608abd02962b240b8c4a50bd61b5a0a5c35506a221ec0b7814b0572159c3748acc82df156c2af93ed1599053e1a8835506b206ac4eb412d82ca1f02090c46708e5042633e81d281ef0adc1be40e9905e2c42073c6770cea031e0aa8122818b18dc92f40b982ca136453995de80cf27bc023c7bb008e282a030c1ef053e08a4178404786d627c2006c06506b20d541a8826f01d2042434e800d03824e6c09c8933235e00ac0128111022a044c0238ec100c2019c789406180c6491c0e084dd0b36168c7a085730ade0ab49ea8f3506fa4cb407380fd1c0a3ccc7918d23052a06cc01a81211e7e1b8c2278725168e11dc7a692491e79011e1ac826f06aa0194074800d273624cc02382ad02121a740e081390222019c2cd856f0ae63cd41a8837d01ee00ac8d7802527aa03f49968085022a13742c38431017203140308ec306a24fac23c8fb8818b492429040b981ce1a7421180b9291e487c30093ea8173108c07b8085017239646fa8cdb1cbe38e47248e5300c6100c09640b9817203146ce80c708a61f343738785094e12ac201861720fd031e82082951ffd01867fe8db920e641b4030847a817303dc0638475017103de0d781ad1ddd02e677e8dbf20ee06b424080b8818f021405c8dbf1a1235dc6e3845300c6192c36140b9810a018401a91550242451c77e90411ffe1ff41b2912080cf42b43c84047a736070409c81150222009492384dd0b3a168c2b990a92156119c02395310b5213cc22784af051e3b347c68d3b1c36018c0d683e12799011e9cd81c1027204440b7400d82121a743b880e900ca0d641aa813d008e15cc2b7800d00d6146c05c8eab1cee019c1a883590312399c035826f055a165c0e890c31e6a0df475980e7020633c469b800108ee3a3c01a81af052a0484392814f1d6102e61a8835903120d5409e869d01720ab479a828b06fa34da05cc35106aa0d640d580af02ca062478940af818e2632006c35100ca0d64023857303120d5409e81090d3a1dc4074800d2aa20df495381d1056e168c3bb80af0c1639dc0d58f1302ca031c4de8f651f2617d47c6400d86a201941ac80470ae606242b78355027a042434e877101d209bc00685a303a2039c07e80f7020634dc1458e671cc63a3c7598cf1000205c414a80351d0a0c243fe86f901710a2e0d5836303c32b544c2871b15a506ae2a2898282e3399c7318e8f1d6633c400081af00c60a5401a81211d62053c5a387251d7611dc2ec8eaa829f113c22b86e31d4d04862298360801b0d44032835903120d5409e90ad0eee022c05782850516119c07d812101ca003415a860b1cee3c4c7bd8f8d1eca3e4c19a85f50a8a26a2006ce771e2602140868ecd1ef63e347aa8f831eb6018c1c680430019048609e8a631ced011e1aa8359027a04243b880e900ca0d44090859b0b3a1ea40dd81bd02e206ac042814f1dde34dc031810f23ea02bc142828b08ce433481d8fdd1f5a40cc0f08046829f0d4407481090242166c1ac859d0f5206ec0de835500ca1dc40b881ab217a56fc291813d0d3a003c18383270bb2053c83e8eb703223974057828520e2181c7f385f51325053e03283590d423aec78181910216053c73086fb015e0a1438790731fd60cd44b441abab7e148c34e8f491e661a840078f4d0bb20c9a0b8c59d0f5206f409e81711e923ccc733869f0d42049c2a294ff15a505c62ce87a90376148c0de81ab027a05c40b280c71d3e0d8c56a41718a8a3a7c731847d021e2e9c0b88365172d15160938abe88fb3adc73186a10a7e3aec758925b1d160a6c2ec86ff1d090f8623e84811f1249247c9436188ea1c92084c77101d201941ac835506a21f6c2ad85730ae215bc0c48ae1163a22a44cc8acd114e229438d816516223c4c0e0939b055a165c0e88139024a436c996837d1e82039c08483e122363b047918f330e2e0a541b090ef0d7a11d42a247db8ee203a4032835906aa0d442ce87a9037606f4b0b95bf217a2c744cc8acd0e364fac588477181d20d641aa8351107220d43ed877113d91f6e4eb89d90da648b44f547a9abe607442ce479f9466179c51e479189ba147a3b8c571051b1ab40c2c6b1227217b49a840e986b20d5429780e9030a4b444f5418581d20a3429783550a4e01941a8818504db265c34e826c830b1dc43c88acb030a2b023c8c71b0f031b4c58d4771961e1b4c55f47678f124e2a074c28d0a4e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24646ab855b2b3a427c34288b680d3179434887dd0fc61ebc3668068819700840658921124e3a642f28d3d0d22156c2b887e5222e2462034c06f00d217942df959b0c99036e036806f0bc2037406d920a81b3084493d40cb80da01bc2f08611004204a453c909124fe22ca035c3a12469007e1ae8fb6802b005400f8309103d007e00a869500de01b4035882d003e4e9434186851062205419295a32bc5007e34080d9263e205200ac0cb025601ac034801f002a0c2409f8e970a5a2042184c12b0a52463a06cc06f00da01ac6b4852481970c2476580d901960764095806f00d214b4989872b083d0c2609580d9019601ac034830903b2074429981351d2d0c2609585291ee104ae34a812900da01ac010892302563d5c76284d511660c2498b412b8d2a248c09480d90196076401084d5025622ca26ad5a31d3104ae0109317276e0d7491e8926825304a447e856116b2241a094c561120e239c095812923a2240c2b3857109aa24622fac3c1246904a6989812b11ce04a448185670be904a629c81288beb1584483894f11de239c989852d188a14a440c869118aa23ac3ee81250ecd159e037806d0bca289c47b456180de01ac2b088e70a5a07fe037806b03fd158648c85610ab6157c47784e50a49158647391d112062464341909e8a9315246e1895b20c91576303860d056257a22a4cd330bee36ca2a2d049207a17d47ef44eba8e644d2255d53109f61b621b8c3752c2d0dbe1b786af0cae196435683712375129e64582531799120670c81911ce911f6322864b200511ee5eb85e7177911e66498c9527fe327223bc08d20f511d64ed89e90bce2792233c409009e0e441188069215601fc02480c901a2175c111829108ea143c2334475a57e11ca233c391006213a42eb85d908ea119c3049135001a3d6223ac6e50aa511cea0983d288cf0e44233941307a1119e226846c88bb020c0448e0088af1524249956a87c3034c1a7837c87ab19fc3408c6887770f94a33439b8cf60e5e27684eb00610e365ce8c0506be2f5a1c3c39b1fa90d8625186510c221ab42ad8ec88623168c0df859a84ab09546be430d9eb2449418f42bd830613b4091429f83860d244154067819a0384269404780ce011c501429580464a62148c0690096589a145c04f07a903be0778994812f025c000425f86a60de20f0d0770c8e3ffa0d9c087052245520d5c4bd0317197c23680f9016105be12f95ac829719fc34d40b188da02c42344121892a1b8a057c4e3027100f6169820d24f600f432c40ad8126065a050c165029d019629580ac807b0d6410690250cbe1174090400d81ce0034032835506a2052c0578b2515be2c6c565816502de156c2ae85610abe2cec35893ed0d5a0d743088633030e00f485383870cca255c3ad403d86aa2cdc1a88acb02ca2b7c450889f04de0b0c15e95650dd64fdc59686df0fea074c39d871d0852065401e80a082df0d5407380af06a22b2c0a580651636059456f800d06b21b445658b1b02ca2b7c592835d06c62cecb0b818903aa32a49dc415da1e24aba057c14b015e00341aa835102ba2b0c8e88abd02de1e8c3c489830fb2436455f416f8b1616440b784a5159105760a5806506aa057486c81e082bb0d540a580af277643640b2814f13021c6c555414f86be1d2c3f440afa3a20034032835906aa0d449dd81d521b204f4057814f15822c4c5738aad131a0d7c73d83850f2a1d7a0a7c35515a9052e032835906aa27841aa835901ce052c9dd89ea82970d441aa8359001a039c4ec89e313d6275c41c883513aa47441af89db070a1d643af908d0f4e54842c889ed094a55144f44109902e2efa073c14f00ca0d54073867d06a204244c181d3131904261aa800d00ca0d440848ac315762b040a5875d0f4a0e142c592d906ba156c3588acc82970d441aa81091576019456080e70e0e43dc0ae938b0296051455f84dd0a5246fa084c14f001a01941aa80e70cfa04240e98b128213053c032835501ce19f40848ad50da62c740d5881d21fa127415c864b0cbe2c620a7c06506b20d544f0800d13c627640c589db0366053c3f287a725b206ac4f641b386b20d542f4956513c9062e1aa835901ce4e344ef84dd0a52582c8df414f86b20d5488489ed06aa0d6441c867d1ff61ba44f440f1837a585a073c0e706aa03c40098c5f111503c6073806506b20d540a780f1015d053e1aa80e7029e19f456986d3162255943748b09122e2c32078c35506b2003407380f100ca053c0c5898512f206cc3b9867d06b20d54ab286e927e6245c4ca418b86aa0d6400680e701e2053c09389d9036627b433e835906aa559437493f3122e27a2078cb0701e2263a073c00d00ca0d541ac814f26420494344835129d20a2c0738aaf154e2ab45588aa5036617a40d58ab881cf0d441aa835900ca003434481252642053c14594e91102137428283a10cfa062c14f829501ce061c5678ae915ce2bac4428a2503661f843748af2853f1d040c49205038a54940e1879a81cf13740bb8505076a53a444083a1052a061c1dd88952a824fac0738a8e852b13740bb8505076a53a414a9541050a039c9f54295811e02449af888f2466224443f81b311510a16aa080310b724faa0c5c35106aa0d64032800d0d120494990814f0516137428294e9052a062c1e8805b050a) (ReplayFast.packedGroup 6 0x15ec87d875b0d620d74578835528fa2a120b3c0990af60ce40b382a1013253b45b582290e32139461d855108463f8c577825306aa2a0a19cd50305410946128878a85432bac5f0847f186e30d49908b6705be0d5419482291502534418f416782ce52d455e4167813211fc15083390ad64fb204cc16727760264195c0152a8a1dd48724167813211fc0b38c1517622b941ab8a0f0fda1bf40b293ed21ca156c1ae86a326c9059e04c832b075e059c23f8361058630821b0c47f09b21fd43d38361279e4fb21b0c3611425059e1ab8ae702ce02641d7847f09b250943f687f5074243bc3d3835715d252542e943af8132059c9ca86e8870f16c44644361a92a1592195c09908fe2ef4195833985862ed2195c16701322ecc26c84bd06562af45d984d926421e2c59e83a108d24fb41c390c686572ecc04c816708fe188c22b932116790b0ea4a93b8815b05943ec92b92bbd02660568099296a2b9204cc0ad01321a5416194b515de11fca5a8ae70d2a0cac1ac8acf148a4c74196835f154d0cae26c869508ea0ce41968aa685870cbc55e4099815a059c23f82c301320cac5778acf283e2912195c47f01322b9c23f809906550ce60b287ed0aca1bf41b0432b88fe0cac26c85650ab61ac41ae90ff159d0cae1ac89da81330d5404c8c2717ba507c53e4099875e0ce45f18a8306562dac1af809918760d5c50b86c301710cae19584d907be04941ab92bd142e07e42b2940f0ab6586461d433989b21b143f687b321de1bf427781650aca151c2ad84230d5a1ac4308835d26fa0ce424e866f250616fa277c4d906ae50944e78a05074252ec88386a8875f30d45f0941f15010d86a5795de85872eec5d18abd06aa507c5354279976e17945dd41b39776540c5de40ad82ce06cc60a8c1d17b62ec460c8c1f0bca11fc36286cd015a306c51283a1001a29ec1299085220e3f8a056cc19183e17948b38b6108fe1fd438e86c50d9a09e453d87d3210a184424e82c303f22b9416f832906ae4af4507812505460594056847085871cfc3d990810b8209342d2860884f30d5457241b388fe06cc2778c2283670a840d9847f09b215041b08479098a169c36287f50e7e1f0c3c783af187e0b0c5b682290c2a2a14160825304f217e40fc85bd0c2213d457882cd024a0ca4182461586aa1f821d7c69b0eaa43ec3ee85e521122dac11487e105be0ca41aa831f15060d74129833b02ca0d5c3a2436188fe0a845e38c3f17ca0d841d742c385ba0d7c9a482c28a83136461b8c3517c230cc36290fb0e7e1f748448b6725560494575835506524af454081f904a64202159cbc7186d0a8623f82b3176d06ce23f82a1036613be61389171851136e5b585e516d913165f185e517c906ce23f81b288af005427793a10d5e1ab41b983750ab612bc8508423095a11a21d7c4d915e21ab41ab855b0aca28621b0c6110fa60b0e542835515e10ace5dd891717790a860d98c2284af08a438c41b38906108c26c86c3214105a615795b108ae57920b3c16902ce1a4c31493ed21ca143c15940dba466036cad4416982ce11fc0b48c09181613645d793ed0ab61594506835715c505a623f81691846305461494f90fe61f7c87b82a082d3059c0b48697122a1ba20b4c16708fe306426c81691866525485141698c46247cad58657002a58320b3c66702ce1a541978ae282cf199c0b38695065e2b9a0b3c6bd0d3e191423f86d10dae30745ed86d7121e244c21487ed0d8a1fd439d8fe321de1ef436687a70c22185412b84c50d5a059c0b4855b0a82136c8ea8c170f920d841d782c30d7606ca36bc429075a136402f878d0f0e1f0c877950d297e1502368c6bd0d3e306c51a94248d7b1a7c322847f0dae3062322c47f17722edc5d88bb3177610a41d68645075a10a43d694bf25c5199e3338c131822302460685e518bd199e34f8667182a306c60c84290e76184460e8c19183e179460a8c1b08521ab48ea94b90996305c251906e8ccf1a7c23f86d10dae1af423f869f0da21b5c1d6866718523c2c612466788fe1a7c36886d7075a199c23c84290c8b1b1439d877b0c89199e1d68a25187a1b143d986668c8b191422c46d79866308c26c87ed28f2428c37e87bd02ca156c50a806f04a60d6454046d197722edc5d98bbb177a13642f287b48d87156cb0c4667a75e199c9a746bd8d2e309a22bd56b08ae48e2354c7d3297e428234fc4832162360234bc3ad2849193619786968c1f16c4319860e8c2f4174829853f1e75180600a85ab087a18341318601072e0f2491a4601887a16ac30683472b9517de052846c8b9f0f2c2e785048acf02d49e880510a091586ac080f905b113569618550866f1d8421343258c5258da184c015072e56dc01841ff802a476209fc0150ad64e3c0c28128825718cc76741298ad61ab206ec3ad17b5036e2db95c080eb093403a40cba21a1642037c6b10d5a0d7430883370cde17e2036c68706d64bca034c53d0889008633c8504802b0054010806912460cbc4404069804207fc2988e990a5214b451b8d3d07aa53ac48c40218cfa07fc010806f00da1784308806916b23a6469e855b013e249c29693b9123101a6036806f0bc2008406d85df0b4a28dc034891d0a5a253c69e89191aae156cace909f0d0a22d2034c0cb00da01bc2f086110bbe01a4296894f1a7a)) (q (ReplayFast.packedGroup 6 0x3854a6a80130d7e3e8431e863f01e61b64072807b2832107408386ca8dd708a400984a78f0e091a0d9c1b3045219f425341b3836617ac3448784830b15c40c241b383660c7629686bf07d214b491e85712486148c18e85de8d7f0fa4009822929c61c94a6a949d0b623e8492180310d7e01ec155841d0d97016c122430d826200c20d9c30d06ae06ca115c22b0bbd159600984dd1dc653a41e183b3025e19142b241b396560c341ab81b28d7308a4ae480130e4a0fa4a6a86770b6216d435c87212bda123c89890cb00f6091c36b841a8b1f288c8fc41b38d9617ac12b81b30dd619f4562858f0e4a53542d28611001a4dbc52746cb8dd60c345978ad925521f9c3b086cb06c61bd41ac8a6c8dd70d4c18646cba1224aa432386ca861b0c34375834f163d1bae186834f16560c341a786ea861b19f4114830d094f2fec59582df0652539c18f430d8e2e1a242f5830d186609e414b8be10d06184ca7f430d8e2e1dd458f82df06520d54549830d094e07547ae47758e2e1bac194822905be0c8ca7180130eea1e1c123879582aa18523c3c63d29c608a403d807d0c8a0c7c191837324811dd6114872529aa1ae487080f68c7b0f9c31e92d68e2f1a2438b87750bd61e1696882968eeb16c411485dd0c22095c5e78c9921220d8c5fd47718582565a392c22927951c5e11485b127951c5638c87079eb258b2375c42715b11936149867a8b43139c36c44db8b624faa262c36d186e02646218be516da12ae33f94428923156c1b8442d8a4e491a1b8c4dd2736149c216436da64202649688b6e867b094c4014297813230e41b68c40821304245a68109052e2e8a161c6350e2a124492f410982120d7c40b8b6e82d34d1c13540db8c46036c0f24099813243640b44189867a108c2d0416982d20b0c1a78af082d30b0c57881690dd60b0c5f28c370cfe063c0ea876f0d361c7c3f686fd177a063c614816503a61fa40ca812516da024c1b883290312210a161c67d0dd606cc25582c317bd12ae0d9867d067343fc1ae90e48567094ca6541698dd605a40d993f705862ba20b4c6eb03660d5c50c81d502d24c844f94169865218a49f682290bc2143c7b840db82d2036a0d9c1b3098a2b3a0d9c1b30d260acc37584ab0e2e0acc3758339095513161a782b385662b3c0d9864d05661e1a1b0c4dd0db10ace0d98693056506160c286ac85671c1c0d986eb03aa0acc5dd8c3f277e3dc45b5832915dd0ace37582b3098a0d541b042b3856630dc2138c2c898b19fc48b8af086c319fc87d89170eb61c920d9c09903662f8429584da836702640d984c50ee214d433f836105a219fc87d875b0dea0d4453f4771898a06cc19c8717987e19fc87f93a506ba1a145778e5116d50ce633f891721f60ce2262c7710dd612ae6168c37186a0acc213c67d084e20743b0864b071106ce04c852b03650b4633f84ab29ed06ce3c386eb0132137426287750f2a19fc0d98f7304520b4461f8c31101643f2168c67f0bca1c5c57741b383660b443c24795813213745db8c370cfa4efc5b3822915d61c5eaaf90ff06ba1ae2262c4c5065a13143ca83290e2d1e565e3832915e11e1e5f084db97c6540c5f244c5813214ac3c2827905a230dc5f093bf16cd0b4633f84db098a4efc16847858f0e19fc3c24791824605dc0184787976e30dc5f081e316cd1d163a28b6a8f0b2f1c168cbe50f0a43fa165c2cb05a203923c2cbbd17ca0d7c5b647778d6606f43bf47758e0e1bac0ea46b58c661ad23b9c0d101c207423b8c52b01311d9e00d82648ec755dc1bd874b8aee1ac21a5c58106951c1e38390d901311d165b294d316bd1ceeaca83d08e6f0dccaac47258dea2a12383c3570e0e1c5e3f08aea8e0f0d5c5e38af08dff0a7400386b081ff091c07f82428df3091c39b824281ff03fc03f427984f22ef2375d12b013112aea5790fe88ff03e4059445788fe43ea04cc09908ae2b3a04cc457013211fc8648ae8802b00542554477802a11da1cdc01507350e5e00a839686df00541b74185802a0612275c01509d50a1600a82848dab005436a4499802a12622f6c0150bd910c600a84308a0f005428346e7802a46e21c0c01507010a9e00a82a68527005414946e5802a300236fc01510451b6600a94f084bb005412e41d7802a075a001c01500051b5e00a8a2a8da30054a204011802a0042361c0152a751af600a929e8d77005441946a9802a44d2351c0152b711a7e00a95f88c5f00543174697802a38ba337c0151fc9199e00a954a895f00542574645802a550230ac01529c90bb600a82ec8ba7005487c45c1802a3be22b2c015151d151e00a91a68a8300547c244f5802a3cd2277c015251512ce00a90be88eb005486040e5802a0392150c015096500c600a803082cf00548434099aa02059c5ed809908fe307487d875b0dea0d4453d416782ce115c15089db130e11fc3fa87a70f1e049c826816315d24e2c2c5863115ce156c26b855288af0d3c04c42a1a45a0a82146c0150ae214bc14643258b6e52da150c47f05420c945f1891717c90c9604c8325187e28b419cc75b0dea0d44542432581320ce41a78aee82cf0d4c04cc099064a059a1efc4e5247a08848ee416782ce0f7c34a832f159d0f7e23f809921fe0d7493c43af85ba169c129828286c343246174167813211fc0b38c3f17ca) (ReplayFast.packedGroup 6 0x203e99089f68fef06dc04f9321036719f40d989a081cf065c07384270812027c3fb85e510074c8455847458e8a065a204c74b2a0e1024a09461fa6421eea213c09f032e121c3fb85e5032e027c30f9209084d187e3fb93210cfa027c55794d31551109e584935715610ce604f880281cf065c07384b92412109a073c09f06721fdc2f280e7013e19f4990849d1562290430f8aa890170ad43d74803a1122ad23fcc55b2201109e04f87f70bca4e943428b8b084e2d5a3fbc1b70f9b027c3e647e98cea508a3f0c013293a059a3ddc09f16f617945bc47af891e1902317c4dd0c5d1a7e1f4869e8b07160c356440d881a50ea3abc1810aad06de07381b68c5f14a431780e52482160c28f462fac2e18bc3574745813e121a32dc3c30766199a243c3e90a5213741f794e88577156c92a427f8cf20b94a8941b784fe3ba400986e925a209fc0db834f032e027c9908b4b172a2e6c53382531afe1844a2641b784fe0d3c32d86432642027cac3867d274a4b44335940d11822e5445f8a6716962e3c15d82bf04a64d249dc8d7f090e06da32dc09f26424b445ae449184a63d7a19cd32113a909fe990809f0cfa2a9419c92d11571065e0cb95650f75065e0cb83570eae196c13f8745092244ac3f48a448923027c34484c50cfa004c248835d247a1fe408447458cfa196c13f868921f61f743f686fd032e0d4c3ab809f098a224c3f08745030e29146c587ae8e8b19f43a247e98cb609fc33e87af15de53f4579449194b62dac98e8b4c832f4c843ab865b013e1a2413f84c5112619f45b48a5b16d627cc5af90fb0fea1ffc38e877d032e2d94248912b16dd12462489474832f026c251926f27b2108c21483a116c64b3426f8557024a058c0cb427f8f76504c108868900261eec374881b0cb61d5c449941303f24f6c1e583a116aa027c33e827f0b5219f43f686fd030e2914579804d09ba13ac55e427f94b627cc5af827f285a4f6214fc56b053d196e04f85eb0fd2196c3fb93a48ff316a426e85270382491c1dc84ea8fef211c5cf429f853e1ac232dc7e90bd6027c32d93211719196e3f4865b0eae16a499985eb013e19f487d87dd2112509c5b947f1973e4e923f5c4c901ca15cc1b842c5858a3a4c6cf83fd1b591fa607387570fd61fa49ed8b552826004c2d4801527351fae99087e90eae4f6c1d085a926661a2400986e91036027c968867d16ee2e3c4fd93ad14cd1fa600986e9013e17a43efd32125a22e523abc7570f7608443ef47e1a1122cf23b1c76302ea15ac14e47578eae027c3f04757813e1d5c2f587cc8fc34c8455347dfa8261eea3edc13d00011f369908ab48eaf1eeca09821100261ba43ab87bb27b60e8412847c984a61e2c33691148f771eec04c865b8bd617a404f865b26422e421efd48d07bd196e3dd80990bd2027c33e8013248a18a49f695010ab6160c373865b093a43ec88087dd21122e2a3e0c3a718a11eee04f92d122de027c2f4932116dd1ed636f85dc8f5f2b3c2f58adc8dd7171c37547adaa6204ea3d2c6b90cbd1e6e2e395368f0b0ee43c2409f813e16a411495c92a6e004ca0987958e72084c0184787822e563a3c2c5a907960f9a3bac7730b3d1d2e296949e8e4b072c2c2471795860d8c56b46f184ce0a9480b4409881208c451346eb89f219ea07bc1c301ed1b4e1e586bc8d9700c435e86bf876e17222e9c5d1076e174a35cc4c1096203922ebc4dd0d85163e1ba874a8acb1b9c07284c10cbd146e1d9866e890b139424245198a021044282441f819a03442c243ed89be19ea1f3c1670d850df61b980e4861b04dc186431d8cea1b542804279a33e03e4a8b414d8cea175c29240f3ac0e140204fc0f3045220f4344814d04f21afc28c858f063a184431485650da6424404f86b906ba156c173832707da0f9c1be431d81e6053413c85190b1e1afc114883d00260b342f0831d07da107c374856487db4fb42b292a90da61f9435c87a7052a4b6458a85e915cd0c76079814d04f214642c7867d29d603cc0a685190d1214ec13c82290bc20fb42ee86750b1e004c9f68845063a1b9c95491a90cb51466079814d04f25404968856484f308a416f832904f218a49f68ceb0bc1107e2ad851b12bd0f9e33a85190bbd0df69249582857b016ca48414d81e608a400983e929aa0f9ca4e8e150c2218a4316814d0d96156c37580e50dce01f4263841f048a106c29685290a221b5c04f86f1064e0df415e939f16211bae2b9857d0de11b2ea6a862d0e4a19d411483e707d2004c89895250d3e0394373807b098e091402d841a8d7f53d456c46b9957a17a45624279845209e231ec2b9233d0f9e31583e70bc109e616f832904f10c762b283570639163e57485e9163d159657985e9165d053611482df06520d3c191814d063d0c761948270852f137c2c74279869e0c7c1919551038e45e4a85414d838e45e41be814d0c5a45fc20692d683674e94093817881e71a240d985e901e60c743c240f38d1206cc2f4878501e606cc2f286bf0a5209e458685e50cfa03bc952427984520fa470a95c900260ca435c83230f2a1baa079c1b30bca17a40798be3036617a434482970da60d4c13c40f386ae06cc2f2867d00260fa42b2872529aa19d45918b0d274a19a43418b390c7a18fc07980e500fa1e2cacd881c8d7f1c9433a822907d2))) (q (q (ReplayFast.packedGroup 6 0x17c642787690be22022477c6c7104e11c2476c34f296a504c262812506f216cc3c688ea8f9f43ac16c810708e116ce17c84db0b65038634a80e0840f049c00740e1869e0d5c07088ac8213560412040e1a8260d3c1ab835502120c1433c82e305ca19dc2ae87cf098a213c3b482070a0a1a5c0ea800f009e2e14abc923b02b20384997410982120d3c0cb884f09960de41aa9413098a16cc1e688691186313481845b3832e0be41aa834f27d604dc09885b50dbe16cc86580d5117d042608482f9069e0de426d88eb8a764032084c2f9024a0d3c084941309b61e32473c8a917892396461900484eb3f5c7d482751c890cf64e389ad138a272c19e897e91bf08b42f088dba91e0aaa45fc641117d15160098091011e0de44b7884f0a8922fe047837912de21c4470897712e6213c7f048a997de2dd45458d8b18ad207e636881f1791215674e8ce907fe3a6a1cfc679073d10ee21d8897205a0ff481b443ba07222a4822441997a2326c5c98a9b117e31a210ec21d08750aae15582d88083106424784d100fa1072004c379001221548229039206a010472548d798ca235c630855f18e52366002824891af2fc4639809516f923466328c6f0946311a463cd9b208a0fe481c478d8ed2213c40485e9075613dc3c6878f0f661f94951868a9187230c4638c68917b065c42788bc919b4d24418480990122d441b18365167d22f65e88b93192a0b7445e48cb805a110c1cb95dc919318344158606918f0e9c1d58c5291870ea41d58c46917f4f1c64a48bd97a24d2454d48a5914a2a3241dcc4d1075081e2f482070f16418c624468f98f6319c3478a30916f0f5496888b69177271c4d689c912fe3f844e548b7801e429c4d948b5855a42cc12548b383aa32ba458d0ff180d1fc62f287f08f9f0de43e7479387d2176c002841a82cf059c3c942739fbe3fcc1398e4a915b0de40ea8197109e3daa036c19700d922a61f89034912f0fdc1f990309067225c41948a598da4d245e44899a066365c2009046912f17ac2f489c29117065c4d689a305ba065c007897f135a27144e3871b8cfe4d22170c2e10cce087438d48858cfe4562440d5350b6218847cb40df81be033416c487b81be0b64125464b9ece192c7bc471b8cee10ec333444b9936184c64a43e38a5a0f8a21dc43b0c1911062209256817302e464d443f947a31bc6428bd70e362722036cc9f17322f540368c8c886710cc21f844a90d32a7c64e8bd7173a31bc9e38ca090c719e48b8425584aa3b823e0c7c118cd20c654d85e7153d133e23d8bd08593487442340b9946631f45e8812d1725028e64f8b99222602e204bc831173100d624684ce8003028c1648001006a396c0ad80971d0d112e9a6802d08951b6e08386da90a314fc6de48418cbe196426084b1056e476c42080e49093216c1624835909220d41fa83ff206d21268188d8f07f240b241cc8391a19211e2d885a0908b16c442d85de8b43340c2d08030800321140ad80011d1a09cc74448459be63b6c1398ede908700b41e94037806e2a72414c82910860ff41ff8dc6908736fc2009074907730fc60984a3186120e677f83ff1de920d66c883f11b2920c664f8c9514722f544188c82906727242f389c4906319fc096482f846a3852416cc4d18b231bca8f8c9090570ac41324829a0b641542018da4904b01641e948219346418c4d240b9947231b45ea80b919051526016801d02750a06140947a806f2a344108a9a806b00dc01a8000858b0b142a44823878a132a0c9c19320fe40043249074873f19dc1cf48218756426c9f3481f84a62a3240cc49f18b1117e25083a708bd1c2e38581608f170eac336c6810d8a1e2c3d9866d0b7d205e373865e902b130c96383112511204635e85d6901f0f2c09992cc90174bf436f86c28fef026457944a78452129a3d8c7f3269e1ec4951465d81ce418a06ec3a901b911d6373865c84f309e423a46b783f21ada3efc133025e1af238bc02d0b411be638b8b2687c709fc1f18666854f07e437c4209a71e0822013c027054d1e1e27d87868e5712f423846bf820a1caa2d6c5ad0d7d1176042845c87ab19f41ea44e189c253ba0bcc66102f11bce1d386f28933139424c42a780360a9a283c33f0a0d1f3609b83608f7740e46cd83f520690a7e33c829f2b8d138e33c84e309c218541824793836e4e723a2c4e70a49187e1d583a9178111f626e939b038204c436c43b187620efc12e43e181aa0f82215c2df065208a41918155294e1852213d0dd023a14920bbc67929de05da204c7e70ec21f8c36682c12c4652a20bbc2e3061a05dc33341f7858245d20f0c67d21f61f74884934f0cd21a144d28b7f0c6227ea0dbc3c307660c340b3842a83671b7c0c2419781ce2f1a0c9c47d03c106161118243048e07dc152807d05b1039e0c2819701ce06dc0d94185884e3ba4073c09f01ce17949908ab101ce17940cb8193013e004c0c287de83274c8407385e5013e2e2c0cb899f036e19f420487bb21f61fcc3fa87a321ee1c740c9835713e9064e09387d90b16064c3c98b828813137490d852928ba2dc42ad93bc8367004c0d942098ad60da4356863f0dc9039e07381b706ae1f320d9d4972946102440581858a5a0612073c19701ce187c10481b7013e203c0db809f264206cc5bd461f8e8a06dc04f861f0fee) (ReplayFast.packedGroup 6 0x1e42f040d180720d3c1aa8021018200d400483050cee542403d866707ca0eeca1c839e80730d3c0108355018200d4004835705f20c0c01c950900f601f4658813b022e1bbc8df40398a660342010c03501ae01ec01c8203004100e601a800901ae01ec90e803907c60c1206bc0352a12002201cc5b1243a0d541ab834f05f20c0c0c280d701c201ec03e813b054600e408b8341048503862d8921d048e092c1138f5901be0a8430485d90835035e09b816680830de48064039854618247ac8242801300d48578355069e00e400481970182213c11a83d521f61a6c3ff875501860fa402094e1083a527413f807b060a16842068079a01e490a020c35700720d3c1aa8009018208d401a90af032e21a442781d507d210641bc804103f2080c10782f70b4201e446f85a5082e192c44240c3832e2a840cb8c9f17b2301c6c58ba080f30f540cb90fb0ffe21a4427837907d2106c0ea888b0066095445895790ed6384404b89f929562822020c039069e0d5400480c1006a0c1433c8677008201ec2078667284610cc1cf4041806a00e4182867706aa01e2004c039006a0d5400481770b62487418282070cf201ec12e82e107ca01041dd400982ee0022010c2f7059100262d8921d007200d4857834f06f20d541ab8305004219e417183d50aba035c363807b081e105c417866703aa176c50388cb0c221d0400490fb0ffe030c70885b313f2282497c8a3e81871da43f8884e807300d41aa8357069e0be418180e10182030c068803900f632c409d8117237d034609b81310366050a061c34f01c2065c4278355006a42bc181837906ae0aac1ea84190d361d5401c86c7082e0b1c238900b04d6239c06188d1075a09d201cc24b048e089c3e782d901a20fa401c42ab8a5200d2151d58105b1081e210824b083a037cac087d4828704dc35140e186aa0c0c01a82f90b62061490e80d700f6193206bc5b100f31e4c125403988364cfc1254035a96a00d477484c4806b01e40cb94b506aa0d5c1a7803503f2084410780d707aa050c01c83a107a61cbc2e1809680730d3c1ab8355296a01e401a81f90422035c0a1820f01c200e20a1c3d5032e230c2f888bc81c300d407094b5069e01e40cb884f06f204740a18101264d050e1a7837901c201e4a5a8197109e00d408e83552af60bdc1078203060603041ab8143072e15a47d3925304aa149492488ba8287122438b844c823b10eca1090dd08e215a48a7859e81af038401a8303273503561c9890b023a1dd422640c1832e035406b88be806b0384a5a834f00f2065c427835506ae504c23d83d5006a0e840608143060a19e416d82e52bba025c05c9291119a133a0a1c2f9054503061c9882507a60c1400c8679006f0e4c485876d26c2109a01ad413296a11ec1ea834f00f2065c427835506ae030401a83050cf20b6c17295dd012e02e436288a50f665454804812d147900d6060941301c252d423d83d5069e01e40cb884f06aa0de41ab80370d8e458423788c3205e391434d875511ce114c818870d020200d42ce4037a96a0d541a78357040e0494a0984691186092c6c7903121d656142018275006d03060a1834f06ae0d5407094b500f2504c23d86c705560c1416d82b10202122403f801d089a0b940cb884f06f23e9c0608f6a85630f540cb884f06f211c44619421205a22f445288970f150aae1aa835702861b1c23d80e100f2458441384710b3e1524a52414381220384a5a834f00f2065c427837906ae050c182867705ca09cc8a8848900ba199c1cc942284e720d43b690dc828711ec07094b5069e01e40cb884f06f20d541ab827309121524a17844d097e3e9c43d814284e720d4a10824b21d611c2010c021060908d62718504840f40342cc8f6a80f3487403c81098406083c17b8846814b09cc3e3407981b211ec1a780e1296a16c490e835506ae0424182867905c60b942ae820705c210f43a0843d098a16c41bc81e300f202941138f590c12176411a90a9009e092c46380df216620cc0ac8b84846b0de480240a5898a078c2d88379014a013c120958121663daa052c4c503c616c490e85f306f202947dd86c70522099415895ba80f313140f185b1243a0de41d080a50d8e01e423882ab1eb208d430486110bb2544c2cc8e110c3e16ce84885b2855756ec15582428c3f28cc1d58a208b6755f44e94207869e036423d94b506ae0f34262837903c240140f1c0471012081c3c641e183c21da41d588088213036423d834f0b620d541ab81e3043a20942d888ef0212089c3e7824a821323bc08488f2852309d43e58fd683c7036423d83cd06aa0d5c1a794b5098a04943c682f90b620de4163854903c2078c33d8f590c1a182431a961283c716c490e8291048256048598f7483c3230c0f187c10bd607820f1c3a90c3e0eac2f4886d03c62fa223dc0e10b664e6a096c67f0bd211ec2f38ca1173a04b464240c58b620314994860c8b6752d42d9486d96ea21b45a748f38f9e23bc12048ed868203fa070d4b501c20d3c1ab88ac8be319fc2e284790b87170c45e40e181c205de17b820f04060b22070c5f111da0c1416d80e126be05dc1a7819706aa52d4a0984c507aa21a420c884f0bce1e2c45245f181c24d7c476830502ee0d3c93d94b5098a17c4475c37911d5029621b805d014a21ec07295810495)) (q (ReplayFast.packedGroup 6 0x2e604d827a815b28e44fc8a3d147e169c89440a587d246fc29194110bb6126c3f4405586ae015204bc5b1293501f687f8bac80ab0d5400080550a520fa413f84da80bb16c47cf4055828600041a780550c6a025c05283790b62000c19783e90a5a52742ef822f046e01741d0841100fa213c128880880fb075403e405d87d2106c6b284d100ba0324066884705ca199c0ac88cb083e218a052c34f0006050c00085b107d252742ef88c9045e08dc05283bf0836118c02e40a5a43a0b84423409780aa18d431b834f0b62000404b83e904fe340ca89949d2c26099490f4097869e050c2d880010006087490e83e904fe340ca4e85df0c2a00c411b83bf01ea017202ac5b129360002023cc7316fa510c5f8400186ae0d54001832f01a2000411f823d046e0154023804f215601fc07e948f0b3e58a42d140478006000411e8143069e0cbc068823f046e01540248197109e0de4056939b07aa025c0f080472069025eae48471280a13943bc81690b32036202ac3550b6202e41a780970cf20b8c17282cd0c6e57a402a804f0d2e183202ac049098a0de42f9939b03c6029402a92d503c20a447dd405580aa131204bc34f0092025c027939b2425025e26283790b6217cc9cd88450ef219ec2ef82c303c614542b1846f043e029402ac055012d02e602582f500fe032423e85b10f5900061ab800080732ff45c98365193500061aa803901a200049cd8003065e0bd41a780c108f902b661f8be518862db461e861323c500e60688001000600e49cd40978f3e20c44278379025a325c05c8bfd058232ea007c02b2bb900060008003065e0d3c0a180ad001e03141aa84c5093a045c1d081e306f20f5404b83d5008e411a062c355001e0e840568143069e0de4001832f000213140f183d5018a035404bc0471d42366c04b815b0ed63bca06ac833104204744e5868706790316001832f098a078c1bc80d6801f02b40a1834f06f2000c1978001098a078c068800f01aa2264285851301c216647ba879d080211e42678355018a33a2070c00f065e2264289850b01aa21540848479099e0d54062c1691062094c07040ad869e02b409d83cd08c20d542d888c9018a009a09dc5b1069e0de4001832f098a078c26282f302ce003a056c00305e602b2023c0471061042641c815b1b3503564198109206902b61aa8003065e0004262834f03c616c409d83cd01a20f5410e84ad087a02e40bb885b015a179c06a417799de166c28a867a822f20cc08b4047808e325c98e8bfc808f179c023400181a2050c9cd8003065e13140a1834f06f2078c0cb8177079a03449d082f30001015641985eb0bd22e7c3474001879a16c41978d0323c2484c30a835500360154464846101ae211442d954704663d6446388330bd617a40008a9882ef000c19784c5069e078c1798379001e065c2d8816790b62262002c245000a17820a1c2ff000504ee4248828815b2f5c51e8b9d139231bc0568c84826f112c64b40d586f213140f183d5106a484c8f08019095a1db406a80b9070e1e2c3088c6f17e21f4c546409787aa025a098ca6514ea0254550411d938e272430989ca822f271c4e489c51396111c084c9c5075626ea068c35701a1038676c815b1ab90346001832f069e13141bc80d103aa0bcc1aa84dd09b6065c0b4884f01b33df423c84cf092220c206bd0411b2e100c82340d180060cbc1a783570a7613141bc81d503c63dea051c82d1186415204bc0b92522025a03ecd311ef23d44aaa8f76808f43fc602403985ea136a01bc1d708e9003e00787ba806b013c41f846c801f003c6c783fb2059003e20083f31b2100262a488248007000c1ab8009001e46dc2968814801352d4001834f06aa0d5c4408009006a00e402380370422083c1e683d3072606aa01bc88128260c141e6867905ca00dc0d5404786ae0c0c02c854908e500e61a7835706aa000ca5a8881001200d40cb884f06f242bc262804700721b1c3958197109e0de44724039a15e0d541a78881296a00e447284bd023a11a201cd0af06aa0d3c44094b506ae0c1412582e5007211fc25e827308d1011e8578355296a0d5c181886b2ab6092c87580398e56239201ac197109e23aa004c00f006a00249cd4035885a003a010c04f21561c8c03f400fa96a0d5c1a7835500062204456400986aa000c1a78881032e52d417c830300b204c427d88ed0a8a0d82001c357006a0024023800f216a0d541a7803900060304010820304220bdc3a586d709724712010d0b50182091c125822701be0a843a54003a43a0424001400f80fa10548558020800703642d8921d008e00e401a90b500120d3c1bc835506ae0344182867905c60b942ae800307620e4c145824b116a0ae406f924d02b22e1400788b71c2225ea01cc035216a00241aa834f0766028c060865b036e16d401c40a3876648742d8865b036e00e61018038808f00d434c804680f3065c3b580a311ae54f49774047801201e41d0804706ae07541a783791ed503462d8921d06ae0be402c82c70c99011e1ab834f008e2024427800f024e13dc3c787e502f21f5a03cc487006900e618281850619002601a86990011008618881d10b4500260048035215e0d3c1aa8021032e03044278039046a0f540688203041e0bdc06b807d046243ec34d87ff0eaa030c37783e90b42) (q (ReplayFast.packedGroup 6 0xde0e681cf034a11b40488437006d080ea93820280e71f943d3807282cb4c0c29240798012065c5e385e90b760db4b10823502ca2f1c2f2807904e508d65e385e90bca08d2139d3b7167105965e380790bca2b7203ccbc70bd2065c0b285bb00f2090404c4079832e01e45e385e9159e2a9c121d3b715e508d611a8ab48483188ca2d41658b7600240b282430482502212ed3ab0c4216c411685dc82cb05940fc926a84a3108c126860c82cb00240cb825100fa059406c88950cfa2ac40069443149e2cbc12e8273165616c431985eb29362baa139c623000b0dbc002425da5260cdc1ae86f503ca2caa128c00901b2059456c4247801a0d6a107c5b10d85059603e819701b2083c0b282470bca17a45f68b7306da16c49db961f18b5091e0b2800904a105961078165001203642f4836d048317940cb8ab515ba16c49db961f1671087e2ad835d0d6905968b3820f02ca002455a821f155d083e10782410bd200240cb807915c5090610780090482065a107c20f01b2090e2f48197001208d403c87f7276e2b3a11ac19700f22a9a107d0630012036412383ad07521fdc11a9167032e002443b8ab90c4607748f6820e82cb05941214251a2ce2aa2121c009048603642f4836d0bca065c55a8add0006025c59c861114f1091e33e87b0848700240cb868d00063f1211ad1671555059611a85e9032e03640b2836c8483418c90e86e9160508d60cb800920c648743749167157108c604d84291ca908963148658843f19f4a69421dac721802030c6810f9100060008060842313843c8420fa48a18ba103c00923f1080e9e0830883ff15a42cf41e3a706137c97481e185d21e120e9d3c52986184467141c98cea1f7c28241b78b4200c433c83eb0a4906ce31195ac831b07140724185988e026c54641658c4251320abd249058a106c04c413b8d7a0e6a060c6332b5902b62c984af06e61ac2051c9c1085226e2050c63b0c72039204ac09b1895007e2c5855b003e0e1202ac107099900261a78001a96a000419482df04520c7c050805500124db41f0400986ae002202ac35700020ca416f8229064606340508157063e0d5402a8009011e024406483e1109621c447089490c1e07440b2937312dd002616f832904520c8c0aa8ee906aa015421587cd018208a404a832302ae02b41a584a70dd2039400490b3020e1f3c16a80a28143000416f832904520c8c0ab835500aa0d5c95e8203041e10ac16480c9109621c4470896f03a24e42000c00101420d5c3b740a186aa0d5c02a80a100020cac774813a814300040c2832b01410616000805523aa48f489580030c220d7477483d521fe061207ac5e70f15028602a8ee9090e13141ab80a10cfe03d20c2ca7517fa2d6c5d683af180504ee1ea813b14122eb45fb818503a50086010824481eb03d45fc8ffb1809061650489b1024e2fc20bcc0c900fd028e1e68099099614ec05141778cfe47ba0b3c4a50942286a0a1c60d0c0e18ec99440f5a1fe03d41c6413b81ea10fa09bc68121fd04c6288829c825b384c737411d86be29ba050c0a117f9045e84e91250d5d028663e8a3317a202845c94109837a1ac207ac69b21fe1d8437a8a6f06be2992070c6090c1616dc222405586aa015206ec0310526044428f40db8ab651b206cd27b032d035e14d82991f7d0356114883c81830b7c1ab832323060302068c0290122032479580b109760f4a062c1ff043a00c2061c03108860e02060c2df063e4af41a79179012902b61b98225063d02561918cb10481003e00788c880ab015403ec09f178d015600081970c6616c41a787070bb90016311876501b61ab2001c63323a90006774835500060d3c002832f109e0304000400586aa030c0028003065e01541ee8c9a80ab0014001832f018601541ee8b9280ab0014001832f069e030c00080ad110201541c280950eb6156c3a68a2d2c0a0dc440f405597a219fc03e400586aa0154001832f01862ff453a8b5b069e2eb416e8c070d0e19fc48280ad06f2000460180050b4e094c3a782830e9219cc308830b09ae085c16685e128b211f41f4816917de0f3406e8fd681870d3c0008355018322040cb40ad80060cbc1a78379015a065c42780c106ae22cc87f40c180060cbc1a780ad032e300c060835514e903064278b5b175a0b7438d8bfc815b0d5402a40a5887a303c24c40798c42025a036cd3102b63b1a02ac001069e2202026ccaf2885011e27f80f323d100067748000807328b43ad400186aa0002002c19718062d6c53a804d1759000600182fd06ae000c1978055069e0004002806d0a52085c0cb884f007219fc434888b008e43ec34d87470ffe1d5406180790c6228e44e889f91412362c50040798cd219c4977830b173101b60028003065e01541a78001014a01ec11f86c7082a105c20784710a5217843088197007219fc427807d0182011c87d87f30d361ffc87b87550a5a1a7c06188a910d213a41d68079032e213c1bc852d0a4a156c0368d7f1c4204c2052c24511b64052002c003065e01541a780c10072000417f8005046e089c1f480a5293e1074abc890b0f5e471c32781c9091a0a842c24005800a1b1c0cb884f06f20fa405285df2af2430c9218e110ab628e44e88a0104a602b2002c3e9000a527a01cc197026e00e464b8a9b1726326c5fe8bc325f1) (ReplayFast.packedGroup 6 0x48b42b8881b0012005c012802927b607f41e74053806e00fc9168571103600f42b7857329721b9c23f80b0807f00ec25e803f2752550ca259395006e09e201fd22d007600fc9d8881a807f504c01d944b097a00dc01f81ff2a2d00fe25e82870cbd00ee01d8599007e195c8bf80530c5613ba029c03b0b32197ca098213006e0a0401e8009007e040c32b917f0b2a0d6c3b9847700224704726834d05e6172433c83910a4900fe01d85990cbe1654a099395278208e40098091011602348149023203e3cb4185853f125100ee9169413006e00ec2cb84310cbe022c0488013272a08e40cb892f0616408a01dd22d006e4c642cd84c3274e00ec01f80530bda030c068d5011035030ea09914f245a00dc00680b1832e004c438884b12de24bc118894880a700fc0de865905521dfc1a987a8807f504c106803f0b36130c17a922d247a206a01fd4130b36130caf9932700a612dc8a79319245a00dc1a9834f06a20ab40e880d108ee06ec1a6867905f6065c2808e97007e0efa029c59b096e130caf9922d282600dc17e83310d621ce401e881b1ff20d6c1568477147500ee30c93a709a900de01d84bd0cbe0b4c0298103007616ac25e9639001217246278657006e0edc11a818b06b606f40dc80b080a716ac01d84bd2c72512c029800905a61724627865705ae0edc93b880d046a12cc22881c503160d6c058c60305e5014e8cf803a807f26e4af0897a807757fc9d580212c7200ec7d3818108821b9a01dd56f096e0b7a019c2e52b590086abf93aa80370d4c00d834f06a2008421e803b043a0b7402982151446030a010c03f00660d440108435016203e2068c1e71ff100ce1a8802100360d3c10a818b052e00ca061c033286e11a201fc01b06a20d3c010821500460a540c58033897650dc019846e804300849e09431051500861a8801b040a3fe427285ad0036084c7e982ed0516060c2ab834d086a072c37382990ac9006e1a8801b043a172c2e88c4f0cea19dc2d78ff91fa604ec0c194310aae0d3421a890b0396205a00dc01b004200ee21e803f0076086c30580c30302189c0eb86b90bed00861a881ed06a600840ee857f03161ae4058c01727060342010c1ed06a20d4c0d580ed00420b5c16780b10d7206048e3402186a2006c1a981ed035603b48f986590cbe07cc0fa86b9056a0914363802108dd07d60c094610ead07ce26084b3056e15540c086b883db0d3c0118435012203e62be85650dce58ba00dc351068e10f421c83ef1ff207d40f6843504c2197c9e581f503e6006c2be854701f24fac239847084c30d441a3843d07de3fe4130808f0afa1ae21f7c34f00450d1e1a391c685074d243318cb91966191c14143e580122ad21f1c68115550f86869842e87ab0aac0ac43bf84161f6a1ddc12715550b8e6a982e322ed0ce636487dd06721a421d8c39f13290ebe4c789852bde43221cfc8130dd10e6e4c5881304fe18448e8898729920a344c74061930a01844c1427f9d5226444c591d1130e0eacb1b942513190976ab28990814b16c406a825d0b9601e44c84061931e57bc4c590fb0f4601844c4839b130e57bc87d87dd23a20292030d5ef21f61f7405295ef131e262c40e91d1130e0ccc123806104fd0e5e8e88986814b265c1cb9089013e2602030c813093a0ff42529425132a26348bf80a506b2195c0c3897d0c22018213fc7f50f4e261c1cd898921f61f44409878b13220d644be9481132a0e7c13f9101131a1274437848522fe15921cfc6950fea1e3c409855b073e2634a12938b0abe0e8409289990ba248d42e486b1291619d433b823910821af21cfc8132a4e0a2a1cdc3a7295a1bcc88c942509ae108c2ad855113190e5e5e38996842b00bc00e8214828f4f6ca098695028e016c900438d80122c1a1c3c365288d0e06301909c86e714f4226436f8a7a42a21b0c00902790d5e29e86e286ab1ab491286ae869700245844341841a036219ec2470af62442061c1830185003e2d5843d09ca087400743378f6e5482132c2652a690cbe0048186865719d433b8122865313f4ac7423b8cfe08ea191c2c1211e43f218fc0f119da0752188cad716460b04526430d89f20f4a185d01f08a6390a184c2650b950c1695b90b11a550c0e0048aee85ff143c0a342f9a56e16ac32b9235101a1964244846121521b9c96d818119010bde1b4858f0e6e03920bcc01702f10bd6004835a85e70bb41a642e5a6561962171c67b03d6047c36841318a2204c435842e1978e027c03c426986a609a2029c1e709760b8416e83bf00a611c2170c4bb25da16ac37842df8c4a195a132c35303ce099499587fb2af50b760f3800904290016311936b0009074e87d87f50fa21df40e942d580122ada164c00906610b1e0048b24858b0fa41f741c7819e03341bb4131838e04c2161c937285d0ac6a9791968557006442142a3aa5e46aa150c0cf24550a6615b865883930f040e485c88527120478841679426059c51742918abe44149c540c785d6031a04ac09515210a2e39c8c4f0d9501ae035818684ff1364a12910121420e84883427b8d022b9213ac681161909ce36981c884771a04584423583ae195a0f8c4d9047507361758111039900ce0298032839f20ec6488819187d07361148322818f13a406340ad8b1e02b2057c51b0d4501de0f880af00ed))))) (q (q (q (ReplayFast.packedGroup 6 0x514441e4021812a008458f867f15ae2c9c0328a4d164656f4a7e8aae812b01943108b230c22008458f867f15ae2c9c0078b25149a53343ff92f9155e0cb498e835d229a1be2010cad7164e01942d8800f164a293491a927b074207e4010920907822be41c6868125ca43ec04a873f0ffe278c1328b2321020934ad6861125f24fa4557402180ca003c592889101462c8c31082f90041028e032800f164a49ec56b8b270b6229341608695045e0cb42ee8aaf0c2250f2032ca4d01462c8c0328b1f2a322b5a032c0a31646003c5928ad70622061c5268695065a2abca328b271d52474486c861115d20e3434087d30fea4d4c3c783fd09420194ab940a3801e2c94051868121b20e32051c0a3164e003c59293bb155e510c56b40a391221ba204bc68b0fba1f8c39e86cd00eb420403a94a880e7072440d400f801e2c7c03c889100e6025c37480a300e7027c12b8072812f061c5918a4d013e0c4498d8b2701862b5a007c00f012e028a007c097001e48d204bc0a5032e18cc056809705dd02b60569167155d02b60cb863328a9029644886e927b6003e00780a38cba2c9a007c3a1149a19f42d580a313c6003c57c80d903f20252007c0a307422c9c34183c5001e4ab4ab940a3964e1a240518af908a20ef417790628147113c05180a52b5a048430880d900b62c9c341867d040a036c10140a581b207e452685ab0cfa093418483112129028e06c85ab074a181c1028353105502567a9825125a501ce8318b2680cb2be4448828b09da16a4a0982e327b50186b1e832480971664151403f80122b0a01dc03b00120cf201dc1290c7e15acb0c86b1271e549c1048353007619e42a895c704421d8c257831b2842418201dc03b271e0d4c104813f0ad61bdc01f80ad08c61bfa01fc6f7041215acb0c82c280770024094863f0ad61ac49c79601007600fc94c85550386012c10484af00c9012e0a08d4f282900fe2b596190d6204fc9c7803f0412012c05682c328420c6470a404b87be00fe01d85a900120a7c1f6813c807715acb008009027e04a4030832900e600ec14f8139027a012c26f803f02ad01ce030856b2c02002494c8555027a05ec3b1403f801204a431f856b2c321ac49c795c703860a7425792b3007d0186094863f0ad64e3c2c7942b00c212bc8958065801215acb0c9337285e1bda030c0090ad64ea41048201190204f2029ca65023a29d201fd1af285d00ee272819f2b8d00a6004801b803600ec1d8803f0052265a01fc0530a6e00fa029c03b130e014c4c880650036204c14695ef130e006c07683b080a7006c1d885e701f100ee00d803b132202944cb80d1131e0b444c2403b9026006c01d86e9132900ee01d899721b200ec4cb803f8036261491680b2807700ec06c801b247a0d744c2805302d900ee4c4898f012a261c01d80730d2100ee00d80e70b56587a00dc03f21b200ec4c495ef1332006c4ca80610162261c051897d130a0b04a9440b1a3a200fa030c03f0036265403080b1072d018601f801b132a00ec4c495ef1332040c916898f00c206049de410392fa00fc4c5803b1312006c4ca95ef12f21b143bd845f072d00fe4cb803f013e4c844c0403f9332418c4cb403b80760e5c00d8995007657bc91680ec8077113c4c58999003626544cb80a50d06264401d85ef130d006e4cc8183007e040c4c88017037a040c00d89908207040c0c5403f8306266401f813b0037005c00d403f8306262c4c495ef1332265c0528991002e03644c78185130e06ac1d3849f12f24f6401f41ab932e206c05289908307266496890d9132d006e4c5898f075e26648e88183130e006c3dc8988816757bc0594183a3a24f6c4c881830275006e0d589910d2a262c1cf8999131e0e8400d898d0abe017c3c487a30b1212742d483a30cbd06f60d58991037a57bc1cf89991a52265a0dec39f1332019413641ab873e062c4cc4183814a265c1cf81831331062e0528997030a43640c14185a3a209b20c0c55b0abe06020c1c98b130e0eac4c78985030626549dd898106ca0cdc4c6801b803601820c1c98701ea262a0c0d297131904ee4c880a5132e04ec86c898a8277264405289970d2626242978991030204ec4c34181814a47444cb413b931e04eca59898c8277127c1d6867f24e6116421187f924a9040e052922d132d03e607c80a5132e040c29c8535130e1e2c4c54103814a1a4c4cb40f9814a265c34980a5132e19fc0768531130d03b67fd898e814b065ca818995014a0e7c4cc40a58c3a02944ca40d1abe20e6c13f86291329030e2048690816743244c740a3814602c62f3825c81471284ab289910cfe0ea422381870b62074a014c029178d0256a3787e30d9a262425085eb01b2194c4c28053858200fe106897c807748244c440298bd617944c392091321005e00b80290ded00de85593270ba100a68d1803f007600dca52942f0b3d005e91680b100a60344014803b002e4a32014c03b002e00a40768037007e028c00480c30992082c09e8e79001a02cc1df8185012a14fc80987d881db00fc01b93a70052002400b803b251a04f41058e72818728e45148429143d028e05189c68163005c01d859e812300245784053802e130c7274017802e46dca0985a9045a4f2a00bc5730ade014c32f86590992005c31680e4805300dc0cb4017807e) (ReplayFast.packedGroup 6 0x1b24008c15d001a004401fc00910990046050803f0012004401b889b019e1c7c38e87ab0ebe571201fd22d024100ce00488a6802304849168353002200cc19680850112020c72081a11e5100460198011010a02240418379007e018447188ab06ca0202030c011006600fc1bc80850112020c03088c106be020679781a11c8d01860088033007e0de40448363197e021404392ea807f021404488c5121223d4457836b22da1d4c3aa8799100e4abc88582bb11e100ce04280330ab600fc9dd8061118a22bc8b691570e61018600493bb007e00cc2ad8085010e21e409f8874807f004401986e12776238c484808501060de4460835f1bfe069478440338106021c0198061007e0684718403f80c200441ac8085010e0204070803f10ae214c09d92ca807f020401f88c521b204dc467403f810201840088359010a020c043833b0ea21cfc3e180c5007e54d44aa926904fa515c4a840c586b20044030808101c2157c042808706761d343ad87510f861dec39f875501ee0314083814111e223fc21e927511d105060428087067604ee3a6838a820f020c043896b250e23ea07bd535018a558c47d40c58112021c06240e1810a02240418087121221cc471833b0ea21d5439f87c3250e25d4a9a8971018b17f4331869a810301840198081034203dc06280e081ef0d941b588c481c322bc1b188aa818b020c0438180810300440418087034203140708e2b03020202070c083010e06041bc40c591c6242404180871c6a03dc715835f03022302030c03306b201840a0854f02d10206350890911c60d7c46040618c0a0d641c08f9680670d64030838106b20184019826904d6038c017933a806701840088359010a020c30280331c0e32b47a7808101c23d0c32b85611e4a192406240e18c0a1c4c09d88010ecd00ce03083591eb200cc07082a5020e028c16c413b88c64b7a070c5f301c2196438940e1801602fc05e8085010637e47058e091bfa02a6469920e80670184302801106b2021404180331c0632ac7a380810cae03142b0816b1e4102060088080806701843028359002202a401f803312a219fc04040a98152195c062d29502ad02a625180a901422424474855f27f223c2054c85d10e64fe42af88608143020c043813a807f0214041808711ea258401f886512b24b2c94292868103021404388f512c24bac01f40618e06021404381a51e0900461ac8081010a021c0b694850306018435886ad2ad202a405081c700223c12050c375014102a6301811681430214043870309ea3c12030c0a90d5e060c1ac816d030a1c0ca428009010249e4b0b80c500c24654b1e90c680c3028403080a7088903160438085065a3c6a054c18306b205b40c28703290a002404081cb015215eca439191218e029c1be963c815305b41ac81830d560614381948501020214043857b0c1203842dc80a9018a069c19585111e3906167ac81170c0a180c35795e50a2a178a0c1c16d06b2060c08b86030d5a1abc10c95e4830706840418087033a38320c0c32d1c5105b61ac816d010a02240c081a51e1d06061ac81a102db022404180871c5a117408b816d0d621abc2a58f610ab905b60418089010e38b422e92f7065a39020b5c6471e890576004887c82af0214044808711fe25d446e894502ba4b2a0a0d24f26860dea09fc6870d4d04ee94394df0de904a6093801a82430024450411d80122b4a067d26d106d01fe16481d51ee50186004806080a304e4028807f02aa13a48df407f80a214a41b0405180a213f41b0405180a201fc0aa82eb064101fe004802d004a006401580dd02aa56d424b8051027a033c03f81e3002e1ba4392407f805601fa067c019004a00b4274820f0056037439080cf003200b4a2a83d0819f00ac1e2807f801a2972028c4e902aa0bac0168019004a00ac004813d09fa56d406e855b09b60734196941324920474855823f00a201fc07e8ef7001a033c9fb813d04ce576c712819327722a5208ec2eb001204f40aa95b509d200b40e68025003200ac06e849704520c9c0e5924928260cb426d82450a820aa4165826721d604741998f551f263d6c4db87270e66386ca0d8f64823b4fdc0e5855b22f215c47c8809f27720b1a045c6e9023a0cfc22a93bb002614ec045411d8192491422a84cd0c52195a084c0cf2301040e4c083bb13a903e6272908a81e3046c68140ed801202b206dc009006d035e2bb81092a85034607886ec813b03c4ae9408f8bea065a03bc009159d014666a8051027a01dc024408ba04e0c1c046808f01163d2c7f48e5f01a23c0418b83151f92411ca9f81af013a3ae4086819102d6461c388409da04e0344780808f1fd20c5c18a80d7011a54fc823808b1cbe3d2c18380db2316063c04e82392001036e7e48fb30e6a4bfa068c08b1cbe023c7f4808d1e96009481383070ffa043c37d87330e1e036c75c80d10626411ca9f922305364bfc0c7914b1f6503460468f4b0ffa1c04897808f01a23fa206dc307011a3d2c3fe8701225e022c72f808f1fd2409c0c888872a7e0c4c068d1231f91028e31080a281870e5418640b38b6a08aa058c1ad2bd502b619c8b36814b1cf4ad6824d2101025604f869080cb07e406c4033806649ea01bc00d001d00860808036801f00840078b252c560192010c065001e2c9404a80210147)) (q (ReplayFast.packedGroup 6 0x81a002c00915aa002403a8077000a01c458a802516320194026807901024ed401b84a50b221eac3b086f506b2292a03cc005245a01d403b8005006e01c458a8025163212940328aad06ca032a03ad1d1000901c6004807100ca2ab2038c00500e212ac0404065a776001602680050106065c1ac835311010016002819701050016041807900122b5403d8005010601341ac8009155a292c04a809f0fba1f8c39e86cd00ca01d2002c083009a0d6400486850132001406c81f9163217ac04b8a4a8133002458c836501061a14026835900120264525947d070e504c3ad861103f2029204cc04d06b200241608a4a81170eac03b404d8012022c58d800915aa01342c381190fae1f9c3b0838506ba4b4491e8080811748b4026c009009a022c0128099162a19fc03880810182510c55640c1a776022e04c808b010501e603e80788117065c00486dd009a01f403c8aad0116510c0404079a64201e45c1404d80122c64026809980122b52026c0db00120264560804d000a05c42528b1b01960d7c9dd8aac809b002404c8ac10f02002404c8ac106c61a749dd8379155a07540264099801200dc060809900122b540678a2d21b22c12067c75b0f460e141ae83650102001403d86b1094a1632060c0c100122ab204cc0090182026419c8c84813302645fb932116a5026600486dd019e510c00486dd299e0262067c005019e2e040b88b86819f00140048b1b006e1a142f5868b094a0a22060c07d019e03041a893bb152103060048b1b006e2b54a6786f50d021d7c58287a70a6e0302067c07d27763212060d3ef00ed02661a88a60812300245974077818201dc004809101322bca048c0cf06ca0e143ac908d0eb6024418194ab065e16c41b283850eb2423497c86110eba1d2487f86650c350246048802521b2115a067c009154d026604c90d9012102660068077001209ec0488099004a0c0c00494cf14890316160934a81834eec0484089811200da048c091032e0304048836d00fa0242060c09100fa0024060808b154e01dc12180908183030404883030cfa031406794cf14b5033e1a08090818b4c8404840c1812219f43f7809121122d3200fd1a30d51000e00185a9032e18cc12780c1256e34ac1cc801f04c61aa410980d8803f065c38a95650007065c0628099019e038404a87e70ec21f943d380030d12002401b80e7023a007c2c884a50159039e04a87dd013e4f72070c0cf012a1f9c3b087e50f4e000c0628099001200dc56c801f0b22129459540cf801201e4001803715622b643429317043e427a062d621032d000e0018196817f12bc87986e4804b009434982ff0d29009601286950472504a012c65f0d26009420b8020804b1a4c004865f0cb2005c28e85d9048a0314260851327b602fc01280d300260ca40ec879d003502fe28e86930cbe1ce432c93bb0bb2091406285ad0b524fb400b88930426127435480bf0d020024064c81d006d0316109865f27b6102c2959200817f202408e80cb071902f67268246815348b41c640a18116224c922943522ee022c00b81971126436492294352b161ba40648013124a25244b7895d125e1334214849f20dd022e2d585c92b3e468c31181b30b5658e400b81e50116160cae182af06ee0f2413186a8808b0024587400b8016011204dcb8500510226a448afe810f1a5411986930c5258a49f640718d3a01c2042c1c3038a1ac2038c08100e21a4c9f686290d2a143ca2785e080e301ec86c8071010a0e349ba8004810b0204498828c80e303d4002c08100e200140048ae723a2020e0048b1a800b00140418099010a01ea041c0091632020c97684bb0ada52841209262810b09040cb4005801a065c002807b80122c62038c0810012021458d8ae7010e1b7456a808905720b045258341162a01e4043809b00122b54447822929c6091400d807100f6191434887e50e12057c0a294e7064d026e0048341162a07e403c8257212e061a043c00901ce17940438b1524120c12044c08500122b9c58d80890d0a2ab422a94d5162a18446d7919c81130024042934f1635021e31980e6810b4744041c00915cd02060048b1c80c3144c80c4057891a063201fc3a12b3100ce58089eb0136294a008c3010b8e015ca9881388017004403087dd012a01843ee80810022002c04180850d0a1a2c2f58033007e04ac6c083e910b100fe01f808700660204a958872807f05740428061010e00cc00587ff01024be4308816f007d021e01980830022057404280610fba1a1434585e500161ffc040886702563b3c69c8966806700440ae80610eb6021404182c10fba541400486850d1617ac04080332c42220a041c083117201843ee80810022021c1ae81e525522302043c061260a0572005c01102ba002c04388ab00c21f74342868b11c61d6c044838306ba028487288dc814300440058087115601843ee86850d16238c04085e511aa559438a40898102057400882b92b56237416085e510a654ac46a408780c21d1c040801102ba021434295a1042e1c640194085801221d2005c0610fba0044044910900160214043815d00221a0c5d2861100c21d6c8ba82b90c8e196445c400b810a021c0ae80110d062e9403087dd0e8e02042f9800b017e02f4ad0910f01524422044c8ab010701843ee9089002102060cb801080c3) (q (ReplayFast.packedGroup 6 0x652003c00d0006001c0d983a1009e000c0d98009243612740a5404f880a0ecc2088413002619bc05982230bc20b2446c4007800e03b200ac007002a03740018047836603b200ac41107860ecc202801309ba148495f81110dbe00c40f793ca800f0054027805b078e0064023800700ae0704a60806900aa0af4125807509ba0704027801901e602dc03940758baa1962034c4dd091a122ca014015808e015c004806900ea00542d4873a802b015c023806900ea002439d8c5d00ae011c0348013002e0ee4a099197099a1e54080801501e20b2404d407589ba004c03a83b90b5213aa03ac4dd010e004caeb91ff07a213cc36f86970db206d462e862d0fd6530403a81b102b2418203ac345034101a625e83b5008e001c0098069044e088c35c803102a642ac039c1d505923dc427e809a80d30f1400184612bfe0cbc2d3804700ae000c1d082c9054e05da023c00700ae0024043801309ba08a40238069078a0ed42588645001a42ac02892bf1016020c0638155059e1b9c0be9339064d01a611480132b920f44a09879b0f29011e11484dd078e0f2c15e80750db6149c0234007800e0f1c039822900d20af40e086da80e7001c02783c700ae01ca03ac5e10caa0af2039c13300320704a6082b10592056404d400780ea088c1148227002601cc02b8009010e00348f38029215602bc1e880310d72054c0978353000e0b2409d8254815f0d4caca407589ba004c039805700d2122c279800d097a42ac026824509521b9c2ee82cd0f6a16d436a815302e60842034c01300e6015c2f0865506b201a4855808280d33854009831d27d5015e009841308220f0c2028057015e088c05985e10caa043202bc3c124360f0c20287e100124fdc26384b507661044261849d00260e84034851900ae242c06a807480af068404f811300ae089c34f406980d257fc19786c502421deca63414b8cfe052a0cac527018105ae00481188297048401993d6825700cc652410d8592092206ec3c11045030685580650026361c0e3901b07223dc426e81c12736165c1b882e901b902e608c804383a600340f28033024202e403e801f0256021c00b808f000653340a586c50eb61c7c3bd8195033243fc0b1810d06ba06bc1b1836506ce041c07b8a3b0712093415c82bf1ea646dc02181fb02d6514c21184250181079605c81e5015a005c00194cd0eb618f41c441e38c22534435941d383ca02b205cc0370172041c0e981e321f61e8c0f280ed010e023c96c802303cf016404f40238326008a0f2c00d299e01f20f1c01f001a01f475e812083a7058c0e981dd80b200120e9c00d00fa00dc87d875b03a6075e37a80ac83a743ec3ad87a3010e023ca3190ba8173007c006807d21f61a6c3ad871f0172558c04740b98666021c03780ad024251f416080b9066a3aba03bc3f100ed07461fb8076839f0fd403b41cd87f201da0e5c3ff00ed07262018076838f0fec03b41c587fa01da0e1c3f300ed06f62008076836f129403b41b38bce01da0d8c53d0b0906ae29e8448834f14f41bd40058aa600120d0c5570009065e2ac8004832710f4002417582ea00120c8c579000906362be8004831715a4002417b82f6001204ec4ed00090166272800480a30164028408da45a027202bc08d00ad01ce01280728313094c1414183a19e0c7a0c0c6df036d05c62c8910310bd03162ad855f018501be037826f0e2901be03780ad0c22046419180ad023209bc0a28107018a420c07b8183299d03163a887550e7e052c84086b7000501be1378145065e02b408380c5006e35fc0018171211e1fb43fa86fd0f7a1e9c03792090ab61b3c03b41719afe224c001400f84de051419780ad024244ac00784a3030205c40024181815a42643df87d103021942062c107015a0cbc0478119018a0d8c330866b269106162518120830751549fb41718be602b40078107028a05c40c1861102320b041c4875b299a5154001418389be0ba409b8d7f0006203c2d4937107ce0b6c0c186630fda17ec37e81888307137c2fc937b0f8a058c3d385530aae156c21c8ec902410606160811882e305c426f85a926e20ba417595dd0b9e17020b8c00f0be6000c03894cd08461e8c9e7929882df021c40d416d8012023a0b5c3a900ed057e004812082bb0024aca83d282af002408340878dd208940048087026d025e24f80768007000c04b4071800601c2022c003008900ce00180328293000c16a40538006014a0a2c0032a9d050600181ce827f000c105413b8006213a09bc003114504ae001889e8243000c580411980062b7a083c003159503de0018ab681eb000c58740e780062a5a070c00314e9023e0018b3a80fb000c529401f93d6000e00482e100064c8403e8ab0800701f4001808f003d03662bd8004819f549c00240a185ce19ea001d2d100060024588807d00124b3a039c0a100e5030e1ec8004818358fc00240a78846027e2a8800480770da439b858f00760bdc257809e814b0e9c03b409f814e052204ccd530009025e0048b2c812b209419485ab2a61020e15e82450186081a040c3530dfd01ee68d853f1b4101e601d800480eb0b241384071830e2cb4aa78fe280cb149c813401f803e0024344807708ca02b200fc19700ca58e493d8205041a084c2d595ff003e2202032c07703620024401404d88b6) (ReplayFast.packedGroup 6 0xe683281cf1b85004e0098039007600f40de80511a4100f6828853f1e7100ee0e481c500f500e601c81c9038a369a01ccdc1037a415a009c04f0c2e072c00940338396073482740218d2a000a00bc1c9111100460cd81d48007001c001400f81160082001c0090006005c12340038006003c0b68009014205ac1a9803d02ae011401c81f6800700f400180110012423c00680b680230024059400386a6055c0088359001200cc01d8002807b0044076402b832611b2008c0870012423c0b590fb0eb6003404780112ac6041a011c55b03b9003e003800f0b0e002408c80af024100860d9866c801f021c00480ad001e00ac19780db00f25594001802102bd003e0158009006e002408c8079065e048421480230666051403e80870a2e03dc2c78117007e423c65a800f00b6015401e839d0efd00fe2fd93c9263900f630886ae8067021c00480b9023100ae0068009006e008c1998009010e046405c80030b5601e493d923502860d5c1b780e30aea18e43bb859e804700340088156804310a4a0b401f80b24dc200bc00d00230d4c008401582f60012008c009000e423c08c80f500fa1fcc34d8a2d21ee1d8438f87a303ae001c84780430ab603d400f813f0b16066401b809300661cac01f818a800f008c86c8011000619fc0108087000e03dc04794430231001e1a7800d0042021c00b90d9002202d40158003004613741648379027601347d285bd200a0f1c0038015039207446be900708ce03fa010d0d90022000c05a80470055005e86c80210a4e004400180b50012048403a801680434364010802302910086004803d21b2004400180b5005606cc01180ad010e023c010809b06a60102010d0d90022000c004867f0046008201ed0d900460b22015c00900464364164802b007a02d40298065006d014e0db80ac805700ac1a9805321b2008c03f4053a1b2008c16480648057008c86c802a807b002401190d9059200440328017000500ae04382c902760962010c08f0d0e029a00bc67f0191005686c800900460b2400a835301aa149c81040158046436416480c72256008c86c82c9018e003400a80e701c2014c0654015810e01ba009cf4520f214fc8374011a1b2008c16490d9005202d4008939b2592004c0a084cb2046005405d8d85038e01848104015a1b202d4008939b002a03f43968eb50a05005605a90d900224e6c96480130282132c7b740138022137428280b521b205bc00892c92736008c0098029002e00ac00a802107c21e72015c16f01aa002404f4017802e436400980b502de0044964939b004613740ac802b02361bac93d8009007a159c03e80730542005413382c91a5d01ce05a90d902de004c00b802302b2046c375927b0012172cabc808722fe195c1bf80bc802f0f2c5aa8011273602d486c802309ba034c00b81530d7a00c42e581e90cf5005e066872d02de01ca009d2bf002302d486c9413002605bc00b93db09fa004413840139126436400984dd01ae04bc09a802325820d4c09b82f104e619ea009c0d7025e4364a0980b500460ee427e835301e2004c06e82c90181004e00982c92045004e009879481e3436405a8023028244ac16483790276403206bd41309ba0bec9b840d5859207547b740c786f204ec80540b58a524afc26e852900460b12053c08f0232026ca6d804280e306fc0d840519b6e14fc6e04023a1b2008c5a4802309ba01c49cd80510a0a3f3c0f04051804601c4964939b00a2002400681d5016a027c01b812b1039027e0908075812e00da038c02309ba01c408a937080e3008c00481390a0e008c038963916aa0a12038c00902720d4c0118051001204e40b78071085a0ee409b881080e30034028800909ba04842658141006e05140568169196e534a028d58b0047002486c802300ea04cc26e81370daa08a4ae486c2804701d40118051085a3b8c9fb80c6804701d4028842d013e00a4011800d0006049426e94cd00e21c143d180370b22072c0b0402380ea0d4c01180510859008e9fb8023014e031e0568037017f06dc40e40a786a6027e04f807480470d4c03a8023013f01447714023a7ee13740114075801a13749cd94d729d2141403a93f7074201c4011c087006e023c9dc881d0ab6157c04b809f00460482038c003010e4fdc01b808f299a4ee405387a325b2156c062809f084601c2053c08727ee023c09080970d8a44043bd855b0abe029c22c40a1801a01f203ac00d001201f426e8505074253a49cd800301da06cc004800d006e06dc03a80a10b4a16fca6c859080eb000c33f810700ea04849eb83db04ee171205cc0ad2a3201f203ac0750cfe02b405bc07d011e1dc408c4075823201f4199806f0cfe1fb43de85710cfe02b40f182b32c320cba01dc07d066601bc05681370076156c05b908f0d5a1ac430882b7017202fc08c951b01ad00ee449807d066601bc03c8137211e01d4063842309060cbc08c835b00761a6c07b87551b15031e8508078816f01f4199912b00dd02be84780af011e00dc3fa87a7279e010c1c780b386a6041a057c037211e1fd43d3844f010e164401b81850159026e07b8365023101d626c804480d30164002818d03221aea02dc4950355015e286800480ab124c0d5404f9b9221446934015a1b2001e00a81c1000e16a41dc80130bae001c1e080150592)))) (q (q (ReplayFast.packedGroup 6 0x144021801100ce0424046801900260d4c14e8355003a023c01690f5007e17fc2a6401d800e0154028801100ce004c00c808d09a603ec0688009035200fc99b806306e5004e003805500a200440338019011a134c08080d1001204f4009803301164f6c9f98ce5037a39ea00cc04301b2026435883430539004e003804700221274028801c8023002402880370012015400986b106ba00440248065005600640d48035052600e606589d8806b001c02a8011009201940158013003206a400481b701de39bc0e28e7a8067001c0064019800e0024aea8033261e458a009c0070056004400c804900ca002406c8013035204942e8823b007200249c590f7000e08ec3f94013800e0154028850f01b2156c015801100920194004813d0082004c01d847100f201fca5880368027001c02a80510a1200ac0098511001204f40918011009201942878041008e156c0bc80190ba601e488080368057004c02a80110092010c0b19579005619d4987852526e2001c06c855b0092002401d84d90a861e5c87b84f1006a01fa01dc007001208ec01cc00700a20e34864811c80570214021867b0066142404080f88027004401586770026177a019c007001254c4aea4013800e002402a80510022006433b85cd047619e4024850f0066004c0cb846b007200f403a90c9006d00e602880090111004e02a850f0e8600e2008c05500221d0c285850f261e216c019801300730e64031888c8027004c0cb40338d62010c1a48782805f001c011808b0239008617f8020805708dc0104019847a0082008c41b0065000602a800100a60752000c05500a6002400c8055219e001c11d80110742000424e80d10dda04140dc8069003b207404b40018042001c0118019002200241e68353009a0c3c7e780012a5e0d640d29595003a00ac0dc933b08d900ae01080552172001c00c83cd0556002402681a305e2007403e90cf080e076414e87a50106523c0a6885b02c900760048019000e08ec2ad93b901b50046011805500221afc0df850f2ba600ca008c00100460154a9780110dda0ac439481b9003a4cec1f58744803b0694237401180120064000802300223f3c00e819d2a5e4cec015401d80420134017802d003a474c0c0402b8042001c00481e700260124032823f08d6197c01d4011800e54bc00893372676079c008916100250006010802300aa433c02680190006012c000835906a61c5402e90b3034a00ac238846d00720e8485c807d0846020c2ec8009000e149426b8093012f50941c64093800e08ec12d80c5284a02fc63840018042008c02a8003009616c4a9790cf0032001c1e680630002176c905823700650006010805500c6008c00185b1219e013400480190a16143c42d83530126033c002835905e200040dc90b303d6574c1224093800e002401dc23b0126207401d93b881270e3403f942480c7360428796188033008c010804d00aa0064028818305fe1ac200cc05500a601540ea90cf2a5e0084012804d001216ec0038019246a0bfc03183a106a6030c049805f0f121e8c01b92d90b2206dc59c4093871a202408e80cb036e013a00cc021000e16a401283532846190428583eb0bba08bc0009415003211ca038c16303e205ea01dc55f007500e6a978070806700cc01c408f810a069c1a995e6811b160424786ac80ff022c0528afa80fb06ec00383d480f703a4081836513b204a408e405b80b602ac570407982ce025c0db8a1c808f1a04006403b808e036a013c205004d00e603c803b007101e66d19059038e412a03bc35302b901d608e808b014a2faa01ec03d20ad000e0518002804b00940014065811a000a031c14700050156349800280a714bc0014023a3a2000a005c00300420cb400480650b0e002c02d835300ed002e0298075004600240328e9d1dda006c031810b0b0e00840ad90411b2a3de485c823d046e0754ae990311f563ef40c781bf0372077c00590431e621c442af80b080a7000c03a800900f201541a9805b2082144c2988053206d015603c80750012019402a807b06a6016a03dd0430a22410202ac0210abe0d4c02d80551ef501e6032858700ef0754004800d0046006c03c89d913aa0d9403b4075801201d4006835d004601942c3801b03aa01dc4ec8079824e39d203bc0cb00c901d6001869d00ea0082011c0030046002434e8021027a01d6196825e8047000c010832d001204f40cf800900ea016c010813d00ca0494039904100aa3bb40c78f31035a043c0588711228e05443438023100901d60048353027901ce1488aab00ae1a1c360406f8e161642032c00900c3014401b405b82fe548a02bc11d06ca2aaa02ac003065a55e4288805680a741140e181c7206242e46ca4035806a11c2023c1b72a650036023834b00060024029811d004a015419683e316f6533c0068a5e80ab000c91681d5001204f473593bb0205014e023804f00a2000c1c6811d001247440db81db01960b041af8a4906a22afa028d22d0005013e001834b004a002458640478006011c054404d865a000a023c047009a0024588404d85a20472023c00900064eec08e80458cfe510c5554043a776000a020c12d01d6070c1478e7a802b156c2af8014804f009c960403fa8fe132a01dc1bd038636b2019c033039207140e88d9e806700cc6d480771b65) (ReplayFast.packedGroup 4 0x3bc09381b70071001601b800f0022002c0028013802200dc0db85910f42423400980cb15c1004e34386a525de0d4c308818706b20172002c30716721a1c979855b0abe01641a9800506f255e4036400f8016010c0038ab507c62a94081931d06b22902005c0090022010c007837900b6014400983590015004e003813d03aa39b2007c3510017003c0058011008600241f28b3915ba12ac595400f8046001c00580090476010c008800f023a292458880572639003e003800b001208ec0218011001e024456c8ab129fa293a005c0090046010c0088013001601440038037036e16443d187a10f561e2484687610dea29045248a55295601ac27b400b800e010c008801310fe2b840288037036e002c03984cb0516027400f93db023e11840d040138012001c0088b3904ea2b74021944307c900460118013003200441d08099284a00ca00cc0070022015402180130002531403b8021000e00440098001298a010c03b80270032014400484e709d21e1c7e780308033010c008801300aa02641ac83a106a604c42929425000e015400880130002006402194c500ee1ac40048027113a0e941a9829d01be0d74987885b05b6061c5248b0d03122afa00cc00700124b74a428393267602540d440138022001c0428019011e0aac2d490f48023)) (q (ReplayFast.packedGroup 3 0x340ea813d000a39ec00581bd038a01ba005c4f7288a1e2400b4005800e000c0008087008600949f9807b07b9000e030800b15b200bc0008007010e161c001849d023a006c43f917f0cbe195c1eb942505ae18ac093806901ca05d44ec4003800e047400d80051486010c5528001010e2b840b889d900060d4c0c393c715750016003811d0036014401b800b15b20014017817106b22762005c0250001001624e8ff7000300a4004800700220004021800b00f60d4c02d4001804601440008007006e003c008800b024a006400280490352058c0098b39161a2b74038814f1591004e005800f002600660038037001a) (q (ReplayFast.packedGroup 2 0xc02880370002021c02180250476002c02c800d002a016c87f400d80a2001400180370086162c3d087ab211a1d847b6956306a62a8a005c00b0006014401b802300860004012855f25b21e8c3d08789211a017c7b6808b1561002e0038003008600040438643009e01145884005800e006c02880370046) (ReplayFast.packedGroup 1 0x1200141a9800700860004043800b15720094001823b26b22b32005c007000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32577 : (runProg 6 (evenMask 217) (s32577,get4 s32577 0) p32577).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [57] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6485 := (m.poolC false [20, 51] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h16 h26 h28 h30 h44 h46 h54 h61 h64 h76 h84 h94 h96 h107 h115 h116
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u51 := (R u115 Z2613 115)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u115 (R u107 Z3058 107) 115) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s32577 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3883,(R (R Z7728 u44 44) u116 116),(R u1 Z4 1)⟩,⟨(R (R Z888 u20 20) u26 26),Z4977,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1834,(R Z5647 u96 96),Z1834,Z1834⟩,⟨Z2758,Z6926,Z2758,Z2758⟩⟩,⟨⟨Z194,(R Z4266 u26 26),Z194,Z194⟩,⟨Z1103,Z5252,Z1103,Z1103⟩,⟨(R u7 Z1993 7),Z5832,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7090,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4460 u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1328,(R Z5371 u26 26),Z1328,Z1328⟩,⟨(R (R Z2185 u110 110) u122 122),Z6756,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3428,(R (R Z7288 u44 44) u116 116),Z3428,Z3428⟩⟩,⟨⟨Z641,(R (R Z4784 u26 26) u76 76),Z641,Z641⟩,⟨Z1605,Z5481,Z1605,Z1605⟩,⟨(R u107 Z2444 107),(R Z6841 u28 28),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3691,(R Z7463 u16 16),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4018 u76 76),(R (R Z7759 u28 28) u44 44),(R u65 Z26 65)⟩,⟨(R Z943 u51 51),Z5019,(R Z943 u51 51),(R Z943 u51 51)⟩,⟨(R Z1870 u116 116),Z5680,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u115 Z2852 115),Z6950,(R u115 Z2852 115),(R u115 Z2852 115)⟩⟩,⟨⟨Z270,(R Z4307 u26 26),Z270,Z270⟩,⟨(R u7 Z1148 7),Z5312,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2042,Z5872,Z2042,Z2042⟩,⟨Z3231,(R Z7143 u116 116),Z3231,Z3231⟩⟩,⟨⟨(R u65 Z431 65),Z4502,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1390 u123 123),(R Z5399 u26 26),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R (R u107 Z2239 107) u123 123),Z6774,(R (R u107 Z2239 107) u123 123),(R (R u107 Z2239 107) u123 123)⟩,⟨Z3489,Z7348,Z3489,Z3489⟩⟩,⟨⟨(R u94 Z686 94),(R Z4810 u76 76),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨Z1712,Z5508,Z1712,Z1712⟩,⟨(R Z2505 u128 128),Z6857,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3758,(R Z7518 u44 44),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4092,(R Z7787 u44 44),(R u1 Z42 1)⟩,⟨(R u84 Z1017 84),(R Z5193 u26 26),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1911,Z5706,Z1911,Z1911⟩,⟨Z2875,(R Z6995 u28 28),Z2875,Z2875⟩⟩,⟨⟨(R u7 Z312 7),Z4367,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1197,(R Z5332 u26 26),Z1197,Z1197⟩,⟨Z2072,Z6597,Z2072,Z2072⟩,⟨Z3325,(R Z7184 u44 44),Z3325,Z3325⟩⟩,⟨⟨Z491,Z4636,Z491,Z491⟩,⟨(R u94 Z1475 94),Z5423,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6794,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3545,(R Z7388 u44 44),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z742 71),(R Z4881 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1752,Z5532,Z1752,Z1752⟩,⟨(R Z2582 u54 54),Z6875,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3805,(R Z7603 u116 116),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4223,(R Z7823 u44 44),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1060,Z5214,Z1060,Z1060⟩,⟨Z1951,Z5766,Z1951,Z1951⟩,⟨(R u57 Z2933 57),(R Z7033 u44 44),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4416,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1268 121),(R (R Z5351 u26 26) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2117 121),Z6730,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3375,(R Z7248 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),Z4671,(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨Z1556,Z5444,Z1556,Z1556⟩,⟨Z2405,Z6822,Z2405,Z2405⟩,⟨Z3619,(R Z7427 u16 16),Z3619,Z3619⟩⟩,⟨⟨(R u1 Z817 1),(R Z4944 u26 26),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1791 u43 43) u51 51),(R Z5592 u96 96),(R (R Z1791 u43 43) u51 51),(R (R Z1791 u43 43) u51 51)⟩,⟨(R (R (R u115 Z2664 115) u116 116) u123 123),Z6895,(R (R (R u115 Z2664 115) u116 116) u123 123),(R (R (R u115 Z2664 115) u116 116) u123 123)⟩,⟨Z3861,Z7659,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3895 u76 76),(R Z7735 u28 28),(R u1 Z12 1)⟩,⟨(R u84 Z901 84),(R Z4989 u96 96),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1848,Z5653,Z1848,Z1848⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z6930 u116 116),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4274 u26 26),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u94 Z1116 94),Z5265,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u71 Z2007 71),Z5837,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3071,Z7113,Z3071,Z3071⟩⟩,⟨⟨Z387,(R Z4467 u96 96),Z387,Z387⟩,⟨Z1358,(R Z5376 u26 26),Z1358,Z1358⟩,⟨(R u107 Z2216 107),(R Z6760 u44 44),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3437,(R Z7298 u16 16),Z3437,Z3437⟩⟩,⟨⟨Z649,(R (R Z4788 u26 26) u76 76),Z649,Z649⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5487,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6845 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3708,(R (R Z7470 u16 16) u44 44),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4038 u76 76),(R (R Z7766 u28 28) u116 116),(R u65 Z30 65)⟩,⟨(R u115 (R u84 Z952 84) 115),Z5034,(R u115 (R u84 Z952 84) 115),(R u115 (R u84 Z952 84) 115)⟩,⟨Z1879,Z5685,Z1879,Z1879⟩,⟨(R u115 Z2856 115),(R Z6972 u28 28),(R u115 Z2856 115),(R u115 Z2856 115)⟩⟩,⟨⟨Z291,(R Z4312 u26 26),Z291,Z291⟩,⟨(R u71 Z1163 71),(R Z5316 u26 26),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2053,(R Z6233 u16 16),Z2053,Z2053⟩,⟨(R (R Z3235 u61 61) u64 64),Z7153,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z455,Z4524,Z455,Z455⟩,⟨(R u84 Z1422 84),(R Z5404 u26 26),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u107 Z2270 107),(R Z6780 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3501,(R Z7356 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R Z700 u110 110),(R Z4822 u76 76),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1724,(R Z5515 u96 96),Z1724,Z1724⟩,⟨(R u121 (R u115 Z2535 115) 121),(R Z6861 u116 116),(R u121 (R u115 Z2535 115) 121),(R u121 (R u115 Z2535 115) 121)⟩,⟨Z3763,Z7531,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4112,(R Z7796 u116 116),(R u65 Z62 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5198 u26 26),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1921,Z5716,Z1921,Z1921⟩,⟨Z2888,(R Z7005 u44 44),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z318 71),Z4374,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1207 u20 20),(R Z5337 u26 26),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2076,(R Z6716 u16 16),Z2076,Z2076⟩,⟨Z3331,(R Z7195 u16 16),Z3331,Z3331⟩⟩,⟨⟨Z499,Z4644,Z499,Z499⟩,⟨Z1485,Z5429,Z1485,Z1485⟩,⟨Z2332,Z6803,Z2332,Z2332⟩,⟨Z3575,(R Z7392 u44 44),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z749 71),(R Z4901 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1757,Z5549,Z1757,Z1757⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z6881 u116 116),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨Z3818,(R (R Z7628 u44 44) u116 116),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4232,(R (R Z7828 u44 44) u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1073,(R Z5222 u96 96),Z1073,Z1073⟩,⟨(R (R Z1971 u110 110) u118 118),Z5777,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u57 Z2940 57),(R Z7070 u16 16),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4427 u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1276 121),(R Z5356 u26 26),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6739,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3382,(R (R Z7253 u28 28) u44 44),Z3382,Z3382⟩⟩,⟨⟨Z618,Z4710,Z618,Z618⟩,⟨Z1563,Z5450,Z1563,Z1563⟩,⟨(R u107 Z2428 107),(R Z6827 u116 116),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3645,(R Z7437 u16 16),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z845 65),(R Z4949 u26 26),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u115 (R u107 Z1799 107) 115),(R Z5598 u96 96),(R u115 (R u107 Z1799 107) 115),(R u115 (R u107 Z1799 107) 115)⟩,⟨Z2680,(R Z6899 u116 116),Z2680,Z2680⟩,⟨Z3866,(R (R Z7683 u44 44) u116 116),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3986 u26 26) u76 76),(R (R Z7739 u28 28) u116 116),(R u1 Z17 1)⟩,⟨(R u84 Z905 84),Z4994,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1855,Z5660,Z1855,Z1855⟩,⟨Z2825,(R Z6937 u16 16),Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4288 u26 26),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1132 7),Z5290,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2016 71),Z5850,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z7128 u28 28),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4474,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1370,(R Z5381 u26 26),Z1370,Z1370⟩,⟨(R u107 Z2222 107),Z6766,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3445,(R Z7302 u16 16),Z3445,Z3445⟩⟩,⟨⟨Z657,(R (R Z4793 u26 26) u76 76),Z657,Z657⟩,⟨(R u65 Z1689 65),Z5496,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),Z6849,(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3715,(R (R (R Z7484 u16 16) u44 44) u116 116),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4046 u76 76),Z7771,(R u65 Z34 65)⟩,⟨(R u84 Z999 84),Z5044,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1897,Z5691,Z1897,Z1897⟩,⟨Z2860,Z6979,Z2860,Z2860⟩⟩,⟨⟨Z296,(R Z4320 u96 96),Z296,Z296⟩,⟨(R u71 Z1171 71),(R Z5321 u26 26),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2059,(R Z6321 u16 16),Z2059,Z2059⟩,⟨(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z7159 u44 44),(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩,⟨⟨Z476,Z4560,Z476,Z476⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z5412 u26 26),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u107 Z2276 107),(R Z6784 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3517,Z7365,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4836 u76 76) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1739,Z5522,Z1739,Z1739⟩,⟨(R u121 (R u115 Z2544 115) 121),Z6866,(R u121 (R u115 Z2544 115) 121),(R u121 (R u115 Z2544 115) 121)⟩,⟨Z3778,(R Z7550 u116 116),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4196,Z7803,(R u65 Z66 65)⟩,⟨Z1028,(R Z5204 u26 26),Z1028,Z1028⟩,⟨Z1925,Z5740,Z1925,Z1925⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7020 u116 116),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),Z4384,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1220 84),(R (R Z5341 u26 26) u96 96),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2080,(R Z6721 u28 28),Z2080,Z2080⟩,⟨Z3341,(R (R Z7200 u16 16) u116 116),Z3341,Z3341⟩⟩,⟨⟨(R Z519 u43 43),Z4651,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z5433 u96 96),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6812,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3594,(R Z7402 u16 16),Z3594,Z3594⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z4935,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1761,Z5575,Z1761,Z1761⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z6887,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨Z3827,(R Z7641 u116 116),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z141,Z4248,(R Z7837 u44 44),Z141⟩,⟨Z1077,Z5234,Z1077,Z1077⟩,⟨(R (R Z1976 u110 110) u118 118),Z5787,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u57 Z2947 57),(R Z7075 u16 16),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4439 u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1282,(R Z5361 u26 26),Z1282,Z1282⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z6744 u44 44),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3388,Z7262,Z3388,Z3388⟩⟩,⟨⟨Z625,Z4719,Z625,Z625⟩,⟨Z1595,Z5458,Z1595,Z1595⟩,⟨(R u107 Z2433 107),Z6832,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3663,(R (R (R Z7449 u16 16) u28 28) u44 44),Z3663,Z3663⟩⟩,⟨⟨(R u65 Z853 65),(R Z4953 u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1819,(R Z5615 u96 96),Z1819,Z1819⟩,⟨(R (R Z2691 u20 20) u51 51),Z6906,(R (R Z2691 u20 20) u51 51),(R (R Z2691 u20 20) u51 51)⟩,⟨Z3875,Z7699,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3998 u76 76) u96 96),(R Z7749 u28 28),(R u65 Z21 65)⟩,⟨(R Z938 u20 20),Z5000,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1865 u116 116),Z5666,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R Z2847 u51 51),(R Z6941 u16 16),(R Z2847 u51 51),(R Z2847 u51 51)⟩⟩,⟨⟨Z265,(R Z4300 u26 26),Z265,Z265⟩,⟨(R u7 Z1141 7),Z5300,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2022 71),Z5861,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R Z7135 u28 28) u116 116),(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),Z4486,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1378,(R Z5394 u26 26),Z1378,Z1378⟩,⟨(R u107 Z2230 107),Z6770,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3452,Z7332,Z3452,Z3452⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R Z4798 u26 26) u76 76),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1698 65),Z5504,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2498,Z6853,Z2498,Z2498⟩,⟨Z3739,(R Z7508 u44 44),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4060 u26 26),(R Z7780 u116 116),(R u1 Z38 1)⟩,⟨(R u84 Z1007 84),Z5052,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1902,Z5697,Z1902,Z1902⟩,⟨Z2865,(R Z6988 u44 44),Z2865,Z2865⟩⟩,⟨⟨(R u7 Z306 7),Z4359,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1182,(R Z5326 u26 26),Z1182,Z1182⟩,⟨Z2067,(R Z6485 u116 116),Z2067,Z2067⟩,⟨Z3319,(R (R Z7168 u44 44) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R Z487 u76 76),Z4580,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5416 u26 26),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2285,(R Z6788 u16 16),Z2285,Z2285⟩,⟨Z3525,Z7372,Z3525,Z3525⟩⟩,⟨⟨(R u71 Z733 71),(R Z4857 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1746,Z5528,Z1746,Z1746⟩,⟨(R u121 Z2551 121),(R Z6870 u44 44),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3799,(R (R Z7595 u28 28) u116 116),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4207,(R Z7810 u116 116),(R u65 Z70 65)⟩,⟨Z1044,(R Z5209 u96 96),Z1044,Z1044⟩,⟨(R (R Z1945 u46 46) u54 54),Z5750,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z7027 u44 44),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z327 71),Z4408,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1232 u96 96),(R (R Z5346 u26 26) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u57 Z2089 57),Z6726,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3357,Z7229,Z3357,Z3357⟩⟩,⟨⟨(R Z540 u76 76),Z4663,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z5440 u96 96),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R Z2347 u125 125),Z6818,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3614,(R Z7416 u16 16),Z3614,Z3614⟩⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R (R Z4939 u26 26) u96 96),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R Z1787 u43 43),Z5586,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u115 Z2658 115),(R Z6891 u28 28),(R u115 Z2658 115),(R u115 Z2658 115)⟩,⟨Z3854,Z7653,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4259 u26 26),(R Z7846 u116 116),(R u84 Z179 84)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5247,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1986 7),Z5822,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2963 121),(R Z7079 u16 16),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4448 u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u94 Z1320 94),(R Z5366 u26 26),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2164,(R Z6749 u16 16),Z2164,Z2164⟩,⟨Z3422,(R Z7274 u44 44),Z3422,Z3422⟩⟩,⟨⟨Z632,(R (R Z4735 u26 26) u76 76),Z632,Z632⟩,⟨(R Z1601 u96 96),Z5467,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u107 Z2438 107),Z6836,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3670,(R Z7456 u16 16),Z3670,Z3670⟩⟩,⟨⟨Z864,Z4964,Z864,Z864⟩,⟨Z1825,(R Z5636 u96 96),Z1825,Z1825⟩,⟨(R (R Z2741 u54 54) u61 61),Z6919,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3879,(R Z7714 u44 44),Z3879,Z3879⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3884,(R Z7729 u44 44),(R u1 Z5 1)⟩,⟨(R u84 Z892 84),Z4978,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1837,(R Z5648 u96 96),Z1837,Z1837⟩,⟨Z2761,Z6927,Z2761,Z2761⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4267 u26 26),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u94 Z1107 94),Z5255,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u7 Z1995 7),Z5833,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3019 57),Z7096,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4462 u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u94 Z1331 94),(R Z5372 u26 26),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R Z2186 u122 122),Z6757,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3430,(R Z7289 u44 44),Z3430,Z3430⟩⟩,⟨⟨Z644,(R (R Z4785 u26 26) u76 76),Z644,Z644⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5482,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2446 107),(R Z6842 u28 28),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3694,(R (R Z7464 u16 16) u44 44),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4022 u76 76),(R (R Z7761 u28 28) u116 116),(R u65 Z27 65)⟩,⟨(R u115 (R u84 Z947 84) 115),Z5030,(R u115 (R u84 Z947 84) 115),(R u115 (R u84 Z947 84) 115)⟩,⟨Z1871,Z5681,Z1871,Z1871⟩,⟨Z2853,Z6953,Z2853,Z2853⟩⟩,⟨⟨Z271,(R Z4308 u26 26),Z271,Z271⟩,⟨(R u7 Z1149 7),(R Z5313 u26 26),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2044,Z6029,Z2044,Z2044⟩,⟨(R (R Z3232 u61 61) u64 64),Z7146,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z436,Z4506,Z436,Z436⟩,⟨(R Z1391 u123 123),(R Z5400 u26 26),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R (R u107 Z2240 107) u123 123),(R Z6775 u44 44),(R (R u107 Z2240 107) u123 123),(R (R u107 Z2240 107) u123 123)⟩,⟨Z3491,(R Z7349 u44 44),Z3491,Z3491⟩⟩,⟨⟨(R u94 Z690 94),(R Z4811 u76 76),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨Z1713,(R Z5509 u96 96),Z1713,Z1713⟩,⟨(R (R Z2506 u110 110) u128 128),Z6858,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3759,(R Z7520 u116 116),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4100,Z7788,(R u1 Z43 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5195 u26 26) u96 96),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1914,Z5707,Z1914,Z1914⟩,⟨Z2878,(R (R Z6999 u28 28) u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z315 7),Z4368,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1202,(R Z5333 u26 26),Z1202,Z1202⟩,⟨Z2073,Z6713,Z2073,Z2073⟩,⟨Z3326,Z7185,Z3326,Z3326⟩⟩,⟨⟨(R Z492 u76 76),Z4638,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u94 Z1476 94),Z5424,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6795,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3547,Z7389,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z745 71),(R Z4891 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1753,Z5539,Z1753,Z1753⟩,⟨(R Z2585 u54 54),(R Z6876 u116 116),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3806,Z7613,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4224,Z7824,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1067,Z5219,Z1067,Z1067⟩,⟨Z1954,Z5767,Z1954,Z1954⟩,⟨(R u57 Z2935 57),(R Z7049 u44 44),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4419,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1270 121),(R Z5352 u26 26),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2119 121),Z6732,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3376,(R Z7250 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z599,Z4684,Z599,Z599⟩,⟨Z1557,Z5446,Z1557,Z1557⟩,⟨Z2411,Z6823,Z2411,Z2411⟩,⟨Z3620,(R Z7428 u16 16),Z3620,Z3620⟩⟩,⟨⟨(R u1 Z823 1),(R Z4945 u26 26),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u107 Z1793 107),(R Z5595 u96 96),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R (R u115 Z2665 115) u123 123),Z6896,(R (R u115 Z2665 115) u123 123),(R (R u115 Z2665 115) u123 123)⟩,⟨Z3862,Z7668,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3966,(R Z7736 u28 28),(R u1 Z13 1)⟩,⟨(R u84 Z902 84),(R Z4990 u96 96),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1849,Z5655,Z1849,Z1849⟩,⟨(R (R Z2769 u118 118) u125 125),Z6931,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4276 u26 26),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u94 Z1119 94),Z5266,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u71 Z2010 71),Z5839,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z7114 u44 44),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4468 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1363 u28 28),(R Z5378 u26 26),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2217 107),Z6761,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3439,(R Z7299 u16 16),Z3439,Z3439⟩⟩,⟨⟨Z650,(R (R Z4789 u26 26) u76 76),Z650,Z650⟩,⟨(R u1 Z1663 1),Z5488,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R Z6846 u28 28) u116 116),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3710,(R (R Z7472 u16 16) u116 116),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4040 u76 76),(R (R Z7768 u28 28) u116 116),(R u65 Z31 65)⟩,⟨(R u115 Z958 115),Z5036,(R u115 Z958 115),(R u115 Z958 115)⟩,⟨Z1893,Z5686,Z1893,Z1893⟩,⟨(R u115 Z2857 115),Z6973,(R u115 Z2857 115),(R u115 Z2857 115)⟩⟩,⟨⟨Z292,Z4315,Z292,Z292⟩,⟨(R u71 Z1165 71),(R Z5317 u26 26),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2054,Z6273,Z2054,Z2054⟩,⟨Z3257,(R Z7154 u44 44),Z3257,Z3257⟩⟩,⟨⟨Z462,Z4540,Z462,Z462⟩,⟨Z1424,(R Z5405 u26 26),Z1424,Z1424⟩,⟨(R u107 Z2271 107),(R Z6781 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3503,(R (R Z7358 u28 28) u44 44),Z3503,Z3503⟩⟩,⟨⟨Z705,(R Z4823 u76 76),Z705,Z705⟩,⟨Z1726,(R Z5518 u96 96),Z1726,Z1726⟩,⟨(R u121 Z2538 121),Z6863,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3764,Z7534,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4116,Z7798,(R u65 Z63 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5200 u26 26),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1922,Z5730,Z1922,Z1922⟩,⟨Z2897,(R Z7007 u116 116),Z2897,Z2897⟩⟩,⟨⟨(R u71 Z319 71),Z4376,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1209 84),(R Z5338 u26 26),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2077,Z6717,Z2077,Z2077⟩,⟨Z3333,(R Z7197 u16 16),Z3333,Z3333⟩⟩,⟨⟨Z514,Z4646,Z514,Z514⟩,⟨Z1487,Z5430,Z1487,Z1487⟩,⟨Z2334,Z6805,Z2334,Z2334⟩,⟨Z3589,(R (R Z7393 u44 44) u116 116),Z3589,Z3589⟩⟩,⟨⟨(R u71 Z751 71),(R Z4903 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1758,Z5550,Z1758,Z1758⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z6884,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨Z3823,Z7634,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4240,(R Z7830 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1074,Z5223,Z1074,Z1074⟩,⟨(R Z1973 u118 118),Z5783,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z2941 57),(R (R Z7072 u16 16) u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4430 u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1277 121),(R Z5357 u26 26),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2126 121),Z6741,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3384,(R (R Z7255 u28 28) u116 116),Z3384,Z3384⟩⟩,⟨⟨Z620,Z4711,Z620,Z620⟩,⟨Z1566,Z5451,Z1566,Z1566⟩,⟨Z2430,Z6828,Z2430,Z2430⟩,⟨Z3647,(R (R Z7444 u16 16) u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u65 Z847 65),(R Z4950 u26 26),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u115 (R u107 Z1805 107) 115),(R Z5602 u96 96),(R u115 (R u107 Z1805 107) 115),(R u115 (R u107 Z1805 107) 115)⟩,⟨Z2683,Z6900,Z2683,Z2683⟩,⟨Z3868,(R Z7684 u44 44),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3988 u26 26) u76 76),(R Z7741 u28 28),(R u1 Z18 1)⟩,⟨(R u84 Z906 84),Z4995,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1857,Z5661,Z1857,Z1857⟩,⟨Z2827,(R Z6938 u16 16),Z2827,Z2827⟩⟩,⟨⟨Z247,(R Z4290 u26 26),Z247,Z247⟩,⟨(R u7 Z1135 7),Z5292,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2018 71),Z5857,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R (R Z3118 u116 116) u122 122) u123 123) u128 128),(R Z7130 u28 28),(R (R (R (R Z3118 u116 116) u122 122) u123 123) u128 128),(R (R (R (R Z3118 u116 116) u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),Z4475,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1372,(R Z5390 u26 26),Z1372,Z1372⟩,⟨(R u107 Z2224 107),Z6767,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3446,(R (R Z7303 u16 16) u44 44),Z3446,Z3446⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R (R Z4795 u26 26) u76 76),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1692 65),Z5497,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2485,Z6850,Z2485,Z2485⟩,⟨Z3733,(R (R Z7485 u16 16) u44 44),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z35,Z4056,(R Z7772 u44 44),Z35⟩,⟨(R u84 Z1001 84),Z5045,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1898,Z5694,Z1898,Z1898⟩,⟨(R u115 Z2862 115),(R Z6980 u116 116),(R u115 Z2862 115),(R u115 Z2862 115)⟩⟩,⟨⟨Z297,Z4322,Z297,Z297⟩,⟨(R u71 Z1172 71),(R Z5323 u26 26),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2061,Z6449,Z2061,Z2061⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7163 u44 44),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z484,Z4562,Z484,Z484⟩,⟨Z1447,(R Z5413 u26 26),Z1447,Z1447⟩,⟨Z2279,(R Z6785 u16 16),Z2279,Z2279⟩,⟨Z3519,(R Z7366 u44 44),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4837 u76 76) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1740,Z5524,Z1740,Z1740⟩,⟨(R u121 (R u115 Z2547 115) 121),(R Z6867 u116 116),(R u121 (R u115 Z2547 115) 121),(R u121 (R u115 Z2547 115) 121)⟩,⟨Z3780,(R (R Z7562 u44 44) u116 116),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4199,(R Z7806 u116 116),(R u65 Z67 65)⟩,⟨Z1032,(R Z5206 u26 26),Z1032,Z1032⟩,⟨Z1928,Z5741,Z1928,Z1928⟩,⟨(R (R Z2904 u54 54) u64 64),Z7022,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),Z4392,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1221 84),(R (R Z5342 u26 26) u96 96),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2081,Z6722,Z2081,Z2081⟩,⟨Z3351,Z7203,Z3351,Z3351⟩⟩,⟨⟨(R u107 Z532 107),Z4652,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z5435 u96 96),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6814 u44 44),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3595,(R Z7404 u16 16),Z3595,Z3595⟩⟩,⟨⟨(R Z806 u76 76),Z4936,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1762,Z5576,Z1762,Z1762⟩,⟨(R u115 Z2651 115),Z6888,(R u115 Z2651 115),(R u115 Z2651 115)⟩,⟨Z3829,(R (R Z7648 u28 28) u44 44),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4251,(R Z7839 u44 44),(R Z162 u20 20)⟩,⟨Z1079,(R Z5244 u96 96),Z1079,Z1079⟩,⟨Z1977,Z5788,Z1977,Z1977⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7076 u16 16),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4440 u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u94 Z1315 94),(R Z5362 u26 26),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R (R Z2159 u44 44) u46 46),Z6745,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3390,(R Z7263 u116 116),Z3390,Z3390⟩⟩,⟨⟨Z626,Z4724,Z626,Z626⟩,⟨Z1597,Z5461,Z1597,Z1597⟩,⟨(R u107 Z2434 107),Z6833,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3665,(R (R (R Z7451 u16 16) u28 28) u116 116),Z3665,Z3665⟩⟩,⟨⟨(R u65 Z854 65),Z4954,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1821,(R Z5616 u96 96),Z1821,Z1821⟩,⟨Z2719,Z6912,Z2719,Z2719⟩,⟨Z3876,(R Z7703 u116 116),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4002 u76 76),(R (R Z7750 u28 28) u44 44),(R u65 Z22 65)⟩,⟨(R (R Z940 u20 20) u51 51),Z5005,(R (R Z940 u20 20) u51 51),(R (R Z940 u20 20) u51 51)⟩,⟨(R Z1867 u116 116),Z5668,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R Z2848 u51 51),(R (R Z6942 u16 16) u44 44),(R Z2848 u51 51),(R Z2848 u51 51)⟩⟩,⟨⟨Z267,(R Z4303 u26 26),Z267,Z267⟩,⟨(R u7 Z1143 7),Z5301,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2023 71),Z5862,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z7137,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4488,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1379,(R Z5395 u26 26),Z1379,Z1379⟩,⟨(R u107 Z2233 107),Z6771,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3454,(R Z7333 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z679,(R Z4799 u76 76),Z679,Z679⟩,⟨(R u65 Z1703 65),Z5505,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z6854 u116 116),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3754,(R Z7510 u116 116),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4068,(R Z7783 u44 44),(R u1 Z39 1)⟩,⟨(R u84 Z1008 84),Z5053,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1903,Z5702,Z1903,Z1903⟩,⟨Z2866,(R Z6990 u116 116),Z2866,Z2866⟩⟩,⟨⟨(R u7 Z308 7),Z4360,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1184,(R (R Z5327 u26 26) u96 96),Z1184,Z1184⟩,⟨Z2068,Z6497,Z2068,Z2068⟩,⟨Z3321,(R Z7169 u44 44),Z3321,Z3321⟩⟩,⟨⟨(R Z488 u76 76),Z4584,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5417 u26 26),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2294 u76 76),(R (R Z6789 u16 16) u44 44),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3527,(R Z7375 u116 116),Z3527,Z3527⟩⟩,⟨⟨(R u71 Z736 71),(R Z4866 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1749,Z5529,Z1749,Z1749⟩,⟨Z2560,Z6871,Z2560,Z2560⟩,⟨Z3800,Z7597,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4210,(R (R Z7813 u44 44) u116 116),(R u65 Z71 65)⟩,⟨Z1046,Z5210,Z1046,Z1046⟩,⟨(R (R Z1948 u46 46) u54 54),Z5751,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z2927 u116 116) u118 118),Z7030,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z328 71),Z4410,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1235,(R (R Z5348 u26 26) u96 96),Z1235,Z1235⟩,⟨(R u57 Z2100 57),(R Z6727 u44 44),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3359,Z7233,Z3359,Z3359⟩⟩,⟨⟨Z548,Z4666,Z548,Z548⟩,⟨(R (R u94 Z1547 94) u96 96),(R Z5441 u96 96),(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨Z2401,(R Z6819 u28 28),Z2401,Z2401⟩,⟨Z3615,(R (R Z7419 u16 16) u44 44),Z3615,Z3615⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z4940 u26 26),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R Z1788 u51 51),(R Z5588 u96 96),(R Z1788 u51 51),(R Z1788 u51 51)⟩,⟨(R (R (R u115 Z2660 115) u116 116) u123 123),Z6892,(R (R (R u115 Z2660 115) u116 116) u123 123),(R (R (R u115 Z2660 115) u116 116) u123 123)⟩,⟨Z3858,Z7654,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4260 u26 26),(R (R Z7849 u44 44) u116 116),(R u84 Z183 84)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5248,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1987 7),Z5825,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R Z7080 u16 16) u116 116),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4455 u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1322,(R Z5367 u26 26),Z1322,Z1322⟩,⟨Z2171,Z6752,Z2171,Z2171⟩,⟨Z3424,(R Z7276 u116 116),Z3424,Z3424⟩⟩,⟨⟨Z635,(R Z4749 u76 76),Z635,Z635⟩,⟨(R Z1602 u96 96),Z5470,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u107 Z2439 107),Z6838,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3675,(R (R Z7457 u16 16) u44 44),Z3675,Z3675⟩⟩,⟨⟨Z871,Z4965,Z871,Z871⟩,⟨Z1828,(R Z5640 u96 96),Z1828,Z1828⟩,⟨(R (R Z2743 u54 54) u61 61),Z6920,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3880,(R Z7716 u116 116),Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3885,(R Z7733 u28 28),(R u1 Z6 1)⟩,⟨(R u84 Z894 84),(R Z4979 u96 96),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1845,(R Z5650 u96 96),Z1845,Z1845⟩,⟨Z2764,(R Z6928 u44 44),Z2764,Z2764⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4268 u26 26),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u94 Z1110 94),Z5256,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u7 Z1996 7),Z5835,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3022 57),(R Z7103 u44 44),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4464 u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1338 u122 122),(R Z5374 u26 26),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6758,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3433,(R Z7295 u16 16),Z3433,Z3433⟩⟩,⟨⟨Z646,(R (R (R Z4786 u26 26) u76 76) u96 96),Z646,Z646⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5485,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2451,(R Z6843 u28 28),Z2451,Z2451⟩,⟨Z3696,(R (R Z7466 u16 16) u116 116),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4026 u76 76),(R (R Z7763 u28 28) u44 44),(R u65 Z28 65)⟩,⟨(R u84 Z948 84),Z5032,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1873,Z5683,Z1873,Z1873⟩,⟨Z2854,(R Z6955 u44 44),Z2854,Z2854⟩⟩,⟨⟨Z286,(R Z4310 u26 26),Z286,Z286⟩,⟨(R u71 Z1158 71),(R (R Z5314 u26 26) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2047,(R Z6041 u16 16),Z2047,Z2047⟩,⟨(R (R Z3233 u61 61) u64 64),Z7147,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z440,Z4508,Z440,Z440⟩,⟨(R Z1392 u123 123),(R Z5401 u26 26),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R (R u107 Z2241 107) u123 123),Z6776,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3498,Z7350,Z3498,Z3498⟩⟩,⟨⟨(R u94 Z692 94),(R Z4812 u76 76),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1720,(R Z5511 u96 96),Z1720,Z1720⟩,⟨Z2507,(R Z6859 u44 44),Z2507,Z2507⟩,⟨Z3760,(R Z7522 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4108,(R Z7789 u116 116),(R u1 Z44 1)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5196 u26 26),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1919,Z5714,Z1919,Z1919⟩,⟨Z2884,Z7001,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z316 7),(R Z4371 u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1203 u20 20),(R Z5334 u26 26),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2074,Z6714,Z2074,Z2074⟩,⟨Z3327,(R (R Z7192 u16 16) u28 28),Z3327,Z3327⟩⟩,⟨⟨Z493,Z4639,Z493,Z493⟩,⟨(R u94 Z1479 94),Z5425,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6797,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3550,(R Z7390 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z746 71),(R Z4892 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1755,Z5540,Z1755,Z1755⟩,⟨(R Z2586 u54 54),(R Z6878 u44 44),(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3808,(R Z7614 u44 44),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4227,(R Z7825 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1070,Z5220,Z1070,Z1070⟩,⟨Z1957,Z5772,Z1957,Z1957⟩,⟨(R u57 Z2937 57),(R Z7053 u16 16),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4420,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1271 121),(R Z5353 u26 26),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6733 u16 16),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3378,(R Z7251 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z609,Z4688,Z609,Z609⟩,⟨Z1560,Z5447,Z1560,Z1560⟩,⟨(R Z2426 u43 43),(R Z6825 u44 44),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3642,(R (R Z7430 u16 16) u44 44),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z840 65),(R Z4946 u26 26),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u115 Z1794 115),(R Z5596 u96 96),(R u115 Z1794 115),(R u115 Z1794 115)⟩,⟨Z2677,(R Z6897 u44 44),Z2677,Z2677⟩,⟨Z3863,(R Z7671 u116 116),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3982 u76 76),(R (R Z7737 u28 28) u44 44),(R u1 Z14 1)⟩,⟨(R u84 Z903 84),Z4991,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1851,Z5657,Z1851,Z1851⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z6934 u16 16),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4282 u26 26),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1125 u118 118),Z5275,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2012 71),Z5848,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7123,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4472,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1368,(R Z5379 u26 26),Z1368,Z1368⟩,⟨(R u107 Z2219 107),(R Z6762 u116 116),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3441,(R Z7300 u16 16),Z3441,Z3441⟩⟩,⟨⟨Z651,(R (R Z4791 u26 26) u76 76),Z651,Z651⟩,⟨(R u1 Z1666 1),Z5491,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z6847 u28 28),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3712,(R (R Z7475 u16 16) u44 44),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4042 u76 76),Z7769,(R u65 Z32 65)⟩,⟨(R u84 Z997 84),Z5038,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1894,Z5687,Z1894,Z1894⟩,⟨(R u115 Z2858 115),Z6976,(R u115 Z2858 115),(R u115 Z2858 115)⟩⟩,⟨⟨Z294,Z4316,Z294,Z294⟩,⟨(R u71 Z1167 71),(R Z5319 u26 26),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2055,Z6281,Z2055,Z2055⟩,⟨(R (R (R Z3258 u123 123) u125 125) u128 128),Z7155,(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩,⟨⟨(R Z465 u26 26),Z4544,(R Z465 u26 26),(R Z465 u26 26)⟩,⟨(R u84 Z1429 84),(R Z5406 u26 26),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u107 Z2273 107),(R Z6782 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3505,(R (R Z7360 u28 28) u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z716 7),(R Z4824 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1729,(R Z5519 u96 96),Z1729,Z1729⟩,⟨(R u121 Z2541 121),Z6864,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3775,(R Z7535 u44 44),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4191 u26 26),(R Z7799 u44 44),(R u65 Z64 65)⟩,⟨Z1023,(R Z5201 u26 26),Z1023,Z1023⟩,⟨Z1923,Z5736,Z1923,Z1923⟩,⟨(R (R Z2899 u54 54) u64 64),Z7017,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z4380,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1212,(R Z5339 u26 26),Z1212,Z1212⟩,⟨Z2078,Z6719,Z2078,Z2078⟩,⟨Z3335,(R (R Z7198 u16 16) u44 44),Z3335,Z3335⟩⟩,⟨⟨(R Z515 u43 43),Z4648,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1499 u125 125),(R Z5431 u96 96),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2336,Z6809,Z2336,Z2336⟩,⟨Z3591,(R Z7394 u44 44),Z3591,Z3591⟩⟩,⟨⟨Z788,(R Z4921 u26 26),Z788,Z788⟩,⟨Z1759,Z5566,Z1759,Z1759⟩,⟨(R (R Z2610 u116 116) u122 122),Z6885,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3824,Z7637,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4242,(R Z7833 u44 44),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1075,Z5229,Z1075,Z1075⟩,⟨(R (R Z1974 u110 110) u118 118),Z5784,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u57 Z2945 57),(R Z7073 u16 16),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4432 u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1279 121),(R Z5359 u26 26),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2128 121),Z6742,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3385,Z7260,Z3385,Z3385⟩⟩,⟨⟨Z621,Z4712,Z621,Z621⟩,⟨Z1592,Z5452,Z1592,Z1592⟩,⟨Z2431,(R Z6829 u28 28),Z2431,Z2431⟩,⟨Z3649,(R (R Z7446 u16 16) u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u65 Z849 65),(R Z4951 u26 26),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u115 (R u107 Z1808 107) 115),(R Z5605 u96 96),(R u115 (R u107 Z1808 107) 115),(R u115 (R u107 Z1808 107) 115)⟩,⟨(R (R Z2688 u20 20) u51 51),Z6903,(R (R Z2688 u20 20) u51 51),(R (R Z2688 u20 20) u51 51)⟩,⟨Z3873,(R Z7688 u28 28),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3990 u76 76),(R (R Z7746 u28 28) u116 116),(R u65 Z19 65)⟩,⟨Z915,Z4996,Z915,Z915⟩,⟨Z1859,Z5664,Z1859,Z1859⟩,⟨Z2828,(R Z6939 u16 16),Z2828,Z2828⟩⟩,⟨⟨Z261,(R Z4292 u26 26),Z261,Z261⟩,⟨(R u7 Z1137 7),Z5295,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2019 71),Z5858,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128),(R Z7132 u28 28),(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128),(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),Z4476,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1373,(R Z5391 u26 26),Z1373,Z1373⟩,⟨(R u107 Z2226 107),Z6768,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3447,(R Z7304 u16 16),Z3447,Z3447⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R (R Z4796 u26 26) u76 76),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1694 65),Z5498,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2487,Z6851,Z2487,Z2487⟩,⟨Z3735,Z7503,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4058 u26 26),(R Z7774 u116 116),(R u1 Z36 1)⟩,⟨(R u84 Z1002 84),Z5046,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1899,Z5695,Z1899,Z1899⟩,⟨(R u115 Z2863 115),Z6981,(R u115 Z2863 115),(R u115 Z2863 115)⟩⟩,⟨⟨Z298,Z4346,Z298,Z298⟩,⟨(R u71 Z1174 71),(R Z5324 u26 26),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2062,Z6469,Z2062,Z2062⟩,⟨(R (R Z3263 u123 123) u125 125),(R Z7165 u116 116),(R (R Z3263 u123 123) u125 125),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨Z485,Z4568,Z485,Z485⟩,⟨Z1461,(R Z5414 u26 26),Z1461,Z1461⟩,⟨Z2280,(R Z6786 u16 16),Z2280,Z2280⟩,⟨Z3521,Z7367,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z723 7),(R Z4841 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1743,Z5525,Z1743,Z1743⟩,⟨(R u121 (R u115 Z2548 115) 121),Z6868,(R u121 (R u115 Z2548 115) 121),(R u121 (R u115 Z2548 115) 121)⟩,⟨Z3782,(R Z7588 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4200,(R Z7808 u44 44),(R u65 Z68 65)⟩,⟨Z1038,(R Z5207 u26 26),Z1038,Z1038⟩,⟨Z1931,Z5747,Z1931,Z1931⟩,⟨Z2914,(R Z7025 u116 116),Z2914,Z2914⟩⟩,⟨⟨(R u71 Z325 71),Z4399,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1224,(R (R Z5344 u26 26) u96 96),Z1224,Z1224⟩,⟨Z2082,Z6724,Z2082,Z2082⟩,⟨Z3352,Z7204,Z3352,Z3352⟩⟩,⟨⟨(R u107 Z535 107),Z4659,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z5436 u96 96),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6815,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3596,(R (R Z7407 u16 16) u44 44),Z3596,Z3596⟩⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R Z4937 u26 26),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1763,Z5582,Z1763,Z1763⟩,⟨(R u115 Z2652 115),Z6889,(R u115 Z2652 115),(R u115 Z2652 115)⟩,⟨Z3830,(R (R Z7650 u28 28) u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4255 u26 26),(R (R Z7844 u44 44) u116 116),(R Z164 u20 20)⟩,⟨Z1082,(R Z5245 u96 96),Z1082,Z1082⟩,⟨(R u7 Z1981 7),Z5817,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2961 121),(R Z7077 u16 16),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4443 u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1317,(R Z5363 u26 26),Z1317,Z1317⟩,⟨(R Z2161 u46 46),(R Z6746 u116 116),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3413,(R Z7270 u116 116),Z3413,Z3413⟩⟩,⟨⟨Z629,Z4727,Z629,Z629⟩,⟨Z1598,Z5462,Z1598,Z1598⟩,⟨Z2435,Z6834,Z2435,Z2435⟩,⟨Z3666,(R Z7453 u16 16),Z3666,Z3666⟩⟩,⟨⟨(R u65 Z856 65),Z4960,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1822,(R Z5629 u96 96),Z1822,Z1822⟩,⟨Z2735,(R Z6913 u44 44),Z2735,Z2735⟩,⟨Z3877,Z7704,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4006 u76 76),(R (R Z7752 u28 28) u116 116),(R u65 Z23 65)⟩,⟨(R (R Z941 u20 20) u51 51),Z5009,(R (R Z941 u20 20) u51 51),(R (R Z941 u20 20) u51 51)⟩,⟨(R Z1868 u116 116),Z5669,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2849,(R Z6943 u16 16),Z2849,Z2849⟩⟩,⟨⟨Z268,(R Z4304 u26 26),Z268,Z268⟩,⟨(R u7 Z1145 7),Z5308,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2030,Z5869,Z2030,Z2030⟩,⟨Z3211,Z7140,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z428 65),Z4490,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1384,(R Z5396 u26 26),Z1384,Z1384⟩,⟨(R (R u107 Z2236 107) u123 123),Z6772,(R (R u107 Z2236 107) u123 123),(R (R u107 Z2236 107) u123 123)⟩,⟨Z3456,(R Z7339 u44 44),Z3456,Z3456⟩⟩,⟨⟨(R u94 Z681 94),(R (R Z4800 u76 76) u96 96),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R u65 Z1704 65),Z5506,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6855,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3756,Z7513,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4076,(R Z7785 u116 116),(R u1 Z40 1)⟩,⟨(R u84 Z1010 84),Z5054,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1905,Z5703,Z1905,Z1905⟩,⟨(R u115 Z2868 115),(R Z6992 u28 28),(R u115 Z2868 115),(R u115 Z2868 115)⟩⟩,⟨⟨(R u7 Z309 7),Z4364,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1191,(R Z5328 u26 26),Z1191,Z1191⟩,⟨Z2070,(R Z6533 u28 28),Z2070,Z2070⟩,⟨Z3322,(R Z7170 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R Z489 u76 76),Z4626,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5419,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2295,(R Z6790 u16 16),Z2295,Z2295⟩,⟨Z3528,(R Z7379 u44 44),Z3528,Z3528⟩⟩,⟨⟨(R u71 Z739 71),(R Z4879 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1750,Z5530,Z1750,Z1750⟩,⟨Z2576,(R Z6872 u116 116),Z2576,Z2576⟩,⟨Z3801,Z7600,Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z87,Z4211,(R Z7815 u116 116),Z87⟩,⟨Z1049,Z5211,Z1049,Z1049⟩,⟨(R (R Z1949 u46 46) u54 54),Z5752,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z7031 u44 44),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z329 71),Z4411,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1248 57),(R (R Z5349 u26 26) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6728,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3372,Z7239,Z3372,Z3372⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),Z4668,(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨Z1553,(R Z5442 u96 96),Z1553,Z1553⟩,⟨Z2403,Z6820,Z2403,Z2403⟩,⟨Z3616,(R (R Z7424 u16 16) u28 28),Z3616,Z3616⟩⟩,⟨⟨Z811,(R Z4941 u26 26),Z811,Z811⟩,⟨(R (R Z1789 u43 43) u51 51),(R Z5590 u96 96),(R (R Z1789 u43 43) u51 51),(R (R Z1789 u43 43) u51 51)⟩,⟨(R (R (R u115 Z2661 115) u116 116) u123 123),Z6893,(R (R (R u115 Z2661 115) u116 116) u123 123),(R (R (R u115 Z2661 115) u116 116) u123 123)⟩,⟨Z3859,(R Z7656 u44 44),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4263 u26 26) u96 96),(R Z7850 u44 44),(R u84 Z186 84)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5250,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),Z5826,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7084,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4458 u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u94 Z1325 94),(R Z5369 u26 26),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨Z2177,Z6753,Z2177,Z2177⟩,⟨Z3425,(R Z7283 u44 44),Z3425,Z3425⟩⟩,⟨⟨Z637,(R (R Z4768 u26 26) u76 76),Z637,Z637⟩,⟨(R Z1603 u96 96),Z5471,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u107 Z2440 107),(R Z6839 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3677,(R (R Z7459 u16 16) u116 116),Z3677,Z3677⟩⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R Z4966 u96 96),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1830,(R Z5641 u96 96),Z1830,Z1830⟩,⟨(R (R Z2744 u54 54) u61 61),Z6921,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3881,(R Z7719 u44 44),Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3886,(R Z7734 u28 28),(R u1 Z7 1)⟩,⟨Z897,(R Z4988 u96 96),Z897,Z897⟩,⟨Z1846,(R Z5652 u96 96),Z1846,Z1846⟩,⟨(R (R Z2766 u118 118) u125 125),Z6929,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4272 u26 26),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1114,Z5262,Z1114,Z1114⟩,⟨(R u7 Z1997 7),Z5836,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3031 57),Z7111,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4466 u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1341,(R Z5375 u26 26),Z1341,Z1341⟩,⟨(R (R Z2188 u110 110) u122 122),Z6759,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3434,(R (R Z7297 u16 16) u28 28),Z3434,Z3434⟩⟩,⟨⟨Z647,(R (R Z4787 u26 26) u76 76),Z647,Z647⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z5486,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2454,(R (R Z6844 u28 28) u44 44),Z2454,Z2454⟩,⟨Z3707,(R Z7469 u16 16),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4028 u76 76),(R (R (R Z7764 u28 28) u44 44) u116 116),(R u65 Z29 65)⟩,⟨(R u115 (R u84 Z950 84) 115),Z5033,(R u115 (R u84 Z950 84) 115),(R u115 (R u84 Z950 84) 115)⟩,⟨Z1876,Z5684,Z1876,Z1876⟩,⟨Z2855,(R Z6957 u116 116),Z2855,Z2855⟩⟩,⟨⟨Z288,(R Z4311 u26 26),Z288,Z288⟩,⟨(R u71 Z1161 71),(R Z5315 u26 26),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2052,(R Z6109 u16 16),Z2052,Z2052⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7148 u44 44),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z453,Z4510,Z453,Z453⟩,⟨(R Z1393 u123 123),(R Z5402 u26 26),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u107 Z2269 107),(R Z6777 u116 116),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3500,(R Z7355 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u94 Z695 94),(R (R Z4813 u76 76) u96 96),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨Z1723,(R Z5513 u96 96),Z1723,Z1723⟩,⟨(R u57 Z2512 57),Z6860,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3762,(R (R Z7529 u28 28) u116 116),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4110,(R (R Z7792 u44 44) u116 116),(R u1 Z45 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5197 u26 26),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1920,Z5715,Z1920,Z1920⟩,⟨Z2885,Z7003,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z317 7),(R Z4372 u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1205 u20 20),(R Z5336 u26 26),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2075,Z6715,Z2075,Z2075⟩,⟨Z3328,(R Z7193 u16 16),Z3328,Z3328⟩⟩,⟨⟨Z496,Z4640,Z496,Z496⟩,⟨(R u94 Z1481 94),Z5428,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6800,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3574,Z7391,Z3574,Z3574⟩⟩,⟨⟨(R u71 Z748 71),(R Z4899 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1756,Z5548,Z1756,Z1756⟩,⟨Z2596,(R (R Z6879 u44 44) u116 116),Z2596,Z2596⟩,⟨Z3809,(R Z7616 u116 116),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4231,(R Z7827 u44 44),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1072,Z5221,Z1072,Z1072⟩,⟨Z1963,Z5776,Z1963,Z1963⟩,⟨(R u57 Z2939 57),(R Z7064 u44 44),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z334,(R Z4422 u96 96),Z334,Z334⟩,⟨(R u121 Z1274 121),(R Z5355 u26 26),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6738 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3380,(R Z7252 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z615,Z4691,Z615,Z615⟩,⟨Z1562,Z5448,Z1562,Z1562⟩,⟨(R Z2427 u43 43),Z6826,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3644,(R Z7435 u16 16),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z843 65),(R Z4948 u26 26),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u115 Z1797 115),(R Z5597 u96 96),(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨Z2678,Z6898,Z2678,Z2678⟩,⟨Z3864,(R Z7682 u44 44),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3984 u76 76),(R Z7738 u28 28),(R u1 Z15 1)⟩,⟨(R u84 Z904 84),Z4992,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1853,Z5659,Z1853,Z1853⟩,⟨(R Z2771 u125 125),(R (R Z6936 u16 16) u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4284 u26 26),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1129,Z5289,Z1129,Z1129⟩,⟨(R u71 Z2013 71),Z5849,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7124 u44 44),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4473,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1369,(R Z5380 u26 26),Z1369,Z1369⟩,⟨(R u107 Z2220 107),Z6765,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3443,(R Z7301 u16 16),Z3443,Z3443⟩⟩,⟨⟨Z652,(R (R Z4792 u26 26) u76 76),Z652,Z652⟩,⟨(R u1 Z1672 1),Z5493,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),Z6848,(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,⟨Z3713,(R (R Z7481 u16 16) u116 116),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4044 u76 76),Z7770,(R u65 Z33 65)⟩,⟨(R u84 Z998 84),Z5039,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1895,Z5690,Z1895,Z1895⟩,⟨Z2859,(R Z6978 u44 44),Z2859,Z2859⟩⟩,⟨⟨Z295,(R Z4319 u96 96),Z295,Z295⟩,⟨(R u71 Z1169 71),(R Z5320 u26 26),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2058,(R Z6313 u16 16),Z2058,Z2058⟩,⟨(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z7156 u116 116),(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩,⟨⟨Z473,Z4548,Z473,Z473⟩,⟨(R u84 Z1435 84),(R Z5407 u26 26),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u107 Z2274 107),(R (R Z6783 u16 16) u28 28),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3506,Z7364,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z719 7),(R Z4825 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1731,Z5521,Z1731,Z1731⟩,⟨(R u121 Z2542 121),(R Z6865 u44 44),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3776,Z7547,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4192 u26 26),(R Z7801 u116 116),(R u65 Z65 65)⟩,⟨Z1025,(R Z5202 u26 26),Z1025,Z1025⟩,⟨Z1924,Z5737,Z1924,Z1924⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7018 u44 44),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),Z4383,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1215 84),(R (R Z5340 u26 26) u96 96),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2079,Z6720,Z2079,Z2079⟩,⟨Z3337,(R Z7199 u16 16),Z3337,Z3337⟩⟩,⟨⟨(R Z517 u43 43),Z4650,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z5432 u96 96),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2339,Z6811,Z2339,Z2339⟩,⟨Z3593,Z7396,Z3593,Z3593⟩⟩,⟨⟨Z799,Z4925,Z799,Z799⟩,⟨Z1760,Z5574,Z1760,Z1760⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z6886 u16 16),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3825,(R Z7639 u44 44),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4244,(R Z7835 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1076,Z5233,Z1076,Z1076⟩,⟨(R (R Z1975 u110 110) u118 118),Z5786,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u57 Z2946 57),(R Z7074 u16 16),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4438 u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1280 121),(R Z5360 u26 26),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2136,Z6743,Z2136,Z2136⟩,⟨Z3386,(R Z7261 u44 44),Z3386,Z3386⟩⟩,⟨⟨Z623,Z4716,Z623,Z623⟩,⟨Z1594,Z5453,Z1594,Z1594⟩,⟨(R u107 Z2432 107),Z6830,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3651,(R (R Z7448 u16 16) u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z851 65),Z4952,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1818,(R Z5606 u96 96),Z1818,Z1818⟩,⟨(R (R Z2689 u20 20) u51 51),Z6905,(R (R Z2689 u20 20) u51 51),(R (R Z2689 u20 20) u51 51)⟩,⟨Z3874,Z7698,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3996 u76 76),(R Z7748 u28 28),(R u65 Z20 65)⟩,⟨Z917,Z4999,Z917,Z917⟩,⟨Z1862,Z5665,Z1862,Z1862⟩,⟨Z2834,(R Z6940 u16 16),Z2834,Z2834⟩⟩,⟨⟨Z262,(R Z4298 u26 26),Z262,Z262⟩,⟨(R u7 Z1139 7),Z5296,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2021 71),Z5860,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z3120 u122 122) u123 123) u128 128),(R (R Z7133 u28 28) u44 44),(R (R (R Z3120 u122 122) u123 123) u128 128),(R (R (R Z3120 u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),Z4482,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1375,(R Z5393 u26 26),Z1375,Z1375⟩,⟨(R u107 Z2228 107),(R Z6769 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3451,(R (R Z7305 u16 16) u116 116),Z3451,Z3451⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4797 u26 26) u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1695 65),Z5503,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2489,(R Z6852 u44 44),Z2489,Z2489⟩,⟨Z3737,Z7506,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4059 u26 26),Z7777,(R u1 Z37 1)⟩,⟨(R u84 Z1004 84),Z5051,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1900,Z5696,Z1900,Z1900⟩,⟨(R u115 Z2864 115),Z6983,(R u115 Z2864 115),(R u115 Z2864 115)⟩⟩,⟨⟨(R u7 Z304 7),Z4358,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1175 71),(R Z5325 u26 26),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2064,Z6473,Z2064,Z2064⟩,⟨Z3318,(R Z7167 u44 44),Z3318,Z3318⟩⟩,⟨⟨Z486,Z4578,Z486,Z486⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5415 u26 26),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2282,(R Z6787 u16 16),Z2282,Z2282⟩,⟨Z3524,Z7369,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z725 7),(R Z4856 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1744,Z5526,Z1744,Z1744⟩,⟨(R u121 Z2550 121),Z6869,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3793,(R Z7591 u28 28),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4203 u96 96),Z7809,(R u65 Z69 65)⟩,⟨Z1041,Z5208,Z1041,Z1041⟩,⟨Z1937,Z5748,Z1937,Z1937⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z7026,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z326 71),Z4400,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1227 84),(R (R Z5345 u26 26) u96 96),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2083,Z6725,Z2083,Z2083⟩,⟨Z3353,Z7227,Z3353,Z3353⟩⟩,⟨⟨(R u107 Z538 107),Z4662,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u126 (R u94 Z1545 94) 126),(R Z5437 u96 96),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6816 u116 116),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3613,(R (R Z7413 u16 16) u28 28),Z3613,Z3613⟩⟩,⟨⟨(R Z808 u96 96),(R Z4938 u26 26),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1764,Z5584,Z1764,Z1764⟩,⟨(R u115 Z2655 115),Z6890,(R u115 Z2655 115),(R u115 Z2655 115)⟩,⟨Z3837,Z7652,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4256 u26 26),(R Z7845 u44 44),(R Z166 u20 20)⟩,⟨Z1088,(R Z5246 u96 96),Z1088,Z1088⟩,⟨(R u7 Z1984 7),Z5820,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2962 121),(R (R Z7078 u16 16) u44 44),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4446 u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u94 Z1319 94),(R Z5365 u26 26),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R (R Z2162 u44 44) u46 46),Z6748,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3415,Z7273,Z3415,Z3415⟩⟩,⟨⟨Z631,Z4732,Z631,Z631⟩,⟨(R Z1600 u96 96),Z5463,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2437,(R Z6835 u44 44),Z2437,Z2437⟩,⟨Z3668,(R Z7454 u16 16),Z3668,Z3668⟩⟩,⟨⟨Z859,Z4963,Z859,Z859⟩,⟨Z1824,(R Z5630 u96 96),Z1824,Z1824⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6917 u16 16),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3878,Z7713,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4010 u76 76),(R (R Z7757 u28 28) u116 116),(R u65 Z25 65)⟩,⟨(R (R Z942 u20 20) u51 51),Z5010,(R (R Z942 u20 20) u51 51),(R (R Z942 u20 20) u51 51)⟩,⟨(R Z1869 u116 116),Z5670,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R Z2850 u51 51),(R (R Z6944 u16 16) u116 116),(R Z2850 u51 51),(R Z2850 u51 51)⟩⟩,⟨⟨Z269,(R Z4305 u26 26),Z269,Z269⟩,⟨(R u7 Z1146 7),Z5310,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2041,Z5871,Z2041,Z2041⟩,⟨Z3230,(R Z7141 u44 44),Z3230,Z3230⟩⟩,⟨⟨(R u65 Z430 65),Z4492,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1389 u123 123),(R Z5397 u26 26),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R (R u107 Z2238 107) u123 123),Z6773,(R (R u107 Z2238 107) u123 123),(R (R u107 Z2238 107) u123 123)⟩,⟨Z3458,Z7344,Z3458,Z3458⟩⟩,⟨⟨(R u94 Z684 94),(R Z4807 u76 76),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1706,Z5507,Z1706,Z1706⟩,⟨(R (R Z2504 u110 110) u128 128),Z6856,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3757,Z7516,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4080,Z7786,(R u1 Z41 1)⟩,⟨(R u84 Z1013 84),Z5056,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1908,Z5705,Z1908,Z1908⟩,⟨(R u115 Z2869 115),(R Z6994 u28 28),(R u115 Z2869 115),(R u115 Z2869 115)⟩⟩,⟨⟨(R u7 Z310 7),Z4365,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1196,(R Z5330 u26 26),Z1196,Z1196⟩,⟨Z2071,Z6577,Z2071,Z2071⟩,⟨Z3323,Z7179,Z3323,Z3323⟩⟩,⟨⟨(R Z490 u76 76),Z4628,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u94 Z1474 94),Z5421,(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨Z2310,(R (R Z6791 u16 16) u116 116),Z2310,Z2310⟩,⟨Z3531,(R Z7384 u44 44),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z740 71),(R Z4880 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1751,Z5531,Z1751,Z1751⟩,⟨(R Z2581 u54 54),(R Z6874 u44 44),(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3803,(R Z7601 u44 44),Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z88,Z4212,(R Z7819 u44 44),Z88⟩,⟨Z1058,Z5212,Z1058,Z1058⟩,⟨(R (R Z1950 u46 46) u54 54),Z5765,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R Z7032 u44 44) u116 116),(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z330 71),Z4412,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1265 121),(R (R Z5350 u26 26) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2115 121),(R Z6729 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3373,Z7243,Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),Z4670,(R (R (R Z571 u16 16) u28 28) u44 44),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨Z1554,Z5443,Z1554,Z1554⟩,⟨Z2404,Z6821,Z2404,Z2404⟩,⟨Z3618,(R Z7425 u16 16),Z3618,Z3618⟩⟩,⟨⟨(R u1 Z814 1),(R Z4942 u26 26),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1790 u43 43) u51 51),(R Z5591 u96 96),(R (R Z1790 u43 43) u51 51),(R (R Z1790 u43 43) u51 51)⟩,⟨(R (R (R u115 Z2663 115) u116 116) u123 123),Z6894,(R (R (R u115 Z2663 115) u116 116) u123 123),(R (R (R u115 Z2663 115) u116 116) u123 123)⟩,⟨Z3860,(R Z7658 u116 116),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4264 u26 26) u96 96),(R (R Z7851 u44 44) u116 116),(R Z189 u76 76)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5251,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),Z5827,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7089,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4459 u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u94 Z1326 94),(R Z5370 u26 26),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6755,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3427,(R Z7285 u116 116),Z3427,Z3427⟩⟩,⟨⟨Z638,(R Z4782 u76 76),Z638,Z638⟩,⟨(R Z1604 u96 96),Z5472,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2443,(R Z6840 u28 28),Z2443,Z2443⟩,⟨Z3689,(R Z7461 u16 16),Z3689,Z3689⟩⟩,⟨⟨(R Z887 u20 20),Z4976,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1831,(R Z5642 u96 96),Z1831,Z1831⟩,⟨Z2757,Z6923,Z2757,Z2757⟩,⟨Z3882,(R Z7723 u44 44),Z3882,Z3882⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32577 ok32577)
