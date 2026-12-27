import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s25282 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 83568924131352) (lf 155653) (lf 155653)) (node (lf 1107989974220161174) (lf 8265006136212335362102) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1108012517094375590) (lf 137997836189704) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3285391) (lf 87970996813846) (lf 3285391) (lf 3285391))) (node (node (lf 1237015) (lf 864776894657544220) (lf 1237015) (lf 1237015)) (node (lf 98530627489893313900199942) (lf 125351037075514) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1666396739890462770) (lf 1130525563267301412) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 109962706092076) (lf 8191210140623480274976) (lf 109962706092076) (lf 109962706092076))) (node (node (lf 4228112411) (lf 85770363551772) (lf 4228112411) (lf 4228112411)) (node (lf 62128917192781) (lf 1116998269160849472) (lf 62128917192781) (lf 62128917192781)) (node (lf 3293443) (lf 1130534363252768862) (lf 3293443) (lf 3293443)) (node (lf 136352327729216) (lf 8191210149419573297200) (lf 136352327729216) (lf 136352327729216))) (node (node (lf 10994736881380318601250) (lf 8412535051706494795828) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1826911) (lf 126452293746764) (lf 1826911) (lf 1826911)) (node (lf 3473717) (lf 1071931485487448072) (lf 3473717) (lf 3473717)) (lf 16107159664))) (node (node (node (lf 73735) (lf 1026904284635807768) (lf 73735) (lf 73735)) (node (lf 35738356244535) (lf 1008906378532192310) (lf 35738356244535) (lf 35738356244535)) (node (lf 1630363545429098538) (lf 137999446966284) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3539321) (lf 130851950936086) (lf 3539321) (lf 3539321))) (node (node (lf 13745439023113) (lf 864776897476165660) (lf 13745439023113) (lf 13745439023113)) (node (lf 57730333745223) (lf 126450951569466) (lf 57730333745223) (lf 57730333745223)) (node (lf 8121147447) (lf 16844931114) (lf 8121147447) (lf 8121147447)) (node (lf 105565196386356) (lf 11006705700) (lf 105565196386356) (lf 105565196386356))) (node (node (lf 87046201075363972785569808) (lf 94564040261676) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 12470404365078690807826) (lf 963880279876485192) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 3293453) (lf 675614715862499336) (lf 3293453) (lf 3293453)) (node (lf 737356) (lf 130855172161606) (lf 737356) (lf 737356))) (node (node (lf 4228259887) (lf 8486367063997741006900) (lf 4228259887) (lf 4228259887)) (node (lf 6510338137) (lf 1008923972731666518) (lf 6510338137) (lf 6510338137)) (node (lf 3375425) (lf 6979534860) (lf 3375425) (lf 3375425)) (lf 8264916047727113371672))) (node (node (node (lf 9887797121270329483268) (lf 9150666008041444212760) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1564854) (lf 8486511180285328752694) (lf 1564854) (lf 1564854)) (node (lf 69826438324303) (lf 137998775959574) (lf 69826438324303) (lf 69826438324303)) (node (lf 10201022488) (lf 130849266024474) (lf 10201022488) (lf 10201022488))) (node (node (lf 87971199090824) (lf 1008892084881031196) (lf 87971199090824) (lf 87971199090824)) (node (lf 114362699776136) (lf 963875879145537600) (lf 114362699776136) (lf 114362699776136)) (node (lf 206716307161192) (lf 2056266) (lf 206716307161192) (lf 206716307161192)) (node (lf 12214550582) (lf 891803990651093030) (lf 12214550582) (lf 12214550582))) (node (node (lf 55528894341157) (lf 8486403088396713525292) (lf 55528894341157) (lf 55528894341157)) (node (lf 135804653068439) (lf 9150620998433449492552) (lf 135804653068439) (lf 135804653068439)) (node (lf 3162395) (lf 747672307753074696) (lf 3162395) (lf 3162395)) (node (lf 136353804124246) (lf 936853181467017278) (lf 136353804124246) (lf 136353804124246))) (node (node (lf 12953460909) (lf 98963160662068) (lf 12953460909) (lf 12953460909)) (node (lf 1859683) (lf 1117018059967332442) (lf 1859683) (lf 1859683)) (node (lf 3195211) (lf 12751192076) (lf 3195211) (lf 3195211)) (lf 7084369463003828371480))) (node (node (node (lf 5436088337) (lf 8264952078723155656732) (lf 5436088337) (lf 5436088337)) (node (lf 5033746499) (lf 1026926274868150330) (lf 5033746499) (lf 5033746499)) (node (lf 1657386792662138960) (lf 16845176858) (lf 1657386792662138960) (lf 1657386792662138960)) (node (lf 105563585773596) (lf 6979928090) (lf 105563585773596) (lf 105563585773596))) (node (node (lf 1946378261) (lf 85769021243420) (lf 1946378261) (lf 1946378261)) (node (lf 5436448837) (lf 1026926274868363328) (lf 5436448837) (lf 5436448837)) (node (lf 1720444884563640414) (lf 138001997561926) (lf 1720444884563640414) (lf 1720444884563640414)) (node (lf 15435874362) (lf 891817184522125354) (lf 15435874362) (lf 15435874362))) (node (node (lf 15436529831) (lf 1008900881645305900) (lf 15436529831) (lf 15436529831)) (node (lf 66526426767385) (lf 126450683035724) (lf 66526426767385) (lf 66526426767385)) (node (lf 3309863) (lf 108860778528776) (lf 3309863) (lf 3309863)) (node (lf 136354475212896) (lf 8781587036667273412678) (lf 136354475212896) (lf 136354475212896))) (node (node (lf 1387137825643986964) (lf 8855473082258443518004) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 129757741859012) (lf 9150666047623862812768) (lf 129757741859012) (lf 129757741859012)) (node (lf 3277151) (lf 855765297221812244) (lf 3277151) (lf 3277151)) (lf 7896071238244798824472)))) (node (node (node (node (lf 286739) (lf 1080947480969445400) (lf 286739) (lf 286739)) (node (lf 34638576050203) (lf 9150449851752004452406) (lf 34638576050203) (lf 34638576050203)) (node (lf 66527500755045) (lf 137997836435464) (lf 66527500755045) (lf 66527500755045)) (node (lf 3457393) (lf 738672807227195414) (lf 3457393) (lf 3457393))) (node (node (lf 84022336846697872777953286) (lf 85767947239452) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 127008023060679) (lf 8456339514) (lf 127008023060679) (lf 127008023060679)) (node (lf 2023603) (lf 1130507971215212582) (lf 2023603) (lf 2023603)) (node (lf 11543461932) (lf 936836690403262496) (lf 11543461932) (lf 11543461932))) (node (node (lf 6375858207) (lf 810742496966901804) (lf 6375858207) (lf 6375858207)) (node (lf 101553901350691461298487312) (lf 1026930672914759752) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3449251) (lf 74771756843016) (lf 3449251) (lf 3449251)) (node (lf 963880277192015879) (lf 8781650074967428808752) (lf 963880277192015879) (lf 963880277192015879))) (node (node (lf 24741897609229) (lf 98961147248692) (lf 24741897609229) (lf 24741897609229)) (node (lf 69825364451415) (lf 136347898544204) (lf 69825364451415) (lf 69825364451415)) (node (lf 3424567) (lf 8781650052977196253192) (lf 3424567) (lf 3424567)) (lf 702645108646051864))) (node (node (node (lf 1122313) (lf 1116976278525394968) (lf 1122313) (lf 1122313)) (node (lf 35738356211743) (lf 963870381855916086) (lf 35738356211743) (lf 35738356211743)) (node (lf 15906676909) (lf 138000520839180) (lf 15906676909) (lf 15906676909)) (node (lf 3359103) (lf 82470352125974) (lf 3359103) (lf 3359103))) (node (node (lf 48929945346057) (lf 900805692481929244) (lf 48929945346057) (lf 48929945346057)) (node (lf 57729259970569) (lf 8456585274) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798679) (lf 16845176874) (lf 7986798679) (lf 7986798679)) (node (lf 117659824472116) (lf 891803990382428198) (lf 117659824472116) (lf 117659824472116))) (node (node (lf 123708011454617) (lf 1080958476085575724) (lf 123708011454617) (lf 123708011454617)) (node (lf 1720468) (lf 1117002666804461640) (lf 1720468) (lf 1720468)) (node (lf 3260687) (lf 747672307484540936) (lf 3260687) (lf 3260687)) (node (lf 7114162183) (lf 852042) (lf 7114162183) (lf 7114162183))) (node (node (lf 7449468971) (lf 7896107282434980642868) (lf 7449468971) (lf 7449468971)) (node (lf 53332690018337) (lf 1035945569153761366) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522881) (lf 87966836064268) (lf 3522881) (lf 3522881)) (lf 7084360455804573614104))) (node (node (node (lf 647185) (lf 774704902915325980) (lf 647185) (lf 647185)) (node (lf 175926223028256) (lf 1026920777712959542) (lf 175926223028256) (lf 175926223028256)) (node (lf 110620845065368920025317422) (lf 1130517865746268182) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 10201284632) (lf 720922) (lf 10201284632) (lf 10201284632))) (node (node (lf 32437673615379) (lf 1080949679992700956) (lf 32437673615379) (lf 32437673615379)) (node (lf 58829979639883) (lf 1035933474257207360) (lf 58829979639883) (lf 58829979639883)) (node (lf 17181909238) (lf 16846274670) (lf 17181909238) (lf 17181909238)) (node (lf 131953610063926) (lf 1071947978161864742) (lf 131953610063926) (lf 131953610063926))) (node (node (lf 10773348923200854310916) (lf 1035922479140929580) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1108003719927611542) (lf 9150666034429723279432) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3178785) (lf 747672309900558344) (lf 3178785) (lf 3178785)) (node (lf 15301640282) (lf 936853182003937342) (lf 15301640282) (lf 15301640282))) (node (node (lf 131954281685164) (lf 963869282344288308) (lf 131954281685164) (lf 131954281685164)) (node (lf 7181492323) (lf 1117019159478976602) (lf 7181492323) (lf 7181492323)) (node (lf 3178833) (lf 851980) (lf 3178833) (lf 3178833)) (lf 819738701105381400))) (node (node (node (lf 5570207763) (lf 819740897981153308) (lf 5570207763) (lf 5570207763)) (node (lf 55530505150531) (lf 105561572507706) (lf 55530505150531) (lf 55530505150531)) (node (lf 132507057660081) (lf 1130500274231050272) (lf 132507057660081) (lf 132507057660081)) (node (lf 10469720092) (lf 738678304785334304) (lf 10469720092) (lf 10469720092))) (node (node (lf 2214830093) (lf 8486511165991677591580) (lf 2214830093) (lf 2214830093)) (node (lf 7449747535) (lf 8412724209487914467392) (lf 7449747535) (lf 7449747535)) (node (lf 17249018097) (lf 138002668585034) (lf 17249018097) (lf 17249018097)) (node (lf 16643981370) (lf 108856617779242) (lf 16643981370) (lf 16643981370))) (node (node (lf 11879620745) (lf 1026915281496997932) (lf 11879620745) (lf 11879620745)) (node (lf 6376087627) (lf 1026943867054456908) (lf 6376087627) (lf 6376087627)) (node (lf 3244331) (lf 7305766411889671651336) (lf 3244331) (lf 3244331)) (node (lf 131956697071716) (lf 6980042826) (lf 131956697071716) (lf 131956697071716))) (node (node (lf 99517749035156) (lf 100060658876470) (lf 99517749035156) (lf 99517749035156)) (node (lf 129757741613220) (lf 125352782151780) (lf 129757741613220) (lf 129757741613220)) (node (lf 3424613) (lf 7010483405318030360596) (lf 3424613) (lf 3424613)) (lf 864774698452910104)))) (node (node (node (node (lf 872488965) (lf 8265105198911463276568) (lf 872488965) (lf 872488965)) (node (lf 12953559221) (lf 8265042165009354391606) (lf 12953559221) (lf 12953559221)) (node (lf 66527500755017) (lf 1130512367248523272) (lf 66527500755017) (lf 66527500755017)) (node (lf 3424627) (lf 999881586956910614) (lf 3424627) (lf 3424627))) (node (node (lf 118209782161559) (lf 1080949679992553500) (lf 118209782161559) (lf 118209782161559)) (node (lf 15436792007) (lf 123151745499194) (lf 15436792007) (lf 15436792007)) (node (lf 1859795) (lf 137999850078246) (lf 1859795) (lf 1859795)) (node (lf 126455380754476) (lf 891802890870800420) (lf 126455380754476) (lf 126455380754476))) (node (node (lf 53328528777241) (lf 7084369473998944649260) (lf 53328528777241) (lf 53328528777241)) (node (lf 15034097864) (lf 109959619117128) (lf 15034097864) (lf 15034097864)) (node (lf 3178761) (lf 81372987424776) (lf 3178761) (lf 3178761)) (node (lf 125357748158536) (lf 122058542137406) (lf 125357748158536) (lf 125357748158536))) (node (node (lf 103365905588388) (lf 1116991671687921716) (lf 103365905588388) (lf 103365905588388)) (node (lf 105784551419033653416149022) (lf 117654858448982) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3440955) (lf 82468338319372) (lf 3440955) (lf 3440955)) (lf 8412417942723020161048))) (node (node (node (lf 9740205143287027277830) (lf 8855446045267516456984) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 69823216705583) (lf 1008906378532306998) (lf 69823216705583) (lf 69823216705583)) (node (lf 69826572574827) (lf 16844931084) (lf 69826572574827) (lf 69826572574827)) (node (lf 3473791) (lf 792723697592205338) (lf 3473791) (lf 3473791))) (node (node (lf 10330320810210796666888) (lf 8412616103305648078876) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 57730333745161) (lf 7896107289032050409536) (lf 57730333745161) (lf 57730333745161)) (node (lf 16712130775) (lf 1130512369932877872) (lf 16712130775) (lf 16712130775)) (node (lf 12080463924) (lf 8781442903887011250214) (lf 12080463924) (lf 12080463924))) (node (node (lf 123158188531868) (lf 7896071249239915102252) (lf 123158188531868) (lf 123158188531868)) (node (lf 52232775721031) (lf 9150593976835685220424) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227925) (lf 882780298318921736) (lf 3227925) (lf 3227925)) (node (lf 1032268) (lf 852056) (lf 1032268) (lf 1032268))) (node (node (lf 1450033) (lf 8855337974269622157364) (lf 1450033) (lf 1450033)) (node (lf 53332287299617) (lf 1080981566769725526) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162439) (lf 1071947978161569804) (lf 3162439) (lf 3162439)) (lf 810731501850624024))) (node (node (node (lf 1140957193) (lf 8855211860285916020764) (lf 1140957193) (lf 1140957193)) (node (lf 141300197630113) (lf 100064014712886) (lf 141300197630113) (lf 141300197630113)) (node (lf 1966319) (lf 137999446966298) (lf 1966319) (lf 1966319)) (node (lf 10201415704) (lf 104458571202586) (lf 10201415704) (lf 10201415704))) (node (node (lf 10404368998033204142098) (lf 8412679153700431380508) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12175328519692063703115) (lf 963875879414054976) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 2105595) (lf 1130517868430622782) (lf 2105595) (lf 2105595)) (node (lf 13422362682) (lf 891809487940616234) (lf 13422362682) (lf 13422362682))) (node (node (lf 125906229502117) (lf 8412679162496524402732) (lf 125906229502117) (lf 125906229502117)) (node (lf 66526963769431) (lf 1008923970718318668) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293473) (lf 9127149576) (lf 3293473) (lf 3293473)) (node (lf 131948912263175) (lf 8781650082664010203198) (lf 131948912263175) (lf 131948912263175))) (node (node (lf 3557187603) (lf 1008905279020679220) (lf 3557187603) (lf 3557187603)) (node (lf 1876069) (lf 8456585306) (lf 1876069) (lf 1876069)) (node (lf 3162451) (lf 108856617779212) (lf 3162451) (lf 3162451)) (lf 819738703521300504))) (node (node (node (lf 29139004465171) (lf 7896026204447548293148) (lf 29139004465171) (lf 29139004465171)) (node (lf 97926681079912863791333380) (lf 1008916274136809530) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1085498367919390896) (lf 137999447310368) (lf 1085498367919390896) (lf 1085498367919390896)) (node (lf 10469851164) (lf 104464342564896) (lf 10469851164) (lf 10469851164))) (node (node (lf 12617777309) (lf 1008892086894460956) (lf 12617777309) (lf 12617777309)) (node (lf 6375989319) (lf 9150593972437638709312) (lf 6375989319) (lf 6375989319)) (node (lf 17248952513) (lf 138004682096714) (lf 17248952513) (lf 17248952513)) (node (lf 117660629778496) (lf 5906186282) (lf 117660629778496) (lf 117660629778496))) (node (node (lf 11812503688) (lf 1035922480751755308) (lf 11812503688) (lf 11812503688)) (node (lf 52232909840411) (lf 1117015860944044108) (lf 52232909840411) (lf 52232909840411)) (node (lf 3391789) (lf 8191237149027105013768) (lf 3391789) (lf 3391789)) (node (lf 131956831289446) (lf 999913473465630800) (lf 131956831289446) (lf 131956831289446))) (node (node (lf 34638307581975) (lf 1026920777309962294) (lf 34638307581975) (lf 34638307581975)) (node (lf 57731273252903) (lf 1117019159479009382) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408231) (lf 104463537258516) (lf 3408231) (lf 3408231)) (lf 900803493458673688)))) (node (node (node (node (lf 4630618117) (lf 8855401009271242670104) (lf 4630618117) (lf 4630618117)) (node (lf 12685058205) (lf 9150485880549023481910) (lf 12685058205) (lf 12685058205)) (node (lf 66528037642313) (lf 1130525561388253192) (lf 66528037642313) (lf 66528037642313)) (node (lf 3408249) (lf 104463671476246) (lf 3408249) (lf 3408249))) (node (node (lf 117659959230615) (lf 7896071240443822080028) (lf 117659959230615) (lf 117659959230615)) (node (lf 40136939708425) (lf 131948912263226) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023543) (lf 138000520839210) (lf 2023543) (lf 2023543)) (node (lf 94566456066055) (lf 792723699337134116) (lf 94566456066055) (lf 94566456066055))) (node (node (lf 87045020344130017658339344) (lf 819749698637578284) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1728595) (lf 8486466154184659615816) (lf 1728595) (lf 1728595)) (node (lf 3293449) (lf 675614712641273864) (lf 3293449) (lf 3293449)) (node (lf 136352864600136) (lf 13154189380) (lf 136352864600136) (lf 136352864600136))) (node (node (lf 129754989961380) (lf 7896071253637961613364) (lf 129754989961380) (lf 129754989961380)) (node (lf 1835231) (lf 8486511197877514797142) (lf 1835231) (lf 1835231)) (node (lf 3244351) (lf 213004) (lf 3244351) (lf 3244351)) (lf 6641602569237720039448))) (node (node (node (lf 42333143932933) (lf 1035911484293300248) (lf 42333143932933) (lf 42333143932933)) (node (lf 12886466742) (lf 1080963973643976758) (lf 12886466742) (lf 12886466742)) (node (lf 62129856897103) (lf 138004682096652) (lf 62129856897103) (lf 62129856897103)) (node (lf 85772107743256) (lf 1071947978161569818) (lf 85772107743256) (lf 85772107743256))) (node (node (lf 88520954912905) (lf 9150485866255372320796) (lf 88520954912905) (lf 88520954912905)) (node (lf 114912455614601) (lf 900825485704495168) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577650871) (lf 138000521297968) (lf 16577650871) (lf 16577650871)) (node (lf 12080627764) (lf 11140792358) (lf 12080627764) (lf 12080627764))) (node (node (lf 2886000675) (lf 864785693569187884) (lf 2886000675) (lf 2886000675)) (node (lf 103367511432038939215151126) (lf 9150611991234194735176) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3277079) (lf 74773770223624) (lf 3277079) (lf 3277079)) (node (lf 125358687682646) (lf 15972810856) (lf 125358687682646) (lf 125358687682646))) (node (node (lf 62126769446929) (lf 98962086920244) (lf 62126769446929) (lf 62126769446929)) (node (lf 140752589668560) (lf 1080987063388209242) (lf 140752589668560) (lf 140752589668560)) (node (lf 3293511) (lf 6979665932) (lf 3293511) (lf 3293511)) (lf 8855247886883911794712))) (node (node (node (lf 2214731785) (lf 7084360458003596869660) (lf 2214731785) (lf 2214731785)) (node (lf 1153027620096835744) (lf 105558217064506) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 62129856913489) (lf 138001460477978) (lf 62129856913489) (lf 62129856913489)) (node (lf 94568469331996) (lf 107757106135066) (lf 94568469331996) (lf 94568469331996))) (node (node (lf 18143888236565) (lf 963856090620674076) (lf 18143888236565) (lf 18143888236565)) (node (lf 44535388921869) (lf 963875880487796800) (lf 44535388921869) (lf 44535388921869)) (node (lf 2105533) (lf 1130534361105285182) (lf 2105533) (lf 2105533)) (node (lf 6040272903) (lf 606250) (lf 6040272903) (lf 6040272903))) (node (node (lf 10847144907794593103878) (lf 1035922479141044268) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 66526426882073) (lf 1080981565829988428) (lf 66526426882073) (lf 66526426882073)) (node (lf 3162407) (lf 999873890375516168) (lf 3162407) (lf 3162407)) (node (lf 125359358771296) (lf 108858631077958) (lf 125359358771296) (lf 125359358771296))) (node (node (lf 12215287987) (lf 98964502954036) (lf 12215287987) (lf 12215287987)) (node (lf 1603338648727339044) (lf 8855464099248444571744) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3277145) (lf 675621309711040532) (lf 3277145) (lf 3277145)) (lf 963853888912834584))) (node (node (node (lf 10537345173) (lf 819740901202378780) (lf 10537345173) (lf 10537345173)) (node (lf 56630151028807) (lf 109959619084346) (lf 56630151028807) (lf 56630151028807)) (node (lf 974947) (lf 137999715483684) (lf 974947) (lf 974947)) (node (lf 100067101294636) (lf 10738270240) (lf 100067101294636) (lf 100067101294636))) (node (node (lf 2214846487) (lf 8855473069064303984668) (lf 2214846487) (lf 2214846487)) (node (lf 53331750412365) (lf 1026926276613275712) (lf 53331750412365) (lf 53331750412365)) (node (lf 3219847) (lf 1130534362313244752) (lf 3219847) (lf 3219847)) (node (lf 126456722931776) (lf 104465416306736) (lf 126456722931776) (lf 126456722931776))) (node (node (lf 58827831861283) (lf 7084369478396991160372) (lf 58827831861283) (lf 58827831861283)) (node (lf 794701) (lf 1117018059967332428) (lf 794701) (lf 794701)) (node (lf 3309873) (lf 8191246156226359771144) (lf 3309873) (lf 3309873)) (lf 16107044970)) (node (node (lf 105015642841239) (lf 100064014319670) (lf 105015642841239) (lf 105015642841239)) (node (lf 131407143297191) (lf 1117019159881777254) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391851) (lf 855765298027413524) (lf 3391851) (lf 3391851)) (lf 8412616101106624823320))))) (node (node (node (node (node (lf 286725) (lf 1008889885857775640) (lf 286725) (lf 286725)) (node (lf 1107986125593821334) (lf 8412580088802280210486) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1108016365720617126) (lf 1130485978969063432) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3375473) (lf 720658408717680662) (lf 3375473) (lf 3375473))) (node (node (lf 30238247673875) (lf 900805692213379100) (lf 30238247673875) (lf 30238247673875)) (node (lf 98531217785703672605851654) (lf 126450682921018) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056439) (lf 137999849701414) (lf 2056439) (lf 2056439)) (node (lf 11543347244) (lf 8781505950983259668512) (lf 11543347244) (lf 11543347244))) (node (node (lf 6375596059) (lf 1116978477951549468) (lf 6375596059) (lf 6375596059)) (node (lf 62128917192777) (lf 963880277192048712) (lf 62128917192777) (lf 62128917192777)) (node (lf 3318163) (lf 138004682096744) (lf 3318163) (lf 3318163)) (node (lf 105561572507655) (lf 855780693203468336) (lf 105561572507655) (lf 105561572507655))) (node (node (lf 1417261) (lf 819754096684089396) (lf 1417261) (lf 1417261)) (node (lf 53332690034775) (lf 8456585292) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522869) (lf 936823495189987336) (lf 3522869) (lf 3522869)) (lf 16644030584))) (node (node (node (lf 188423) (lf 1035911484024766488) (lf 188423) (lf 188423)) (node (lf 35738356244527) (lf 1026920777310109750) (lf 35738356244527) (lf 35738356244527)) (node (lf 1630361895557480490) (lf 137999715434508) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3187075) (lf 855766397539041302) (lf 3187075) (lf 3187075))) (node (node (lf 48929945346069) (lf 8855301932278463594524) (lf 48929945346069) (lf 48929945346069)) (node (lf 48933166964745) (lf 1080990361923141690) (lf 48933166964745) (lf 48933166964745)) (node (lf 8523800679) (lf 138002668585002) (lf 8523800679) (lf 8523800679)) (node (lf 109963242962996) (lf 7305766427282834440228) (lf 109963242962996) (lf 109963242962996))) (node (node (lf 106113677893785) (lf 1008900880973905964) (lf 106113677893785) (lf 106113677893785)) (node (lf 1761491) (lf 1008916274136957000) (lf 1761491) (lf 1761491)) (node (lf 3162383) (lf 7674521149379438624776) (lf 3162383) (lf 3162383)) (node (lf 15033172044) (lf 13959299146) (lf 15033172044) (lf 15033172044))) (node (node (lf 7449485359) (lf 864790091615698996) (lf 7449485359) (lf 7449485359)) (node (lf 6510338129) (lf 8486529212276024311894) (lf 6510338129) (lf 6510338129)) (node (lf 3408193) (lf 130849265893388) (lf 3408193) (lf 3408193)) (lf 774702705905336344))) (node (node (node (lf 9887797121271134814221) (lf 1116976278928293912) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 1581121) (lf 1008906379203444790) (lf 1581121) (lf 1581121)) (node (lf 69826438324271) (lf 16845553686) (lf 69826438324271) (lf 69826438324271)) (node (lf 109961363914776) (lf 1071953475719790618) (lf 109961363914776) (lf 109961363914776))) (node (node (lf 32437673631771) (lf 1026906483658948636) (lf 32437673631771) (lf 32437673631771)) (node (lf 50033081294923) (lf 105559156686912) (lf 50033081294923) (lf 50033081294923)) (node (lf 206716307161176) (lf 16846028880) (lf 206716307161176) (lf 206716307161176)) (node (lf 123157516910646) (lf 7674737338654227218470) (lf 123157516910646) (lf 123157516910646))) (node (node (lf 55528357404677) (lf 900814491930394668) (lf 55528357404677) (lf 55528357404677)) (node (lf 1108007568553951430) (lf 1035937873914544200) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3195163) (lf 7010510420318724866056) (lf 3195163) (lf 3195163)) (node (lf 14362329174) (lf 104459510825022) (lf 14362329174) (lf 14362329174))) (node (node (lf 16174686381) (lf 1080962874132234292) (lf 16174686381) (lf 16174686381)) (node (lf 6913040483) (lf 125352782102618) (lf 6913040483) (lf 6913040483)) (node (lf 3244363) (lf 606220) (lf 3244363) (lf 3244363)) (lf 7379517368183718068248))) (node (node (node (lf 5436219409) (lf 8412526031313100505116) (lf 5436219409) (lf 5436219409)) (node (lf 5570650179) (lf 1035933474257109050) (lf 5570650179) (lf 5570650179)) (node (lf 1657386792662138928) (lf 138004682096666) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 109961632350236) (lf 130849266286618) (lf 109961632350236) (lf 109961632350236))) (node (node (lf 1946378253) (lf 1080949679992815644) (lf 1946378253) (lf 1946378253)) (node (lf 5436465227) (lf 105560230543424) (lf 5436465227) (lf 5436465227)) (node (lf 1720444884563640382) (lf 1130525565549002822) (lf 1720444884563640382) (lf 1720444884563640382)) (node (lf 7114014727) (lf 104458571202602) (lf 7114014727) (lf 7114014727))) (node (node (lf 11879637157) (lf 8855446056262632734764) (lf 11879637157) (lf 11879637157)) (node (lf 12691900407449987498056) (lf 7114276940) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3326247) (lf 9127411720) (lf 3326247) (lf 3326247)) (node (lf 15033417824) (lf 108858631192646) (lf 15033417824) (lf 15033417824))) (node (node (lf 169328347742228) (lf 1035926878798266420) (lf 169328347742228) (lf 169328347742228)) (node (lf 129757741858980) (lf 1080987064327864416) (lf 129757741858980) (lf 129757741858980)) (node (lf 3318163) (lf 891794094777647124) (lf 3318163) (lf 3318163)) (lf 864774697379168280)))) (node (node (node (node (lf 548883) (lf 1116976278525280280) (lf 548883) (lf 548883)) (node (lf 1414164371814629418) (lf 864791192469504054) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 57731273498697) (lf 1130500272620437512) (lf 57731273498697) (lf 57731273498697)) (node (lf 3482023) (lf 10066673686) (lf 3482023) (lf 3482023))) (node (node (lf 84023517438318590189256710) (lf 1008892084880883740) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 14362935495) (lf 117653784674362) (lf 14362935495) (lf 14362935495)) (node (lf 2056419) (lf 1130512369261789222) (lf 2056419) (lf 2056419)) (node (lf 1008900880973791239) (lf 87967910264864) (lf 1008900880973791239) (lf 1008900880973791239))) (node (node (lf 1318945) (lf 8486313016404165951532) (lf 1318945) (lf 1318945)) (node (lf 101553901350691461298454544) (lf 109958276939848) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3482023) (lf 74772696367112) (lf 3482023) (lf 3482023)) (node (lf 117661166649416) (lf 108864402407486) (lf 117661166649416) (lf 117661166649416))) (node (node (lf 26941055082509) (lf 98962086772788) (lf 26941055082509) (lf 26941055082509)) (node (lf 69825364451407) (lf 1008923970718351446) (lf 69825364451407) (lf 69825364451407)) (node (lf 3522871) (lf 9932275724) (lf 3522871) (lf 3522871)) (lf 7379400274593406222360))) (node (node (node (lf 9739988966106397196292) (lf 83571340165144) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 69823350956087) (lf 8486466144289054965814) (lf 69823350956087) (lf 69823350956087)) (node (lf 131957302001836) (lf 2056204) (lf 131957302001836) (lf 131957302001836)) (node (lf 3383707) (lf 855771894291628058) (lf 3383707) (lf 3383707))) (node (node (lf 18143619751945) (lf 7896107269240841109532) (lf 18143619751945) (lf 18143619751945)) (node (lf 57730333810761) (lf 131949851967546) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986798647) (lf 138004682096682) (lf 7986798647) (lf 7986798647)) (node (lf 12080332852) (lf 91264431505446) (lf 12080332852) (lf 12080332852))) (node (node (lf 105563922071704) (lf 94566456180780) (lf 105563922071704) (lf 105563922071704)) (node (lf 14094467220) (lf 109959619231816) (lf 14094467220) (lf 14094467220)) (node (lf 3293455) (lf 74769609474056) (lf 3293455) (lf 3293455)) (node (lf 868428) (lf 13959364688) (lf 868428) (lf 868428))) (node (node (lf 4228243495) (lf 900818887560986676) (lf 4228243495) (lf 4228243495)) (node (lf 53332689952801) (lf 8855473100950141190230) (lf 53332689952801) (lf 53332689952801)) (node (lf 3547567) (lf 90164919828492) (lf 3547567) (lf 3547567)) (lf 7379508360984463310872))) (node (node (node (lf 647199) (lf 7895981168451274506268) (lf 647199) (lf 647199)) (node (lf 175926222913568) (lf 1026920779055136822) (lf 175926222913568) (lf 175926222913568)) (node (lf 16108085478) (lf 137998776336406) (lf 16108085478) (lf 16108085478)) (node (lf 123155503644696) (lf 14898937882) (lf 123155503644696) (lf 123155503644696))) (node (node (lf 50031738740763) (lf 1116978477548535836) (lf 50031738740763) (lf 50031738740763)) (node (lf 58829979607107) (lf 105560230428736) (lf 58829979607107) (lf 58829979607107)) (node (lf 17181909238) (lf 1130511271360757822) (lf 17181909238) (lf 17181909238)) (node (lf 136351656640566) (lf 8781587019075087368230) (lf 136351656640566) (lf 136351656640566))) (node (node (lf 12148121765) (lf 94565114150956) (lf 12148121765) (lf 12148121765)) (node (lf 1108007568553853078) (lf 1080973870188331080) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3211553) (lf 747672310840082440) (lf 3211553) (lf 3211553)) (node (lf 15435874394) (lf 8191291221909447508030) (lf 15435874394) (lf 15435874394))) (node (node (lf 1466419) (lf 8265105214304626065460) (lf 1466419) (lf 1466419)) (node (lf 7181459523) (lf 126452293746778) (lf 7181459523) (lf 7181459523)) (node (lf 3211601) (lf 104458571202572) (lf 3211601) (lf 3211601)) (lf 819738702179123224))) (node (node (node (lf 1812127763) (lf 7084369465202851627036) (lf 1812127763) (lf 1812127763)) (node (lf 55530505183301) (lf 109956263641146) (lf 55530505183301) (lf 55530505183301)) (node (lf 141303419117745) (lf 16845635616) (lf 141303419117745) (lf 141303419117745)) (node (lf 123155772080156) (lf 792721498568998944) (lf 123155772080156) (lf 123155772080156))) (node (node (lf 103914654638229) (lf 1008892085552283676) (lf 103914654638229) (lf 103914654638229)) (node (lf 5302214727) (lf 8486511185782886891584) (lf 5302214727) (lf 5302214727)) (node (lf 17249018081) (lf 16845045834) (lf 17249018081) (lf 17249018081)) (node (lf 1032250) (lf 936857579513495594) (lf 1032250) (lf 1032250))) (node (node (lf 11812520100) (lf 1035922479409578028) (lf 11812520100) (lf 11812520100)) (node (lf 6376087579) (lf 1035951066443415628) (lf 6376087579) (lf 6376087579)) (node (lf 3260715) (lf 855758700957646856) (lf 3260715) (lf 3260715)) (node (lf 136354743648356) (lf 1071978764487606346) (lf 136354743648356) (lf 136354743648356))) (node (node (lf 846776247694688404) (lf 963870381587251254) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1892455) (lf 9150666049822886068324) (lf 1892455) (lf 1892455)) (node (lf 3457381) (lf 720657310145576980) (lf 3457381) (lf 3457381)) (lf 8855301930079440338968)))) (node (node (node (node (lf 4630585349) (lf 8412679151501408124952) (lf 4630585349) (lf 4630585349)) (node (lf 12953559213) (lf 8412616117599299239990) (lf 12953559213) (lf 12953559213)) (node (lf 66528037642341) (lf 137997836697608) (lf 66528037642341) (lf 66528037642341)) (node (lf 3539315) (lf 82470351749142) (lf 3539315) (lf 3539315))) (node (node (lf 12215058583) (lf 85770363158556) (lf 12215058583) (lf 12215058583)) (node (lf 1646665) (lf 125351037190202) (lf 1646665) (lf 1646665)) (node (lf 1859763) (lf 1130525563401519142) (lf 1859763) (lf 1859763)) (node (lf 11543593004) (lf 90164919877668) (lf 11543593004) (lf 11543593004))) (node (node (lf 53330676293661) (lf 7379517379178834346028) (lf 53330676293661) (lf 53330676293661)) (node (lf 16107839688) (lf 963880277460566088) (lf 16107839688) (lf 16107839688)) (node (lf 3211529) (lf 7305577260705321746440) (lf 3211529) (lf 3211529)) (node (lf 126457259802696) (lf 12751536190) (lf 126457259802696) (lf 126457259802696))) (node (node (lf 1062952877965025444) (lf 98964502691892) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 105785658228184424664121374) (lf 1080981565830021206) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3473723) (lf 90162369609740) (lf 3473723) (lf 3473723)) (lf 702645111867277336))) (node (node (node (lf 13490135177) (lf 9150593950447406153752) (lf 13490135177) (lf 13490135177)) (node (lf 69823216705567) (lf 1026920777310224438) (lf 69823216705567) (lf 69823216705567)) (node (lf 62129856929871) (lf 138002668584972) (lf 62129856929871) (lf 62129856929871)) (node (lf 3539327) (lf 90164919828506) (lf 3539327) (lf 3539327))) (node (node (lf 88520954929301) (lf 8486403079600620503068) (lf 88520954929301) (lf 88520954929301)) (node (lf 99135754527527676485877828) (lf 900825484630753344) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16712130743) (lf 138000521052208) (lf 16712130743) (lf 16712130743)) (node (lf 131953475846196) (lf 104464745218086) (lf 131953475846196) (lf 131953475846196))) (node (node (lf 123158188531864) (lf 864785692495446060) (lf 123158188531864) (lf 123158188531864)) (node (lf 52232775720983) (lf 1008916276150272072) (lf 52232775720983) (lf 52232775720983)) (node (lf 3277077) (lf 891787497707880456) (lf 3277077) (lf 3277077)) (node (lf 117653784674311) (lf 15972810840) (lf 117653784674311) (lf 117653784674311))) (node (node (lf 62126769446959) (lf 9150485879449511854132) (lf 62126769446959) (lf 62126769446959)) (node (lf 123710025113761) (lf 1026943867054456922) (lf 123710025113761) (lf 123710025113761)) (node (lf 3211591) (lf 104457765732364) (lf 3211591) (lf 3211591)) (lf 8264952076524132401176))) (node (node (node (lf 2214731789) (lf 774704906270769180) (lf 2214731789) (lf 2214731789)) (node (lf 1153027620231151792) (lf 1080963974583681078) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16108085478) (lf 137999849668634) (lf 16108085478) (lf 16108085478)) (node (lf 131951596797976) (lf 104459510726682) (lf 131951596797976) (lf 131951596797976))) (node (node (lf 10404369013426501156891) (lf 8486466129995403804700) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12175328519692063694914) (lf 8265105220901695832128) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 2056429) (lf 138001460691006) (lf 2056429) (lf 2056429)) (node (lf 5100748807) (lf 96764002959402) (lf 5100748807) (lf 5100748807))) (node (node (lf 125356406571173) (lf 8486466138791496826924) (lf 125356406571173) (lf 125356406571173)) (node (lf 53332287348761) (lf 1026938369496236108) (lf 53332287348761) (lf 53332287348761)) (node (lf 3195173) (lf 855758700152176648) (lf 3195173) (lf 3195173)) (node (lf 16107044954) (lf 891820484265033796) (lf 16107044954) (lf 16107044954))) (node (node (lf 3959873587) (lf 1026919677798596660) (lf 3959873587) (lf 3959873587)) (node (lf 57731139264549) (lf 1117024657037197402) (lf 57731139264549) (lf 57731139264549)) (node (lf 3277139) (lf 1071965570347876364) (lf 3277139) (lf 3277139)) (lf 864774695634288664))) (node (node (node (lf 29139004497941) (lf 819740900128636956) (lf 29139004497941) (lf 29139004497941)) (node (lf 15369576645) (lf 1026930672914726970) (lf 15369576645) (lf 15369576645)) (node (lf 9445818464107209818288) (lf 137999447425056) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 131951865233436) (lf 10738024480) (lf 131951865233436) (lf 131951865233436))) (node (node (lf 12617752724) (lf 1026906484061798428) (lf 12617752724) (lf 12617752724)) (node (lf 7449731143) (lf 1008911878103760960) (lf 7449731143) (lf 7449731143)) (node (lf 17248821441) (lf 138002668650576) (lf 17248821441) (lf 17248821441)) (node (lf 12885639232) (lf 130849266286634) (lf 12885639232) (lf 12885639232))) (node (node (lf 58827831877675) (lf 1080958476085968940) (lf 58827831877675) (lf 58827831877675)) (node (lf 794715) (lf 123153758814284) (lf 794715) (lf 794715)) (node (lf 3178801) (lf 891787497976676360) (lf 3178801) (lf 3178801)) (node (lf 136354877866086) (lf 122052770775128) (lf 136354877866086) (lf 136354877866086))) (node (node (lf 11437512784544503578662) (lf 100062672142390) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 61029808136231) (lf 126452293779558) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424615) (lf 9932718100) (lf 3424615) (lf 3424615)) (lf 7896107267041817853976)))) (node (node (node (node (lf 2483200005) (lf 9150548914451132366872) (lf 2483200005) (lf 2483200005)) (node (lf 12684992669) (lf 900819989488533558) (lf 12684992669) (lf 12684992669)) (node (lf 61030076604459) (lf 137997836943368) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424633) (lf 10066935830) (lf 3424633) (lf 3424633))) (node (node (lf 14362787991) (lf 864776896402423836) (lf 14362787991) (lf 14362787991)) (node (lf 48933703852103) (lf 8456454202) (lf 48933703852103) (lf 48933703852103)) (node (lf 8523817079) (lf 2056234) (lf 8523817079) (lf 8523817079)) (node (lf 11543756844) (lf 792723701350400036) (lf 11543756844) (lf 11543756844))) (node (node (lf 87046200935750735069642768) (lf 864785690750566444) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 6107619411) (lf 963880278534307912) (lf 6107619411) (lf 6107619411)) (node (lf 3178765) (lf 675614713715015688) (lf 3178765) (lf 3178765)) (node (lf 13422805064) (lf 13288161350) (lf 13422805064) (lf 13422805064))) (node (node (lf 1062952877965025444) (lf 864790090541957172) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 15034212566) (lf 1008923971389489238) (lf 15034212566) (lf 15034212566)) (node (lf 3277119) (lf 104457765601292) (lf 3277119) (lf 3277119)) (lf 7379472332187444281368))) (node (node (node (lf 42334217805837) (lf 8855473066865280729112) (lf 42334217805837) (lf 42334217805837)) (node (lf 12886466742) (lf 1116992771199811638) (lf 12886466742) (lf 12886466742)) (node (lf 69826572574799) (lf 137998775828502) (lf 69826572574799) (lf 69826572574799)) (node (lf 94568200896536) (lf 96760244813850) (lf 94568200896536) (lf 94568200896536))) (node (node (lf 720660063086346376) (lf 900805695837372444) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 114912455598217) (lf 8855337980866691924032) (lf 114912455598217) (lf 114912455598217)) (node (lf 1117028512710705334) (lf 1130534360165761072) (lf 1117028512710705334) (lf 1117028512710705334)) (node (lf 12214288438) (lf 11140923430) (lf 12214288438) (lf 12214288438))) (node (node (lf 1351717) (lf 864785694911365164) (lf 1351717) (lf 1351717)) (node (lf 122609976631495) (lf 1026930674659786824) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293463) (lf 87970057289736) (lf 3293463) (lf 3293463)) (node (lf 1035945568885194759) (lf 882809985535868990) (lf 1035945568885194759) (lf 1035945568885194759))) (node (node (lf 11215908654132681342992) (lf 1008905279020564532) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 140752589668512) (lf 123153758814298) (lf 140752589668512) (lf 140752589668512)) (node (lf 3342663) (lf 130849266024460) (lf 3342663) (lf 3342663)) (lf 9150395792063801491480))) (node (node (node (lf 3288473609) (lf 810733699934355484) (lf 3288473609) (lf 3288473609)) (node (lf 4765294659) (lf 963875879145439290) (lf 4765294659) (lf 4765294659)) (node (lf 62129856913457) (lf 138001997414426) (lf 62129856913457) (lf 62129856913457)) (node (lf 98966515908636) (lf 108856617779226) (lf 98966515908636) (lf 98966515908636))) (node (node (lf 18143888236557) (lf 1008892084881145884) (lf 18143888236557) (lf 18143888236557)) (node (lf 5167996997) (lf 8855401031261475225664) (lf 5167996997) (lf 5167996997)) (node (lf 1941693) (lf 138001863344196) (lf 1941693) (lf 1941693)) (node (lf 737338) (lf 720938) (lf 737338) (lf 737338))) (node (node (lf 10847144912193109417990) (lf 94565114265644) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 66526963769417) (lf 117656200593484) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211559) (lf 1071931485487185928) (lf 3211559) (lf 3211559)) (node (lf 126458870415456) (lf 1071965570347909190) (lf 126458870415456) (lf 126458870415456))) (node (node (lf 1482805) (lf 8412724202890844700724) (lf 1482805) (lf 1482805)) (node (lf 1603336999258325028) (lf 8855473106447699329120) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3178845) (lf 82473304375316) (lf 3178845) (lf 3178845)) (lf 83568923983896))) (node (node (node (lf 12147957909) (lf 8855256896282189807644) (lf 12147957909) (lf 12147957909)) (node (lf 56630687899719) (lf 117653516156986) (lf 56630687899719) (lf 56630687899719)) (node (lf 974899) (lf 1130500274499485732) (lf 974899) (lf 974899)) (node (lf 94561892663303) (lf 855771895097180192) (lf 94561892663303) (lf 94561892663303))) (node (node (lf 4228128799) (lf 1035913684658733084) (lf 4228128799) (lf 4228128799)) (node (lf 62127843434573) (lf 1035933474525855808) (lf 62127843434573) (lf 62127843434573)) (node (lf 3227907) (lf 138003608223832) (lf 3227907) (lf 3227907)) (node (lf 12885770304) (lf 11811766320) (lf 12885770304) (lf 12885770304))) (node (node (lf 10994520702001000833058) (lf 7379517383576880857140) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 794653) (lf 125352782102604) (lf 794653) (lf 794653)) (node (lf 3375413) (lf 891787499989942280) (lf 3375413) (lf 3375413)) (lf 16643981418)) (node (node (lf 105015642742935) (lf 7379562420672666271798) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108016365720846534) (lf 1117024657037197418) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3441003) (lf 855765298966937620) (lf 3441003) (lf 3441003)) (lf 9150485864056349065240))))) (node (node (node (node (node (lf 548869) (lf 1026904284635693080) (lf 548869) (lf 548869)) (node (lf 1107989974220062870) (lf 864791191127326774) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9076870067985174806694) (lf 137997836304392) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408241) (lf 720658409657204758) (lf 3408241) (lf 3408241))) (node (node (lf 30238650343447) (lf 85767007715356) (lf 30238650343447) (lf 30238650343447)) (node (lf 98531217821735768226848774) (lf 7114162234) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2023651) (lf 1130500274633703462) (lf 2023651) (lf 2023651)) (node (lf 117659287601196) (lf 891800692116209696) (lf 117659287601196) (lf 117659287601196))) (node (node (lf 4228112407) (lf 810742494819418156) (lf 4228112407) (lf 4228112407)) (node (lf 101553310987325458780586000) (lf 109957203198024) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3326211) (lf 675614712372756488) (lf 3326211) (lf 3326211)) (node (lf 12885934144) (lf 8781541988576371720240) (lf 12885934144) (lf 12885934144))) (node (node (lf 26941055131685) (lf 864790088797077556) (lf 26941055131685) (lf 26941055131685)) (node (lf 69825498701915) (lf 1117024657037197388) (lf 69825498701915) (lf 69825498701915)) (node (lf 3359031) (lf 936823496263729160) (lf 3359031) (lf 3359031)) (lf 6346382606463792283672))) (node (node (node (lf 319495) (lf 83569997987864) (lf 319495) (lf 319495)) (node (lf 35738356244511) (lf 100062672289846) (lf 35738356244511) (lf 35738356244511)) (node (lf 16175177957) (lf 137999849668620) (lf 16175177957) (lf 16175177957)) (node (lf 3219847) (lf 855766399552307222) (lf 3219847) (lf 3219847))) (node (node (lf 18143619768329) (lf 9150449837458353291292) (lf 18143619768329) (lf 18143619768329)) (node (lf 57729259986953) (lf 126452293746746) (lf 57729259986953) (lf 57729259986953)) (node (lf 8523800663) (lf 16845045802) (lf 8523800663) (lf 8523800663)) (node (lf 98961147199495) (lf 855774094120435748) (lf 98961147199495) (lf 98961147199495))) (node (node (lf 123705863938201) (lf 1035922479140782124) (lf 123705863938201) (lf 123705863938201)) (node (lf 14161584277) (lf 1026930672914874440) (lf 14161584277) (lf 14161584277)) (node (lf 3211535) (lf 675614716802023432) (lf 3211535) (lf 3211535)) (node (lf 15301640268) (lf 720970) (lf 15301640268) (lf 15301640268))) (node (node (lf 3154468903) (lf 864790092957876276) (lf 3154468903) (lf 3154468903)) (node (lf 6510338081) (lf 8855464093750886432854) (lf 6510338081) (lf 6510338081)) (node (lf 3440961) (lf 855771894291628044) (lf 3440961) (lf 3440961)) (lf 774702707247513624))) (node (node (node (lf 139271) (lf 774704901707366428) (lf 139271) (lf 139271)) (node (lf 35738356162593) (lf 8855446061760190873654) (lf 35738356162593) (lf 35738356162593)) (node (lf 69826438291535) (lf 1130507970141470742) (lf 69826438291535) (lf 69826438291535)) (node (lf 10201169944) (lf 12751192090) (lf 10201169944) (lf 10201169944))) (node (node (lf 50029859676187) (lf 1035913683047907356) (lf 50029859676187) (lf 50029859676187)) (node (lf 58829174317131) (lf 1008911876090331200) (lf 58829174317131) (lf 58829174317131)) (node (lf 206716307046488) (lf 16846143582) (lf 206716307046488) (lf 206716307046488)) (node (lf 126456051843126) (lf 8781541983078813581350) (lf 126456051843126) (lf 126456051843126))) (node (node (lf 55528894275589) (lf 94564040409132) (lf 55528894275589) (lf 55528894275589)) (node (lf 999917328870719638) (lf 1080973869248757832) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3244315) (lf 7231871349203642138632) (lf 3244315) (lf 3244315)) (node (lf 123151745499143) (lf 104460584566846) (lf 123151745499143) (lf 123151745499143))) (node (node (lf 132504104607917) (lf 1116991671688069172) (lf 132504104607917) (lf 132504104607917)) (node (lf 7181475939) (lf 126450951569498) (lf 7181475939) (lf 7181475939)) (node (lf 3293515) (lf 720908) (lf 3293515) (lf 3293515)) (lf 819738700165857304))) (node (node (node (lf 1543675923) (lf 9150395794262824747036) (lf 1543675923) (lf 1543675923)) (node (lf 1613893) (lf 105560230330426) (lf 1613893) (lf 1613893)) (node (lf 1657386792259289136) (lf 1130494776672829472) (lf 1657386792259289136) (lf 1657386792259289136)) (node (lf 10469605404) (lf 6980042778) (lf 10469605404) (lf 10469605404))) (node (node (lf 18143888187405) (lf 85770363420700) (lf 18143888187405) (lf 18143888187405)) (node (lf 5436465223) (lf 1080969471202115648) (lf 5436465223) (lf 5436465223)) (node (lf 1720444884563509310) (lf 138001997692998) (lf 1720444884563509310) (lf 1720444884563509310)) (node (lf 868410) (lf 104460584468522) (lf 868410) (lf 868410))) (node (node (lf 11208532105) (lf 1008900882987483180) (lf 11208532105) (lf 11208532105)) (node (lf 12691792317210438467608) (lf 131948912263244) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3162411) (lf 9127526408) (lf 3162411) (lf 3162411)) (node (lf 126459138850916) (lf 8781650087062056714310) (lf 126459138850916) (lf 126459138850916))) (node (node (lf 103366241173668) (lf 864791188308705334) (lf 103366241173668) (lf 103366241173668)) (node (lf 125909249589412) (lf 8855473108646722584676) (lf 125909249589412) (lf 125909249589412)) (node (lf 3375461) (lf 81369766248468) (lf 3375461) (lf 3375461)) (lf 8265006119719660945432)))) (node (node (node (node (lf 548899) (lf 83571340050456) (lf 548899) (lf 548899)) (node (lf 1414164371814629402) (lf 900819986133090358) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 66528037642343) (lf 16845438984) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359091) (lf 855766396733571094) (lf 3359091) (lf 3359091))) (node (node (lf 84023517546408279848181766) (lf 1026906483658801180) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 15436677319) (lf 1035945568885194810) (lf 15436677319) (lf 15436677319)) (node (lf 2056403) (lf 137999849963558) (lf 2056403) (lf 2056403)) (node (lf 123156845821996) (lf 999887085186564128) (lf 123156845821996) (lf 123156845821996))) (node (node (lf 35736342749209) (lf 810742499382820908) (lf 35736342749209) (lf 35736342749209)) (node (lf 132506252353737) (lf 1080973869248512072) (lf 132506252353737) (lf 132506252353737)) (node (lf 3547567) (lf 5534689829625983565832) (lf 3547567) (lf 3547567)) (node (lf 13422510152) (lf 12751290430) (lf 13422510152) (lf 13422510152))) (node (node (lf 1351106279510458404) (lf 1026919677798334516) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 69825364418639) (lf 1026938369496268886) (lf 69825364418639) (lf 69825364418639)) (node (lf 3359035) (lf 855765297221763084) (lf 3359035) (lf 3359035)) (lf 7895909108658213191704))) (node (node (node (lf 79791760533807327459983364) (lf 8412724187497681911832) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 69823350956063) (lf 963870382929657910) (lf 69823350956063) (lf 69823350956063)) (node (lf 1957999) (lf 138001460477964) (lf 1957999) (lf 1957999)) (node (lf 3408255) (lf 87966836064282) (lf 3408255) (lf 3408255))) (node (node (lf 48930482233365) (lf 900805693421453340) (lf 48930482233365) (lf 48930482233365)) (node (lf 48933703852041) (lf 136347898544186) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986667575) (lf 16845766704) (lf 7986667575) (lf 7986667575)) (node (lf 125356405981236) (lf 1071947978161602598) (lf 125356405981236) (lf 125356405981236))) (node (node (lf 123156108116120) (lf 7379562415175108132908) (lf 123156108116120) (lf 123156108116120)) (node (lf 1605780) (lf 8412724213885960978504) (lf 1605780) (lf 1605780)) (node (lf 3326223) (lf 9127018504) (lf 3326223) (lf 3326223)) (node (lf 16107044940) (lf 13959495760) (lf 16107044940) (lf 16107044940))) (node (node (lf 7449468967) (lf 8265042163909842763828) (lf 7449468967) (lf 7449468967)) (node (lf 6510288929) (lf 1035945570495938646) (lf 6510288929) (lf 6510288929)) (node (lf 3195205) (lf 90166933094412) (lf 3195205) (lf 3195205)) (lf 810731500911099928))) (node (node (node (lf 647215) (lf 774704903854850076) (lf 647215) (lf 647215)) (node (lf 106115691323553) (lf 1035927976967716918) (lf 106115691323553) (lf 106115691323553)) (node (lf 16108085478) (lf 1130525562327777302) (lf 16108085478) (lf 16108085478)) (node (lf 125354526933016) (lf 851994) (lf 125354526933016) (lf 125354526933016))) (node (node (lf 50031738707987) (lf 85770363306012) (lf 50031738707987) (lf 50031738707987)) (node (lf 12175256455500821782594) (lf 1080969471202000960) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 2040054) (lf 1130512370872401982) (lf 2040054) (lf 2040054)) (node (lf 12214845494) (lf 8781650069469870669862) (lf 12214845494) (lf 12214845494))) (node (node (lf 15369347237) (lf 94566456328236) (lf 15369347237) (lf 15369347237)) (node (lf 9076798001593970114710) (lf 1117002667207360584) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3244321) (lf 8191102041038283653128) (lf 3244321) (lf 3244321)) (node (lf 7114276871) (lf 999903577189843006) (lf 7114276871) (lf 7114276871))) (node (node (lf 3691421747) (lf 8412679166894570913844) (lf 3691421747) (lf 3691421747)) (node (lf 15504023779) (lf 131948912394330) (lf 15504023779) (lf 15504023779)) (node (lf 3244369) (lf 104459510726668) (lf 3244369) (lf 3244369)) (lf 8855256894083166552088))) (node (node (node (lf 1220629) (lf 7379517370382741323804) (lf 1220629) (lf 1220629)) (node (lf 55530236715013) (lf 963880277192015930) (lf 55530236715013) (lf 55530236715013)) (node (lf 1153054011731837136) (lf 1130507970812559392) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 125354795368476) (lf 792721500313878560) (lf 125354795368476) (lf 125354795368476))) (node (node (lf 10738704532) (lf 8855446047466539712540) (lf 10738704532) (lf 10738704532)) (node (lf 6375989323) (lf 1008911876761583680) (lf 6375989323) (lf 6375989323)) (node (lf 17249018049) (lf 138003608223818) (lf 17249018049) (lf 17249018049)) (node (lf 109964048269376) (lf 108858631045162) (lf 109964048269376) (lf 109964048269376))) (node (node (lf 11141415048) (lf 8855473077860397006892) (lf 11141415048) (lf 11141415048)) (node (lf 6107586587) (lf 123152416637004) (lf 6107586587) (lf 6107586587)) (node (lf 3309867) (lf 8781505937789120135176) (lf 3309867) (lf 3309867)) (node (lf 15301853284) (lf 130849266532426) (lf 15301853284) (lf 15301853284))) (node (node (lf 103366241058964) (lf 100061598400566) (lf 103366241058964) (lf 103366241058964)) (node (lf 61029942616135) (lf 1080989263351119972) (lf 61029942616135) (lf 61029942616135)) (node (lf 3539301) (lf 9932455956) (lf 3539301) (lf 3539301)) (lf 9150449835259330035736)))) (node (node (node (node (lf 1409392645) (lf 8486466127796380549144) (lf 1409392645) (lf 1409392645)) (node (lf 12953559197) (lf 900819988146356278) (lf 12953559197) (lf 12953559197)) (node (lf 62129454227529) (lf 1130517864806744072) (lf 62129454227529) (lf 62129454227529)) (node (lf 3252619) (lf 96767089967126) (lf 3252619) (lf 3252619))) (node (node (lf 14362542231) (lf 7379562406379015110684) (lf 14362542231) (lf 14362542231)) (node (lf 44535120453701) (lf 126450683035706) (lf 44535120453701) (lf 44535120453701)) (node (lf 1728691) (lf 137999850209318) (lf 1728691) (lf 1728691)) (node (lf 131952938975276) (lf 90166933143588) (lf 131952938975276) (lf 131952938975276))) (node (node (lf 35736342700049) (lf 819749696221659180) (lf 35736342700049) (lf 35736342700049)) (node (lf 16107962577) (lf 8265105225299742343240) (lf 16107962577) (lf 16107962577)) (node (lf 3227913) (lf 666607516607741960) (lf 3227913) (lf 3227913)) (node (lf 13422641224) (lf 130854635290686) (lf 13422641224) (lf 13422641224))) (node (node (lf 129754184655012) (lf 7379562419573154644020) (lf 129754184655012) (lf 129754184655012)) (node (lf 15034212566) (lf 117656200626262) (lf 15034212566) (lf 15034212566)) (node (lf 3522875) (lf 2818785292) (lf 3522875) (lf 3522875)) (lf 9150287705672744402968))) (node (node (node (lf 13423018121) (lf 1008889887871205400) (lf 13423018121) (lf 13423018121)) (node (lf 96111964126363120197550110) (lf 1035927976699183158) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 62129856929839) (lf 138003608223756) (lf 62129856929839) (lf 62129856929839)) (node (lf 622599) (lf 855775192826560538) (lf 622599) (lf 622599))) (node (node (lf 84122774184073) (lf 900805694495195164) (lf 84122774184073) (lf 84122774184073)) (node (lf 114912455614661) (lf 8265042170506912530496) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577781975) (lf 1130517867491098672) (lf 16577781975) (lf 16577781975)) (node (lf 136351522422836) (lf 108862791794726) (lf 136351522422836) (lf 136351522422836))) (node (node (lf 2617548835) (lf 8412580083304722071596) (lf 2617548835) (lf 2617548835)) (node (lf 48934106488855) (lf 8486529204579442917448) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162391) (lf 74771756957704) (lf 3162391) (lf 3162391)) (node (lf 14362034262) (lf 14899019870) (lf 14362034262) (lf 14362034262))) (node (node (lf 62126769446957) (lf 900818889976905780) (lf 62126769446957) (lf 62126769446957)) (node (lf 141302345490593) (lf 1035951066443415642) (lf 141302345490593) (lf 141302345490593)) (node (lf 3227975) (lf 108856349114380) (lf 3227975) (lf 3227975)) (lf 8412526029114077249560))) (node (node (node (lf 3288473613) (lf 6715425576528734748700) (lf 3288473613) (lf 3288473613)) (node (lf 1153027620231151776) (lf 1116992771602710582) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1958118) (lf 16844668954) (lf 1958118) (lf 1958118)) (node (lf 136349643374616) (lf 999903577189629978) (lf 136349643374616) (lf 136349643374616))) (node (node (lf 10404369013426501148690) (lf 963856089278496796) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 44535388921925) (lf 8412679173491640680512) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056381) (lf 1130525565012131902) (lf 2056381) (lf 2056381)) (node (lf 622650) (lf 1071953475719790634) (lf 622650) (lf 622650))) (node (node (lf 1368103) (lf 963864886713696300) (lf 1368103) (lf 1368103)) (node (lf 66526426882121) (lf 1035945568885194828) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227941) (lf 891787497708011528) (lf 3227941) (lf 3227941)) (node (lf 16643981402) (lf 891820485338775620) (lf 16643981402) (lf 16643981402))) (node (node (lf 3959840787) (lf 98963160776756) (lf 3959840787) (lf 3959840787)) (node (lf 57731139018789) (lf 131949851967578) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359063) (lf 5906186252) (lf 3359063) (lf 3359063)) (lf 900803493190123544))) (node (node (node (lf 10182728842672787832836) (lf 8264961085922410414108) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 15302459589) (lf 109958276907066) (lf 15302459589) (lf 15302459589)) (node (lf 1153054011731607728) (lf 1130525562998865952) (lf 1153054011731607728) (lf 1153054011731607728)) (node (lf 136349911810076) (lf 10738139168) (lf 136349911810076) (lf 136349911810076))) (node (node (lf 103364831715476) (lf 1026906485403975708) (lf 103364831715476) (lf 103364831715476)) (node (lf 7449862223) (lf 1026926275271098432) (lf 7449862223) (lf 7449862223)) (node (lf 3187075) (lf 1130525566220091472) (lf 3187075) (lf 3187075)) (node (lf 123158187999296) (lf 1071971067906097194) (lf 123158187999296) (lf 123158187999296))) (node (node (lf 32438747488291) (lf 94566456573996) (lf 32438747488291) (lf 32438747488291)) (node (lf 745549) (lf 1035953265466703948) (lf 745549) (lf 745549)) (node (lf 3211569) (lf 7674737322161552801800) (lf 3211569) (lf 3211569)) (node (lf 15436071014) (lf 130849266532440) (lf 15436071014) (lf 15436071014))) (node (node (lf 11437512784544503578646) (lf 1080963973643714614) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 108203214782563847118798918) (lf 9150666050922397696102) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3457383) (lf 114359142055956) (lf 3457383) (lf 3457383)) (lf 900803494398197784)))) (node (node (node (node (lf 4630683653) (lf 963853891597418520) (lf 4630683653) (lf 4630683653)) (node (lf 864795044384964764) (lf 963870381587398710) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 58830516477995) (lf 1130534357481406472) (lf 58830516477995) (lf 58830516477995)) (node (lf 3449251) (lf 10067050518) (lf 3449251) (lf 3449251))) (node (node (lf 1253401) (lf 8265006121918684200988) (lf 1253401) (lf 1253401)) (node (lf 57729796874311) (lf 123153758814266) (lf 57729796874311) (lf 57729796874311)) (node (lf 8121147495) (lf 138001460477994) (lf 8121147495) (lf 8121147495)) (node (lf 100067638165556) (lf 104464611000356) (lf 100067638165556) (lf 100067638165556))) (node (node (lf 87046201075363972919820304) (lf 900814488306401324) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5839151171) (lf 8855401035659521736776) (lf 5839151171) (lf 5839151171)) (node (lf 3195149) (lf 82472499068936) (lf 3195149) (lf 3195149)) (node (lf 14362001484) (lf 13288276038) (lf 14362001484) (lf 14362001484))) (node (node (lf 3288719403) (lf 8265006135112823734324) (lf 3288719403) (lf 3288719403)) (node (lf 1827030) (lf 8855446079352376918102) (lf 1827030) (lf 1827030)) (node (lf 3309887) (lf 4966268940) (lf 3309887) (lf 3309887)) (lf 7895981166252251250712))) (node (node (node (lf 9887652997286160605188) (lf 1116976278525526040) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1573055) (lf 100064014581814) (lf 1573055) (lf 1573055)) (node (lf 69826572574767) (lf 1130491477466808342) (lf 69826572574767) (lf 69826572574767)) (node (lf 810731499300257799) (lf 344090) (lf 810731499300257799) (lf 810731499300257799))) (node (node (lf 84122707067016) (lf 963856087936237596) (lf 84122707067016) (lf 84122707067016)) (node (lf 114362699792580) (lf 9150485886046581620800) (lf 114362699792580) (lf 114362699792580)) (node (lf 2039929) (lf 16845881406) (lf 2039929) (lf 2039929)) (node (lf 105565330604086) (lf 130853024677926) (lf 105565330604086) (lf 105565330604086))) (node (node (lf 55528357404707) (lf 7896107278036934131756) (lf 55528357404707) (lf 55528357404707)) (node (lf 122609976631447) (lf 1035937872572366920) (lf 122609976631447) (lf 122609976631447)) (node (lf 3326231) (lf 720650712136286216) (lf 3326231) (lf 3326231)) (node (lf 126458199326806) (lf 891817184790626366) (lf 126458199326806) (lf 126458199326806))) (node (node (lf 11216124826914795126800) (lf 1026919677798481972) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1153045214564843680) (lf 125351439925338) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3457353) (lf 882802288551657484) (lf 3457353) (lf 3457353)) (lf 810731504266543128))) (node (node (node (lf 5435957257) (lf 7896017197248293535772) (lf 5435957257) (lf 5435957257)) (node (lf 5033730115) (lf 105559156588602) (lf 5033730115) (lf 5033730115)) (node (lf 62129856716849) (lf 16844931098) (lf 62129856716849) (lf 62129856716849)) (node (lf 100066027552796) (lf 1071965570347876378) (lf 100066027552796) (lf 100066027552796))) (node (node (lf 2214830107) (lf 1026906483659063324) (lf 2214830107) (lf 2214830107)) (node (lf 42336231399437) (lf 963875881829974080) (lf 42336231399437) (lf 42336231399437)) (node (lf 140754267504828) (lf 138001997447238) (lf 140754267504828) (lf 140754267504828)) (node (lf 15033172026) (lf 14898937898) (lf 15033172026) (lf 15033172026))) (node (node (lf 88859811120685952352403462) (lf 1080958476085837868) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 53332287234073) (lf 123151745499212) (lf 53332287234073) (lf 53332287234073)) (node (lf 3227943) (lf 7010555456314998652936) (lf 3227943) (lf 3227943)) (node (lf 15033253984) (lf 936857580050448454) (lf 15033253984) (lf 15033253984))) (node (node (lf 169328347856932) (lf 8486529193584326639668) (lf 169328347856932) (lf 169328347856932)) (node (lf 1603338648727093284) (lf 9150621011627589025888) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3211615) (lf 675621313871790100) (lf 3211615) (lf 3211615)) (lf 83571339903000))) (node (node (node (lf 12147990677) (lf 9150404801462079504412) (lf 12147990677) (lf 12147990677)) (node (lf 56630687883331) (lf 6040420410) (lf 56630687883331) (lf 56630687883331)) (node (lf 811059) (lf 16845668388) (lf 811059) (lf 811059)) (node (lf 11543199788) (lf 7674701306558673305632) (lf 11543199788) (lf 11543199788))) (node (node (lf 6375612447) (lf 1080949679992946716) (lf 6375612447) (lf 6375612447)) (node (lf 53331750395977) (lf 8855473088855513284672) (lf 53331750395977) (lf 53331750395977)) (node (lf 3252619) (lf 138004682096728) (lf 3252619) (lf 3252619)) (node (lf 1080969471201902599) (lf 122057602613296) (lf 1080969471201902599) (lf 1080969471201902599))) (node (node (lf 10994736874783114616866) (lf 819754094268170292) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 630813) (lf 1080990361923141708) (lf 630813) (lf 630813)) (node (lf 3391797) (lf 8781541966586139164680) (lf 3391797) (lf 3391797)) (lf 1032298)) (node (node (lf 855784546461073558) (lf 864791189114060854) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1108016365720846502) (lf 136347898544234) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3457387) (lf 891794095046443028) (lf 3457387) (lf 3457387)) (lf 900803496814116888))))) (node (node (node (node (node (lf 548871) (lf 83569997873176) (lf 548871) (lf 548871)) (node (lf 9076653868811560468630) (lf 8855301946572114755638) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 62129454243941) (lf 1130491476527284232) (lf 62129454243941) (lf 62129454243941)) (node (lf 3441009) (lf 720658410730946582) (lf 3441009) (lf 3441009))) (node (node (lf 47832447000599) (lf 963856087936090140) (lf 47832447000599) (lf 47832447000599)) (node (lf 98531217821735768159698950) (lf 131948912148538) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2023635) (lf 16845684774) (lf 2023635) (lf 2023635)) (node (lf 94564040146951) (lf 87967910150176) (lf 94564040146951) (lf 94564040146951))) (node (node (lf 6375596055) (lf 810742496027377708) (lf 6375596055) (lf 6375596055)) (node (lf 101553901283135817486237712) (lf 1008916274136842312) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3350935) (lf 855758700151930888) (lf 3350935) (lf 3350935)) (node (lf 13422395464) (lf 96762929430576) (lf 13422395464) (lf 13422395464))) (node (node (lf 26941055131661) (lf 900818886352912436) (lf 26941055131661) (lf 26941055131661)) (node (lf 69825498701911) (lf 131949851967564) (lf 69825498701911) (lf 69825498701911)) (node (lf 3408183) (lf 74773770731528) (lf 3408183) (lf 3408183)) (lf 6641530511643681980440))) (node (node (node (lf 581639) (lf 1080947480969560088) (lf 581639) (lf 581639)) (node (lf 69823350956091) (lf 100064014467126) (lf 69823350956091) (lf 69823350956091)) (node (lf 16175177901) (lf 16844668940) (lf 16175177901) (lf 16175177901)) (node (lf 3416479) (lf 936831191771381782) (lf 3416479) (lf 3416479))) (node (node (lf 48930482233367) (lf 864776898818342940) (lf 48930482233367) (lf 48930482233367)) (node (lf 48933166948361) (lf 131948912394298) (lf 48933166948361) (lf 48933166948361)) (node (lf 8523800631) (lf 138003608223786) (lf 8523800631) (lf 8523800631)) (node (lf 12080218164) (lf 90165859663908) (lf 12080218164) (lf 12080218164))) (node (node (lf 123708011454621) (lf 94565114003500) (lf 123708011454621) (lf 123708011454621)) (node (lf 1720516) (lf 1080973869248626760) (lf 1720516) (lf 1720516)) (node (lf 3244303) (lf 8191029983444245594120) (lf 3244303) (lf 3244303)) (node (lf 15435874380) (lf 14898937930) (lf 15435874380) (lf 15435874380))) (node (node (lf 4228243499) (lf 900818886621462580) (lf 4228243499) (lf 4228243499)) (node (lf 53332690018385) (lf 1026938371241181270) (lf 53332690018385) (lf 53332690018385)) (node (lf 3473729) (lf 87965896540172) (lf 3473729) (lf 3473729)) (lf 810731499703140376))) (node (node (node (lf 385041) (lf 7379472334386467536924) (lf 385041) (lf 385041)) (node (lf 175926223028272) (lf 1008906380545622070) (lf 175926223028272) (lf 175926223028272)) (node (lf 69826438291503) (lf 137998776221718) (lf 69826438291503) (lf 69826438291503)) (node (lf 83568923705351) (lf 606234) (lf 83568923705351) (lf 83568923705351))) (node (node (lf 50031738724379) (lf 85769021128732) (lf 50031738724379) (lf 50031738724379)) (node (lf 58829979623499) (lf 1026926274868248640) (lf 58829979623499) (lf 58829979623499)) (node (lf 17181909238) (lf 2056296) (lf 17181909238) (lf 17181909238)) (node (lf 12214681654) (lf 91266445033510) (lf 12214681654) (lf 12214681654))) (node (node (lf 10773132750418740527108) (lf 1008900880974053420) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1108007568553951382) (lf 109959619362888) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3277083) (lf 7305658325498614562824) (lf 3277083) (lf 3277083)) (node (lf 15033172058) (lf 1071961172301398078) (lf 15033172058) (lf 15033172058))) (node (node (lf 16174817457) (lf 98964502839348) (lf 16174817457) (lf 16174817457)) (node (lf 6778806339) (lf 1080990361923141722) (lf 6778806339) (lf 6778806339)) (node (lf 3342667) (lf 14898937868) (lf 3342667) (lf 3342667)) (lf 7896026202248525037592))) (node (node (node (lf 1812111379) (lf 810733703289798684) (lf 1812111379) (lf 1812111379)) (node (lf 55530236715075) (lf 1116998268757737530) (lf 55530236715075) (lf 55530236715075)) (node (lf 132507191877809) (lf 137999447048224) (lf 132507191877809) (lf 132507191877809)) (node (lf 117658213859356) (lf 1071978764487606298) (lf 117658213859356) (lf 117658213859356))) (node (node (lf 2214830101) (lf 8412724189696705167388) (lf 2214830101) (lf 2214830101)) (node (lf 6376005711) (lf 105561572720704) (lf 6376005711) (lf 6376005711)) (node (lf 1720444884026638398) (lf 1130534361642156102) (lf 1720444884026638398) (lf 1720444884026638398)) (node (lf 16107044922) (lf 1071961172301299754) (lf 16107044922) (lf 16107044922))) (node (node (lf 11879637129) (lf 1026915280154820652) (lf 11879637129) (lf 11879637129)) (node (lf 6376087635) (lf 8456454220) (lf 6376087635) (lf 6376087635)) (node (lf 3195179) (lf 9127657480) (lf 3195179) (lf 3195179)) (node (lf 15301689444) (lf 1071965570348154950) (lf 15301689444) (lf 15301689444))) (node (node (lf 103366241173652) (lf 900819985864540214) (lf 103366241173652) (lf 103366241173652)) (node (lf 1062975421309026468) (lf 9150621013826612281444) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3391845) (lf 87970862596116) (lf 3391845) (lf 3391845)) (lf 8412580072309605793816)))) (node (node (node (node (lf 9518817198302440767492) (lf 963853889181499416) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1414162721943142426) (lf 7896107283534492270646) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 62129454243913) (lf 1130507969201946632) (lf 62129454243913) (lf 62129454243913)) (node (lf 3391859) (lf 82468338483222) (lf 3391859) (lf 3391859))) (node (node (lf 84023517546408279781031942) (lf 85769020981276) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 126458200129735) (lf 1080981565829988410) (lf 126458200129735) (lf 126458200129735)) (node (lf 2056371) (lf 1130517866820010022) (lf 2056371) (lf 2056371)) (node (lf 125355869110316) (lf 855774093314965540) (lf 125355869110316) (lf 125355869110316))) (node (node (lf 35736342732825) (lf 819749694074175532) (lf 35736342732825) (lf 35736342732825)) (node (lf 131956429430984) (lf 1117002666804346952) (lf 131956429430984) (lf 131956429430984)) (node (lf 3383707) (lf 666607513386516488) (lf 3383707) (lf 3383707)) (node (lf 123158724870216) (lf 12751405118) (lf 123158724870216) (lf 123158724870216))) (node (node (lf 1351106279510458380) (lf 1035926877187293236) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 69825364418591) (lf 1035945568885227606) (lf 69825364418591) (lf 69825364418591)) (node (lf 3391803) (lf 81369766199308) (lf 3391803) (lf 3391803)) (lf 8264843990133075312664))) (node (node (node (lf 9740205138888510980100) (lf 8486511163792654336024) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 69823216705591) (lf 963870384271835190) (lf 69823216705591) (lf 69823216705591)) (node (lf 62129856929895) (lf 138001997414412) (lf 62129856929895) (lf 62129856929895)) (node (lf 3441023) (lf 90162772344858) (lf 3441023) (lf 3441023))) (node (node (lf 48930482233353) (lf 8265042150715703230492) (lf 48930482233353) (lf 48930482233353)) (node (lf 57729796874249) (lf 900825483691229248) (lf 57729796874249) (lf 57729796874249)) (node (lf 16712130791) (lf 1130507971886301232) (lf 16712130791) (lf 16712130791)) (node (lf 126455917625396) (lf 7305703377987562766374) (lf 126455917625396) (lf 126455917625396))) (node (node (lf 1008911880453062808) (lf 864785691555921964) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1761367) (lf 1008916274808094792) (lf 1761367) (lf 1761367)) (node (lf 3195157) (lf 855758700152045576) (lf 3195157) (lf 3195157)) (node (lf 16643981388) (lf 14898937944) (lf 16643981388) (lf 16643981388))) (node (node (lf 7449600047) (lf 8412616116499787612212) (lf 7449600047) (lf 7449600047)) (node (lf 6510223393) (lf 117656200757334) (lf 6510223393) (lf 6510223393)) (node (lf 3342661) (lf 891803990382395404) (lf 3342661) (lf 3342661)) (lf 7896017195049270280216))) (node (node (node (lf 9961593105864873607174) (lf 774704904928591900) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 106115557105825) (lf 1035927978309894198) (lf 106115557105825) (lf 106115557105825)) (node (lf 16108085478) (lf 1130534358420930582) (lf 16108085478) (lf 16108085478)) (node (lf 126454038577176) (lf 891817184522125338) (lf 126454038577176) (lf 126454038577176))) (node (node (lf 10404224882845128286226) (lf 963856088204754972) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12175328513094859710530) (lf 105561572606016) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 2097401) (lf 138001460576318) (lf 2097401) (lf 2097401)) (node (lf 12885426234) (lf 855780690384781354) (lf 12885426234) (lf 12885426234))) (node (node (lf 15369412773) (lf 963864884297777196) (lf 15369412773) (lf 15369412773)) (node (lf 53332287348809) (lf 117653784674380) (lf 53332287348809) (lf 53332287348809)) (node (lf 3277089) (lf 8781397851398063046664) (lf 3277089) (lf 3277089)) (node (lf 868442) (lf 104460584681534) (lf 868442) (lf 868442))) (node (node (lf 3959857203) (lf 8486466143189543338036) (lf 3959857203) (lf 3959857203)) (node (lf 15436906723) (lf 136347495776346) (lf 15436906723) (lf 15436906723)) (node (lf 3342673) (lf 104460584468492) (lf 3342673) (lf 3342673)) (lf 9150404799263056248856))) (node (node (node (lf 29138736029715) (lf 819740899189112860) (lf 29138736029715) (lf 29138736029715)) (node (lf 11953832472922519257092) (lf 109957203165242) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1153054011731837104) (lf 1130512368859136032) (lf 1153054011731837104) (lf 1153054011731837104)) (node (lf 126454307012636) (lf 8781442900588476366880) (lf 126454307012636) (lf 126454307012636))) (node (node (lf 103364831715476) (lf 9150593952646429409308) (lf 103364831715476) (lf 103364831715476)) (node (lf 7449731147) (lf 8855446067257749012544) (lf 7449731147) (lf 7449731147)) (node (lf 17248952545) (lf 16845176906) (lf 17248952545) (lf 17248952545)) (node (lf 12885524544) (lf 1071965570347876394) (lf 12885524544) (lf 12885524544))) (node (node (lf 11812520072) (lf 9150620983040286703660) (lf 11812520072) (lf 11812520072)) (node (lf 6107521051) (lf 1080987063388209228) (lf 6107521051) (lf 6107521051)) (node (lf 3375405) (lf 882780299661443080) (lf 3375405) (lf 3375405)) (node (lf 15435907174) (lf 114356189331536) (lf 15435907174) (lf 15435907174))) (node (node (lf 1499191) (lf 1008906378532044854) (lf 1499191) (lf 1499191)) (node (lf 61029942616103) (lf 1080990361923174502) (lf 61029942616103) (lf 61029942616103)) (node (lf 3359079) (lf 96766955749396) (lf 3359079) (lf 3359079)) (lf 864774699795087384)))) (node (node (node (node (lf 2483134469) (lf 963853890255241240) (lf 2483134469) (lf 2483134469)) (node (lf 12685058221) (lf 8855337975369133785142) (lf 12685058221) (lf 12685058221)) (node (lf 66527500738633) (lf 137997836812296) (lf 66527500738633) (lf 66527500738633)) (node (lf 3375481) (lf 792716004769005590) (lf 3375481) (lf 3375481))) (node (node (lf 117659959230615) (lf 864776895462899740) (lf 117659959230615) (lf 117659959230615)) (node (lf 57729259987013) (lf 7114276922) (lf 57729259987013) (lf 57729259987013)) (node (lf 1126035161941164210) (lf 1130534359494672422) (lf 1126035161941164210) (lf 1126035161941164210)) (node (lf 136350985551916) (lf 1071946878649974820) (lf 136350985551916) (lf 136350985551916))) (node (node (lf 53330676293657) (lf 819749697295401004) (lf 53330676293657) (lf 53330676293657)) (node (lf 131956429430984) (lf 8412679177889687191624) (lf 131956429430984) (lf 131956429430984)) (node (lf 3260681) (lf 666607517547266056) (lf 3260681) (lf 3260681)) (node (lf 131954818023496) (lf 13153943620) (lf 131954818023496) (lf 131954818023496))) (node (node (lf 129754989985965) (lf 864790089602433076) (lf 129754989985965) (lf 129754989985965)) (node (lf 15034212566) (lf 8412724221582542372950) (lf 15034212566) (lf 15034212566)) (node (lf 3211583) (lf 96760244682764) (lf 3211583) (lf 3211583)) (lf 702645113209454616))) (node (node (node (lf 42333143965709) (lf 1026904286380720152) (lf 42333143965709) (lf 42333143965709)) (node (lf 96114251522628260181950494) (lf 100062672404534) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 69826572574823) (lf 16845176844) (lf 69826572574823) (lf 69826572574823)) (node (lf 16643981319) (lf 891803990382395418) (lf 16643981319) (lf 16643981319))) (node (node (lf 88520954929289) (lf 8855337961075482624028) (lf 88520954929289) (lf 88520954929289)) (node (lf 110514274869385) (lf 8412616123096857378880) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781943) (lf 1130525564072607792) (lf 16577781943) (lf 16577781943)) (node (lf 98964502642695) (lf 11140677670) (lf 98964502642695) (lf 98964502642695))) (node (node (lf 2885984291) (lf 8486367059599694495788) (lf 2885984291) (lf 2885984291)) (node (lf 52232641372183) (lf 8855464086054305038408) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227927) (lf 999873890375385096) (lf 3227927) (lf 3227927)) (node (lf 123159664394326) (lf 130856782774366) (lf 123159664394326) (lf 123159664394326))) (node (node (lf 62125695672337) (lf 963869282075770932) (lf 62125695672337) (lf 62125695672337)) (node (lf 141302345375905) (lf 123152416637018) (lf 141302345375905) (lf 141302345375905)) (node (lf 3260743) (lf 4966400012) (lf 3260743) (lf 3260743)) (lf 8486313005409049673752))) (node (node (node (lf 5435957261) (lf 810733698726395932) (lf 5435957261) (lf 5435957261)) (node (lf 9445602264933595480224) (lf 900825483422728250) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1974385) (lf 2056218) (lf 1974385) (lf 1974385)) (node (lf 10201579544) (lf 1071961172301299738) (lf 10201579544) (lf 10201579544))) (node (node (lf 1286173) (lf 8855401011470265925660) (lf 1286173) (lf 1286173)) (node (lf 5436448843) (lf 8486466149786613104704) (lf 5436448843) (lf 5436448843)) (node (lf 2105581) (lf 138001460822078) (lf 2105581) (lf 2105581)) (node (lf 14362001466) (lf 12751192106) (lf 14362001466) (lf 14362001466))) (node (node (lf 10846928735012479320070) (lf 1008900880974168108) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48934106505241) (lf 117654858416204) (lf 48934106505241) (lf 48934106505241)) (node (lf 3260709) (lf 74771757088776) (lf 3260709) (lf 3260709)) (node (lf 1032282) (lf 107759119564868) (lf 1032282) (lf 1032282))) (node (node (lf 12282405043) (lf 1080962874132348980) (lf 12282405043) (lf 12282405043)) (node (lf 1603338648727339076) (lf 136347898544218) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3178841) (lf 6980042764) (lf 3178841) (lf 3178841)) (lf 83567984459800))) (node (node (node (lf 99516339658901) (lf 8412535038512355262492) (lf 99516339658901) (lf 99516339658901)) (node (lf 1630279) (lf 1080973869248479290) (lf 1630279) (lf 1630279)) (node (lf 1153054011597390000) (lf 1130534359092019232) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 10470015004) (lf 122056528871456) (lf 10470015004) (lf 10470015004))) (node (node (lf 2214846491) (lf 1035913683316555804) (lf 2214846491) (lf 2214846491)) (node (lf 1712209) (lf 8855464081656258527296) (lf 1712209) (lf 1712209)) (node (lf 3195139) (lf 138002668781648) (lf 3195139) (lf 3195139)) (node (lf 125357211287616) (lf 6980042794) (lf 125357211287616) (lf 125357211287616))) (node (node (lf 58827831894059) (lf 1080958477025542188) (lf 58827831894059) (lf 58827831894059)) (node (lf 745501) (lf 1080989262411497548) (lf 745501) (lf 745501)) (node (lf 3244337) (lf 891787498916200456) (lf 3244337) (lf 3244337)) (lf 131948912394247)) (node (node (lf 11437512780695877238806) (lf 1116992771199549494) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 108203214782563847118798886) (lf 1080990362862747750) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359083) (lf 122055723565076) (lf 3359083) (lf 3359083)) (lf 8265042148516679974936)))) (node (node (node (node (lf 4630814725) (lf 1008889885857890328) (lf 4630814725) (lf 4630814725)) (node (lf 1564735) (lf 100061598548022) (lf 1564735) (lf 1564735)) (node (lf 1630363545429098570) (lf 16844537868) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3473785) (lf 10067181590) (lf 3473785) (lf 3473785))) (node (node (lf 18143619768341) (lf 8412580074508629049372) (lf 18143619768341) (lf 18143619768341)) (node (lf 44535120453641) (lf 125352782102586) (lf 44535120453641) (lf 44535120453641)) (node (lf 8121147479) (lf 138001997414442) (lf 8121147479) (lf 8121147479)) (node (lf 12080070708) (lf 11006459940) (lf 12080070708) (lf 12080070708))) (node (node (lf 87046201075363972919787536) (lf 94563100737580) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5839151123) (lf 9150548940839411433544) (lf 5839151123) (lf 5839151123)) (node (lf 3244301) (lf 7010438362724686807048) (lf 3244301) (lf 3244301)) (node (lf 6040420359) (lf 13288407110) (lf 6040420359) (lf 6040420359))) (node (node (lf 3288719399) (lf 8412580087702768582708) (lf 3288719399) (lf 3288719399)) (node (lf 1843297) (lf 9150593984532266614870) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 5905793036) (lf 3350935) (lf 3350935)) (lf 774702704831594520))) (node (node (node (lf 9887797112474236461060) (lf 83571340296216) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 12886466742) (lf 8412724203990356328502) (lf 12886466742) (lf 12886466742)) (node (lf 69826438324327) (lf 1130494776001740822) (lf 69826438324327) (lf 69826438324327)) (node (lf 98966247473176) (lf 104457765732378) (lf 98966247473176) (lf 98966247473176))) (node (node (lf 87971199107208) (lf 85767947386908) (lf 87971199107208) (lf 87971199107208)) (node (lf 114362699792520) (lf 900825487046672448) (lf 114362699792520) (lf 114362699792520)) (node (lf 1693419988264484952) (lf 16845946950) (lf 1693419988264484952) (lf 1693419988264484952)) (node (lf 12214435894) (lf 8191210143922015158310) (lf 12214435894) (lf 12214435894))) (node (node (lf 55528894275619) (lf 8412616112101741101100) (lf 55528894275619) (lf 55528894275619)) (node (lf 122609976533143) (lf 8855473093253559795784) (lf 122609976533143) (lf 122609976533143)) (node (lf 3424537) (lf 720650713075810312) (lf 3424537) (lf 3424537)) (node (lf 14362165334) (lf 8191246185913173721150) (lf 14362165334) (lf 14362165334))) (node (node (lf 11216124835161333678096) (lf 1035926877187440692) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 140752589553824) (lf 1080989262411497562) (lf 140752589553824) (lf 140752589553824)) (node (lf 3162443) (lf 96764002959372) (lf 3162443) (lf 3162443)) (lf 819738698957897752))) (node (node (node (lf 3288604689) (lf 810733700873879580) (lf 3288604689) (lf 3288604689)) (node (lf 5570601027) (lf 1008911876090232890) (lf 5570601027) (lf 5570601027)) (node (lf 62129454063665) (lf 138003608223770) (lf 62129454063665) (lf 62129454063665)) (node (lf 10469457948) (lf 114354578604058) (lf 10469457948) (lf 10469457948))) (node (node (lf 15944730714125) (lf 1035913683048022044) (lf 15944730714125) (lf 15944730714125)) (node (lf 5167996941) (lf 1008911876090445888) (lf 5167996941) (lf 5167996941)) (node (lf 69826438225983) (lf 1130517868967493702) (lf 69826438225983) (lf 69826438225983)) (node (lf 15301640250) (lf 852010) (lf 15301640250) (lf 15301640250))) (node (node (lf 15503646887) (lf 94566456442924) (lf 15503646887) (lf 15503646887)) (node (lf 66526963769369) (lf 125351037190220) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260711) (lf 104462731952136) (lf 3260711) (lf 3260711)) (node (lf 131956428636256) (lf 936857581124190278) (lf 131956428636256) (lf 131956428636256))) (node (node (lf 169328347856916) (lf 1026919679543509044) (lf 169328347856916) (lf 169328347856916)) (node (lf 125909316706469) (lf 1035951068054077536) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244383) (lf 9932324884) (lf 3244383) (lf 3244383)) (lf 7379562404179991855128))) (node (node (node (lf 98966516727957) (lf 819740902544556060) (lf 98966516727957) (lf 98966516727957)) (node (lf 56630687948871) (lf 123151745384506) (lf 56630687948871) (lf 56630687948871)) (node (lf 679987) (lf 1130507971080994852) (lf 679987) (lf 679987)) (node (lf 105564659515436) (lf 855771896036704288) (lf 105564659515436) (lf 105564659515436))) (node (node (lf 2080595991) (lf 1116978477548781596) (lf 2080595991) (lf 2080595991)) (node (lf 62127843418185) (lf 105561572851776) (lf 62127843418185) (lf 62127843418185)) (node (lf 3260675) (lf 138003608305758) (lf 3260675) (lf 3260675)) (node (lf 131954281152576) (lf 11812012080) (lf 131954281152576) (lf 131954281152576))) (node (node (lf 10994736881380318609451) (lf 8264961099116549947444) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 1567305452923486236) (lf 1117019159478976588) (lf 1567305452923486236) (lf 1567305452923486236)) (node (lf 3424565) (lf 999873890375778312) (lf 3424565) (lf 3424565)) (lf 136355548954736)) (node (node (lf 1107989974220161190) (lf 864791190053584950) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1071983720075411622) (lf 1117024657439916144) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3244399) (lf 10066542614) (lf 3244399) (lf 3244399)) (lf 963853888912982040))))))
set_option maxRecDepth 524288 in
private def p25282 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x307e02a8c2692b3009429384fd0aba056c4a0c1ef048111260229045199232b40d18c2b0892250420d8c0118a625646494c01804a04e412d817d12e3156c4b7c6250acd25666648c2b195a011422489410836122c241837107fa2f124a0d04518ba3234676810302720bd4810805518611d3615c8034889341140d18187089206dc3a68c5d191a33b4081802504b60bd47ff4777a06615723a6c41b186a1ddc01289590e991dde17790288bff049c12c4449a08a068c4a082ef083611242ff84fd0aba1ddc649896d804a096a3bbc4d309a211bc3bb8bcd04b625661b88c529283061c618450388622f2a022c5031856412c241848b080a332465681a32032011462d8941030e01546794941984a307c610825b00be03dc7ff4045808a32b4664895912820ba417a82f319be3e4c671495980b6015460080b70069250680c8503008a30ac241848b080a32b466484d309a225042398cdb12b2061c6178c1f1866117414f90491f3630024acc96b12e210c44b64941a096068c268848d09063e4c814818712b225c44a084cb068625bc4a9838906aa33ea814cc25183e30d482d825a99e7068c4ac892512d625c42188cf28a0730ac8258cc9195a068c8148c83193e3024179805b184e140c827c2a3194940a60228c2b0906122c2028cc9195a134c2688c551f3640a42379048954b2a942188aa0a0932f1c55180c711f13e6e26a8035016e02d407740459856412c241848b080a332465681a309a613441498045184e320c64f805505e6140c604905108e6328c22e8bc719e62a8a281c011205e00bc0ac8511001a13d42d88282808b0a4c6158483091610146648cad1f3601148278502808b017c02d8055184230047c980449f37336c03180551865140e0d18c5b0a06017c02d8c07180a304c7cd841b1789316e17782f319b9140e82585031916316c66e825b083615745508bc509fa032c82c4503a0ba096c2b0902f0a06304c2dc9048a0bb314c646841b04c22a845e28283019616ec283c04f0a0e14b2817c5590ac213d428185110b7240ba82dc55d020613f482cc527009d415e02785230a4e13d427e85110b6a40be817802ea0ab013c141852720a718542da4cf3847a090412181ef037e15cc27a85230ab2013c0ad8cf2a0a30aec2468326a09f0a4c2468cdb05760c9a66dd04b0906122c20284d309a211cc66d504d8af206f2825c025004e322a66dc1a319b60ba422e8bef178e2a8c0b981bd0ae613d42918559009e096c679c0cb18a5336e6478cdf04b60bcc2b085030b720a0c024c26119d10116662804503460124643825b82720562024c063009201142b085030b7232fc1498283050a096c1988cf30576336a824c2610505411e1308337050d411619f839ca0870bbc659496d92da410c4b94c2b9992326c80c824102be32b461581870d361a4c21f8690a08710fc4bb504180d6315281fc02b0002022281ec51d207718942ba5039a06a013a81bc6150a6d40d629b90338c2a149a2bcc5030af140c68188c5f020e30ea818c0ff02063132817c005050540b63118534a01b008c806502b866e023a814c45b1951409e3008546a04b0ad413a50239f5606ea810c19f004a013c7fd8527048613f411d855d03de055a803d0070ab1407e07f8088a03b188c2ac501b8c4a150a80cc4d509a6065a80bc6230b6140563128524a027093411e50118a92046a807c4d501e219c40b9865ea01b01ac02785230a4a149c27a84f909fa15242a18537023603441c1808aa01714e4300855ea01302240158535200f188c28850058a9614be312852ea007140c2b050018c5a17e631385f89fff158402785030a553ff609c81569ff706ec7fcc04f1fef15cc31185228c130bb4678450b8a1618227fac49b09c63fce7c184be9fe309cc1934f8589363e127f7c4d309a2071c2c5c45508dd1436286858a9f7f3efc2c64fed9fa23f7e7ef86289fd702441014fe9893613927dacfb50b193f9e0e78fe589863f8e0ef8fe18c3215f6313857c8a13186c28485a5048d3f7e287861709853f760eb81e69fb701b40ef4fd989663eda7ebc4e9098d3f5624d84c29fa7143c2d04fcd86463f327e8c4a709c93f3e08b82489f9b01f41944fcb8a1e16841244fc9849207d47e3c5a10b0b18ac2c24fc586463f0e03c83288aff15fc12485090b493f063148fbf8c5615ea7dec1cd03bd3eee01982be9f73021c0fa4fb789da132a308c61109013ed631586169f67049c1df4fb18a1216240fa45d58c5617527d7c61d0afd360e27084610c5218ac3014b7d894e08ac0f94b77842207925bacb7516ee101c2098b7e96ef2e142048b7c96eb2de45bb840d16e935d66ba8d83053a35da7d6c4eb099d35d66bd8d85054235d27d5c5590c4615ca6bdc2ab053635ea7d4c0b900693e9e2db8fa58c0214e27d1c0b702553e862428491068d3e7e27684ce9f3b12bc2664f9b9f263e621a5c5b10c4617221a2c34b090e0d121dbc3b709b93e66609837118313e5e1a38345096a3e5615a828c9f270ecc1cc4f9185720a327c7c2bb00693e36250835f09853e2e10d84dc9f1313041ec8f878c32179e31385e69f0b13042718f838c2e3e0631586289eff127c1ac84c29efb13ac2654f7b8942130a7bcc1b508c93cfe0e9822104153afe7a88f3f07e63afa7bbc2ff06062dc2159c27b0565) (q (ReplayFast.packedGroup 6 0x33f288dc021053e0a048528304a09f442c88890d3223606bc080910b0042013c29386150b6a14dc6508c8b193e4114620839d00d60cbc04580a91949322e1308021073a0cbc8278280987f00846459045187e0e74035832f011602a46485115835e0404010804f0a4e18542da8ca11906447c64f9045222a310288fc02104c20fcc143911d865e0e7288dd10b222232aa88ac39d00d607c41978ff8a2270a8c67e5111820200841cc839f222642842288c9f222e115c8888ca90b6216d415286230c2a1724293830b009e068487051138202443c88a9113222e41146418ca5188202a488cc1f10a31445e64f82eb194144560d081ab1909444e0808021009e149c30a85b52222327c1ce832f02024114641910d188144461ce832f00423284130828707d61152887c39d065e040424584830362114422a8401208a328464190e1188206ac171910d80d607c47fc510b86d63312555c4d109a60bdc22e8473155610fc5535109880a441e1f98aa0a20b060400480cea20710c421b8aa5018e23da880c011008143fe28a8568a1fb016c17590569f5706fc7d58ffca1ef0b8c010826121ed43ee22a83eb05c6017401081a7009e149429386250c2a150c2b385b50aba0b2c87c8ce32142096c64950f9804243de14f8282a1eb016c0288c28860f172418350f387561b72878c45108ce32cc26a84d31862065c0c3867ca1df30c40cb90ed830e42ea875c457037d43a62458483048211540fd8400a1cf1154872c3eb1ffd438e22890a11962119c66f50e19932119c6514cd9989e336403590df84120352162c2c514f943766228c470596431284fc4df213d436e296804ea1b331341b88c46a1af34041b88cf0a1ab313c1778c46a13b42740d381a9199a428466c509d993a327c850909ca1a732841778caaa19b427486650d199aa0dc466750cf99420dc465350cd993a06a466c50cb809e148c3118511005d432601080a50115431e1528cc6a18b106c169509d834e4272860c41b21810b2e0d382090016003406a82cb0301415e152802120ad430e1bb80cea1830dbc54b50bf814a022262dcc5b19ce0bac67850bd8a46013a85dc2450412246a804d0a30342327263fc04f18a6148c3118573201232740c28c7e9fef3fdc02750b9809e09147fbcff7037d42de1768ccea16b42d40d681af191142d664b81ab19b142ce1f9825aa163137c104836b153542be20d8a969fff3ffc0ac50ad88363272855c42d0089183e313860f0901426e84d822104562a6a854c9ff15ce08bc52e50a7841208d2018c02100614296197839f072d428e0d3819d195d42861fc8454a13f106c676509d835e32aa81fc4d109a6115c23783f9193e32c46378ccd034e016c804c245037d1dde1d5830a8a33008428c85e30ac2055c00480032011146601085190a7640fa304c2f50c11056e3bb815aa13728f411389ec8b3718042cd509980d603fc10481f1019e022481b8544a0eb41d45325015801e013c80a84f6a12f178c2b64c6398c6082465545bb8b3e16ea84ac525009d424e64c8209195d312e6018c4aa0ef122c2419076a123145428f408980d60222847c227048d423608381051fd20834845c62d0b1f189c2c750898042016407c8119011240dc2a650878c0215aa842c56d0bc61482841c129077d31ce30d85a48a0f141c2e745018bc61402601cc73187a02bc6014c738152029c6034c4b989631cc0528c16a103119c2284fcb893613022c6cfcb0b19186e30e861a8a5714ac027507f813e077a83cc1cf03bd41d6121907920ea2aa283ec1df20f701b41945079a0f208841178afea0f329441138a049fa7091c7e9858ca0ef11441fe5075845627ca839cfe103b941c6252838709c941be0e781dca0db333c1778cd8a0d70aa4009802ea0d310247c4506783a608bc10646298c5618a47f45065839e0834831c58d0c56185c2604f999f323012830c4d109a63e4c82fc47708a13fbe0358ff88e9b09047f781b1008a1354247848309a2134c101823d04b24174228816f08ee02dc3a6505d8916120c2008454a08306740cf8c829fdf06c4022823d0482057c7f7844ca057008c6538c9f2082041c815505b85da32327f1c1cf1fc531466288c3b01ee30f2828c17d2067013c80a85668acb188c2b24c23a066308c613504b804a3ff40ad83f3193d412630a855ca067062c0c38c78a053153428ac6150a29408620d8c8ca0330bbc6464ff98046013c81a808e9fc707747df820c9f3718ac2c64cfb815233aa679c2a319d5336e7f084c098a303e407f8c5098bb159c81d81bc808b30ac0228c5c984706146114c619fc6130262ec48f0906080c1204449991a0fcc66e4045985611240228c8c98ab189428e4c539ff206f2612cc8b07da3252022ccc9008a11241f78cee89f30fcc1f78ce4889301146158cc90892314c1f78c6088933324224841b008a0dbc27c450f8a1e18a427244f989a6134427c4c1f9f02179227eccdf208a33d227ccbd1086e11bc5e644f584ca0c9a224c045199232b40d18c2b1906315401283f3193e411460f8ca1194e0bbc0818371009e148c292852709ea13e427e85730b821574224815703de08ec12181bf086e10bc5e8444999420bbc00682d3087e1d5a022ccc9195a068c6158045208a11246418ca718aa0bd44acd045194e040c0128959009e) (ReplayFast.packedGroup 6 0x320c15781a70412013c54d8a6f0a460a243118a8b0b920e1c1854c378202031401081ab009e149431285c122120abc67782cd05b230da884c021009e148c3118511005e000c7ff477782020084002800b2212324c64a82af19061ddc0d3804e8eef031401085230a4a188c31285110b92150c016830b0eee034404e839f18ca035c0965109801a040401081ab1ffd43a620d82d705a142ae8628c9ca06b137c6764caf994e137c1c982fd16cd112629186230a22448213ec0c50042122c241827705ca0a7c82e90b5080a09f466a8c891992040c1f9804f17962f1429185270862188c30a85c90b6a0c2c1c38c3284fb09dc82e90b5053e0b940108101009e149c30a85b51866149c30a85b50a4a18942e0848304ee122c20282e5018a09f487c8caf08920fcc8628c82995f34041988cfc84fb098413e8ced19e2137c5e54c3384ee0a041428261089233c2552c48f090607fc04c42c382020314005826101aa082465040c5a21630cc88584d509a242ac55280c5185608f48308258818b2a9485580c50586333465790a1201241b481a4aa5a1562a9488582c3005213542a290e9048207ec62580bf0c8203c40638638a1d306c406290ab154a438c161906d221142ae88c90e9223642aa893c549023d446e8748aa5018a442c1ce82c309aa123c24185450482080c19f809118de338461780f1015e036c31c50e9a23210b4161906d21d14466552910b07320b0c66491192236147c891c23d09aa13447c98258a237442c161839d07322a9488c80c5073e0cbc0148c89199a33446578cd30b9a41147c99041180603dc6678c45193a40d4164806b0272432429a85390c4618042a4856b0236031c0c0511989a21514228905f88ce0efa552c0c505862a9487e8cc905d2417c6158caf034640d282fd10b07320bdc268905f018a2a9487e8cc905d2442684e9034a1fb428465f4aa585ee442c5528cc905d243a48638044a1d342d481a50c78732134482fd013077d40d6062910b073a0cbc16180211fdf33348228c4519a601ac07f80a9190f013c81a808a954b442c16182f30a5b0bdc28fc4d109a6417a179c2f707320e74268905d08aa0efc1449013185a335c66782d9055e1c1a062d10b073a0cbc1618021018a14b428f8aa5199230ac1798caf19a617340d182a301ee02bc02785230a4e188c30a85110b6a00b40028280954b09dc885839d0586120c246845521860fac8308c51069243a465790a319ae43f4667451f8a5a0314161910b0042173c66482f31922147c2da86150a4e013c07b80450b99173e13b905c8b9b33447c98c6c8a5b03148858399073e0e7419782c300420b9414f8aa5069633246158c9d195e06a422e830b0b9a173c30a859f0b6a14b4142804f01962aaa062c27722160e741618021090612340628c870a8a33ac6648c5b218606a4628804f218e3fbc6674c5181ee3144636910783f60902863c261065e008429386150b6a431a861c39d0906123464e8fef848207ec1a44ceb88a2119c6614c87818a442c1cc839f073a0cbc161802105ca0a7c1a58cc9190e333c6509013048206a463881ef03f603dc7f78c46990f0084885839d065e0e641cf829f069633241728261050216c42da86230c2a1724293830505b20b1c643804f01961b92643c1a9184d0d2e172845108aa115c1f5834a818b09dc161910b0042417466482f3154a321c64885b50c2a149c02780f7018a31c42a2cf9320263342062c27720ba33241798aa5190e00848858c910b6a1854293804f018a032c07b85b10c46146c26a8ceb19be004401f82c70a8a223c7c980f099230bcc13b839d065e00846488261089233cc1424c9185e60e74197802105020a1c15183f319212a9613b905d1992441c88c802122160e741978399073e09dc82e8cc9053e441c88482f30906122c20290c31549446613b8448954b0bcc552834b850a0d2c185510985e609dc29386150b6a11241425107853e09dc82e8cc905e6120c245840522160e641cf839d065e008413082810b6216d431186150b92149c1858305058e413c861c0cb009e321e0d68c86a09f115c55484370b9533ee2e58aa9086e2a9a2e5caa51545147e0d181ad19091476008826105b200fc28f851d0c2a18942da85cb22350b0e88582c318670164028805d18663e4c6104ceb84ee122c241905d080a33ac7c98c7118ee319420d910699d733a467c841b0a8932d66348f931969337e6198f9318cd151613b848b0906442464742c3a09e0824080910b004233ec1ce832f207e0b0c66e9045188e33ac03580a9011614dc30a8545019e337c8508cf105d233a47c98c3198e2036c6184cdf988e069c88c8c8c8587413c67d820905860b245424cb1843e13542688cdf19623e4c6378257048a299281fc20904ee0bac1728c5b21e233a267dd04f034e04048858021009e149c30a853721860dbc66e9045188e0e74035832f19f6022a624c399073e114422a8c4920c240fa672c39d065e0084891806b011602a467e4c498362438c850845108ae0c2c1578ce489fb13f4624512580424392891cce7208a313a886c1012219439e01090e6a187413c0d381010042013c29386150b6a1494312820922160dbc1ce832f19e60a042a1800b218544860108005005d431e8638280a23f00841ce832f05020a1c15183eb08aa))) (q (q (ReplayFast.packedGroup 6 0x148c31185730a2203146418c9d221200bc1f580010006112c06a815708ae08840df4393999e106c5e6434b818a00846194305a12632ec54b8a9b08622a62161c277194e3284620826120560cdc29e85bb050109f65ea8bcd087e2f1a005c0c5036209f400582c3060a438c664875708821d3a182c2c304ee0bac674908118b50b0e17282e905c633c48508cdc801709f4161800b0202314480985450a91002e161827d0362031426a800b060a404c11e8241048607bc0fd90e319920d2c3a780f1083630c4334434b98ce3104052806b2112036c613430580160b0c13e81b1018a0084871909d009e149c30a853709fa33841578cab192a3272024c20909be2a6a005c2c304fa031413b800b043e09040f781fb19d63324182806b009233141ce90c3065e06a47fc404984ee120c2468381069a0122182c00b04fa09040fd80c5004231040d48c47009e313461b8524809301ac19b8b91172a110c7fc400b858603140108049219a013c29285270c4a18542e085b519160c140058c910eee33cc1308c4d223d0c1601082c30092433402780c5055e0c12024c1b10042114422a908121c20fac668804919ee069c1529054860b14a430085e10a4a18942e080c51956137c1c98ca104c20de416642c384fa0314161810101fe31448098549188a0e7419f86db199a30b466780c30a390b0e17b827d09a20b0c809824103de07ec1a58c3d21fa332418283bf07310c160108ca7060a06a481c4c3d86960b0c13e824103f607bc80982f7018a13441c08c43077a33248508a6f18dd0d2e161827d048207ec241848d04ee0d2c662834907390d2e1618c9b04ee09f412081fb03de08f480982f7018a120c268848d0702310c1de834d199230fc22881c50e9e05cc34442c384fa031401082c3213a013c29185270c4618542b985c90a6e0d2c61e84fd19c30314624839d055e31ae1978021193e0cfc6208ca500d602a40454c49994e340410490af19d930f68508c4919c50d2e010827d0586427402785250c4a1704062834b18d630f21a5c27d018a428466682af193d0b0e0628021053e0b0c1a590cd009e149431285c11916002e29386150b6a149431285c10a8603140108c91073a0cbc14087770016437a648c0c51a02329c6268cec86970d2c6488cd486970a7c010839d07320cbc1cf834a9923329c87d8cec8587031401082c3219a013c29286250b8231ac645cc9d199231346674c6b818a1b6c3ab84df18c50b0e06282c3185a333c632c2d90e410b0e22a83eb018a008436d8757058608c4027430580420c1463a4c438042326c0d4804f0a4e185429b8c43011202946354c4d84c2431261fca9b15220e1c5454c3d993a33248748cce98670354000802e8eef149c30a85b5191632822a4c10102063352182d0bf18990b0e29386150b6a1494312854321ee43e41618cce84fb123c241827d0482080c2a487771866417482283049867332430482ef18b64114676477785ee431c3bb4549818a15246758cc919821d3c20d8c9a8a9309f480980c509a20bdc86383bd0a9231946498a6f87561d1a2a4d0130a9208f45378c2f9992071c2284a6f98060bdc12081ef202613441de8a6f1989300e8098c6a94df00840d680c507562eec5db843f02b7056c0274549820603dc63a42f3834a3ff213ec27d05e63344062908109fb33246678449a15a1d3a179c27d018a123c241810105e613f41cc8449073e152462d9045040e435484d8a6f203207c451e8441146d29be0148cf919ca33f47c98535180631dc31191268a9309dc62d44fd860a182468082ef19d90c16228846719ea0bb467442f38202031401082f3089242d402785270c2a16d429b8305192230fc179827d020200840628449216a013c29386150b6a14dc1828c910a46188c2a48399073e0e7419783810052123c241910d09fa3e4c5379045040e30f4625909b023d29be6378ce1015e046c06d8c2e860b0e74197802119ca444c61942f3820209f417980c5060a16c41048a97213e2a6a2d8cca7018a3252182c0c5055e32aa179c45108ce323c65181ab0272439a13ec27d060a16c417482e305e633c22d8c305191209f40628021073a0e64179832f073e42d46648fef0916120c13b829f14de0fcc20285b117962f1431184310b920c2a657c5b3186f18942e0430584fa031418282e905c611246784305820209f40628021073a0cbc22490b5009e149429386250c2a150c2b385c10b6a14dc537830519ca30fc822910d21ba4452182c39d065e031422481010042013c29386150b6a29bc29186230b920e641cf8ce1055a0c1466e82d9185d29be010829f1865112688782af84121b6a13ec0c5004209f43bb844919aa32246668103199e0abc85a8cc9009e148c29286230c4a14442e090ab001a44841498c36855f11541f58cd7193a0abc0d291088eef0b9c1718cec889309f40628777216a29bc2248c93192e325626f875688930404010804f0a4a18942e080c508920ab481a8caf04122a6c64a8cfc995f14a430085e1020203146578caaa06b0a4c0808021001a30de872828c8893149431285c1018a112461b82091536332464ad0c5206930de29486010bc204040628cab194e137c1c983a7194929be6718ce709be2a6c1048c9e8eef0404062802120ba114422a845707d61ddc61b8c93192a) (ReplayFast.packedGroup 6 0x301c1d58a908097122c24180c50096315c08080ff0a92333c6448c9d19923114822841b080a333402683f301962a82025c20718b20414025815b1875081e08080ff0a9231140add04520b90316157844918ae113465e848f0906081c062820902b632346238cf1004a04e403581f113f227cc26f843f19da05741ce8561065e178c29d808e82b708242478483040e14941b78a9702b6106c0f88c968a4b082435d44f990d208ac440444d8892315c2478483055e081c062800b181232746418c411956009403581f1089a0e74197808f0a7218042af816918f204d40ab444d994e433c26f8a3c8893315c84082af09a2112482e8455089a0e641ce8289077e042c27c8ccf0b9a335c6168cd305b20aac38344f984121b6c37286d5058e3302226d081091e120c103844d199e43446688c651859113610486bb0db61b9436a90d9058e07c46464449891e120c1038c9d1942320c62081f10d8e1b0416386be855f326c1578c57089a411427c8ccf21a2112466444f9a08a315c27c8503216233b2281c209218113e6104904521ae1b6a226c483091610142268ccf1912333466483f308361dba226c48309161014104844d191a337467883f30dc11136104848309161014226841b154213e4612444d8906122c2028c9719ce340c1f88a9515420b1c54142af9936002c226905d08aa411428182af1809140e05b8503051200d2157c00b1f320abc6074503816e2a92226cc572102326c062905d08aa41141f5844d192633b463a8cf5004a04e417180611ffd113684084d1208a0ef422690d106e2082467490f318e1113684084d1208a0ef436d820919a229bc636439399d2018463843058016301c0308c14818b03140d381a5191103160628c9c859741dc22642c58c0214ca0adc15b189d0b0e6598c99083632ea13bc30d08ed096e85190091931056e20d8c40818b06ac641405da02e1442005c00b18ad012e0848c5e8017002c87a804b00160164601404b801601440258c2c809b3224664848b0906101466683f31789012e06282af00160144616800b00a2016402e8cdf009616c4655404b8096420487a800a8097002c02e8cc28017002c02580450096056c165800b047a090422a8451048607bc22b825b0a7a057c026912304ee0b0c82d8c92858700847d5427799660bb465b425b994632841769123194d012e0ad800b018a1354268827700961824161830504b6082454b8a9b088234047c9825718ee091452e425b82b641b4025c27702b614f402590a104b633341758cce84b7031410490f1058a2a5a025c53d04ee056c025804d0596008401483930a0642dc6448cd5199a0e742e68f93067e0cbc6228c4b00d6432429a85390c461804288855f0056096c00983eb0a6d147606b812a8a07031400584fd89aa134427e8253069513f6247848303fd0e4e13b815b05d6333c81f815a8697426c854427782b609dc869430582b60b2c67c82ef19d10b0e8218cba84ef056c64e8ca105da4444653415b801609dc0228277048211540af827700160c140ad819d0586147c2288457047a090c01091231926040c7fb42c3860a056c0ce8277048207bc11e824300423ff42ac86230ae606fc22b845082b709dc12081ef043e0084654815b214207ec8618c9f054a0b0a0adc30500160b2c13b8ca308aa0fac12081ef0042122c2418c8322461004820815b12b240c213bc0c504ee326c15784fc84ef0b2c1a58305001609dc80483930a5a115485083eb199a415c66b439388aa42841f58c9f20ae32a213bc2cb06960c1406280210a0642d402785230a4a149c31186250c2a14442b985430b82157413b851d072633446668c891992333c12d90c507d6097429bcf9519950e4e06290b504122a5c1c99021192d0e4e165834b018a082406a8001153600847fe825b005607bc1c9809d0126336228ec27705960d2c0108503216a013c29186230a2214746688ccd0a6e122c24183fc872710fc21b8393152d147628180c51956445464a8c4884ef0b2c1a580210a0642d402785270c2a157413b851d041232248598cc88a3b031436d4277993a320c06282cb0a06120c2458277080a0d2c01090b5009e149c30a855d04ee32ac82583f3152a08bc5e5450385960d2c00580210b9e140c851804f0a46188c288851d0a5a33346448139224a14de7ca8ccb20d6335a296c0c5055d1476165834b0042002c28190a3009e149c30a855d0a46188c2b98305018a323c66881391ffa44940f7844b213643aa281cc9d05960d2c18281a10a3a32a41588ca48697040407b85cd0a910c160058cac8597002c17b82cb05d20b8c28f8cf08597002c296804505ee002c26884d30a5a11cc28180c500420c14866834b0202013c29386150a6e0b2c22e8545153231241048c6b07390b2e29690cd0042031417b800b09a2134c23983050696040402785250c4a17042b385430a46188c28882ca8727089c0df434b9992327422e8392859733c46558c6305960d2c54c82ff0599151622e84df17a90c1617b800b09a2134c2968473018a0c1229ec00b0a3d140e17b800b018a122c24184d109a609dc29684730a8a30ac66484050a7a09f464283f30a062f122a2c52d018a002c17b84d109a611cc1828cc908ba1d4a29ec45d04f914b6005852c8a3b008402785270c2a157429286250a86)) (q (ReplayFast.packedGroup 6 0x940ce85d91a12061c2cf817d07d615a484b9037209214840ab81ef032a140469080ff00d6022c295832f04fe0a446b941959a1214740ca8d148bb3176405c86508bb3370c0c38139033a05f484b85211be6370c2ec8195802a00f20c8c19509b606422edc19d18ba05f2299c2f3201614ca2ecc0e11be5174e28a802a8ba305f487f802a8b9f005c09b85cd807a42140be45cb8ace09222e4c5850af5171e27484ce8b8315542b4420581be08122dfc37501a1165e0c0896f0b2d16f604a84b903fd0816033830a83fb07f4244820482b700940ad45b582064032226c1a7089916c60128ffe8b5f128483245ad81fe42322d5c027205d0c2e0d3830a8b530bb4823459f834a30022cec2ad1af500be010802e80570084015402d804200b20abc02502ad0a0e01382828503009c1404287804e0a1a0aec02502b9023e011808e8117008c045408d804602322ccc61d0c21165630e85f28b1318742c4453f8c3a14fa2c1c61d0bd115c6313857089f7185427d45558c2a1552298c6150a61141631185048ae7188c85e456d8c4616fa2b3c5ab0b5115862d585948abf16ac2c1455d8c1617f22acc60b0be9154e30585bc8a9f182c2f545358c5614d22a4c62b0bed151e31585ee8a8b167c2d743218c020c822a1c6010bc1150630085d88a7b18042a744f78c4a13da29cc6250b5914de31285528903184c24045358c1a12021bfc5db06fd0c862e983208a0b1744190400f8a0a003a27fc4ff001d13ee27d800e89ef13dc0074235841204040d3823485e70094179453380d6008c80f4529895e131a293c4af1fad002e0058c168a4b002c60945238016302a28fc00b1835147668a80df1a111406059809289bf13ac268c4b1098d11ce0c38dc2889b08240c0856d0bc6148418580010079112673980d91be502de05b8092880b05f42b3856d0c4a178c2ba8521037600f4121851c86170404104830b019d0e4e2a7854b0c0218942b5854322090d2e81d85668113040401281f101110c2e0c082e3a10e151a164c5e30b390b0e0d580250202429c7fe855d0c2a166213eceb703e2386a025c0490096090212dc387129d012e02680490906123c101823d2026135424580f10096315c12d904520ba101466481c704fa33ec0638901220623f212dcc57047a122c24181c702d20b2c1fe8cc904b60dc413ecbd104fa10dc5e2425b9926329c61a8c8119fe06940c483ef1801012e0248483091e080c80984d5091603c4025904520ba10146648c570836320c6338c27193e036c1f988df058e2312025cc570092404c11e804b18ce106c617404b89aa03c402583710cd21b6c06d8c2702e60704344404b994e012c12d8c34850b167c2e3425b88a2036c0e2900f0cb1081e311854082b73ff40b99022820b01540c580170079013e00785010ac1012e2928ca68093315c65e80490216012c26a848f09061344269804f19360824026816504a6064c66081051f2611dc830815b040e0804164420789a2134c7c984770906122c82283fb1992330c55585ca82b732e41618cbb196a11645534105841232b466283711242061463e404f8096059c026c00b1819012665e84d109aa012412b804d089a31c2026c4d109aa012412b84d3009a081c0278105057211bc18941058096012426884d504ae0134103810504b6316c10481010916120c0b283fb07260c2c26a84d3032e32ec63b8c232175041608084d109aa095c12d84d3193232ac63382ef00be09140b2846f1952116c37e8c7e809f081c02782e305de33e2027c04909a2135412b8207050a082402786d90dc60b1c369404f89aa012c02484d104ae01340b284830992081c14282090202096c0ad804f02be14a408284df1985056e24584d307c6056c185c04f0836413a164c10519910a1626884d308e632646558c671946091422e836f15c9081e025804909a2135412b804d0202096c850828505ee114422a8457040e0c2c104815f02ca0d2c1c982c9009f013c2248c6900aa3082224c05f00a630a2164c2eb059232c21c9c027197d013e02785230c46146c1c98c6918f630a406d8017031200f21c9cc2318a50c2e64c8c67222e327c02f80272171081e26884d504ae081a142c0490a3d01360058c091816112460340498096002c299804b00160134024804b02ce0a12182c28906910a160058c1d0a063022024c04b001614cc025804908aa0fac2288457214242040808305194233a41c98cdd19de069c01382e5053a013c29185270c4618542e485b50616429414243058202012c22a83eb214242040b3800b18120c1460a8c111836069c171802704c20a7482a40498096002c024853382ce303a026c16718250126025804d02ce012227ed03303010136025908102ce002c60482090099012e62b8cbd1982012c1b784fc820b0824082452d946a28e42038a328a530b0c84990748a4b106c6804159804a056226fc45f1a0511366508cb309aa134c8774449841209145328a5d058e2962157c529009d081e26a84d3032e03c41038209055e11241b88c7521da30d2224ca5d124209140c38c20855f31a46148cb701b60dc444442079932309c6338ca701b609141b8889a82b71344269846d19f230e468182d916e9041620d9074818b009484c4049801630747cc8c1900923022026c4d1077a002c7cc8c19182a) (ReplayFast.packedGroup 6 0x30e30d84c2816f0f14211408985de15ca02ec261054a016e141805d005d011e01183370b523e9c0474031867e0a2a00cc185026e176a000ced9006209e4023805b1ac600c475b8001013a00640b480350572030c234405b808e016c0184047806211240238d350586367402b8e5e808f006475b84492026358c0b48fa9016e09f2018c001011200c43008e728063391c00c8eb70062033c11e801900023adc0448031019e0c2c09c809d025604cc06b83b30726386c28081ef1e1a011c6e18467089a060c0e44047834a04e401282090202011c0c085690ad64124813859b02ba034c11b838b088a3daa1c9c06b01520e4a067c1a502720934067430b8032000475b803120260c2a1eac3cf092d0c2e235809d0256035c7868139004a0404023830b00d63c8c1ea8e1b05ce025419f8f2688d7069409c80cf819e3c321c9c30b1e8500c68098030811302241c98d6288d3369c7348e871d0a06242ec43939c8e006475b816907250f567868f231e360b940234393834a370c7398e9f01b6173a161ceb70002027400c81691f523e3c15c82c304fa02dc2e08e3303123672161c09d049a04cc18681c9030617aa044c4490112358a067c2090b2e033a044ceb7034a00640b48fa9011238cc7308d9d002e0624290859f07aa0fc472c82b71cb5022600c8001013a05a475b81a50112035c6e185cf1d3d02de0d280b681133ea40b48089072609f2044c1a5027208240448181048615a47d190490c1109f60d28dcb1d4a3d1400b81890a42167c1ea83f11e760adc79e4089811209f416144499c8e00640008eb70892035c80985cd1d6d112604e80310727093409542f984320792023c1a7041213f2000ced90002011c13cc0511b85081613e8f0c8167094412784dc808f391c00080190166011a064c323064d02ce80980b28187014c6e140b39b86014c739405b9ce60184791404780023adc02d80b3008e34240298d3c808f04e40238209030215a4824804712da0fac73980610bc63e44791405b80b6006475b80011ac6011c05c8169016e372c7528f4500ae005c0c485211e820f547c78f3a816f04e410481810ad2412430482f303de1402059cdcb00a639ea02dceb700b61732018cf0d027200c202dc4490166370a004c1d703c9000676c8eb7003200040048e47016e03dc02d8da7002200ac288901d12820bca05bc05b0ba2145c29e851318aa370c739801101b617da02dc1a5049a11cc28885d080130024723403180b6370a004c0011d6e069409c8009006204042348dcb002200ac2888513203a159429782f3030207bc06180c90a0201d46fc403180323adc0008009034a04e40128031030208246e58011005614442898517203a15cc62a852f0a7a0bcc4b681ef016e37e42808e7b01b600fc08d839f05f23d0418a84671e8e0fbc7a24031834a00942b4896f0a2a412484a802b006225b4008829304f20fac1468dd0818b3f1c12340b780ce17ba044c139058607bc6e1850100b708146f94009834a04e40048e23041206042b48515005600446c84009834a11ac28c81f11e19000675b80190002391c6b18dc30012069406280db1ce500260d2824d00123e8c06b80c4801309340d2805b0b9e002405b405b81ae037c09580b91be50026126823903de14ca000ce471d6e069409c80191b86016c23480890a3a35ac69e8209061600241c980010a3617da28ec1a5018b173c0b48e9e816f05a47044089834a04e406b80db089234f473d8209030215a481b85550112380c05a816900fe39a40ed80170312051a02dc1a5027202cc02d8d6b0412081406281811a2a34842b485f30a01016e78681a5027208240c085692092182402d80b68167069409c80d701be182c6b5851d041206042b4856b206e166c04480cf1a4202cc095460b9e1a069409c8209030215a42b590490b3618247d180cf1be5182613e82f28be7412402d45cd9e1a04e418580671be517060d28e9f1e523c5c1ea801f0a4111ae08080ff1c4511a608080f71cf508d6235846909b9033e121823503de140413e40098412069c1038565019e00240c040cf841204040674521826e05f42e081488033006477d405b83de0bca00cced91c8e182404e8eb70272067c6e1818702fa425c2908055004a016c07b80db0be614ac2e680430032358c78b8f8f1e460bec2ed46099c8e3adc09c819f1b86061c0be90970a4215ac29e8055004a016c07b80db0be6046c29585cd008600641cf82f91e2e358c79182bb062118060578f248bfb40a408d45cf8312173a2e6c01100a217322fbc03f06f2046a2fac1cf041517ce02f80db030e17322f7c0df00e917a60ee857d0b46091a2ecc3f10b3d10162b99010860f15cc1834195858a13fa02dceb7027206740ca805b080a369c0c3801102fa425c290910106fa00f22e8c02b0022370a239c139203a055c0f78238880b065402d8eb702720674202809d1b86061c00885d0880b04e46e1805b033a061c00884048873401c179427f8a6a15ea0caceb704fe39cc2ec8139004a06742398d09030e167c0be85db07d615a44b7909708ae41242908157032a07bc2808d2101fe425421c84531b0111ce04e80350bd23c8c15c84730bd7178c2cf45e988e604e42ed845f1e51178e79483f11e35178612f83d684ff09fc2ecc0551b8509fe75b8e730272)))) (q (q (ReplayFast.packedGroup 6 0x317e25184371b0531766b280a71a39316e04f8d1c98b3316405280ab1bb531666f380a11c01315e1158fd118a3091c627c5670c6531360cf85b08b5716ac0ac4c4b81fe04047e44c4991a20d4447341ad826a06b40ac40d586e20352047c0ff00d6023a0aec1a502b911d615f827488e311c426b8474988f09f42624c458c32179c1eb4c43864612e424b4c41878a0f5a61fc4b9068d30f6135841707ad30ee24d84be98730f341f04c3589720d0a2b5c3c50ad6107a619c42f0792107a303c22b0491160e2c1860697a312bc7db452f8a5e17b239fc73704a90546214815103311cde0e0814b0321095612a86bf0dba220432fc9410cbd1afe1b986da8cb33b7c6e481871dfd132e21f86e484ab1afc12a84f30cb21cdc2658693095e1a4422a82410d3610fc1178f148e6f220439b867102e6090433b822f1dad1cde27984d10e6e031c1ce8e4b1c7a05cc39f83890ef91cde5e88737184b05cc3a7473784823b5a32cc2551102196434b86750e5e00ec39b875484ab196412a866a8e6f031c6cc425584aa1cdc612821509da13440788685072a371c7258edd0412061c788824d1df9309639b825509da13443338735072a309239bc4ed04aa1cdc2654c2985fe118239bc4b10e6a1cdc1c2874284ab1d8c61486bf042a0cbc276862904820e6c12a81231c963c4411782090cae021c7084c29865e1afc1ca82410ec6392c788822f17a2031c33b47638ec61d1c1c387568ec70e0c1c48762984b031c72546bf8d861b04440865d018e19e435f8d988cb319646128c290cd3308c332c66906ea1992618c12904b130be01980be985b3e042714c2b884a1372614c8810e8e1d740b98ed9058e1c8a612c37b182630945ba8c2786f6309a612cc25184f0dcc3344c25842a03cc036807d06e619243558c251f191966344837706e61964440868c984b18642be907898470df41bb872098430c6427a4c1d87b2306e2a78580983305340c84c17842607146034c15839a01cc0ef4881842a2202182c4b506091b0e3618c1386e61b02608c3790c891afe01d86be981f08bc7c24c0d8c3215f48374c01831206146cb4a6f878a0f624fcc2410091220609380f08ec305cc21044ad895a3ee2369c173058e3b8c70781f11d5519ae3b083730ea9108e1e28173058e108a315cd931c5e061c71846298cd627e43148c010482026c44086750c56391428086d28cd7300431489f914de026c11c866b181719d41bb87548cd7134427584e9073204c42288c0d181619a433586770ce619c41c284311ea1302e0638c0a981b38fc7288e531caa38ac72b83a908361d72605c7570de61d1c3a9874f0862044c7414c0194de2f444fc8377180130262858460980f109c0cb4c0582e6083c21085938aba164a600cc010cb9300e60186cd044e1af2601c22117ab08bc3824bd18eae08bc360477780220176175805c8dfb1bf43bb4629813618a42344b9589422e5206fcdfb01be373237ec6fd1bd2037c6d24bc79f6218ba3bbc7771c55196e32d81f4972b07d4261865b8a1a1882314c24100da29bc0408bc70cb61b043148211172a1aaa32dc9f917a22f1c4fc8a6f01020ddc0368bd50cc2084432d8aab180308bc33b4bd5844239141b78f0c978f2f1c4fc8501012601b4537808104aa18a403d8bd106ee196c330822115552f461bb865c8c5314044fc86c10c5219a25e3c50113f22f1c5e886c10e8e19a427986298c521bca5e8c50113f229bc5e88bd50cd613cc277866108a219dc33982211e2a10c43384bd58c52031c5ea84f109e61d7c2288763045e2f2c3ae4bd58dea13bc38284510dfe08bc72b84310df52f4632e86c3018e13cc27786bd08a21b3436482270d8e2f2e2188e56978f024c03d839f13f229bc5e3869d0d56196c06386b9073208bc1c28e54978f01b4537808106e61b045cacaab045e1d5a4fcc9f901252dd610a812301e12aae25081d303be17240fa4aa7824a03c2552c6f306ea1bba54ac4a103a608847e44a6f8126250432f89f99f8a026a2ccc5990c5d256613980c892830ddc36d488189623eda3bbcde101ca366a37ec0d901b63632371c0df1b511b661c286da8c5739146e080df1be118a631586290da7370406d8e708c573914314c2210c4f08ac3754625833a14aa169c2eb04c20a1c65782d28c4706ac08490588c3b128c2714615882e104c59f4613881a10442048b368c2318a430b460d88260f74305cf87098118261e283da8c03118c0dec50b0c3d060613e8f7a81970c8c1a44089802e06f2003c2ef083606a402b82d9007e146c2b2856d059e0b44003800d0112032c0c0403da12200f200ec01d00e917de27b85128be7008c643434b833a06ec1a5817a837b0b640c58041207a06f22f5c1d70432079a2f1c4b30995176e7d785a48bb305cc2188ee68ba308bc7f645cf87860f622e6c14b03c9170603d81e68b3710c42714597864e15ce24883e08ad70f5c2c185fa8aab13a426e453d884a11da299c4c7090a0f8a297c55f03b9148608583ba8a3b13c40e3846e8a330c8c195451184e60cb227ec4ef09b911ce277830d077d11ae0e6822b03e911a61918328889b084426e444983ae07a2222c12704a90e4e25c8091068d0e2e26d833f89b211b2185c4f1038e0962161c619098509f6639824884f301f40f540d3839e083a067c1c104a5) (q (ReplayFast.packedGroup 6 0x39f61bc8b089837306c1ed434787320d1a261c49f0985169e28585a69cf7045c3cf4e73829e0f926e8c4311bc130d66e88c349cd310c466c48e789462c62231c1b508c515a607e88e689f704dc27d856902f539861e683e49cb312dc72c4e5f884a31da72dc42507d1396614484009ca310c42304e4b839a12840f94e478a023e5a261c3c9085e130a71ecf6f1d160eac7b94e3385160ffa527c49b094212745274e3186a226a2717c45107f538ae03e832c8ae70c9c26b85728f5f1ebc3d9835913951ebe1af83510f5d26ee71589ba807b10c401e4e2d870a10fc1638f6a9c570de41b989b89c470d7c1a8835b0fe5386e09980f09c2338441ac8361162938463fb83551021383e7078f4b07623a02707c3a9074e39f2704ce7f1e920eac7a64e03836a091a6fdc81f06ea200a6fcc1cb09363f926f4c43118dd06f60de8c3a9bcf0de45a74d83893610dc2068d829b8f12dc0af83cd07f911fe18c847f1b8d36061638d8098a331442714c098c3e0bfc20c8c089bc318047e54ddb886e10342304dd188223f2c30b8f8106d235d26e6c28b0801371e7ed832a9b8701e42884da986ea251a6d3cb8306fa24026d2c1410826367e24d8fcb18d33e2430c847d18d114be23d852e9b3b36741bc837316c536765db837516d935ee03c832c91d723ac1bd8d7a91d72db41be88ea9b370d441ad8b1a9b330de41b98b5e93a301cc0878cc4937726ec1ba89d096e72dcc1b9837916cd2dce5b9837517752b166cc8ac506ea2b7a6ccc37306f22b0a6cbcb6906ea2eca4e2cfc5162d2196432837d1389364e132860a9b233e1c25f4c35882230d467c4c4d86f223a260ec42518712dc660e81e291972dc4465837911dd2dc61be837b16e1239e02f8c4c875b08ac47383ad074209246278fd091cf08ac7bd8ce10c2e0e947c08fd09187239c1bc837b118522766c68ac506fa22726c6c37906f6225a473cb6906fa239a478cd8d16e60df44784d8d86f20dec46648619b1a26ec1be88609b1b0de41bd885a90c726f41be88628a1314242604d85883e4004637460b8c1631026c0ccf9200235d26bdc37311c135d621f84a309c10b0e0e6860f058534f61c384e099ef135c67b44c384f610441aa8d3d0985151e2a386169a7b187c2ac83f49a6b0f0c24e90689a3b0f2421f8cae9a2b071c1294d0998a23362681c4b11fad34061e68cf1896e33c22d5c1410b563dea4d2c4e90bc526864d089a499df12746774cff82520eea67ec14119f707340ee4cf9879210fc20f43bd82160ef267bc30d077133d617a8c5299e706c40c94cf182be100264ec1c31939268621f89a0998b08ac6624cef88121302676c30d19b9172e2e586328b57073483943458b560d12675c0c7116133a625f8c3b093e12845174ce7821e3382061c49b01852e6e1ad835517353396110818099c7044c670c22b030107860e681e099bf13ac26e4cdd89de0ee266cc4a70456138a66bc15f07fd31e61e4849d18f133567df85f499a7089c7e58fb50be9334683c8fe11f95333e2068cbb194f329c3174ccd9f82138a665c419097d33162bf8fbc9987104c2314c35893630d42fd4cc1879a2d0265fc1c1193932ee251843709c12d0625783fa967f10c421f8b3e93c310c421f89e08b3b2d042ce4cb78bb6092a65ac3891e210ef627783bc9967026c05f4cb18c22130a657c27b07e92a3e1138a8e968b07040cd4b3d967a2d12656cf81194932ae2188ff49953157c0ef4c7b98f63dea2aec55d0c62138a653c61b1f95329621b861c9947089c7f14ca1829a0fa245cc8b9082622da64fc49b1f1132760a6819a817700cc05d4c8b8862303a622d08b09c5174625385d08c47102462242a989460aa2083c0250c45011e08380468bdf019c2f742a7804a322a14cc299054d035608180d48c2b102430a427789de09da2d4c0270b51170610885c0993708ac7e84151842e054203bc0770bd5324626b83b8986b186c26045ab986a1402006c00d0b55057609c815c81bf037c72946e399221b8c7164c998952127c2528bf897cf1054207841917cd2d0e59e8b43085e2d1a59ec43708622cf25a0c29f1ae9167614f8d850b3a361a59ac407082a104c5a046139672184c59a402b802200aa19dc33b0739055e09a81ab02ad00f624d8ff309c100ae028803d0055325e10d8c8189de3202622c49d078631142604c7998f2130264acfdf09c1324e2ad81588be703e402f85f28c4b05ec84b86249923039406c8d9e991f01b41964c8d836a092a2fec0590bf9174e2e9854c991704e427b45ef802a17ba644c487065106f60de84608bfb02942fe802a8a0f187c26243098a0e0c22643c13502ad31d60b98f3e855310dc1fa429f853e31d2153c2a71ea60ac47aa42a7854e0aa47b1429985320a941518f568b6304e42d84c858282078c60d83dc853f0a8c152829f1edd25b60d2896c990718447e54c81884e137263fccdb1f7931f6025852498f718642be8fbc98eb31d47ae82b11ebd31e629a861698ef0f341f14403859a30dc2ad43ff880612141ff4c75855a3c72638c0a51bb931be24d84e0989b04d46264c6d995e0b32635c2271fd131a62be81dc80b70f0c1eb400d801a000c02d4539884a0f82138c2710a72144a042c08501064052633c42909b917a60e685e884ff09fc0ee4c659fae0c52631c4510805) (ReplayFast.packedGroup 6 0x1fee2148ca0810b008c042477781ee312a0adc17702b51c4e65b90788b9b085c2e6470f80660c4a351c42507c509f613e84c08d43073c0398fe48caf21e41be8a248c9f39fc7f7463f88aa11b2308c611187509e6212800d0432053c1f1849304f10a6614c8d6f1aee361a1c5c1cf044e15fa006c425001a086c64e4325879a0c4625b815f1b99071610a812706150036212800d038a31dc09d831109de11bc2168d11006a2204192838b00da03ac1dd83810d42193c31f81e30af63e0463786568c7f18fc1b086a28d431e0c35a86970dd21c047f5877a8c9f2f74369438b806a0fac234828b1f7e35947988dc51e4a3c740288776864b013427e4311884a00347538311160107160e2800d084a13bc2c541c5801a10940e2831189b23fb20e2c4251602115428e400d884a071c1928c77079a05a40b1838b09b200340e28dcd090e0ca407583bf08ce31c20e2c4d908d23dac075905e801b07146e68487065201e4188828b0b3a0034325ce110e31071622b8fc508d23dac0758467073208f40e2866b0997132c1ad835f0c85132e32583610e1d07167878f2f021207121c5c425064a31dc0b4804d038e13f45804325884a071c1c584ef1a220c9403687fb01d60eec1c084cb0c9e1e0c32bc65706c21c6a327c64f0ee61cbc3aa8d810ef5193e350864f087e35d4653862d082215f436890790d45193e38983610c9d1a8632883610e29132e26587830d2e1ba438086b50ef61a8409d8fea8997132c36946a18d2e1cbc3aa877b058e3752265c49b17ba3f5430b8f8109ca1a8411384cb0dc11a8624d86a113423f923fdc4fd01e21a768098048864b10940e383250652121c248849507c6058c4d1438b838e2c0422a831107150c9621283250b2d12ee248832686831cbc19fc3750ea90c967788169009a109419f84fd09de34440b1813b038e08ec0d883df1e563fcc19280eb051a07641dd8497070212ec1a0869d1fd21fec380469d84761a74369c73106ea1d5a34ec6d318ae19e435d86c71fd61a72369c9390dde1bec35e86f30da61b3a7f9cf2b067e34442348fbf9f321d0438c83570ca93e66322870b86b20d8438546458c8a0dd43244f2b9de205a40b1828d00190cfe0e384251e56386c22a8311067d3cae778816900f218a405e4ef1884a0f8c24881611f863b6e01a816c81eb085409380f49d730e041dd47bf844e1efa1a4c4b901220d22006cf311e3a3b6c6e28d651e4a3ae417582a507e201440d2800c9d4f13c47f64e99896e1002580c0f300f2386a52aca551601326664c8f989a2301e409280ec999b08640784c5b844e3334837418d82e606323fdc23b1f7e3c2c6af8e71015e0a8c3fd4c5998b234ec62d8d109d27401403a4939925a24dc4998c351271148e3a6852294ff061412346bf8d7e2a441ba8a7e9b5736ac74c81871d2537566ea8ea703123bc2719c4d908dd243e1158227121d3816113820c98e33dac71943ab843e3e12184cef91b82062c74e41c59cea359475c8dc51e4a3b6c7978f2b00c200840d282ed07560b6418440a1814237ac6388d16833707140cd40a1814234940558e048143027c0508d3e8aff15fc0ee446b894e11aa52acaad044229527f7c227049101de03b81d70b7b16f40fe4d77852e35da2f9c06b0be5172667d85c908d53fb618884768cb7126c32d8fd49fd705cc66a4a639f7e298a7f4ca5517fa2e245eb82c704093f8e11389e69e9f08845544ef78a921082711c22102e62942708ce231c21399622a8470992b3bdc7a782091cc92f7624d8c9494c7299c1178a08934708f40ff49a19342073c532843f14c526864d089a289cf139c30e8bc9070a2f727f0c09103f900ae6b2802b1b893f7e24a81fe93d7089c11589ea93ef33644fb84e285670bfc1594fdb844e082a7e7c2210fb93f2678683711c893efe11589f7844e27da7d8c2270416422c2734fab8b1218ba66ad06f044e33527d4cc0d1f953e9e1138ca49f3312745d64f91829a0662653cca718dd3e365d88355169530be0488c2e9f0f0bdc08583be96e305045b84f739b260cb213fc4a104fd3dbe24a83269ed712d41fe4f6386ea2c3a7afc09306911fa650287e9010e2b624d3c9ab06ea269a61ec3c518793d7624d84a114a527561c48de89387275c1ba89c2938327041ba89d49eaf27641ba89c6905313ac2f1480b90520dd4405441f878a107a7aac03502dd3d4e2058bf49ea30c3415f442b89e610ac2264f4d8702326a6cfc1411b3d3d2e250860a9e9308ac1234f458862180461d4f4384ca188a657c42f195d1206253822b1e850d9e0a084a719fa3a7c0e6855f06ce12027a1c431036a31427a0cc4f09c53cf62578f7c877b0e041de4eb786e63ada79dc379143d3c9e22f8c528a5f14bc1ec4f238826329c6f44cb1893632c2283c50707b134562788d14818741c4061862e84ff050413f8319028207340ee85810a9e13d41ed4f1b84ca0cb278bc4b91fd52de61ba8b788a0f153c2834625833a189222ec06308ba3c260d18c52858712841614efd897e3e1c5374c2d985a180a684c22b086234222a1c2af0a860e4277dc37516a109fe0e6827e977728c41158bba9dbb0e2464d4ed9983e29ba75bc3791289096e1c2825a9d3f326c7e08cfa9d0f10c40da8f088abb1574742c3c508413a0e23f860e9d033f3c73fc5db03bd))) (q (q (ReplayFast.packedGroup 6 0x1ac13082eb066e0dc402385a905a616cc2db901b186e3e9406a80d1059a022c0bb8179006e00e4042445b895e13247db84d709b213ac274845107322d041ff862909220d346b48163032e140c6a98d6d1aba116c67945039aa2140c37587050ec7388c34d450393d61d8c6bf8d370a0636224f5c9eb0de135a60b88199039135862578c689a271e0c68984b718d1344e3658d0f019e1c02687c22b1abd033e12a82130382033c26b8196819f084c0674c6982be100424981fe802f069409c801718d133ce34a877902e61b9a02cccf31a1e1d546998d5500b21ba46898d47841235a2689c6e9047a031c44086749a1f34cc6aa8d73095e344a679ccf31a1e1dac20584070e321dfc7a880589a5b1cbc68bc2c70ea901661cc8d3300b21d52687cd331aaa35cc6878d13899213ac2748451073235f402c841b0e9d343e259845502c234366be83ef1a8d33ce3b98775099a3eb4258875b07361cf41c38d7899b735546b98d7d08361dec660876e8ed31da4293876a8aab109c2aa4ca99882182c2f6847b195132be20b849f15233644620488b91162a441bd888891170ddc1b9888a8b0710542c14c7d844e3d047f7407183a201c40ef4c5f982e095262ec4a119b633ea23ec47d03b9313e611866684fb128413e4bb19db2166a56dc22119e6091a547c60b109b0994638480382820c2a3c7c80306fa1e3a2fec14d08520f8a236c42508d917be2078cae80073b0c7628eaf000636ba2e9c0111cfd15e60d481a5033a3ac22a8c4db01e10d2619183488a970dd445e439386460e4a298c49b0c15145611781d304150fce08f8e84866b101c62f42a39e160fc47594271816a3e3c0b28093064e121c7ef40138026097416e8271005f014401742359e7e08847e9412184d60f5a08ecc4f0c0d03e656d8a8f176103d605f8ec71eb20fcc7b640bf817e3b041f68ec8817f0fc41f78f5a815719d433b86731b0619ba050cd8f1bca036c6f5408d8ed61a5c0a086b48063014c046800b0062019662e80af014a387201fc375109900c608580e900a6002c0468881017e18e200ac06b0115002e085801501d2014c0468243073e002c090854d0a2a13cc01883bb007e0854108821300fe0954048839c807f13cc1df82590aa208d44408673052609cc7d6802d0cda19d42098d6680631354024910718fa0962005c4f302160eec1df839f013a002c057804d012a0cbc01880530216090c01f807f042234b46b08d6304b203dc032811c8017042c27983bf0776027404a832f0062014c121839f001600fc03f82111e3a096479280651c9203dc08e40658a9a414c2a88293050100fe10a80f0802b014c046810b018200fc00a80ad1a1e028202ccd7906e235ca00ac053011a03a401f839f0486019400a810b018204842a685310bde343c68c4015873e090c029803f002a03a405585d3024100fe08584f3077e042c029808d018203d4074803f0546004412180f91a1e37746ec80af01ee016207cc0f9014a0162151c4691a1e345c19a8d0d014e344c15a878a807f11a4149828b00a602340748243073e15e407b811d0a9631541518d13002200fc16f8dfc8547014c074808d08d2042c06080f50546343c19a42a380a60234234857901ee014c074839f00220a8c046810b0182343c2fe8ddc866b345c68680a7066a1e32687c469012915e6149828b1a1e378c1518de48377061c0ce81ba8aa308d4189402d802200b21a5c1d30419047e09b8185069503960d28c6880cb019407c809f01ca0054749811e837f21cc1ba886e811b13cc0858fe9013a090c1cf8dff01ee047c2a88579077e3fd423480b5011a0aec121831308ae071c70a8e0b033a06fa6ffc10b09e63fa47fa8469016a02740468dfe9feb13cc0858ff3873a0eea046c4f3021603e41dd8243073e047c2a690371fe644740464ff389e60efc0f78ff304b2084c12a4ff385763fb60e383129fd33e3c1df4fbf89661332707c8bb115e0e144564e0989d60efa649ce0f1c111476212851c8047008c01281f698d30a9c649452f812202fa0f6c07b03d90c2e18584790a5d0c2e63484c08247048c10a830a9e5701b42344ef189621332753c14f1d4e079426d84d90a653a9e24484930992135c1f140c386a2030a68ac35f03012f7610882411a290b0618682c08bd701f42f544e1893a10fc27045998b3213922eec39101a2406c2ee458385fe09ac230858307ad2f1e7c2858b1bc125be0af82408b8b10c4305841f05aa11822c5c21f17b9159610880088a3708441d5c14f00110bbe0af816a85a3071c2788e5f0b150b3e460837511b50a162068fca82ff018c1738ffa82f710c41d5825703623782021c4a70b9101061f983ef1e3d001e2538bc71fa1001613082eb004e03fc86d9095050a25bc62a82cd02f6031c02140038836068c17782d9000e061c0028003059e05f484b85c4800f0b640c3841b0346018c17780070082146c2b2856d02fe031c1684e7f8042432a140c2eb04c20a02018c2b50061375624f8fe68447088c1234d81894a2f1c8384d7780fe11a26b7cfc120f1359664d8cbf989e3fba65bc1cf041904661d1846080b3016408c9029005932760e7853498e315f40e7847f0a6917de2fb802e9897074c11081f297bb06c41294a25884a09cc61c404f826a013c0ab49a1842632fa49cc2110615) (ReplayFast.packedGroup 6 0x3ab2023c00b000a011c01c807703861a5c3bd87730eaa1cbc163805902e61ba202ccd5702ce016203bc0470ee607243bf8429029a103c1f482730e31011e2f189a509ae13647c881c880730014680800a800b002c0028039008e05a40b38e5f00ed011e1e680470bfa095203bc45107fd011e11c80cb0d961c0468787828073020c19e800b000a00e422a8077008e336a041c00b0852001401c89a1038608e403b81f10df100e60418429134217f40a68485033213642648038810705a412a81c9084a0f8c2428fd7007308e40b086cb0e021ba43b9822105450016002800b18320cf201bc68306ea1a22002c00b010600dc11a86370d961dec38086290dd202141108d2f1aa6341c6b58d5d1a3e05dc0b9817900aa0bac13080ff00d600141579015058e409c01c80d0846b002c01b8083046a032c03b86f8846b002c01b80cb08aa01dc0f884e9084a11ba03bc45502c201dc68641f188aa1dc43ba86c50ede10c41158d6c819733042938450808f011c03b876e810b35546a38d3280ef0fc40f8403780ee032c11a86290542089c04282dd1d4e0c240b28037040a1ac40b986ab06de38fa01bc13b1946129c113813b02ca3a7c2e48cd51e16370478682a3006d0b7636381731dad021606582350542089c60c80850d123f2478842a18d9a0a8460c869a854308843be81731e7e36cc767859103163ebc7478cfb029e1ae214bc227036a1764780875d070a1d3a11ac0cb0dca08d426b84d909d613a40cb83990dba1bac22886e70cfa1b64743423581961aec26486eb095e08ac0b082a30dc1032e04186cf01061bec35e8c190cfe05cc3778bd51b66024e16f8ee2810709542148213032d01de3bd86cb019e1c0460c869700ee05840b28e5f0efe06d4374822102e63b3a03bcc190d2e033c380877b0d96020c3b983cd07fe100431486e9085a12d40e9822102e61e0c3a08ee11c1a0cdc7d840179d620fc4782400b801601dc14b876b0d96005c3b98161080e1dfc0498c5f01071c0404182a281271dfc11c8c170679020e11086e8802f0a8404982970caa1b2c1f58241019606c40b48167040a033c38086e9044208d47858e191b823acc74e82610106005a065c2970ed60a8412082dd0efe0fac04986cb06c6060c0c886e9027605940a581d3040a033c35a870103ba08842c08f0b1c8a370476b8eb30a9e0dbc06586090b3d0d8e36586970dd209543808221036a3be2150c2970ed60a843b980330e3210543bf824105b90cf612a823885bb1b2c62f87010f0608ac16e816702ca0644184869685bb08ac3bd83ff085a1ba466c862d0b1e17e41a5841f05a70dbc3aa42a1881600cc38c42978b8e021426684af1f5a09c62258270850f11441cc827080ef01dc4d284b30bc613ac2288399011a09c605882710e4a101c396427184e21e043af87791c5a1d4a138c40701ab36643ac40b18eb60dcc3a540778ed601dc3bf84070ee612dc046c15f18c501de00587830ef602c412180d50dd2089c04681d70b9a1a5c0b9807702be1dcc22a843f1dcd01de0eb81fd00ee16f433a8fa3016a1bf2046c6e9011a05940a9816903fa109c0cb84d9043611dc33a8fa304e21bf2046c08d0507070c0c8408d8d2e02340b98e8e81ab090c11e40b18ef61e0c38081c7182e1ba434b8173016202340a982ef0ee6115421f8e9681631c043748c170d2e05cc005876b03ae084449c80091fba042c0b2806d0172195439780d50ee612dc1ff8203085a020474280b10a7e17ea0fdc62b06de36aa06acd1700b33ba41f88eaa801707ec00580590ee61dd43708fd9047a1be41138d6b134a114c06a876e80b307ec005805907da0a0c2058407050e1c643bf8f510cd50a1e7ec89a5047a114c3c086ff0dce089c6b642838ed61db436f8fd9047a1bdc1138d6d134a114a0fdc00b03f601620f8c1611a8234a40f884530482350c62f828184121b3c31386ba83e305846a481f11a9e0fb43b741fb82c2090402386c70ede1df437283f1045e350a023c62902c2115402380d503e20fc43628775045e1b820f8cd410836353a06acd53083635b2023c1611ad634846a480bf03e21b12005c047001612dc120400b801607ec631400b80160354040804700b20a04248834d048226943aa8741066e35fc1b78d36850310040fdc96f008d035600580d481970984175829705ba31b4141400b80160e7425a80ca8017011c02c839d065e0cf41cc839f064e09d423a82931f2607ec6858d3f001608f20fdc3630bae405c1408d6282bb036c08d40d5808e03546958d571a3635641b8828681ab03546b18047050e01640ae82c70542026c25b81fb07fe11447eb877a8543116c143c241096e07ec1ff84511fae1d520aec05904c20bac02383eb05420b4c16685c320a641241438283065e0a5c04d81ef03f605746a242d384c20bac1f5845b01360b4c2b185bb05060a5c69883711ae1116e13082eb07d60cbc22d82868543016413082eb008e0fac150827505260a0c22dc5b920060904169c1ef03f6057469483711a990a8613082eb059a170c8299049050e0a0c19782a1013607bc0fd815d1a9503561f580591a32349c690837105e2098406a82cd0b86414c14383311a4903566938d211a320dc468282d91a461d542578f3d18c9011e0238d12810b0e6426f839c808f358422d403781fe)) (q (ReplayFast.packedGroup 6 0x24e07581270126000a065c0cb01d703ac39183730e4103ae1ba83790e8d032e0858003020204ac06581b1031a03ac55280f58496169430d80f4831b04040958059019603cc03681b1021605dc0c683750dde1c4c36a41778d560dd435340cb820204ac065805902ee054c0d3c21b180d05de08080cb00b2042c0bb806d032200dc0c683750e4a1a9c0a081fa831b1bcc35586db004e1d5a0bbc1010256032c07984db04ee05d613a832c828f1254194411d80c6047a080c1c70196016460b815304aa0bbc0b88035061a3992065c0590196305c093807f04aa071c21284ef04ee11bc22a83cd08d20c4207ac64508d203d41ba8f7f0e3903d67bf87348197109409584ef00b2000c25e800d061a289431f405980b204ac03bc21900fa03ca02cc73f03ae1cfc1088fdd00b201f409640598e7e1cdc2b280590196146c09d8076819709340b185bc80ef049c00180cb01ea3d540af8c2300ed03d62698cf7061a0e041ce84711886032421683c104ca03d41ed85e51f02152463786eb0eae1a6c3be84230e6103d63a4876d0ece1c941638d848197000c05fc0850127104c044c74906ee19b2042c75306ee19ca03bc0030cde1024336405d80061a54209868e80b313cc2268049049a148c01a8165008a09dc1654021823a326a001c021000619aa02bc1c302a5000e01080031f3a0a341488d0307320c8c193827304e1011e26c8e1a8073135c26c81988053052c0e4402180060d0426f8f3d052100160e1846e8007008402b800500b219ac0108003000a015c02c86e903ae173434b8773005200e40a7877b02e20be40b981b10cea011c01d872e807300143b9800300521dac203840b00721dfa02ccea70bc62694275828680af001401081610e7e08e402b86cf0dc21bac04282a280af008439f8005000600a402b870100b21be202bc00502c200840018029048608e402b80590d96088403b86cb048608e400281610c520b4c1024059847205840b6816f1806052c03b81c909d21324258839d08aa03d402c8ebf06e205dc34440578042090c11c800502c2000c01486c5044205b402e814b0d2205cc3b740058042000c01483eb00ae3e7c25780050992057c11f84d709b213ac2748629073235a42288e2f0296058c248834d01121b943be86fb0d260a5c3bc408981121b3c36b86eb0dba1b9c33e83871d0d022611f8c0300ba05cc00b405787d6008400180290dd2015c36580890126173412a8697067a1c04110877b02e601766d9801100a23b8c02e8ee08127122424983fa8113000c014802100ae1b2c37483eb03b602240c1873702960544380823903221dac11081c30efe1dec3978415019602fc0bc8092819734b46e540bf80a2004401785130a6e051c751805d1d49022636586e904aa1a5c380842d0ef61e0c0b985152116336202bc6e903ae057c2e683ff1d3205bc0b68697085a0f040d8813b0ef606340b98ef70add011e1e4818f1b6a15bc1f68ef68043000c010834080733d4438c4021808e00847cf823f00721b3c38286bd045e391201ccf9d1f3e011c11f8021005205840b7816d036204ec01c80570386115402c8077010a1d8c3754085844e08ac35d40779c9e0fc471a4057808e3e7c014816102de06c40b6813b007208fc010845300ae1b9c3c08ca30d6500e635780390ee9011e0108f9f005212cc2f189a5047a31a426b84d909d611446b48399008e01dc02b86e10eea1dbc1138bca80ef1d4c37387810ebe0e141138e5480af101c20780570d721bac3be876d039e0f24217814d180a1a6a02bc4371c82395c72e8da31cc6069c11682eb00a2174a023c7050dfe1be437a86f3086e0e1473340219f3e00847df87050d9e08f435e84cd045e12c41ce86f1196a1bca010cf9f047a0084023869f044e1334258839d0d5232d43554047804200a47df8f9f047a133425784b102c211541ce816f02da06c409d803900b202fc14085e91d7e0dc436040398dc21b1411385e880433e7c11e8fbf0dd6008431486cd04423c347858e191dae370415282eb04c203fc0358051002217dc0ba8e7e804f073c327400b8482033a002c4af1fae318a001c0470072001400580771fb2178c4d284eb073202c460c8017062a08f4001844f010a032c01383ed035e35547758ed11b6a3ba40b2845900ae022474840279daa39046dd8eef1de63bd40d0810100aa009c175829d08be0b64183408599e6005c0f88437010907c637581730ef902160bb80851b46061c7214177984a1b6a042c23d010a1b3c37286eb0dba0e14743408584120dbc7a340179d6e1a32001c44f062a02c405f80590af2000c00b8085004e0fc41758e391b623b347658055030e040c79340859d8a39746e98f651ec2009402a818702060bb4793400380b202fc1f783ed000638da02cc05907de0fb475440778016011c60c80390ef61dcc34b80770dd205cc22a80848197354c0b28308810b1ba43808783047a10fc1138ee680ef002c0238c190d2e1dec37481731aa2002c0238c190d2e1dec374817300721dcc03b81650106113c3bf842f1daa36ec0c58e968107109416840778016011c60c86970ef61ba40b9803900ee115428e407780721dcc3bd844f0efe10bc02cc0591ddd011e01c8005008e3f640e381c10ef61dcc374844f0efe1a5c0b9842f1ab63bbc0b3805987e2) (ReplayFast.packedGroup 6 0x80434f86e91bf21baa00ac0150436085c10984df09b208ec1df810b07720e0405a828113ca26140c08a6685030a041c9c9ed06ee21a2140c02113262ab40c0c1cd09420e4a05ac10b016a0a0411081811ca635942b14281816a0a0416fca3d06ee21fa140c281044e21f451d80c71ca502d605a8a0b141225e424d82de87273cac7f240b59c923c3c015822f018e2b9a029c4f90057189c33088a6802b193c04e84d9030611a41c983b3002a02d47248e751b8a036c01540159c92371426c8393076602741cf832f1c3a005481b854d00a639d2330c22f10d519167c986448cb70ddc415465382560eea327c21b042e35da322c3231f2e0c9a321c10b1d710b7e16f84688c37186c10d88ca8c6f0de41be88ec8c5708841a54627844e088443f461b89b2134230ac1131fdd16062c08fd48c27128451346099ade31aa06cc0d91fdd0a061138cb084e309c41404601844e32da2fdc34b04160054805896c8bef08bc83845e9845e3f422e9c4a1093628ba1a6c3030699014e07b80528a93128c2a444e7822e139a0ddc4a51a79015602a81ba80a304a4060402f89e633fa016c05100590046008802e8b8712f42e1419b884e066a2e4c00320261d3465c445d85d211722e1c49b1931066e109819a82bb2c4c59583871645014e029815c802b03fc00a45bd80f611a2273cfef18e6139a2ddc4271f1516e611085b08b6f021c71345b3810e16ca15fc291057d16ce11781d31b0116c60e984ac8b531804260459f80da03ba188c289096a0c422cbc437094614fa1c9c3930b2711a41918537064d16460878f7f0b0331cc7f7457986260ee22b7c49d0c460994677861918e2185a2b1cbd7018e240a2abc55717ea10fc5fd4557886210dc5f8455197f22ffc2178bfc8a930f2421f83f68a7f30b423045378772391c1dd40e58272039228dccad0bc9144e7e381f28a07074c307447d82820f662f3857d08fa0f62264c2271faa32c431083a50991139e1af8fd48993159c7f744b3844e41c223acb4d16660d44590445b8fea0dd43f8400589d20012229c4311d09113e538811714ad105e110822f157d1046210859304150a861508be7089e105c2088be4889f2f9c5f583d117ce3d4a152c2a5082e3642226c4131f091116110810f04f9108e67d8fc119b110660878c468803086c07743ff8512335a1fdc1d71e2d0fa624d875687b73c4c76f82091c990dbe1b08f3086c7085c0a58008869b0bfc5ae434191b60df45ae431186460d0a0c4c1891b7e36b40c28db886130dcc183c377059d0bb6279821508890bae0d285b08473019411c42e388520f9a16fc06d1fcd0b7602f8c5285a707d41998fd085a31454833817d05c60342165c22f03a6021c1ac865a858b05cc28a42af890e3fc2152c41707b90a8e08781b51cda39bc20d8e6a847f10a40a68c7683e307c411f822b045e1f4a12bc21504ad06261518ed303123a6a151c18b030e3a52150c6130c2a2cd45a4408f82c20a440f7832f011d0a5e271849b09cd0a1e47a837717850a065258af904422a7a138c271140608bc53042718456089c4f8424d849a244448d822f127509364878919044224aa11fc1f11f9e1fba0f8c1f10fa108e673a8d3b0152380211aca6314a908b6500822f14bd006602f8018840b20841ba880483f70b142ab405780ae06620f8c7bf0f81069e113822b13dd05be1158fe282db28741be887081eb26b483c8a7081db129447340cb941a0df443640379b1a2ad2001c0030cd201e401b402982da00a40b740a182be05ba01bc03701d9016602c867e8127054c02b81a6806f04940754003806e000c006405d9ef63ed479f40598cc21bec37986ef0d9e00ee0b9803b1b6e365416380c70dc900366118177199a1992001c03700b2000c23980ea800701640ed8037000612f402e806d00fe00347cc809306ea1b6c6ea873481271b546ea871c80e71c941ba8748801b0c8c193800d04e90176076866880b3076c01b80030202106402c809300e61994371805c80e71544039808d8e0e0dd4386407384e6165a02ec07f0142199202cc0030202103420c841303b600dc02c864d0e221d941ac8739064612d4144808d1ebd016602c807f0aa203c426c80eb0c8a0efc1ac831304e630e4064873c80b31444234870b0c8500de02c81770196042c0018073025600dc03680f304360404209841900ba03d437b85110dd90176036805d0a221a0207ac1b501e904063a983750e5900de06580370127024c1ba80030ea6104c3a4409380061cb42098724806f000c0658073021600dc04983750dde1cb42068727079a17f40e48683036a32342d1836f0afa38ec60081e28127000c37987530e421064206870d0e960f342fe81c90d1206d416f82db04e636f201bc64500e6032c00181010de61d4c20c840d0e1a1d2c1e682730bfa03240e480370e6a06d404941018c8a01cc065800306ea1bbc3968419081a1c1c39383cd0bfa09cc0e48683019206d438e809386b23c1a039c0eb024e024c080805900fe032c001851103e2106432180730cc507c632980730ce5040602c80eb024e01fc6ef8ded1be604041268df10412063636d86d5058e1b92080cd8b1be637b46f78c19030e1a4c34482c70d05024e02c80eb024e01fc06580930ca61d4c396867300e6377c6f98d8b06e20b646fb8f931be9))))) (q (q (q (ReplayFast.packedGroup 6 0x38607f81eb0d82081c0658445045e105c30c858f06961bec11784170c32163c1a5857d03a604e41bb80e103be26aa103cb3b142626bc11786e10b5d06962cc83d31d3d03fe00180d703d603fc0d2820704160a043598139845e074c2508417181e320c30c8617087a163c7c085850a2a419c0fa81f3020601ac09c82d085032c441ba8b2a8417286c50b820b043e25ec6d289130382095c355420b94363e142188a14840f085459d89af19a201b40778127040d06965398a7713ce261c53c8da5123a1bcc0e0821f04ae163207fc0d703d605bc2b584170c32185c2be858f1f02161416982810942074c1a5820b03ea07cc0d280ff00d604e421d8c0f19060bd416889b1157609f4284907f0ad3017c2da42d199060d2c250859b06d626ac6d282d0887712844da8abf18c2200c13e806d1286042c20042819436285c4bd82811b4a3344085891300da1002169c4170c2e16147c0816f14ee279c4c38a7914ae1134250830b1c96320c652827d0a1210ec2b441eb80061bd403b86f103d60b4c117844485a70e4c22282d3116e3f2c30c858f0df20d2a169c63709421834279867303a612847e58c830c32185c1c0858f1f0216141dd83b906960b4c280864506d62c4a339c211065a1b543394637894212fc30886190b1e0d2c1b586951159111645d8377165507ae37a80770de205bc38886f70e2e05bc0f5807b1f96320c30c858f06960dac4568ab3088a1fd20f5c16f03d5183664183a10506383a0f5c329065a125413284a11f96183430c86210276163c35d856703d60d2c13e8637042e037442346f78dee186420b46fb916e1be60638b268def163c1a588bb157e037413e46f580ee032a378c6c113ce128453986f114ed095e279812704ad1bce7e586171f0212842cd8a748de301f433e832d0dab04ec36a46ed89e630c2175c22f03a6126c2058f7b19ca186430b86210ba203f42c785850ace0bd428a81f3211e017c17546e38c5a166a370cceb1649105e2608fcb0942286a140ca1b143219844fd416f82de27ec0b7841714ad05be140822102de286a36ec37d16050ce634a83388adf0f0c2b746db82e63a1213fc3c504fd1b3e4bd891313ce1b3c0a08c0c8db31af445b46d584ca1832367ca190f863dfc5074339915a0dd4454431b86360dac19c46cd91060dec53846cb82e602da363c6c506fa0dec58346c5915e0de445446c191060df453546bd86fa2c3235dc89506fa2aba35cc9b30f560d644d446b3964e0dd458646b184ca11fc16146af86b22c0a355ca1106f228322c6c58d14e11a7e64790788d3738c44d6456b94e62ce459b8ab7142615ac4d742079cfa2cb2068c1d30c5608845ca8777049201ac06e80d1040e0dfa2b5c2210942073c630850904fa01b40da810b080224fa002c42700090b1e163856a8d2b0df41bb8b048d27181423145a7991a169c23146919812332a2f7c3c90bdd1a3e2798fb28d13104c401467f89e214f20f3c06d06320ca20a3c14703cd17fe27982150bfd199603e86648cfb01f40a382f88ce7051c0f5466d99123df2335c42f08c5199617c84950655193e2148f8a8c6f088453f8f3e8327086c0c9461ba0f63ef22f9c42904e632822ebc21b0852337a2e9c42f08c1172e1e1840707ad170603d81470b8116361bc8a6a8ae7074c0e7897e898f09cc2b984c68ac73a341d88f708aaf22540638ab28aa3127c2e94277884e09da122ce071c4a091470b42bd861a0af2210c4c10c3217e42d48185084115062f385f918820b6c619453b86f20df4167451786c20d5440c417d827206940be45138c6e23241bd8b6e80a73e847b5402b80a600ac449440b9ef63e0c66c43a788163a241d38e3c88170ea471e439396120df445840419e72010475d43658aae15421a4c5cb1949048620583c3024100b62898248802b00b400a861a860f08842c6862a83fb0a341a4402d8436309c0fe802d039e3cac00a821b0006318418383e8865f23a41bb8bb485070ddc591428182de29e20fec0150436085c4304181844e1982047c379118900b610d888b002b3cac047818103fa08840e98015005a137c197821b042e0a0443281df0af615f47c085851f36168c79f834b0ac6129c01389f7193611ac84782f50352029c2f94281811e06040fe84d9002a0cbc10d82170306022c00184a1044209f4260810b0c32185c1dd858f1f020e041a58c6b10ce031c4ec42098b1e16242fd81f284030534141408b894208840e98aab03be31842bd857d0b0a3e6c2d18e4b06960924123819f0eee01ac053805f011617ec29d840d209907f604784d9005a137c0c0821b042e3cac0fe820108d20c8c064853704560e040018c8283fb2ab44c88cc51f7a042c2bd83bb1f023d32047c181042e00b410d84df07260b7c0fe8381011e3cac304887d06ee28ea0fec4d90776042c7958027011f25f41bb8854805b0a0400a839f065e084c327809d012203241a48665051a0a4c15b8365047a07f42eb8541000640b428b808f1b4200b469c408f811e38941048e128ccb193c109823d02be3f82330c24918e63f2a32dc78706ee1ec2313c65b0f2d13e61ba88cc8503086c32f420195360ddc44941818426086c05ac0b511360dd444b40b586ee0df45614015802a084c11e80031929005632780150122136426884b9042e084c234806d047a) (q (ReplayFast.packedGroup 6 0x104206ec3eb005206dc70880dd0e7e154400184bf0c42159c30b8f81023e0eb452187cb140a139c4f943ad875a2bb456c85f714c90eb617583ad0c6e248a06ec73f0aa2000c25f83e501ba2944126caff0c42159c30b85850c6e16e206ec0031dfa04ec33e80dc836f16f4333411f987618642fc849b195610c47a28271049a3a140db8efd036a05cc08f46678052192232ec9f30cba245a324cfcd04731cfc314812b006a08e431cc63906ee192218fc37b109d04d60e98503063e04d206ec003113a222c47584c50c32185c2c7858501ba10f232eca050c8b06d484745b9927624ac3d285b912a918de0da82471e923d3a061c271018500a603b80290b8217ec39f461583ee23841ba88c683ef0ddc1be8b62817b000c132843d118612840fb40298c1a00cc03d80bd0c52057c014460d8bf612d404c8003067a0164611812b039219743338639048b021c1224609800601cc61186711e96197206ec3d30c56088467280dd109616c43c245fb896e075c0af8203012a0c7622883fe83ef182c47541ab9f56166a05dc125017504d62c28087095a07dc09a81ab02b2156c27b83cb063a14d2205c431081502ee04d80ba8bbf10fc20545db90f623f442888a318ea22422e8c4f3210516fe1b988c08b6b084c0e086ec8b5f01b463d40a99c3202a46af45ad90a60ddc4af45ab825611ca1f2c3e5149516667e284b48b1b25341bc8964896b12d414483231ebd16064068b5b0b722a222b4cacf04422a2221ec43d0ad10306019807b018115ae52c82c5159515a6437837910e9155e1868cdd08d20e722a6c37d189914de27983131f65148625e80368a2b0df44048ce7170d143e566837d114513962798313210512ee42d837510bd11d61be8377143d10f61bd843c889f0d841ad878e887b0df4510443b95f224d457a82c514c1105e43b837d14450f9657c8be912d22a7c1e9c17300b90e4e1e68dcc87232d541ba8b8e870b2d541be88d2869707042ff434589760f92197c37706fa2d82183c21d09f9023e047832e85a70e0c5ef42d1838e19fa141c30d05223eea140c37916a9023e1bd808e84ef0c8c06484691f2a0d12105cd9b165d082626d8e32840f148412441c3838609da0f5c30d09de0e741dc41a582be12dc0eb89a2818304c4060413984ea032208dc89f06ee2b8207ac79106ee2082077d06f0bb6423a070cb8d06ea2d4a063c37516f5030e57a859b15f1027e0af8e5881172c2c1be88b48103308429a405382760be2021c719006f1a540708043006e014c04088b111061b140e9822f094213c404583811906139400384090c5a18bc2c7858903e6419c28a85ad00d625b42ad901b0b7e22a2045c02f0f160b2c2c988aa8103010c22240538086032a01bc04301c205bc06584450102022c3668037018e014c04f81130505027e0e984a1049219840108a95027200b42d184090666139c04f405383a61284457805309ce030c1d48c8309ca001c204862d041218ba063c8b1165a044c0f5408b9faa32c404586190c42163c2b3834b1c1e031c559861516450206065816f01de1b0435d84ef073e12841c980810272042c1dd838109ca0694316408183a60e7c250805302160eec1c08c8309ca315c00384090c5a18bc02f85ad014e163c2c4811b0a2a07cc07a854c80a7074c2508661004231f454a802d08120e042168081066605544598053115507ae370830681df13bc7ea8cb10c320e042c780ef0696081c2ab40ef81de295a0d2c58f01ba0d2a0aec4ef077504e60e984a1049219840108c7d152a0c1c01685a308120bd419985ad018e163c1c885150bbe03d6824896c813f163c2fd408b94ae220c6718a708087010c62f80e0808705bc0f5808b05a2010c04f8ab501862ac47e287df06be17441c28ab2813f074c2508139013e03d47e28fc3063201dc34d815d034a320a0aec15d070a0e2458a40f58c9611a4036807d01ea1fdc3d586090752009a07ac4e7135a2aac0538026813f074c06b8f7b0b02082c5ca86190216027c273857d199a03d209ccb2d09ce030c4e287f8808707ac16881d301c205bc04584a1047613bc68880430fbe0b2c55883231f9a11a4064899500da0b4c29b404389de074c09c820700ee32f42dd8043064611a4064806d0a6e0e0400380210c12029c3d540438d720a043cd87f30282010c1998e9e8503074c165893d02820a0209cc7f905962c5c1918fcd08d203244d7806d02710b46070816f03d6022c52b82d114e2030c5368fc50faa113c68a42d194ae12842778d110faa0b441ac8a6d06463f3423480c9130e01b429b81cd05a7077c1c0850f0af50b462778cb1070203be2908ce0811729e459d8abf01162ccc077835f08ea3f143fe40ef99ca042c08b87fd00f203bc2008219128616ac4da408b94f2074c68887fd05a20d645908fcd08d226d40368aab0116029c0a0857e85a3074c2508b9519ca021c04f8b211fca3f344da42818086029c2bf420b83a63dec2e8840b0b022e5430c862105ea163c2b385151c0a423c0ce8568840f13bc2e886430b0107ae0b780e11436284c4f389fb03d6284427380c30f863f1450741eb847605bc50d89e713f613bc688807712f632f464b86cf064611a40368327027314dc1c0860881ff021c6c040e181c22ca47b180e181fe038409c88b908261af209cc0ff0725) (ReplayFast.packedGroup 6 0xc56a83ad03a6296a038c8990756227a00ec043026a030c07a400f8942130430c857d1f7a317400d86170b0a073401183c50c1604fc00e860f00e20df41bb825f09fe003c190854506aa09ba07ac65b0942000c26086190bce0734630806d08d20cb41328c4101ea14440ca837d048b1ffc1aa87f0832b1e341aa878a818704d41b083590086128400184bd098218642be80c3032a256419c41958be61ae460a88aa8187128400184c10c3215f42f380c3019211a4132806d18823ef443140c38942130430c857d048a182c132832d00da3ef4129404380ee030c02182de803b006c2608619078a182c09f860f00d2097c0ca801c85bf128400184c10c42159c30c857d0bce0b7c23ac7b106ea1eb216fc21b19f63ef409d806d065a0994620820508522b6c13ec7d706ea1f6a0b7c4a10982185c2c281d3044207d4053827c808704d41b083590942000c06184c10c2e161430c857d00860b7c0b7827d015a029c7de81f503a6261a16fc51112b201b47de86a8808704d41b083590942000c26086190afa179c25e82df0086139c0708469019212d403682651f7a31044ef89e1181e2632070c00301c210164db83751391038625081cd075a038216fc35f0942130430c857d0bce0b7c1918469064e01b41328fbd1882276a16fc35f06b2128426086190afa179c3d78b971f7a01b40ba40c3826a000c06187d309420b7c20287eb19161fba202cc97047607c465e42df8fca0d6c1a887df0fc225640648d930fcd030e09a835f06c20d6425080030186101427384c10942185c7c085f3157605bc2cd8abe81870b7c250800308ea139c26083ad0c2e3e0406142df839a0b7a061c0c315ed139e64b84a98476012223ac13506be0d642508003133a297c2b98ad3087b11a420cc06d18c11016569895915690eb62608619078a182c610860e8757364c06442298452101218dc57d039a3a0a183c173087e3a12181c8f71072037c5f942ed9e862bd2175c3030ba50b7e0e9898485af03241328c410111023e47885df011d0b2e27a8c40837f11d40df42a5885e30cc16b8460850f0de43d6426d91320df4560425390ba0ddc4e4424d8a96233a122c9cd11a230544094203939a30f44db41ff884a0c1a0fbc5bf117d013e26a84d303310096012804e83db040c2ee41b7895217ba0d2c3751049063e17f8f788317131430c857d0bce0f143588c4082eb3c6c620413580063cc208fc265012d03a642d80e386ee26e204ac3610129037e087860681bb201c1be8792812f367462080d4806f07dc4634001800200dc7b785cc806f000411f836304ca01dc30440018002053c63b84db03da00040a78c7709b60eac39f80370002053c63b84db0756397c00180dd0392025a06ec001029e31dc26d83ab0c91025e04b833d00ee062409580590cf218ec1228684806f00041e682731ce5000600085eb0cd100060008bdd006e000406e807b0aae05d206ec003047601dc21e889d11e208ac789403780022f7401b409586aa1f8201bc029000212f401581eb006e01dc04a83eb01ba105c16f80e306fa037c4fe40e390e221e4437826b195d037e1be87c5143a16444f440dd8006154404a84bf0c32163c06e811b01be038c1be826b15222282071c56b125d037e453837d159d03760018551012a12fc3108567047603741158ce105d63d246e780e9111a2114447818b1df903760018551012a12fc30b858507ca16041be826b1522240204ac55100060d841aa88170f8e20743ce87d920c60b12015c4b5027100a60ed81330019000601485c1034a00a42e080010dfe1b243738cf3067a088476b4029800200a42f5808480531cfc00084bd005600a4021851700ee3d7400184c10c32163c2ed8095140e1f344fa8a53044e106204ac5150a1d00ae25a8648805301dc3064001805600042e081a4800300ac0eb84b702be07fc10f8029000602540d280dd195618443a78369000103762b2813b03ae12dc0af81ff0936087c00180dd06c219445d8864c81bb1c545d88710812b075c25b815f0406069404a871b01ba159409d83230bd60c9c1328287054a0fa41bb84f881bb0d847e68626805700a425e8043036e00ac2e080dd0006038c08f823b00f601dc3728c0301be19c2071c35500ee313a06ec5c101ba08ec03d80770cee1bac60180de81bb0d543a1402b836e00a41f580dd097a010c0018551075a12fc30c858f0056038c10884f3110204d4126818f0cad0936447837d1509063e001822f20ce18441b5882505962e4209accab0b163d12071c0030aa212fc3108567023e19740018551097e18842b380e314ca18dc49340e3800612fc30b85d50c32163c175906715b21fa418d8ae28057154400183ad0056038c5288a4b152209ac51340e3800612fc30b858501c62aa441f8baf03a612b410f82ed1b4d038e1088003097e18642c7857101c63bf409d8b77091e10aa071c4f3174e20dc4b48a9f010e074c0b98b95041e087c176825311ea06c4071818e8057000c2a884bf0c42159c1f2813514a21f4448c8a0b15223bf40da82650276091c6468665021e00aa09ac003097e18842b386170b0a18642dc824d15223bf41e2826504da04ec33284e70fde1c0c534813515b9139e1e98c8d1126043c3ee43ad86aa0d8440e87d90f8e1e74409881703a608bc0b98431078a))) (q (q (ReplayFast.packedGroup 6 0x3c250801d000601ec7b980228087107c05b81a909f5006e0078095003a03ac00184a100f60cb4132860b06520c6401181511a22006c25084c10c320174281841d1ed1006e4a080bd0035008e03b8088803722141e98848801f006c021800f003a008c68880748047008c34d8dc310c1008e1ad83551395006e001801d012a003c021801b01960e7c25084c10c3215f47de806d18ba04ec0e686210ace0274194808f0a220c6463c8085067203441aa80e1191a039c01140d18a220ce41aa823f0709032e25084c10c3215f47de806d017714ec28880bb06b60d545a840bb96060d44583401b812a007468880030942130430c857d1f7a317400d81cd0c2e16142c78fc306321afc63c860f0c563cfc62583cb00ce0392011c4a10982185c2c281cd004618842b3861f0a16323423181b51ef2018421a84330452142203ac0bb0975010e0bb800f07a2128404a8003098218842b386190b1e15f400e809d18ba3ef409d806d00ea0e7c688808f010a010c1be837701a229f2021c40b0086233405ec3751111023e19484910d4501d604a8075011e144c20588f0811f01d404a8003001e317409d8e5f011d01d600780950006007404e83d101ae1afc021cc5d0942130430c857d1f7a006c0e686170b0a163c1e982210c5601740fa806b026e05240fd8074801f0254001801d017a035406580430112000c00e8095017a035406580430942130430c85e70c2e0274007808103a6037a05dc37d01c5010e25084c10c3e142c03c80bb00860cb4290826506aa182c5d2895108c610c45d340cb800602740b684a10195035607480d5017a025408d840b07c9046e25080030982185c7c08ba5177e3b745f640d581d2035400e8089008701e402140e9803a02f425080950006130430c857d078a2a440b78265065a01e4042840b1ead0356001811f01a9037e42b8377131502f600e811b017a03a404484a10006130430c85e7013a182c0078265065a037c4d38355040503a604484a10006130430c85e71522062c132832d01be269c61e80e882df3ef40f382c2817b046c25080030982186405e88c310c20f1418d416d82da003c430416d98920df45b4835116a5046e250811a823f062c4dd411b803a3444065c003098218642f3811f1af5030e2188c28812b025413680950186032c00186bb06aa3cc2065c2730ff60162061c0cb012a007403d832d0942099400180c2819702540654081878a02041eb40df88e602e416040cb80061284051806d065a0994061c60b0235028e25084c10c3215f47de885906ee266a04acac51a220072038c219154d010e0928400803b04d400e80430f960d641b08a2d142a032425a895904ca29343118a488087007402181a5100d010e0388043026a0d8400e84a10006025426086210ace028c45a80df168d028e06482650942000c26086210ace12d44ac83030c4623cc06f8be8812b007455c84b501922bec4ac82ec80e3010c00e84a100060c8c03b8329138201b463f4043826a0d6400e84a100062b6404c84c10c3218842be8567008623540878607175d010e03b89c11f7a028c70f401d808600743e283750f91010e021813506c2007404a807112b2032a04ac043026a0d8400e800300e203241328095142614c450d40958192099425a8a4f0c16105a038c35902d9010e0018135003a0d641b0807700e2010c4ac846912f6286c0368cd113cd01c609a807700060074038846900da032413280951302292c66889f0812b182c654849b130501c61ac8043943a0dd4514401d808618e40388043003a128409a8003097a01dc04a84c10c32187c2be850b018603d4234806d04f23ef43dc87990f5a063c3d540f588b60d543ff8375101d030e03b851100da3ef423a409580ee12843d481cd01861f7c21e8094818710642884071808618e4021813500ee000c102800f08e9010e250813500060d84021807102de130430c857d018611a44ac806d1f7a0ce44ac8077130d030e09a801d06b20d8402180710006128426086210ace18642be84bd018624f407a81958dba22aa07ac077135209e47de8b1d015a3232061c135003a0d6402180710006128426086210ace18642be851104e601b41938fbd092214e406180e1049a043c1be8c8d16b103864a783771095030e03b840480e3010c09a836106b20074250800300e225644968abf098218642c782c514ad01c62508ab10a2201b456884c10c3215f47de899900ee0ddc44c40438942000c26086190bce010c03b82d7026a010c03b8359189d010e25080030086130430b8f810c3215f42f3813506c201c4064846904ca01b46208fbd135e277c25a8cd9087e2772038c13506b20382021c13506b200742508003098218642f3858f008601dc13680c904ca310421d40438942130430c857d0bce010c064846904ca01b46208fbd133d010e4cc893104fe2b5200ec01d02a201c4021837d100a01c42508003075a074c1bb87da808701c402184a100061e441d681d30f1101c600e81510942000c03884c10c42159c30c85e70186043c1be860701ea03241328c4116f503d60618071000604d40b7835906ee2a2a061c4a1000601c426086190bce04d40b7835900860b5c4434071803a054400184a1008604d41ac8071098218642f3837d018603241328c41158d030e09a83590942) (ReplayFast.packedGroup 6 0x2ec03a81bf018212840e6843c817701d40df837d06ea12840e6843d0175030606a8355067102ee4568355119d00c601885130062000c29d80bb1876184c25f40bb8c3e142c05d88c7059e233401e8431023100de152854c80630214006800f0002000c0608e61006233a430b8f8101b200dc06a8c23119a275445f403188d2375c03f803102523a2a06ccce90c3e142c1ba833906fa238406188e48183003400080c081970a9445940c1949e028c23481bf0b5e01d2051c339014600dc06584c301a9028e1be83750d22237c21788e080f7113c363404b991a3e1c7bc403b85e625c40be402984d2010a000c077000100361398344800300a47df800100520d8c3bd86750dd21a5c397803b0ea9002613d811a800300041b18028800300040a78029089201ec000814f0052075c17c804b03b60032000c001005217ac00480d9009616f407585ab0271002600480d90052028c2f580eb03d603d2051c5eb009601ec060832c8013170c0a5804b005217ac00180d901c2002409d81eb0112170c25f86190bce3bf406e4009809600a42e1814b01c2000c25f861f0ab218642f385eb01b2002409580890146037606e808b02420584565412186fa048447b416197062d5c46385911509038600185eb11e223ac070843f0161052e014807b089204ec2f58003097e18642f3818a818309d414180c0825713bc26d830d0c7d0036095800c81c3170c25e84bf0c2e3e044458b73016a089c14b40d9800200a40eb800301b203841e7818f188503860eb800909aa061a06cc14b01c2000c02580d9047a0f6a07ac33906c203d20a5c0290bd6000c0eb804b00f607a409d832d04ca02241ee85e702c2181405a8c23010a00fc335867081c3000401480e10096000c09d85eb029602220c5c0890b9e0582070c0290bd6012c0eb8449001201ec26c84d5000603840c3c3cf1885038625e85c3097e187c04280b5007e142c0da8f7901be0bdc0704161865e19ba0a5c14b097e3bf430c86210bce159c2e78bf317de2a844b5864515f5052e23c8506828f10dc23140a98152069c116406b80d607b209bcbbb15bd00e601c8137022e23ba09bc7ed00722292089cb79178104460898794805300a4025823b0b8e04440018f128223012c073c00f0469038609583be8053039c7d68029009608ec0d240298052039c79e804b01c1043e087822f04562962087c9e9044e27f2073c02909b2133c0258029043204da070c00f042e0382053cf311cf2029c70f40e188a208ec3bd86970dd21e0c3bf82350bb102a654e8af30442291a014c077005102967bb80e6805300a403d814680b302a478740398222043c5784029847200e4014814b00963eb40528169025611cc228800f01c201640e9818a814b08ec00186290256029423981f10c7607240b04029809600a20b0cee51e06061c6e740398472012c0f28495091205840758327007204ac32983bf073a0ad47af41139066044c3f6416183ca124c24484950472012c0758327025611cc0e4817102d60adc717816083a71a5c33a82a30efd0696225800f046a0d9478a418b801e202a09bc00f1195012e2e080eb026e012c0e3830d08e210b47d6867f08ae000c22a809500021da4132877b0eaa0b1c397413781d604dc0a7814b0316000c215818f808a01220c5c73f0bf6012a0b7c0af1cf10116225804502d2147a052cd671cf2029470f416d831200fa0a8c35906be2d4209bc5650e7d037e475851311963d14478404b8096170401a404b8422037c247804b03c9037e39f80df0aca075c0648c4307be09d2025c0490a4a148c0b1804a823f129c07440df80ee037a073cb49161e0c0459840df8b8200d406f40e181c223fa06fc11f17ba047c06f84f30422039c13a804d1855039e06f873709e617042f1828b01ce04da08fc0df09e60e742bc40e785323e6408f40df8e6e037c2b2825481bf170406f812d1271037e2e080e71f3e03940a7830f0542361c06f828f053d039e0008bd111950396073864a81bf192c2258f7501ca037a073ce1101cd05260a483ef07e23c820a4ceb507da3af209bc7150e0e1b44340866300761c32072cb4301c9047e32a83570e81046e7b38f5908363bb2074c4310a7d039e073835d069e206a073c83306ae2e7a072cb3f1695038e17e8b8481c30ddc5e740df967a2d1a06cc6d706b21902068c5470981028e19c808f01a2032c06a80a31a3a0ddc46640d5969e0ddc45e40d186ea0df447288cf1a3a237a065c32f118902f629d81f701770dec1bb8b5c816f0bac0db8b5081472d9c5828d1d16c102561938ced06760af201fc09506fa00fa04ac84906ee2512047c49f07d20ddc2a54071893610c4210405d893e3bec1f4401d86fe15b4166401b8c02036483c400f801e007400d8d11037d008e09d830a80371b0c007c00f00360074688861480373674007c00f003a16f40078023003601740384023801e008c27780710942000c26086171f0218642be84690b2601b41c08fbd19363d5a038c003001e006c234806d0145017625080030982185c7c086190afa11a40368fbd010a39a47ab4057884e015c0cb4023801e00742de84a10006130430c857d0036003c191861b10c1006e00e8fc5001f006c00e800f00ba01c4011807b0a220ce41aa8c4e80bb008c00d800f003a01ec03b80ba8047)) (q (ReplayFast.packedGroup 6 0x165908a6d030e00140a08feb163500160b08b19164203b4536818700d22c74002893c80d3089c0e783c3080e32941a485970c5a18cc1d785e70afa163c307801b07ae41e4300806904be0b841b6850506fd0016384816116322c840768a6d030e062c58f89a5084e0014507842d0846336409d86330ace006c56d821b1155062e11384090302334c4018f851906142402f80fd035210dc67a418794da058459080ed16321c245588f9f163e10242608fa9031e187c09d893d0a16030c0cd8b1c81871024667843708c211340618de082ff11f43494161831605820bec001135105860c38b2102fa2c7458b8199030605842168709163e126c2098de11f0a329c26081a10212187c2858461033e05fa0bec199030e2c8458b8161085a062c58f800302fa3e1409d819b1562067e1138a6c831712bc0c58b028333061c5908b1702c210b449e8001135205040cc8a0f0846002c5584199927a00044d48187162e2c840c78fbf163d063e0018d9e830f0c940c3418b86f23df458a4187879a17f450781611642129c58d842d127a29b4162822f188905de09d801682c300044d48161163e000c0bb817d162e371c62e8a0e82fb2c6c1e2816d164105de0b08b1f00062c6c09d8017162e2c8424d860b163e03d40af84b707fa124427a4161963600044d483eb17a22ac45908177162e0f142938b1d086205f40a28fbf141e0734253822b1cd205842ae862d12da15f42fc860f0ab63ef420f826300d20a9a0becb2117a22ac400089a908463efc507417796422f4455884af163600044d483cd047e371c1fe893d141e05540e6822b16fa05842c38b1d0afa33ec09d81411cbe2c5a0b6c003193d058625381ab03e5053e0018dd082970cc419b8e288037159c2af8561003504ae0cf8c868243000c08dc0f5096e046607a815f023200041e88093007e08f47ef832704ea03ac04f81ea8233000424883c1064e0994194806d07ae153c30f85ed0abe130423d81df02ed03d6005800e817f02fc65d40f39f86121c26640e387522042070c0031f09002614880030ef61dcc3a080090e31037e6ed83a31975032e1e284310b05030e118823302fd030628d85ca817f307c2e540a5814a2f840718b48810717c43168082814715f4042401d84ba0072047c4f10b75022e24184dc810b167c83c40238002000c0118003010a00ac09d808b0c32179c53789c081173f2c4e3408586fa000c0428023804600aa042c867093600ac09d80031f963e2430c83c50bce15f44e0887907ba07841328c8e805700ac00b8088805700040158085119a0ddc5b3402b810a000c0158fcb0c42159c30c858f0afa185c24d808b06ee02d403a801b14f9022e463885b110a0f14547408580020212021c1d10085021603a800306ea197c042861507d2182a042c265039e03240478419065900ae01580bc810732ec19882a88057005c044802b00a307040c8402b8006030401588030b5900ae01585650006021201fc1c705dd00ae0418017017e020c00b802b025217443878051196601b40648265011216d40608c85007d00ae0518017018200ac2a8808a8183000403a40a38002005c52780750117130430c86170bce02240df8615039a0202042cfcb0c3200fc23e80748107000c0cd81c702d901ee15784c680d7000c663404b862209da01bc381074d00c617a806a802f003411f8031001a005c72f81c905dd0036075800d006e012c214821b033100761b4801c809700dc0258d11002e00d40e48170809700dc25e842504f20c34277863e806f02f400b808300620004001807b0b86130430f86210a16159c0258083006e0004018807b000603042e184c10c3e142c2ac86190bf202141be808b1f1a111446c81b711f5022e07080c301950216045837d06aa235203dc95900f500de00b84bd0106000c262861f0a1602140518273006e23ac289889d11e2037c01e8431036a11841d187fb128d00de04280830006131430c85f90c3e142c47580370a25021600b80830006131431085670c3e142c051804b84e60c9c24882e307ce135c01f8085009602d2051c001006201ec2e180830145038647e86d911ae347447c40dd9736082a05bc2010439020e1008001002e1a8c05e848b03fd01ee0fe8d76802f003400b807b097a09e429b8b75099501ee00b80b700f6005c05b80830062071c09581fd01c102de04180170002046c05b40838106005c5ba85ff0995020e0008017010602de6bb80f48107005c018808301e60382058c0b106a20d6c59040b181ba2cca041c6ed0232136c63b4017816e070425e808304f2048401880030256131430c85f916e6367405886bf087e0f243b0801682432204041c083016e397c0d88003097a037c01880831cbe1394090412b88a2371a090c15f1db5046e7f685d0816f00c417780830bfe03aa041c0b7000235dc2e180830147028c04240b7810600c4001811903fa170c25f861f0c2e15642858f810a2623ac36388f10a7610c405b8b5503762daa08cc1fd073a00ba079c323097202441a340e18a76030206ec3551741035612283610d5d00c601880d50d8500c606a8031001e08540018001094226ec63f80d980da03ca06ac031001e1a3c06a800d0625035601880d5042a003a06ac42509fa122c35140bb89e63fca018c00f01060004018800d0006) (ReplayFast.packedGroup 6 0x15e02d81390122016c02584b906460c1403583d4809f016c02584b90646015c04880c901e20c1402740f180b609d202bc05b009612e41918057009f0f3c027849680af03740728fcd00b6005402b831c81cb069c234409f8916027a06ec05b0271012e064805b03ae012c00a827501ba03c46bb40dd809630ba02dc01508523e42025c04b06460e6406e404b891e005407280c904ca1374633842704ea012c1c0845100063efc1ff81010222016a025c04b192104463698003194e333c218876e81cb0c8c07283b501bb30fc0fc80dc81cb135c00a819704a22c0409840398072044206ec00307b6063479440d582ce0374238816501aa0bbc22a40dd81ba05947cf80e5024e305c00181891e621a5c346835f0c75039606e812d061a00d206ec4f102ca035412c8209007e115206ac16702ca033c0c8833c817b00040ec40818b62028c2c34071851e1672029c001139d00a624f8954803f00044e14005800a19a46888029003e0dd4334800300a60d645ab807104ca06f424d8b5a80e30cb4715806d136e29ec6688b5a80a7000c40387ff093e1304305861904ca15f41968e2b00da01c483c827c8053007c1ba8669000a00a468880d48053007c1ba8669000600a400b80771b86144409d806d00a6078c2af86211f96130424f8b5a80a702f44db4029803e0dd4002866916a60d646888804803f0374002866900060fa426086190bce185c68880e5010206f453781cb00a6130430c85e714de007c132861701020f142fc815106b227245a78733100600a20a8c5e714de007c13283c50bf2079423a8647100200a663881d105b600a2072cb9106b2209206ec0050cd2000c68880dd171a0d6441040dd87d2130430c857d002e01dc09d8f990a2201b40f189c9017b0d6423a40798c32179c0e4861480bb0df43904005817a001403c805d1bf60d645c5837502a101766e18d7b1b3a017413281bd1b2d02c683c86be80f30de41b98351169d001605e84bd01ca03740588079065a07b41ad800483db126c13281bd0006365c00b807703d704ec4dd81e99f521afa0f3c0011375061683786be817f27040018a6e80b7064c089805b0bca3e040c2837517a602fc5eb41e594de00040a0847483c3000c26041c9818629ba0aec41502ba329206fc11701bd04962758124836f104c230419b880e15020cac40f056500161a88004830f05dc837416d82ee3ea20b1ca4117be08ac575415d878610dc316862f0c62179c2ca850b0b960aa414a846082af12bc1c9412589da02a208cc437081a3782061c13b005501c625e8119097a03d406187b713820f1403887b90f7a05b409d803e80e30a1c3d98413097a270408c84f30f7a01c42188213178d04663de81190f75030e4e087bb01861ea43de843f036d030e3de87bb19de187c28589c1078a000c24e8f890276090c31e80710306066c3dc80c30f4d01c63dd8799024a1ea400580031f9618642f385f913820f14537813b00e21ee401f87a7060e1eda092c1570f7502de03f8510801302dc004815c81b7393406d8e78816f02dc0048472816f0e7426f812481671dcc3c1843f0ef500267d68009084a13bc05b83b308ee000c34e80b302c605a4008800f0e5e061c796401183de3cb46b38f311b923b7c0d282ad0021049613c8668816f337405b8425076e17240ca40b7839204940948001016d074e0078c0a8393109427783b9061a00d40e4824f08de317c0508454839300240a684ef07720c340e48001043907267d682788013109427785330012005c0928c0a8013074c0e48e5f084a0c3423383b3002e0f8c72d8491090a3e541a1800883a713bc2368e5f08a907262778e5b0a7a3e3c0b84195884a13bc0ca4149929610fc4a44041829201020dfc9c1037b000c30541bb886206f20abc2430233003c0f789c100061ea424d8fcb0c32187c30b85e70bf215647c081bf0f6a29bc1e2860b02321edc21f85490c3a35d41fa8cf902ae0bc4130836905b6100a08cc9c1000606ec3cc8fcb0c32179c3d4800f0bf2185c7c081bf0f6a29bc1e280710f7204ec25b8119005506fe0df87b71b8e10b40db41bf938235d467c83690f6106ee0c180031f9618842b386171f02126c4e087a90c7a1e9c1138181036231ac847859b01fa110422182dc836f06c43d340d1893a03441fb41b1844e0382008c439002100de01b85631c7906ae11a8e70834f000403f41a580063aea0d0c4ab045610dc628419f8006200a0ccc62d0216028a0cac04909b9064e5e4837516fd062e00089c081b7036c6e44013802637220c3cf2905b237220c2cb7f170a32ec5c4417d810e12b40038589070216941034161839a08ac74040ed864612c41468f5e81bf32fc2594005800a05f200dc17718b9001606f801b1562071c002893d00061962002c0df000a080458b40df82c22c8400d8ab116322c7421b80df01da24f458d83c914da073c0b98411045e3f6450740ed81be06540b08b1916422c7421b8005162e03b42eb844b199103b658983731629037e0ca8b1d16422c7c0b08b19050a185c7c0861f0a1610dc2068f85043e03b400d8ab10b52037c0d882571629006e00d8b2080d3053400b401b94da05840768005162e073c113806918b6138c09d862d0c66163c2b3801b1fb6423c45581b1030a24f4214819280d3058458c843f1635)))) (q (q (ReplayFast.packedGroup 6 0x3c022861f0a1618642fc8003012600044eb85c51371024e0c580438036024410d81830eaa01f400780450c3217e42be85e70c2e000c3ab849b01262b943a88bcd177e0c2c1e28c41028a09945b2847f010a09a416d80430a69024e0498a9700fa1d543ab809314ba000c6e881b9152602443aa80030eae374424d807d001e011430b8f810b36187c2858e511bd2042417381830c3217e4185813f0b8a114c38f862481271d543ab849b00fa006c048821b001e011430f850b0c3217e42be8003010a2b8457185c5158502463aa807d012603c404880971266256c3ab84310362248204bc75500fa1a24570809717790246080875701261d5403e800f008a18642be80f120de2a5c0018dd10eaa01f400780450c3215f4078906f03b6024c49081b5012104060bb875481e3024c3aa807d0002266c4e08909012f06d40a787568127024c00089d681271d5400181db012605dc03e8755001e011430c857d012d03867e586210ace185c7c086190b1e1804669818118d6423c0d881030352017c17a9050812f41bc54c409180fa266c8378a5c80fb01f40488a930002274c3aa8757003608540708bb3024e025a070c07d0122366204bc00301c1024600d8881000226ec35f800b00fa1d5402286190bce185c001875709363674083809680fb02443aa800300360f440008757042a01f4004812713ae0414070c59f19a102463aa87570006000404881eb002d02463aa80030eae006c000821509e6049c0bd89c102da2a5a03ec75500061d5c00b813b03d2079a018c4a7045e17a4078906709c600c40fa401b8036302c080882900fa21cc1be8a1e80fb0404275807d01221d5c02bc057016708ac2bd857d1f02168c0708c9a80af015c7de401b8002006c02ec023008a000c30c802b02760f6403a40198c42159c30c858f1fde423c00c8fda8037000403a810107d2017446e8017001204ec47180030036130430c861f0afa154c0f1806d08d2144419688cf01660234132835511be065445f40b58b8e28e203fc4eb08520534299401b8002217c00d807e8123024405a4107878a2132082ca9900122a4a048c07d1f3e302c3ab8003005604ec7d4809080fb000403e4101984e0d0200dc01b10e501fe011807e81f7171c5c940f1894a08bc7dc40e18c86092202dc4370946016c7d340dd886e05fa06ac0871cd23eac23540d1845605f2067c06302b502160c0810b0109028e253822f01461b8a063c0450c3215f4061c0c320dd014e0c289ba801b014c0068ba312a6050406e8ad7018e2eac0da8bad01de2a32063cbad001a2e8c0638001139e254c0a089a514562ea41e280dd15ae33f42be85a30af63e0474f83670c0e0e9406840c7801a2e8c4a981930002067c4e7400d818e037456b89530002273c06a8829145600342bd857d1f02168c06740dd9f3e014c0c980c71746002c022861900060a045cc847d12a616d42e1834b151a205400286a111a5031e0c98001018e273a06ac2811731034639d8bad193608ac3038cd905ea091c02f80fd0346150a067c4eb175a326c3218606801b0a045cc81cd03ba077c67e813b00da2e8c006866d0325031e06380cf1455031e0bb80c6819f011430c857d019e41bc54640cf82760032063c00318b902f621b8407078607bc02280d1199e046469a80e10c3e04ac2ac850b20920aa46ed82e500c6041a059c011064902be00489ba808b02bc064826508d201b4022800303c211ec23c8fcb016602f44b483d70bda157c000804503be243205ec0031f9602cc3ab80011eae200c06340b380063f2c4ac875701660dd458840b3800613147e5836106ee0dd44668fc5101902c607d82e900c208dc164852a815f000c00284c480270024094852f110200ac0b283fb02a5004600183cd19e2371c1fc80af1e52004c79680b1056e0042058c3cd07c23c6426b82d50a521cba009c29307a20ae415a8d6700263c62057cd01051202860028f30813f24cc73d8956813b0d5c1ae8b8a8127275c4ae8803177d0246444837d14f901fe46e837d16bd01f64dc837d10bd01ae08582f71c11016e0cc8c7c80b306d40d0405780da19b2020c0030081015626483a118d5010640181e6807f027460b804100aa015c62f8153007d015e1688f8f1839015602081c70142317a020cc17038e01040b884550a3a054a020c1c7013a015c12181c71f3e305c02c805502ca305c02082d102a5010615c84550081016604e803480af03540b540558326000c77f8dc91dbe19640ce8055124a25ac2bb857502f2412462a8159034a0594750810501ae00aa027c0b11375012600a804503a500561918329002a012c7e28035008e0114024800f047608d46af8f0f009e116c41e884110861f3c15882ad023d013e11d82351e1e357c02c80af0a02013a024c0450015005600a804b1f8a00d4024807d00da011c022808f1902003c02b823b046a3c3c6af82b11e25015e22d8abd169a2cc450c81611365011e7e28f9f09a213ac023404f847606aa025c0c9008a0124025827304ca0c8c3148305009e015c067800e809f0c8c0274057800612c4059872f0ed61d54163877a809f02f41ea404b808a0902024c9f9008b0c8c02d804f00ae037402583290092027c000807f0126000c022404b81ba012c02d804f09720c8c1ea806b1f9a024c18e406b81ca) (q (ReplayFast.packedGroup 6 0x1342be907900a6000c2f380550616051409f869912ee016430f850b202a01740db82fb1299017600c8977086625d202dc225049203dc10640598366088a02ac06d078e3c6c1eb405380de34443d24047878e178464e4043803203d4001830b027e011430b8f810c3e142c30c85f90afa00b40268043125219ec493849b1ba23c8c728859b08a606e408482e70c49010e0c0808518d6042c26c8eb8805b03d402286171f0218642be800300320004021858d09361afc11380550b3626ec345802d00a5010e4b1897700aa24a200cc04d0242006402180068033000c02c804108fa0062021c04706ea010c4a6891f029206c202cc619008a03d2021c0190006200c48d81210ade24da00cc0011a22048423a8f5700b20064021809508e609940858623131e000c0c040438936023413581be8033115c48386a5131226fc1138cef081234d431181810086320c7c28143027a043408a830d05ea10fc223808d0032425413381d509ed015e0008f5701ea270c02c8057002e262202cc017132d015e24d80450c2e3e04113859b13810136000805c808f0dcc6d440438cc20ef4641403183de043c2b4402d827e0382013c02709a608545a2402789a608540268169032d008606284ac803725ac4b98967017a25d200bc375000d003678f814b1e69001e00b8007008e006a003c0171f5a005c7cf80910eae001c5688adf13fe00343f185b314b9001e0008007002e3eb44dd4007800e003600b80f30035001e0108007001a01fc01881170eae005c0e684a70456058401680ff00da05542348b8d00f6055a010c0911e7600c2003c07f0062045c0038757028200840488c12801b001c03f800d0062045c3ab81410716009c0108a99002e26944f6402780fe1d5c0188117000e00340a08021002e115c7df805a801b01fc0188117000e060c3ab8017004e073411581610c0e03fc03685a108d23e040068ca501f5009e03f80910062045c0038757002e009c05a8a35086e01ec2d3840f011900c60038757002e00c40488057004e28c405a807b09d602342948a35008610dc20786030b4e3e040858eb91975015e0038757002e01ac02c84eb00ad016600b8bb50b8e01645dc406b8eae001c00b806b0b8e2ee40da8d09176d01ae79e80168087005c05a8a35081e051a018c031002e13ac00381410eae010c03589a5002e149c7eb8a35090e0f0c194832700da099460d81e280d71d5c003801709d6010c03e8f3d00b70f440038757147214b406e8a348063001c0a0875700622ee40da80ef0d7d00c6003807f0eae05040ed80170036035c35f8053039e15ec7c085851f3626940188a30804f02445194007804e006c00a800680430734115857e800f005c7df805b00421d145c5875700fe090c5188137039a021c25680070b0e14342c48099071e15f431985a51f7a3364123824900da117408580ad065a31647c78e2680431d5c03f80911bce045c1c380211825009e02d87570486005c4ab809f004e096c0108fbf1229009e02d8243013e1d5c234806d004e248202dc75700b601f448a822b039a005c275807f09a205f44a7405b810601f400b84eb0eae01fc04584d100b628cc04b8b8c80b7005c0e184eb09a202747be84991e7a005c049806b00b5027600b84eb0eae01fc51c80971725024e00b84eb0036086c3ab805b02160eec1c08335013a28d40518bc480b7006c10d809d0eae006c02d809318f9027600b84eb0eae01fc4f68a8b012f0734068408b8116005c00d821b0486025c2548554812f02343ab8097045628e450f80cb146d025e0468757012e027451c8a1f146e28a420a82ff094a03a204ec01709d61d5c03f81cd013a05f45c9409d839a1d5c03f801702ba13ac0be8f3d0721025e26f80168117005c3ab807f177a28cc0458427177e035426f8b8c8117005c00d821b048612a466f4083802e006c04184eb0116193c24585fc8117020c03f80910eae24540e689150456005c275807b02fa14a4076894e810701fc0488757010624544ab81cd0456058407f806d08d2253a041c07f07a2024400b85c70eae006c04181cd0456005403d8099011a0c3c04580ff1bcd022e00d8015013a025c5c5834d0b6d020e04886c280ff1d5c412807f0f3e005c04887c90b8e1204413407f830620043cf801b0436005c03f84e9084e022c7eb407f803600544078757002e0de440f808300fe2082041c825104e10c41bc881f002e0f1479e88230896101c0cd80831ee9025e5dc895704022eca049c431178902467df801680fb20a400bc75700fa1d5400b800e808702cc67e40178eaa005c021818f012d010e0218091001203aa048c0170e9e02440b98755000601f4570800119a6274a048c04308ae024200bc04308ae024c00b8091820a1afa00bc0930036024410d8755008a18642be800300fa025c837813b002e021457040978126000402180af13a5024e000874f0eaa011430c85e70006010c62082650126025c4dc8c3d011a02544dd40978e9e1d5402286190bce000c6208265078a185c24d8c7081271d3c3aa80450c32179c0018c4104ca010c53e8c3d011a025435f4091924201f449987550006060402286210ace423c02f86870c2e3e0463580fd0086115c0d881a30e9e110462940438eaa02440348043012600044e940938eaa1d5c24d807d0086) (ReplayFast.packedGroup 6 0x6418a801c80330c3c01140158052121c05c8328801f004401a803b09ae00a424283e1007a006c0248047003200e400b8031001e007c00a4013802620ea018cf0b005a3c3a00ac0310096289a009c015002500c600a8030801f0494007404f802a058a026c0150151012e00a810e8093171c007404780f6003a022c01504e1010e00a81f08083005407c403f802a04ca01ecfad001d00ee267800e806b005411d4033802a2ba2014c4cd001d009e00a8aee803b003c77880331f3a0afa00dcf9d001d0066002828e802b3e7c007401397ee2bf41c880df1545002e7108f3706663cca004c39107120b4a002c009000a04e2004c0051de2004c00e800b04f20024013812f0036000c73c400b8192002c0098005002a005c01a8038802f000c79640159de2001400882f7002a1a3c11d80e7005200ac78740139f8a002a002c959000a00442cc800b9de2005a002c32306523bc400280190786012c000806d001500467df800f80260042005c00300162dc4007403984e60c3a01ac00300533eb400e80291f1e359c798816f07663cd4794800706e23932014cf2d006a359c0148f30805f0a74046402d85360232015c2ab011900a6156808c804f000401f402589ea0302011c0710119007e17e808c800b0014089401d800a202a00dc005007100660028192802f00146054015800a0292009c005067d0046002872e801f001435a400b8d2e0016005800f0026011430c857d000a000403a81870cbd001600884bd000a09e40094005800e001403980f500d20dd400580450c3e142c30c857d00060004377872d0d061a9c395863508c6061c218801680230044009c0070016003c02286171f0218642c7800500020dd45638a81137a010c5bd401192b2000c050400b81ea002c0088215008a18642be800101b2013a008c0070612002e279888100160ee42e880e50739002e005808d01ea220402286190afa000c000802b027600441b78014802303d4005801902520c4c00980ba801703d44408011005e002c2e840118002001405b808880170e0400184bd05ee0c341d9800b0022036c055401980d2000c000800500a204ec36f86ad1f521db200bc1ef0006011430f86210a16159c2318f79191a380c0d780b0802b09f4837847480170224002c017000a002c02286190bce005420980190382064409d8a6f0e55001600a8413000a008c03c8044800b03d400a8413008a18642f38005092a072c0eb801b0596270200dc0450c3215f483e4005803e00542098045004a00041cf86190bf2179c00c821b01ae12f402480050036310421881bb007a107c173801c804b185c7c086190bf2006425e8049002a104c00280250862014c01e4025804a2b2a00fc01f0032086c000801a803f011430c85e7002a104c537813b05f2271c00a8413008a18642f38c4104ca2a2402286190afa1a7a00ac01f0032013400a872d0242009c0018acf15822b247e586171f022b2c003838909c1009e013808e803f00a400f8a888053007c0018029005a031c011402d970e046c2b78b808053007c00089c6803f090c0018fcb0c2e3e0430c85e7097a0064024801f004a0f146208a6f04ca04ec01580770d7e126c63889ba804b2d5c5b684b31509007e12180031f9618842b386171f0212f400c80490306007c3948b57150a31ac7f7908f03620e3c1c6805f1e11007e0018fcb0c2e3e0430c858f0afa179c00c8c4114de099409d802b00ee007c64b80950236001c246808d065630d40368a8320f226fa00fca870086270a00dc0450c3215f40018a8513822b2c0428b828033006c00c800b003e00940148001007e1e8c4b08123063d00a600080450c3215f40e289c10186249a012c001003e006400580450c32000c23e89c0803f00640058003008a18642f38a6f0276159400d803f003e0104015812318221e8200fc01b0032071c0058003008a18642f38a6f027617fc015401b8032007c00580450c32179c30b80030002006c4e18977093600941e28c4104ca31c44944025803e25cc00dc01f004a25d400d8926804b006400f800b0006011430f850b004a118401686190afa179c30b83c5188210c4132892b20f201b463885190051009601680190016007c02286190afa179c001803b20f201b400d817512e9006e01680190016011430c857d20de051400f90790b1e179c30b800303de0f4424d804700aa009400d4055808a18642fc84311e46014e20f8369000d00ee00c800b003e011430c85f90bce000c121892b124e29bc229811d029d00960af81a50076034c2fa8067004900b600c800b0002007c48680bd1216057c0d289051382002c022861f0a1618642fc800303de090c7288453019e053a00fc0190016011430c85f90b1e179c001847d005a007c00089c1017e31042188433085e050c09e86b713c6057c0d28993035a1b2c0b9855b05b6097461b84f7059a0754066820e803f00640058003008a186423e801e805b00640058003008a186423e801f0032000400580450c3e142c66181b700c6000c30c847d0bf2179c12189c1017e1b6c1f94019805a0064001880300ad010e3008c6b06d6001a016c02d002e24ba016c01900ae03d402286210ace187c28580030032010c4bb802d0372092c0308464805b006407a80450c32163c3108567008624ac0e7805b005a))) (q (q (ReplayFast.packedGroup 3 0x6e00089bb0092003c009801513a200945ce88ed01021afa009c82d1062009441a400b80220bdc003800b002a00d4649400b807a0e6a004c019007a004417b801d01320e6c024801b003200f417b801d00260e44004844b0015002617b801d007a005400d804900121164053401380262f6a004c2f7107620bc22c8036800f004401e80150036001c1cb801f009e002479783b11ced007e01e839700220bdc00a800f003e01340228407006d007e003801900220bdc00e803d00920e5c0208043009a0e0c1a98f2e8033006c1478019005600b478f401980360a3c78e802f1e61005601e803f000a00f400d8049002a) (ReplayFast.packedGroup 2 0x32003c001002e012401e83168003001400882f7002a003c0248019007a00740148487000e00240058013003e00040198407004d000600a801100320bdc00e800700020124007803d00520024243800b0026007c4dd803b09b2006c51f8b9717b2073422f8020803701242038be30036291200fc099014d)) (q (ReplayFast.packedGroup 1 0x121c008803d000a000400b801500120c9c001839501360aec73c8f3500ca32cc07140098052121c008803d000a000400b800f064e0e54812809b0006) (ReplayFast.packedGroup 0 0x9a80070052))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25282 : (runProg 6 (evenMask 217) (s25282,get4 s25282 0) p25282).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3930 := (m.poolC true [37] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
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
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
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
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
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
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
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
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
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
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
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
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h64 h69 h79 h84 h92 h93 h102 h106 h108 h109 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u71 (R u69 Z318 69) 71)
  have u87 := (R u71 (R u69 Z325 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u20 := (R u84 Z970 84)
  have u101 := (R (R (R (R (R Z1918 u97 97) u102 102) u103 103) u109 109) u117 117)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s25282 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4851 u102 102) u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1390 u92 92),Z5436,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2663 u116 116),(R Z5956 u70 70),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3823,(R (R Z7192 u28 28) u92 92),Z3823,Z3823⟩⟩,⟨⟨Z493,(R Z4966 u93 93),Z493,Z493⟩,⟨Z1787,(R (R Z5536 u93 93) u102 102),Z1787,Z1787⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6392,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R u69 Z4208 69),Z7458,(R u69 Z4208 69),(R u69 Z4208 69)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5053 u117 117) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z2044,(R Z5652 u127 127),Z2044,Z2044⟩,⟨Z3325,Z6708,Z3325,Z3325⟩,⟨(R u69 Z4464 69),Z7702,(R u69 Z4464 69),(R u69 Z4464 69)⟩⟩,⟨⟨(R Z1049 u5 5),Z5321,(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨Z2401,(R (R Z5746 u102 102) u127 127),Z2401,Z2401⟩,⟨Z3568,(R Z6873 u101 101),Z3568,Z3568⟩,(R (R u69 Z4728 69) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4877 u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1554,(R Z5457 u102 102),Z1554,Z1554⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6044 u70 70),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3864,(R (R Z7256 u28 28) u92 92),Z3864,Z3864⟩⟩,⟨⟨Z548,(R Z4987 u117 117),Z548,Z548⟩,⟨Z1826,(R (R Z5577 u93 93) u117 117),Z1826,Z1826⟩,⟨(R u57 Z3022 57),(R (R Z6472 u85 85) u101 101),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R u69 Z4264 69),(R (R (R Z7529 u28 28) u92 92) u116 116),(R u69 Z4264 69),(R u69 Z4264 69)⟩⟩,⟨⟨Z784,(R (R Z5227 u93 93) u109 109),Z784,Z784⟩,⟨(R Z2105 u42 42),(R Z5679 u127 127),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3378,(R Z6758 u101 101),Z3378,Z3378⟩,⟨(R (R (R u69 Z4524 69) u102 102) u109 109),(R (R Z7753 u28 28) u92 92),(R (R (R u69 Z4524 69) u102 102) u109 109),(R (R (R u69 Z4524 69) u102 102) u109 109)⟩⟩,⟨⟨(R u7 Z1137 7),Z5347,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u46 Z2455 46),(R Z5801 u127 127),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3614,(R (R (R Z6930 u70 70) u77 77) u116 116),Z3614,Z3614⟩,Z4777⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4901,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),Z5489,(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127)⟩,⟨Z2839,(R Z6188 u85 85),Z2839,Z2839⟩,⟨(R (R u69 Z3996 69) u93 93),(R (R Z7342 u77 77) u85 85),(R (R u69 Z3996 69) u93 93),(R (R u69 Z3996 69) u93 93)⟩⟩,⟨⟨(R (R Z598 u92 92) u108 108),(R Z5005 u102 102),(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z5599 u102 102),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z6548 u28 28) u92 92) u101 101),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨(R (R u69 Z4340 69) u109 109),(R Z7612 u101 101),(R (R u69 Z4340 69) u109 109),(R (R u69 Z4340 69) u109 109)⟩⟩,⟨⟨Z882,Z5253,Z882,Z882⟩,⟨Z2234,Z5700,Z2234,Z2234⟩,⟨Z3441,(R Z6806 u85 85),Z3441,Z3441⟩,⟨(R u69 Z4616 69),(R Z7782 u101 101),(R u69 Z4616 69),(R u69 Z4616 69)⟩⟩,⟨⟨(R u84 Z1219 84),(R (R Z5369 u102 102) u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2507,(R Z5826 u109 109),Z2507,Z2507⟩,⟨Z3663,(R (R (R Z6992 u28 28) u70 70) u92 92),Z3663,Z3663⟩,Z4800⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4945,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u1 Z1672 1),(R Z5515 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2899 u54 54) u64 64),(R (R Z6288 u77 77) u116 116),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,⟨(R u69 Z4072 69),(R (R (R Z7386 u77 77) u101 101) u116 116),(R u69 Z4072 69),(R u69 Z4072 69)⟩⟩,⟨⟨(R u46 Z659 46),(R (R Z5032 u109 109) u117 117),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u46 Z1935 46),(R Z5626 u109 109),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6640 u108 108),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,⟨(R (R u69 Z4404 69) u93 93),(R Z7653 u85 85),(R (R u69 Z4404 69) u93 93),(R (R u69 Z4404 69) u93 93)⟩⟩,⟨⟨(R (R (R Z969 u67 67) u81 81) u87 87),(R Z5294 u117 117),(R (R (R Z969 u67 67) u81 81) u87 87),(R (R (R Z969 u67 67) u81 81) u87 87)⟩,⟨Z2262,(R (R Z5727 u102 102) u109 109),Z2262,Z2262⟩,⟨Z3505,(R (R Z6841 u28 28) u92 92),Z3505,Z3505⟩,⟨(R u69 Z4668 69),Z7826,(R u69 Z4668 69),(R u69 Z4668 69)⟩⟩,⟨⟨(R (R Z1312 u28 28) u58 58),Z5409,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2607 u116 116) u122 122),Z5850,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3754,(R Z7059 u77 77),Z3754,Z3754⟩,Z4829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4856 u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1461,Z5441,Z1461,Z1461⟩,⟨Z2668,(R Z5984 u85 85),Z2668,Z2668⟩,⟨Z3829,(R Z7209 u101 101),Z3829,Z3829⟩⟩,⟨⟨Z514,(R (R Z4971 u93 93) u109 109),Z514,Z514⟩,⟨Z1799,(R (R (R Z5541 u93 93) u102 102) u127 127),Z1799,Z1799⟩,⟨(R u121 Z2957 121),Z6416,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R (R u69 Z4224 69) u109 109),(R Z7481 u116 116),(R (R u69 Z4224 69) u109 109),(R (R u69 Z4224 69) u109 109)⟩⟩,⟨⟨(R u7 Z725 7),(R Z5200 u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z2054,(R Z5657 u102 102),Z2054,Z2054⟩,⟨Z3333,(R (R Z6725 u70 70) u101 101),Z3333,Z3333⟩,⟨Z4477,Z7731,Z4477,Z4477⟩⟩,⟨⟨Z1082,(R (R Z5329 u93 93) u102 102),Z1082,Z1082⟩,⟨Z2413,(R (R Z5752 u102 102) u127 127),Z2413,Z2413⟩,⟨Z3575,Z6882,Z3575,Z3575⟩,(R Z4737 u93 93)⟩⟩,⟨⟨⟨Z141,(R Z4881 u109 109),Z141,Z141⟩,⟨Z1559,(R Z5473 u109 109),Z1559,Z1559⟩,⟨(R u126 Z2816 126),(R Z6060 u70 70),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3880,(R (R Z7288 u108 108) u116 116),Z3880,Z3880⟩⟩,⟨⟨Z555,(R Z4991 u102 102),Z555,Z555⟩,⟨Z1834,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1834,Z1834⟩,⟨(R u57 Z3032 57),(R (R Z6488 u85 85) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R u69 Z4280 69),(R Z7571 u85 85),(R u69 Z4280 69),(R u69 Z4280 69)⟩⟩,⟨⟨Z803,(R Z5232 u93 93),Z803,Z803⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R Z5685 u109 109),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨Z3386,(R Z6766 u77 77),Z3386,Z3386⟩,⟨(R (R Z4537 u102 102) u117 117),(R (R (R (R Z7757 u28 28) u92 92) u101 101) u116 116),(R (R Z4537 u102 102) u117 117),(R (R Z4537 u102 102) u117 117)⟩⟩,⟨⟨(R u7 Z1145 7),Z5354,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2461,(R Z5807 u117 117),Z2461,Z2461⟩,⟨Z3619,(R (R Z6942 u70 70) u108 108),Z3619,Z3619⟩,Z4786⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4926 u102 102),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5495 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2848,Z6216,Z2848,Z2848⟩,⟨(R (R u69 Z4020 69) u109 109),(R (R (R (R Z7358 u28 28) u77 77) u92 92) u108 108),(R (R u69 Z4020 69) u109 109),(R (R u69 Z4020 69) u109 109)⟩⟩,⟨⟨Z611,(R Z5009 u102 102),Z611,Z611⟩,⟨Z1885,(R Z5603 u102 102),Z1885,Z1885⟩,⟨(R (R (R Z3119 u92 92) u116 116) u122 122),(R (R Z6568 u28 28) u92 92),(R (R (R Z3119 u92 92) u116 116) u122 122),(R (R (R Z3119 u92 92) u116 116) u122 122)⟩,⟨(R u69 Z4360 69),(R Z7622 u101 101),(R u69 Z4360 69),(R u69 Z4360 69)⟩⟩,⟨⟨(R Z887 u20 20),(R Z5263 u102 102),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z2239 u108 108),Z5705,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3469,(R Z6812 u101 101),Z3469,Z3469⟩,⟨(R (R u69 Z4628 69) u109 109),(R Z7787 u108 108),(R (R u69 Z4628 69) u109 109),(R (R u69 Z4628 69) u109 109)⟩⟩,⟨⟨(R (R Z1232 u72 72) u87 87),(R Z5382 u109 109),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨(R u57 Z2518 57),(R Z5830 u109 109),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3689,(R (R (R (R Z6999 u28 28) u70 70) u92 92) u116 116),Z3689,Z3689⟩,(R Z4805 u109 109)⟩⟩,⟨⟨⟨(R u1 Z396 1),(R Z4952 u93 93),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1718,(R (R Z5520 u93 93) u127 127),Z1718,Z1718⟩,⟨Z2920,Z6308,Z2920,Z2920⟩,⟨(R (R u69 Z4092 69) u109 109),(R Z7405 u101 101),(R (R u69 Z4092 69) u109 109),(R (R u69 Z4092 69) u109 109)⟩⟩,⟨⟨(R u46 Z667 46),Z5037,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u7 Z1987 7),Z5632,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3301 126),(R Z6656 u101 101),(R u126 Z3301 126),(R u126 Z3301 126)⟩,⟨(R (R u69 Z4416 69) u93 93),(R (R Z7667 u85 85) u101 101),(R (R u69 Z4416 69) u93 93),(R (R u69 Z4416 69) u93 93)⟩⟩,⟨⟨(R u84 Z1008 84),(R Z5302 u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u46 Z2297 46),(R Z5732 u102 102),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3521,Z6849,Z3521,Z3521⟩,⟨(R u69 Z4684 69),(R (R (R Z7838 u101 101) u108 108) u116 116),(R u69 Z4684 69),(R u69 Z4684 69)⟩⟩,⟨⟨(R (R Z1338 u92 92) u122 122),(R (R Z5420 u93 93) u102 102),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R (R Z2612 u116 116) u122 122),(R (R Z5859 u117 117) u127 127),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3778,Z7073,Z3778,Z3778⟩,(R Z4834 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4869,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u126 Z1539 126),Z5447,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2674,Z6004,Z2674,Z2674⟩,⟨Z3837,(R Z7235 u85 85),Z3837,Z3837⟩⟩,⟨⟨Z529,(R Z4976 u93 93),Z529,Z529⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R Z5559 u93 93) u109 109),(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩,⟨(R u121 Z2961 121),(R Z6436 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R u69 Z4236 69),(R Z7505 u85 85),(R u69 Z4236 69),(R u69 Z4236 69)⟩⟩,⟨⟨Z771,Z5209,Z771,Z771⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R Z5662 u102 102) u127 127),(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,⟨Z3351,(R (R Z6738 u28 28) u92 92),Z3351,Z3351⟩,⟨(R u69 Z4492 69),(R (R Z7738 u28 28) u92 92),(R u69 Z4492 69),(R u69 Z4492 69)⟩⟩,⟨⟨(R (R Z1123 u70 70) u85 85),(R Z5338 u93 93),(R (R Z1123 u70 70) u85 85),(R (R Z1123 u70 70) u85 85)⟩,⟨Z2423,(R (R Z5792 u109 109) u117 117),Z2423,Z2423⟩,⟨Z3593,(R (R Z6911 u70 70) u101 101),Z3593,Z3593⟩,Z4745⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4886,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1568,(R Z5481 u109 109),Z1568,Z1568⟩,⟨Z2827,(R (R Z6080 u70 70) u101 101),Z2827,Z2827⟩,⟨Z3884,(R Z7309 u77 77),Z3884,Z3884⟩⟩,⟨⟨(R Z567 u28 28),Z4996,(R Z567 u28 28),(R Z567 u28 28)⟩,⟨Z1838,Z5589,Z1838,Z1838⟩,⟨(R u121 Z3047 121),Z6508,(R u121 Z3047 121),(R u121 Z3047 121)⟩,⟨(R (R u69 Z4300 69) u117 117),Z7587,(R (R u69 Z4300 69) u117 117),(R (R u69 Z4300 69) u117 117)⟩⟩,⟨⟨(R (R Z808 u72 72) u79 79),Z5238,(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨Z2194,Z5691,Z2194,Z2194⟩,⟨Z3415,(R Z6771 u77 77),Z3415,Z3415⟩,⟨(R (R (R u69 Z4552 69) u102 102) u127 127),(R (R (R (R Z7764 u28 28) u92 92) u108 108) u116 116),(R (R (R u69 Z4552 69) u102 102) u127 127),(R (R (R u69 Z4552 69) u102 102) u127 127)⟩⟩,⟨⟨Z1182,Z5360,Z1182,Z1182⟩,⟨Z2472,(R Z5815 u127 127),Z2472,Z2472⟩,⟨Z3642,(R Z6970 u70 70),Z3642,Z3642⟩,(R Z4791 u109 109)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4934,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1652,(R (R Z5505 u117 117) u127 127),Z1652,Z1652⟩,⟨(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R Z6236 u77 77),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127)⟩,⟨(R (R u69 Z4036 69) u117 117),(R (R Z7364 u77 77) u101 101),(R (R u69 Z4036 69) u117 117),(R (R u69 Z4036 69) u117 117)⟩⟩,⟨⟨(R Z621 u5 5),Z5023,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R Z1895 u5 5),(R Z5617 u109 109),(R Z1895 u5 5),(R Z1895 u5 5)⟩,⟨(R u126 Z3195 126),Z6584,(R u126 Z3195 126),(R u126 Z3195 126)⟩,⟨(R (R u69 Z4376 69) u93 93),(R Z7636 u85 85),(R (R u69 Z4376 69) u93 93),(R (R u69 Z4376 69) u93 93)⟩⟩,⟨⟨Z908,Z5279,Z908,Z908⟩,⟨Z2248,(R Z5718 u102 102),Z2248,Z2248⟩,⟨Z3473,(R (R (R Z6819 u28 28) u85 85) u92 92),Z3473,Z3473⟩,⟨(R Z4637 u109 109),Z7795,(R Z4637 u109 109),(R Z4637 u109 109)⟩⟩,⟨⟨(R u57 Z1245 57),(R Z5390 u109 109),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2560,(R (R (R Z5834 u109 109) u117 117) u127 127),Z2560,Z2560⟩,⟨Z3697,(R (R Z7016 u70 70) u101 101),Z3697,Z3697⟩,(R Z4812 u127 127)⟩⟩,⟨⟨⟨Z446,Z4957,Z446,Z446⟩,⟨Z1735,(R Z5525 u93 93),Z1735,Z1735⟩,⟨(R Z2927 u116 116),(R Z6328 u101 101),(R Z2927 u116 116),(R Z2927 u116 116)⟩,⟨(R (R u69 Z4108 69) u117 117),(R (R Z7444 u28 28) u92 92),(R (R u69 Z4108 69) u117 117),(R (R u69 Z4108 69) u117 117)⟩⟩,⟨⟨(R (R (R Z702 u70 70) u77 77) u110 110),(R Z5041 u127 127),(R (R (R Z702 u70 70) u77 77) u110 110),(R (R (R Z702 u70 70) u77 77) u110 110)⟩,⟨(R u7 Z1995 7),Z5636,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3305 126),(R Z6672 u101 101),(R u126 Z3305 126),(R u126 Z3305 126)⟩,⟨(R u69 Z4436 69),(R (R (R Z7674 u85 85) u101 101) u108 108),(R u69 Z4436 69),(R u69 Z4436 69)⟩⟩,⟨⟨(R (R (R u84 Z1022 84) u92 92) u116 116),(R Z5306 u127 127),(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨Z2310,(R Z5736 u102 102),Z2310,Z2310⟩,⟨Z3528,Z6860,Z3528,Z3528⟩,⟨(R u69 Z4700 69),(R Z7846 u116 116),(R u69 Z4700 69),(R u69 Z4700 69)⟩⟩,⟨⟨Z1358,(R Z5425 u93 93),Z1358,Z1358⟩,⟨Z2623,(R Z5864 u117 117),Z2623,Z2623⟩,⟨Z3786,(R (R Z7128 u28 28) u92 92),Z3786,Z3786⟩,(R Z4838 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4873,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u126 Z1545 126),Z5452,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2683,Z6020,Z2683,Z2683⟩,⟨Z3859,(R (R Z7248 u28 28) u92 92),Z3859,Z3859⟩⟩,⟨⟨(R (R Z544 u67 67) u79 79),Z4982,(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨Z1822,(R (R Z5563 u93 93) u109 109),Z1822,Z1822⟩,⟨Z3018,(R Z6452 u85 85),Z3018,Z3018⟩,⟨(R Z4249 u127 127),(R Z7516 u101 101),(R Z4249 u127 127),(R Z4249 u127 127)⟩⟩,⟨⟨Z779,(R Z5221 u127 127),Z779,Z779⟩,⟨Z2083,Z5675,Z2083,Z2083⟩,⟨Z3357,(R Z6748 u77 77),Z3357,Z3357⟩,⟨(R u69 Z4508 69),(R (R (R Z7746 u28 28) u92 92) u116 116),(R u69 Z4508 69),(R u69 Z4508 69)⟩⟩,⟨⟨(R (R Z1127 u70 70) u85 85),Z5343,(R (R Z1127 u70 70) u85 85),(R (R Z1127 u70 70) u85 85)⟩,⟨(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),Z5797,(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127)⟩,⟨Z3609,(R (R (R (R Z6922 u28 28) u70 70) u77 77) u92 92),Z3609,Z3609⟩,Z4768⟩⟩,⟨⟨⟨Z265,(R Z4894 u117 117),Z265,Z265⟩,⟨(R (R (R Z1600 u79 79) u87 87) u93 93),(R Z5485 u109 109),(R (R (R Z1600 u79 79) u87 87) u93 93),(R (R (R Z1600 u79 79) u87 87) u93 93)⟩,⟨Z2831,(R Z6100 u70 70),Z2831,Z2831⟩,⟨(R u69 Z3976 69),(R Z7331 u77 77),(R u69 Z3976 69),(R u69 Z3976 69)⟩⟩,⟨⟨Z583,Z5000,Z583,Z583⟩,⟨Z1851,(R Z5594 u117 117),Z1851,Z1851⟩,⟨(R u121 Z3060 121),(R Z6528 u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩,⟨(R (R u69 Z4312 69) u127 127),(R (R (R Z7593 u28 28) u92 92) u108 108),(R (R u69 Z4312 69) u127 127),(R (R u69 Z4312 69) u127 127)⟩⟩,⟨⟨(R u1 Z823 1),(R Z5243 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2212,Z5696,Z2212,Z2212⟩,⟨Z3427,(R (R Z6777 u77 77) u116 116),Z3427,Z3427⟩,⟨(R u69 Z4600 69),(R (R (R Z7768 u28 28) u92 92) u116 116),(R u69 Z4600 69),(R u69 Z4600 69)⟩⟩,⟨⟨Z1202,(R (R Z5365 u102 102) u109 109),Z1202,Z1202⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z5820 u109 109),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3649,(R (R (R Z6980 u70 70) u85 85) u116 116),Z3649,Z3649⟩,Z4796⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4939,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1658 u92 92),(R (R Z5510 u93 93) u102 102),(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨Z2884,(R Z6260 u77 77),Z2884,Z2884⟩,⟨(R u69 Z4056 69),(R (R Z7371 u77 77) u101 101),(R u69 Z4056 69),(R u69 Z4056 69)⟩⟩,⟨⟨Z653,(R Z5028 u127 127),Z653,Z653⟩,⟨Z1928,(R Z5621 u117 117),Z1928,Z1928⟩,⟨(R u126 Z3203 126),Z6600,(R u126 Z3203 126),(R u126 Z3203 126)⟩,⟨(R (R Z4389 u93 93) u109 109),(R (R (R (R Z7646 u28 28) u85 85) u92 92) u101 101),(R (R Z4389 u93 93) u109 109),(R (R Z4389 u93 93) u109 109)⟩⟩,⟨⟨(R Z940 u20 20),(R Z5287 u109 109),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2252,(R Z5722 u102 102),Z2252,Z2252⟩,⟨Z3498,(R Z6826 u85 85),Z3498,Z3498⟩,⟨(R u69 Z4652 69),(R (R Z7821 u101 101) u116 116),(R u69 Z4652 69),(R u69 Z4652 69)⟩⟩,⟨⟨(R (R (R Z1282 u73 73) u81 81) u93 93),(R (R Z5396 u109 109) u127 127),(R (R (R Z1282 u73 73) u81 81) u93 93),(R (R (R Z1282 u73 73) u81 81) u93 93)⟩,⟨(R (R Z2582 u54 54) u58 58),Z5840,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3729,(R Z7037 u77 77),Z3729,Z3729⟩,(R Z4817 u93 93)⟩⟩,⟨⟨⟨(R u106 Z479 106),(R Z4962 u117 117),(R u106 Z479 106),(R u106 Z479 106)⟩,⟨Z1771,(R (R Z5531 u93 93) u127 127),Z1771,Z1771⟩,⟨(R u57 Z2939 57),(R Z6356 u85 85),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R u69 Z4196 69),(R (R (R Z7451 u28 28) u92 92) u116 116),(R u69 Z4196 69),(R u69 Z4196 69)⟩⟩,⟨⟨(R u7 Z710 7),Z5048,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z2032,(R Z5642 u127 127),Z2032,Z2032⟩,⟨Z3320,Z6688,Z3320,Z3320⟩,⟨(R u69 Z4452 69),(R (R Z7688 u28 28) u92 92),(R u69 Z4452 69),(R u69 Z4452 69)⟩⟩,⟨⟨Z1041,Z5314,Z1041,Z1041⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5741 u102 102),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3550,Z6866,Z3550,Z3550⟩,(R (R u69 Z4712 69) u117 117)⟩,⟨⟨Z1379,(R (R Z5430 u93 93) u127 127),Z1379,Z1379⟩,⟨Z2658,(R Z5868 u127 127),Z2658,Z2658⟩,⟨Z3803,(R Z7139 u101 101),Z3803,Z3803⟩,Z4843⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4852 u102 102),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1391 u92 92),Z5437,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2664 u116 116),Z5964,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3826,(R Z7196 u101 101),Z3826,Z3826⟩⟩,⟨⟨Z496,(R Z4967 u93 93),Z496,Z496⟩,⟨Z1788,(R (R Z5537 u93 93) u102 102),Z1788,Z1788⟩,⟨(R u121 Z2954 121),(R Z6404 u85 85),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R (R u69 Z4212 69) u102 102),Z7460,(R (R u69 Z4212 69) u102 102),(R (R u69 Z4212 69) u102 102)⟩⟩,⟨⟨(R u7 Z720 7),(R Z5056 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z2047,(R Z5654 u102 102),Z2047,Z2047⟩,⟨Z3326,(R Z6712 u116 116),Z3326,Z3326⟩,⟨(R Z4465 u127 127),(R Z7703 u116 116),(R Z4465 u127 127),(R Z4465 u127 127)⟩⟩,⟨⟨Z1076,(R Z5326 u127 127),Z1076,Z1076⟩,⟨Z2402,(R (R (R Z5749 u102 102) u117 117) u127 127),Z2402,Z2402⟩,⟨Z3570,(R Z6874 u108 108),Z3570,Z3570⟩,(R (R u69 Z4732 69) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4878 u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1555,(R Z5458 u102 102),Z1555,Z1555⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6048 u70 70),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3866,(R Z7259 u101 101),Z3866,Z3866⟩⟩,⟨⟨Z550,Z4988,Z550,Z550⟩,⟨Z1827,(R Z5578 u93 93),Z1827,Z1827⟩,⟨(R u57 Z3029 57),(R Z6476 u85 85),(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R u69 Z4268 69),Z7532,(R u69 Z4268 69),(R u69 Z4268 69)⟩⟩,⟨⟨Z796,(R Z5228 u93 93),Z796,Z796⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5680 u109 109),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3382,Z6759,Z3382,Z3382⟩,⟨(R (R u69 Z4528 69) u102 102),(R (R (R Z7754 u28 28) u92 92) u101 101),(R (R u69 Z4528 69) u102 102),(R (R u69 Z4528 69) u102 102)⟩⟩,⟨⟨(R u7 Z1139 7),(R Z5348 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u46 Z2456 46),Z5802,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3615,(R (R Z6931 u70 70) u77 77),Z3615,Z3615⟩,(R Z4780 u117 117)⟩⟩,⟨⟨⟨(R Z271 u5 5),(R Z4903 u127 127),(R Z271 u5 5),(R Z271 u5 5)⟩,⟨Z1606,(R Z5490 u117 117),Z1606,Z1606⟩,⟨Z2840,(R (R Z6196 u28 28) u92 92),Z2840,Z2840⟩,⟨(R u69 Z4004 69),(R Z7352 u77 77),(R u69 Z4004 69),(R u69 Z4004 69)⟩⟩,⟨⟨Z602,(R Z5006 u102 102),Z602,Z602⟩,⟨Z1873,(R (R Z5600 u102 102) u109 109),Z1873,Z1873⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z6552 u28 28) u92 92),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨(R u69 Z4344 69),Z7613,(R u69 Z4344 69),(R u69 Z4344 69)⟩⟩,⟨⟨Z883,(R Z5257 u127 127),Z883,Z883⟩,⟨(R Z2236 u108 108),(R Z5701 u127 127),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3443,Z6809,Z3443,Z3443⟩,⟨(R (R u69 Z4620 69) u127 127),(R (R Z7783 u101 101) u108 108),(R (R u69 Z4620 69) u127 127),(R (R u69 Z4620 69) u127 127)⟩⟩,⟨⟨(R u84 Z1221 84),(R Z5370 u102 102),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u57 Z2509 57),(R (R Z5827 u109 109) u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3665,(R (R (R (R Z6995 u28 28) u70 70) u92 92) u101 101),Z3665,Z3665⟩,Z4801⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4946,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u1 Z1677 1),(R Z5516 u93 93),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6292 u77 77),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,⟨(R u69 Z4076 69),(R (R Z7387 u77 77) u101 101),(R u69 Z4076 69),(R u69 Z4076 69)⟩⟩,⟨⟨(R u46 Z661 46),(R Z5033 u109 109),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u7 Z1981 7),(R (R Z5628 u109 109) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6644,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,⟨(R (R Z4405 u93 93) u117 117),(R (R Z7654 u85 85) u101 101),(R (R Z4405 u93 93) u117 117),(R (R Z4405 u93 93) u117 117)⟩⟩,⟨⟨(R u84 Z997 84),Z5295,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z2263 u42 42),(R (R (R Z5728 u102 102) u109 109) u117 117),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3506,(R (R (R Z6842 u28 28) u92 92) u101 101),Z3506,Z3506⟩,⟨(R (R u69 Z4672 69) u127 127),(R (R Z7828 u108 108) u116 116),(R (R u69 Z4672 69) u127 127),(R (R u69 Z4672 69) u127 127)⟩⟩,⟨⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5411 u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z5851 u127 127),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3756,(R Z7061 u77 77),Z3756,Z3756⟩,(R Z4830 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4857 u102 102),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5442 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2669,Z5988,Z2669,Z2669⟩,⟨Z3830,(R (R (R Z7228 u28 28) u85 85) u92 92),Z3830,Z3830⟩⟩,⟨⟨Z515,(R Z4972 u93 93),Z515,Z515⟩,⟨(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R Z5551 u93 93) u109 109),(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R (R Z1813 u67 67) u97 97) u103 103)⟩,⟨(R u121 Z2958 121),Z6424,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z4225,(R (R Z7484 u108 108) u116 116),Z4225,Z4225⟩⟩,⟨⟨Z758,Z5203,Z758,Z758⟩,⟨Z2055,(R (R Z5659 u102 102) u117 117),Z2055,Z2055⟩,⟨Z3335,(R (R Z6727 u70 70) u108 108),Z3335,Z3335⟩,⟨(R u69 Z4480 69),(R (R Z7734 u28 28) u92 92),(R u69 Z4480 69),(R u69 Z4480 69)⟩⟩,⟨⟨Z1088,(R (R Z5332 u93 93) u109 109),Z1088,Z1088⟩,⟨Z2415,(R Z5789 u109 109),Z2415,Z2415⟩,⟨Z3579,(R (R (R Z6891 u28 28) u70 70) u92 92),Z3579,Z3579⟩,Z4739⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4882 u109 109) u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1560,Z5476,Z1560,Z1560⟩,⟨(R (R Z2821 u102 102) u117 117),(R (R (R Z6064 u28 28) u70 70) u92 92),(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩,⟨Z3881,(R Z7298 u77 77),Z3881,Z3881⟩⟩,⟨⟨Z557,Z4993,Z557,Z557⟩,⟨Z1835,(R (R Z5585 u93 93) u127 127),Z1835,Z1835⟩,⟨(R u57 Z3033 57),(R Z6492 u85 85),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R (R u69 Z4284 69) u109 109),(R (R Z7572 u85 85) u101 101),(R (R u69 Z4284 69) u109 109),(R (R u69 Z4284 69) u109 109)⟩⟩,⟨⟨(R (R Z805 u72 72) u79 79),(R (R Z5234 u93 93) u127 127),(R (R Z805 u72 72) u79 79),(R (R Z805 u72 72) u79 79)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R Z5686 u109 109) u127 127),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3388,(R (R Z6767 u77 77) u85 85),Z3388,Z3388⟩,⟨(R (R (R u69 Z4540 69) u102 102) u117 117),(R (R (R Z7759 u28 28) u92 92) u108 108),(R (R (R u69 Z4540 69) u102 102) u117 117),(R (R (R u69 Z4540 69) u102 102) u117 117)⟩⟩,⟨⟨(R u7 Z1146 7),(R Z5355 u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2463,Z5808,Z2463,Z2463⟩,⟨Z3620,(R (R Z6953 u70 70) u101 101),Z3620,Z3620⟩,Z4787⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4928,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5498 u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),(R Z6220 u108 108),(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,⟨(R u69 Z4024 69),(R (R (R Z7359 u28 28) u77 77) u92 92),(R u69 Z4024 69),(R u69 Z4024 69)⟩⟩,⟨⟨Z615,(R Z5010 u102 102),Z615,Z615⟩,⟨Z1888,(R (R Z5604 u102 102) u117 117),Z1888,Z1888⟩,⟨(R (R (R Z3120 u92 92) u108 108) u122 122),Z6572,(R (R (R Z3120 u92 92) u108 108) u122 122),(R (R (R Z3120 u92 92) u108 108) u122 122)⟩,⟨(R u69 Z4364 69),Z7626,(R u69 Z4364 69),(R u69 Z4364 69)⟩⟩,⟨⟨(R u84 Z901 84),(R (R Z5264 u102 102) u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z2240 u108 108),(R Z5706 u127 127),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3470,(R Z6814 u108 108),Z3470,Z3470⟩,⟨(R (R u69 Z4632 69) u109 109),Z7788,(R (R u69 Z4632 69) u109 109),(R (R u69 Z4632 69) u109 109)⟩⟩,⟨⟨Z1235,Z5383,Z1235,Z1235⟩,⟨(R u57 Z2524 57),(R (R Z5831 u109 109) u127 127),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3690,(R (R Z7003 u70 70) u101 101),Z3690,Z3690⟩,(R Z4809 u117 117)⟩⟩,⟨⟨⟨(R u1 Z398 1),Z4953,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1724,(R (R Z5521 u93 93) u102 102),Z1724,Z1724⟩,⟨Z2924,(R (R Z6312 u28 28) u92 92),Z2924,Z2924⟩,⟨(R u69 Z4096 69),(R Z7423 u85 85),(R u69 Z4096 69),(R u69 Z4096 69)⟩⟩,⟨⟨Z690,(R Z5038 u117 117),Z690,Z690⟩,⟨(R u7 Z1990 7),Z5633,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3302 126),(R (R Z6660 u101 101) u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩,⟨(R (R (R u69 Z4420 69) u93 93) u127 127),(R Z7668 u85 85),(R (R (R u69 Z4420 69) u93 93) u127 127),(R (R (R u69 Z4420 69) u93 93) u127 127)⟩⟩,⟨⟨(R (R (R u84 Z1018 84) u92 92) u116 116),(R Z5303 u117 117),(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨(R u46 Z2299 46),(R Z5733 u102 102),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3522,(R Z6850 u101 101),Z3522,Z3522⟩,⟨(R u69 Z4688 69),(R Z7841 u101 101),(R u69 Z4688 69),(R u69 Z4688 69)⟩⟩,⟨⟨(R Z1339 u122 122),(R Z5422 u93 93),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2613,Z5860,Z2613,Z2613⟩,⟨Z3780,(R Z7078 u108 108),Z3780,Z3780⟩,Z4835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4870,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u126 Z1541 126),Z5448,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2677,(R Z6008 u101 101),Z2677,Z2677⟩,⟨Z3841,(R (R Z7236 u85 85) u116 116),Z3841,Z3841⟩⟩,⟨⟨(R (R (R Z540 u67 67) u73 73) u79 79),(R (R Z4978 u93 93) u127 127),(R (R (R Z540 u67 67) u73 73) u79 79),(R (R (R Z540 u67 67) u73 73) u79 79)⟩,⟨Z1818,(R (R Z5560 u93 93) u109 109),Z1818,Z1818⟩,⟨(R u121 Z2962 121),Z6440,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R u69 Z4240 69) u117 117),(R (R Z7506 u85 85) u101 101),(R (R u69 Z4240 69) u117 117),(R (R u69 Z4240 69) u117 117)⟩⟩,⟨⟨Z774,Z5210,Z774,Z774⟩,⟨(R (R (R Z2079 u72 72) u102 102) u103 103),(R Z5672 u109 109),(R (R (R Z2079 u72 72) u102 102) u103 103),(R (R (R Z2079 u72 72) u102 102) u103 103)⟩,⟨Z3352,Z6741,Z3352,Z3352⟩,⟨(R u69 Z4496 69),(R (R (R Z7739 u28 28) u92 92) u116 116),(R u69 Z4496 69),(R u69 Z4496 69)⟩⟩,⟨⟨(R Z1124 u85 85),(R (R Z5339 u93 93) u127 127),(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨Z2425,(R Z5793 u109 109),Z2425,Z2425⟩,⟨Z3594,(R (R Z6918 u70 70) u77 77),Z3594,Z3594⟩,(R Z4747 u117 117)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4887,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1569,(R Z5482 u109 109),Z1569,Z1569⟩,⟨Z2828,(R Z6084 u70 70),Z2828,Z2828⟩,⟨Z3886,(R (R Z7314 u77 77) u101 101),Z3886,Z3886⟩⟩,⟨⟨Z573,Z4997,Z573,Z573⟩,⟨Z1839,(R Z5590 u109 109),Z1839,Z1839⟩,⟨(R u121 Z3048 121),(R Z6512 u101 101),(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R u69 Z4304 69),(R (R Z7588 u28 28) u92 92),(R u69 Z4304 69),(R u69 Z4304 69)⟩⟩,⟨⟨(R (R Z809 u72 72) u79 79),(R Z5239 u109 109),(R (R Z809 u72 72) u79 79),(R (R Z809 u72 72) u79 79)⟩,⟨Z2196,(R Z5692 u127 127),Z2196,Z2196⟩,⟨Z3417,(R Z6772 u77 77),Z3417,Z3417⟩,⟨(R Z4589 u109 109),(R (R (R Z7765 u28 28) u92 92) u108 108),(R Z4589 u109 109),(R Z4589 u109 109)⟩⟩,⟨⟨Z1191,Z5361,Z1191,Z1191⟩,⟨Z2489,(R Z5817 u109 109),Z2489,Z2489⟩,⟨Z3644,(R (R Z6973 u70 70) u85 85),Z3644,Z3644⟩,Z4792⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z4936 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1654 u92 92),(R Z5507 u127 127),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),(R Z6244 u77 77),(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩,⟨(R u69 Z4040 69),(R (R Z7366 u77 77) u108 108),(R u69 Z4040 69),(R u69 Z4040 69)⟩⟩,⟨⟨(R Z623 u5 5),Z5024,(R Z623 u5 5),(R Z623 u5 5)⟩,⟨(R Z1897 u5 5),Z5618,(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨(R u126 Z3197 126),(R Z6588 u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩,⟨(R (R Z4377 u93 93) u102 102),(R (R Z7641 u85 85) u116 116),(R (R Z4377 u93 93) u102 102),(R (R Z4377 u93 93) u102 102)⟩⟩,⟨⟨(R (R Z915 u66 66) u81 81),Z5280,(R (R Z915 u66 66) u81 81),(R (R Z915 u66 66) u81 81)⟩,⟨Z2249,(R Z5719 u102 102),Z2249,Z2249⟩,⟨Z3489,(R Z6820 u85 85),Z3489,Z3489⟩,⟨(R (R u69 Z4640 69) u109 109),(R Z7799 u108 108),(R (R u69 Z4640 69) u109 109),(R (R u69 Z4640 69) u109 109)⟩⟩,⟨⟨(R u57 Z1248 57),(R Z5391 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2564,(R Z5835 u109 109),Z2564,Z2564⟩,⟨Z3703,(R Z7021 u70 70),Z3703,Z3703⟩,(R Z4813 u93 93)⟩⟩,⟨⟨⟨Z452,(R Z4958 u109 109),Z452,Z452⟩,⟨(R u106 Z1752 106),(R Z5526 u93 93),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2928,(R Z6336 u108 108),Z2928,Z2928⟩,⟨(R u69 Z4112 69),(R (R (R Z7447 u28 28) u92 92) u101 101),(R u69 Z4112 69),(R u69 Z4112 69)⟩⟩,⟨⟨(R (R (R Z703 u70 70) u77 77) u110 110),(R Z5043 u117 117),(R (R (R Z703 u70 70) u77 77) u110 110),(R (R (R Z703 u70 70) u77 77) u110 110)⟩,⟨(R u7 Z1996 7),(R Z5637 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3306 126),(R Z6676 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩,⟨(R (R u69 Z4440 69) u109 109),(R (R Z7677 u85 85) u101 101),(R (R u69 Z4440 69) u109 109),(R (R u69 Z4440 69) u109 109)⟩⟩,⟨⟨Z1032,(R Z5307 u117 117),Z1032,Z1032⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R Z5737 u102 102) u127 127),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3545,(R Z6863 u101 101),Z3545,Z3545⟩,⟨(R u69 Z4704 69),(R (R Z7849 u108 108) u116 116),(R u69 Z4704 69),(R u69 Z4704 69)⟩⟩,⟨⟨(R Z1363 u28 28),(R (R Z5427 u93 93) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2632,(R (R Z5865 u117 117) u127 127),Z2632,Z2632⟩,⟨Z3787,(R (R (R Z7131 u28 28) u92 92) u101 101),Z3787,Z3787⟩,Z4840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4874,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u126 Z1546 126),(R Z5453 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2735,(R Z6024 u116 116),Z2735,Z2735⟩,⟨Z3860,(R (R (R Z7251 u28 28) u92 92) u101 101),Z3860,Z3860⟩⟩,⟨⟨(R (R (R Z545 u67 67) u73 73) u79 79),(R Z4983 u109 109),(R (R (R Z545 u67 67) u73 73) u79 79),(R (R (R Z545 u67 67) u73 73) u79 79)⟩,⟨Z1823,(R (R (R Z5565 u93 93) u109 109) u127 127),Z1823,Z1823⟩,⟨(R u57 Z3019 57),(R (R (R Z6456 u28 28) u85 85) u92 92),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R (R u69 Z4252 69) u127 127),(R Z7520 u116 116),(R (R u69 Z4252 69) u127 127),(R (R u69 Z4252 69) u127 127)⟩⟩,⟨⟨Z780,(R Z5222 u93 93),Z780,Z780⟩,⟨(R u57 Z2095 57),(R Z5676 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3372,(R Z6752 u85 85),Z3372,Z3372⟩,⟨(R (R u69 Z4512 69) u127 127),(R (R (R Z7748 u28 28) u92 92) u101 101),(R (R u69 Z4512 69) u127 127),(R (R u69 Z4512 69) u127 127)⟩⟩,⟨⟨(R Z1128 u70 70),(R Z5344 u109 109),(R Z1128 u70 70),(R Z1128 u70 70)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),(R Z5798 u117 117),(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,⟨Z3610,(R (R Z6923 u70 70) u77 77),Z3610,Z3610⟩,Z4772⟩⟩,⟨⟨⟨Z267,Z4895,Z267,Z267⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5486 u109 109),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2833,(R Z6172 u77 77),Z2833,Z2833⟩,⟨(R u69 Z3984 69),(R (R Z7332 u77 77) u85 85),(R u69 Z3984 69),(R u69 Z3984 69)⟩⟩,⟨⟨(R Z594 u108 108),(R Z5001 u127 127),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1857,Z5595,Z1857,Z1857⟩,⟨(R Z3069 u127 127),Z6532,(R Z3069 u127 127),(R Z3069 u127 127)⟩,⟨(R (R u69 Z4316 69) u93 93),(R (R (R Z7595 u28 28) u92 92) u116 116),(R (R u69 Z4316 69) u93 93),(R (R u69 Z4316 69) u93 93)⟩⟩,⟨⟨Z864,(R Z5246 u127 127),Z864,Z864⟩,⟨Z2226,(R Z5697 u127 127),Z2226,Z2226⟩,⟨Z3428,(R (R Z6783 u28 28) u92 92),Z3428,Z3428⟩,⟨Z4601,(R Z7770 u101 101),Z4601,Z4601⟩⟩,⟨⟨(R Z1203 u20 20),(R Z5366 u102 102),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2503 u108 108) u110 110),(R (R Z5822 u109 109) u127 127),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3651,(R (R Z6981 u70 70) u85 85),Z3651,Z3651⟩,Z4797⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z4941 u102 102),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u1 Z1663 1),(R Z5512 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2885,(R Z6268 u77 77),Z2885,Z2885⟩,⟨(R u69 Z4060 69),(R (R Z7377 u77 77) u101 101),(R u69 Z4060 69),(R u69 Z4060 69)⟩⟩,⟨⟨Z654,(R Z5029 u109 109),Z654,Z654⟩,⟨(R u46 Z1929 46),Z5622,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u126 Z3208 126),(R Z6616 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩,⟨(R (R (R u69 Z4392 69) u93 93) u109 109),(R (R (R (R Z7648 u28 28) u85 85) u92 92) u108 108),(R (R (R u69 Z4392 69) u93 93) u109 109),(R (R (R u69 Z4392 69) u93 93) u109 109)⟩⟩,⟨⟨(R Z942 u20 20),(R (R Z5288 u109 109) u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2259,(R (R Z5724 u102 102) u127 127),Z2259,Z2259⟩,⟨Z3500,(R Z6828 u85 85),Z3500,Z3500⟩,⟨(R u69 Z4656 69),(R Z7822 u101 101),(R u69 Z4656 69),(R u69 Z4656 69)⟩⟩,⟨⟨Z1288,Z5397,Z1288,Z1288⟩,⟨(R (R Z2585 u54 54) u58 58),Z5844,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3742,(R (R Z7043 u28 28) u92 92),Z3742,Z3742⟩,(R (R Z4818 u93 93) u109 109)⟩⟩,⟨⟨⟨(R u106 Z482 106),Z4963,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1773,(R (R Z5533 u93 93) u102 102),Z1773,Z1773⟩,⟨(R u57 Z2941 57),Z6360,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4197 u93 93),(R Z7455 u101 101),(R Z4197 u93 93),(R Z4197 u93 93)⟩⟩,⟨⟨(R u7 Z713 7),(R Z5050 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z2033,(R Z5643 u117 117),Z2033,Z2033⟩,⟨Z3321,(R Z6692 u108 108),Z3321,Z3321⟩,⟨(R (R u69 Z4456 69) u117 117),(R (R (R Z7691 u28 28) u92 92) u101 101),(R (R u69 Z4456 69) u117 117),(R (R u69 Z4456 69) u117 117)⟩⟩,⟨⟨(R Z1044 u5 5),Z5315,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z5742 u102 102) u127 127),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3563,(R Z6867 u116 116),Z3563,Z3563⟩,(R (R u69 Z4716 69) u117 117)⟩,⟨⟨Z1384,Z5431,Z1384,Z1384⟩,⟨(R Z2660 u116 116),(R Z5869 u117 117),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3805,(R Z7141 u108 108),Z3805,Z3805⟩,Z4847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4853 u102 102),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1392 u92 92),(R Z5439 u117 117),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2665,(R Z5968 u77 77),Z2665,Z2665⟩,⟨Z3827,(R Z7198 u108 108),Z3827,Z3827⟩⟩,⟨⟨Z499,(R (R Z4968 u93 93) u102 102),Z499,Z499⟩,⟨Z1790,(R (R (R Z5538 u93 93) u102 102) u117 117),Z1790,Z1790⟩,⟨(R u121 Z2955 121),Z6408,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R u69 Z4220 69),(R Z7468 u101 101),(R u69 Z4220 69),(R u69 Z4220 69)⟩⟩,⟨⟨(R u7 Z722 7),(R Z5194 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z2052,(R (R Z5655 u102 102) u109 109),Z2052,Z2052⟩,⟨Z3327,(R Z6714 u70 70),Z3327,Z3327⟩,⟨(R (R u69 Z4468 69) u127 127),Z7717,(R (R u69 Z4468 69) u127 127),(R (R u69 Z4468 69) u127 127)⟩⟩,⟨⟨Z1077,(R Z5327 u93 93),Z1077,Z1077⟩,⟨Z2404,(R Z5750 u102 102),Z2404,Z2404⟩,⟨Z3572,(R Z6876 u116 116),Z3572,Z3572⟩,Z4734⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4879 u109 109) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1556,(R (R Z5460 u102 102) u117 117),Z1556,Z1556⟩,⟨(R u126 Z2809 126),(R Z6052 u70 70),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3868,(R Z7263 u116 116),Z3868,Z3868⟩⟩,⟨⟨Z551,Z4989,Z551,Z551⟩,⟨Z1828,(R (R Z5580 u93 93) u127 127),Z1828,Z1828⟩,⟨(R u57 Z3030 57),(R (R Z6480 u85 85) u108 108),(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R Z4269 u102 102),(R Z7533 u101 101),(R Z4269 u102 102),(R Z4269 u102 102)⟩⟩,⟨⟨Z797,(R Z5230 u93 93),Z797,Z797⟩,⟨(R u106 Z2171 106),(R Z5681 u109 109),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3384,(R Z6760 u108 108),Z3384,Z3384⟩,⟨(R (R u69 Z4532 69) u102 102),(R (R (R (R Z7755 u28 28) u92 92) u101 101) u108 108),(R (R u69 Z4532 69) u102 102),(R (R u69 Z4532 69) u102 102)⟩⟩,⟨⟨(R u7 Z1141 7),(R Z5351 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u46 Z2458 46),Z5804,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3616,(R Z6937 u70 70),Z3616,Z3616⟩,(R Z4783 u127 127)⟩⟩,⟨⟨⟨(R u7 Z303 7),(R Z4923 u93 93),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1614,Z5491,Z1614,Z1614⟩,⟨Z2842,Z6200,Z2842,Z2842⟩,⟨(R (R u69 Z4008 69) u102 102),(R (R (R Z7353 u28 28) u77 77) u92 92),(R (R u69 Z4008 69) u102 102),(R (R u69 Z4008 69) u102 102)⟩⟩,⟨⟨Z603,(R Z5007 u102 102),Z603,Z603⟩,⟨Z1874,(R Z5601 u102 102),Z1874,Z1874⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z6560 u28 28) u92 92),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨(R u69 Z4352 69),Z7617,(R u69 Z4352 69),(R u69 Z4352 69)⟩⟩,⟨⟨Z884,(R (R Z5260 u102 102) u109 109),Z884,Z884⟩,⟨(R Z2237 u108 108),(R Z5702 u117 117),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3445,Z6810,Z3445,Z3445⟩,⟨(R Z4621 u109 109),(R (R Z7785 u101 101) u116 116),(R Z4621 u109 109),(R Z4621 u109 109)⟩⟩,⟨⟨Z1223,(R Z5371 u102 102),Z1223,Z1223⟩,⟨(R u57 Z2512 57),(R (R Z5828 u109 109) u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3668,(R (R (R (R Z6997 u28 28) u70 70) u92 92) u108 108),Z3668,Z3668⟩,(R Z4802 u102 102)⟩⟩,⟨⟨⟨(R u1 Z389 1),Z4950,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1712,(R (R Z5517 u93 93) u117 117),Z1712,Z1712⟩,⟨(R (R Z2904 u54 54) u64 64),Z6300,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,⟨(R (R u69 Z4080 69) u102 102),(R (R (R Z7393 u77 77) u108 108) u116 116),(R (R u69 Z4080 69) u102 102),(R (R u69 Z4080 69) u102 102)⟩⟩,⟨⟨Z663,(R (R Z5035 u109 109) u127 127),Z663,Z663⟩,⟨(R u7 Z1984 7),(R Z5629 u109 109),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6648 u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,⟨(R (R (R u69 Z4408 69) u93 93) u117 117),(R (R Z7658 u85 85) u116 116),(R (R (R u69 Z4408 69) u93 93) u117 117),(R (R (R u69 Z4408 69) u93 93) u117 117)⟩⟩,⟨⟨(R u84 Z999 84),(R Z5297 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z2264 u42 42),(R (R Z5729 u102 102) u109 109),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3517,(R (R (R Z6844 u28 28) u92 92) u108 108),Z3517,Z3517⟩,⟨(R u69 Z4676 69),Z7831,(R u69 Z4676 69),(R u69 Z4676 69)⟩⟩,⟨⟨(R (R Z1336 u92 92) u122 122),(R Z5418 u93 93),(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨(R (R Z2610 u116 116) u122 122),Z5854,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3775,(R (R Z7064 u77 77) u108 108),Z3775,Z3775⟩,Z4831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4858 u102 102) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5443 u102 102),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2671,(R (R Z5992 u28 28) u92 92),Z2671,Z2671⟩,⟨Z3833,(R Z7229 u85 85),Z3833,Z3833⟩⟩,⟨⟨Z518,(R Z4973 u93 93),Z518,Z518⟩,⟨(R (R (R Z1814 u67 67) u97 97) u103 103),(R Z5554 u93 93),(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R (R Z1814 u67 67) u97 97) u103 103)⟩,⟨(R u121 Z2959 121),(R Z6428 u101 101),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R u69 Z4228 69),(R Z7486 u116 116),(R u69 Z4228 69),(R u69 Z4228 69)⟩⟩,⟨⟨Z764,(R Z5207 u127 127),Z764,Z764⟩,⟨Z2073,(R Z5660 u102 102),Z2073,Z2073⟩,⟨Z3339,Z6731,Z3339,Z3339⟩,⟨(R (R u69 Z4484 69) u109 109),(R (R (R Z7735 u28 28) u92 92) u101 101),(R (R u69 Z4484 69) u109 109),(R (R u69 Z4484 69) u109 109)⟩⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z5334 u93 93),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2418,(R Z5790 u109 109),Z2418,Z2418⟩,⟨Z3589,(R Z6892 u70 70),Z3589,Z3589⟩,Z4742⟩⟩,⟨⟨⟨Z163,Z4883,Z163,Z163⟩,⟨Z1563,(R Z5477 u117 117),Z1563,Z1563⟩,⟨Z2825,(R Z6068 u70 70),Z2825,Z2825⟩,⟨Z3882,(R (R Z7303 u77 77) u108 108),Z3882,Z3882⟩⟩,⟨⟨Z559,(R Z4994 u109 109),Z559,Z559⟩,⟨Z1836,(R (R Z5586 u93 93) u127 127),Z1836,Z1836⟩,⟨(R u57 Z3034 57),(R (R Z6496 u28 28) u92 92),(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R u69 Z4292 69),(R Z7577 u85 85),(R u69 Z4292 69),(R u69 Z4292 69)⟩⟩,⟨⟨(R (R Z806 u72 72) u79 79),Z5235,(R (R Z806 u72 72) u79 79),(R (R Z806 u72 72) u79 79)⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),Z5687,(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨Z3390,(R (R (R Z6769 u28 28) u77 77) u92 92),Z3390,Z3390⟩,⟨(R (R u69 Z4544 69) u102 102),(R (R (R Z7761 u28 28) u92 92) u116 116),(R (R u69 Z4544 69) u102 102),(R (R u69 Z4544 69) u102 102)⟩⟩,⟨⟨(R u7 Z1148 7),Z5356,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u46 Z2467 46),(R Z5810 u127 127),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3633,(R (R Z6957 u70 70) u116 116),Z3633,Z3633⟩,(R Z4788 u102 102)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4929 u109 109),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1640,(R Z5499 u117 117),Z1640,Z1640⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6224,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,⟨(R u69 Z4028 69),(R (R (R (R Z7360 u28 28) u77 77) u92 92) u116 116),(R u69 Z4028 69),(R u69 Z4028 69)⟩⟩,⟨⟨Z618,(R (R Z5011 u102 102) u127 127),Z618,Z618⟩,⟨(R Z1893 u5 5),(R Z5605 u102 102),(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨(R (R (R (R Z3121 u92 92) u108 108) u116 116) u122 122),Z6576,(R (R (R (R Z3121 u92 92) u108 108) u116 116) u122 122),(R (R (R (R Z3121 u92 92) u108 108) u116 116) u122 122)⟩,⟨(R (R u69 Z4368 69) u127 127),Z7631,(R (R u69 Z4368 69) u127 127),(R (R u69 Z4368 69) u127 127)⟩⟩,⟨⟨(R u84 Z903 84),(R (R Z5267 u102 102) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z2241,(R Z5707 u127 127),Z2241,Z2241⟩,⟨Z3471,Z6815,Z3471,Z3471⟩,⟨(R (R Z4633 u109 109) u117 117),(R Z7791 u108 108),(R (R Z4633 u109 109) u117 117),(R (R Z4633 u109 109) u117 117)⟩⟩,⟨⟨(R u57 Z1239 57),Z5384,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2535 121),(R (R Z5832 u109 109) u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3691,(R (R Z7005 u70 70) u108 108),Z3691,Z3691⟩,Z4810⟩⟩,⟨⟨⟨Z440,Z4954,Z440,Z440⟩,⟨Z1728,(R Z5523 u93 93),Z1728,Z1728⟩,⟨(R Z2925 u116 116),Z6316,(R Z2925 u116 116),(R Z2925 u116 116)⟩,⟨(R u69 Z4100 69),(R Z7438 u101 101),(R u69 Z4100 69),(R u69 Z4100 69)⟩⟩,⟨⟨(R (R (R Z700 u70 70) u77 77) u110 110),Z5039,(R (R (R Z700 u70 70) u77 77) u110 110),(R (R (R Z700 u70 70) u77 77) u110 110)⟩,⟨(R u7 Z1992 7),(R Z5634 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3303 126),(R Z6664 u101 101),(R u126 Z3303 126),(R u126 Z3303 126)⟩,⟨(R u69 Z4424 69),(R (R Z7671 u85 85) u116 116),(R u69 Z4424 69),(R u69 Z4424 69)⟩⟩,⟨⟨(R (R (R u84 Z1020 84) u92 92) u116 116),Z5304,(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨(R u46 Z2302 46),(R (R Z5734 u102 102) u117 117),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3524,Z6855,Z3524,Z3524⟩,⟨(R (R u69 Z4692 69) u127 127),(R (R Z7842 u101 101) u116 116),(R (R u69 Z4692 69) u127 127),(R (R u69 Z4692 69) u127 127)⟩⟩,⟨⟨(R (R Z1340 u92 92) u122 122),(R (R Z5423 u93 93) u109 109),(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨Z2619,(R Z5861 u127 127),Z2619,Z2619⟩,⟨Z3783,(R (R (R Z7108 u28 28) u85 85) u92 92),Z3783,Z3783⟩,Z4836⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4871,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u126 Z1542 126),(R Z5450 u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2678,Z6012,Z2678,Z2678⟩,⟨Z3854,(R (R Z7238 u28 28) u92 92),Z3854,Z3854⟩⟩,⟨⟨(R (R (R Z541 u67 67) u73 73) u79 79),Z4979,(R (R (R Z541 u67 67) u73 73) u79 79),(R (R (R Z541 u67 67) u73 73) u79 79)⟩,⟨Z1819,(R (R Z5561 u93 93) u109 109),Z1819,Z1819⟩,⟨(R u121 Z2963 121),(R Z6444 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R u69 Z4244 69),(R (R Z7510 u85 85) u116 116),(R u69 Z4244 69),(R u69 Z4244 69)⟩⟩,⟨⟨Z775,(R Z5214 u109 109),Z775,Z775⟩,⟨(R (R (R Z2080 u72 72) u102 102) u103 103),Z5673,(R (R (R Z2080 u72 72) u102 102) u103 103),(R (R (R Z2080 u72 72) u102 102) u103 103)⟩,⟨Z3353,(R Z6742 u101 101),Z3353,Z3353⟩,⟨(R (R u69 Z4500 69) u117 117),(R (R Z7740 u28 28) u92 92),(R (R u69 Z4500 69) u117 117),(R (R u69 Z4500 69) u117 117)⟩⟩,⟨⟨(R (R Z1125 u70 70) u85 85),Z5340,(R (R Z1125 u70 70) u85 85),(R (R Z1125 u70 70) u85 85)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u109 109),(R (R Z5795 u109 109) u127 127),(R (R (R Z2449 u79 79) u103 103) u109 109),(R (R (R Z2449 u79 79) u103 103) u109 109)⟩,⟨Z3596,(R (R (R Z6920 u70 70) u77 77) u85 85),Z3596,Z3596⟩,Z4749⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R Z4888 u127 127),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z1574,(R Z5483 u109 109),Z1574,Z1574⟩,⟨Z2829,(R Z6092 u70 70),Z2829,Z2829⟩,⟨(R (R u69 Z3930 69) u102 102),(R Z7323 u77 77),(R (R u69 Z3930 69) u102 102),(R (R u69 Z3930 69) u102 102)⟩⟩,⟨⟨Z574,(R Z4998 u117 117),Z574,Z574⟩,⟨Z1845,Z5591,Z1845,Z1845⟩,⟨(R u121 Z3058 121),Z6516,(R u121 Z3058 121),(R u121 Z3058 121)⟩,⟨(R u69 Z4308 69),(R (R Z7590 u28 28) u92 92),(R u69 Z4308 69),(R u69 Z4308 69)⟩⟩,⟨⟨(R u1 Z814 1),Z5241,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2198,Z5693,Z2198,Z2198⟩,⟨Z3422,(R (R Z6773 u77 77) u101 101),Z3422,Z3422⟩,⟨(R (R u69 Z4592 69) u109 109),(R (R (R Z7766 u28 28) u92 92) u116 116),(R (R u69 Z4592 69) u109 109),(R (R u69 Z4592 69) u109 109)⟩⟩,⟨⟨Z1197,(R Z5362 u127 127),Z1197,Z1197⟩,⟨Z2490,(R Z5818 u109 109),Z2490,Z2490⟩,⟨Z3645,(R (R Z6975 u70 70) u85 85),Z3645,Z3645⟩,Z4793⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4937,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1655 u92 92),(R Z5508 u127 127),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R Z6248 u77 77) u85 85),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127)⟩,⟨(R u69 Z4044 69),(R Z7367 u77 77),(R u69 Z4044 69),(R u69 Z4044 69)⟩⟩,⟨⟨(R Z625 u5 5),(R Z5025 u117 117),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z1925,Z5619,Z1925,Z1925⟩,⟨(R u126 Z3199 126),Z6592,(R u126 Z3199 126),(R u126 Z3199 126)⟩,⟨(R (R (R u69 Z4380 69) u93 93) u102 102),(R Z7642 u85 85),(R (R (R u69 Z4380 69) u93 93) u102 102),(R (R (R u69 Z4380 69) u93 93) u102 102)⟩⟩,⟨⟨Z917,(R Z5284 u127 127),Z917,Z917⟩,⟨Z2250,(R Z5720 u102 102),Z2250,Z2250⟩,⟨Z3491,(R Z6822 u85 85),Z3491,Z3491⟩,⟨(R (R u69 Z4644 69) u109 109),(R Z7801 u116 116),(R (R u69 Z4644 69) u109 109),(R (R u69 Z4644 69) u109 109)⟩⟩,⟨⟨(R u57 Z1254 57),(R (R Z5393 u109 109) u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2576,(R (R Z5836 u109 109) u127 127),Z2576,Z2576⟩,⟨Z3716,(R (R (R Z7023 u70 70) u101 101) u108 108),Z3716,Z3716⟩,(R Z4814 u93 93)⟩⟩,⟨⟨⟨(R Z462 u42 42),Z4959,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u102 102),(R (R Z5528 u93 93) u117 117),(R (R (R Z1761 u66 66) u97 97) u102 102),(R (R (R Z1761 u66 66) u97 97) u102 102)⟩,⟨(R Z2929 u116 116),Z6340,(R Z2929 u116 116),(R Z2929 u116 116)⟩,⟨(R u69 Z4116 69),(R (R (R Z7449 u28 28) u92 92) u108 108),(R u69 Z4116 69),(R u69 Z4116 69)⟩⟩,⟨⟨(R (R Z704 u70 70) u110 110),(R Z5046 u127 127),(R (R Z704 u70 70) u110 110),(R (R Z704 u70 70) u110 110)⟩,⟨(R u7 Z1997 7),(R Z5639 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3318,Z6680,Z3318,Z3318⟩,⟨(R u69 Z4444 69),(R Z7681 u85 85),(R u69 Z4444 69),(R u69 Z4444 69)⟩⟩,⟨⟨Z1034,(R (R Z5309 u117 117) u127 127),Z1034,Z1034⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5738 u102 102),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3546,Z6864,Z3546,Z3546⟩,⟨(R (R u69 Z4708 69) u127 127),(R (R Z7851 u108 108) u116 116),(R (R u69 Z4708 69) u127 127),(R (R u69 Z4708 69) u127 127)⟩⟩,⟨⟨(R Z1364 u28 28),(R Z5428 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2634,Z5866,Z2634,Z2634⟩,⟨Z3789,(R (R Z7132 u28 28) u92 92),Z3789,Z3789⟩,(R Z4841 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z4875 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1547 u93 93),(R Z5455 u102 102),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2738,Z6028,Z2738,Z2738⟩,⟨Z3861,(R (R (R Z7253 u28 28) u92 92) u108 108),Z3861,Z3861⟩⟩,⟨⟨Z546,Z4984,Z546,Z546⟩,⟨Z1824,(R (R Z5571 u93 93) u127 127),Z1824,Z1824⟩,⟨(R u57 Z3020 57),(R Z6460 u85 85),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R u69 Z4256 69),(R (R Z7522 u28 28) u92 92),(R u69 Z4256 69),(R u69 Z4256 69)⟩⟩,⟨⟨Z782,(R Z5223 u93 93),Z782,Z782⟩,⟨(R u57 Z2097 57),Z5677,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3373,(R (R Z6754 u28 28) u92 92),Z3373,Z3373⟩,⟨(R (R u69 Z4520 69) u102 102),(R (R (R Z7750 u28 28) u92 92) u108 108),(R (R u69 Z4520 69) u102 102),(R (R u69 Z4520 69) u102 102)⟩⟩,⟨⟨(R u7 Z1132 7),Z5345,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),Z5799,(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127)⟩,⟨Z3611,(R (R (R Z6926 u70 70) u77 77) u101 101),Z3611,Z3611⟩,Z4775⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z4899 u117 117),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),(R (R Z5487 u109 109) u127 127),(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127)⟩,⟨Z2834,Z6176,Z2834,Z2834⟩,⟨Z3985,(R (R (R (R Z7333 u28 28) u77 77) u85 85) u92 92),Z3985,Z3985⟩⟩,⟨⟨(R (R Z596 u92 92) u108 108),(R Z5003 u102 102),(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨(R (R Z1865 u108 108) u116 116),Z5596,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z3071,(R (R Z6536 u28 28) u92 92),Z3071,Z3071⟩,⟨(R u69 Z4320 69),(R (R Z7596 u28 28) u92 92),(R u69 Z4320 69),(R u69 Z4320 69)⟩⟩,⟨⟨Z871,Z5249,Z871,Z871⟩,⟨Z2228,(R Z5698 u117 117),Z2228,Z2228⟩,⟨Z3430,(R Z6787 u101 101),Z3430,Z3430⟩,⟨(R u69 Z4604 69),(R Z7776 u101 101),(R u69 Z4604 69),(R u69 Z4604 69)⟩⟩,⟨⟨(R Z1205 u20 20),(R Z5367 u102 102),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2504 u110 110),(R (R Z5824 u109 109) u117 117),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3656,(R Z6984 u70 70),Z3656,Z3656⟩,(R Z4798 u127 127)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4943,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u1 Z1666 1),(R (R Z5513 u93 93) u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2888,(R (R Z6272 u77 77) u101 101),Z2888,Z2888⟩,⟨(R u69 Z4064 69),(R Z7382 u77 77),(R u69 Z4064 69),(R u69 Z4064 69)⟩⟩,⟨⟨(R u46 Z656 46),(R Z5030 u109 109),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1931,(R Z5624 u127 127),Z1931,Z1931⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R Z6632 u101 101),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩,⟨(R (R u69 Z4396 69) u93 93),(R (R (R Z7649 u28 28) u85 85) u92 92),(R (R u69 Z4396 69) u93 93),(R (R u69 Z4396 69) u93 93)⟩⟩,⟨⟨Z943,(R Z5289 u109 109),Z943,Z943⟩,⟨Z2260,(R (R Z5725 u102 102) u109 109),Z2260,Z2260⟩,⟨Z3501,Z6830,Z3501,Z3501⟩,⟨(R (R u69 Z4660 69) u117 117),(R Z7823 u108 108),(R (R u69 Z4660 69) u117 117),(R (R u69 Z4660 69) u117 117)⟩⟩,⟨⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5403,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2586 u54 54) u58 58),Z5845,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3752,(R Z7049 u108 108),Z3752,Z3752⟩,(R (R Z4825 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u106 Z485 106),Z4964,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨Z1779,(R (R (R Z5534 u93 93) u102 102) u109 109),Z1779,Z1779⟩,⟨(R u57 Z2946 57),(R (R Z6364 u28 28) u92 92),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R u69 Z4200 69) u93 93),Z7456,(R (R u69 Z4200 69) u93 93),(R (R u69 Z4200 69) u93 93)⟩⟩,⟨⟨(R u7 Z714 7),(R Z5051 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z2041,Z5644,Z2041,Z2041⟩,⟨Z3322,(R Z6700 u108 108),Z3322,Z3322⟩,⟨Z4457,(R (R Z7694 u28 28) u92 92),Z4457,Z4457⟩⟩,⟨⟨(R Z1046 u5 5),(R Z5319 u109 109),(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5744 u102 102),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3564,Z6868,Z3564,Z3564⟩,(R (R (R u69 Z4720 69) u117 117) u127 127)⟩,⟨⟨(R Z1388 u92 92),(R Z5432 u102 102),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2661 u116 116),(R (R Z5871 u117 117) u127 127),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3806,(R Z7152 u101 101),Z3806,Z3806⟩,(R Z4848 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4855 u102 102) u117 117),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1393,Z5440,Z1393,Z1393⟩,⟨Z2667,Z5972,Z2667,Z2667⟩,⟨Z3828,(R Z7200 u116 116),Z3828,Z3828⟩⟩,⟨⟨Z503,(R Z4970 u93 93),Z503,Z503⟩,⟨Z1791,(R (R Z5539 u93 93) u102 102),Z1791,Z1791⟩,⟨(R u121 Z2956 121),(R (R Z6412 u28 28) u92 92),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4221 u109 109),(R (R Z7477 u101 101) u116 116),(R Z4221 u109 109),(R Z4221 u109 109)⟩⟩,⟨⟨(R u7 Z723 7),(R Z5197 u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z2053,(R Z5656 u102 102),Z2053,Z2053⟩,⟨Z3328,(R Z6722 u70 70),Z3328,Z3328⟩,⟨(R (R u69 Z4472 69) u102 102),(R (R Z7719 u101 101) u108 108),(R (R u69 Z4472 69) u102 102),(R (R u69 Z4472 69) u102 102)⟩⟩,⟨⟨Z1079,(R Z5328 u93 93),Z1079,Z1079⟩,⟨Z2407,(R (R Z5751 u102 102) u127 127),Z2407,Z2407⟩,⟨Z3574,(R (R Z6879 u108 108) u116 116),Z3574,Z3574⟩,Z4735⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4880 u109 109),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1557,(R (R Z5463 u102 102) u127 127),Z1557,Z1557⟩,⟨(R u126 Z2813 126),(R (R Z6056 u70 70) u85 85),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3875,(R Z7283 u108 108),Z3875,Z3875⟩⟩,⟨⟨Z553,(R Z4990 u127 127),Z553,Z553⟩,⟨Z1833,(R (R Z5581 u93 93) u117 117),Z1833,Z1833⟩,⟨(R u57 Z3031 57),(R Z6484 u85 85),(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R (R u69 Z4272 69) u102 102),(R (R Z7553 u101 101) u108 108),(R (R u69 Z4272 69) u102 102),(R (R u69 Z4272 69) u102 102)⟩⟩,⟨⟨Z800,(R (R Z5231 u93 93) u117 117),Z800,Z800⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R Z5684 u109 109),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨Z3385,Z6761,Z3385,Z3385⟩,⟨(R (R u69 Z4536 69) u102 102),(R (R (R Z7756 u28 28) u92 92) u101 101),(R (R u69 Z4536 69) u102 102),(R (R u69 Z4536 69) u102 102)⟩⟩,⟨⟨(R u7 Z1143 7),(R Z5352 u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2459,(R Z5806 u127 127),Z2459,Z2459⟩,⟨Z3617,(R (R Z6940 u70 70) u101 101),Z3617,Z3617⟩,(R Z4785 u93 93)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4925,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5493 u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2843,(R Z6212 u101 101),Z2843,Z2843⟩,⟨(R Z4017 u109 109),(R (R (R (R Z7356 u28 28) u77 77) u92 92) u101 101),(R Z4017 u109 109),(R Z4017 u109 109)⟩⟩,⟨⟨Z609,(R (R Z5008 u102 102) u117 117),Z609,Z609⟩,⟨Z1879,(R Z5602 u102 102),Z1879,Z1879⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z6564 u28 28) u92 92) u116 116),(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩,⟨(R (R u69 Z4356 69) u117 117),(R (R Z7621 u101 101) u116 116),(R (R u69 Z4356 69) u117 117),(R (R u69 Z4356 69) u117 117)⟩⟩,⟨⟨(R Z885 u20 20),(R Z5261 u102 102),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z2238 u108 108),(R (R Z5704 u117 117) u127 127),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3446,Z6811,Z3446,Z3446⟩,⟨(R (R u69 Z4624 69) u109 109),(R Z7786 u101 101),(R (R u69 Z4624 69) u109 109),(R (R u69 Z4624 69) u109 109)⟩⟩,⟨⟨(R u84 Z1226 84),(R (R Z5372 u102 102) u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u57 Z2515 57),(R Z5829 u109 109),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3670,(R (R (R Z6998 u28 28) u70 70) u92 92),Z3670,Z3670⟩,Z4804⟩⟩,⟨⟨⟨(R u1 Z392 1),(R Z4951 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1715,(R Z5519 u93 93),Z1715,Z1715⟩,⟨Z2914,(R Z6304 u85 85),Z2914,Z2914⟩,⟨(R u69 Z4088 69),(R Z7396 u77 77),(R u69 Z4088 69),(R u69 Z4088 69)⟩⟩,⟨⟨(R u46 Z665 46),Z5036,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u7 Z1986 7),(R (R Z5631 u109 109) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6652,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,⟨(R (R u69 Z4412 69) u93 93),(R Z7659 u85 85),(R (R u69 Z4412 69) u93 93),(R (R u69 Z4412 69) u93 93)⟩⟩,⟨⟨(R u84 Z1002 84),(R Z5299 u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u46 Z2296 46),(R (R (R Z5731 u102 102) u109 109) u127 127),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3519,(R (R (R Z6846 u28 28) u92 92) u116 116),Z3519,Z3519⟩,⟨(R (R u69 Z4680 69) u117 117),(R Z7832 u116 116),(R (R u69 Z4680 69) u117 117),(R (R u69 Z4680 69) u117 117)⟩⟩,⟨⟨(R (R Z1337 u92 92) u122 122),(R Z5419 u93 93),(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨(R Z2611 u122 122),Z5855,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3776,(R (R Z7072 u28 28) u92 92),Z3776,Z3776⟩,Z4832⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4868 u109 109),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5445,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2672,Z5996,Z2672,Z2672⟩,⟨Z3835,(R (R Z7232 u85 85) u101 101),Z3835,Z3835⟩⟩,⟨⟨Z519,(R (R Z4975 u93 93) u117 117),Z519,Z519⟩,⟨(R (R Z1815 u67 67) u97 97),(R Z5556 u93 93),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u121 Z2960 121),Z6432,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R u69 Z4232 69),(R Z7503 u85 85),(R u69 Z4232 69),(R u69 Z4232 69)⟩⟩,⟨⟨Z770,(R Z5208 u93 93),Z770,Z770⟩,⟨(R (R Z2077 u102 102) u103 103),(R Z5661 u102 102),(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨Z3341,(R Z6732 u77 77),Z3341,Z3341⟩,⟨(R u69 Z4488 69),(R (R (R Z7737 u28 28) u92 92) u108 108),(R u69 Z4488 69),(R u69 Z4488 69)⟩⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R Z5335 u93 93),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2420,(R Z5791 u109 109),Z2420,Z2420⟩,⟨Z3591,(R (R Z6897 u70 70) u108 108),Z3591,Z3591⟩,Z4744⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4884,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1566,(R Z5480 u127 127),Z1566,Z1566⟩,⟨Z2826,(R Z6076 u70 70),Z2826,Z2826⟩,⟨Z3883,(R (R Z7308 u77 77) u85 85),Z3883,Z3883⟩⟩,⟨⟨Z564,Z4995,Z564,Z564⟩,⟨Z1837,(R Z5587 u102 102),Z1837,Z1837⟩,⟨(R u121 Z3046 121),Z6500,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R u69 Z4296 69),Z7581,(R u69 Z4296 69),(R u69 Z4296 69)⟩⟩,⟨⟨(R Z807 u79 79),(R Z5236 u102 102),(R Z807 u79 79),(R Z807 u79 79)⟩,⟨Z2189,(R Z5689 u117 117),Z2189,Z2189⟩,⟨Z3413,(R Z6770 u77 77),Z3413,Z3413⟩,⟨(R (R u69 Z4548 69) u102 102),(R (R (R Z7763 u28 28) u92 92) u108 108),(R (R u69 Z4548 69) u102 102),(R (R u69 Z4548 69) u102 102)⟩⟩,⟨⟨(R u7 Z1149 7),Z5357,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u46 Z2469 46),(R (R Z5813 u117 117) u127 127),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3641,(R Z6964 u70 70),Z3641,Z3641⟩,Z4790⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4933 u117 117),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z1646,(R Z5502 u127 127),Z1646,Z1646⟩,⟨(R (R (R Z2874 u87 87) u103 103) u117 117),Z6232,(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R (R Z2874 u87 87) u103 103) u117 117)⟩,⟨(R u69 Z4032 69),(R Z7363 u77 77),(R u69 Z4032 69),(R u69 Z4032 69)⟩⟩,⟨⟨(R Z620 u5 5),(R Z5021 u109 109),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R Z1894 u5 5),(R (R Z5607 u102 102) u127 127),(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨(R (R (R (R Z3123 u92 92) u108 108) u116 116) u122 122),(R Z6580 u101 101),(R (R (R (R Z3123 u92 92) u108 108) u116 116) u122 122),(R (R (R (R Z3123 u92 92) u108 108) u116 116) u122 122)⟩,⟨(R (R u69 Z4372 69) u93 93),(R Z7634 u85 85),(R (R u69 Z4372 69) u93 93),(R (R u69 Z4372 69) u93 93)⟩⟩,⟨⟨(R u84 Z905 84),(R Z5277 u109 109),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z2247,(R (R Z5717 u102 102) u109 109),Z2247,Z2247⟩,⟨Z3472,Z6817,Z3472,Z3472⟩,⟨(R (R (R u69 Z4636 69) u109 109) u117 117),(R (R Z7792 u108 108) u116 116),(R (R (R u69 Z4636 69) u109 109) u117 117),(R (R (R u69 Z4636 69) u109 109) u117 117)⟩⟩,⟨⟨(R u57 Z1242 57),Z5385,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2556 u81 81) u97 97) u117 117),(R (R Z5833 u109 109) u117 117),(R (R (R Z2556 u81 81) u97 97) u117 117),(R (R (R Z2556 u81 81) u97 97) u117 117)⟩,⟨Z3696,(R (R Z7007 u70 70) u116 116),Z3696,Z3696⟩,Z4811⟩⟩,⟨⟨⟨Z443,(R Z4955 u102 102),Z443,Z443⟩,⟨(R Z1734 u42 42),(R (R Z5524 u93 93) u109 109),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2926 u116 116),Z6324,(R Z2926 u116 116),(R Z2926 u116 116)⟩,⟨(R u69 Z4104 69),Z7443,(R u69 Z4104 69),(R u69 Z4104 69)⟩⟩,⟨⟨(R (R Z701 u77 77) u110 110),Z5040,(R (R Z701 u77 77) u110 110),(R (R Z701 u77 77) u110 110)⟩,⟨(R u7 Z1993 7),Z5635,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3304 126),(R (R Z6668 u101 101) u116 116),(R u126 Z3304 126),(R u126 Z3304 126)⟩,⟨(R (R u69 Z4428 69) u102 102),(R Z7672 u85 85),(R (R u69 Z4428 69) u102 102),(R (R u69 Z4428 69) u102 102)⟩⟩,⟨⟨(R (R (R u84 Z1021 84) u92 92) u116 116),Z5305,(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨(R u46 Z2304 46),(R Z5735 u102 102),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3527,(R Z6859 u108 108),Z3527,Z3527⟩,⟨(R (R u69 Z4696 69) u117 117),(R (R Z7844 u108 108) u116 116),(R (R u69 Z4696 69) u117 117),(R (R u69 Z4696 69) u117 117)⟩⟩,⟨⟨Z1341,(R Z5424 u93 93),Z1341,Z1341⟩,⟨Z2620,(R Z5863 u117 117),Z2620,Z2620⟩,⟨Z3784,(R (R Z7118 u28 28) u92 92),Z3784,Z3784⟩,(R Z4837 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4872 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u126 Z1544 126),Z5451,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2680,(R Z6016 u108 108),Z2680,Z2680⟩,⟨Z3858,(R Z7246 u116 116),Z3858,Z3858⟩⟩,⟨⟨(R (R Z543 u67 67) u73 73),(R Z4980 u102 102),(R (R Z543 u67 67) u73 73),(R (R Z543 u67 67) u73 73)⟩,⟨Z1821,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1821,Z1821⟩,⟨(R (R u121 Z2964 121) u122 122),Z6448,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,⟨(R u69 Z4248 69),(R Z7511 u85 85),(R u69 Z4248 69),(R u69 Z4248 69)⟩⟩,⟨⟨Z777,(R Z5218 u117 117),Z777,Z777⟩,⟨(R (R Z2081 u72 72) u103 103),Z5674,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z3355,(R Z6744 u108 108),Z3355,Z3355⟩,⟨(R u69 Z4504 69),(R (R (R Z7742 u28 28) u92 92) u101 101),(R u69 Z4504 69),(R u69 Z4504 69)⟩⟩,⟨⟨(R (R Z1126 u70 70) u85 85),(R Z5341 u102 102),(R (R Z1126 u70 70) u85 85),(R (R Z1126 u70 70) u85 85)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z5796,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3608,(R (R Z6921 u70 70) u77 77),Z3608,Z3608⟩,(R Z4750 u127 127)⟩⟩,⟨⟨⟨Z262,(R Z4893 u127 127),Z262,Z262⟩,⟨Z1579,(R (R Z5484 u109 109) u117 117),Z1579,Z1579⟩,⟨Z2830,(R (R Z6096 u70 70) u116 116),Z2830,Z2830⟩,⟨(R u69 Z3966 69),(R Z7325 u77 77),(R u69 Z3966 69),(R u69 Z3966 69)⟩⟩,⟨⟨Z577,Z4999,Z577,Z577⟩,⟨Z1848,Z5592,Z1848,Z1848⟩,⟨(R u121 Z3059 121),Z6524,(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R Z4309 u127 127),(R (R (R Z7591 u28 28) u92 92) u101 101),(R Z4309 u127 127),(R Z4309 u127 127)⟩⟩,⟨⟨(R u1 Z817 1),Z5242,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2207,Z5695,Z2207,Z2207⟩,⟨Z3425,(R Z6776 u77 77),Z3425,Z3425⟩,⟨(R u69 Z4596 69),(R (R Z7767 u28 28) u92 92),(R u69 Z4596 69),(R u69 Z4596 69)⟩⟩,⟨⟨Z1198,(R Z5364 u102 102),Z1198,Z1198⟩,⟨Z2500,(R (R Z5819 u109 109) u117 117),Z2500,Z2500⟩,⟨Z3647,(R (R (R Z6976 u70 70) u85 85) u101 101),Z3647,Z3647⟩,Z4794⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z4938 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1656,(R Z5509 u93 93),Z1656,Z1656⟩,⟨Z2878,(R (R (R Z6256 u28 28) u77 77) u92 92),Z2878,Z2878⟩,⟨(R (R u69 Z4048 69) u127 127),(R Z7369 u77 77),(R (R u69 Z4048 69) u127 127),(R (R u69 Z4048 69) u127 127)⟩⟩,⟨⟨Z652,Z5026,Z652,Z652⟩,⟨(R u46 Z1926 46),Z5620,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u126 Z3201 126),(R Z6596 u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩,⟨(R (R u69 Z4388 69) u93 93),(R (R (R Z7643 u28 28) u85 85) u92 92),(R (R u69 Z4388 69) u93 93),(R (R u69 Z4388 69) u93 93)⟩⟩,⟨⟨(R Z938 u20 20),(R Z5285 u109 109),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2251,(R (R Z5721 u102 102) u117 117),Z2251,Z2251⟩,⟨Z3493,(R (R Z6823 u85 85) u101 101),Z3493,Z3493⟩,⟨(R (R (R u69 Z4648 69) u109 109) u127 127),(R (R Z7813 u108 108) u116 116),(R (R (R u69 Z4648 69) u109 109) u127 127),(R (R (R u69 Z4648 69) u109 109) u127 127)⟩⟩,⟨⟨(R u121 Z1265 121),(R Z5394 u109 109),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R Z5837 u109 109) u127 127),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3725,(R (R (R Z7032 u70 70) u108 108) u116 116),Z3725,Z3725⟩,(R (R Z4815 u93 93) u102 102)⟩⟩,⟨⟨⟨Z478,Z4960,Z478,Z478⟩,⟨Z1765,(R Z5529 u93 93),Z1765,Z1765⟩,⟨(R Z2930 u116 116),Z6348,(R Z2930 u116 116),(R Z2930 u116 116)⟩,⟨(R (R u69 Z4120 69) u127 127),(R (R Z7450 u28 28) u92 92),(R (R u69 Z4120 69) u127 127),(R (R u69 Z4120 69) u127 127)⟩⟩,⟨⟨(R u7 Z707 7),(R Z5047 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z2030,Z5640,Z2030,Z2030⟩,⟨Z3319,(R Z6684 u116 116),Z3319,Z3319⟩,⟨(R u69 Z4448 69),(R (R (R Z7683 u85 85) u108 108) u116 116),(R u69 Z4448 69),(R u69 Z4448 69)⟩⟩,⟨⟨Z1038,(R Z5311 u127 127),Z1038,Z1038⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5740 u102 102),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3547,(R Z6865 u108 108),Z3547,Z3547⟩,(R Z4709 u117 117)⟩,⟨⟨(R Z1365 u28 28),(R Z5429 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2635,(R Z5867 u127 127),Z2635,Z2635⟩,⟨Z3801,(R (R Z7134 u28 28) u92 92),Z3801,Z3801⟩,Z4842⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4876 u109 109),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1553,(R (R Z5456 u102 102) u109 109),Z1553,Z1553⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z6040 u70 70) u77 77),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3862,(R (R (R Z7255 u28 28) u92 92) u116 116),Z3862,Z3862⟩⟩,⟨⟨Z547,Z4985,Z547,Z547⟩,⟨Z1825,(R (R Z5576 u93 93) u127 127),Z1825,Z1825⟩,⟨(R u57 Z3021 57),(R Z6468 u85 85),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R (R u69 Z4260 69) u93 93),(R (R (R Z7525 u28 28) u92 92) u101 101),(R (R u69 Z4260 69) u93 93),(R (R u69 Z4260 69) u93 93)⟩⟩,⟨⟨Z783,(R (R Z5224 u93 93) u102 102),Z783,Z783⟩,⟨(R u57 Z2099 57),Z5678,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3375,Z6755,Z3375,Z3375⟩,⟨(R (R Z4521 u102 102) u109 109),(R (R (R Z7752 u28 28) u92 92) u116 116),(R (R Z4521 u102 102) u109 109),(R (R Z4521 u102 102) u109 109)⟩⟩,⟨⟨(R u7 Z1135 7),Z5346,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2454,Z5800,Z2454,Z2454⟩,⟨Z3613,(R (R (R Z6928 u70 70) u77 77) u108 108),Z3613,Z3613⟩,(R Z4776 u109 109)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z4900 u117 117) u127 127),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),Z5488,(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,⟨Z2836,Z6184,Z2836,Z2836⟩,⟨(R u69 Z3988 69),(R (R Z7334 u77 77) u85 85),(R u69 Z3988 69),(R u69 Z3988 69)⟩⟩,⟨⟨(R (R Z597 u92 92) u108 108),(R (R Z5004 u102 102) u109 109),(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z5597 u127 127),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R (R Z3092 u58 58) u64 64),(R (R Z6544 u28 28) u92 92),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,⟨(R (R u69 Z4328 69) u102 102),Z7602,(R (R u69 Z4328 69) u102 102),(R (R u69 Z4328 69) u102 102)⟩⟩,⟨⟨Z873,Z5252,Z873,Z873⟩,⟨Z2233,Z5699,Z2233,Z2233⟩,⟨Z3434,(R Z6789 u108 108),Z3434,Z3434⟩,⟨(R (R u69 Z4608 69) u117 117),Z7779,(R (R u69 Z4608 69) u117 117),(R (R u69 Z4608 69) u117 117)⟩⟩,⟨⟨(R Z1207 u20 20),(R Z5368 u102 102),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2506 u108 108) u110 110),(R Z5825 u109 109),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3661,(R (R Z6990 u70 70) u116 116),Z3661,Z3661⟩,(R Z4799 u93 93)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z4944 u109 109),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u1 Z1668 1),(R Z5514 u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2897,(R Z6284 u77 77),Z2897,Z2897⟩,⟨(R (R u69 Z4068 69) u93 93),(R (R Z7383 u77 77) u101 101),(R (R u69 Z4068 69) u93 93),(R (R u69 Z4068 69) u93 93)⟩⟩,⟨⟨Z657,(R Z5031 u109 109),Z657,Z657⟩,⟨(R u46 Z1933 46),(R Z5625 u109 109),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z3231,Z6636,Z3231,Z3231⟩,⟨(R (R u69 Z4400 69) u93 93),(R (R (R (R Z7650 u28 28) u85 85) u92 92) u116 116),(R (R u69 Z4400 69) u93 93),(R (R u69 Z4400 69) u93 93)⟩⟩,⟨⟨(R u84 Z952 84),(R (R Z5291 u109 109) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2261,(R (R Z5726 u102 102) u109 109),Z2261,Z2261⟩,⟨Z3503,(R (R Z6839 u28 28) u92 92),Z3503,Z3503⟩,⟨(R u69 Z4664 69),(R Z7825 u116 116),(R u69 Z4664 69),(R u69 Z4664 69)⟩⟩,⟨⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5407 u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2596,(R Z5846 u127 127),Z2596,Z2596⟩,⟨Z3753,(R (R (R Z7058 u28 28) u77 77) u92 92),Z3753,Z3753⟩,Z4826⟩⟩,⟨⟨⟨(R (R Z487 u66 66) u73 73),(R Z4965 u127 127),(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,⟨Z1782,(R (R Z5535 u93 93) u102 102),Z1782,Z1782⟩,⟨(R u57 Z2947 57),Z6368,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R u69 Z4204 69),(R Z7457 u108 108),(R u69 Z4204 69),(R u69 Z4204 69)⟩⟩,⟨⟨(R u7 Z716 7),(R Z5052 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z2042,(R (R Z5649 u117 117) u127 127),Z2042,Z2042⟩,⟨Z3323,(R Z6704 u116 116),Z3323,Z3323⟩,⟨(R u69 Z4460 69),(R (R (R Z7695 u28 28) u92 92) u116 116),(R u69 Z4460 69),(R u69 Z4460 69)⟩⟩,⟨⟨(R Z1047 u5 5),Z5320,(R Z1047 u5 5),(R Z1047 u5 5)⟩,⟨(R u46 (R Z2370 u42 42) 46),(R Z5745 u102 102),(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,⟨Z3566,(R Z6871 u101 101),Z3566,Z3566⟩,(R u69 Z4724 69)⟩,⟨⟨(R Z1389 u92 92),(R Z5435 u109 109),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2662 u116 116),(R Z5872 u127 127),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3821,(R (R (R Z7178 u28 28) u77 77) u92 92),Z3821,Z3821⟩,(R Z4850 u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25282 ok25282)
