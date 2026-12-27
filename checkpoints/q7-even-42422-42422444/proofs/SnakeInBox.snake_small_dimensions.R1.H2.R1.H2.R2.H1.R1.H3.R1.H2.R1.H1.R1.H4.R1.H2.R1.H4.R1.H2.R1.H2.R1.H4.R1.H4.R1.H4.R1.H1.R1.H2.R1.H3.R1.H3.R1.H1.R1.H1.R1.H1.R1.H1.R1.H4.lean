import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s36103 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440993) (lf 90117) (lf 90117)) (node (lf 14966579355) (lf 94569274638376) (lf 14966579355) (lf 14966579355)) (node (lf 15369609413) (lf 8412724221582542372950) (lf 15369609413) (lf 15369609413)) (node (lf 61029808136231) (lf 7010510433512864399392) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 42334217805837) (lf 1116985075625295912) (lf 42334217805837) (lf 42334217805837)) (node (lf 127005338443943) (lf 98967589650476) (lf 127005338443943) (lf 127005338443943)) (node (lf 8707854107422429315212) (lf 720652914447876108) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192090831) (lf 909823887121399856) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1220629) (lf 8264952076524132401176) (lf 1220629) (lf 1220629)) (node (lf 7449600047) (lf 9150548929844295155764) (lf 7449600047) (lf 7449600047)) (node (lf 122610110881943) (lf 7969849198544423469064) (lf 122610110881943) (lf 122610110881943)) (lf 16577781943)) (node (node (lf 5972893705) (lf 6862963500321660567580) (lf 5972893705) (lf 5972893705)) (node (lf 1531963) (lf 8634031091878768312378) (lf 1531963) (lf 1531963)) (node (lf 1810589) (lf 8191327227616722354196) (lf 1810589) (lf 1810589)) (lf 3227943))) (node (node (node (lf 1335431) (lf 3457387) (lf 1335431) (lf 1335431)) (node (lf 123705863938193) (lf 8633895973994342301736) (lf 123705863938193) (lf 123705863938193)) (node (lf 98531217821735768159698950) (lf 9150666042126304673878) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500755045) (lf 855771897110446112) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 918828892453707908) (lf 1053944574500093963) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 7046832169) (lf 112161729380396) (lf 7046832169) (lf 7046832169)) (node (lf 14966972615) (lf 1103503964429336596) (lf 14966972615) (lf 14966972615)) (node (lf 62129454063665) (lf 891817186803892286) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 99516071190661) (lf 9150422813661565763608) (lf 99516071190661) (lf 99516071190661)) (node (lf 91882494582086001678942224) (lf 9150666023434607001652) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9076798001593970114710) (lf 666609717644263436) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2105565)) (node (node (lf 972865490711117960) (lf 8412526031313100505116) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 499757) (lf 9150539935839179931724) (lf 499757) (lf 499757)) (node (lf 14967038111) (lf 7453232285785140805654) (lf 14967038111) (lf 14967038111)) (lf 3424565))) (node (node (node (lf 1155205) (lf 3473785) (lf 1155205) (lf 1155205)) (node (lf 12148088995) (lf 116559507521576) (lf 12148088995) (lf 12148088995)) (node (lf 13289160840) (lf 136354475212896) (lf 13289160840) (lf 13289160840)) (node (lf 13355992209000575549482) (lf 1071944679627227168) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 1433759) (lf 15704580202) (lf 1433759) (lf 1433759)) (node (lf 129205167055019) (lf 9150666019036560490540) (lf 129205167055019) (lf 129205167055019)) (node (lf 14430134467) (lf 96765278486576) (lf 14430134467) (lf 14430134467)) (node (lf 1007715) (lf 909835981749305414) (lf 1007715) (lf 1007715))) (node (node (lf 84022336846697872777953286) (lf 8486466127796380549144) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3557187605) (lf 8634031089679745056822) (lf 3557187605) (lf 3557187605)) (node (lf 119311441764505) (lf 792710505600253964) (lf 119311441764505) (lf 119311441764505)) (lf 3227913)) (node (node (lf 15944730714125) (lf 8412553052910864777244) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015575691422) (lf 126457528238156) (lf 105015575691422) (lf 105015575691422)) (node (lf 1013431976714764448) (lf 7969849206241004863510) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3211591))) (node (node (node (lf 9739988966106397196292) (lf 810731504870522904) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1026919682631073954) (lf 8855473075661373751336) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 15772246211) (lf 136355146301546) (lf 15772246211) (lf 15772246211)) (node (lf 15906726093) (lf 891806191687614506) (lf 15906726093) (lf 15906726093))) (node (node (lf 10805715085) (lf 7822176175558769311768) (lf 10805715085) (lf 10805715085)) (node (lf 130304007577771) (lf 8633913994989921583156) (lf 130304007577771) (lf 130304007577771)) (node (lf 9003002018649834406084) (lf 5903624711100845686792) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 958549) (lf 1071975465952804952) (lf 958549) (lf 958549))) (node (node (lf 7896026205551422750854) (lf 9150638986443679940632) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1107989974220062870) (lf 8634103147273783115830) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14967087307) (lf 7969687075554907602964) (lf 14967087307) (lf 14967087307)) (lf 3227927)) (node (node (lf 2214846491) (lf 123155772080156) (lf 2214846491) (lf 2214846491)) (node (lf 14161584323) (lf 9150593983432754987092) (lf 14161584323) (lf 14161584323)) (node (lf 15772442819) (lf 1071939182069088278) (lf 15772442819) (lf 15772442819)) (lf 3342673)))) (node (node (node (node (lf 286727) (lf 3391845) (lf 286727) (lf 286727)) (node (lf 8191210140627843104918) (lf 8264952085320225423400) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15369543813) (lf 9150593984532266614870) (lf 15369543813) (lf 15369543813)) (node (lf 127008828350631) (lf 7010555469509138186272) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 112709673787525) (lf 963869285364187188) (lf 112709673787525) (lf 112709673787525)) (node (lf 6715398561535624495238) (lf 9150404810258172526636) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5436465223) (lf 855760903269236748) (lf 5436465223) (lf 5436465223)) (node (lf 131407411994831) (lf 972874282441506864) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 46732801155093) (lf 98966247473176) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040468655) (lf 8634085131775761973300) (lf 16040468655) (lf 16040468655)) (node (lf 122609976631495) (lf 5682263784414951669772) (lf 122609976631495) (lf 122609976631495)) (lf 8121032793)) (node (node (lf 88520954929289) (lf 8412490002516081475612) (lf 88520954929289) (lf 88520954929289)) (node (lf 94905178124558541550665770) (lf 117660227125306) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14832804045) (lf 7010456384819777716246) (lf 14832804045) (lf 14832804045)) (lf 3195179))) (node (node (node (lf 1597603) (lf 3285391) (lf 1597603) (lf 1597603)) (node (lf 1008894837821505680) (lf 8633913988392851816488) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14430101703) (lf 8634103170363527299168) (lf 14430101703) (lf 14430101703)) (node (lf 66527500754985) (lf 891800692518862880) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 253963) (lf 1053958868151468043) (lf 253963) (lf 253963)) (node (lf 11342766217) (lf 9150539918246993887276) (lf 11342766217) (lf 11342766217)) (node (lf 62128917192781) (lf 855771897982861344) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192107185) (lf 8781560010671462629438) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 117108525670533) (lf 9150503878454858579992) (lf 117108525670533) (lf 117108525670533)) (node (lf 132503030833321) (lf 9150422830154240180278) (lf 132503030833321) (lf 132503030833321)) (node (lf 48934106603545) (lf 7453160222693544607756) (lf 48934106603545) (lf 48934106603545)) (lf 140753864851676)) (node (node (lf 10671595675) (lf 98966515908636) (lf 10671595675) (lf 10671595675)) (node (lf 4094009373) (lf 8855401037858544992332) (lf 4094009373) (lf 4094009373)) (node (lf 53332690018337) (lf 765694405394120726) (lf 53332690018337) (lf 53332690018337)) (lf 3277113))) (node (node (node (lf 1613957) (lf 3375485) (lf 1613957) (lf 1613957)) (node (lf 15369412771) (lf 8855401018067335692328) (lf 15369412771) (lf 15369412771)) (node (lf 1663051) (lf 126459138850916) (lf 1663051) (lf 1663051)) (node (lf 131407546245291) (lf 7305766428382346068006) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1187857) (lf 6715317487938654404632) (lf 1187857) (lf 1187857)) (node (lf 1053944579064430763) (lf 7822239241346715402292) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1744981) (lf 972881981371777086) (lf 1744981) (lf 1744981)) (node (lf 811059) (lf 108858631127110) (lf 811059) (lf 811059))) (node (node (lf 84023517546408279781031942) (lf 8486511163792654336024) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4228309031) (lf 8265105215404137693238) (lf 4228309031) (lf 4228309031)) (node (lf 16711885015) (lf 7969849200743446724620) (lf 16711885015) (lf 16711885015)) (lf 3178765)) (node (node (lf 10478020865789331144716) (lf 8412634117704157593628) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 516129) (lf 131955086458956) (lf 516129) (lf 516129)) (node (lf 1153045214430691488) (lf 7453367393773962166294) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3342663))) (node (node (node (lf 11342520453) (lf 10201653272) (lf 11342520453) (lf 11342520453)) (node (lf 1026919682631073924) (lf 128654135607336) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 44535388921869) (lf 1103464381204840456) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175177901) (lf 7969849220534656024624) (lf 16175177901) (lf 16175177901))) (node (node (lf 11879587985) (lf 8855193843688383250456) (lf 11879587985) (lf 11879587985)) (node (lf 15906250925) (lf 8633995059783214399540) (lf 15906250925) (lf 15906250925)) (node (lf 9003002018649834291348) (lf 7305586267904576503816) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 2007253)) (node (node (lf 48929945346069) (lf 136349643374616) (lf 48929945346069) (lf 48929945346069)) (node (lf 450585) (lf 8634112154473037873206) (lf 450585) (lf 450585)) (node (lf 14967005387) (lf 7969714097152671875092) (lf 14967005387) (lf 14967005387)) (lf 3195163)) (node (node (lf 2080595991) (lf 9150620974244193681436) (lf 2080595991) (lf 2080595991)) (node (lf 15235342531) (lf 9150611997831264501844) (lf 15235342531) (lf 15235342531)) (node (lf 13134604255219359170628) (lf 7453205266386399789082) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3473749)))) (node (node (node (node (lf 286739) (lf 3539301) (lf 286739) (lf 286739)) (node (lf 6509830173) (lf 9150395800859894513704) (lf 6509830173) (lf 6509830173)) (node (lf 125908377182341) (lf 9150611998930776129622) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805189808295) (lf 792721500716531744) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 95118293049477) (lf 1053941275965161483) (lf 95118293049477) (lf 95118293049477)) (node (lf 1384489) (lf 8412553061706957799468) (lf 1384489) (lf 1384489)) (node (lf 6375989323) (lf 76974069186572) (lf 6375989323) (lf 6375989323)) (node (lf 8855513644349823500462) (lf 972874283515314224) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 99516071190675) (lf 8264961083723387158552) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819226791) (lf 8634103146174271488052) (lf 12819226791) (lf 12819226791)) (node (lf 122609976533143) (lf 6493920523659648335884) (lf 122609976533143) (lf 122609976533143)) (lf 140754200477940)) (node (node (lf 119307817394325) (lf 9150359765465805717532) (lf 119307817394325) (lf 119307817394325)) (node (lf 12752216218) (lf 9150611983537613340730) (lf 12752216218) (lf 12752216218)) (node (lf 12913153249393488019486) (lf 8781343815899115896854) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3440941))) (node (node (node (lf 4630585349) (lf 3441009) (lf 4630585349) (lf 4630585349)) (node (lf 2886000675) (lf 9150503887250951602216) (lf 2886000675) (lf 2886000675)) (node (lf 127008023109831) (lf 8634112177562782056544) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642281) (lf 909815091028377632) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 81605370723245044590002182) (lf 14362001419) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1400875) (lf 9150593961442522431532) (lf 1400875) (lf 1400875)) (node (lf 12396716473473078755344) (lf 87969185464352) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 132507124990128) (lf 1071961172301447230) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 7822122132367603810436) (lf 8412670144302153367576) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1080961229026328744) (lf 8412634131997808754742) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 66526963769429) (lf 7010456379322219577356) (lf 66526963769429) (lf 66526963769429)) (lf 141303889133792)) (node (node (lf 102815008776339) (lf 8264961085922410414108) (lf 102815008776339) (lf 102815008776339)) (node (lf 4228341791) (lf 123158993305676) (lf 4228341791) (lf 4228341791)) (node (lf 1585320401457315872) (lf 7305703369191469744150) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3277119))) (node (node (node (lf 319495) (lf 3473789) (lf 319495) (lf 319495)) (node (lf 12148088965) (lf 8486511172588747358248) (lf 12148088965) (lf 12148088965)) (node (lf 12175328513094792527882) (lf 131956697071716) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 129207851638955) (lf 855775195645329446) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 5435957261) (lf 8486204919017992585240) (lf 5435957261) (lf 5435957261)) (node (lf 33538393350187) (lf 8486322028001467220020) (lf 33538393350187) (lf 33538393350187)) (node (lf 12544308436063486623764) (lf 16442523728) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2007267) (lf 999910174259544138) (lf 2007267) (lf 2007267))) (node (node (lf 118209782161559) (lf 8486529178191163850776) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015642742935) (lf 8855401025763917086774) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711885013) (lf 909804095912099852) (lf 16711885013) (lf 16711885013)) (lf 3162383)) (node (node (lf 86322065875085) (lf 8412670146501176623132) (lf 86322065875085) (lf 86322065875085)) (node (lf 401441) (lf 8486466160781729382484) (lf 401441) (lf 401441)) (node (lf 7181492323) (lf 7969885235038023893014) (lf 7181492323) (lf 7181492323)) (lf 3342667))) (node (node (node (lf 11342651529) (lf 954848891969896476) (lf 11342651529) (lf 11342651529)) (node (lf 88858040197222780681601030) (lf 6715425585324827770924) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1495239061920104460) (lf 1103503963624030216) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 8855504637150434525356) (lf 882802289357127728) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1812127763) (lf 6862963498122637312024) (lf 1812127763) (lf 1812127763)) (node (lf 3288719399) (lf 8265096207105371308084) (lf 3288719399) (lf 3288719399)) (node (lf 48934106488855) (lf 7010483398720960593928) (lf 48934106488855) (lf 48934106488855)) (lf 8121147479)) (node (node (lf 1677910025) (lf 6862945485923151052828) (lf 1677910025) (lf 1677910025)) (node (lf 434217) (lf 128655075131446) (lf 434217) (lf 434217)) (node (lf 122060556353738) (lf 765693307493105684) (lf 122060556353738) (lf 122060556353738)) (lf 3375389)) (node (node (lf 6375596055) (lf 9150666010240467468316) (lf 6375596055) (lf 6375596055)) (node (lf 1613893) (lf 9150621005030519259220) (lf 1613893) (lf 1613893)) (node (lf 15369789637) (lf 8781370839695903424538) (lf 15369789637) (lf 15369789637)) (lf 3424599)))) (node (node (node (node (lf 1204357) (lf 3342697) (lf 1204357) (lf 1204357)) (node (lf 123705863954589) (lf 7896026211044618059816) (lf 123705863954589) (lf 123705863954589)) (node (lf 12027664488512300269574) (lf 126458199326806) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1108012517094375590) (lf 7305766425083811184672) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 774704907479523460) (lf 1080963973643681803) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 2751782921) (lf 9150422824656682041388) (lf 2751782921) (lf 2751782921)) (node (lf 7449862223) (lf 1103473178103300116) (lf 7449862223) (lf 7449862223)) (node (lf 1974385) (lf 1071953475720249392) (lf 1974385) (lf 1974385))) (node (node (lf 117110136283283) (lf 8855256894083166552088) (lf 117110136283283) (lf 117110136283283)) (node (lf 3288703017) (lf 9150620987438333214772) (lf 3288703017) (lf 3288703017)) (node (lf 8191327264458147414166) (lf 7453151215494289850380) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1007675)) (node (node (lf 7969714099905612644488) (lf 7527082315773431414812) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4094124085) (lf 128655343566906) (lf 4094124085) (lf 4094124085)) (node (lf 15101321423) (lf 720658409120333846) (lf 15101321423) (lf 15101321423)) (lf 3211569))) (node (node (node (lf 10000343173) (lf 3252619) (lf 10000343173) (lf 10000343173)) (node (lf 11476983971) (lf 8412670153098246389800) (lf 11476983971) (lf 11476983971)) (node (lf 14564253833) (lf 9150639026026098540640) (lf 14564253833) (lf 14564253833)) (node (lf 13282196226605860028456) (lf 1071944679627030560) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 1695889) (lf 15301927012) (lf 1695889) (lf 1695889)) (node (lf 90068884532267569981440010) (lf 125355869110316) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1745107) (lf 96765278289968) (lf 1745107) (lf 1745107)) (node (lf 974965) (lf 1071961172301643838) (lf 974965) (lf 974965))) (node (node (lf 7822230220957885309060) (lf 9150539907251877609496) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3691421747) (lf 7896161326730020814902) (lf 3691421747) (lf 3691421747)) (node (lf 12691900407449987498008) (lf 7010483400919983849484) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3350935)) (node (node (lf 837756402579759250) (lf 9150404801462079504412) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 860289795624386718) (lf 125358016593996) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 123710025179297) (lf 792716004769005590) (lf 123710025179297) (lf 123710025179297)) (lf 3440961))) (node (node (node (lf 1368199) (lf 125353386082315) (lf 1368199) (lf 1368199)) (node (lf 15369412781) (lf 8486529186987256873000) (lf 15369412781) (lf 15369412781)) (node (lf 15772262603) (lf 131956831289446) (lf 15772262603) (lf 15772262603)) (node (lf 1062978719843958954) (lf 7231979454286396899370) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 3288604689) (lf 85772107743256) (lf 3288604689) (lf 3288604689)) (node (lf 1351112876580225036) (lf 100067638165556) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 119311307530389) (lf 134706147213416) (lf 119311307530389) (lf 119311307530389)) (node (lf 1859795) (lf 1071975465952673872) (lf 1859795) (lf 1859795))) (node (node (lf 6715326495144419672198) (lf 8634112137980363456536) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 104465886920854) (lf 8634085132875273601078) (lf 104465886920854) (lf 104465886920854)) (node (lf 15101272217) (lf 8781623033578455236620) (lf 15101272217) (lf 15101272217)) (lf 3293455)) (node (node (lf 990879889489084556) (lf 9150548916650155622428) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 5033730115) (lf 8412724220483030745172) (lf 5033730115) (lf 5033730115)) (node (lf 15369789603) (lf 82470352060438) (lf 15369789603) (lf 15369789603)) (lf 3178833))) (node (node (node (lf 352267) (lf 1053928081825431563) (lf 352267) (lf 352267)) (node (lf 88859811120685952352403462) (lf 8264952087519248678956) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1062970472097464516) (lf 666609718919331852) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13503521126143666798638) (lf 7969885249331675054128) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 10403111059) (lf 8412490000317058220056) (lf 10403111059) (lf 10403111059)) (node (lf 4228243499) (lf 9150539922645040398388) (lf 4228243499) (lf 4228243499)) (node (lf 119311441748167) (lf 7969741112153366380552) (lf 119311441748167) (lf 119311441748167)) (lf 16712130791)) (node (node (lf 1677893641) (lf 9150341751067296202780) (lf 1677893641) (lf 1677893641)) (node (lf 991273) (lf 8633995063081749282874) (lf 991273) (lf 991273)) (node (lf 122059885199514) (lf 891794097059708948) (lf 122059885199514) (lf 122059885199514)) (lf 3522845)) (node (node (lf 12819112095) (lf 6715389554328785485864) (lf 12819112095) (lf 12819112095)) (node (lf 15369543875) (lf 128657088397396) (lf 15369543875) (lf 15369543875)) (node (lf 61029942616135) (lf 891797395594592282) (lf 61029942616135) (lf 61029942616135)) (lf 3293535))))) (node (node (node (node (node (lf 155653) (lf 3490145) (lf 155653) (lf 155653)) (node (lf 12819095703) (lf 6715425583125804515368) (lf 12819095703) (lf 12819095703)) (node (lf 13758931077) (lf 8486511197877514797142) (lf 13758931077) (lf 13758931077)) (node (lf 65427854647335) (lf 7969741125347505913888) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 80999653353768227677749252) (lf 11275395112) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 127005875314855) (lf 6863008545114027376684) (lf 127005875314855) (lf 127005875314855)) (node (lf 1062970472097415308) (lf 1103473177566429196) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507192090799) (lf 7969903263730184568880) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 46732801122323) (lf 8412526029114077249560) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702699) (lf 117659824472116) (lf 11879702699) (lf 11879702699)) (node (lf 135804250415303) (lf 74773770665992) (lf 135804250415303) (lf 135804250415303)) (lf 16577650871)) (node (node (lf 88520954929301) (lf 7527046286976412385308) (lf 88520954929301) (lf 88520954929301)) (node (lf 33539064422427) (lf 9150539925943575281722) (lf 33539064422427) (lf 33539064422427)) (node (lf 15101305045) (lf 972858890352525332) (lf 15101305045) (lf 15101305045)) (lf 3260711))) (node (node (node (lf 1597575) (lf 3162479) (lf 1597575) (lf 1597575)) (node (lf 123705863905425) (lf 8855256902879259574312) (lf 123705863905425) (lf 123705863905425)) (node (lf 13893165251) (lf 131955757547606) (lf 13893165251) (lf 13893165251)) (node (lf 57731273498665) (lf 8781505950983259668512) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 253969) (lf 1008922873824018516) (lf 253969) (lf 253969)) (node (lf 57727649128457) (lf 8265096202707324796972) (lf 57727649128457) (lf 57727649128457)) (node (lf 16040714439) (lf 1103512760522489876) (lf 16040714439) (lf 16040714439)) (node (lf 1657386792662138960) (lf 909831583702794302) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 117108257235077) (lf 102264782405656) (lf 117108257235077) (lf 117108257235077)) (node (lf 132503030849709) (lf 131953475846196) (lf 132503030849709) (lf 132503030849709)) (node (lf 1777753) (lf 8781316788803793485836) (lf 1777753) (lf 1777753)) (lf 2007277)) (node (node (lf 1269787) (lf 8486313007608072929308) (lf 1269787) (lf 1269787)) (node (lf 499741) (lf 116561923440716) (lf 499741) (lf 499741)) (node (lf 1008928926440472734) (lf 7969741119849947774998) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3506485))) (node (node (node (lf 13221601413) (lf 3506553) (lf 13221601413) (lf 13221601413)) (node (lf 15369314467) (lf 8265105207707556298792) (lf 15369314467) (lf 15369314467)) (node (lf 118760544960648) (lf 8634112179761805312100) (lf 118760544960648) (lf 118760544960648)) (node (lf 13355992209000575352874) (lf 7969786164642314584102) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 1695903) (lf 16644104312) (lf 1695903) (lf 1695903)) (node (lf 129205167022243) (lf 131952938975276) (lf 129205167022243) (lf 129205167022243)) (node (lf 14430134419) (lf 1071953476190060592) (lf 14430134419) (lf 14430134419)) (node (lf 1007699) (lf 8191264204709729747014) (lf 1007699) (lf 1007699))) (node (node (lf 84023517438318590189256710) (lf 9150548914451132366872) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11363716799950764785684) (lf 8855392018564662329398) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 15101272279) (lf 7969786150348663422988) (lf 15101272279) (lf 15101272279)) (lf 3260681)) (node (node (lf 18143888187405) (lf 8633913981795782049820) (lf 18143888187405) (lf 18143888187405)) (node (lf 860289795624386718) (lf 9150639015030982262860) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 9445746397716005191840) (lf 8191210135125922136086) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3227975))) (node (node (node (lf 9740061023700435124228) (lf 819738704125280280) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1026915284316078212) (lf 9150620980841263448104) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 1053955576194228418) (lf 136355548954736) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 15906726061) (lf 909820588586516522) (lf 15906726061) (lf 15906726061))) (node (node (lf 11879456909) (lf 7895963151853741735960) (lf 11879456909) (lf 11879456909)) (node (lf 11611234445) (lf 102266661453876) (lf 11611234445) (lf 11611234445)) (node (lf 9003002018649834406036) (lf 7010429355525432049672) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 958517) (lf 1071978764487688286) (lf 958517) (lf 958517))) (node (node (lf 1253401) (lf 128653061865496) (lf 1253401) (lf 1253401)) (node (lf 450613) (lf 8855464076158700388406) (lf 450613) (lf 450613)) (node (lf 14832787659) (lf 6493974571253223391252) (lf 14832787659) (lf 14832787659)) (lf 3277079)) (node (node (lf 2214846487) (lf 8486529180390187106332) (lf 2214846487) (lf 2214846487)) (node (lf 15235326147) (lf 123159530176596) (lf 15235326147) (lf 15235326147)) (node (lf 15772442787) (lf 6493974574551758274586) (lf 15772442787) (lf 15772442787)) (lf 3375445)))) (node (node (node (node (lf 155659) (lf 3424613) (lf 155659) (lf 155659)) (node (lf 1318945) (lf 8412526037910170271784) (lf 1318945) (lf 1318945)) (node (lf 125908377247941) (lf 123159664394326) (lf 125908377247941) (lf 125908377247941)) (node (lf 135805726941383) (lf 7231916398394055458848) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 95118293082253) (lf 1008905281637974068) (lf 95118293082253) (lf 95118293082253)) (node (lf 8486285992611741450374) (lf 100067101294636) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6376005711) (lf 1103490769752735756) (lf 6376005711) (lf 6376005711)) (node (lf 131407411994799) (lf 999895880608383024) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 46732801187861) (lf 6863008534118911098904) (lf 46732801187861) (lf 46732801187861)) (node (lf 11745452199) (lf 9150593965840568942644) (lf 11745452199) (lf 11745452199)) (node (lf 122609976631447) (lf 5903624713299868942348) (lf 122609976631447) (lf 122609976631447)) (lf 13872496543863466164312)) (node (node (lf 119307817394327) (lf 8486276978811053899804) (lf 119307817394327) (lf 119307817394327)) (node (lf 94905178115550791936065562) (lf 9150593969139103825978) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14832803997) (lf 693636811356061718) (lf 14832803997) (lf 14832803997)) (lf 3244331))) (node (node (node (lf 873787397950718084) (lf 3309935) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1008894837821472912) (lf 102265856147496) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 15503843527) (lf 8855464099248444571744) (lf 15503843527) (lf 15503843527)) (node (lf 66528037642341) (lf 7969885240535582031904) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 385055) (lf 1117009264881107028) (lf 385055) (lf 385055)) (node (lf 97318121824393) (lf 116559775957036) (lf 97318121824393) (lf 97318121824393)) (node (lf 12396644407632502292496) (lf 855771898385514528) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 141303419363505) (lf 972881979022901310) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 117110136348821) (lf 112160387203096) (lf 117110136348821) (lf 117110136348821)) (node (lf 132503030833297) (lf 102266795671606) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526963769431) (lf 675616915288408076) (lf 66526963769431) (lf 66526963769431)) (lf 17249018097)) (node (node (lf 102814874558611) (lf 6863008536317934354460) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564735) (lf 9150548943038434689100) (lf 1564735) (lf 1564735)) (node (lf 53332689952801) (lf 765694407004733462) (lf 53332689952801) (lf 53332689952801)) (lf 3359035))) (node (node (node (lf 1105927) (lf 3391869) (lf 1105927) (lf 1105927)) (node (lf 12148121769) (lf 9150548923247225389096) (lf 12148121769) (lf 12148121769)) (node (lf 12175202411205714526218) (lf 9150639028225121796196) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 131407411962059) (lf 7453340380972290916390) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1140957193) (lf 7526974227183351070744) (lf 1140957193) (lf 1140957193)) (node (lf 1053944578930204834) (lf 7896026217641687826484) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 48933972369477) (lf 107760394567748) (lf 48933972369477) (lf 48933972369477)) (node (lf 679987) (lf 1071965570347958342) (lf 679987) (lf 679987))) (node (node (lf 100615582834835) (lf 8855446045267516456984) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228309015) (lf 8412679167994082541622) (lf 4228309015) (lf 4228309015)) (node (lf 14564384921) (lf 7453376395475658784780) (lf 14564384921) (lf 14564384921)) (lf 3195149)) (node (node (lf 10478020867438799912972) (lf 8855355975473992138780) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 4228259873) (lf 136353133035596) (lf 4228259873) (lf 4228259873)) (node (lf 1859683) (lf 882787995705966614) (lf 1859683) (lf 1859683)) (lf 3162443))) (node (node (node (lf 92919001391241) (lf 810733703893778460) (lf 92919001391241) (lf 92919001391241)) (node (lf 1368103) (lf 9150666016837537234984) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 1103473177297993736) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676941) (lf 855780693203468336) (lf 15906676941) (lf 15906676941))) (node (node (lf 792721505079361672) (lf 9150341748868272947224) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1062946280693907596) (lf 9150503893848021368884) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1761367) (lf 7969669054559328321544) (lf 1761367) (lf 1761367)) (lf 2007221)) (node (node (lf 18143619768329) (lf 6346436651858344083484) (lf 18143619768329) (lf 18143619768329)) (node (lf 991287) (lf 8855473083357955145782) (lf 991287) (lf 991287)) (node (lf 14967005339) (lf 8191075026037589147668) (lf 14967005339) (lf 14967005339)) (lf 3244315)) (node (node (lf 4228112411) (lf 126454307012636) (lf 4228112411) (lf 4228112411)) (node (lf 14161633475) (lf 125358553464916) (lf 14161633475) (lf 14161633475)) (node (lf 1603345245998456930) (lf 720660608143589402) (lf 1603345245998456930) (lf 1603345245998456930)) (lf 3490133)))) (node (node (node (node (lf 548883) (lf 3178857) (lf 548883) (lf 548883)) (node (lf 6509830169) (lf 98967321215016) (lf 6509830169) (lf 6509830169)) (node (lf 8412670172895966150788) (lf 125358687682646) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1108016365720846534) (lf 7969786161343779700768) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 112710479093893) (lf 12080701492) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288670247) (lf 8486340038001930223660) (lf 3288670247) (lf 3288670247)) (node (lf 7449731147) (lf 1103464382010146836) (lf 7449731147) (lf 7449731147)) (node (lf 1080995317913600174) (lf 8781623053369664536624) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 117108257235091) (lf 8412535036313332006936) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040452263) (lf 8855464075059188760628) (lf 16040452263) (lf 16040452263)) (node (lf 135804653068439) (lf 7010429357724455305228) (lf 135804653068439) (lf 135804653068439)) (lf 136905708437720)) (node (node (lf 119307280490633) (lf 94568469331996) (lf 119307280490633) (lf 119307280490633)) (node (lf 104466155389082) (lf 125356808634426) (lf 104466155389082) (lf 104466155389082)) (node (lf 12913153249393488019486) (lf 6493974572352735019030) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3457325))) (node (node (node (lf 1409392645) (lf 3457393) (lf 1409392645) (lf 1409392645)) (node (lf 1368227) (lf 112161460944936) (lf 1368227) (lf 1368227)) (node (lf 8486466157489704943750) (lf 8855473106447699329120) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196226605860044900) (lf 8781559994178788212768) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1187975) (lf 1053965467167572064) (lf 1187975) (lf 1187975)) (node (lf 58827831877675) (lf 123156845821996) (lf 58827831877675) (lf 58827831877675)) (node (lf 1728595) (lf 134701315129382) (lf 1728595) (lf 1728595)) (node (lf 1153054011731837104) (lf 972881980096708670) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 7822230220957885309074) (lf 8486457120597125791768) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1080961229026328720) (lf 8486421108292781178934) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 53332287332377) (lf 7305604284502109274124) (lf 53332287332377) (lf 53332287332377)) (lf 3187075)) (node (node (lf 10671579283) (lf 8412535038512355262492) (lf 10671579283) (lf 10671579283)) (node (lf 11732412989545260630046) (lf 8486529206778466173004) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1585320401054597152) (lf 792716003158392854) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3309887))) (node (node (node (lf 581639) (lf 3506557) (lf 581639) (lf 581639)) (node (lf 15369412777) (lf 8634085125178692206632) (lf 15369412777) (lf 15369412777)) (node (lf 13893214411) (lf 136354743648356) (lf 13893214411) (lf 13893214411)) (node (lf 1071986469458690250) (lf 91266445082662) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 2214731785) (lf 8633778871607937433624) (lf 2214731785) (lf 2214731785)) (node (lf 26941055131661) (lf 8633895980591412068404) (lf 26941055131661) (lf 26941055131661)) (node (lf 102762974708232082422267924) (lf 1103503968992739416) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2007251) (lf 111057654382666) (lf 2007251) (lf 2007251))) (node (node (lf 100615985488019) (lf 8855464059666025971736) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802505322663) (lf 9150548930943806783542) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564368537) (lf 972854491232206860) (lf 14564368537) (lf 14564368537)) (lf 3211535)) (node (node (lf 88521223348365) (lf 8634031075386093895708) (lf 88521223348365) (lf 88521223348365)) (node (lf 1441185969645944864) (lf 8855401042256591503444) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 15504023779) (lf 891795196571336726) (lf 15504023779) (lf 15504023779)) (lf 3391821))) (node (node (node (lf 6198790635083801870468) (lf 1008892087498440732) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 88859811084653856798556166) (lf 6862999537914772619308) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1495237412451287052) (lf 74775045931016) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1957999) (lf 7969876242132420296752) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 7527046284777389129752) (lf 10134659219) (lf 10134659219)) (node (lf 4228259887) (lf 8412670159695316156468) (lf 4228259887) (lf 4228259887)) (node (lf 52232641470535) (lf 7969714090555602108424) (lf 52232641470535) (lf 52232641470535)) (lf 8121147447)) (node (node (lf 48929945346057) (lf 8264898035527627112476) (lf 48929945346057) (lf 48929945346057)) (node (lf 434201) (lf 9150666024534118629430) (lf 434201) (lf 434201)) (node (lf 122060556353690) (lf 792714905257377812) (lf 122060556353690) (lf 122060556353690)) (lf 3391773)) (node (node (lf 6375858207) (lf 131951865233436) (lf 6375858207) (lf 6375858207)) (node (lf 55531042086981) (lf 126458065109076) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676933) (lf 765696606027989018) (lf 15906676933) (lf 15906676933)) (lf 3277145)))) (node (node (node (node (lf 1335429) (lf 3359083) (lf 1335429) (lf 1335429)) (node (lf 123705863954585) (lf 8264961092519480180776) (lf 123705863954585) (lf 123705863954585)) (node (lf 12027736546106338197510) (lf 8855491115348650704982) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1108016365720617126) (lf 855771895499833376) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 918820095555379332) (lf 12214255623) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 7046766631) (lf 102266124582956) (lf 7046766631) (lf 7046766631)) (node (lf 13893198023) (lf 1103478675661520916) (lf 13893198023) (lf 13893198023)) (node (lf 62129856913489) (lf 882809985938522174) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 86321931657349) (lf 9150404799263056248856) (lf 86321931657349) (lf 86321931657349)) (node (lf 62125695672361) (lf 126455917625396) (lf 62125695672361) (lf 62125695672361)) (node (lf 9076798002144061571222) (lf 666609716033650700) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 208915397509180)) (node (node (lf 972865490711134356) (lf 7822230220953321111580) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 4094124077) (lf 131953878499386) (lf 4094124077) (lf 4094124077)) (node (lf 15101321375) (lf 7969714098252183502870) (lf 15101321375) (lf 15101321375)) (lf 3244337))) (node (node (node (lf 1122437) (lf 3408249) (lf 1122437) (lf 1122437)) (node (lf 15235080355) (lf 8486457129393218813992) (lf 15235080355) (lf 15235080355)) (node (lf 14564237449) (lf 128657893703776) (lf 14564237449) (lf 14564237449)) (node (lf 1925227) (lf 972865487422292000) (lf 1925227) (lf 1925227))) (node (node (lf 1302663) (lf 1117019160485757030) (lf 1302663) (lf 1302663)) (node (lf 102816082665643) (lf 9150620983040286703660) (lf 102816082665643) (lf 102816082665643)) (node (lf 14295916739) (lf 972874284387729456) (lf 14295916739) (lf 14295916739)) (node (lf 1007735) (lf 891820485338775620) (lf 1007735) (lf 1007735))) (node (node (lf 1237015) (lf 116558433779736) (lf 1237015) (lf 1237015)) (node (lf 3959857203) (lf 8265096208204882935862) (lf 3959857203) (lf 3959857203)) (node (lf 123709622509781) (lf 720652911562194956) (lf 123709622509781) (lf 123709622509781)) (lf 3482023)) (node (node (lf 1286173) (lf 100066027552796) (lf 1286173) (lf 1286173)) (node (lf 105015844192430) (lf 8634112166567665778764) (lf 105015844192430) (lf 105015844192430)) (node (lf 123709890961569) (lf 8781442895090918227990) (lf 123709890961569) (lf 123709890961569)) (lf 3522881))) (node (node (node (lf 1630343) (lf 128651921014795) (lf 1630343) (lf 1630343)) (node (lf 15369347205) (lf 8855464068462118993960) (lf 15369347205) (lf 15369347205)) (node (lf 13893198019) (lf 136354877866086) (lf 13893198019) (lf 13893198019)) (node (lf 1071985919098699946) (lf 7969849217236121141290) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 5436088337) (lf 6641584554839210524696) (lf 5436088337) (lf 5436088337)) (node (lf 1351112876781576204) (lf 7822257255745224917044) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 117112149942421) (lf 5460866824533992112136) (lf 117112149942421) (lf 117112149942421)) (node (lf 135256306630866) (lf 122052770775120) (lf 135256306630866) (lf 135256306630866))) (node (node (lf 7895918115861830975622) (lf 8855473066865280729112) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135252682399910) (lf 9150593966940080570422) (lf 135252682399910) (lf 135252682399910)) (node (lf 136904298930329) (lf 5903633724897170210836) (lf 136904298930329) (lf 136904298930329)) (lf 3326223)) (node (node (lf 990878240020267148) (lf 8412724189696705167388) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5033746499) (lf 8486511196778003169364) (lf 5033746499) (lf 5033746499)) (node (lf 15772475619) (lf 1071939182068891670) (lf 15772475619) (lf 15772475619)) (lf 3211601))) (node (node (node (lf 614411) (lf 1116978478555529244) (lf 614411) (lf 614411)) (node (lf 100616656707747) (lf 8412526040109193527340) (lf 100616656707747) (lf 100616656707747)) (node (lf 990904631520952460) (lf 1103464381473275916) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13503521126143398363182) (lf 8191246178216592326704) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14161207443) (lf 9150359763266782461976) (lf 14161207443) (lf 14161207443)) (node (lf 7449468971) (lf 116560312827956) (lf 7449468971) (lf 7449468971)) (node (lf 119311441748119) (lf 747672311913824264) (lf 119311441748119) (lf 119311441748119)) (lf 16712130775)) (node (node (lf 2214797321) (lf 92369446043676) (lf 2214797321) (lf 2214797321)) (node (lf 991257) (lf 112162668904506) (lf 991257) (lf 991257)) (node (lf 1843421) (lf 909808493958610964) (lf 1843421) (lf 1843421)) (lf 3244321)) (node (node (lf 14966595743) (lf 6862963506918730334248) (lf 14966595743) (lf 14966595743)) (node (lf 117111747289283) (lf 9150666041026793046100) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029942616103) (lf 909811792493494298) (lf 61029942616103) (lf 61029942616103)) (lf 3318163))))) (node (node (node (node (node (lf 286725) (lf 3514795) (lf 286725) (lf 286725)) (node (lf 14966579351) (lf 7822230227550390878248) (lf 14966579351) (lf 14966579351)) (node (lf 15369674949) (lf 8634085150467459645526) (lf 15369674949) (lf 15369674949)) (node (lf 131407143526599) (lf 747685506053357600) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 81000834017446539126980612) (lf 954862086109429812) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 127005875298467) (lf 8412535047308448284716) (lf 127005875298467) (lf 127005875298467)) (node (lf 1695823) (lf 1103478675124649996) (lf 1695823) (lf 1695823)) (node (lf 132507192058063) (lf 909823888732012592) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 29139004497941) (lf 8855247886883911794712) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702695) (lf 8412724202890844700724) (lf 11879702695) (lf 11879702695)) (node (lf 119311441649815) (lf 972852293282758664) (lf 119311441649815) (lf 119311441649815)) (lf 1117028512710705334)) (node (node (lf 84122774184073) (lf 7822194192156302082076) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638576050203) (lf 116560715481146) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305037) (lf 5903651740395191353366) (lf 15101305037) (lf 15101305037)) (lf 3309863))) (node (node (node (lf 1335443) (lf 3244399) (lf 1335443) (lf 1335443)) (node (lf 725166411895472272) (lf 9150404808059149271080) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 14430036163) (lf 136353804124246) (lf 14430036163) (lf 14430036163)) (node (lf 66528037642343) (lf 7305793446681575456800) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 385041) (lf 1026937272333533268) (lf 385041) (lf 385041)) (node (lf 7046766601) (lf 8412670155297269645356) (lf 7046766601) (lf 7046766601)) (node (lf 16040845519) (lf 720658412006014998) (lf 16040845519) (lf 16040845519)) (node (lf 1657386792662138928) (lf 7969903271426765963326) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 117110136316053) (lf 8412634115505134338072) (lf 117110136316053) (lf 117110136316053)) (node (lf 132503030849705) (lf 136351522422836) (lf 132503030849705) (lf 132503030849705)) (node (lf 53332287348821) (lf 6493929530858903093260) (lf 53332287348821) (lf 53332287348821)) (lf 2007261)) (node (node (lf 85231410240267290920763402) (lf 8633886960198017777692) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4094074925) (lf 8412679180088710447180) (lf 4094074925) (lf 4094074925)) (node (lf 1843297) (lf 8191102048734865047574) (lf 1843297) (lf 1843297)) (lf 3522869))) (node (node (node (lf 1220741) (lf 3187075) (lf 1220741) (lf 1220741)) (node (lf 12148121763) (lf 8412679160297501147176) (lf 12148121763) (lf 12148121763)) (node (lf 14497136776) (lf 8855473108646722584676) (lf 14497136776) (lf 14497136776)) (node (lf 13355992207350703931434) (lf 792724800862027814) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 1695919) (lf 6198808653873847435288) (lf 1695919) (lf 1695919)) (node (lf 837765199746654370) (lf 136350985551916) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1728707) (lf 134702925742142) (lf 1728707) (lf 1728707)) (node (lf 1007667) (lf 909835983359918150) (lf 1007667) (lf 1007667))) (node (node (lf 84023517546404981246148614) (lf 117657945423896) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 16376045716) (lf 9150539923744552026166) (lf 16376045716) (lf 16376045716)) (node (lf 136904298930391) (lf 8781442889593360089100) (lf 136904298930391) (lf 136904298930391)) (lf 3293449)) (node (node (lf 10478020867438799962132) (lf 9150422815860589019164) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 516157) (lf 128656551526476) (lf 516157) (lf 516157)) (node (lf 1153045214564941984) (lf 855766399552307222) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3260743))) (node (node (node (lf 9740061028098951421958) (lf 954846692946640920) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 1026919682362589316) (lf 126455112319016) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 1679437) (lf 1103458883646619656) (lf 1679437) (lf 1679437)) (node (lf 16175177957) (lf 909820590197129258) (lf 16175177957) (lf 16175177957))) (node (node (lf 10805715081) (lf 8264898033328603856920) (lf 10805715081) (lf 10805715081)) (node (lf 15906218155) (lf 8265060178308352278580) (lf 15906218155) (lf 15906218155)) (node (lf 9002984002601856041108) (lf 5903633718300100444168) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2040053)) (node (node (lf 13745439023113) (lf 9150666008041444212760) (lf 13745439023113) (lf 13745439023113)) (node (lf 8120623157) (lf 9150611981338590085174) (lf 8120623157) (lf 8120623157)) (node (lf 14832787611) (lf 7010483405318030360596) (lf 14832787611) (lf 14832787611)) (lf 3293463)) (node (node (lf 4228128799) (lf 9150611967044938924060) (lf 4228128799) (lf 4228128799)) (node (lf 13624729795) (lf 8486529211176512684116) (lf 13624729795) (lf 13624729795)) (node (lf 8634112179769926238370) (lf 7010483408616565243930) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3391829)))) (node (node (node (node (lf 286731) (lf 3457381) (lf 286731) (lf 286731)) (node (lf 2214830105) (lf 8633886966795087544360) (lf 2214830105) (lf 2214830105)) (node (lf 117111747289221) (lf 8486529212276024311894) (lf 117111747289221) (lf 117111747289221)) (node (lf 135805726941351) (lf 7305703374689027883040) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 112710479126669) (lf 1026919680147488820) (lf 112710479126669) (lf 112710479126669)) (node (lf 8486322021408760414342) (lf 7527109346167288709164) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7449747535) (lf 134699570298892) (lf 7449747535) (lf 7449747535)) (node (lf 1080995317913796814) (lf 96764003221552) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 46732801122309) (lf 7822239225953552613400) (lf 46732801122309) (lf 46732801122309)) (node (lf 12819226795) (lf 123157382692916) (lf 12819226795) (lf 12819226795)) (node (lf 118211661586583) (lf 6124985642184786214924) (lf 118211661586583) (lf 118211661586583)) (lf 141303956299993)) (node (node (lf 119307280507017) (lf 8633850931400998748188) (lf 119307280507017) (lf 119307280507017)) (node (lf 105015911211163) (lf 123157785346106) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832738461) (lf 7969687076654419230742) (lf 14832738461) (lf 14832738461)) (lf 3326251))) (node (node (node (lf 1089541) (lf 3342703) (lf 1089541) (lf 1089541)) (node (lf 1008894837687255184) (lf 7896125290236420390952) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 15503909063) (lf 9150612004428334268512) (lf 15503909063) (lf 15503909063)) (node (lf 62129454227497) (lf 891800694129475616) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 647199) (lf 14228185172) (lf 647199) (lf 647199)) (node (lf 11879653513) (lf 117659287601196) (lf 11879653513) (lf 11879653513)) (node (lf 12396716465226540220432) (lf 1103500666699710496) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 140753663541484) (lf 999903577189777470) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 117110136283269) (lf 7896161310237346398232) (lf 117110136283269) (lf 117110136283269)) (node (lf 132503030800529) (lf 7822338321638029361206) (lf 132503030800529) (lf 132503030800529)) (node (lf 53332287348761) (lf 675616916899020812) (lf 53332287348761) (lf 53332287348761)) (lf 17249018081)) (node (node (lf 10537361555) (lf 7527091322972686172188) (lf 10537361555) (lf 10537361555)) (node (lf 4228341815) (lf 8486511192379956658252) (lf 4228341815) (lf 4228341815)) (node (lf 53332287299617) (lf 7010555464011580047382) (lf 53332287299617) (lf 53332287299617)) (lf 3522875))) (node (node (node (lf 73735) (lf 3416479) (lf 73735) (lf 73735)) (node (lf 11611218053) (lf 117659019165736) (lf 11611218053) (lf 11611218053)) (node (lf 99740291179273090748661770) (lf 128658162139236) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407411962027) (lf 7969849215037097885734) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 2214731789) (lf 7895909108658213191704) (lf 2214731789) (lf 2214731789)) (node (lf 1053944579064422562) (lf 8264961099116549947444) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 46734814781461) (lf 972886379418288198) (lf 46734814781461) (lf 46734814781461)) (node (lf 111830139851395718072385586) (lf 972886378143219782) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 118207768879251) (lf 9150593950447406153752) (lf 118207768879251) (lf 118207768879251)) (node (lf 3691307031) (lf 8486466144289054965814) (lf 3691307031) (lf 3691307031)) (node (lf 15101272277) (lf 891789697402585100) (lf 15101272277) (lf 15101272277)) (lf 3244301)) (node (node (lf 88521223397525) (lf 9150503880653881835548) (lf 88521223397525) (lf 88521223397525)) (node (lf 499761) (lf 8265105231896812109908) (lf 499761) (lf 499761)) (node (lf 6913040483) (lf 882787997316579350) (lf 6913040483) (lf 6913040483)) (lf 3195211))) (node (node (node (lf 10268844169) (lf 819740903148535836) (lf 10268844169) (lf 10268844169)) (node (lf 56628003282983) (lf 131952670539816) (lf 56628003282983) (lf 56628003282983)) (node (lf 44535388872717) (lf 1103486371437723656) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676909) (lf 8781505959779352690736) (lf 15906676909) (lf 15906676909))) (node (node (lf 1204243) (lf 92369177608216) (lf 1204243) (lf 1204243)) (node (lf 1433647) (lf 112162266251316) (lf 1433647) (lf 1433647)) (node (lf 52232775721031) (lf 675614717875765256) (lf 52232775721031) (lf 52232775721031)) (lf 2023543)) (node (node (lf 2214797335) (lf 6641584557038233780252) (lf 2214797335) (lf 2214797335)) (node (lf 8120623145) (lf 126456051843126) (lf 8120623145) (lf 8120623145)) (node (lf 14966939803) (lf 720657311219318804) (lf 14966939803) (lf 14966939803)) (lf 3277083)) (node (node (lf 6375596059) (lf 9150638988642703196188) (lf 6375596059) (lf 6375596059)) (node (lf 15235375299) (lf 8634112170965712289876) (lf 15235375299) (lf 15235375299)) (node (lf 1603345245797105732) (lf 7969714100451206758426) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3539285)))) (node (node (node (node (lf 548899) (lf 3228009) (lf 548899) (lf 548899)) (node (lf 87046200935750735069642768) (lf 6863008542915004121128) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1630279) (lf 8634112172065223917654) (lf 1630279) (lf 1630279)) (node (lf 1108016365720846502) (lf 792721502327144480) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 112711552835717) (lf 954863185621057590) (lf 112711552835717) (lf 112711552835717)) (node (lf 26940786663433) (lf 8633913990591875072044) (lf 26940786663433) (lf 26940786663433)) (node (lf 6375989319) (lf 1103469879568367636) (lf 6375989319) (lf 6375989319)) (node (lf 1080995317645164718) (lf 999895881279586352) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 99516339626131) (lf 8486322012608304431128) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040583343) (lf 9150611980239078457396) (lf 16040583343) (lf 16040583343)) (node (lf 135804116066455) (lf 7231790286609372577804) (lf 135804116066455) (lf 135804116066455)) (lf 140754200461528)) (node (node (lf 119307817394313) (lf 6715425576528734748700) (lf 119307817394313) (lf 119307817394313)) (node (lf 12550750362) (lf 126456320278586) (lf 12550750362) (lf 12550750362)) (node (lf 1576312102153994270) (lf 7010483406417541988374) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3522861))) (node (node (node (lf 4630618117) (lf 3482023) (lf 4630618117) (lf 4630618117)) (node (lf 1400995) (lf 7896161319033439420456) (lf 1400995) (lf 1400995)) (node (lf 14564253893) (lf 9150621011627589025888) (lf 14564253893) (lf 14564253893)) (node (lf 13282160193960349040680) (lf 972865486348484640) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1302673) (lf 1117015860944044043) (lf 1302673) (lf 1302673)) (node (lf 90067113590792198824411146) (lf 8486529189186280128556) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5839167571) (lf 855777395541000234) (lf 5839167571) (lf 5839167571)) (node (lf 140753663541424) (lf 8781623061066245931070) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 7822230218758660702340) (lf 8634031073187070640152) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1080961229026295952) (lf 9150503894947532996662) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 66526426865689) (lf 7969687071156861091852) (lf 66526426865689) (lf 66526426865689)) (lf 3252619)) (node (node (lf 12550660251) (lf 8633895967397272535068) (lf 12550660251) (lf 12550660251)) (node (lf 105015911309487) (lf 8855464088253328293964) (lf 105015911309487) (lf 105015911309487)) (node (lf 123710025212121) (lf 7969786155846221561878) (lf 123710025212121) (lf 123710025212121)) (lf 3350935))) (node (node (node (lf 1122439) (lf 3539325) (lf 1122439) (lf 1122439)) (node (lf 15369314437) (lf 9150593959243499175976) (lf 15369314437) (lf 15369314437)) (node (lf 13758980291) (lf 9150639029324633423974) (lf 13758980291) (lf 13758980291)) (node (lf 1071986469458690218) (lf 972868785957175334) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 3288473609) (lf 8855139800492854706200) (lf 3288473609) (lf 3288473609)) (node (lf 1351112876781576234) (lf 8855256909476329340980) (lf 1351112876781576234) (lf 1351112876781576234)) (node (lf 12544308434414017740820) (lf 134704670769240) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023651) (lf 1071967769371410506) (lf 2023651) (lf 2023651))) (node (node (lf 118209782145171) (lf 9150611964845915668504) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802505322647) (lf 117659958689846) (lf 135802505322647) (lf 135802505322647)) (node (lf 136903762026649) (lf 76972793921548) (lf 136903762026649) (lf 136903762026649)) (lf 3244303)) (node (node (lf 720662262378037388) (lf 9150539909450900865052) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1597507) (lf 9150548947436481200212) (lf 1597507) (lf 1597507)) (node (lf 15772459235) (lf 909809593470238742) (lf 15772459235) (lf 15772459235)) (lf 3457357))) (node (node (node (lf 106507) (lf 1026906486007955484) (lf 106507) (lf 106507)) (node (lf 88859811120682653817520134) (lf 7527082324569524437036) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130305886871749) (lf 666609718516678668) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856929895) (lf 7453376415266868084784) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10403094675) (lf 7822194189957278826520) (lf 10403094675) (lf 10403094675)) (node (lf 7449485359) (lf 8486457135990288580660) (lf 7449485359) (lf 7449485359)) (node (lf 52232641372183) (lf 720650714149552136) (lf 52232641372183) (lf 52232641372183)) (lf 7986798679)) (node (node (lf 5972893719) (lf 8412471988117571960860) (lf 5972893719) (lf 5972893719)) (node (lf 991285) (lf 131953610063926) (lf 991285) (lf 991285)) (node (lf 122060556288154) (lf 7969849205141493235732) (lf 122060556288154) (lf 122060556288154)) (lf 3440925)) (node (node (lf 10805829787) (lf 136349911810076) (lf 10805829787) (lf 10805829787)) (node (lf 13758931139) (lf 8855491114249139077204) (lf 13758931139) (lf 13758931139)) (node (lf 1099008066820260036) (lf 792718202181648410) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3342681)))) (node (node (node (node (lf 1597573) (lf 3391851) (lf 1597573) (lf 1597573)) (node (lf 88521223381137) (lf 8412535045109425029160) (lf 88521223381137) (lf 88521223381137)) (node (lf 12027736550504384708614) (lf 9150639020528540401750) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9076870067985174806694) (lf 7969849211738563002400) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 918828891648401540) (lf 12214919222) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 57727112241161) (lf 8265060173910305767468) (lf 57727112241161) (lf 57727112241161)) (node (lf 14966972619) (lf 1103486372243030036) (lf 14966972619) (lf 14966972619)) (node (lf 62129856913457) (lf 7969876249829001691198) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 99516339658901) (lf 100065759117336) (lf 99516339658901) (lf 99516339658901)) (node (lf 7583703085) (lf 9150639001836842729524) (lf 7583703085) (lf 7583703085)) (node (lf 9076770979996205891734) (lf 7969660049559096819724) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2105589)) (node (node (lf 972861642219094152) (lf 7896017197248293535772) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4094124061) (lf 136351925076026) (lf 4094124061) (lf 4094124061)) (node (lf 123710025162959) (lf 720658410730946582) (lf 123710025162959) (lf 123710025162959)) (lf 3309873))) (node (node (node (lf 13221568645) (lf 3424633) (lf 13221568645) (lf 13221568645)) (node (lf 15235113123) (lf 8855392010868080934952) (lf 15235113123) (lf 15235113123)) (node (lf 14497136836) (lf 9150666047623862812768) (lf 14497136836) (lf 14497136836)) (node (lf 61030076604459) (lf 8781623044573571514400) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433735) (lf 15436144742) (lf 1433735) (lf 1433735)) (node (lf 102815948431523) (lf 126455380754476) (lf 102815948431523) (lf 102815948431523)) (node (lf 14295916691) (lf 972874284790382640) (lf 14295916691) (lf 14295916691)) (node (lf 974947) (lf 8781560013969997512772) (lf 974947) (lf 974947))) (node (node (lf 47830836387863) (lf 8265105198911463276568) (lf 47830836387863) (lf 47830836387863)) (node (lf 3959873587) (lf 8412670160794827784246) (lf 3959873587) (lf 3959873587)) (node (lf 14564384981) (lf 7969714092754625363980) (lf 14564384981) (lf 14564384981)) (lf 3514795)) (node (node (lf 18143888236565) (lf 7822257242551085383708) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015844192414) (lf 8855473095452583051340) (lf 105015844192414) (lf 105015844192414)) (node (lf 141302345441441) (lf 7453340372176197894166) (lf 141302345441441) (lf 141302345441441)) (lf 3547567))) (node (node (node (lf 1122313) (lf 702645113813434392) (lf 1122313) (lf 1122313)) (node (lf 15369412741) (lf 9150611973642008690728) (lf 15369412741) (lf 15369412741)) (node (lf 129206509461699) (lf 9150666053121420951658) (lf 129206509461699) (lf 129206509461699)) (node (lf 16175177963) (lf 855777394668585002) (lf 16175177963) (lf 16175177963))) (node (node (lf 5436219409) (lf 6715371531134182948888) (lf 5436219409) (lf 5436219409)) (node (lf 11879686315) (lf 8264979113515059462196) (lf 11879686315) (lf 11879686315)) (node (lf 121510599237781) (lf 7969624018563054534664) (lf 121510599237781) (lf 121510599237781)) (node (lf 991349) (lf 130849266532432) (lf 991349) (lf 991349))) (node (node (lf 7896026202252887867526) (lf 9150620972045170425880) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135252682399894) (lf 123157516910646) (lf 135252682399894) (lf 135252682399894)) (node (lf 16711884953) (lf 7010438369321756573716) (lf 16711884953) (lf 16711884953)) (lf 3162391)) (node (node (lf 990879889489035404) (lf 8486511165991677591580) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 13356277955) (lf 8634085149367948017748) (lf 13356277955) (lf 13356277955)) (node (lf 15504007363) (lf 972859989864153110) (lf 15504007363) (lf 15504007363)) (lf 3244369))) (node (node (node (lf 1155085) (lf 10470088732) (lf 1155085) (lf 1155085)) (node (lf 127004935774371) (lf 8633886968994110799916) (lf 127004935774371) (lf 127004935774371)) (node (lf 1062962225558880396) (lf 720652914045222924) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13503516619794991923246) (lf 891809490222497840) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14161240211) (lf 94568200896536) (lf 14161240211) (lf 14161240211)) (node (lf 4228243495) (lf 8265105214304626065460) (lf 4228243495) (lf 4228243495)) (node (lf 122610110881991) (lf 7969786148149640167432) (lf 122610110881991) (lf 122610110881991)) (lf 16712130743)) (node (node (lf 48930482233353) (lf 6641602571436743295004) (lf 48930482233353) (lf 48930482233353)) (node (lf 8120508441) (lf 8412670162993851039802) (lf 8120508441) (lf 8120508441)) (node (lf 1810645) (lf 972858889278717972) (lf 1810645) (lf 1810645)) (lf 3162407)) (node (node (lf 10671579287) (lf 8633850937998068514856) (lf 10671579287) (lf 10671579287)) (node (lf 125908377182403) (lf 131955623329876) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731273252903) (lf 84669375315994) (lf 57731273252903) (lf 57731273252903)) (lf 3342687))))) (node (node (node (node (node (lf 548869) (lf 3375461) (lf 548869) (lf 548869)) (node (lf 14966841503) (lf 7896017203845363302440) (lf 14966841503) (lf 14966841503)) (node (lf 14295801989) (lf 8855446079352376918102) (lf 14295801989) (lf 14295801989)) (node (lf 131407143526567) (lf 7010528447911373914144) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 81000834017453136196747268) (lf 954862082686615563) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 127005875364007) (lf 8855256905078282829868) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436465227) (lf 1103486371706159116) (lf 5436465227) (lf 5436465227)) (node (lf 132507192058031) (lf 8781560002974881234992) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 46731190542357) (lf 9150395792063801491480) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819243183) (lf 8486511179185817124916) (lf 12819243183) (lf 12819243183)) (node (lf 135804250415255) (lf 5534689831825006821388) (lf 135804250415255) (lf 135804250415255)) (lf 2039929)) (node (node (lf 119307280507029) (lf 7895981168451274506268) (lf 119307280507029) (lf 119307280507029)) (node (lf 32439015923739) (lf 9150548933142830039098) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101304989) (lf 6493947550754970746902) (lf 15101304989) (lf 15101304989)) (lf 3326247))) (node (node (node (lf 1597587) (lf 3260783) (lf 1597587) (lf 1597587)) (node (lf 1008894837821505688) (lf 100066832859176) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 15503777987) (lf 8486529217773582450784) (lf 15503777987) (lf 15503777987)) (node (lf 62129454243881) (lf 882793493264105504) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 647185) (lf 1053958870097805396) (lf 647185) (lf 647185)) (node (lf 11879653543) (lf 8486457131592242069548) (lf 11879653543) (lf 11879653543)) (node (lf 1071978770998051014) (lf 134700241387542) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1657386792259289136) (lf 909831585313407038) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 99516339626117) (lf 8855355973274968883224) (lf 99516339626117) (lf 99516339626117)) (node (lf 97318390276241) (lf 8633913996089433210934) (lf 97318390276241) (lf 97318390276241)) (node (lf 66526426882133) (lf 7231799293808627335180) (lf 66526426882133) (lf 66526426882133)) (lf 1941725)) (node (node (lf 10404224882845061103626) (lf 9150395794262824747036) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 4094074909) (lf 8486466156383682871372) (lf 4094074909) (lf 4094074909)) (node (lf 53332690018385) (lf 747680008495218710) (lf 53332690018385) (lf 53332690018385)) (lf 3227961))) (node (node (node (lf 13221666949) (lf 3219847) (lf 13221666949) (lf 13221666949)) (node (lf 15369347235) (lf 8486466136592473571368) (lf 15369347235) (lf 15369347235)) (node (lf 14497120392) (lf 9150621013826612281444) (lf 14497120392) (lf 14497120392)) (node (lf 131407546245323) (lf 8781442903887011250214) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 927837191354318982) (lf 6346382606463792283672) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053937981860438178) (lf 7527091336166825705524) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 1728659) (lf 972881980969123902) (lf 1728659) (lf 1728659)) (node (lf 811091) (lf 8781560015069509140550) (lf 811091) (lf 811091))) (node (node (lf 84023517546408279848181766) (lf 8412724187497681911832) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1499191) (lf 116560447045686) (lf 1499191) (lf 1499191)) (node (lf 123709622509721) (lf 855760900383555596) (lf 123709622509721) (lf 123709622509721)) (lf 3326217)) (node (node (lf 10478020867438799962124) (lf 102265050841116) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 516145) (lf 9150666036628746534988) (lf 516145) (lf 516145)) (node (lf 1153045214564909216) (lf 8781505945485701529622) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3293511))) (node (node (node (lf 9731907717) (lf 1035911486239457304) (lf 9731907717) (lf 9731907717)) (node (lf 1026919682631024772) (lf 9150638995239772962856) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 44535388921925) (lf 1103463281693196296) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175177933) (lf 972870984980430890) (lf 16175177933) (lf 16175177933))) (node (node (lf 11879456905) (lf 8412471985918548705304) (lf 11879456905) (lf 11879456905)) (node (lf 11879686285) (lf 8412634130898297126964) (lf 11879686285) (lf 11879686285)) (node (lf 9003002017000365523092) (lf 7010438362724686807048) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2007269)) (node (node (lf 1677910037) (lf 131951596797976) (lf 1677910037) (lf 1677910037)) (node (lf 450601) (lf 125356540198966) (lf 450601) (lf 450601)) (node (lf 14832722075) (lf 720657309608706068) (lf 14832722075) (lf 14832722075)) (lf 3326231)) (node (node (lf 6375612447) (lf 125354795368476) (lf 6375612447) (lf 6375612447)) (node (lf 14161600707) (lf 8634103163766457532500) (lf 14161600707) (lf 14161600707)) (node (lf 1876069) (lf 7231844337501482516506) (lf 1876069) (lf 1876069)) (lf 3424597)))) (node (node (node (node (lf 548875) (lf 3506533) (lf 548875) (lf 548875)) (node (lf 53328528777241) (lf 8855247895680004816936) (lf 53328528777241) (lf 53328528777241)) (node (lf 125907840311429) (lf 8634103164865969160278) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407143297191) (lf 7453277327278972731424) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112711552868493) (lf 1053941277911760948) (lf 112711552868493) (lf 112711552868493)) (node (lf 8486322024707295297670) (lf 7822257251347178405932) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5302214727) (lf 1103503963892465676) (lf 5302214727) (lf 5302214727)) (node (lf 1080995317913796782) (lf 1071953475720052784) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 86321931657363) (lf 7896026202248525037592) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040452267) (lf 8486529193584326639668) (lf 16040452267) (lf 16040452267)) (node (lf 135804653068487) (lf 6272559594774731063308) (lf 135804653068487) (lf 135804653068487)) (lf 1153058410315284696)) (node (node (lf 88520954912905) (lf 8855211860285916020764) (lf 88520954912905) (lf 88520954912905)) (node (lf 12752216234) (lf 8486529196882861523002) (lf 12752216234) (lf 12752216234)) (node (lf 1826911) (lf 693636812966674454) (lf 1826911) (lf 1826911)) (lf 3375405))) (node (node (node (lf 872488965) (lf 3408241) (lf 872488965) (lf 872488965)) (node (lf 1335331) (lf 8855355982071061905448) (lf 1335331) (lf 1335331)) (node (lf 127008023044291) (lf 125359358771296) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500738601) (lf 8781541979780278698016) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 647215) (lf 1117010364392734806) (lf 647215) (lf 647215)) (node (lf 96768366002312) (lf 8486511174787770613804) (lf 96768366002312) (lf 96768366002312)) (node (lf 12396716473473078771728) (lf 1103503965234642976) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1153054011731837104) (lf 104460584615998) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 6641530511650192507012) (lf 8265096191712208519192) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 797232803100295312) (lf 7896125297933001785398) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 66526426882073) (lf 6272586616372495335436) (lf 66526426882073) (lf 66526426882073)) (lf 17248952545)) (node (node (lf 12550643867) (lf 7822239228152575868956) (lf 12550643867) (lf 12550643867)) (node (lf 4228341807) (lf 9150593979034708475980) (lf 4228341807) (lf 4228341807)) (node (lf 1585320401457315920) (lf 7231916392896497319958) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3244351))) (node (node (node (lf 188423) (lf 3441021) (lf 188423) (lf 188423)) (node (lf 15369347241) (lf 8412724196293774934056) (lf 15369347241) (lf 15369347241)) (node (lf 12175328513094859710474) (lf 9150666049822886068324) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 131407411765419) (lf 8191210143922015158310) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 3288473613) (lf 8412417942723020161048) (lf 3288473613) (lf 3288473613)) (node (lf 1417261) (lf 8412535051706494795828) (lf 1417261) (lf 1417261)) (node (lf 12544308436063486623812) (lf 972888578441543754) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2023669) (lf 1071965570348154950) (lf 2023669) (lf 2023669))) (node (node (lf 100615985504407) (lf 123155503644696) (lf 100615985504407) (lf 100615985504407)) (node (lf 34638307581975) (lf 8634040096878999814198) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709622493337) (lf 891789699013197836) (lf 123709622493337) (lf 123709622493337)) (lf 3326221)) (node (node (lf 88521223397517) (lf 112160655638556) (lf 88521223397517) (lf 88521223397517)) (node (lf 499745) (lf 8412679184486756958292) (lf 499745) (lf 499745)) (node (lf 7181475939) (lf 891795194960723990) (lf 7181475939) (lf 7181475939)) (lf 3244363))) (node (node (node (lf 11342585993) (lf 837755296490422283) (lf 11342585993) (lf 11342585993)) (node (lf 56628540203047) (lf 136350717116456) (lf 56628540203047) (lf 56628540203047)) (node (lf 1495239061920104516) (lf 1103490769484300296) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 15906480301) (lf 7305793455477668479024) (lf 15906480301) (lf 15906480301))) (node (node (lf 1543675923) (lf 6715389545532692463640) (lf 1543675923) (lf 1543675923)) (node (lf 3288719403) (lf 7896161325630509187124) (lf 3288719403) (lf 3288719403)) (node (lf 52232775720983) (lf 7969687068957837836296) (lf 52232775720983) (lf 52232775720983)) (lf 8121147495)) (node (node (lf 48930482233367) (lf 6715371533333206204444) (lf 48930482233367) (lf 48930482233367)) (node (lf 8120623129) (lf 8855491097756464660534) (lf 8120623129) (lf 8120623129)) (node (lf 14161633435) (lf 8781370836397368541204) (lf 14161633435) (lf 14161633435)) (lf 3326235)) (node (node (lf 4228112407) (lf 128653330300956) (lf 4228112407) (lf 4228112407)) (node (lf 8338874188302428700867) (lf 8855473099850629562452) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1603345245998456900) (lf 720660609754202138) (lf 1603345245998456900) (lf 1603345245998456900)) (lf 3359063)))) (node (node (node (node (lf 1106053) (lf 3309929) (lf 1106053) (lf 1106053)) (node (lf 88521357631641) (lf 7822239234749645635624) (lf 88521357631641) (lf 88521357631641)) (node (lf 56630687883331) (lf 9150621006130030886998) (lf 56630687883331) (lf 56630687883331)) (node (lf 1071983720075411622) (lf 8781442900588476366880) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 112711552966797) (lf 1035927978913873974) (lf 112711552966797) (lf 112711552966797)) (node (lf 57727649128487) (lf 8855274919476792344620) (lf 57727649128487) (lf 57727649128487)) (node (lf 7449731143) (lf 720657312494387220) (lf 7449731143) (lf 7449731143)) (node (lf 1076488969238724782) (lf 8781650074967428808752) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 117108525670547) (lf 8633895965198249279512) (lf 117108525670547) (lf 117108525670547)) (node (lf 1450033) (lf 125356405981236) (lf 1450033) (lf 1450033)) (node (lf 9076798002144061571270) (lf 7305577262904345001996) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1007723)) (node (node (lf 720660063086346376) (lf 6862999529118679597084) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 499771) (lf 8855491099955487916090) (lf 499771) (lf 499771)) (node (lf 15101321431) (lf 7305631311597431685142) (lf 15101321431) (lf 15101321431)) (lf 3178801))) (node (node (node (lf 9463472261) (lf 3359091) (lf 9463472261) (lf 9463472261)) (node (lf 1859747) (lf 8265096200508301541416) (lf 1859747) (lf 1859747)) (node (lf 13356277897) (lf 126458870415456) (lf 13356277897) (lf 13356277897)) (node (lf 13282196226605860044840) (lf 87967910199328) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 1433745) (lf 15033491552) (lf 1433745) (lf 1433745)) (node (lf 90068884478223274941366282) (lf 9150611975841031946284) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14430150867) (lf 96764875636784) (lf 14430150867) (lf 14430150867)) (node (lf 140753663525040) (lf 8781650082664010203198) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 7822230220957683957892) (lf 8855392002071987912728) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1080961228892078224) (lf 112162400469046) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 66526963769369) (lf 6493974566855176880140) (lf 66526963769369) (lf 66526963769369)) (lf 3318163)) (node (node (lf 12550627475) (lf 8855256896282189807644) (lf 12550627475) (lf 12550627475)) (node (lf 105015911309471) (lf 9150611993433217990732) (lf 105015911309471) (lf 105015911309471)) (node (lf 141302345490649) (lf 8191147084731138834454) (lf 141302345490649) (lf 141302345490649)) (lf 3408193))) (node (node (node (lf 1237127) (lf 3383707) (lf 1237127) (lf 1237127)) (node (lf 12148121733) (lf 123156577386536) (lf 12148121733) (lf 12148121733)) (node (lf 129206375243971) (lf 9150666050922397696102) (lf 129206375243971) (lf 129206375243971)) (node (lf 1071986469458493610) (lf 7969786166841337839658) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 5435957257) (lf 9150287705672744402968) (lf 5435957257) (lf 5435957257)) (node (lf 11068316686594672508940) (lf 9150404814656219037748) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 12544308436063486509076) (lf 118755511042136) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2023635) (lf 118754235842640) (lf 2023635) (lf 2023635))) (node (node (lf 118209782210711) (lf 125354526933016) (lf 118209782210711) (lf 118209782210711)) (node (lf 135801968320663) (lf 8412724203990356328502) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711950553) (lf 972854492306014220) (lf 16711950553) (lf 16711950553)) (lf 3260687)) (node (node (lf 990879889489084564) (lf 116558702215196) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 4765294659) (lf 117661971955796) (lf 4765294659) (lf 4765294659)) (node (lf 15369789635) (lf 909809595080851478) (lf 15369789635) (lf 15369789635)) (lf 3490125))) (node (node (node (lf 221195) (lf 1053928083772227612) (lf 221195) (lf 221195)) (node (lf 88859811120685952419553286) (lf 7822230229749414133804) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 112713566560397) (lf 1103463281961631756) (lf 112713566560397) (lf 112713566560397)) (node (lf 110620845065368920025317422) (lf 891809488611885104) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14161191059) (lf 8264916047727113371672) (lf 14161191059) (lf 14161191059)) (node (lf 3154468903) (lf 8634031088580233429044) (lf 3154468903) (lf 3154468903)) (node (lf 103367511405016791359471638) (lf 6494001586253917896712) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 7986798647)) (node (node (lf 2214797333) (lf 8633832917002489233436) (lf 2214797333) (lf 2214797333)) (node (lf 335897) (lf 136351656640566) (lf 335897) (lf 335897)) (node (lf 120960373571738) (lf 855765300040679444) (lf 120960373571738) (lf 120960373571738)) (lf 3490077)) (node (node (lf 10805829783) (lf 6641602578033813061672) (lf 10805829783) (lf 10805829783)) (node (lf 14295802051) (lf 9150639019429028773972) (lf 14295802051) (lf 14295802051)) (node (lf 1892455) (lf 7969849208440028119066) (lf 1892455) (lf 1892455)) (lf 3277151)))) (node (node (node (node (lf 1204359) (lf 3441003) (lf 1204359) (lf 1204359)) (node (lf 123705863938201) (lf 8486322021404397453352) (lf 123705863938201) (lf 123705863938201)) (node (lf 12027736550504854511622) (lf 128657222615126) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 62129454243941) (lf 8191210140623480274976) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 918828892453732493) (lf 954865381221548043) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3288670217) (lf 9150503889449974857772) (lf 3288670217) (lf 3288670217)) (node (lf 16040714443) (lf 134700107169812) (lf 16040714443) (lf 16040714443)) (node (lf 62129856716849) (lf 7969885257028256448574) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117108525703317) (lf 8633913979596758794264) (lf 117108525703317) (lf 117108525703317)) (node (lf 7583703081) (lf 128654940913716) (lf 7583703081) (lf 7583703081)) (node (lf 9076798002144061472918) (lf 8191020978444014092300) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2105581)) (node (node (lf 972865490711134344) (lf 8264952078723155656732) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 499765) (lf 8412670172889455689804) (lf 499765) (lf 499765)) (node (lf 123710025162911) (lf 8781370837496880168982) (lf 123710025162911) (lf 123710025162911)) (lf 3326257))) (node (node (node (lf 10000375941) (lf 3449251) (lf 10000375941) (lf 10000375941)) (node (lf 11611218083) (lf 9150539916047970631720) (lf 11611218083) (lf 11611218083)) (node (lf 118760544960648) (lf 131956428636256) (lf 118760544960648) (lf 118760544960648)) (node (lf 13355992209000575549514) (lf 8781650066171335786528) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 1695879) (lf 15435874315) (lf 1695879) (lf 1695879)) (node (lf 129205167038635) (lf 128654404042796) (lf 129205167038635) (lf 129205167038635)) (node (lf 1761491) (lf 134701986414640) (lf 1761491) (lf 1761491)) (node (lf 974931) (lf 1071964470836527172) (lf 974931) (lf 974931))) (node (node (lf 47832447000599) (lf 8412679151501408124952) (lf 47832447000599) (lf 47832447000599)) (node (lf 1482805) (lf 8486457137089800208438) (lf 1482805) (lf 1482805)) (node (lf 136903762043093) (lf 720652913172807692) (lf 136903762043093) (lf 136903762043093)) (lf 3178761)) (node (node (lf 18143888236557) (lf 8264979100320919928860) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015844126878) (lf 9150621000632472748108) (lf 105015844126878) (lf 105015844126878)) (node (lf 1153045214564942040) (lf 855766397941694486) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3162439))) (node (node (node (lf 79790579942186610048679940) (lf 756688302966505483) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 810742502202294404) (lf 125355600674856) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 15772278987) (lf 131957099724906) (lf 15772278987) (lf 15772278987)) (node (lf 15906726117) (lf 8781505956480817807402) (lf 15906726117) (lf 15906726117))) (node (node (lf 9731940489) (lf 6862945483724127797272) (lf 9731940489) (lf 9731940489)) (node (lf 97318390292621) (lf 8412553066105004310580) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311307415701) (lf 5534689829625983565832) (lf 119311307415701) (lf 119311307415701)) (node (lf 958565) (lf 999917871512141912) (lf 958565) (lf 958565))) (node (node (lf 7896026205551489900678) (lf 126454038577176) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135252212498582) (lf 8486529194683838267446) (lf 135252212498582) (lf 135252212498582)) (node (lf 9150593986187843240088) (lf 7010456383720266088468) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3211543)) (node (node (lf 1302559) (lf 9150593952646429409308) (lf 1302559) (lf 1302559)) (node (lf 13624713411) (lf 8855446078252865290324) (lf 13624713411) (lf 13624713411)) (node (lf 15504007331) (lf 8781623039076013375510) (lf 15504007331) (lf 15504007331)) (lf 3293521))) (node (node (node (lf 24740957921293) (lf 1080956277062172683) (lf 24740957921293) (lf 24740957921293)) (node (lf 100617059377319) (lf 9150395803058917769260) (lf 100617059377319) (lf 100617059377319)) (node (lf 1062970472097464460) (lf 1103469879031496716) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507192090855) (lf 8781541988576371720240) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 945840594210685075) (lf 7822230218754297856024) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 7449468967) (lf 8486466143189543338036) (lf 7449468967) (lf 7449468967)) (node (lf 135804653084887) (lf 792708308187611144) (lf 135804653084887) (lf 135804653084887)) (lf 16577781975)) (node (node (lf 5972959257) (lf 6715389547731715719196) (lf 5972959257) (lf 5972959257)) (node (lf 11511308763640348606488) (lf 8486457139288823463994) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 1810637) (lf 81370840432660) (lf 1810637) (lf 1810637)) (lf 3211559)) (node (node (lf 12819095707) (lf 9150359772062875484200) (lf 12819095707) (lf 12819095707)) (node (lf 14295867589) (lf 136353669906516) (lf 14295867589) (lf 14295867589)) (node (lf 56631493189671) (lf 972862188887408666) (lf 56631493189671) (lf 56631493189671)) (lf 3408225))))))
set_option maxRecDepth 524288 in
private def p36103 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x354032443380b610ca7e9c2951fa5409e2d19025897e15da3d9c7fb0f653f4e06a8fd29ed307a43d7c34d0f091e0617e81eb070a3da41d9878110721eba6d0c34906963682811c3f507dd1f463da87d0976b00ec5da4073807201ca810c0270825407e07a802aa03b07dc063501b8052104a80cc23304c5405e216851ca02b0c1419a47538ea60ae2800c30f0d2d1d5e028900081631d5c0584bb388d22eca808c5590b911d263a480848ec3128c063475581ce031a039c18500e51d4602680b1009a1d443aa884510721cfc3b0805f20220502809c69f0959404614883470511403e03c8efea01b1efc39f500b809a01ec39b8f9ea0130fd4220500787b63f8a7c4cf890161401617b8f68908f1f043e6c8470f99400e18180c6a0030d2413c4fff809a02c43a888450e7e018c0028fd49ffb0cac0634f8f81623e3c0a14ffb86a20f0a7fcc059060a031a7f8c1eb00ee3fc27fbc04101413fd62d284ae9fe70d3c3c24ff181e20d3c77f4fef81720cd27f6c34707853f7606a848f1fb93e7e243804d1f3d3fae026841a9fd302c43a888450fb212b27f3c30f05990186026800700c11d6e3ad80b08087010c04c4fe5809a05ac0a14fe38c7a11427f0c3df08813f7e2d58f069fbb0a8c39ac04d0e693f6e3a880b09fb301340324fd781621d44422873f00c513ce27986cc9fab09a41394fd382e21e127e8c7d909553d967b280649f9f05ac069829505e21e127e6c5f70d2d3f2e02680609f93013401880609f8f16ac2574f97816a030433d8f758d320cd23c2c04d1f2e1fec3c28271002200147ba4f97809a1d143b28f969f133e2413b47b190521ec27e2c3090d2d3f0e02b82050a02056a3e4c7b50f911d263a480b09e0f02c42578f070ea13f0618486ac9f7f08cc12f4fbb809a032c7dd4fbd816a0cba7ddc08300c23ee63a0874c856b0e1415a4f5f80b23d7a7dbc1ff1ef13ed629185c29f671f843da874e9f1b038c1738f8c9f6308e418582cc926b24d4082810913a524d649a810b11a53ebe18282889f5b1c6c41d884d10953e4e05a80bb1f253eae21685208e7b1cf43f54f5f860a3d7a7d4cf910f1520f641f883c8eb31d6405847e5909a1f927d3c1ff07853e8618a83be83a703840e94f6381ca0624039473981be1ce23c4c0b51ec51d4e05887530f113d9e41c87808e8320e43a04eff809e02c47c781488f57215c3d547998f121e64190474b908e1d2a41bcf6706411b36366871b1dfe20da7b7c6cd1ede201a7c6c04101313e267c687808efb01447d047498ea221143a44739806e026239bc7c901621ce43ad47338efa1e1439987370e7e1f1c7c447c38eaa02c239ac0b10ea21d5439987350e7e1f0c7c4cf8900c53e9641c87c29f471e143fd87c69f4308c41394f9f87b6106a7cec3db09ea10827cdc1711f0d3e6602780d5053e05c405887510eaa1ccc39a873f0ec23e5e02f800302811e6642387989f2b07e41df4f93807201ca7c5cf8b01613e4641c87609f1f1d847c6c8390ea93e2e3ab8f2702811e7639b879c9f13001c20d41d383a63d8a3aec8450eb93e1e02f8f6581623d9439f476d90521db27c2c1ff077d3e0e18683be9ee33dc43be4f8183d205027bfc8450ef93df602a80728ed3211c3b443bd816a0ef23dfc8450f7d3dee05887690ea7211c3a94f79860e0efa7bbc0f302b11d8e3b188290f053dd60a0805f1ee71d747b8c8450e7d3dbe42b88369edb1cdc3c24f6b86220d7a40ec84d103909a63c280b10e6e1d62130c261003609a27b4c23104e13d9e05887971ecb21143a84f63807e02627b0c05906223d7e11982889ebb01641888233051520ce352873b8e7620ca1dec0b7077d0eee1de80c107753d6e37483ff0b121382421c23b0db51cf639e88429eb3083c2d84f5782a20d7a7aac08d09053d4e08e83458dd60d12389c6e50a921c4a7a8c6fd1e993d3e372872b0e1d3d3637287129e973c840154f49823a3d1e37283449e8b1ba425b85410b16047c2714f438dd204941a24f418eea1f9e41f87e69e7f1b9437c87109e7b03a41974f3b8dca1c3a3f7c58703b11f8e3f188570fdd1e8641f87a09e73009401385e49e6f08f418782c69e6b0c341624f3386160b1a798c6610afe116423c4f2f8dce17d439384e09e5b08d41ca4bbd87220e5411a830d058d1426288850901fd2ed602a80e7055a01ca5d9cbb3176a187c3158bbe976b2f1c3108bbc97672edc5da862517651c5639687149e570c843be88450f2d3ca63e28f2790521d8a05fc0bf00553c9636f85ef1e471c6c405883f109d3c8611b86da9e3f1ab435b83091e3b12940634f1b8b0a11fa78cc6f90e253c5e1f083e30db53c5607981309e271614241422d816602ec1144227845a02d41134f118aae1c52787c6e50e293c3606082289e1703a41994f098f7e3c1e42287d89e0b0444122802a8a3f0c2434a45198a3e1b5c28c4f0384ba09240154f018b1a1ca277fc85710913bf611c82c49df720ec404c84d10113be616a8ef78e361e4c41a88509deb16143944ef38da6049c1a24ef18c1e3ba2603c0f701fa075a5efc6d90dae1864309831305112f4e5e98bdf0a4e301a5e9c52b0a622f4a4c7c3a1131d3bbe25d84bd00553bb61278259141d3bae38c833d075a0e5c1c44ee984720c2c1474ee786d60de45114ee5863a0b52385c6dd0e15) (ReplayFast.packedGroup 6 0x3d40dc413382720064099511b87e2133a88cc4e10db217d288bc4b91eb5445618683c0a22712e427051118cba1ca2887c80b103d44363958728a217214439d86a6a2131fac42951078df63cea882c57d0972138a881c3ff09cd44063f288090bd21b1c26750ff8972139a87ec57f012e06bc0ed46439092206c32150fb8e06148287cc70306b943de20284e8a1eb03a42df81fb1e3d43ce3978728a1e31cbc2e450ef80e20682876c7e7099d43ae42888210c8943a625b84e2a1cf206c3c750e58a9a1382871c70302a20d72870c2bf0729437e2ea8652a1bb15fc22c8570a1b7160486950d980e2111a86bc70302a2152c28d50d58e0605442a0851aa1a706bc2b94f2f880a3cba868c7e709a1433e3bc871a825304a427350cd8bb2175c01550cb90362122864c3f109053ff625c857086470c8c7fe4fb584163ed2863c2210432031a862c10b0391430e2a685be8ee31eac3b850c1857e195285fc6e70e510cee424833b0f560e2a7d6cfad0e1542f615f838ea1770cec1c54e4b846a0b1a6dec211038d36866de8da1069a392a85cc5cf0c8942de09584e29f4f0c341c68fa6a16b01443e38fa51eda1f0c0068272a16701ec2498804a163038406350af8032097a856c57f0aed42ae1c283b2a153106c80680629097013c27a884b1e520522853c03101aa0a8c03150a58bb6194a851c0cf08d600d43a450a18062106c84fd00d1f95427601b809a9b7b36846de509b83fa03e40dc50998cde120284bc34b0281171e2ac85c18b8e1c842e047158e2a08a284ac6db1e4200ac2eb8266a12707bc1a78140a12305640b085010341423e07a81f5039a06e2846c0d1006a11b4042508b8e1218da844c1b901fa15c215cc2f704620e141a782b8a05b07dc1154ed18bc640b2761cec3091612547604ec39da2122476150878c0a182c36d50858bca1b6a841c433088142061838332a0ff0fa41f386daa0fb1f2420c475380f20be41c287529ee33dc41394fa39f4609ca3c5c29920090ae63c582b8a0f71284219507980ae080c06350778e8e1f842575075840a0562839c6610cb141c600c8f7ca0df17542fa506d8692401280ec057203941ae2c48728834b0e140f581a4a0d30e541df5067868a099278ec2071e39419629e84b71eb5418e1eb8418a0c31a04063505f81e6058282ec27320b7005420d5059894a412282bc3550db5415617885fb0d3a19da78ec3151e39414e1a68f810ec609da828c65d0cb1413e1a68f80a09b16b410a4f2b85e217ec34e8f2b04e5412e27a8148a0930c5434a5047822a0904015504587ba10ca821c4eb0bee10ca7edcf2104cd1e2e7ed878aa08317f481fc3d7083540f6101903b81e6056281cc3150ec11e661778799056d40de7b387dca06b19843945033804a0d14133500b869a40143b18f80a00f1d747c04ff18cc60baa7f5c05f1ee63e027f2c31507813f8e3958f0e9fbb03940c780391ef916be42988030b5d3f6e7b390049fab05ac7c04fcf82c63f627e3c15b0e060d6a7d1cfa308353eee3a0806280cb0134032475180b21d427cbc4991f2d1d2603a87489f3b01447ea4f8980a23e22788c07b1fb93c16247900a8e67014c3994ee582423c123c0c0510f010ad603c82b4931f122c7e3485780f63f8a42ac07b200d165624c8594909b0bf47f8484b89223e72422c0751f7520fe0f18fe49073078c7e7483589123faa416c6e51e21018e026806280bf013402f46438e2e190a322c7170c89190638b86408c7f1c5c31f45ed8dbe17b20d2c077034909c60288270810b01d4042408780ea021a15bc079056d069e03b81a6883b014c20e441b80a6106a041c0750105113603d844c8833014c20c442180a6108220fc053083d09d6028827484f3014413c427380a209ca13bc05104ed052602781488287013c0a14145809e05120a3c04f028d05060278140889701ec225444f80f6113a237c4a908dd0d0e371834289a71b8426944d78dc2135a26ac6e109a9134637084d0857301e415c445180f611421c4c71907110e2e38c838a899f1b84267482b8746263a414c3a11dc917be36f85ee8bd31b7c2f445eb8dbe17aa387c6e50e1d01ce02b80728fe320fc3f8480b907e202a411c84d10951f4e42687d28ee721343b94815907220523d3c8390f4d20164228fda8f97211441147bd908a1f2a3ddc7bd0f751eb63de87ac8f4b1ef43d247958f7a1e523bcc7bd0ef1200e40288028fd720143f547d7900a1f5a3bbc8050eed208641a88208fab20d43ea480d906a203240dc85710351ed63da882c90331ed440c47fd8f6a1ff23fac7b50fe91f863da87e08ff71fec41548178ff6205a3fbc8290fed1fce41487f28f5320a43d4471b90aa1c6a429c8530e35212e425871a9093212438d485190a21c6a427c84f0e35401602890049f0303c40278f80a063037c01b8f7c9f5f01647d74f6380aa3d8a38ac6e50e293c663728f189de30164778428980b20a22147c059051d0a3602c828c8517016414544e38dd2138a0acc05702b1057e02b815e82c3015c0b0415d80ae05720adc05702b517d637385f489d31ba427444e58dd21392270c6e909c1139e37484e68e231b94388502f8df23d3a774c0591dd13dde0fb805703063dda816c5e100551e4e41a8792a057015c0fb818902b11c3e2a486fb0e1d40a6337847880cb)) (q (ReplayFast.packedGroup 6 0x1cb42a24f378c9a3cda77ec30b1df949ee9349275013949e623184b924ef0f7c27350d388c600a41f590d3059549d600d801d24e70b1c938c0c508c549be3008732a4db06bc2ba526b835e0e5285dc07700f242ea934c0b701720b1c0148462a4cf1294932c30f018d498e163830d0721498638d8779038d48be0d7922ea4bf1574787525d8212464292dc53d09c149662a58518a4af08cc14650a9a15209d244bc34d112d49560b5861aa4a7035439952519ee63f2a7dfc03b1f7d3d7e1538f5ea49f0f5c20e524d82be417c0d04733a1521cca35ac2310d69492e02281368fc712d427b85270fc52e3e3158625171d310e3158625188549261f9915489ef149c25a84f6a3030e9c1d48a7e837b06f48c08deca48f160c27152458dea1bc462d524392a6249c1f98936a48344a42f585cf177548fe07182e7066548f638085d30c2548ee1ca82dd177948e65f883f3177d020e0178082a46f17bc8d5d1ab0d4948d62d684aea13b037c84e5233807203cc0c28130a46308d4131522f897215ca916c201027148ae36d8f172453177c0155227923a24241b2896888970f64233844aa44b193c8b74f3384723cca911c2fd06923e22041c0cb0106017a910c6610bc2115c329521f865e19a419a521d81d20894115832f066a161c39792088d1f08cc147468d8d1a0314347521b85e603743508f06a43314a4296852f17c1478e30091e2a42f16340ee514b8b12139a0e7c1cf013534d68a585b283870d1c7d341bd838606f469a52158a9e0892909c1f1242313d40a151518afe11fa457d151115d483e2c590e8a41b17d436c84e690730d3c41c4eeb85663baa905c2311f391df617b877ca41319a439452078f8a3e9479387c30016050a902c6d90daa1472901c6eb1e0148062e685e88c370bf47f946178c361b5430b51ff83c6341a8fec75d028147ee22c8652a3f319bc04b8482a2e307a48b850a9802a001485451f78cca17d266fc05700aa337a850c4b5099d356e02d8055088933961eb90a099c305d46724cdf9ab633840bb816d19bd338602b8d5b00aa33940b38ce09ab705ec0bc81711ab547d613c8763029147ce02c80570dfa0d7a8f8c2dd065d21768e3885ca3df160439451ed80b2015c1af51eb8ba61862030c7430f8a018420c51e98c9e194430951e785e23e723d7c1710f5d1cce3998272a3cb0e4416651e385fe09ca7ddcfbb0fb9478600e802300523bbc27251df8d12176c3094ffb86223fea8eec0b9016e1a5a8edc8430511476604c8f0101390ece0f983010765475e0f480f1029147560f780ef02ce425a8e9c4c123a30fb436d41838306056a35ac2f704f11ac6358871f0d69473e07d850d02c147360f78148a3970ddc1b98a1092330dec48c51c9893e192c1f68462a377431c8dd49d190a2208431f486590ca4724467810913a14726082810b1261219648189a1020e2bca42ec85d10ca042c43051c7a38e21ac0848870a38f041c0828884a38b015c0634915922a18844894f4181020ea47a051c38dde1c2a8e0c4b7237f1c0c36d51bd8b9e17a28ddc5870b8946e60fc9144899b1b1c26685ec8903116424051b78ba617d28dac7d7101d46ce3818516a36319bc04b82eaa35f0fe4204802a9e83072c7a084d4a043006481051ad8a9e44128d5c80b106146a601787489ee33dc40314e4f8b9a1b7c3664d279c9e34ac2338d269c9f11a42358dca9b87370c1a68e4e8b5f12a42d751a7a29616c2883d109224d155e2ab8f3a8a8b151488351a58fd6133a8d1c071033946862c6847ea33f154c271519d80e2152c2168442a33701c40cf51998dfe405a8cbc4930cf61fec3ac51958e361de40e451938b9e17aa8c8c4b50a5213423f1c7e309a1463e3d287eca31b00bc02f4833906621428c1c851101a17a2865d0cb0c810e2638c839b071134c669891831aca070469c4d319a6237928c5cdf71c3a06fc6a4473d8e7a13428c4d0d1109d461e88484cea30b1b74385883b1abf202441186c10bd534c66af81c31a61460e0de81bf1a2546060e08d3ca2ff0c2c11c828aa2fb3dcc0a0517b860a08cc153828a87130acc42487ab071145e638e823d847a1b6a8bbc6db047a0e52423c84708a145d62dc85a2a2e7180420f517181e23e3a8b7c4630afe44728b6c07b092220128b5c2fd03e61f0a8b4c50d07ce10ca8b3c5a70b2545960ff838d0371458e074916183f2031a8afc0e903f6031a8aec30305ba391611a82c499ff009c89e8eef026133ee67d8cff053239128adc0e522b300ec7be4cfb85420a4c14f8cfaa2af1094015515180ae454285bc4bf21a514ee2c3853b096e42da8aac5cf0bd9454e23484671a29427e84f841882e734740b98d06a2a3016c28c514f81c2346a8a6c04502693ee6307828e81073ee4041514b9006214a8a4c0d7090e3e3a8a3c63d0cf1451618680c6a287198432a514181de03c46844f8f809e3e3a89fc049005544f62ee913b8e021b6a89cc0b9016e1a4a89bc08f05d544d624b85f9083544ce0fe80f902c144c618683b8a25f0e3479a433785620e3a198c337016e0cc2896c58d012e0772507ca0f225a28443168b14a25b18c43158a0a941f2c84507862f162544ae1cf8ae29b470d2c6d151298b9a17aa893c4b50a4a1342892c5830e51448e2c184e0a2431bf488fc72b0e21447625f85728273) (q (ReplayFast.packedGroup 6 0xce15881a300660e643968b8d07161b8c1cf833b06ea2e721c5c99715c24a1422482b107162c7a63fc6e107152e3663f82bd036e114c1cc872d0afe11544368b8c95bf0dd4629486d86ea230a422c3a313510e6656f886d0afe112415881a321363ec422988451b021ca436783610dca32141cc83a72539321637386e3190a4a64371833b17253216371833b173121b656f857f08a6115415884490e5221b415e81b70afe2e32436cc6510d92b760598adc90db1b9c371886d11812b7e0d1857f0562112463f90bf15bd2b8636e86e115f10e2e38d8c7b0f5a1b241c58ae295bf265c5708c690dc22b7a63fc57f08a611540db82bd11262e364458add8056023c322403383460b8c019840f15ba31fc5c64add88920ac456e899f15c22bc4584839d0dc21c6c63d87ad0d920e2a207c455190a22dc15e81b70afe00ac2078482990b0ac42248c850dc630ec1cf8c87a53230ba642c2b108923212641c39f19053216582899f16121b7c2e783a318f52e3637182b106762e32641cc8306ea30b2641c6e3253131fe1cc83a7137d00ce171804b006531ee38b90ea98e31b542fa4c6f842234d25c0c37517d12b6e1ba8bf6926b1c5c0d188d3a19e021a459c399074e270a457d299162d21860cb886091574a645f54875873e4a62436d2991171217629185310a4a22ba025c57f0892120c42e804b0802068c1588adb0dc626f45c0929906762df2025c85d08a615fc24184550802012a081c83b0e15012e43687ed108a426c2b781a30562112494688ab0096040c398839f0dc21c3437d86fd033631c449a8d7d06c60dcc292890e82070e7c37083f105621cac637832911664a6443a888f0206472c46748b3873e0fc443a888f0206472c469404b9f621c748bc88b3059a0c0c6378731009610d478c4c71a53221946be85330a4a24fa455c44903460ac44554c6f846a0b34636c30f0d61223e0cd843b032d21d637085230a6214cc0cd89552532258242ec57f0906115415881b7057a21742bf8483080221d243bc3a3134121d637082bd036e15fc24183f103461154158844908061fb401580b3251a319444788750216040c1088d6b0b4e359a43ac875253221da635c39f0746266a634caf315ee229636f929890bb11242008403005622144538871114a1b8c1d392988333015c02a819910ba35f2633c3a31349040e085810298cb0e7c1d1886a911f223494c888e80971cac94b86168067012c422886d00652b4e1b58994925b0c3c35748b3847a4212455c6e115c24a5244ac7eb224d22266b183c71ac921b600d8019059a03040dc4845816e02d4166802503711fb607a81368e9b0dac569436595aa0dac590403388a60b8c2bf848300961154232803282cb14ac496410d832e157a081c4d70fda1de4043c211038900ce0d182b10e5221b401989bd195d00ce6c0909b059e043418182cd0042009411c80c7026e07d40b28365006604240858103108a021c3a68f91115622cc656410d9b02426c16786b7046a4a5c16680bd01820bb4185802b027203b4444810d0212042c44a8845010e1d347c888ab116608a465648b3886a10ec6378c71242631a2455ccb3198a424c6534895990e32346478c8518f64a4c64148899942327c64e8c771946326c649848b01a207cc34f804f1fd121b66c0909b046a0b34185928e80970b8c2b7857f08aa0ac416781b7071a0af4394804b00561916201848286cb328464f85ab192905966468c8f0b5631fa025c6cf0892005c02b805900b604dc1b0852100b6016402b805500961b94232848307e219140b28889238e21b408588ab06ca2252436c05900ae0154422886d18da31ac1a78c689113328464f8c9d1932319c24580d103e60bf48d44165990e319463b8c8b191a323c63d8c8303e6059406b849501de13d417e8f8e8c8b1b9c3728885111a4a4444788890b9e191425a90ed103d222e15d81b5018d21ce459888b10e6228c38b9194937b0e641d389bc995f1b8c19d8b84995b32b42d385ad195d3606186916503fe007c0634b818dc64a6c5c04adb95e6266c56d8af715c21b7c2e7839d21d535f66b48d7d0b56360294ec9c506ca26aa94dc39906754a6638b85cf21d50cee38c833aa32b1b841d3810b23294a5e1878692a52b265c56fc8490f56206c58f86450d92173c1c58adea51f1ca437286cf251d4a4e02880dd03e60d3c2458f8a95c31c6438b8ae0a52314c42928b00a51f0d846698b24932f0e8c1cb899699a70dac56c4cad995a16ac669528d83ea08a2945c37914194a2638b8642a50f2b841ce89a4a50b1c5c58f5091840a4242823c251208d1d4e0f587529ed30a647b4503381e640ca3f1c6f10fc5489624f922480c3035c03047af85321eba8b5c05122d5459e2459166909707c442550ab85f242aa795c2971e553f4e1788fd29e0b035c78244f78de213da941c1ed034d472e1bd91ca890315fc24051c18dd247028b9c49722e5458e1839162a2eb07ec8ba509783de425a940c72f0d6d49fe33386b6856b0be415a498f81b6263a42ac48f10a916560f98594908b00bc42250e58b064392936c58124d948be2be922e9f7f0aa47df444b890e112a8fcc58d23f1060e0fb81829ff7080c7fd527d8c3e44a27dcc3131f713f961038fe4a16f160485b482d8e5a20b285dc3992175437e32f90de8a8b) (ReplayFast.packedGroup 6 0x112400b887305620aec15e88790dce29544cb8033108929563978a118af61ca24e8c49f0d65265e3708d7d251227444cb86730c2e093c14449d18dc235f49448673247a265e38b86e110a61fac63d86c716322c1c298911b258922ce26381b70ae51e8e3d187a50fd61c6c36184d491472c446be8b0e91231c5c868487990f20ac400b8873006611244488c6b114622945fc48a38dc62f9c6be8be518f64a242e586731ace2e02448c879073e21e400b80330892224445185231fc522be4578d7d181e149461448af984e149460648a38562228c45289ef114a1b8c0858bc507e6135c3f487eb101a214c456c6c10bd922a619486b69147313415889e711431c5c371810b21a1227e88484d6912321e422482b1192521e615880170066112443c88ac910f0fcc8504885896a0fcc8c34879915e2c7a439c3e50936118a438c5310a4e301494c8c0090bb0de4509485b962a441c4528b1c8da710f401e8444806716040d78573072a1b4c26383eb057a1ca4231872f0172030c05f809103b6076408d822a802f00cc935801690b3127c34b477186c62d121ccc37114a90666508836715ad04369268afa817b0edc1c7404b86e225e200bc033002e11542298395036e06d4010805500b60cea010c2470ee1005e019857f072a06d40db81a3190e114c22a804b07321b8c00b8c6b0042228c5ee8bd917c21dc411f8a370c5e21ba010cc6b0dc62b6c38b885910e20084108807d24c1005e01984530afe0e540da804b0ade068c643885b002e015c02d80bd0fda008403e8873071e0f0487d810c8043005c01082eb06520992086c85d045a015c02a810d033121be38b85cf0d9f3c8c2f5404b8e5e1ca4367838f0096015c02c80bd1909012e191804b10db0c54359439980660e540db845510b6008400b8057045a0e6242dc03308a60e540da8859871e0c8c02583150d611dc6191802b012a0baa207c7170b9e2742025c323226e031a019c8850066012c2078077056211243b8871700ee221c4cb8c7e8ee31b8c42c87712536227a42cc6e300ee4a6c43747718e2e01dc03a9194881f01dc03a88b3112221e445488a1218a1dc485d404b80962e34436404b8afe103c373872905c6012c436440f90da06dc2bf8455057a00cc158844910b23252025c04b081d216642c885b18ca2292964c211041a251a963c11700554b1636e8c7b2587172c2fa52c18de62d5293bc02b025e49da95fc37312a94af606183c0a03f127c3584c6789c2138c1ef901e881b0e7c63341298b12103409452bb8dba1b7c58a51038b124aec07a9102a57716241ff8f5b09ce154c097488b836e0af42c4888b0056023c2068482a573009c00e8134940b0de450252b786e229ba95ac37312d14ace20091f8a5630dac5b04b6f86d62dba957c6e50e5a1ca2956c4c1005549660a8925890eb1b8c43a8c52a557321c63052a987e247e2564c36b15914a9e10b80c6a54b0a0c30b52a3843a04d2430c6e110c14a1e1cf8996916722cc94352a189aa4a7e3f5880ea53b0fb41ef85f4925b0c0c49652958e020d6a949c49f0d594a3e1cf884493470e8c4d1528b873e441a926c37517fd471e37f8612a3531b6436a8516a2f310048db510d8e2e042c4278c7b0f421b241a14acd86d62b32883c3a3134d43f66478b1ea1a331ec42786c721a143b60d18086a1d71a6c69a50bfa19e072a7f4c7eb09a936062e6861f230535f62e88c7a8e93014c3a44d6b876e0d726b3c6f90c2522be3708845115d358e1b88363144d327e64f843c99bf0bf43d741098216042446c4cc58e421ab2659c02b195f130c36d4cad8e5e1ab2653c0f306bd328e504837916153286261815521f5327e220855d1ef9324e3718c8f073e324a64ec0dd1fd1326e1b8837514cd25b61bc896c990f1b948864add8e421ada456cc6b18d122ae39785c4806700cc442c4550afe025c44288ab03b615cc2638235008a22b24ded28b16392306926819e910b025c2bf8455057606bc15e90fd216e07642b980f703061b5c1c881f9110a011401548ab835a08d4456804923f1221602c8c84806715fc0198573098e21b44428afb137a2fe437184550562112456e88aa910b00cc436857f0ae6131c369911d08aa11244428c9b15ba0ac4394839f11821cb46434c9b8dc211541588449132e2b744574c998e161bc458148958ae61b4c3944885806615fc2b98b1f110a22543968c8e912b15fc019911d10da2c7c4598895183d2b7612d82351159225637089ef1876042c44a8adc910b1b4c4424add97321c6442948ad859a02f401548858afe1ca2436c57f0ae6131c36c86d70da6447415882bd07221ca444288ad0e5a11542248c8f10da00ac12d839f11831b8c64948ad857a0aec22982b115ba4a5c1cf86e308aa11244608bf91156096c456802a91831b8c2bf845508922304643825b0056016402d861d18f6174445e4c878dc64a646438c991936042c4f34c9b8e2e441a64cd299182523064608c95805602543224c8d86c62dc256ec72b073e114c22a857f15ba41e43718449191a00ac12d8c8f19274a6456f4c8f86ea3182646c059017632161af83c0910b15fc2b982bd098e0ac422a8449190a31ac63488851917096c0154c858dc2211422488930056096c430c8af163d0e6609b802b00aa337c430438b86d62b3a19dc4010881)))) (q (q (ReplayFast.packedGroup 6 0x26244c8872b073e27420e3c017038e11c43ea929d08c6127c4508c8e8fab005c0e3847102160e9c2248abf178a020462687a38dc20fcc3d1847306861f54362885087d70fac8e844718dc221cc224928514fa0ea45068853253a118c24f88a8838f158c00b81c708e24a74231849f11421c5c1ba8bcb158a02048ca81a30729159e30b86b1247a3d7a238c1c70ac6005c1ba856708e117163888c5288e325b43708717074e214c3f587d70e361de4085844913a629c4040899b232a11c40e581a3041615cc2e284b307d6134423185ad112230b2538c6e106731c5c38d87a517960ce44f2c6fd0e21274e37083a70e361de4085872f0e560e540d191950102021c5d7496d8dc21c5c1d3871b0ef2042c4b684491572266e37089d092db1cbc395839521da2ac2496c5270a623002365c6e110de0d0c365870909a122be1088a9c838f005c0e3929d08c6127c38b86e110e62a041d48853115333143eb88b30dce11245768893010211cc1f884410bea00ec36c86d52129228e1b58a7091431cac35641c78ac6159c2b180170e2e071c57683a310ef1c5c430c6e11151071e0dd86e115ce29ec43b80810e361de443081c7034615cc1f58871a526118a0e3cdbd038e2c1410588aa90c31cbc1ca8b050c87068c6de461d959249ec79990d3035e42dc0ec80c5018615cc0ed83910dae060c6424563802e2b244b685630c86218430e89d30b02321c56d461d86ea1b8c79982b110e611244508aa907421872430c017159225b493a927b10e6266c2c090d3035e076422d81db082604d40c78191087d190e2b18017159225b44308bf90dc63ccc15888730892190a430c449002e0ac4564896d0ac62182321c717074e22946be864317ca19cc30b486194ee0ea4634485ba21e492219ccb3706720d0a40fca7d075228322b1c017159225b493d8f33056221cc22488a10ac6216c370881f073e318430ed29918f64a244f285cb0ba219cc2c081af0c3a311a40fc81f1639216e2b18017159225b493d8f3305620dd4370887308924a1440f8a7d134a0e842c081af03b6214c2b9887102021fac25984d0903f1b8442d83a114f629d44be83f3217216040d781db103e15cc08087e70966135242dd28918f64a6433985cb1342228c2c081af0c3b187436b85728ac7005c43088a123022b2493a81bb026e25b415888730892216c2b18c6091431cac4488463005224b416348918e564a4a2b1c3a30dc20ac443984492532158c448857b190631ec9448d7d0b9619cc6b38c269123042c1d182b10892321c3709299185a22bc3978fb51121158e22482b107461b8494c87170216084445087250ac622bc5748d7d11221c6c2918779205e072c0408ab495d30e8c94c8363166231ec37e85cb0db522be38b8ab7176e1c6c04087790395228610885a508920ac41d186e12532042c0dd927b24d23ccc450928d190e342c55b8081176d228622483a30dc24a644398573223a1b5c36c83eb114222bc231849f0c39216e0dd86e1250a216c5069299251231ec45186730b96359a430c017159225b443048718a461b84224911d10e21cbc2df486188920ac44304a0d8dc22832564c025004e49ca506ca7d16222ba41f9899f8102214c3eb847292db49d494e8463046a02fa442ca7d15d20204930486187460dd4430425b8082026a00bc25b002e321c2b3c56707291dc6442877115f122161ba8ac8802f005c086404b97020d0a019c36316b5005e87e804b002e00cc44287170dc225b452a86e713520e7c428880d06ea279492489cc92db267c4ef488584b60e8c442857b071e0eac3978af704161712442c04b110a093c1cccca306ea0e62025c5a5110a012c63083751419012e00b80330b4a22145c6824f12da012c4d3496d849e0dd44b64b8d84b60e8c38b86e10e362c1e3bc87bb04220e8c1ca838f03460eac6de83d300fa0c5c1754885802e00cc4428b0718720dd45844b818d961352583c6e10e2e2c1c61689df175e0e8c4544b07960e267e1ba899e960f0e8c1ba87170dc22c144548ae4910b221487e4ae186ea2c7a442c6e104b6005c0198717110a2b844d389e5139a0e7c4544ae18e2e1b841d18211160e1c6c08587bb0ef2021c0e581a300fa0e4c17583ab15c12c1e38b86e1162a2bac454c85107e620348aa4885802e00cc44288a906ea26a2454c37507461b8422489d106f222a45054af78e2e1b8438d86b70f762b8618b83d293a3103c4cbc6730d59221612d801700661c741ca856f06ea2212453c7eb09ad22164d488a719a60e8c298871710e61c041c786db23922214380852106a2185a453c9971352229c6694997846e21e2453c6db0e0614c438b83a3110b1b845768b17110a2c0a43cc3ed0bc91d361ba874c84b721e400b8033160e265c12d88a715b62bda453c2bd13a22c1c1588ae084b7005c15e8879160e265c15880330e4222cc12d8ae1114e2e02570cc6b08922b8437183751afa2fc2570cae11afa2bd2583c72b05ba1ada4cbc99718c221e44cb8375160d2e068d785f507da322a583cb1d141b0de41278a0c932f21e415e80170066265c5c689d108920ac458386e11701274612d802705ba27442314b8d8dc20af4158803308921c84459825b160e2e061ba89e9073e35f2583c6e1074e443256bc1a32239096e2e985f504b60f7c05f8462932f) (ReplayFast.packedGroup 6 0x25f453b85cf002e48bc42284b90afa22cc2b981b510ea11cc1cf86e30e2e11240118871139a277c4c8884f10a2202c19c915507e211b427085230aa634d410988d690e3005c25c857d245e22cc2b981b5004629dc2e7884510ea11cc22489bd15622ebc040887107e213842738553114a04ba4dec4b90afa15cc0d189bc94ef21d4629447383461c5c95d8a7f112a2a7423986670e5e269e4558a770b7d11ce4d38b1525761c5c585884f10a60844405877708e6071254ec9a70346008c5758b0b0102214c3bb8dbc94f71bfc36d4a778a9e089407486b690eb0dd443a89cf802e48bc4d44875908a005c91784b90afa15cc0da88b310ea25f633383ff2206139c01f848290eb225436e81a30e2e1124011884f10a6202c3bb87d7039236f4043887508e7040427383f122a9008e23984630052008c00e92770a9e319a239c72f017222ac90a85be839329e4572808108e607241f8810109cd21d6573808114f5211633480170dd22954917884512fa21d24dec7170dc60e7c4298777010e040408284e30aa625a243ac717073e1b8c38d844910ea0ac46208b0713e925f61ba8845802e48bc374866914aa2112452c57d0972012402284e6908b4aec3348717089221144d48b17161a229438d82b1160d228633388a091e71b9437e86da915f46f4453d1a5101d22561d183a112f922462c68f5490c3326c4de485987e6171240fc37b12111f561f991008f770a0c94a47a386821b32365c0710889190e5458aad027e23f22e1c53116ad11c6070809885b3041c48441c794e22162086c5850b7d005e0868bf9002e19a433381c7021a0b644eb43398f26208416d84710c7d0b662e182d9074e1c5c3718017021a19942248beb0c860ce43338ba10cce1c7c4f288908c8719a455545c386ea0b6219cc08110a2103c3c987d485b32bec086c0170cce19a422481c7021a27bc33386650cd2313416c8abf178a0e9c08587a285b34a1440f410d8e2e04342e183a50672218400b86650cd2199c0e389e7067204342e18081074a1c5c3708851232a1e4c0d1839505620b6219cc0170cd2199c0e383390cce273a19cc10d0b86005c33386650e3e2ee408583a50e2e1b8419c8853109e1fac3d086ca8b87005c3348667038e170c4c9461d914e203a2e1c5c30c3a04341d388768b87187400b86690cce071c08687270e3e260c1d3810b0e2e1b84224929910a60ac43bb83950346071410588af06ea08342e18a9f0ab623ca30ec0170cd2199c0e3810d0c3a199438f86430e020dd43888ab68c3b19a430e87bb1326199c4398669157a0fcc33487270e3e0e9c08587170dc211246be885305621ddc3f58363072a135c26a8a8b034615bc29184b5010e46cc2df8c0a8f77199c3348aa08c3b19943348ab8821b043400b86691501071e393861d24d5043600b86670cca0e8438b8aed10c22c5a05ec32d0d6d005e00b80bd038e15fc57d810d0e5622541b187110dfa26ba086c0bd0219005e0e3857f1166005c3dd8a7694fb0dcc49d4a77889202f457d8bf917d61b8c1d3840f0ce60dd44508bfe817b005c0e380bd0afe22cc3dd4a719f821ada506cfc50d6d1eee2bf87bb13a706bc5de49d18e020d7a451c6fb1e9d1eee20084830e720cec02d87ba911b1ce4223487b8ade1b6a3ddc6e70802120c2fa86d90daa010484a45c58dc2461a1c5c6e113a2214a05ec0bd038e15fc95580bd0b8a071c2bf801708921eec1c5926b190e0ac4592839f11490e2e2bf84491352264c43d839f0e2e1b841c5487b873e1c5c370857f08a61124395887b2532103c42882b10ce620341ca836322aa06d44dc83f1111a0e3a3ddcc8718a50e2e428880d13a502f61ba8b1f0b8a071c2298017089202f43dd838a912b06bc44a47bb8b9e228c1d086e118f60ac49358ad2817b1eec54083a10179274e2e7915507e2120c35686b700fa19cc18b863f21ce0b6a05ed2850dc202f2435c32d0d6102f62e7857f10a231ec207880d056219cc8aa926b017a0e3c1f8886b111b0ed424180c701c61ac23ddc57f1166268444681af24d60e4418683b7058e031c00d808d03b24a8c0ed45c5802e1eec2e28375191a448463049d18fd649722e2c017038e1eec1d386e1089227444e985c506c62d9a2e2c3a70dc211242e289d3a5320ac438b83a70dc2213c405857f072a068c8ca915500fa43222e2c57f074e042c4e98c530dfa17124e9c7170dc21cbc3958c2d109e1c6c3f38779224e021c56b8c1093a3005c1ba87bb8f762c7a4cdc30f071d25b61968325018d1eee3dd896c932f3ccc1ad496d88922c5c1d1899a8f774a141d186e108922c5c94c871b05621eec3bc839503460ac41c783ab07461cbc540896d16191916044864492db08446de82d307a522461b18b2c90e311cc8da85ec8f4702043d1464386c62a122b1d29d10e1071e2b1926b038e275c0e38bf9038e158c00b8891253a118c38b8afb17462aac04083a70dc61c6c3bc92930e5e0e543218be29123071c00b8449115225b4371889092db29dc5798af907521b7c207872b132d22a61ba8afa91231c5c1d3871b0f2a2e8c5558beb0102103c3eac2db08e319cc18b86b0838f158c93581c713de158c93581c7135211c494e8463093e22841ba89f488e3005c2b1926b038e26a41ba89a908e20e9438b89cf10c2279a238c6e10892)) (q (ReplayFast.packedGroup 6 0x4c1e188828a965b2cb42bb5305862a1a5a976d2ed15894c0e27a9170a6032e741d68b76a5ff175433290df0cb208d497452fd88aa11e297dc37906f623b27b4c1711ed13f1e7e38358a5f30de41b58a26a5ef160426381ad25ee31942bb52f78b024b442b98463035a02fa97ac1a90ae54bae9758f02a5e7206c3204a2b944e0eb45154a0586ea2812978c35f25df03ec36d52ed98c20acc5ce52eb822a0d12974c6590d060b12973c1150055141e28384fb0db54b96189828aa56f168c25286b090e30dd4438485d90ba0dd495b52e38e0632ba879c58721e54b8604b91a0a32b465440fc375103d4b7e10f85c096232c4438551cb878e0f247094b31875a248a509c3731425241e48391cb1661236e8e5837911b54b7696e836706d223aa96ec91b06ee289296dc37b06d60de446e50fb86f6247267dc15721f533de67d82a505420a6c67b52af8b0e4aba96cc0f70db54b5e05c80c304554b560fd85a2a54f087495352d383b206440ed485d90ba2c9284cc58d21314b462c085709ac7358c509510b840a0d623a9c2310ea532de65b910aa59f131c2b94a9d8dde30620ccca03153a0662501c37514054b362508444a5970dac48e52c5884a1112725ce4b071d41d628e90750a2d4af65748822a44f1c1c1bd9226a57706bc2bb52b5843207346414907a396241a955c0b7016a0f02951c21f0b9118fe2e7863ea22b150c88a529d86ea2a0294dc37516454a6638b8bf8a52b13048e983eea5270dac5a3528d87e62f2a944c54321e149ee3388728a4f31b5c1af527792560da459b527580e249ce2ac8446a4d33d3c16d472d8df2155a2adc72d0ab63cea931c6fd0aaf1cb42ab4f6f9ede49f2600c9470a5e3002930c52b0a6e24fa92ec375162d496e1bd8956a49b0dac5b34bcf8a562f3a8cfc11f233d492637f86db24531774914522f8cce0ffc23c427d8bbe09f430c52158a4e302a8e8c881005546d629a88e4a35714bc4a751a587f6139a8cad2b51649461e12082510055460638082830bba109c30c517986d6285a669c37519a545de1b58b70a2930f0418a83110c2d44de33386aca2372c941b18b76a22b10b421e4f578e063d5a887c3f30c3a4922886c4c1227944261ba8b04a20f0dac881c375159d00ce0198b0aa1fb01c422150ed81ba1a7c17a8836a1cf0ac416a50d38e163bec8c9493d8a6a149c49e50d186d60da449c50cf86f62432864c62d063e46ac8c94845873e2112862d07f0881024e049921698d331a461f50bb84261b848d34ae9873e2ba285cc045203142de21692a4a12b255c1b98b16a05f0c7c31686a494fb29f457d4fc58dfa3f062ae8f4c866f0c741e9833710513ed62e786409f5b45dc19c4f558b0206bc86d8577134a2cb2791c7171e4646f27a7c7951021281e1ff8a069dbf016c3b04ca38b1a328c23d4ead94720ddc4984e1f8d6e2ed42204dbda0fe10ca437c6df10dd04d60ec803f0269331605c85a2994707441a24c9b89823c0a19bc3ab066d32561bb894e99270ddc4b34c8f89821b6a646c7e7191732142684c87863a20ca642c1010689320e1ca9115072131fe18e86a498d319d461b47138df61c4a633c71718c1319624e8462980b174c6024c29846a29e2602c42d238d2f76380842d0c312ede0eb81db01c202725c6c6bf0b892e0637385d3227529fe1cf83a114fd280e1b5837914052d6e37986ef167d2cc61b888ea965b12742d14b1d9dae38ec2d58ede96231bcc3778b6c94eb0e8453a4b098ba219d43204b0782560d1257bc71f0be92ba61d08a8095cb109c30b49f7874227da56dc37b12012b5e56b8ead0b5a387a56bc5a90b4e386a569c07b22912b260eb81db01c208aa55fc66b0be92a761b18371144929e618182c694ef12dc92d4a078b16047c2a984e8939f1c0414185d30c29273637e85511e9926f637e85551e9926d61ba8032934f101423949a5840e0e424cbc66b22f125f6790825e910b155478c47d78aba3c622b1c6fb1e99008e2418739088100860ac8520802f005c2be80210e5e12e42b981b5116648bc0118667134d008600b86e90afa25f4395920909721f5c2b981a3245e00842068563132e26945848b11250a084436f8884932f1034395857d097215cc0d18c3b132e0d8c4f289b4932f1b8c4cb8779010d265e0808105220a15544b147798eea1de43d0871b0d8a0d0a4bec02112fa2c7a2b1c6650ac525f66478021802e008439585511e1d222e4cb838e91031c042ef86da90eb1c1436d487186f2281a422c3a114f10ce69318394848f031495e41d380e211020e4c6dd1f59008600b84b90afa15cc0da81a3116648bc19c81c90042008c59281d313ea1b8c1d38c410e2e433c12341d38dc61c5c1cf8bcb10a61ddc6208ac513ea02046de402183922c9400b84b90afa15cc229845503920ce445981d30042093c1b8888083a748bc1cf89f50afa199420584b909ce074c37181010ae6068c38b88d31881008633281b5111600823ebc7d7002d072600b81c90faf12e42be922f12fa15ca0e9c8ab03a63c4a239c665236d07260e48375139d07261ba81c888231bbc5e041c9802e12e42be922f116615cc0da80230dba0ce40d1871708920e8c42987770fae10440e48dbd15da02045404411961a091e1d180870202139c93c841107be091c05f4339802e48bc25c857d0ae6) (q (ReplayFast.packedGroup 6 0x15da10ac1bf042950967d2841aa84712fc2bc414d822605342a0819ca843009c26290ad277f4efc2b842bda83e0af41c7541f805606dc1c8445388a616642b8541d8dba1894419541b868a01149fb54198752208aa0bc5bf282b1c9c356541387e646f216fc2df0e713d3e16d8f4f0bd950461bd83751205503e38e87230d6d256e310895a9ee73dcc0a2540d88521472a05c0ef02895026194927ea62707bc98951838b9a460a78fc0c30e3a1c8c78f5407894a184aa02cbdb0a6e24caa01c5310a6a252205ec71d0e4602f2a00c61f13d14ffe192827f055d43d6392871d0e4643d29fecb4f0d5943d694090f521e14fee3808360a7f3198c2ed8654a7ef0afc1618262a7eb4b64015532da15a48b6916857087370e6c99653f3a202040a9f8c03f01414fbe2c4840b09c14fb6971802a969f12945a7526d88b249b29f5c6650d59269610089a4a7d3153420953e78912123473f53e58e4e07629f1c4b727c31c0c0a8851ca7bf1ba42be8728a3971c9c1754037806e472a170c2e10661435625b90d490f721ec1ca53dd894a4f1a47fc6e10dc623fa95dc5db25754f6e07a80f70ae5162e2c584e6a7b30d249ea48c991ae0dac46453d7982e25742948bf0a7ab0bf413b53d385e217f49d853d19c2a0f1c7104df380f201dc6f953cf8dfe09f49cd802aa79b0aa4119835106220a22937c49724dd4f2e2c484e89ad31b844114d618c563c8a62bcd1d1ac206fc6b44c4594b2315c52e8a6b0c3e298a52ccc452796296c3128a58a79718843158a60988b18a43178631188925f601d897c98af315c6278627188d315e311862d18ad4f261518fd8a78f0c543494ceb82da05ec0bf8cea847b08f4162508983fe0e3484453c5847a3cd26c4c1e51b114f0e1ed848f0835491e2a69246a78303ec0b053bf840206e29dec20502bd34be03c80771a5d0ae66898d071a12343415c8d0ea6eb0d349ba466d8076099412f866d0be940b6072902ca09b036c826502ba05600647b153bb84720c2c14453b981e63e4c0ac53b7a70e00ec05b8f7ca02b039c80a4ac9959207dc0eb532181f24c829dac0e504554ece24d83e508654ec685a841b1fdf003c00a8f9c91b323644f0820d129d2366109821111b1147e1848fef0a3d4dee32f937aa75f126433e53ad88b242b29d5c0f302b94ea62cc85be958f0dac1ba8ac6a74f05440cf501b8092406c13353a5890e12b29d1c04904cd4e86015939f82220d12861c5830e5e430a9cec07126d54e6e2ee842f0c314c969929308a73318ac9cbc6df230a1af435d86ce954704942a984e491ef1b642b9857707da319247acaa311ee14c447a539595522ac429988fa954714dc29a8aa2a7271bac89e53918b12120a9c7c5db0c294e362308570a717156496f52538b9e20342f5501380924c5a6b1c2f124a51e366b1837106ce2b6215bc0dd2025002634f80dd0c7a0bec243807700121ed433c40098f1a1d6c00482b69faf01347eb479f81ba0c8425687e10f3d4e261a2825ea70f0aa49c2c23305111e2e1a6878aa70712242789062a7030c2c063537f891e0f6c20c537d83d2050a825c1f120954a5e3279296a6f7175432a537981aa018a9bbc7431f95224e449937700b2015c1b1835f11394dde9bb88c30dfa224c1b1889ca6ef0dd4449519f8b16467a9bac34b1c914dce20291f69b4b0d2c1a48da4a6571b541af473d8e7a1c2a8f6c70123d9430633190c0a6530c3c11e91e4a59f183c97240878746021a855c1eb21553f4e1a68fd29d87163c76152bb8cba4ca284cc097213148be2c092baa40f16249174895873e2252240c6610901465e2bd932aa2271604967509f8afa444a0c1c0f30305156e37e855a99ff00a467f4f9786023e5a7c5c07b232d20fe0278f8a88fb013c903447b88fa1c9c23d406182d60184793883f0026000c84f517180ee45c29b8c03b1e954dbe36f8822a6db1b841cb889ea6d710b42a584449abf1b7c6af53698bea090c8d7536786f6245a9b2c54f248d4d8e1d0831d07a52d3e184915e8b6308442d84a0d941a1ab25a0cb410a4e2d3a961c07102a2152c0ce46cd909e1f9c26885c506820fc496186cca6c303040618692a6bf0554902535d8e020a0c9adc15506bd4d660a5835ea6af0aa41af535588621a148e35353864a1a1c3585351855a1ac29a7c6d701fd4d3619286830d61472e06f809c87fb175c1fe85f4959b472c73483d11c3926d64da8acca6971edc1e953498e0614729a3c3bf06b54d161538358a6871b541ae534184fe0efa99fc60d0db54cf60c982aea677081c1df53398e02186299bc67f0d0e0b328a6c1dd03b203d48a65335805606ac1c84c8f89820fba54ec703191d241e9228a9c91b7241c1ba88daa6670734998c39103f2320a997c25f264b08cc7ab46b38d064c94359532d85660b52539c39714e54cae2cb911c97331c6438b8b98a65319fc32a4caf8dfe32ba993d1dd0d614b3e0d692cea37f12fc8df531d818a4c72992c30306121952991c30305894c860fe815a9f7b03047de531f877a0c1c197531d81720cba98dc23505954c660fe80f902b142be01290aea62f0f7c01553158286002c402531381de050a761c4911d854c461af835b261f080c0ad4c9b8dce46fc37392e319354c3608e819ca6171b549028f53068a145c102811502b14c260a88f5721f2) (ReplayFast.packedGroup 6 0x5d43fa8538a38b039402a8489083e13ac27884ed1a0e347c0fb81891ec64c848e28b4f1e3a0a4468483131a22344c0f58d0d01ba479a89ac03d0c660f6c68c85230912105469186350bf234443849135083e13ac27884ed1a0e347c0fb8189277a3d8c0ad85611ea20aac07d84e30c2e4f5a89ac6351a221a6c2fc8633002603943e287c71e4e205c845829105363df47b18d0d02c6341c7af84f1068e0512319d48f1a4617e489a869b0f8e205c845870905220a6c3198d0d0bce52561199066a91f039424487f3083610642fe84f109da34346838d1f062607dc25291c48fe7039402a84890f8a1f1c7d28f271eda1f743f994931a22523ca48549381ca01541848b4f22c6031c80e8d1f1a2607d468391410696412a3f9cfa50fba1f143f98489094a347c27685a729223444384853902c62ed2a48c0dd0d4212baa47c5a71a3e07ec06382ed061e0c4c6878d0d046217f414b8272a91b193c34b548b87b60f6468b84371a295226028875b1f3a1f4400a8450a41701e49055487852e34823cbc2930d3e0bfc30084970f2e180424b8fa51ece106c00a91e2a90b037417f829524dd036606c81e70591520e2448d1aa90315b468c54798bf60a5c3be87870f6a415431e94791a311e6e34e85fb052e0bc4028822f001a005400282311a1e0c3416382cd059e0e341908d090f363e943a0913500c6345c66d94811a3e12640f68836a903016c2508207228a346c072848d21da07846855055a0aa51fe2468d1a9e570d1c1e042c98d3a17ec14b82f1106e01e403b800d1a1e34247958273071a0c34167878705921ed431d8676906f0bc40288f9d0eb220dc11782310ff60b3c6878677225e3cd431d8338a88317ec7b89440a8f30a5c86dc69d0bf602b40ef82f11a3618d468b805b09360f94a3c8d1321b64514687877d0f0e1f843da82b70cee119431d8462a8f307cc0f591cf9a3e15b468450db9a3618d468b8673062e1ac434e85fb015a077c178826b18ee436c68481e103d207b46858d071a3e14442b485612766473c0af8347227609dc2ed878711ee1f8423282b6a39f03940c58223055e3c6468e910517a629aa86dc5fb015a15b42b78d1f03e2341c07c90db22ca343c3be87870f6a19ea86dd0db077920e668d85f705e23dc402e831718ee3ffc244848d0916345c6918d1f00b612c468580eb1e3a344c41c8d07040a473a7b8c001001a3dc2258c5f703f6128402d860f1a1a348417882970962031c68d80e519b651f4a3c8d18a8fb01ec2438ffea39f10b414b86050bee473c1a393d51efe1cfc9e4816302b603ec89d44b19a42183c686829705e217dc187868b1a1e01e4118877d1f3a1e1c3f081fb094210b42d185a51a361a8424384b11a321194439547b9fb2336aa3cc6050c1631dc2b486daa39f473c8434ff39a0e05cc7f954459a4218d61508634904b0f2c68946358bf20bd434f84890c6a511420d46358d3e0bd42fc84890c6a1e5e412867a8c6b0f5c68a8015000e1a7c17a80dd0f2e0c8416785f90e823d9c40a806304e618d466d8d0d0bce00f4a3bc2a920311e5e2fc82f50d3e12243cb87cb0cf5339668882f50d3e122414880dd1a4251dc3ce8321059e3392a3bc7c70e8a44d4003806299cb49bc68682330bf2205c31a86370bce0dec6728d15068a4e8aa3ac3d11a1551ce14d8d20904f19ec8b387f7104d51c634d8d1aa8df123406b829f0d3e41dc7ec545b8116077211dc60f0626128c11d84332766516a11dc4bf047551860348446a72b0d14392c045026108ee307823b040e3ea425183130d2e07fc392499387420e8c4c9495186f625428cdc39f15d544ae1cb912a8e4b15e488e864b0e4a46fa56fcadf162d45a629a853717b11c762a5919a8477183c251823b2766518438e939502ae45a428a88431f7151b65ca83ad16d951ae5b383ad172551a628184f90db52a2e54583ad1535519ea1d8b310a6614d46204b31966224729cac60f276643e47d4c60f06261a3a670cce119e605c46cd4ce18302338215ac2b51f52475a47ac8f527295196084893aa8c7145436d54618c1e128c18986970cba517435b545f8e06146aa2ec60f22f54bd62c092f48477183c18984a3047610cca2dc3e920a21a5aa2cc62103914d2e2c684789af74d2c6bd846b1a354d2e23684671a3108ee307831309464d2c11d4fbb81ae3eec9d2423b8c1e0c4c25186970cb208ec147815721f1515e0b58146a8ab0f5c89a545189465142a29c6e70dd608cc1325451a59e183c0148432a89f48e4623544d83c613c40a35235891248d2a0cc0792831512e1c683bea8930124209544788ce4e9431e87db0f9a1132a22c7c70ff619eaa21c047026d4e9623393a4a8830bfc14e8ffea28f0bec8a3543f836a0e42637c3a318dd4e3e33f938e9b873e3c23e8013083136966d28dc285b30e540ff838e8213042416c89a892e750fc109820d12e550fe4728211118950f622c8656a8772d1c1d68b8497132e241d68b548d67197435954399d5e0f2471b5437896e29eaa1ac4a90b651b3625a86cca86712d429384d098af214c3bb81c4837b06f462b54318a9a43c2a17c70711b5506617c883e881f1b7c2074f018cde3c029a5c65d0d2d4bce108941926951e3e1cd82b325e61e3aa16c283055d070669b81c11bc550ae31b88190f0d50a62d194278af6))))) (q (q (q (ReplayFast.packedGroup 6 0x140e1558417a88a34421e2c0e528e90ece1ed841a81cb004415480e4856b0d2c68340e59a42164c68e850301ca0ad400883c51a420a84688917b1ebe18441ae42b5852206248ad40e5802231dc07281f703120ad468882ab060a487215ac3b30021039600883c51a26039415a8d1f03f612847fc94de87670f148e242b58c66341c31b84170bee00441e28d1303de164c68e84ef056a0ecc3fc82b8876700448bf8d0f0c6e348c24c8d210ff60ecc24d8d1b1a321a6c8a343b38ff61ecc008917f1a1e01e431b8d2309320f14689830103de013c69080e504663fe41468d11068e1a741d98679056643b468d4637802218cc11992ce8c6700441e284f91a25105e00883c51a26105c27cc2ab29bd105e691849900220f1468983011a0e07bc69085931a3a13bc68d869b104d0ae68b38d1a856b00441e280c104660a2487c8a4c80230ae468e8011032b10e468b4011857234747d18d1f0876345415a81950522343469080e50bfa0f5c24a841b0f8e3e947b687dd0efa343c18780111a0e407424f8d1b1a321fcc688827581ba1a849d240119a1a06541488d210bfa0ae468e843b1a2a0f5c7d18d1f092a106c3e38f6d0f8a3c9c1a682750022412a15ccd1b056a06541488d0d1a42039402a84171a2e128c8dc8d0f05ee08c427c80c7203a07ec0fc81f51a0e347c6898d09057213bc1a787630c763f3227cc2b5062a0c24a6f8d12856b34846868d230bf60bfc0ca8291056a13e468e82ad1a221c2431b88131efe1f2c9ec827329b2344c3cd863b20a913e669084391a3618cc68b42b5a8e234820cacd0d056a348c27c8d11176a34842fd82ff032a062468e8d0705361c241a682770f0e20642fd94710c6d13e669085fb05fe0a5c34e85931a3a456c0c48d070e120d34a158276856b0ad468884f91a2e128c072805529ba031c18a91c489f334842c984f91a39164e0ca915a856b348415a8d1b08721fcc68b42b59a1a164c1a38d1d00aa34845a78d1f0612039479e82cf1a361fcc68b84a32372458c3aa901d1a1e344c0fa8d070462342427782b48b27347402a8d21169e347c184902b1a0e13bc79e82cf1a361fcc68b84a32372458c3aa8d0f1a2607d4118834f056a34221e2cd21007603941548f7d032a34741e285039a2e13e620b8d1a878b015407281f90622031c68d84a31a461a6c2508d1f090a0f1468882a101ba536c2d384af0fba205484585f724350f1602a80e503f20c4406384a30556487c80a86ad0e421cbc1148f9503b60e3493540658a0a341ca708d1f03e2016c0b880651a1a3f4c14c8d1122c6344c30d80d71a3501962828d0729c2347c0f884eb02e2051c793874318ee13e42818843078a348ca2e92cf1a220a4403243c583e205c40a38f270e861d9c3fe87650a4612648758d11078a164a875c17101aa0a7c17a8f990002017a1e2cc7518f2082c02d917b0bee34841e291631a250f1624c87fb06020f14875867aa9c313f48ba54dd83f247128dcc4a301ca01548dc830f1a265374a6fc3c71a21537615682dd1e79536e21c8d1ca07317f42fd8d172072348aa6cc0dd1a35535e1e58d0aa9ab0e140d354d383de013c1a791f50f863bfc7b3801104f147d6005800d23e9534618887971a191d8e13c876323ad327634f8c9ca99f078c0f294cd9a0e0d4468954cb8d42346a7facff50b45532668983472555531e0b1816b02b2341aa62c5f91a411d861888c77004a1d8436d92e30dfe0a3a3b0c0ed004a04ec0ff84eb0622016436a860705160a3c14883470ec205143b38f270f921d0ca618d1719423c748ee864b26fe3462a61c1ff0946031ca5a80c928f51d86683817502da05c468e8d0b19b63e8c07287610a4153063df875d29820d1c1a88d0702e2051aa60cef11dd2345ca5fc5f7083d52f668e8f4d03021c2447554b39a421a8418b820b01d601b403784391a3a16b40bf82a1296552ee2888d1e9fbf122c7ef54b9840e193ca145131871a081c89854b78f5e3432a5ac0e71a2252d41508d20a96b03946858d1b01ce3444036806f0872348468e86a102de16b4a59c8e911ca52c639786b70e4e43c2a57c63b05994c563ee87d91f224c52a56d49921511d5602a8754a9570f2468954a99a36032468a8fc90e7e1ef4225500d854a106c8068fd8a94f01e417c87c2a947015c0a894a3294e068468d84b1814e02b424484870916123468b8d191a3e348c9d98b4f09623442a53d4a319b6029c057815102c60d1c68d8489090e123468b8d191a4610d49d98d150bee183c7e48d0d0e7e0a647bf8276a947346c0a880570912121c2468d171a32348c9d994a30e02183c1ad54a58792342aa51c48b091a347c691806d1e3944fe78b913ea943016463b805f293f00b4119803100563c5c68a4fa380aa039421d81fb1a2a10e468b8d1b07ae122469087f30c66344425280c705da0c3c1898d0f1a1a08c42fe82971f453f0e68e818d1f855276102815aa937106ca4cc5fd1a41525e2468d22a9270394073948f9a164ef61e88d10a43708cc154828aa38b0f1c689513581ae018a3f9c4171a3a06545da4633882e34740ca8d230c6a2ed46884417882e1054291843c882f039402a848900a600f4319800f002a0f6c68c91350fe6127c8e285fd082e3434189901d018e341c0ef81fb03f2347c68985a724363444a4987670e12) (ReplayFast.packedGroup 6 0x4668d80110916501a008cd1b03be004468584f91a26080c0ff82071a0e450468f816d032a347427781430ece1ff48b3419583fa336c29c819489f30044a52426d82de34720fec0111a16346c06b84f91a1a09b403b8001001634240fe81ff1a0e344c0b59251212509b668d80d704da13e468681df1a420a747ff82fd1a26080c0ff90a91a0e34242c8cfd90e7e1d7482740119a36035c27c8d0d03be00440fb81f919b6341c66f8d1281af035c06d8fa884db17dc29c8d171a3613e468680c3018209b466d80e51a1610dc21c8d211a2a34742fd85ad1a461fd429c8d1709f2343402881df0fb24ecc27587db01621fdc2d085911a3d1f6e29c8d1707ca13e468682fd05ee344c68781ff040e48923eccd1b09f2343402881df018234646bd83d909561f6c3ec87cd100a113417b82f10c76343c68882350f670b74163426d8f6613e468682fd04de09b468990a91f2e3f523d9c5f709f234348158d1d23ce348414e87b300024052815c5391a2e13e468681df0186030421a8d211a2a0a7482a80311a463f5c3fac07900f6343ca468d188a73346c27c8d0d091214e4683820303ee344c68582fd01b61fd466d94990e663f7e14e8d20909b0a6439947f59a36122429c8d0703fa342403b81df09f2343402881f71a16036c1018d1305fa1f0c7d282051a3e030c0608fdf0d323f4c68e84ed083e45cc2fb86951a4514e668d848909f2343402881df0a7234743fa8d0b01b6213427a8d1f040e08046898d0922820bf41a780770f8620fc7d2816b19b63f4e21d8d2120823452426cd1b0fea342c06d8489109a344c0ff8d091fa605b48b84fd39fa6346c3fa8d0b109a344c1038d1f0b56122406d806119b614e468e84f91a1a030c17f82f71a46343c21d841f1a2a3e943ee84ab095e35ec34c92969fa713e4a4c8d0c909b346c3fa8d0b0912036c27c8d0d05fa5264a6947f59a36122427c8d0d002207d40fd81f919b6342468f8d1301ae13d442645399a36122427c8d0d09e214e4685801103ea07e466d8d091a26035c426453989e2346c24484f91a1a01440ef8c7901b616b40b78fd30ece3e443e487e10fea1dec20c841f22e648d429c904d001e0e8c3e182f128393f4e0b784f91a1a51348158fd2a15307e41018d0b02d6341a3d9c4f91a1a0a743d98d1f1fb21cfc3a0875d22d6344c10181ff1a0e3424277914126f940568f384f91a1a01440ef8f8700ee34240fe81ff2029415614e82ff28811ece27c8d0d03be081410381fb1a0e1ecc68950159fe6344a7e9c34f1a251ece92a8d0a89f313e43d98d0b01ca07dc8a38cda8f671ecc875817b09f33f4c3ae84f91a2652940fb82b520a93ea668580e519b513e67e9875d202a1ecc101902b1a0e345c27c8fa91a4540ae0ef820303fe081c68391412422347a7e9c7b30e7e40ac7e98cdaa05734843d9902b054e3442815c0d5279140563d9901519b60a9c6888d2101aa40ac39f93c8a05740543d98cdb054e34441a3902aa0ab07dc0fa8d071f023422815c75d238a3f560fc820303fe342c7ea8d06a03b0394a4750158f663f4e072901d1a151ece98187b320aa0394685823327793e5e79387431fb125c60b88cda91bf05b468547b39a0e336c3d990151a0d1ece0b88d0b03f2344c0fd8d1f03ea342406087b305160a247e985f7068e348c7c0849906021d9481587fb01aa3e5a3d9cd0b03f2344c0fa8d090f66030c06080bb18ea31e411c8d0f07260e1446f92a712e20e8c85f501599b605ac80a8d2304663f4a80accdb02d6034c0ef947f215246e40008003107e0bd417d94ab1a22405468751b982d61ecc85480d303be46e402f800b22f946e68dc804d0f66077c06990a91fd63e1c684830103fe344a82ac0c1270d1ece06093d9270e4f6482a87b31a0d415682a942b27b151763b387c9083d41561489054a85750ac142813b1a421f2ca22c2a11a2150ae060921aa7b334841528cda9fa7030414592cf1a2e0a241a385f703be4f6468f84952606341c27a8fd2a607080c0fb9302a80f347c9ecc20727b14ef63e593bca7b307ec981d4ab1a153f4e0a387670f923f4a8f3cd1d02e605f40fb8d0aa37305ec68581f7228f05c46834f979f2e34427e9c4f5083d13e627c81f91a163f4c0b590eba03a336a27ccd1309f2336c0b88cdb1a260c04a558d0b03ea07ec6848d1f09320a9c81580d51a213f4e80e82331fa5407615593bc9fa7081c68f849903fe342403b914103be030466d80d3203a4c0c7e98d16a1530d1c82ac0c127093f567ea8d08a0730f2c688502b81e201dc0ef834b107d407617d830105ea343c6898d11202b3d7c1db915c9fa701dc8b8875109de00c468e84351a293f3602d80c7228a0c441838d0f1a1a344403c823120720354a3c91e68cf70bfc242867a9f47183c413c4a3086520661a88d0702e2403240ac29d0bfa42a23f9cd2102c6122468383470fe6336c06b8197054a03a47ec873f0f7e1d747c08d0903ea3fe48bd85f71f3e107c68c84f51027127468f47f983de529a3f9c2330f97341c0728d0b299e039c1558305068e016414585f70e0200ec7be81630336223c21c8d151a36345c1eb848908361f147938f81028e050468484f501da347c01582010bba501c3aa47b381ca1e6e685876386a252aa33cc0e9203918de683863386a247122c9c69b1a41)) (q (ReplayFast.packedGroup 6 0x2c439a8d1f1a3612242438d171a32144484393b28e6b122c68d42b985c20ae233ec63b23ca343a15ccd2301f234240f580a51a1a014403b80650cfa1dac3ac80b10f863db43fb8fa50e6a13ac15c8d170c02108400a8756857313ac07c8d0903d614442828d1f0572347239ac0f91a1201dc03281eb014a3434028876b0eb21fec3d88d1f0e6a413e2fd8d208e6b01949d7863b0e691ec60528d0d00a203e4684807700ca07ac3b587c31f4a1d647b6802720f6345c300834904f3416c13c476b81f2126424b84931a3e345c68c8509276519f669180a51a1a014407c85f70e6a51fc31d85f71a4634240f5807700ca1d643fd867c8e6b03e468483ab014a343401291e51a1e0d2435a87830f6242aa052c01118ee02940a583511a261cd414183c70792344490e8d0a8e6b02941a88d13078e45ec688447d892e0a442818cdb298a1cd2052c0fb004a31dc14780a51a2e0be630486110db5029663b80fb004a0a3c2278d230512029466d8d1b1ebe3392170c0d71a35034e2288381295d029620a80e508fa523a032c02518ee0bb406982e11a460be414780651a0e03ec227406585da007c008876b05c2348c01280d305f20a3c34480c70512019468b80ab01da02940378cdb02e2004490981431a3e13ac27885a31a3a16e4827500d8022412c0a081491a3e13ac27885a31a3a16e446f40a585da009406982f9051e0a2414885f700ca345c05780a50ece3c9c3e487430836001c031938719b50be61708d2301a631dc17c8ffb898e113a17cc34701a602ac05282ed01da0094145829122f634441798d1306a2341c17c8f97878a336a17cc1711f2d0b860328d170ed6034c05780a505da0094339830105f60bd46898d0f1a220be468c83db1ebe0d4468382e105160aac66d8d2102e217e480642e1a14a0a0c32e82e085f30c0468982ed00220f043b582fb1a1e194417a8d110602344c339806501a60d4c309917a80cb1dac0698c7700ca34643b08d2306020be46894761804e00947dc860f0c96424a17cc2ed003e00440328d190936031c95580651a321dac17d8d0f0ca2034c63b8353098e1b6a032c0d31ff60be4689835100ca1d8469182fb05ea343c8ae8d108ec3341c013860f104e130c3b080fe85f31dac069802718ee0c0417c8d231a1e183c3269093a5c6209a032c3811ff60d1c06980ab01da0d44683806519b60394685816d02821d7c3b49093094612846918d1f05f64a0c6879141871a3422849c2ed003e0044a5a80c680cb02ac7fd80d306a2341c1a380ed02e20504793874300ba0d141a9844905da009c00f80250022424c69184a3259e183c0638291104e45eca6185090986146c03280eaa1271dac00c80250ce60bec86f8d0f057e099a7fdc0d3004a3ee469182f51e533d7c688476b81a61dac69182fb05ea343c68882dd1e65212e26380fe8edf3ca40a4476b81a60bb407680250ed6128c252849f1a2e347c68c876f051e0d1c4258d0709ea412c794cf2926fd212e01280d305da1dbc1478c7701f203ec1ab83511a264ca484947c181f20d441c8476f8ed6128c68b849f1a320f6c2528d1f01a602bc0768c770bee106c3e087690ede0e04941844f01fa34223b7c76b0bee127c68c84a51a3e128c68b80d305da03b40128011059a343c17c8d1307863fec1a3884b1a0d1a46348832d05151dae17680d318ee131c34b844f8c0e4cfa069c2ed003e00940088d0d05fe0bc417b8d231a22343c8a080d3058e0c8c34940d39a1a0bdc68782fd1a26459c1c68027003e00648a082ff1a46009463b864d01a6347c22784c31966144c07f444f898e52e2069cd0d05ee343c17f8d230c9e346431d82fd1a26459c1c68d0907020bc4688801105da45043aa8cdb003e458c6858d1b015e03b4941876b0ede1d043e88451089e001c1ed91531a2e10d40698d1ca2cf343400882fd1a260bdc7c18d0ea283343417e8d1305da00441df82ff1a46127c68c84a31a2e0f6c2528d1f05ee343c17e8d13015e03b41c0838d1a124a0c3b58fa5293543ae24f864b22dd1ed60c08d1c8cf717ec17f829d04e61e1c3da867aa15318f46874f979f2e0502849c2f91a1d413e68581e3212e53240a0504183de1d0402780d7294e343c39f87bf0276002c009880505fa0bcc6868d112082336c827917aa0c70f240748d0aa09f17dc30788351a2d410611c82ab0f964eea815c1ef009e035c0b58fd5202a1cfc3a087bf0eba515c0a084eb0016004c7d48d2328a2345c2448835294e17dc8bf8d0ea02b035c7e54fd583de013c06b8001000e000c0a087671f2245ec3e485f7106a345c3078d231f53123418087c299bf0a549bc45939a2e531468b83d70912106c7d287dd0b26263a3fecd151a2e0f5c244805301ae004424e87fd1a46337c685844100aa039c3aa8ff920060c1c6868d0f1a2618040f29425294d337e68b848901ae004407280e919b63fe4686860105fe21323fec49d00220c243aa84408feb1f2468a80d70fb2345c244923507ae418c34c869f083613b469185f71a3e416441247d98b5a1f6468f848b0fb7524469047d98b5a3484a48848d1a46016c1e58d1329663c7229cc4a3002213e6184875481a7034c0be8fca88fb0aac30b41fd88fa10620efc48d03bd065600882ed05ea06520efc1e3009e035c2d6869b262a12ba0cac7551a21) (q (ReplayFast.packedGroup 6 0x31dc21985f7210e09dc69187870d3e1f847fa438181460c441c0439380a2341c076814104da25c21c2c0511a0e01940768027003e07bc8e6814109d610cc2fb826d19b605cc0b584351a16345468d8d21096200c406b81a7053a344468686a10546183c7eb86b110fe0a0c44c429d853a3dc47c4426d81ca10e41368d0a834f0144683804f00ca03b40138385060a0c1c1818d0d1a26343c0f78079034e0b843e1438580a2341c03280ed003e00440638755019203a466d8d0b02d6078c0a0883f07073c9c00093768703014468380ed004e009463b81f103c607a468f8d0b1a1203942b58cdb05f20a2c219829109d613f40b98f731fb10ae62438d231a32183c3b08690856b014415a41a79f223d9c0a490430d69034e8538d2080a3014415c8d23061234441898d0d05260c54689830f1a1e41b402882b91a4603e468483151a260c3c687838501a603b40d3877e8573014415c8d11060e0c0c1828d131a1e34341c0877f070617dc1a486b48707014415c8d11060a343407c8d09060e344c1818d0f070a0e4c69085fb17290e0607c8d0900a20ae468883071a260c0c687838501a603b40d3c769034d0ae602882b91a1a0b2618891c48573521c069805101f2342403b80650572347c24c904f29b2482c687830d2446344a15cd47f29b2034c15c8d130592336c07294d68593034c07c8d0900ee019402880c5004e0b2468b860124450b2628884330bee3ffa15cd4d905923482069c051018a02dc07c8d0900ca007c05180ad03da07840f58d1f1a16344c78e80e522c60c446918cdb1a22343414a80d324de345a069c011014b3f346904051814a343406983b30706348c2488d1900a2342c33c8d110572436c69042b9803e004406980c700a2342c8a783831a4619e4688869f091a0ecc06482b91a26029468680f91a1201dc1c0883680a30e0c691947f00a10e061c18d23014a413c686405181f234240f080a51a1a0e0c691904f014a343402880f91a1201dc032801f0022034c06380c901621db41d982b91a2603b47c4834707860e040d344f381ca49bc66d44918706348c249801f0022034c06380c90572344c0528d0d00a203e4684807700ca03b42488d1709e6055428483c31a3e0e040f68f7b250513ce2488d170706348c24984490766007c00880d3018e032415c8d13014a343407c8d0901f601940768027086617dc2ff94291a3d12461c18d23014a3434300860287070ecc00882b91a26029468680f901f6009c63b867d0ea634643ab838309221b6c32683c11a1e0d1c0aa90050efe1f34279438380220ae41c18d128eaf31dc00880fb0572344c33e87531a3217dc84386031a2d1d4e32583830db519f61d9801f0022034c06380c90572344c0528d0d01f603e4032802718ee4c1434985f7210e1a6468b86031a321ec423184651fca346c1a38489095a40dc13b46038766007c00880d3018e03240528d0d01f23424032848f2762078468580e50e66336a2ffc05100ee07b47c480b1068e1db41e18381250513ce31d85db08a2209c1ed8d168767034c0528d0d20b634821c3c64b0f610e0e1aa83c081a702946869473014a343417080d31a1e121402880f91a1201dc03283831a2e128424d84a31a3e346469181ed216618f43ad873f0fa219f21c1c0a51a1a0b840698d0f0462121402880f91a1201dc03280ed18ea31e41d98d23094a127c68f8d1903da02c43e18f9d0eda3e942ff860325064dfc1c1838709e50ece118848501f2342403291e30c021e1c90587c903da1d4c68f83db093a3462069c485014a343407c8d0900ca034c0f681e11a3e342c25284a101ca348c68b8cdb0c022132069c48501720294686805101f2342403b806501621d643e1875b0eda3db43fd8fa50fa2034c69183b30936345c3008753002a478c14894871a221d5c31d8f750ced1d5e01287b28ea7121420d43b381f2342403b8065090a0294686805101621db43ad87d101a6348c3e18fa501da009468c8753059a0e0494183b28ea73464242807700ca01443ad87d10f861d0431d867c8767347c2508d170c020eca33ec48508a20f6c1ec8d171a2a10dc21a8cdb1a421ed414e8fd881a7121407680250946129424f8d171a3e346494183db01a50ae60528d0d00a203e4684807700ca03b401283ab03d60ae417087570eda1d4c24284a3094a127c3ad8d171a3e34643e8928307b60e1433e84508ea71d5c3b682b905c203e468481eb07560294686807701f60194012801118ee1d4c2fb90871a2e348482d90931a1e47943b5863b0c9e347c68c84952911424e0f580ed29a9416e0088297053a34443aa8cda8ed74794326864f0db61bfca1447538eae1db415c82e101f234240f583ab014a343407d80ed004e0094248876b1a321d4c8f294d51a1d1dae01382b920b61dac68b82e101f2342403b806503d60294686805101f612443ad87d107b61a5c31d8450a0b70ae417080f91a1201dc03281eb014a3434028802701f612443ad87d10eae1db41d580ed004a31dc68f905b1a324a0c1c28d0f23ca193431d86db08a20f6c68b8515104d416e68487530f63118c2bf85728ea7014431d864f0ea6343a248cc770f62347c24a84911a2e346441390eb28c51ec63b594831a2d1dae28888268eaf0ae417080f91a1207ac0528d0d00a201dc07d806518ee) (ReplayFast.packedGroup 6 0x341c03282b903c613cc68542698146345c0588d0d0c020b8409e80511a0e0194a4382b903c6342c0728cdb290a346a0d3c13d016234340518d1700a2341c03282e1034e348c30094d31a260c1c68894d11a35069e09e80b11a1a0144683806501da0c541878d131a1e07bc1a7900e827b0b840518d1700a2341c2788d1d09d602c468681431a3e019409e81e31a1603941d98cdb1a460a64937413d80a2341c0588d0d069a028c68b80511a0e13c468e84eb0286347c03280ed027a069c69183830766237c41f41a7816234340518d1700a2341c02780650c020b443e18fa51ece09e209ec1431a3e069c68482b5027a344405b80b11a1a0144683804f00ca03b400c87c3107e3d9c0b182691a460c3c687900505220a547be8cda84d3028c68b80650c02521c13b413d816234340518d1700a2341c027806506120c0c6918d0f0c0201e413486b4816302c41858d0f00f201941828d1129b20144683804f0622344c0f7875b0fa20c4c69181431a3e069c68480a31a2e15b442a8d18814f058c05381728163069c68480fd00a2341c03280ed004a004463b82e1016204f4691844f07060a3c1a38eff03de105c689413d8162346c17080a31a2e014468380ed004a0ee466d813d0bee107c3e287c91e4e1d1c1e18289068e05c40a243c380a2341c14881df82e23f6209ec3b919b6028c68b8025051645ec67240b19a36050c68f82e1034e34240518d1700a2341c032802503be04f40588d230772336c2b68d1900f63c1423e85f7051502c60288d0703be04f409f81431a3e0b840518d17009e01940768383094a02c4793900c83bf346c17081a71a1203f40288d0700ca03b40128c7703be336c0728d0b03c60ee4691844f07060a3c1a3883e8773028c68b8051004a140c1448d210f9618d468841df8146345c0288d0709e234742758d1b0286347c17081a71a120194076802505a2077c0f181ef1a16344c2b68d1907660ee405c83c2882f06dc1df43c39a46050c68f85b91a36028c68b8051004a00441e1828f051633943f9822a8787348c0518d1707b6346c17085f71a42206431a8f28877313ac0518d1700a2341c2788d1d0766348c00f915f082d0ece252917485a3050c68f81a71a120ad603d948083bf013c41f875b0ea20d1c3e48007051e17dc41a414382863434168834703be536479441df834e342415a82d1068e00940a18d0d06220a3c63b80fd089e3e9c68780791a460a240288d0703e2028c68b806503bd0b460a18d0d056a0c440288d0703e2028c68b84f5034e342407e806501da009463b904b0ece1f241708eff00f201ec0078d0f1a3210841c685f71f620a3c32883530db50ad61708d130146345c07680511a0e0ad482587670f923e440a18d0d03e213d40278065004a3bfca53800f1a1e108418585f7051e43e445841438286028c68b82d11a4618040288d0703e213d403280ed05c247d477f42d185a234440288d0703e2028c68b84f5034e342403280ed00220c2417083831f1e3bfc1d98163068e0d3c6858d1301d20ee40d582248707069c684802500f201ec68783831a310ece17080511a0e07c40518d1709ea019407684b085a3014468381f10146345c27a806501da53641688cdb01ca342c1e18d23076612c60b68f8e89233f4c68e43b3804a01e403d8d0f1a320ecc3278fe6878753640288d0703e2028c68b84f500ca1804a4382b88767069c684838d10490b46a6c82d08707193c0db82cc85a30144683806503e21eba15cd0b51fde10820efc47d1a35069e0d180511095029e2dc822a814731dc05380a31a1a131c17c414380a20d3468340a380a2341c1a680a2814f346c01380a70866130c051834700a2341c032801f18ee0e0c68f84fd0a1e050c66d8173034e078c0f781e91a16344c68491631a221b6c89885cb03be343a136c0311f7652020efccdb1a3a035c63a8c791a42111c9e486a105460fc43a2879d102e0c84168884f10161c242f68638834f009c05384330706347c27e80510286336c0b980d709d6341c03280ed034e2b4c15c8d188287009c05384330706347c27e8d1d09d60144683806501da03941368d0b1a42078c0ef81431a461d9c29c87e10fb234421c1c0d7004e029c21984c309d60144683804f00ca03b42c781f10916069c66d80e5087209b46858d211a3a146c2e08f8f262a263c2d486fb117e189445a41a7804e029c21984eb00a2341c03280ed034e050c1c18f8e834f01448a340d3871a343a053c0a3068e01446838025018a0a3c1a68d0c81470144683804f00ca03b405184850942126c2518d1f1a32346c69181f100f6035c3ad8eff0fc213bc68e84351a2a348434d93a4814701440518f270e860ecc66d80a71a1a069c688839302e610d40698d14872753649e48d20857301442458d1f0ada15a407f41a7804a004463b81a7060a3fe4a3f82b91a35029e1d98cdb01463c9c3a187651eda01941c283931a22029c0d343b381461d9c3f080e5086e10e46858d1b1a3a1fd468881a70a72525a1c9c0651fbe0e061c08062870b0a5466f8381800a09c2051c0511a0e009c0088c77070a344c1c980a3015a07c40f181e9034e347c6858d091a22039407e8cdb0702343414a83c308660ecc843914f014b029469143c380a2341c07684eb09fa05cc0a243b3834e344403280270022)))) (q (q (ReplayFast.packedGroup 6 0xc40b9c7c90e8e44d2031c06307010396421828a80c702c469180d919b6004417f80d72006031c68782e1060e1df468987831efe1fdc39f80631a2e125c399406381b2336c7ec806302c600c40518d15086a05ca06bc2ff01b2336c24282e10e66345c250849b1a36347c68c869b28fa19ec0f681f3046234246898d0f071a4572058c0d919b600441848d1b018e035c24284a3093e129468b8d191a3e3e7c03d87c71f4a3db4058917b01ca34321c0d17b1a1902c668d80d919b6127c68c84a31a2e3e7c3e487470f8e3db47d2807b094a347c24280d706120394686860d070202c4031438181b2336c0288c77293d065668a813d846644fa072c0d919b600448b588151e56344a06cc01100aa036469180e529260f14688830909e61a1406340e5832a345c69080e51a1613e468685fd027a02dc05c80c901ce416c6888d1b08fa0bc4244838123fe4ec209ec1951a2e348427c8d0d0bfa036469180e51a1601540088503027a344418484171a36031c68c8489094a0f6c68f841b1e12263a09ecd0d032a348402a8011052e12c4063813d1a3512c606c8d2301ca12c468545039a421a6427994cb1a2113ce06c8d2309e60c2419a44f981b2348c189921a832b036469185391a22065468d80e52966342a24ed4bb1a0d065606c8d230946015400880c701ca342c06c8d23062a344c29c903881b313cc690805500a203642fb85fb0bf2343468b917f1a1e346c06b848d0d3600ec119802b07aa0f741f28d15288e346206ccd1b032a347406c8d171a4218d4688869b01ae0394685843b1a2a09e42c98fa51a3e1f743fe84f8832b140c45f80d91a2e348434d80d7092e014c0728d0b246a1f743f08fa50836107c1ed84ed1a32347c1dc849d032a1d6a281c0d91a2e348431a8d1101ce1a6c06b84970ce6039468580110c2e3fe42818d150876347491a87dd1f4a106c20f83db09da204c68c450381b2345c33986171a42004431a8d1101ce3fe434d80d701ca342c13c85931f4a347c3ee849d09f34e9468c40d981b210ac06c8d211a361a6c0728d0b0942347c2d584f9186610e42e044f98ce603646908d1b0d3613e428480e51a16128468f85ab0936140c2b487270cd21994333865d03ba2abc6138bad186227741d485cf1af63d3a2b4c6730d5a1cac1bc8c348a13039468584a11a3e346c2d584f308562984528850391561cbca0a44f981b2346c690869b0ce613cc18b86b109f210ac53044f9862e346c0628d21052e3434215838281b3348406c944501b200440738ff928e6343206cc01101b234341e28d1101ce3fe206cc0e51a1613e468f80d91a2640e427c8d1f01ca342c0f38499032a015400880e72006343c170920a81b3126469080e51a16004406c8d11060e1d5227cd01d00aa004407390030eaa343c1838d1306921df43bf87cd0f0234242b68d190926522c42b44f3878a0ab468844b1862a2092256c30f0c2d12463e4924e88fb0bc424485fd29221f747d28f6720b907f624481e302de13c40fe800f1b8507f60b781fc882f127c27c43b99a16079c0f091ce8703039468580510b5616b47e18d1e83fb078c27881fc84f3122481f413d9a2e343417880d7090a1e5c691849f094a346468f813d29324ec209ec0510022079c0f88d0b1a0e039409e8cdb26fe1f1c3e48f6d0e8e3f641c0816304f10e0e6888233093634642508d1f0946348ca6c8051051e0a2c148839307063e5a1c9c1f103e653321c1c04d00f60bd42428c9d1fae454c01683dd017d0c2e8bd83b91a3a128402c804d0022344420b84330a22341c0b983930e820c2c06383831a410c2e06b831106160c4c6898d0f1a4607bc03c8fa8882f035c01483d507ba0f9468a8d19090e105c148917f25ca343c691869f288d105e1ee8d1500620f9468c8fbb07871a8469043b9886a13f468a93b300623464690917b1a220a8c3508fba87073444151805d0a4602dc059805118ee1a3c1e38d1306a20d4c0ce94bd04f644fc22342d180a2004427584f11a0e0d440b042b5852a0bc4a6c805100221d047b38fd9070a058c0b98279868e0562134c29529b220e469041a79a0e07bc7f9414383023f6209ec051002213ac276815b03163472051c0510022056c27585110b2a347a032c3050512019468b828b07ae028a058c2a51a41028e2fb8d211a36035c244881880cb0c1414483511a0e0a2c38083470bee01640288c77259e41fc17c8d231a421f2ca3f947119b600ac0b882a51a3600b406b90151fd61d143a38d09102e1f8484584ad1a3a10d468a856f1af501860f3916c80a3028c68b94831a36069c1348d2307060b8409e80511a0e019407680611a16078c25840618146345c0588d0d003e09a469181431a3e2d3c688806101ca336ca4c8d6280c309a469180b11a1a050c68f801f00c2342c0728b4f19b60a546884061834e09a4691838305c204f40588d0d0146345c0288d07009e019407681e300c23e3c3e18cdb02de3e9424842698286347c0d382e1027a028c68b80511a0e01940768019002209a46888d1b04f20a4415a8d0b03c6018466d875501ce12747be8d1902c601ec7c742b584f20a440d381431a3e007c1348d11027a02c468680650146345c300915f01d2127498e833522e6346434c87c70ff60b74854867684f3028c68b80b11a1a1804170813d00a2) (ReplayFast.packedGroup 6 0x20141ad81e12281028e06b8d0d01b2336c14c80a282e7346c0318489091652ec68b40a381ae343403180a702a20d1c0528f7f000a00540748d0b1a36032406c8cdb009a028c42f90050e82343c0a181731a2607949ea82fd1f5217dc4028d2323ba121c3278d1882e7018c0a88005002a03a4685838d068a075446d854512e5050e06b8d0d014a3dfc0538347200a343c8ae801481af029c002801501d21e6a053c0a701ae3432053c01100a20564002801501d2018c06c80a7014a1efc68d806309d61224a4c841e81af3d7c00a40a78342141468b40a5800a00540748d0b00c6032406c8cdb00a2004463b873f014a34348bd86ff014e347427d884302863ebca6380d68287001400a80e91a1602943b18d0c814f018c00280d919b600540528d0d22f61bfc39f80e91a160324059805118ee05f47e48194814b1cfc06c8cdb0532028e002801501d2342c06480d919b605ec7ec401580c6005468b85111a3e141468e80d919b634440518d0d056a1f7468d848b0b4e1f6a00acd110146343417880d919b60a5403184eb014a1cfc3df8f7f293209cc00a841c814b036466d8d110146343414a80050192014400880a51f9e0562052c0d919b634440518d0d052a018c275800501920d1c0528d1f0a02050a052c2f101b2336c14a8005092a02940f38d0b229e44d41c2800720fa1e1a052c00501920a8a051cd1100220144051863302b1028e6888063000a032405b80b301b2336c0288c7702a2029c68b85050a1a14542888d1d1086476c68f828f1f720a442178d230056348424c802d0d3a028c05240a780c605440b18005019202dc06c8cdb014e1cfc119828901af0a447ec40a78f7e018c0a884eb014e347c00280b701ae17dc34740d7892a1efc20f40a780c613ac00280b701b2014463b850b0a264244421914f051e1224a5f406380a200440b080a71a22018c3198d0c80c7018c68b9499014e344417880d919b60a540318d1700a200440b0815b294600140648732814f018c68b8051002205840ad94a302c60d1c00280c901b2336c0538d1306a2343414c8fd90e7e3dfca5640a7a0c60012031c0510022018c0c58d0b29560144008815b00c6036466d81612946058c0028435031603aca548d191a420a941dc8d1501923f2439f8f7f068e0d44686900520aa343c691915d0c9e0e3491d406380a200440ad800501b2018c052d14f0341018e028801102b6001406c8063014a3442031c0d919b63474028801102c2056ca518163000a032405c831701d6088c14f8fd90e8e1f8403187da814b03a40d040638b4e168c68f400581b2336c028801100c60a7468b8d1b0592001425084a31a3e348c0f381f11a16341c05280a7031634742d3946e814f0b2414e8d17000a128468f81f105c2341a052c2c9053a345c00284a11a3e07c468380d919b6014400881630302056c2828d1c800b0b2406c8cdb0022001468381f103c6347c68580a7053a345c06c8cdb02e6343416480051a0e07bc689801100b6451468781f30e7e3dfc3c54005814a346c0d3829d1a2e016c03181731a1a0bc406c8cdb052a0144008816102b60d1c0b181f30e7e3dfc802827104ee343c00285f7276641140638d191a2a0c3c06b8d2283e7036466d806302e6343414a94d91fb1050e0a18d1c814b07cc68982c9034e0a7468b805b01b2336c03181731a1a0a5400882e11a0e07c468f8f1d01490b8668d81a7053a345c0b98d0d00c6036466d85050a22347468f85a7056a1f743ed41f385920a7468b81ef03e61272164c2e11a1e069c14e8d1700b6018c0b98d0d05e2036466d829529b2013400882c90f8601ec68c849b018e0c3c69183810bee3dc21c0c1731a1a413c45f42e1834e018c0b98d0d05e2036466d94d9009a01e43e182c981b2336c03181731a1a0a5468d87410572345414e8d17086a0ad215cc031226909a60f18d0a834f346c39a8d1f00c605cc68682f129b2036466d8295059209a40d38d13053a345c02d848d1e3a348a134c2b9053a345c27e8d1b01b2336c056829d1a2e018c0b98d0d090e346413493b285930a7468b805100220b84164815a85c30a7468b80510022528c0b082c98a220ae639a8d1e8317062c0ad42a3a9320ae214ecd1b00c605cc68682f101b2336c14a94d909125264399417382e60b2403141739a360164031831701b2336c0088d210546031c14e83831a2e18d46918233094a127c1478d1f1a320d1c1c9863709ea1dbc9bf800302e50a76690829d0856345a14ec5f7090a036466d80630d42536400886351a46129424f8d1f1a323e7c7d287c90fba1d1ca48898f2792169468581630455018e68880631a4107b618191f081af35ec7dd83d9226a19d439f87bd089902c6a638d0a8147169c83b913480c7018c2fb838100c600442fd85fd1a46345c1848ede80c7018c02b80591a0e3434058889700c6036466d80b100ae341c00891f3117605c438488671a3a028c0cb40b180c6016402b89d100c6016406c8cdb1a1a015c683801102e20d344318197033a028e2ac82291ea6224a031c0d919b60a940588d2301b2336c008806303da343430b82ff01ae400c0638d0f05c20c1c3be8d130f063dfc3fb873f1fb2058c0518d0703de0d3ca3f829c83db018c0088ff90856345c68d80d919b6014463b8f5f04661c0489f8d1504f2)) (q (ReplayFast.packedGroup 6 0xad6333872f1de90a8e3979124853b4da412a90cc852b053c6b542798d06418213bc3f30bd109ce87c825702aa00aa138c6bf0d764622136c2831ead09ae0a885471eae0a0c142826b098210bc28e426b847208ba134c5dd085e184a11cc04500760672117c02b0222419a0f9c42d23d5079e083918883bf2b0455884a9153d065690c81950a6a14dc5e641c3a80650120d3c2a922b5065690c8c09243214cc5ea418b8d361a7c74a416582ca253449c8525128505960b2893d125d0596298816482fb1b5c1ae417381820a2a0b5cc7d190242fa0a1c059027903666758ce081af12dc9f740d38a8243a2058c57f015902be1d4899e815b1bac39440ab87fe4f2a054c65f058646bc83740a7976a1ada052c2070b45028e33182bf0cb101ee22c907280cb1c84031c71f08f1014633792e080631b541ad402d8cea17443c74015862a4582008c72103b90036337800b8afe120a002c68d0d2a127c32c40038e020d72000c001068e00446868f5f01b2000c075800480030044686800d1a0e036466d80031a1605ac0008005019201440058d1105de0bcc6878d131a4208e49e480310e7e401c684400b8022343400080050166036466d805118ee45ec0318d13002a343c17d8d2304660a9c306800a802b018c68980111a1a00540068d0701b2336c0018d0b02d600140648051047200c46848feb005a0a9c16e938880c7001468d80111a1a00540068d0701b2336c0018d0b02d6000405780ab01920c047ea8d2300be1cfc82091fc80634594897858128b500460008005016e004417e82f71a26343c018944b1a1100c60068d07000a005406c8cdb0006342c0b580c90b21005606c93d88007000400280e91a220bc41798d0d1a2600c400a80028063000400280e91a220bcc68982ef1a1e0bd469182f11a1a02bc055800d1a0e036466d80311a2e018c39f94c109d60b4427a8d1d0766347a031c00501b2336c0068d070192077a018c00105e6344c1778d0f05ea348c1788d0d015e02ac0068d07000a032405c80d919b6014463b860f1de20d4c6de817109d65284a60873e80030004056800d1a0e001406480d919b6346ca5b94831a2e036466d848b091a347c691860f0615005600280b704660a4414587010166036466d805118ee44fc14f8d1500ca3442000c0050166036466d805118ee00540318d0d00020a440018353053e3444119800b827a019468a400385223d82000c00d1a0e036466d8171001a341c0018269000602c439f87bf001a341c0f88d1f002a018c686800100f6002c1a980311a2e00148a7800d1a0e02dc05980d919b6014463b8233027a345413c83d7270617dc20c8d1d051613ac67283b31a4500c6002914f001a341c0f88d1f03d2342406c8cdb18ee0c2c2b582f8801700148a7820b000602c43a387e10e8a205c0068d0703e200540318d0d000201ec68880b718ea31e434785f71a421a84a48908b079a469a001c01500c63434000807b1a22003468380050192036466d804d1f0e00b40018031107e34541a380a6800300346838005019202dc06c8cdb002201e403b80a90002002c6878d0900be0e3439f875d1fda0502031c0d919b60034683817101463444a398015001a341c00280b701b2336c00880a500c607a40f881e31a12347c685914f01621cfc7bf80d71a2e52146918fe5068e0efc80280d281af00140068d0703c6342c8a781f11a3e07a46849473017202cc06c8cdb00a231dc2b580d71a2a0f0c13640d780920f74015822f1e4209cc28785f7208902c600280c901b251ea031d47300c60012052c00d1a0e001406480d919b601e403b80a91a1e34240e187848147003468380050192036466d80e91a16078c3d7407b801a341c00280e91a16078c031c0c901b2336c0268f64802b003468380050192036466d8d1303de018c68880e91a1605ac00a8d0d1fbe186a00ac0631a2200547af4063802a036466d8063052a028c1198d0c80c7001406480d919b601340068d071a2607bc03d87c31ece201439f80631a1a0d3c1c24063802a00346838d1303de036466d804d000a032403d88050e7e018c68a80a5005a029e1198005016e02cc06c8cdb00a20a3c2fb802b262e0f7468c8d171e223482052c00d1a0e344c0f780d919b6013400280c900f63e6a031c0d919b600c4031407b802a344c0068d07000a02cc06c8cdb00a201e403d80010016343c68c82352026345405180630e7e1d740b890968147001405b80d919b60a4414a82891a19018e00280c901b2336c02880110572017c8a780b0802b344c00a8d0d00c6028c68a805100f2343c11c807b1a32001405990128147018c0058001068e003468381ef000a032406c8cdb014634440748d0b02d645f47e540a380c6002c0068d0703de0014051914f29ad028e1a3800d1a0e036466d80a30eba05c40a040a381b2336c39f829f0571018e68d800d1a0e07bc06c8cdb068e018c7cc8d1080c7001406c8cdb001a341c1a380e922f6342c141902a802b00341358358801b001406c8cdb002a03a4685817b02e602947bf8005002a018c06480d919b631dc05383470e06035c68680a305220c9c8028d0f001a0bfc6918f370db652b42868d16801b035c68680a51efe029c1a380a3052240146878005002a050c031870302e603a468580c901b2336c0268271001a) (q (ReplayFast.packedGroup 6 0x3cc1ab813c90c71c0490d41e5830a03cc7c9815a80f3263c154843b086e08cc9dd8f5f05123d843ac82ed062626d46f08dd91ba637144318db91b56123406d869f00a6079403c8f06936b26d473e83cb1d4126d64cc83cb133f3a340fe8e9093333abc0fe8eb2931f0aa47ee898f1ebe3d849e8498f88760aa47ee8e3b086e38b44c781851b3a13c40b18e37091200eca29823300aa2664155930727a126661a385f70e02107c3e28f27028a03b489f498f886e0aa47ee8e2d1c6e122421d8e3b0076514c1198055176a16447be90311c2a0d1c05b80c91a7e486c03a8701227e03b407980f501ee36746f7844f09e207a472082f51dfd252e4a58981855208cc01d9066929748f42e984370be924f649e894a92e339041e48eb892973ae44a583c91c81252e7df82a912873f741a2493d85523d8466c875d04664c1c7df834500e71c0491e85d320fe2152001c2a901ce45ec03980028c03390471686011c0924be07b924a920f17240fd85be92071f0c28948df873e0e8c4cc48d58e322e7245fcbd3187a30842928bfa89eb3a2c27a8e769177078c6f541eb83d607a40f181ef1bc907ae45d81e103d6365245dcd891b0922d64588d9f03c23642458c1e903c637c244fc17102ce338a44ccd5d02f2339a444c2bf1fe107061e483ab078e0704444489780b200ac1458289098e2e0243fcffb25c91f069dd917f0e0247a47d887c110db06dc4254061890e036c0308fd0875b0eb44e348678dd241aa431cddd0b5a376242fcd57163a2acc4f08081176116a62d48e370b4e2c7242bc34d1b89215602a803927e916a62d48b1c909b06cc2d0911c9087043c0ea403d807a104a41cc4bf0a3520de581852715f520d62f084610cb5209641288351236149c48748358a5214d45a94825921a2ce42978b449033123464e48179db21a74744481598b6318c30f8c5290272ffc2998c40900b320c1dd4495892a4f4a3fec6db068a03dc89f47fb943628942988a168fef1c9c38f92a281c71cbc2c286b708fe038c02147798dc61de40e542d187420c64168461d87e6187413b404388fe010c23c478b897a1e2a3fac55301551fce291819a8fb71b7c79146a789521a9a3e3c54b02a24e9c3e38071004a130c18093088fb3100439f40d3896e034c2a0875708fa0f74270471d82a21c723e6c10b13e904261df830710d90416084946513ae041457d47cb804e007409b47c782a2066c9d38039026d1f0e34590a4862305f418892788f7f2b8c4e3810b17091ef611f824d00551ed63818f6b21f1032e065918c8f67318c2548bca8f5f318c18f8a6e819b033404243ad875a26ea3cdc79b1c221a7471c479b8d421a6c70b4797987a14cc5fd478f842608344df478b812a04ba3c3c94b042223523c2cc3d042227c23c1d18f06851e061bd89048eff1dfc505837311cd1dfe1bb837112051df6280909b22391db69df85768ed70dac5a5447d8226048c015421583c20852180c6ff06010a5e14b847c83fb036c0fe47658dd250da3b1c45528411d862bd93a8856f123415b46b5804a1ad230dc5530c3502c633780b085570c1415542698dfe09a23aec03b28ed1d6e2c491a488a715ec2294759830a4ee20c4c18920591d5e2a093e28eab0c1c7ca47538dfe4e6a3a8c05927011d1e38389068e8b15f47fe473f8cbe41ba39bc0751a5d1cd602a9370866f0e8419b47338cba4ba238ac48d21d91ad600c92f68d57006481946a98afe4bf2351d2db25b91a462c29010839f194c32c84a324c9038607081ce8d0701147a54215819a0852146c28d05160d1c176883e80c7161403185c88acf1a142158566821b1cbc086467d8e2a230233dc3f30a624fca33bcb8d05ed18e62e684990c3e4a7c13b41298cd6102c1fe91f70db217642c58129258d18de2239045088918d6395925e8c6712e48cf461b8246101c27246038dc246222ffc3f709c1165608f81a08a2f15640d04421894a1a4a0f3c6e103cd0d9621686ff096e145a151c1070e790a3e37482a284df0fcc25a81071e8107c652983791871051e1478ee9071d017e1b2836306ea2dca026ccd3223500be62d8c630cea3182009c0cb005e017c39f875d0f7e01d402681f1092a484c27a8f870026051c13784208b271bfc28e459185524eda2b4d3a102420d1229cc3a901023bdc16d4481880247da01fc459265a131c0988047007e120228acbd70a6a2512289c6590ca60c3c34a450da7fa1ada285c58909c11426857924a845703a411545038a3a03cc83a44fb835e0ce2072c35d06be0c44072428f86220a3a27cc1ff078113ce0a88239265d12c61a2812120311276018861489331494443448b9da24142242c6ab0d521ca2235d45f236605548ab444d87420e5c4c0441d8dc2227a20cc01b004a04c220bc46d08d63a021ecc127022a48a21ebc46d08d63a8a04fc0e1013d0aae155828a83b7011402081da878b0acc58443c3909e1b042f443b981ee4ab21d9c583024a138c25d84bd230d0e4e9c991d0870b48b481243839c6211ac69d43819c6237ec0df8d50813700fc04d434f86ea2c32193c72f22210c2e37586da8603152c80b4033936a00ca17fc59b25e90bf633091fa85f700a416282cb061e488217bc53103910bce2f1807a85df515424b873685c3009400c826285a349a42f542c989521a8a15cc54b21f9) (ReplayFast.packedGroup 6 0x334007848d27ce03c61e88e2e819b122424b8e8f07a238e2003c46501e2001c278841f0f8a3c9c0ba8144800f013c0038d3d1bda38f47098e3500ea07a41508714800f078c0b681410ebe1d9c3a587c90fc2106c00380cd1aa6356415b8d4281e3119406480b9215a1ec405285a5001e12ac3ee8f910f4e03c473c83d11c5503c60788e0d02ea0a84384837e81e3078c0b78140801f38a41e88e768013000c154823300aa002400782ab24ae4c1c97286b11f8a31148d780f11fba08541ae41a584660aa40b4d30722fe0e3a078c23300aa000c154800f24ae3f1497282ab0d6231148d7803b0be2514c983828b018a45fc202840102d20bb40608009087610dc2d681fd109607ac07692e3188a4dec1a381630222043c28480f703de4274a1381410b461d7c3b48475102e03c4278876f0702069223acc45184611d427a41fda5c63f14358843b086e07f444780f7284e22fc56645ad81ea066a0d2cdfb1d460694731409b9f8a2172007c00f1f8a026c02a823305520fe42b4885c88eb0a8453583751dd90d5e29385311485037e0fc82288137015401d82a9086e003c04d86070e02514c11987fd04c9026e3808233247a184c13285dd0ad1003e11980550136404c007409b8552037c1198356801f10dc11982a901be00ec1328009087601545ef859301360024088800f01fd026e7af82a91ec208cc01d8265277640641c7806d00aa00ac1fa8475023a026c8e5876c88eb0aa41198289018a0304007942706db168c2bc43578076099402a80272741037e21b82330552015414483130be246bc06f861286a7149c5fe428d891212342438ec683fb1e6c350869b03fa3a4a06fc009042a044406f4215801e4d3a0fec6a10d3636ec0fe8e7e8013000c21d8437055208cc01d80551ec64f340c2800901c208549dd8f5f0512495c5ef80c1018a0c4c35894950be210140b491c7159a509c2d188bf0f361c241e48ad718810856833814b235d038678c8fc524ad01e66d983d11b31003e154803b28a608cc02a834504ca17c48d780fd001e16447be80b72276486a007c23300aa0aa401d834504ca10042f985f100f2002421d94530336038406f800f055645fc17541ef9b52376c6ea863d10c103c60788eca81bf0aa421d92571e32066203cc75d01be01e20ddca6b063a27fa07cce891d1e03c6384802e81bf08cc02a875d1f7e00ec1fc93a080f310dc154803b0b223df405b921b247a08cc15492e50c0e183401d945300aa1b6c07e813c80130aa4119803b00aa01e2001c0df000600246ec407981f246bc8334009855200ec7b18e37279a0f247574003800626040048233055200ec1fc8313112d002603c80f101be000c21d82a90076514c11980550d6206ec004917f051602dc7be90671f8a17c4202937b235e4b8c0a58ddd1bae36e46f08dab0c7a1a7c62e8c1b0a4e2fd20ddc0030552495c21d8f19068a0662078c2a9046600ec1ef80f103764eec1449257018a05a480c93f908c611dc23a82ea82d30f7c0b441bb87be000c1548233007600248bf828b018a419c0b4c40126f6118a078c03b00aa08cc98b82a928a621fa03cc003055208cc01d830500f103be246869f095d037e001843b086e0aa411980550276037c9dd8f5f051216447b0925717be0c4c0b1859301e23b246bc8ecf1cfa398475080ef091a03740f7834b283103c635885f7009e05a424481bb042a13c420f8fa5051a35c46b980f11aed0a36a0593131d7239ac34f8f1918420db452442159b06475475941bb89121d9c7c887c9037613c420f41699afe3b5c7578edd09e24c4c24b945c81bf000c21d8437055200eca29823300aa0d1c06f8d7f1dae3b240b484f12816419c3b383f908021f249bf8ed3262e1f0443f923d26f649c414540df868e000c21d8437055208cc01d805501be0aac8bf828b260e4b9405b80c51efa058c83383f908024dec8d7846301da08547678e7d1cc23a8424680dd03de506210ac215028a050427881ef1d650856244804f0ece3e443e481bb09e24dfc7328e8501e23a9a0ddc04f1d22399c75980f181ba1fe206fc28700060aa401d823300f3419c1fc8896801f46bc07e913a80131c04001843b086e0aa401d923d1296184c80c87270cde1b642ee84e30825000e21d8437055208cc01d8fdd131e01e41ab813b000605b40048ed71d9213c400789bf260e50e2007c0f51bfa03dc154823300763df481880b71aaa486c0df85931702233408a82648013000c07a80ed004e263c1ab81e300f20d1c21d8437055208cc01d805502823e443bd80091d9a37e42d6904d042a06ec6a7873901be40c404d8ee508020992004c0ed03c60d1c0a087670f92036c07b80f5055200eca298233091203c42fb841f083613c40078009089e26fc7708bb505ea3a42078d17f1be60a32001c055046601e4154803b28a6218c001913e8013078c24481fd107e03c46ff400380f200ec1548f7d00aa08cc809898f06ae078c7ee843b086e1c041a9800322fe0a2c97280c105da46bc80c8265059e0e3c08e81392872267c00483cb133100267678e611d8a00246fc499f933e39f2431c2a90076514c1198055016e218c89f435780f2263c4da83c9055200eca29823300aa0d5c6e28db9260e0d4c5da913f137f03dc0888b8104c926d61e8898e86af0aa401d945300aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc01d9453046601540c98bb50b223df405b921b00e6406400786b1224219a49408607089e065426c855e801f00ec154823328a6000c0c28fdd032616447be80b7243601dc21c8bb50e0200240399019059e17dc06480b9068e40c402a80750b4a001c007814901e219cc30985dd24520f6423180ed04ea03bc01a81e3056e1d9c0b68140856f12343e487e1095e1a6c73e93c31d0900d67078d37006a382a077c2f50d3e03bc3ee87df1f221e7419083d105420ddc7c08dee84eb09d41e88e27086e0e0c71b82a1145d09d67088df51ce235040b68417037e232a0a4c70100aa176c0a240f1801204ec0c282330552000c01d81931efa02dc90d85910e0201d400794531fba10e45da835d00e6406481880070b4a02e41a38055278e17dc09d8613116a1774914846301da052413a80f11cfd09d624793c30f8a3e9479387dd028205b471c8e17292239020a4ce8707a238ca03ac03b055208cca298003030a3f740c985911efa02dc90d807708722ed4380800902760d7403990190bee02e41a38f932062015417282eb00ea0adc7d88275071a4f1c30986d90bba48a407681490016118a0a4c8b106da13ac0a4876f0ece124475e42b7a7ee3e0a13ac701278e184c73f8e2f1d9e0f642254075830a064c5da803b055208cca2980031fba16447be80b7243601dc21c8701001201cc80c903105ca0b3c2fb80b9068e3e4c02a86730c261b642ed85dd245201d41ec800b08c603b413a84eb06d909d615b841f0f8a3e9479387dd23ae052423a81e31bde378c6f382751bd10ade2368487056e1d3c3b3908d23ae34ca243c04f1cee35347608e2905ea124c0f190a288db39bc7128ebb08970a844b942b78fc21f442258d4b1cea11b415b42e580760aa41199453000606140c985911efa02dc90d8701001204ec1ae807320320b9400783950779107e24b841e88eb475c45d814880e746dc03984730cbe44e221bc69d0d3e38da132d2050329061611982a9030a495c9838009027609921e5c18b1d2e38fc1e58eb6863f0c6418f8ac081b71b7c3708be8810b1bc49604035806a121c23484ab1f660212068c0d101b634f21c0c669250108be77784e6842b308c18f8a4c832b2a749f64165832a05920fec4f109de39ea0f4c1e906d60d9c52541e994320de45a9418580060aa411981fc8013000c1548233001207a40c281fd030a0aa4119803b00aa495c0a59067219a08ba0f4c00900060aa411981e9042a0aac92b930725ca3f1421b8fdd03260e046cf83d11b750e061c08c450e7e00bc3848acc886f0aa410a925704664c1c132c00304c90e066ce8dc5079636e2177cbef17f618a451e428d8cea29a2132d343045f0d14336421580060aa411980771286000c10a843d001208cc154803b042a514c3088609084e21540cd421584660aa400180770012064c1a241e98012000c154823303d2064c0f781fd868a01da0f7c2a904660aac97286b083d3002400182a9046600ec02a843d259e1ac48bd807708e6109c11741e188fa13920d3c3c907a236b20b7cfb105d5051636d813d898e131401540cd819a2d941bc8a1c819b0dac1b38a5c80f301e41b38379137101e64b7836b12f10026004859100760aa47be80b72436000ca29823300aa01dc1a280f303ca443401540098b2200ec1548f7d016e486c3809031176a000c004912106ba3c643888439077a1c7c39091b70906406444482eb22720e3447b861280ef00ec13285d30cd90026004800f80760aa47be80b72436015400780758ba648a407a9494801f00ec1548f7d0b2202dc90d87010006514c119866d0db60d1426288548013164401d82a91efa02dc90d87012062069c001945304660154004860f0c0e10f4336844f1dde0d1496c83b902621fbc2af400980a600242c8803b05523df405b921b0e02000c119923d203209941678345001e1774309400f8b2200ec1548f7d016e486c38080c9017240c45da81a728a608cc42a85db1b9a37646dc8d2d1b3a363c6f08dd300ea00d40f0848d05ea1d22004c59100760aa47be80b724361c0406480b920622ed40d3800304660154029923d0c26002480c8265292a176c2ee9229059e01d408a800e80eb119469384631b9211b469440538b2200ec1548f7d016e486c380800328a608cc30484270cda21541a2400f8b2200ec1548f7d016e486c38080c9017240c45da81a7000648f430990190bb61774004800d028a1ac4231800f0b4a25cc0298925041a2722029c62d0c5e1e12004cd2b00ea0022007c6b1028a0a3425587dd1f4a003c3508927041a272a007cdbb1b6251546d740099b32376c6d98dcf1b16372c17a805303c20bba003c66f1e25000e154803b28a608cc02a84370876000c00481a7176a16447be9031016e486c380813d000e003c07992d901ea174c303901904ca1ac4167811502323c64810846500f205140668d8d1bbe37446da807703c20bd40298818828b1e6c6c98d971b3e122417a82a10f3d03361e88dbb1a4a361c34d81bf0e1227c2007c00900760aa47be80b7001e486a003c03b055200247be80b7243610dc21d8003000e003e21d8f19068a236a003c13b0b2200ec1548f7d016e486c38085f7068e40c45da81a728a608cc02a813d1e2e03b496c80f501ee176c2e98607240a406413282cf067e04649a19021000e) (ReplayFast.packedGroup 6 0x22947ed4489a30201c4a1683bd060e1d547db8333247e210c3d3439d873a30ac3188a4f0c4a309c4589108873b31443188625073a25d44f188b106ea26821cec39d116a296445c8345008a040437587090c620e8c1bd821111ce3d0c0888a39072612cc64687750f72200404385b303461a84244839091731c1c45bc375141d22d692e824b04a209044588625156a0ea41a281010dd625441088f4302222f9445a82ed032a303423a87910f720cda45ac6dd188624d45de48b184a2092c375870105060d7c35582b70ede41fc99c48ad8e2e313243ec155056d0e76628863114be0e741418701230221f41ba837b1342225c467487d90fa0e72449c251112521f6384925d23020a0c380824b06b60d7c1de909b040608a41df8f79062a50b4952873908720adc0dec0f303790e7662886250e1221f436e8c43184e278c5c78717073a21443c9886118de092c350839b156922761bc8a5a912f09441af88938482052c015488f86ea2c4a43ecc510c62297c43e8c5091134bc4988487da4ba218c43e488385062f7243fc4a1018d21f63128c4890d3050c2204783896a042c3c184d090c71bac38085db0506460497882b6895f12bc1a2486186ea2c3a42fc3b914f51da6260876890af094442acbbd068a211e07a8130907f115c032483988c2028a151c53505450ece2a783b29033165c41c48078e5e16142e4468b88c2194a344c6890d16031a3fec68923be126c85247f984221fbe040816a8fc3201c40d8fb48fbf02dc786416f855e096c0b747dd83ee057a3e8cd0502e237723e4c1a1033a085c0b047c5a6422b22168c09908f508be04082d080ab015411747c180aa499a132c05504c9051602a8144827b015409e419580aa06520f0c05503c1034e02a80d28d07015434147bd80aa1ff23d3c0550f7911f602a847c839f01540e7456980aa15a2286c0550a1904a602a81288f3b01544b6448b80aa122a1d9c055076502a602a80a884d70154135427380aa09ca1dcc05507711dee02a91ba8edf0154914476980aa49221ecc05507b111ae02a846a872701541c9427980aa09e23b3c055227d1d7e02a9012802b015400a42bd80aa0af23aec055283d1d3e02a90cc8e970154659474980aa3c7a39ec055279d1cde02a90f48e2b01549d0429d80aa0a7234ec055266919ee02a93168cdb015497545f380aa326a2d6c055245516ae02a91ae8b53015467f45a780aa457a2c8c05522c50c8e02a83228a13015485844f580aa431a278c055208d13ae02a8f1c895f015477244ab80aa3c0a063c055018d00ae02a802a892f015477744938dd60ad2248c211066d123e990835c89130eac1e9448785da430223ac4b50a4e3232236c5cd0dea3dba20fc62b07e6107c081444b823a44b221bc3f30cf6107e35e86bf114e17a2081c7d50205105e159882887b703d41a243cb872e01d2044c055275a06dc86e84590cba0e3424586571e3a02248a8438380f60e349d6436d894a409a03dc66108b201ec32b85db20b10d2e86e926d0db20d1e2bf845900f642242ba43218e2e0f6c9e1848f108d0c4602a813d271a00aa177c6db05db015476842e582220ade02a9186855715fc81a427580aa09048c385e1028908f609f8ca4845b04040c541f583ea0734112421587f6142a0f8c055024e4b9a0f7c0f302b5078e977815a834b33b40bd8d9c832705c40b68cf483171aec361873c830b12d430141498af60c9a05dc57d21fd016e33a8c7e80b302740ea4057915a1c6a02ac05700aa0dac44e405780aa0de405d805900ae49e402d8d5b0a46156445b889323da3d4c116887d0e8e0e8c108888304a622e445e86211962516202dc05b00ae152c9a4405580aa230a05dc05510d20dec46140b38e5e052202ad1f3113a01541b4886880ab1c4c44980bb0166015c02a855d261a19f20a4c669015905061a583491b4d03e642b8e5081e3149c85040e18b9a187c2f440d18b0650c203ac6df1b01018639386530cb20c3c11e404f8cd6102c2c4920c807710142a88f3b0e3e1c8488c40358daa1b5c2a88f2e803f3ae4753863d1cb9003e013801f208e0d12004c69b0d423a4a001c185006a003c1548fdd001204ec02780030466038403a82ab24ae45fc145930725ca069406080c505da0c449a1866d024a044408e9309037203c421e93b30cb6509c2d1803b0e72427412c8465188a01840f18b1d0b5222fc1e58eda80c33b7476a8e411dc616ac030403b830a00d4154807524ae002409d82330516000c98393430cda044406081a5023a06e4984800f087a4ecc7ee92e522fe196c0788055007600ac1ea81250556038439b8193031605240a0802f01f21c24246869b1d06395c73980d1288d062e1548009030a3f74007803501c201d411982ab260e4b94145800324ae04ec9a1866d024a04749848111018206940dc80f122fe10f49d9865b06220314a138737032611ec2d1893d2872217c45f818b0b4e078e63481f0832704ec0f5804f059e09646228971287200bc0c98e6b079238520c9c3790e2905260a483d11c7a1c2415081ba829339b41e48e16828300bc10a869d05de149c56640f180ea07ba077cc6301db18b453740778c5618bc536407580760aa401a81850466000c03b8111001e01540158073884e10f2029c36b13f100d6007800300a610f2007c2a9030a)) (q (ReplayFast.packedGroup 6 0xa1c142861b0da21a14303829506a201b400a85b502420512036c6eb00da1ef4220429586ba053c063806d0c11024600d8387052a1f8c36988cb068a1814080893506fa024227bc0030881105620a84f68da71c0446186148da30a1438088bf0c25186e14284270ad118260a586eb10d116d600181968a031cdc35844a78e4211e21c3c29503c71c1c42e4091948218bc5f54067979e2f6201eca350a5628da00dc2950e0201dc38381e3007a006c06280b90d0a10ac43087490c361ac430986d90bba129c2af8501285e43e499d8345247603d4341401b83c61c1c033855f01220a1414382950e0201dc25388db0dd6006a033c29500ce23a4a174067812200f414a870100ee1b6436885dd0c0e1ac445d8067040e0d1419182e10d05019e01e806721f1024601e81e30122029488585a281231c04216933906be019e21681550a021b4c3b7403d83c60a5438080770e0e02442af803d0d0a10ac43084a70c2500f60f187070122157c03b82950e0222ec375803d050e0a14253801b803651443698144803701dc38082950d62184c213801b0dd6095c01592d90689006e197801b04c500f603b81e30e0e024445d85b5052a157c375803d0e02222200dc6eb003600640338767088d00f634386d90bba1814222843d0da640c401e876f1efa199c07386b70e4211fc1c381b726423e149fd45b580ee1c0445d829501221854358835f0b6a3ef40a982570edd16d60ad832305c1129e3048607088a1b4c35880e71ef909ce1da83b7018d024603b81e3052a1c042168ca1094e16d406280b901864d54342886125ae0efc35885df0bba46a445a876f263a487c35682730e421df4048914c8b6b16d445d877b0c0e23a637591be8ef71bac380842d050a0a1c6508269238e00ac36c8cfb018e019c4344737a81e113a2dac077052a129c21687010c2e4ce434386d919f64d1a253c42d0e0216d49aa868510c2186c25386b10bbe177445a8017263a0d4413945b5885a3284a1786eb221a1cdc142802b0b6a113c77993948e6f10b4650861726721a1c36c876f19f6031c0338049088116d62168701238e1b642ed88b519f60d4435883231115078e14a870100ee1cbc47489430d0e22ec375877b127a0a14a2886070e6e16d4493933b0b36078a493c6eb0cfe4824493844e927b1dec03b89430d0e1c0449e933b06b51dee03b8943117625cc303872f0d0a1a1c3bd86eb0e020d1496c93948b5300742d4497380ee250c45d872f0d0a1a1c3bd870112e30d146539394927b01dc47488bb0e020d861b083b712790d861b0932107211cde39b8807088a10f401e83e1227925b622286d31ef9250e03b8295195a19a445d8943129742e41a241e383c60d724a1c077195a1c0414a88e90d6219a47de88bb127b223c1af4935982618bc52649278ad60ce2474c42d0a86111421e87370da6201c01e90210ed1232e99c88c38bbe22fe2ee8568917304b445c448f891e0e42226c3a3089922ee14a942e916b1b64304852091631cbc89b484383e20d1210dc21b033d201e3978667021a1434403429580ee22c414a8843103d0e0619483808a2b1454293852f127513d62c384f521e12186342842b0c2d210e9a985590f7601c4365942d08560cb42c89079033d1ff643580c6852b0dd414a837b1162242214ad18100ee1c04141938f0dba4d643dd807107564ffca16831706520cb415b829515d24a145408b0d25e626a22d9c5b3181614dc4a245b38a5646aa2d3c4b90b650a5638085a7052a274c063861b8cba1ff22d3c3bf029e0d7a0a6c53d096e01c43ab8f4521aa053430d93a70852109401587df0b4e09ec15747e382a212fc1804595843e16523c0c62118b10df6380835f267204ec20a87e280ef0df4310862b00ee3162244c6dd11790e769d9844080ef0df4317862b00ee12241be862b00ee0dd4458878080ef0e7403b837c89b7068486c84db0d0512261bd88e8873b0df4315870105064d648c082b725350df6383839d0912210c1be8c45116a167e2a18071274e088c10d859f04fe3d5a2cfc543018e167621486ca86fb210c244839d0a8616744a9859f06f9210e312884312a212241ce87071086150c62286250e06054443086eb04a2224c120907f04c9210e1ce84890b3a18c42a188430b3f10b43819181110609f49af802b00d20124221459d82a20c0421686d924b24ce42cf859d050e031c036936a912709041288893117600aa244c48918a122f623a884e917704448d148b9823200aa45bc76f2671122631284891891079e25a81e68b9315ec2e44489891218c452f44f187ee11f224ec70109391226244839d09e2504427888a585061c041af87bb113b080c447c15b0eab03cc1a244f1a3020a0c380855900e250b42789359056e1e9c92581a11e1612761838309093913c637484b9235a044c3414489891213c445a8f53111d13c631289510c4a3d4c430448989e2122444e44f18c62122442187071ea622da244c4f128220e7410f82830e0246042ac80710342067c08d810f029e1dbc015835b0c2a08d418a8489035e41a21cec755114a0e747a988b586f6254a1bec37d14b5212e0d6884a89e31c047a98345001e0a0c278835b06be1d4c98748a5911e1d561ce925d0eaa18c47a9884386f6239a3aac39d24ba3d4c312834509e246044a845b38dd2) (q (ReplayFast.packedGroup 6 0x43e43da8f84815f04a400a824f025201c414380150cca0a7400c82430dce071c2ea8195015e148c31b80c3039d02be00a866502520a7400c86e70486071c2ea8195029601c401383db11d21ac41578fa30d96064443683db02520054332829d00321b9c12181c70baa0654105873f07e2094c383800b25fe112444a86dd115213f43df871906ea2a040578aec89fb22a427e87190d862a6c5bd8f41138d02be05785c5096a267227ec89508390f6e0948071002a199414e814b032e04040e3873f07e2006437382430baa06541298707001622a41ba8a8116062c3457689a9096a08447a041c7802a1994094829d0296094c03882870c52071c0cb819f0a460f6a0e3c8e9038d0f6e07a8bbd020222549ff802707b613f41df83f10186420a1edcb99020222549a191f707e20f6a314cf570f8e0a9c0e344fd97320f6e20e88a8850f00543328129053a06f600c82430dce1c042e981448253005409481bd26e6078c12e8754837b078c00a83db0e7e0fe43368707002a04a40f1828707b617542f9855f04921cfc2d5825904ba13f40058227014223440de862891a3078c1a281e3002a0f6c12e82590e0e04a414386650baa092446885f30abe1cfc2d58359124e0edc0e780a71efa1c841c393da839f18dc22280b908be073a493d2ff077a4ecc4b648d1a2fe4b9432a43db802a078c332825d04921cd4013866d07b5231605c863687b700540f1866504ba092439a8259118a0f6c5de4303858e0c0c63648c583c6005412c825d0e0e002c0508129050e089c493855f0cca092439a802709fa18a40de8935263e0ef4358882712d906f699081bc8c530dec462862911a1249e00a866503c60974124873502521c0c49348f9874625ea3aac75512650a1e12e8249050e47dc1fc87148e6b16ac3a785f48bb31c0c37385d5097e1b6a2b6c15501c913f60e186290ada13f429b88e08adb14c48da41e1880a154c0f040318bb20a2c01845058a9650320e3c1c70d6113f65ed8629146d12060a783b706b10a1e499814b0e9d04a638080150dce174c33291b7081204a40c6c249028904a6a1780150cca46dc1fc81e3273e12aa027c7010d0e0a1c30a400d97c614ac5eb400b8cca10044cb84810e7e1b54006824f04aa0a74005804f269604a4223843d05524d6c9d94129880219944cb873f001a095412784810016013c9a58129053a063436c86e70abe141427e8ca10ada23e227ec4fd2225002e332800a86771c849f5418d8902175c36a840100e2436419d93590a960a9c7d186b0801b12042ec85d70db2100439f89970cca063400684ab04ba09640059031009e111c09481f10a0a03fe0d680fe809f02647c69326801b063424086d50db210044cb86e701ca013c2828447206200344be45058a0a157a027c04f025204ba282c4810bae1b5436c86e702aa141439a833a831b12042eb86d50db21004373818d088e000c9ac8734831b12044cb89330a9612042ec85d7132e10040a5818d00560cec02083fda76611ea097c0f3008a04ba0e3c7df23ba071c34b425b84b60baa0f0c3fd0bea1b642ec81e08eab1d543a74935844e0d648bd8acc92671b54458492782aa22c247cc70306ba1ed47d6933a91d34d1419680de91630d7c7ae835c81af150406b47498172071e0618228810f3ce496c40778b3e128200ac1c700ee021c3a480151162128492d48cb87420e8c4c448b186f6021c3a481c70b3e255a400c8cf124a020447c452f91622f442978932838f01dc0438749002a071c2508621100122c629a85271281128639785590d96436482284a10946505a0e3c0150e921884043859f1001038e39788b10cce071c07148618006110a011d3b300451dd61d3810b0c0516c629b852b128113c679c92e288eb3c5c862414d8aa64414278909e810f16c492d85b1010e1d24430925c810f16c461785b124b616c40a688e917d6021c7a9925c810f1d242d88c1300ee279c10883a306ea2c5c1a2824b04a2090423a81010eea021c0e581a30b6a0ce433388ca91d316c40a6837517262fac58b8719072e122460948cb827a43742bf84590ef70e1c021414d829a16c492d414d8ef61d2400a814d00ed230e4a3853112611dee2d8877b24b522fe0aa93948ef71d2403b807127fe1dea2d8c0150c4216c440048bda53e17b2449c37b129120061bd895e8b6318843a4801500ee224c0a68c19186e16c45f98f43116916c62958621002a1d2425a837516360d14128824b1ea609040888c8d056e04044f587751002021c2d881a30b1e2ef423088bb827a15e2214c37515fd05360a6854b25863d5c871827b0d9643642148425008e09cc20983b910d602248ee48938e9201dc03893ff0c4200543bd8b950e320e5c00a86210e92224c5f98861116b0dd458d48938c42005460c86dd06ea22f458d48618aa61ef6092889307ee47823bdc0710a964e9c7ca90e28e93005430443238cd20c8c35b46d380520074131461ba6420d62304c6090c351b462a986ca8c37297c3148c488c1318843178a64826b4ae409985810d6a06a409a4607897215f4302c76d01ea15da2dac9e7157202045dc4387816a33121bec65d0cfe1ab200ac0150e020a541c3801506a3177c2ee8090852b1ba425c86da812322e41a2406d8e4e2b7200dc5590446172200ac07700361c041c386eb0122) (ReplayFast.packedGroup 6 0x1fc4a483290d6105be0da89a50ae902560da8576802f01fc04a894906521ac400b930520020e3a00bc94900fe50243908095049619a49a980c705b22694171801708fd025603f8949012a01c4194866902dd10c60058707220e1dc456388770e99025603f89490496230c4a4896b26a6031c03f940906521ac44b6809500e208fc39087630f4e10c423b84411f460aba4b6c3290cd20bac11f933692d701fc4a4824b273a230a4a4c00b00fe212c12c8a0285770e3c1c882bb0362031a347c68f055d250e1d08397152524f638c8717145124b649e8b7c80cf24b4033493d967a2f9c7758aa48f7f1bbc3df4911922214d459d49358b5647da0e1c1c30c422162499c54b2589249e33383f50d512456005836b06f62452485d1dd10d5230e00588c28047199c832858907fe008c90348ef87460e844b548c3a20e188444dc36b06ea2b42436c3a30742262a03fc86d0e0e01fc005804d11361884129924c91370dac5b6486d80164be242cd1691185206e09c83448f93489c03887379e8a047c2a9919f097a1f22320c2411085164e7a9851980164b6a239cf5308130dac87d43b186d60eba192c6b11ebe185a03fc07f10be3d4c1b58324875f0e841cb8a82864b002c87d40f1873e0e84539407f8016217c03f825308e60fe420482490e2a4b6a03fc07f00160dac4dd407f9096217c005832500fe212c42f800b0dba0dec1b5886d10a61fac48e83b3273a156486c8b4716aa0fc40784325864a113213ec6ff085a09f419c93190b2615ac28c407f9096217c0058325089a01fa192c34509f22ef407a868705022b9415b407f864a212c42f869900164c6c1dd837b06d601fc1e383d10c820ebc1d84641844e242c48b88ef0566381a1d8c071055e090412888590d62183c8048714875f01c4157824104a21ac424b8736864b212c005832509f21134005884b064a13e418b869900fd0b5e03881250aa606840ce81f7045101fe36e836b00fe2e6441187b707a608445ae407f973217dca358a8b1092214440d879316e2226c59585cf05660ec41d7864118f60b5c03f8f8a89f3392c27c8bbc92330d1417087249097002c1b5884a91d3007404c485980162d1c005886d0dba21444068709166e23a45b083f310b21b1c2f648e990ee2d9a133c23904cd23462a9909e90db1c5c5b8485f86d6002c1ba8ad883e71bfc0f9484b944e18bc5b347bf8de21bcc5a6478386d62cca3aac4bd09551d2e30391048d6b0dac48c466d8016489a100c2010b4518a61b583808bb30e5c1d08a968b932a1c1d489b68b171c6438b8b968acf1b0c26744fd871e2ef40ff914889cf0dd45654435874e1e0a218c13d036642b21edc39707422a421c0c37b12250d5e375834504820944088833b8ede217a197c76f0c290aa60058a0285171a142188616850f08cc145425f8e321c5c54a41dd806e07720eac0b90665073e18482ae831b4b64098418987420e5c4fd8631152d01de20280768213125c2704077a1ca12ec25e8116802b10140388076801706240e7800b0c4a005408482531169062600a810906ea0634005862504a62c6a005c015001604241ba8188839f005408485d50e7e1b9c38081c7850647ac1ee92f1022d0636084800b002a1c0414189cf23d6128c9e387bb021106261298b2282a71c5c62f412f8e061b9c39f84fd04861d9a094c5f1088d045e121825500550426005811706f2042208bc01503c61c0412486e70ba6039612e814480631b5436c86e701ca03cc0ad80c1040600c2084ca6d0c4a299207fc71714d102be2af863680ef154c223403d97a618c4008c3570079002e00a801104b2002c008838103c5004600a80af04a600540058665015e4a043978a71002201dc40f4011865a199414e87010ace0a0c00880c6815f005433280ff001632b4940872f14e20cbc8ee80af0e7e0fe4124856925f503fe00a8665015e1b9c8db87010ba610240c640af802a19940058cad0e5e29c49408707065e3cf47de80e7015e47742ea85d9039e156446d40af8e5e19948db87010812097c11991eb086a1722008c15306bd002e00a86650252090c14e80190016101424b8011022e162a008c01500164dcc36a866502521014129824f0e7e0a7400c8243092e269c0138011029604bc0aa932102a6139c3908339015e04241ad40af854e000c3588827088100460058015025210141ed855304a6207a005c0150252093c057801502520a1c332829d004e0064383800b01fe071c2af82a9264203cc008803703120752154c0ff0e0e071c2af8287025200543328243053a009c057801906761754154869d076e073c03782ad04f21ac2154c665053a4bfc9d9884b0baa157c3328243053a03dc9a68445058a01bc154865506b21a0413c80a525e9004631b844501724b5c4138010867700543328129053a009c383800b0d6a02ba0e3c0af002a04a4332829d004e0064121870700161c0c19d81c689fb1b9c2ea92e280234fac04e801086771b9c4e985d50e95071e3818665053a05541af90f900321ed426182431f2a071c16283bf077a4cec67d823b013a4fac39081d881ff02bc38380150252199414e8019001601c40a5810f27fe065c0ce8217043a027407f89d3035609e419d92d281ff3e540be80fe87b719942fa84470daa4d5a057c0150252094c057881e838f)))) (q (q (ReplayFast.packedGroup 6 0x7245fe8527051108b612d80171e862f4c0e4871717ea08b41a244fda73a12b625684e58e020a0c1ad835f0406021444744ad80e61ad2239c2410e020a0c9ac82510dd61dbc0a240858e020a0c1af918110f901ce04287010506460444b8073114a0212039c085230201cc44185df10860a0c380835f02a222fa042c473010910866b48b3c810b01cc042885705f30be417243818a8609f2042c42100e6005c36e8b99070249d49ce83f1010a07241b582a91ac22d021c0cb99084201cc00b870706d64d9c1c08085104a07221c0c0170dba44541f88f230701108603980171732023e204939d010a023c0e444078e321c5c1b58b26811f0dac047436586d60c8a039cb0700e646041a28119056d01ce0398345048222e417cc42709f213f414084ac80e701cc1d982d7824a154c038819d21de07dc37582d701d250b4157939d0da24f0417c407380e6097e12f90e5057712f425d82b684bf09040f9c40707ee22e424b924683131c6438b825f1922270c0408b7880e701cc380828303120d6c1af853d113901ce00b82bb00e607cc0e486f10de60dec48742bb844e1c6438b8cb10f1e247a039c52300e60626380828306b60d7c101888f216e4f741b240738482148c0c483f100e61394128849680e701cc45c4189831207cc27141898dba0dac6b08b590a6e245a00bc4210576002c383859d002d00f61cf89f6802f005c01e84210b26274c0c4459d84b206622c9c82b0c6223ba004c009102d1086210885e89d3274c078442184a60aea20ac39f12090aee01e801700160dac21082bb073e2b5215dc36b002e108401e82bb082a00f400b800b10be092c2e4442186d600f4005862b084211f61cf8ace8843002c315836b0c62108450e441584961052210c62b007a108412581e0884318ac01e824b1195105e1cb83a31381008614093610842008220ac9d30bb107864e983da80bf156420a403d90be07842c9805f0c4a18c4274836b00161b741298a1f1442096401e871710a2274c4fc8793082e28520f0c59309d2078423e885e8b2719b400592db04a613a61b5805f001618ac274862516be164c01e8f53220d164e274805f00160dac3158f43220513a6005805f0c5618a2271d261180111f62a981250e4e43da20ac4e3021e1fdc14e42cd97f22e147758aaa80bf005c005870700be005c1b584e9082a0b347a1847c89d3005c005870709d2017a28cc0711266009638a8025056d145e2a5859c8a0701c486c893308250cae2ac832a89c701c410f851689231e04628447787ea190220ac01700161ad20f9c4b70a7a1bfc21685030689054e2a6909f222e1d843a583f708c504ee4ad8952807b217c00586dd007a094c09d81530c6203fc42787090b25054e005801710be00f41298ee68277094c0f9403d801600f4383813b0c56033209dc01709c600f601e939d02a6156431588ad002e4e7436e884f0fce1fc423b862b00e2002c384813b0ed5054e00b803d0ab2054c20a42e585ca0d1220ac6dd109e1f9c3f8841489132304101819e882b01c4384801700160a2423b813ba866428408083f1033a110c09d841485130dac5a8403d90be002c2448253007a07ce602828903e500f600b885f0912094c01e85190c62096436e85930f221ee44278717127a294c4bb849113f9164e129800b22f2094c005870703d212d4646428986260924144451990be1224274c253002e138e0058ee68913002c383847d0c5603349ce847d002e18ac00592b108ee18ac42f800b0dba1c5c42787e706d62d5c5a58c85224d11f600b847d06d60aea23ec01708ee217c9ce8017001611f438b8b6e88fb0dac00b800b09122d4223bc36b00fd0cae20090d88647244429885371219023e191808f16750c8e298852b16710b360058b630c422daa15ec5310a4e2bf215dc00b16c618bc51142a9967a149c5a5425b8de21bcc5a841a9873e268a04bc1a101e6067a03fc00b168618ac59e401780fe005c04b81a9048a095c28c84970e2a0fdc55142098776089c10441d9880e011427441a98552025e03f824b00fe0ca433486b70e42005c005824d047e125c913808b8aa6138c2a985ff08f9005e03f801701164acc04b860900a20ca48d886b1203e400204bc08b002e01fc8fc83f50016025c15480bd848a210a04bc051012e163419486b1203e08fc3d380bd12d904d6310946c8117022c00b859300fe092c04540bd804e006434e92ab057606ac402839503f20b8c0ec408b855201fc00b866900160ca4126824f026a02dc05a808b017a01bc43582eb078208fc16682af23ba1a74306860f004e21a209ac8c300fe0ca435886690d6e1c8400b824d26a61a14063823f035204f42bb92f503f621cc23183df03ae11040388134811f149c5a4400d801a14c490a401780fe19a40058017016e02d405c832b06461ac439083c104b6191404782eb090608d47f383f50579096e03f825b08ee0aa412dc07f0496096a218c445088e109c209425b80fe093c12d92870861096e00b807f016a0cac05b86b1049e002c33983c1071e0ac43a6401780fe005c12d847784b2212a12dc2a9002f005c03f824b00fe0ca43588685049e230a00bc07f1292093c03f8949049619b403f866912920ca400b825b0562092c00584770ce61d3638391070ee22b1c3a6885b1f6906d60da88ba88ef) (ReplayFast.packedGroup 6 0x31423a6c7210e3e1ce421d84828e97135c5f54709884e0fa443a46f3a7660f7c21e46d1a76610f235fce5505263a42009ce531a0635546ec8ec900263b6a34ec5db0d391ae637f85db28d2186235bc65d0d6d1a76657876900551a162ed87648cef34140bd87d1030638ea018c5d3006119b613e86470c2d170e71d816d1bb9009622b80248a8f1b5c1f744e785e2414a002c0050ca9130e18782c4896f0bb432a447d88fa0a4c14c8cfc88fb33e414f8e42834b06941a683491b8106966d18e4c8327064c0d24473804e0074098444b8dd60512210c02f0d1a3b82205c2dd185110269ba8ce8801300247708e910d3e3b5a1d8cb7d05662a9217bc969041f310410789f485530d140228f1483d310b437f851d068a130c392413f92b22da409f8c1483af2f9c2928c0e83332fe42928c1e820f041c30f85cd0c39035e381854702a22062066c271039100ce96181510e063d5c1ca827b0ea20ee42824017a2ee334c00b825325f1005e1b58b67002e21bc0668cd300660dac20482f70cee13a2066ccd30de61c5c1b58409002e1c1c0f480d7019a0aa4385883b04963d4c274842081af0664669801710de00cc1b5840901ae075a0ccccd303d21bcc38b836b0812005c0cc82a903920e8417b8a8483330dac66981e90de600cc38b8409002e06640e487db0a460fc41bc83b121b2285a1d8c52707e62cba0ccc19903af0bdc2744199843e161c08e81d722661fcc86940d788961b42019c36b0066035c0cc83b10a62094c1bc8a1a87631ae401980d706d61d2c00b83790e2e07243778253132e287a0ccc4090d7200cc06b836b0e9611cc38b80170eaa0de43a681c881af1c5c019819907620dac06b86dd104620ec2e1801710dd0ec62048033002e0bdc383886f0496033217bc70707463d4c1258078833300cc34e86b881af1b4427440338d721c5c00b870701ae0664019866d0ee21a140e483b10dde0fc444d85d3157d066606b836b0e2e102400b8707220e00cc0cc877108161f6c17b83f10dde1bc444d919d09cd102e38380d70ee219b40cc910706d6102400b847d10761c2c8e186bf0de2226c45784e707e2467206bc6b906d61c5c20480170e0e12dc06b840b0066139c2ffc6f10a560722205c40b0bfe47e424e44b78d720dac3838033096e14ac38444b7a20e1ae41b587170812005c3ad87db03920fc437884b709cd1d6e35c836b002e11f441d870b0de21c2683284e688fb20248c9847c8d731ae41b586f30e1219b43aac70706f2094c3fd47098de61c246698717002e072435f83790e9a3214301474d86d6285c0398b5a8e131ae41b587090e971d2c12c84e88e97096436847098d721a16342849c8de710247a18cd283d31bc438381e900e61efa342c7070d0917fe27482590bfd1ae635c86dd0e2e0dac00b84090de61c24427883d0e961d342e1c36b002e1c1c06685c300e6470c5af474d8d72005c1b584090de61c24437474b88123d0c35c47099e860e8c4d889ad136610dc4d746f388123d4c35c46d193a60eba2e1c5c316791ae600b86d106d61ae42ff8409002e441c3ed83f111a11ae600b86b90da31c1c0198ac7220e10dc3b846b98e0e1f240cc4473824a11ca34ec4090a8304943fa450b907620f44048392896f150425b850a8d0b093c0cc46778a8e165c96f466d8e0e00cc2988770820731ac08188de8c8b2aac2938aac8897087c225463187460e842ca8527130d18be5f5852718250af615e8aef0a562bc2314d3b3087d11ce20584730eaa452a310c3a30742231a059c57b0165183e873838e8c132e7c2548bd88bff0e8c1cf8994810f021c09845df8e5e242c2a19289044b241c11245c9872e0e84546459d954e3bac5bf459587460e844c2405982be44cc9d580b503ee01622c9c6eb21e514ee1d18397135513a61d183a112fd12762748894860b0c1424e452f8a9e165221bc531086d14362bf876281b71b7406d447389761d6a1e1c71721950ec6298867684d71bfc13543938dbe0f0a01fc57f007d09c635c8270870b1bac1c943818db24c2a1b0c4bf070908b629793d6810b4b24467821313b501ce125808500e63d4c4c9408580e61c1c1b0824b07020ec42918085089a08b41d088f4845b04ac90740858a4602142398707045911ce04286ff0dd612dc7d69319202d0ec61258073002e0ec44e984ad160e14321d8c24b06c201cc04284728703092c1b0807307620e0429d89d309fa14d42c5c3a1072e23c21c0c24b06c201cc226808507010ec6125836100e6005c1d8844d095a14ec286c4fd04a60f6c8c990d3101e1afc3f58c8a89fb0e841cb8a8e87630d84042824b07020d86039824b06c211341d8870105060d141ad835f022a4c3a256c3a1072e2a521b0c24b13a6092c039836107420e8c463836f12fd0d86380828306c111ce1d083a306d625fa203c3a10746260a1d9c3a10746263215cc3f505710be601280710ab2109c1fa844285af01c4218428987ea3c4a13ec3ef0dae186212dcf17008f011c209410d91b23882039c24b04a601cc047c47309c901ce20482f9081201cc047825b0e5e01c42ac92730d96109c12884130cce1a44286810c84b704948d6408f880e005c0478409160e0b5a0f9c1f321c9054e3978152845b148c13e816480e712b423984ad05f201cc25684fd045a0ecc12d80170b16)) (q (ReplayFast.packedGroup 6 0x3043b24181889a51aca36823d0b9a187c36740dd87761c4c9d5822703d60a44291813b10d222bc1568003087222ec1dd844d044e23647048e19114a380406e84948277113409d415991b2229209dc3ad28d651b411e85cd0d9e187c336410780121c4c128824b00da1be478c8f3f020e0d144238bbd049609443758847031a4eac5cc844d07761c84291822711ee1d343cb88ae820f1bac2ed86b880131374083806d04a20d14423800904962ef446389a51106094c12082270dd605640a381810276204c29a90d1064504ee11385c3122a04ea0c0c251026203dc12582530a46157c0d884390a421bb40c0837b119d06064c98181122a46120d8c2270326094c48a818186d22dda0acc69d0cfe157c9a880d8820f137408383bb04a601b41138303021a0ab4154886902b22b340e1881282b30eec004822700da094c08383030482094408682ad055201bc2af86b1068a04c423983b901ea056413c8f3903020c2c27f87b128450606252849f284505662af85a10411043615488ae820f0024129824b0482041c45f92bb269a0b12083c3bb044e01b408382a903d203640b282ad1599041e004806d0abe10b437f810700de000c30c828b26a60aa436c8fab0b42031a083c06d04a20904113818080130944129824b00da04341a288c7110604c406080c3036226943c4888f01ee13e40e089130d2a002448e8107121a089c308895f10ce245431541078a46241448e400982b2041c00488130a6a14dc5f1400980120dec4354107844e148c21c8107122a139c0428785041a5002273c79b10d5041e29086ed044e041c588883b101223c404288cb196207220e0c10d04a201b41a28131118e06c412580c109f2223c4418241044e1bac14885f70d3a176c2af8165031a05640e0800311b237b47018d9b09ce384a308ce3b1aae23246ff41c1855e1844222415982ca157c11380d900060dec09dc13b041a21da09dce031b360d345bb410d84a6056443381c1021a04ec4ae862b8c3e259209dc62b02750706036825302b2219c59883bb044e070448781e902ca387475987870c5625a2487c06d0496094c0ac88bf0bb60944375855f0dfe1ae60c68344838301b415441598496094c0368159055a1ae41dd822703820c0c434837b102921ae1b48b7283831ce41dd8227263248cc0e046b9855a0eec113806d0d720aa40f4816515991ae600182ad049611341dd825300da089c375855f08721bfc30c86b90b96005c5cc88c318c64c0436788d910d505661dd82530496089c0368911121e244c0ac8193026a22ba489c0c1111e1a3a488c2a901b1243e1288241044e01b42af818187761bac15488af0d3a0602486c36b0ec124161b581068317062c5f548f1a25221b48c241c1838234c443b41c1844e07041d648758dbe0214654423d844e1c6446c8b89047a2caa3cbc3ad0e532e240f3943a8cdb308c3368719173519b60f383691685138631586b489b3089c46c8caa86070dec98040cd83160332036c24104a201b40f9c49703e501b612882410cda0c0c7f184d9055a0d1445c849707ee01b42704135a8d604d498046078b9a1b3a26cc3450dd622e424b83f70f2e1c2422143038cda094412582410dd6154429e84d9068a125c08c890d055a1ac430384f906060c541c7460785da19fc43a44dda59625a226cc3450496154433682530482136426e8729055a1ac43398119089a22e43b686070892005c47847298a7a2412336c66d068a090445c83f7213d19b612882530496090437585510a7a1cc41a2811909b2137c26e890d0e7210e40018729117219b4338845508f519b617686db0cda1c12486c53d068a241626f84d90aa2090437588b90e12110247ac211129923260df88c891e3314c46fc40f18c1233e1b48b64918f0d144238c8282b31aac0ac47c395120c745b9463d9d4a396c31e8eb48303005c9804171830237040b88d00830305d40c08ce68cb319643e182c487f70fec15b48c38776089c0428c5128d621ac71048bf802e248448d833d002e2cc447d892112aa258436f8388917736fc0b68e1a915f22bc0bd816d19cd22be6ca817119e122967048ca91956386c70c8e01234e0a5a367c6df0d9d227601381310689219e4aa836b122520fe1fd883f10cd1cce32e87330ca5226e013857d112f11843b6488f818202d41994883a63240f41c8487786f60da44dc410d8776089c598810c90e73824711869f1c3521ae70486a11c3521a66e2816d1c4121868c9927d18a9181e230860690bf10cc21f485b984a31045ff85250fa1215e53c8f33055d212e62e886f189d2066286802a8e9721bc792924122520fcc5f646258e1620ec40487e50e95124624886250c5631223a5c5ef0e95205e3448616900b178432c83e507be10fa3fdc2c500091fce6128bcb18a62ffc13789f48fe3031c21584448fa331845e58bff221e314a3e4c06f0d6e50b448547bf906a416418847b988ae41ca3cbc53d07ee1094221478f8bc2196a3c0c67518911dc621d82ae889f113c344876b80de0aba3b2cb2d0ae51cf62138f1710c21862010c3b90e7a1bfc34e802104d11d8e157861108850ea61d48ac48a6725745f8853318691d8640989688eb71e5c4b2410798c64eb44fa8c5b12d2314c5ff810717950ea64fa82f717960ea43f7475587e62fea3a8cc592252) (q (ReplayFast.packedGroup 6 0x4c375807112661c1423a40138012092c11e806100120b9401482510bba112c213807104a63d0c06d835704960d1408083d502c610c422085230322061c1f883df002601fc050933d0c1a032426b87e90fce20341b581df1326213a0efc6c10bda314a064cbe317fa275c108879a814317dc148888f054e452430b838f061e29e4199863b01920e1c050407f80fe13a426b841d0fd21b0440685ed16cd01fe03f8b44814336946d08ec308a21f3c7d2874108363f64204401380c20024172842700e211041ef83f1068a094c1288f430862064429180290bba112c376824b014204043128013267a03ac140860d09f20a2c061914917fe135c3f4880d0f2617bc4658ab7189e0c743074013801201847a1824b04a60d1408082e5084e01c422083f1005209442ee844b0dda10c42918625030e0d5c050816305220c5c44782a72292185c1c7830f06660e1c00981df0616135c3f4880d0f2617bc465860e86172f845fd84a917410a2e26288350ca60b043938095018d0186125806083870f94211851280c3094c0e180610dd60ad4004825100c23d0c0e1828b0607156428184a085f301c42ac84308317005c980818a85af005c97641c384a6002403081c300da3d0c16b882d1732005c22680db005e2b140838c8718c50b5e00481c300c2094417c41c384a6018441681c3249a314a151cb99002e1b7c427880b052f31845ff810728262f2a0e1c28b0012094405080611e8611341dd882d0546070c08386df109e202c79286cf22521af4364923903920a5c94942a3a60251b409a85cd0d9e1c641b58b2a852f132c1f982971c9e1e0c91c4297882248e437b8b34851700241458f4304a20b5a145c0090ab20186004823d00c109be3708cb507622f9a11ec0710fae15743898fe312262304112c7490c6d0186004824104a207a4030406d84a2090401281b50bc21c52030c06d04a60944120800900c21c5406d80172602062c633844d109e1f9c0388933041331046128bcb09322ffa0c5cb9116ca312c19e818a80c3002412882410e2a0184004807104a2090401385e104120904128800900e201840f5c5e1004e118409e81eb0eda1c9c4028653061e1fea030c00904a20904375854b0e2a17840138461027a07ac382806084131ccc33d83e5088507ae01385db08c204f43b687270cb107a6286871483871c6464489c716f6020454d41b58cc241cc261865283634bb472f406180c21db20c5cb9107122ada037c89b056d0026036800900de094446389a504a20d14098857b1165043641588cb080e107c2ca40dda30a062a037c009105a092c26e825300da002406e872f077606c40b5810d002e4c040da817100de0ab494094b10e4e08920dac01718ce11342918180821b01b400480dd036205ac39783bb0dd60c9c32e837d0d6e32b415686810c6e16ec0868135032506c6036800901ba0eec2a182a903d206c400b85df26021c9c0b882ad250106c62a182510e5e1bac44e86b7056a104c156844681bb037426e413b8d6a4e6443340dd84a603740b5806d02760eec0d88171055a000c0da81c186d220920dac3bb034a39a41bd87c2836301b406e844d0a460dec46a8181984a2ffc0f389f482d71aac0ae41599d6639a47268eab052e3a7a09dc44d075a51ac9808515273219b206ec06d04a6094412083bb0012150c15481e901ba04ec00b868d005e3ad40ba8dc68277465c2bd85971036213418841078922205206ec0db089a0eb4a35930128da04d43779129101a0dbc42890cf0d860a8a004c06d0482092c129825100120374310813b068a231c0808847134a2ef41c88395056223f40b581071fc61cac32e8523036a193c357831705aa1e443ca87e70e36051e36184d11275041e129816b04961c4c1a2810111fa030c23986eb04a2041c21982b1018204c4310888f0d2a0d2c810843d02b2148c0a3416b8dbe1b844984159844e1b0446c895712ce1e6c0e041478c42213c77c87e7063a490c26b893682770d1412980dd049604ec1dd8b3103021364310891d12461c6c3d688fd1dd6258a09dc25100da211c06e80090e26094c12582410dd606c41dd8b3103022cc41dd84d90c42208c3db88d911fa4d8c4b341078df2176c0c640dd84a2092c03680dd10aa0374083800900da0d14125824105960eec3898251044e4eac09d890b0132051c45782ad11b238246ca8d391c0e0b4c3214147889a3f8c2918713075a2e64394413b84a6094409880f7108e1c4c9d5847304960eec113813b115e0ab400181470b1e41ec1dd813b044e21a4346816b02b10606113887482d7089c46c81eb1c3217e471141598776089c09d8869089a05620a3c68d0ae615e42bf93b30386230a09dc13b0302308c2948bfc81bb041c004825104a6092c120806d01ba0d144638147108e26941c8839502d61cac32e81b50c9e1ab20f5cc190a5a30da0b5c0c32092223c389834508e610cc3c48101044e0d2c0b581c3844e23640e186010f362f2456189f317fa09bc61141c3983227ac55e8bc104de2fca0b5c085119616d40b589e6838332c436740dd868a041c004871304a2092c120806d0dd6211c06e81b1a23e1cac32e86d522221ccc35982c50caa1a040d8879d0d6d06c69d5856104110376128813101ee211c38982530496090406e8f4d1e1e1b5438f87210ff6) (ReplayFast.packedGroup 6 0xa4329878f0e4e198c16280c10b460c4200fc24b0012018402c835703aa0a8c3898027005216ac1f88b07067a0eec16583651ea60d140ae8101027609bc1b58445055a03246288c2f03ae007c3c08eb10d4239b2064cb99033220341b78851019217620ccc5ed22aa17340cc8c3086df007c2568f2486d73acc75a8dc10c7a3a7c2fc813e827750ec5c48b310a5204ea1b2c02700520d5c2d580590596002403081d505461c4c1f88b0707762e64291836504de0d1408081e1083a0c821b2cc8502750a8e01380290b562c1c00b83bb260200bc75c824b18c6314c30f89430545075602c802700520d5c2d583e300122c1c00b80611ace471c7a9834502ca07521abc33d00b201841b5835706de0d947a6436f80120cf4125806106d611041568003004e3d4c02c8b0704a60d5c389815d068a040401482cb17320eec29181e106de09bc1be83ef0b961b5438887210aee15c40e6858f0702314461785af17710e065cc86cf17320eec38d8851114a1eb440685ed07020e242fd85f91c910e265cc838907e606145d34389967e16745fc43819d523ac46e3846702da24aa1bec3bb00520b2c1378b9909661c6c42886030f5a20345f9892d24fa2ff21b7cb99039d0dae2ee85470c250d9636b86d507dd0d5e00b802f260200a41dd824b03610cf603083ed067a359c38986f304960cf412980590ce2002437591ef0e1a0faa19ec00900b2005c03083bb2602094c192802f020e3ae2192c3df160e0fb430b91c70c263d4c2af8003054e1d8a0d8c2cb0361016600e8027005201842f084610ca61e3c38f87270cc60b1406080c50622168c387801d00c2009c2f084610ca6198c3c78efd00520b1406280c10e4e002405b809d0622168c26283ef07e24c8c86f83bb160e1dc41578519276a0164a3383650eb625a40bf8872839f51aca1d946d171217340c281cf0c3e17620e7c1850c3a1722064c61f1285018600486410012018403483e7084a073a034c3e50c810186004806100d20324333847726950bee428841d0b8a203426640c980121904004806100d2032417d868d1e7e1c7c1fa934a86432e6427e82cd8e361eb416642fb88ee426411ec6410bc2080617d87b8819301a400480610b1a1bac39890350d1a0324004847700c103260048641005200742ee813d07dd01a6004806108aa1902030c00900c201a4064911f0dae1bec0e7c58125a215dc2528200827751aca1d946d171212d42e688bd09a50326034825300c2002458380c90092104c810802907c20f8c125823d0d1a073c21d8f0f0e3e04ea11ec6eb0df216b2064c3450482094408a80c9047a1b5c388871f04960c3e27b86190d1a04ee28980c50ff503263b780c8826b02dc05c869481930bb4346406980123d4c125800901922c1c0308135027601a401b830f0482094c15684130556005c16593010ec20eec1928e691a920b4c72d430f82760024064813500c22c1c1208003061e05941c08c8f0c810c3e1298b070c820eec13e82ab002e4c0474f8e9d1d6639342fe944e85571784399427d8bba09f211ec3ef0c8104ee0648444826b00240648b0700c211140348037087a0fc4129800308260c3c02cc3bb00b204d47528eab1d662ecc6a44135826a0aaa02cc009160e0eec2fb875300b20d140d28101075e0c8411e837b02750c86667832119990c261848332864b0eec5458ea51d5635242348aa0861f0d943b042aba8d64c042f78efb1621032600486410496032211ecb4526da2ca2064c52300c20024583855f0982032421d83ef04a6178411e40c980122c1c03080c90052148c129844107c61ccc11ec017068a075608087d08193018400480c90d1a1784583855f191e10ec0e7c1d50626073a0eac69503aa1a3a064c01d004e00243758b070ed2157a050c58b027625a2030c00900c219040388fe080c3092c004864107be2c1c375834504a604041f580a1087a00a403083df089219cc1dd85230abe1be438680c9047a0aac137830f03c30784191c4fd095a443c2e4430f973221243d5830f030a0b361668b46861f307c2078c1284df1b7c13742ab966251aca1d8b89173246443f488210c7e12b40c2423d8c8e387a064c4610d19028637591c9001219041a2810104a60f7c58380a1087a148c23080170fa102861ef80a080c3193c1654013a8d6138498040098dd60024128806104960b9400980c9047a0f7403282ab0b0a40d427c80b705a10aae03086eb00120b9411e907f07ce0324009824b0556488427c80c1061e15fc28785708557002412580c900260b9411e83dd0dd60944032907f0c1611ec04c82ab23b908f6009800905ca08f41fa843c861701ac111819e847b08f42ac8008847b0324009806100120b94125823d06160c3e2bf84c50ae2168c06284a5244213e2185c0610012032400982e50496030427c85e106161b5c811430b80120b94125801301920d143c486eb1e2e11ea15ccbfd27322faa11ec01300120ae417240c98026002422a82e48027002417286eb002620b406480090026156436540dd81ba07220efc3a107462642009c009049608f400482e50dd6004c064c42507ce1c22009c00900e21114004807105ca1bac2a580130e0a3c5c220401380c2004c12583250cfe1a1c27c40138012092c11e801281431bec94a407f88c20fba009c00905ca))))) (q (q (q (ReplayFast.packedGroup 6 0x4eb40f54269908e465c28a412b804a488409a809907ea11ea006c05500123d4c375825104820b942f081950c6202ec128824100aa1bac004800b05ca17840ca800d068a04442bd86dd04d2213c38d880b0f2a1914095875084d31b0431786450bd620443ca812b06a6308a095c31d1052183c15887be817709440048055017614543818269068a045409542698dd600240058055017614541208251032a1b64291807b03d6165c23541eb90b20dec13441b585da065205dc055048209447a985230ad201c40f54061848204f444b82b680ab0024375806100aa1c0403985db05761b6a02ac055068a018412081011e860024583800b036a0ce40d180ba841b090413b8e4b04fe3f1a05dc0bb0d7a1aec377886d0d9e312205dc0bb0e1506d6030857d068a090445c8251092e04640808f4300122c1c005812b08c21bb42bb870b034602ee41d8809058e1c2c41d8773230a279c106895680ab09040048061160e113400586eb00aa2e6405d86ed0391015603084b904a209040048b070016226c45c8f4300aa11649d690dd036a426c36a835f06ba09fc99d40558afa015488284b911364fa429e8270817715f425c829501760b2e43c860481770a5405d8f390ecd09c6113844d0596021465880dd859a0722030c00904e23d4c272827104820374421806109f5037600483450202002c16583db01b90b2e16586bd0d761bbc4a186ce85971c2c8c2883b10120b2a166c6ef0de20dec4a042cb8bb20f6c93e894280f71bac22c8241036a1b6436a93ad21ba426c03d934285731294289427180120d14080800b1326037606e827105710b1e465882b24fa21b2162d0e31eae12fc13f933b21ad01ee9e2807a856718a423c42a39172198441f420d841a0712140c9ed039e234c61c427d8cce0ffc9c8427781820b1c16c426f87e64a8413b4269925624ec21b894e84430e84643418192d227d41d181808433100ca3041e1871e0b641e041d787ee22e20eac96913ea2b1410687f2839f0e8c4f641c191ea235a0ccc3a1033106c617c83028317062c671817b1ac9062e0bc817719e1059e70f93b3104e128c01483e90e662832084d3db18ca1812064c0c902ee05b46ae40c99aca059c6ca4059825a042200fc3eb0055004e5c882b3156d002600f86eb00260ad41a2801304a2032402c801f105a1c141298009160e161c3758327002e090408081150c8204fc78b843d02eb148c3e8413fa0fe02fc6de40c9868a004c00f93530012161c12882410192073409f85990b7213d209fc13d0ae503269a982510482161c455813d0b32166c3ce80c70a021daa02cc01f002600242c3872f0a86165c2df4013801204fc1a280c900263d4c129801f105a005c4b4802f0d1a220c95a805882d7170c0ba817f1b390166083805882b336541a68e0080b30164720413f80121904064801f0052004c1258017105a4c041dd802f0d1a06c209dc89f1131032600f882d00120d1400980c9022a1c14128812b8dd609d2064c009068a04541288241003e161c2cb83108027002400986410496032427c828115ca03149e3899a8193002400980a180c21902010c3f50cc2115c9a5401380121904213801f0e5a002400980172602092c1a2812b0042094c7a9816b07760324050861712d2000c0b840a1814244e49b0813b0502000c3f8413ba6020eec4b481c10b4a0562064c24b0012004c010801f0e5a3d4c1a2825302d604ac00b930107761bac06480030876185c13e867308922b1406d83a111be062a064c58712d222bc2de900924f50286153861722720c22009c4270bba002400f86eb0026000c15686190c2e1b5c17f844e80271114004824b003e004c10c8221102e1a242208efd07be1e3a009c01f0e5a00840048f530a46094c125816b00260282034c3971241004e1dd8193002622ba010c0090dd63d4c1a2824104a20454320842f0041007e004801f0c82092c4e98061835e160426284610aed01660b68de0803f0024320824b003e094c004806101922c1c09d805911423f8c38985230aba0d1408081e1077600a4165826f173201a493b813f07e60bea09fc185182501a65cc82cc80b300241dd8061003e032401482cb027601a45cc8017160e09bc629813f07e2316c2e6805910a220342f64199872e2a6209fc00900c2007c0648017160e04ec01482cb124e0eec1378c5317322e745ff805910921eac09f83f305ae396209fcb35153e3bac5e14069802e2c1c0138269084e0c9430b8f53000605940ae855f00d104ee0048061003e03245cc8017160e4c04a1d825311423f8c389852317120d1425a810103c2180a064c65d0bc21a2a034c1710c7a258202cc3a11589007e00f83f50012007c22a84c5194642b200fc24b003e0f741f4825303321094004806100d2108c02c81cf07ce0eec0648c51185e2ee425481d5088e00dc74d83d71a8d03261dd801f07d2094c0148199084a00240308069084601640e78b07059609bc1f38027027607547a9834502ba040409f80c917320c841f985c9109e1f9c0eb861f1781075e5d49127187d04fe31e8dc118be187c09f41d58872244c2d192d082772e6458383bb1d7204ec428880d0e95073e0048b0728762e240ea824b160e2e640e741d58a523d4c59841cf990a073a0ccc427003d04ee2ec84ad0cea250a02cc01d004e) (ReplayFast.packedGroup 6 0x36c428880d18a6065ca27927d036108f60f98227075108c66088be9224e30b20d8c755178d065e42988510fd620342f686c70b9a13545f840138026312a03fc07f0055062660b8bf10a4a30d20b3c22711f624a446b87f9129902be3c287ee80e70e8c1cb89c4801b092c006403780560ee4079851a801b094c006803700e60024033c70105064e3a01bc0af00121c0c0338345006e2ef407a8251048200ac00689d3111602fc01b800900ce02bc3818345177a03d4128824100561bac83f83b902a7211c084c54b27c103763bd8570815f00240068067006e09041a28bbd01ea094401580af1e86083405fc2411216075c139845b08461d1422084eb26a102be01b8067048213ec004800d00ce1d1c01b824104ee0d145de80f504a200ac08088470016242c03893ff018e108c36581d30a460fc43124067801a019c0b38009015e1c0c00680670dd602fc1a28115056e199c1fa91d3269502fe0578067006e002405f86eb068a106413840bf815e00dc0358008815f00340338167001a019c38380af0176128428a40bb8a4605947a9825100e24364120863707ea1d2404b80be815f00340338667006e02bc397920301c502be033800d015e199c004800b0e0e157c66b80bb068a045415b83f5087a4ecc9a540bb889a0372057c0091ea6113401b800b17320bfa033c00900ce2c1c057800d006e11347a1810901760d149f88b990016062436e8851101a054a0c4c227010a34fc1bd880082a7002c437912912b214dc61841098b06177a05dcf43160e002c113853d11b238ea057c00d00ce00dc58381530012019c05785230f7a00dc5cc8b07089a002c2718607058d02be0048037015e019c583844d00163fdc0c480dc815f3d0c033c6eb001200dc03380bb1ea60d1408080af0a46190438184251e2e10f2057cb99001602bc19183da817700240338703006e094437580bb00d7090437590e31eae054413f80031f2a065c278806a80cf00dc004800b00ce3d4c28a874717320bfc1ed80cf8e1620ec3f2880921a644a460a8bbb110e2fb2033c0cf0012002c01b8b99089a019c1a2939508e603dc2bd8108819f0024005803717321134033825103620032033c7470dba07244288067101a21bc8948c150bfe30c2057c1c90d7a1bbc367895080d71c0c375825121c6054499d8195077200ac1f48520806f090401b834505460034057834504a2090400486eb00d6065406782ed054e0b5a035c707001a00dc0578493068a01ac004800b0e8e157c0b2870b107608c433b800301d60edc0f793b50b8508c60508cd7044e188471d936f010902be01b800d015e059e5838022815f00dc0358345047a00fa01bc2510482003432e80090462033c01b8497015e0d1445c828f02320252075c61b072102be01b8b070482094424b834500df04640374037801208c40678037068a01ac006865d00161c1c05792810abe059474880a1044e0f4471d40af8482197437582ad01d6011c810875f0bc211cc32990f30d0202ba075c2ad0cba111c2af872f0b2632b470f8473104d033e12882410dd61c0c0ca835f0bc221f201bc00d04820944181823100d60024005870704d2197431d869905224a04075816702ca00dc067934d1c8909a6156865d088e059e2af872f02ce32b2118c2510482003432e80090462125c1348345051e024408c85e12382025632e857d00aa0c4423080950d02168a134c231001a3bf41288241068a0464134423180060a9c004806b04a20904006865d00161c1c3758231068a0b040ca82ed05af03d41ca8f370d610b06940855f02ca231474883c707a23acc71d92d704e508c637582510012090411881950bc21b6477e82a704fe01ac006864104771c0c15490f926760efc290823b0d6108c6006824104a20c0c00182a700d61c1c075c65d2502157c223406b80d60024128800d0cba01b4172802524421a0411884810f3a03aa118c2a701d749fc1fa84a680d700240138f4300d5009e16b802705c901ae0048251001a0d1408880eb04620b9424082c10d0209e43ce806b055d0b0617684810cba12dc32982c108ba1ff2118c25104820034181823100123d4c075834502220944120800d0cba12dc7228f3506b248cc9ff40eb868a00247a98ff7001a0a9c001830906421a0431b8681032203ac139943f04f10cf62ca87d5080d0ce6139839080ff04f403f4325876e50fa190c2a70d620032184c34502220944120800d0cba0c0c77e84b70463074c41393b30555033e72a8d571cce3a44067823105a61e62181d02108261d7c15542ff8e8e072217cc27f05750806176820100550b5e12886eb1eae09ec0da42bb9f0a4cec2b9426980561184245405585da1a2c015400d801200341348055068a090408c87030dd622e43b387030a461bac15d4269848200341a281d7001a0944120849700aa148c13491230b650b361c687be858f16c44494059823204b4375802b1e2e0162134c009001a015429187bc801b0024006886300e5003602a852300121bac00682690a2a1c0c27882b71e2e0aee83f843c84e314342f291be84d3015429180090dd609441728241027a09a4381907f27c109a600680091ea6015400586310c5e21bc60f852717f107ae1fa83fd087902ee0438344801b0034004800b00aa02ec1a2824104a204f4050884704d2)) (q (ReplayFast.packedGroup 6 0x1bac08c812d024a4c4413d89e51e9a137c00f402384a61bac1208251027a4212010c0610019003e416800d8dd6008c004824b0482094400681950042003c17689d28043002412882410dd600340ca834507721c0c12980130042179483f810920ca11ca010c00904a2090400683450772004c1518027108e4eb2006c02300120d141258013001a199c010864113a6488422b86812342074404683388043008c125800d0026199c249825104820d140108bbd0afe04f407a82b708aa0372010c00900460034009849304a2090401082e524421a04192813d0b464372010c01304820d14151825100dd0036011824b00260034320802113a50036006802304a6092c1a2810103be01ec6338bbd034602847a1806b004602840048241068a092c03d8013177a03d415b845504a204f43758453015e09cc11180bb030e0d5478b80628177156418540af804602840048345049601ec5de80f5056e09440098e4b016e09fc04c8359030e07aa050c013004609041a2824b00f615fc128813d177a03d415b84550ae211cc1fd81f3010f0e1c168407b84960944120834500260a8c037812b05c901be098806d908e03dc9d6406b81b6214c42787eb101608c403788d3187a49f461a402d8cea0f0a011c01300460034125834504a6049c08a8241040200b43338641007f04f422a90ad03a24682016cc63005a4bb462d927d10221e544148ac4805b2e446238ab718960c7401640238012008c036803f04a601ac004834504a21c0c375808680db008c03d824b001a004c01f824104a2038c05d81e911aa060201fc0230496004c1a2806d007d008e125802300f7003403d824b089a02bc12980a0815f004c120850d0121028606d88d5109e202c629810710c2212a03dc009049601ec00940238046004a037c9d513b2449c4ef401f803e019200dc6fd09ee4c42009c01b0496004c12084fb0026028400dc00900361bf47a686eb002600241298f53068a2c1c09381150482006c2a486fd2622000c12d813f0881006e00d800900260d140808253160e0034375806f0e0605d4320842504b610f2037c013160e094c00d800d068a040442d800d00360024125801304a62c1c1a28587015e01bc39790f10b7e241c0c180bf00060ab41ac8fa10d6102fe9668636815f004c006801b04a62c1c1a2810102e901be0cc82708037004c375801b00120d140938115048206d200dc013001a1bac00d80090496094c1a28127022a0904176864100de1184155406f820201bc37e89e504b60fac09f871f061e194a037c8d5033206c202cc0d912d1006e58380138dd6004c1a2824b0482094c128813d0012006c381819500b22ef42f2907f02a6002400d87030dd60904129805909e21d9c2be8a7680b3004c00482510dd6090400d81950e060d14080824b1fee00340138275036e465c1ca82270ca2409439089e50751006e02c806f0026092c00d8bbd04a20d1442380090202094c0068fc510b501be009824b00362ef4128834500b2211c250800d0036004c02c8009105a319c12980db0496077c5de8251068a211c0db82b70346040412086eb1046214c42887b70eee1e4c038855910ae0e3c562806f0416067c1aa907f088901be0e2833713e10166009824b00362ef40db82b700120d147a1820d04be02fc2be824b0012094c12083450ce24f7c39886fd0aa2016200dc01300120c941288241068a1bac00d865d029201bc08880550d0209e43ce85a306221c843e4406f8012006c890825300de003412581d4803700240098251048204f4375801b015e1bf447982750bc206dc3ae83b713ca03ae3908764815f006c0378253001a3094629809597962ffc62d8c630c72310200dc06f00260944120813d04a6092c1a2800d0af620b40ea82e50222178423083110aee16641668513071e1c7c324801b051501be0098251048204f41a286eb0afa0464048806f064e0252037c57d00260944120813d012211842bb8f43068a0464188949d134a0034125806f03be00240808ff7059a0e3c0758003054e097c1138167070e02bc10781930f821e6a104ccc9078e32f2057c1df13e22f1c0578ac080df046424b82ed11e60022009c00d0012092c226806111aa004c38184bf068a0a3c080806f0afa094c1548277054e1ed477e823b036101be004806100260d1414786eb097e1c0c1b091d304d2094c037804704ee09fc15d90f921361df4919911d0a22110a030c0090dfa27947a88fc10e4215441549395068a0d7c1ae80f705f1004e125844d001a23541a28101002615f42bd825301b6214c3f582090461004e1a286eb00c2004c120825304a20a5a009c00d049601841a2810111aa113436b8605089209a412982c108e6004c25081b085830d1436b806104d20074014800d04964fc411ec1011e8608f2009c0db11aa113442980130fd60822134c60508c6319406181390ae501861a28101001a2354004824b089a1bac129806f04d2090412881b1064e04f403086050d564f6c22f80a506b909a61258253068a01bc006810111aa113437586d70c0a118422f80470482094403081b1064e15a49ed855f044e059413480a5159908162b982050ec909c606d88d504e10a5e09e82cb028901be25c806e8027312c62380131af90a3e162800884ef25c4004427190a2203414b8c528363) (q (ReplayFast.packedGroup 6 0x3d0c03d40d7844a068203dc27500f5028e2a987010dd209840388283230250b49ac83051e16136a03dc553220a002c0038101023e22549cb88b50b9a44a436788110d8a1e941a18278800f001c0a980a3000e09141a280450dd6044425780d700de01ea081c009043901be2c2855907ea06a403740cf8cde0904171828880f701ec0058007068a091406b84af0222040c05180450dd6156406781a98e021dbc39e407b800e0d14088804505da12bc05186eb0ab2034c0598663000e0d14088804505da12bc0e180a30ab20914004807b0ebe10f203dc559055a01ea081c0a3000e09141a2804503e5034e380873c8147001c0a980a30cde198c06940a3800e040c17384af014615fc22a847e8207001c1a281111ea609140228707095e035c05180b10afe04f440c84550e620c9495b857081af044402286eb06760422051c0a301a7002c00380091ea60d1409281f7052e21ba02ac13d0622118402a838709d642f430240a3800e00241a281250222011417684af0dd62a740088f530016118405182a3272d001e40f81e3000e031e380828326b246043d3403790de2b82003c03701ae078c01b80070117156403880bf25bd001e00381e280df1b448144007811619bc01b85590d964ecc78d927507ea001c0da800b05c601bc0ea81d68117093411f803703a201b62c1808a806f1c1c01b885c80674b0c019871c806f040c0be81e30206002c2f380d3035200dc06383290e06152c28b87c72586502466a87cb125e492c39086b121ae01b407a92e30c9607ec81340c78016040c2f380d3035211940a885170f8e4b0c15d87b50d2a094a01bc1a90cde040c06981510e06148c28b87c725860aec3ef87cb04f6085c126924b21f200dc10380c70a120bac13b940f0d62242c32692d884ef179c08180d325861f2c381852303520aec13d87c7049a00dc0a890f90fbe002c232905904a70a44167824d24960a9c3f690f91f2a43842788cbf19a2336417a848d04a5085e2c890e28353179c08180d3001609dc10b870b107620240d442778a464b0c3e5804721b1034e11f857d01a5040e0f18103029a02ac0da800b0e1620ec13b82bd2552440215ec83b10120dd41604103829a02ac0da800b0e16210408182bd011206ec929840c857b002c15e414d847e0532067c1670e8e033a14bc37911f1059e1bc8166843b1bc41bc8a4c80c714f403142178dde0a5a0e6c375193105f6961871d023600ce0e68217043a05443da87030066031c28283bf02f90b0657a92a924010af694380ab0e1620ec404883d072606ec13fc3f11e6106a689481a9272d0746004800b251e09fc1ba81d085771c0c00492c326b2492a081c1b50156040c9cb40ab86ea0af2045c4970115001e2a6800907fe3d6c055800724ea1e2a0d6c019035a043c5db42b9873a4d2a046c66108b216642cd8f1b011a031c48186d905da06b49d642ad8572194a0b7c2ad0db205ba12fc58122260c420f5c1eb04be0e949cb41c3884e070a15bd22122860b0c01540938236024a156c459245d05be2c6845905fa49b40d7816f06d907de0fb8bc4852f0a5c5e042ab85860e3a044c459014642f436c808885470e8c1cb89c6852f30dc21b8bf2851f0e8c4eb412b86f604aa145c27b1ead09fe1ba8aec84f30d3c2958b0284ef0dd4005825e83a32bec41b81d084eb1ba425c8881029909c62ed913a84df09bc97c423b810208ea137c70700120132134c80b2251092e2e680270216092a0e8c3f303a1097e5868afb086e2bb212dc50b15f60fcc57642538d3e1e7a128ccd70391092e361826e848317843dc42158976085201ac0350075015e408805684770e9c3bc42318746234a0f3c52903cd083e36f846c841b1c641e5408981120e0c1a54201863614e20fbcc3b086e2fe20f5cab3154210dc55541e986ea2b6a0edc59908be1d120ebd28f037507561ba883683a31b740c0883b0e161aec5c641818fca06020ddc1c90e2e2b820dac6f10dde10a2008c379002106c6502852710e105d658f8a81078a2b8a0b0c8410e7620ec3e98174826b06840ce81f702c1010e22c82fd026a010a0c0c567104505d623782c9089219cc86f4167801229042938a4c82a7002497d413f8af615ca096c8e12866238a095c37911cd0426004932481c70c7c0dd40dd827a0e1206dc62d13e102ee05d8627178e020456040bb977e020455d40af92f228c404089fe81430024a0d409182220484015408f87461b3a037d3b300dd021e3f0919280f711147ee85c680df209c32b406d9e424212035cb8b170614945c3406583b62eda031d09f03ae4412030c6dd106500fe00492568027004c5d7402787e6460a00fc01f11c500961228090803b007483d40238cbe1cd2010cc1d187214945fb401b8492006a00fc52711c1006e3a78934802714945d5400d8c4e27a2004c00d011e0022007c3150c290036006800f0df63d340068549001f0034375834500121bf40078f490c82045478b907f0035003e006802100121bf4128824104960d1400986eb001e007c5de80f50afe008c09e84550ece021c2b8401f801a002437e912104a2092c00986eb0cc2007c172802524423c5c09a806523b211ea00fc01f068a0944009806d2729007e004801f068900860068013004200241a28127048219044f2871f007d007e00686fd0026) (ReplayFast.packedGroup 6 0x25200ec55b000e179c0838bff0ab2016c00e83f1164a316c02b87cd0259016e5ff8c5b251a04b40808b250342042c10f89f480af087c4e98093011a4b7a019c5e700da004c010855b0012001c36f88d50b3e12845ff927507e2309425a884f1e4a1f9c02b84d5011600ca02bcb210c3e2c62019c4b502160d044f8820f13d1008600480c724ea028c80d401380da002400380132242008453f928b0226093406380330236173402b83f107e6019c8cd4057917a015a010c01300da00242f3807127fe00840a8828b04da4b0c38e854b007a1d2410b8239125e099c23590f903f60efc08686b101121a5a010c013224201b40038021018e2ffc620805b07e20fcc5e58067a8121c8481493b303a500860099121000e3104003806d0026448404a802100b601c489083f107e6019c33382b903a64ecc23c847b0e4249fc356832d11d2209a033c0071795016e36f8c250a4a0532010c00700da004c890809500e21b7c141942d00ce319c428880d00420fc40e9842b0f3a053c4e840218dbe4554010814c8027001c00980091f8a012e1cf8b2480273f14003801300960fc402d812301c23cc463340e18dbe213c405927d18b5034625a87a30309016e7e2804b07e24674380828326b2012c1f8801300da01c4063942d23020c14785923f06664364291809500b6001c0048c2500eb2c9403586c5086a27d2035c4b50eea27d202dc47b1122485c39193e50ade1a0a025cfc500da0024003804b14fe4a2c03580c70236038440787eb02fa015e089839f01a24284580404b800e310403680130246001c02580570dbe016c9618101032e1b0436192a10bd9016e0038c5b01c201d440786c30fd6133c2928c2480af2fc430f80e1102220243ca882f041a1f6c5c18bf701122aa430f831d00b60b5463f8bf7056219cc330943c809701c4063942d060a3c2c3f18bff00121b7c02b87a5029a148c06881a10202012c1a187eb0d8a214a0a6c2fb0d821b0c45385ec825b173436f85e92306203c3618fe88247001c631401380da3f14009800701ad02560038bfe8027001c7e28095018e0024009806b0236187c0708809105e0e7c1e68b0b0d4e2baa08dc39f1631044e1cf8af880d70e7c59040139f8a01b404a80c70012179c08980132586152c0864013800e2ffc36f811b0c3e038403a87db101e1c6436187eb099e0344009802100d6092c08fc2bf24d627d208dc00718b5044e0038fc518c5043603890d91266011a068cb0b25222be204ac06d01a2001c0048fc5012a0a2c961803d0219043e2928bfe812b025461240d18bce001c00487d7230229fca2490d90a46034406bcbcb07e62ffa068c0d119961ecc62040d18dbe0bec5ff406d81ae01b42a7807121860344087822327fe21fc365410f829e086a036c0d7021e044c091823f00d9044e9b284bd09761e9a087c0d7235a048c038806d04f60abc06b91ad0246044c08d807104ea153c08788c52101043e00380d7235a09d42ad8101001229fc08f8c67021d047e06b91ad024601b4155800701ae09d48d6855b0202002453f88d5021d035e0a680d682370a2c3ab84250055035e06b855300e20ffc22340d7937a001c319800901ae0436080810c821f1b7c42787a110a2203400488d107e217b436485cd06862c62086c9f518822c945628bcb042208ea06bc0710aa64b0c0d0819d0fbe1d2433c942d01ad004614189d0800f001c0a9801082070dec1bc812c806f274407993108023207c003c011000e179c01b80cd9eae026600484b0806f078c008859f0132179c0038011006e225400592c302020dd457d80cd0a622c32066c0cd115102660be8010807b054438192c30a96043c08d802b0772109428e40379e861c0c2d34011806e00440b38007006e00247a9837911de002c9cb4011806e15040084037813200dc1bc800b000e06c401e9396803b15642c282b3087e1c7c3fb93b30d2216fc23d801d08e102661ba809900e200dc0088103094220dc00385590b0a0dd40da800b039a20ec404810d163e46f41f882b30fee075a086c5590b0a198415983f10bd2172c22c8043055a4e2a081c00b006e02ac04c81b5000e040c24e81ba8207004401b800b06ea02ac0e6883b15f609fc8804099800e00dc008800b0bce0264051c071285a0c14380828326b2156493a88070d9608649d1842b065e08d4179869281331b7c05581cd107620242f586c1257900de0088007020600dc2a9827d07fe223201bc00702062254008800b0e0e00dc43886f10aa61fd41ff84470e72063c128852b07321a4438f8f12806f001c08188950022162400585e70aa61fd41ff8071042a048c051810d013200dc3308482821b02e442f4103940e004203dc68922850046003800b00f6004408f8f53020604340b381a8821b059c08641a98dd6434c9cb8149076504362f3810d272d047e005807b000e07540e6883b06ea2bec12d87d514e90046003800b023e00247a9810300221c2c9cb833d1075047e00380ab001607aa03dcf4300f6179c003811f0b06153c0ec806d046a08dc1308071112a1ba400591ad020212e446881a907e20e541c785ef0346415c407830b033e1ddc139820b03b621bc0e289ee8353002c03d8007023e22548d6810111a20fc42f788110f4a3c9438c86c506862b8a08fc583043e047c0ee852e80f7)))) (q (q (ReplayFast.packedGroup 6 0x3bc002807b0d0a319c36f8a6f05420ddc03e40ef800a179c17080070096028c070870112964c4203dc07b13fd03b605185e7016203342f380050da6012c00380a301623d4c0ef80630dbe21bc0768095068a15a408082351e5a4aec0d1816e812b012c003809518c103b602580a301623d4c00380051e86179c36981df068a15a40808235158a29bc08986c118ce27d411782f31795035e36785cd06ee2572063c60714c502f636786c70b9a0432058c04b000a001c537837712d101ee1bb88fa80c7028c02586eb000a001c2f3873100f602c40318b07068a011406d80c701da1bac1a28115008a1c0c05e84c105de2c1c886868d005e3c0478b80d71d7d031e2f3901904c608dc0638bdd1889031e381835f0662038c06340db94d60ddc4b240c78a0e1d8474840b182a2033425784c106020422031c07b0096028c3758005000e179c0588c4501b610b40638345008a09141dc80630d3a04c41548ca12332163c29183a318ce1b7c429880312d23d6462040c7800a012c2f380b1188a01ec21680a3068a0b840229019116d02c603d87030096028c00380b1048a018c06389688163012c00280070662038c0ad40ad8e020d4414a407b80f6012c002800701dd01ee051804b000a001c2f3807b1ea62c1c1a281150abe059402280ad017a091406e8106815b038c1988e9080f7028c03d834504ae091405680b1023f044406e40b1815a028c03d8257068a012c3758007044e00dc05885a9004a211c2af816521c238ec1e8923b023d02c63808257068a1bac03985a9004a0634063886f0bb62582056c0a300f6095c1a2804b0e62001400380ad022212bc09287af18c6048c28f82dd05d212dc01792370162035a091c1011982044c039811b05da20e208dc68d023502b602580a304ae0d1439880070246051c0ad82dd05d20e54056857d108d048e00280a3048a0d1400986d5000e012c039886f0246198c0a3815b0a3e0b7432a415b844e0bdc70a4147800a012c00387ae824725841bb8a6680f7012c05186eb000a001c36f85e703be038c17081230e02051c0938101008a049404c92310ede0d6c4e8886f040601ec1ca887b0346056c0b7cc670501056e0ef8d5f105e196c33986a518c501ee43788d5077a3c94630807b01ad051e38080050bce0b849889019008a049e1a280a28247001419880070096038c0ef8cc10d9e173462d40378e0200da08fc6eb0b520a1445c855f02ca3a4208dc02f1d31044e36f86cf109e1b1c2e687e717e20624268410d8a66180c5f84107960e05942af808d0daa10843318461055a097a082d3f10341036e06d897881c329bc3118c5a8147012c002885c812b1c0495d8efd271d01f646b871b0a721e5449482db00fa09f2025c6fd0aae012a046c08d068a091400940939162061c7a6408f8a4a2902025cfc5020a325404986fd009627340028345048a1c4c009911f020a0254047862d1925023e37e8257068a1b94068818d0b963d342918713020203842f5880f0fd6449c0a3808f1199025637e80930096095c1a289cd0dca001412287130026028c068818d0b96447c0828095253218b414786ce820b1bf4002809300960d141228101139a3d3438985230026028c08280d18dfa1c4c1a286e501a104160028a4101fe293447c818481c31bf438983450dca031c068c3d9017a1b6c44483e1084e13da063c22705520d7c001819281471bf412282570dca176c0a2409586ee24da049c005004f009c1b883771211012e7e286fd000a179c4e6804b0e26015c48c408d85c2019e9888f5d050e0d74060815a80af0d14093811520324c42025c0050bce0982013ca1311d90086010837706e22402010c8e506e6282200ec4190027004c9838ca72621004e1ae835b02e607ba002c0070012019c00291210095001600e882d00ce004c004800500ae1052002c067000a004c004809300420a0c4f289d10f761c84101808d251d00860048b1f0042004c94780270c3e19d41e686a5105e207458482b124d5023638981ef0f890086004912a800b023403380130012198c04a90bd21c20afc1da8021000a028c94740218dca0a0c78c80210bb651a499c40a38bc206ac3d34095801244ac0334093873e019a046c06700122ba2036c4590afe43742ba86d70db24c841a3835c80cf0074389801d105a007489080670026002403689e50e42022c1b986df250a214458f8057004e187c929408b8506004499082050dfa1b9436c888880db007403380131ea227942a88721129e148c00980090dbe258c38b85cf10a61fac0368011011325144af890912761bd4068406d928a24ec89381010f8a0412033c01d0e2600744168067003a4484009800900423d44291806d004e015c30f803301120dcc58186391e622bb2044c6df07e210ec8c1812d02f231ca036c02712ce187c2e684c90dbe24244a789450dea18e4068892b0e32248c798816f07e204140964067803a004c0048f510aa229f202dc37315f5015e1b98b2280670dcc586402792be0dcc58d40218dfa1b9414185db1111007600980092329004e0038009003a004c2ad804a803b004c2ad806d0bce00842cf84a1020e015c004806d002600cc03885e70042167c250801d0ab6001c013927507e21f6c0448c60804f316c36f8b251796009c125811f18cd015e03680130ab6) (q (ReplayFast.packedGroup 6 0x2c92000c007002a498c014802100be309419580710ab200445ff84b5158a27d45e5810b0102000422383f128863d0410580968053001c93191948043005403b8006802b0014003882d18a5004e5fd8ba104022752007c54b09e5001e003800f10b9004639c809f0209003e009801100421b9c00781e9051605442a5825504ca109408b92e30be24362007c0110042004c0f48015004a002c0558845001e06ec007870b10761b7439f83f103022f8a009c007004200ec3328243009200a4009803c8093008401d86650022002c0038049053a06f43a38b0315d246542958015039a22a441d84b50fca133c1f8873f037500ee0108011001600ec1ba929d15d22c8c012812f063a22d49428b1f0cea018201dc0210022002c36e8025009222d45818b230a5600ec0e6404986ea004201dc83b103a00ec94281751046274c44a403b90761f9439f83f108021014850816117450096373870123020a0c2e9802480430044002925c8023001c62080110042001c01d86650052004c121803d853a242c0aa90f9232a1c7401e80de807700440038005162a4afc14581510a96099a008c007164a008437180070076199414e8a7f232a00540a580110092319c6128bff248a14943664049a32a1cfc200805518490086010800700661b9c381804b00e20a2c0a8854b2586095413283b9084a1a0c09492e28043001c0108b24804b00441ad811701f6415a010c03b009601240038c2500761b8c0258015000e29fc02d8c67004a274c087802080b700ec0258015000e1cfc1fc8401022e01565ff852500ea16040d6404b800e4652024c70123020a0c9ac8116804b00bc63092ed004a316a01dc0070067001462940138cca090c37385d5002500a6141875326ba045a012c5d1078500860358bfe803332e465b400f8de21bbc60140079f8a1bf4372800500321dfc38987110e3e001c2e9800f236d001e00280190efe1c4c37e8711004a12743908f4d0a4600ec8908021000e1b94024806680331c4c89080070086273437e8f4d0a462794390871f00661b9414e8019009600a4024c9d3173201241058c070db6172c02a82131211015637183730111012602a8afb1212012485d40558dc601248d3404b8dca17543ec86db25b203f4032401980321b94078849d035617543ec92d9176d01262c791128087001484a40338dfa1c4438f91b70ba61b940e34007800e00a6019894e800f001c01340258dfa1b942ea873f001f42bc0a18888800f1c4c00786fd000e279424783b70e421c7c14e84c7036e1d92007c713001d004e2fa80490329003e00388951ea2148c4f2871f04861c8437e86e5139a0a7400c800f173217540a2400f91b2003c370805b11fd003e00c91a70b1e131c0a28573264206cc9a193412655001e002800f000e1c4c002877f13ca1c84045400f960a0dcc4a34007912a1c4c0028085044e27340998865192e00144328133000e3d442918d6d001e34d48d3858f18a201b434d868d1add003e00388231a6a1ffc62894350c1224945d2838b15cd001e37086e315e5001605185e7002602c4002826b0211001605180b1000e00141a28111024212bc01480dc800b001c0588013014600142f382e10da61c043758345013215a434189d1030e053c0c182370e020d6c012800f077d0096796856b0b81001e0518013008602cc02580070146001400980b1008600946338345024a044412b84af1ea61bac2f38c45005e01bc02a8063039e0e8c86489f0804b0d1409284af1ea6033c01288d500e602cc02ac5e7188a0252021c0a301623d4c009804b0dd6001400385e70da6049c0908125012208dc02185e700aa0ad42f384130af6156439780ad20f616fa056c5590879010e0a481df0bce31140718331198202542c286610085025679286cf0b9a48e2027c8eb009e25e202acc4500a901a61bb893880c70334063405581c60cc408d404f9496079c51f401381461bac027834504ae091400983b9016212bc89e81088027028c027824504ae0d14009811f0026028c027824504ae0d1402586eb000a001c01b8003015a157c0b28a6f00aa0a941508cfd05ce337403181f107b2034a031c2270552211c67980d919de06fc46b40558096001c051804f068a091400980ad0abe059412b8055022a037202ac227055205ac0e08e3a8027012c002800701c2028c02783450202012c00380131ea612bc0928055004a318443783a313e900962f088388027028c0278245068a04040258005000e004c36b802514de018c7aa88d5017a0ddc0344063800e001402580a3068a040453781650abe095c423806321c20e5491d917f0d7d018e003804b00ab23540398112804b0014051804f048a0d1412b80630cd2012c0038b070232009402a8095019a0ddc1d188d6819b0e8c4bc405598ce15f402a409581ae29ba03ec3771251013e05185e7009e0334051804f1ea603b4031804b0dd6001400385e700fa1c0417086d3012a0d1434180990ad2048493c832f1e5a29bc0f28565090a33da04ac04b000e077c00286df11aa0254562871b173a1e541cd82a114dd01f6025800701da0014070404f81da018c051804b000a001c2f386d301de1c0c03e834503e208dc11a823306b60d7c0ab80e1009e4aec4e983be80fb018c0768007000a012c05185e701c22464025800703be) (ReplayFast.packedGroup 6 0x39a4002800c8043006c0158a2b002a007c68080031c3a05ec006811d022a008446e8acd005a069200fc01b005628ac00a80031fba1d6470e81a5003e237408e800d802a000c00d802b145639340128d011fba1d640148e1d034a37044b788dd0422044450d8031037200340598fbc806337dc8c5900b05be396a012c0150006006c0158a2b1c9a0094734802f1599009600d802b1456040400a8003062e00941058f77211e06946e08df70a7625bc7c083d31e4e1edc3a187730196072a012c05d002a006c0158a2b1f1a00c4012870725b601e40cf909b231500c66a4800d066204e4167918b01050096015801b1456005419f80031f1a352406587430f5200940d2837e804b28ac00a8d492136462c012808311460b3c7de905e805f03541788f77211e37047b48df6805300540144005823a00847f18331000a0ba4957402da0760574451800c80570054001802b1fba00b4726829b1d6500b600183c91c060a6c71d402b800600ac14d82991a0900ae67c82a51ca9009600a80792602462a00dc015071e0d141c8804501ea009420582dd27ee006c1984025802a000c0128e691c860d24513801500060d1423e80299fba2b32012c0150722068c1a281010006009414983c704122b341e883cd198e3ddc99981a518ae25ba012c01500060f1c726401580064aac1dd800b002a1afc150829b1c85005e5ba8b6d0cea2dc200ac78d07760d1400b81111ea63d0c080804525f225ec47c8a4114de1b840158a6d002a078415887d714ca00940148a68802b1b841dd80c1061a0c5464181a3002a03fc0c28231149a151452b40158dc24dec176914314be0054519402ba5f23f8c53740298152028200bd2ab07761e340058345008a000c7be800f207a036423e88ec801707b4005400380063c6492b400380064eec9c29257062600a49fc801714dd00a600193bb1ec20e3c5158f5f1cd2495c9c280b71cb600a41698d49008202744cb90188053014c4ff40039ebe00a40018cfd05423412014c29f054a3d7c7484027895604da012c5d10059008e0a080f8803f007c0b1802180021a8a00fc20b02c600040bf817700423df401c80c9003e35d2010c16d0002058c05a80e70042007c0d3402182c600040b6817f02ee370481d8d74803f152400ec15f02ba02d4838401587e60532009c00104dd00460fe8db709da36c2006c0c10019003e0fa9330801b02d419a400b83c20c1c1c740058456030400240078dbe1b8451c400581d20cd2000c0070016000400285d30be5001600580010dd6001c88680051eae12bc04c40078002003400583450012011412480070be50036005800102120016005800100120014389802080170044014800d00161c0400086eb0492024483f800f23d500460148001001a002c01b800f8e02174c375828501c900360008009004e00343eb800a801b0004006800b0e02002402b800501a20082006c00500020024010800b0e021bac0148101001e3ab493193950552297c3888f4d01ee03d41ae87210a4609c400683b70ec9003645684170019003e0058001006e0a1437585a9117100361bb80108017003c0008009001a3d4c583800b06f20dec00f400b9ea600241a2811500ce002c3768101160e1c2c41d87e50205003e000800d1ea60d1408a8045001e006c0008009001a3d4c1a2811500ce1bf400782590492011458380db002608b40118043005e038c198868d1986319c03d822101b5004e0008009001a3d4c1a2811500ce1bf400782590492038c1988101160e004c2d5873f0d1a00bc00a80091ea60d1408a80670dfa05a4537829b1c8d0056633819914de30940c280688027038c19880130cbe046a009c5ab18e100360008025005209740068013003604440a94013800200343a3800b004a0964009801d0cbe059c0048014803b009400082490052096412e800d0026054c08885ab0e9e02443a3800b02ce00240158014802700040068013005100561bc803c802704940a9400d8002009412e8029003a0034332801b0232044407b80f301ea00243758a550abe00cc0538f9301d50036000802504b200ec7fb801d00120cc407180130cbe1a340178c670236330c6a28015015e02ec00640138002009412c801d007600a4009803104ba092408887348057070c03f4013849209747fb823d0012038c19881df02020fc41fc85ab012203dc07a807b01b6004c116802b1982010e3138a6e8057013c034807d06ee1b84015401380121bac0218a11027e16dc65e8cbb009e1074009404394de157c0348cbd083900f647780ff039100ee01284010cd600a4000824900761aa4048403b880219ac018c009006217d2019c22700b100ae46b83190a71007601280010052002437e80351f8a0072014c3450001009600080250012009e0028a5f06f200ca012c001001e1bf400480930689003e0048005001e00860958a5d06ee2552007c0090dfa0232000c0010136000401340078dce1b642eb87030ada00aa000c001049e001c0028fc515bd001e000824f008500060148001001e001c000859f0051000600081e30052001c0108025048609542ac80710af604f436580bf0c6e126c2b84021800a4974000c001000e00842ad885c8043498c46d4015958227c429c8bc68023061449f40018002001c931859f23290006000800724c6))) (q (ReplayFast.packedGroup 5 0xeec1a28111000a0024536800b018207fc0fc82d91e5a0ac401184f90042096452f8007003a173c1e18087079e1e6a00ec00514d1005600980150aba00740128009068a1d6482f80c30c6d007600987d7002b00940028015001223b49d5801c804b004c0048005006623b401287d7007d00960098009000a00cc4768015004a00d4017820b0012001401988ed007600f2017c02f068900d62ae8dc0805f00bc01280151b2a0024002803311da3d0c0c88003011e2932017c009000a00ec52b4025804a0024002803311da00ec1058035005e00f6291819b023a00dc52b402f805e004a01bc009042225ea01ac005144d00960048005144e004c012802f8012001401988ed0aba0692012c0250012001401988ed1e86005401d802f02b2002401d8005006623b47a1802f0e924b546d284ef149900be50c8a1b0a4a285a012c009000a00cc7a988ec804702842d5873e8037004c21983e7276600dc2b840158002002401a801307560e441a280f5002a15742a881af0e4900560098345008a0eac1c78235072203d400a85ab0e9e2bdc787401580260eac1c7800927760e442b191330036008c00280148037004c1d583910ac644cc78c838f00123f8c9dd803b005e0694002802514be187c004801b186e14b429288ed1e8628ea010c0090042299200ec03d003a1f740c5403d8276456c064403b905a004a01cc0091401009e1a280090eb2220c7bb9133004d00360068012805f00bc50f8b6b0c5a2d7a017c02f0c4e188c5b1402f94da187c50e40038012000a014c033005d002e004800a804b0024536401f9ea200a2009c0250026002400f4035800a28aa017c02f1211009e2448390803f0014537401b803e002400d8afe803f0014523401b80020d8c5a64017848e0292005c3bb2556002a002c367000a0de400f4005800a005c000855d1fc62dd200bc0270002006c59b891d0aba00d400b8b66806b100455f86d51e99005e00b8001003624743eb8b6d0c4e40bc1348830802f000401c8699003624743eb8027166e19cc00b922105fa178c2b44027800a000401c80271e861f5c01a803b007a04047a3403d80022d1c5b68b6707e604b201dc03900020e8c7a489ba806b18b43138b5e804f00e401a80050aba3c3c7a6825d0e3e1b541a28f530bea04441fc802680730dc40008ad8806f1c84787403386d2006a018c4a9145900be1b18004805b1574513836911d900ae000878c8053158c33e402580020132010c28d14d9007e0008b76800b001400dc00106e60ddc56c80158012289a006c53f0ac50016000891c8007006c00a8003005628ac726801f1a0200847bb802f02e2) (q (ReplayFast.packedGroup 3 0x340034009802618d438980130aba1f5c03886cb088e18dc9d983dd018a02e4061868f003e0ccc12780512042011c09a400780e21cdc31b80b90186007a001c0030051001601580038002004c389800300260014004802c800700541dd8345255600140048027000623b4007915901b1000e0098005001200547f18a6d00760eec1a28003004e01140058017048e4aac7a187d71e92044482480070452006c008801909560fe464f4019948a28e42928a4e8023002400280210046007424382ed056e23bc01c831d002200640188a428047002447c886e804300243cd861f006e2942003c013002a091c3eb90491e86) (ReplayFast.packedGroup 0 0x50006000400480010006001400988850aaa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36103 : (runProg 6 (evenMask 217) (s36103,get4 s36103 0) p36103).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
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
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h46 h54 h63 h64 h69 h82 h89 h94 h96 h100 h104 h109 h116 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s36103 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3760,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z746 71),(R (R Z5072 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1750 100),Z5796,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2632,Z7414,Z2632,Z2632⟩⟩,⟨⟨Z267,Z4182,Z267,Z267⟩,⟨Z950,(R (R Z5207 u63 63) u127 127),Z950,Z950⟩,⟨Z1975,Z6043,Z1975,Z1975⟩,⟨Z2854,(R Z7718 u104 104),Z2854,Z2854⟩⟩,⟨⟨Z440,Z4792,Z440,Z440⟩,⟨(R u7 Z1149 7),Z5388,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2222,Z6852,Z2222,Z2222⟩,(R u121 Z3059 121)⟩,⟨⟨(R u28 Z566 28),Z4923,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1447,Z5547,Z1447,Z1447⟩,⟨(R u126 (R u109 Z2384 109) 126),Z7167,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3806,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z799,Z5098,Z799,Z799⟩,⟨Z1791,Z5814,Z1791,Z1791⟩,⟨Z2668,(R Z7459 u116 116),Z2668,Z2668⟩⟩,⟨⟨(R Z298 u69 69),Z4407,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u28 Z988 28),(R (R Z5267 u63 63) u127 127),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u71 Z2021 71),Z6158,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2897,(R Z7780 u116 116),Z2897,Z2897⟩⟩,⟨⟨Z480,Z4824,Z480,Z480⟩,⟨Z1205,Z5415,Z1205,Z1205⟩,⟨Z2241,(R Z6899 u116 116),Z2241,Z2241⟩,(R u126 Z3202 126)⟩,⟨⟨(R Z598 u92 92),Z4946,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u62 (R u32 Z1515 32) 62),Z5715,(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨(R u109 Z2440 109),Z7221,(R u109 Z2440 109),(R u109 Z2440 109)⟩,Z3566⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3862,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 Z892 82),(R (R Z5156 u63 63) u127 127),(R u82 Z892 82),(R u82 Z892 82)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R Z5852 u63 63) u127 127),(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R Z2741 u54 54),(R Z7488 u116 116),(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4718 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1064,Z5310,Z1064,Z1064⟩,⟨(R u121 Z2123 121),(R Z6527 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2942 57),(R Z7818 u104 104),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z514,Z4871,Z514,Z514⟩,⟨(R u28 Z1291 28),Z5469,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2272,(R Z6987 u104 104),Z2272,Z2272⟩,Z3353⟩,⟨⟨Z657,Z4973,Z657,Z657⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z5746 u63 63) u127 127),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R Z2502 u104 104),Z7261,(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3644⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3986,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u82 Z912 82),Z5184,(R u82 Z912 82),(R u82 Z912 82)⟩,⟨(R u109 Z1914 109),(R (R Z5871 u63 63) u127 127),(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R u126 Z2806 126),(R Z7671 u116 116),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4758,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1106,Z5336,Z1106,Z1106⟩,⟨Z2183,Z6733,Z2183,Z2183⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7851 u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z545,Z4899,Z545,Z545⟩,⟨(R Z1393 u89 89),Z5495,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R u109 Z2323 109),Z7064,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3425⟩,⟨⟨(R u7 Z707 7),(R (R Z5041 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1694 65),Z5772,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2550 121),(R Z7292 u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3776,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z754,Z5081,Z754,Z754⟩,⟨(R u100 Z1754 100),Z5800,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2655,Z7435,Z2655,Z2655⟩⟩,⟨⟨Z286,Z4278,Z286,Z286⟩,⟨Z964,Z5220,Z964,Z964⟩,⟨(R u7 Z1984 7),Z6067,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2863,(R Z7723 u104 104),Z2863,Z2863⟩⟩,⟨⟨Z456,(R (R Z4798 u63 63) u127 127),Z456,Z456⟩,⟨(R u71 Z1165 71),Z5399,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2226,Z6885,Z2226,Z2226⟩,(R u28 Z3091 28)⟩,⟨⟨Z577,Z4931,Z577,Z577⟩,⟨Z1469,(R (R Z5558 u63 63) u127 127),Z1469,Z1469⟩,⟨(R u126 Z2391 126),Z7179,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3823,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z808 u96 96),Z5111,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u100 Z1796 100),Z5839,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2675,(R Z7469 u104 104),Z2675,Z2675⟩⟩,⟨⟨(R u7 Z308 7),Z4575,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u82 Z999 82),Z5275,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2044,Z6313,Z2044,Z2044⟩,⟨Z2908,Z7786,Z2908,Z2908⟩⟩,⟨⟨Z484,Z4857,Z484,Z484⟩,⟨Z1221,Z5429,Z1221,Z1221⟩,⟨Z2246,Z6911,Z2246,Z2246⟩,(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩,⟨⟨(R u109 Z629 109),(R (R Z4951 u63 63) u127 127),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u62 Z1520 62),Z5722,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2461,(R Z7233 u104 104),Z2461,Z2461⟩,Z3585⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3873,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z899 82),Z5162,(R u82 Z899 82),(R u82 Z899 82)⟩,⟨Z1871,(R (R Z5856 u63 63) u127 127),Z1871,Z1871⟩,⟨Z2749,Z7598,Z2749,Z2749⟩⟩,⟨⟨Z334,Z4736,Z334,Z334⟩,⟨(R Z1073 u69 69),Z5317,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z2136,Z6587,Z2136,Z2136⟩,⟨(R u57 Z2946 57),(R (R Z7825 u104 104) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z519,Z4884,Z519,Z519⟩,⟨(R u28 Z1346 28),Z5474,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u100 Z2276 100),Z7005,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3372⟩,⟨⟨(R Z677 u46 46),Z5006,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u32 (R u28 Z1612 28) 32),(R (R Z5751 u63 63) u127 127),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨(R Z2506 u104 104),Z7266,(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3651⟩⟩,⟨⟨⟨(R u100 Z183 100),(R (R Z4046 u63 63) u127 127),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u82 Z916 82),(R (R Z5189 u63 63) u127 127),(R u82 Z916 82),(R u82 Z916 82)⟩,⟨Z1928,Z5962,Z1928,Z1928⟩,⟨(R u126 Z2813 126),Z7701,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4765,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u82 Z1115 82),Z5369,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z2188,Z6757,Z2188,Z2188⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z550,(R (R Z4903 u63 63) u127 127),Z550,Z550⟩,⟨(R u32 (R u28 Z1400 28) 32),Z5499,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨(R u109 Z2332 109),Z7078,(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3443⟩,⟨⟨(R u7 Z716 7),Z5049,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1701 65),Z5777,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2581 u54 54),Z7301,(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3783,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u32 Z774 32),Z5086,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1758,Z5805,Z1758,Z1758⟩,⟨Z2659,(R Z7439 u104 104),Z2659,Z2659⟩⟩,⟨⟨Z290,Z4299,Z290,Z290⟩,⟨Z970,Z5229,Z970,Z970⟩,⟨(R u7 Z1992 7),(R Z6095 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2874,(R Z7728 u116 116),Z2874,Z2874⟩⟩,⟨⟨Z469,Z4806,Z469,Z469⟩,⟨(R u71 Z1172 71),Z5404,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2233,Z6890,Z2233,Z2233⟩,(R (R Z3119 u92 92) u116 116)⟩,⟨⟨Z585,Z4935,Z585,Z585⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z5575,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,⟨(R Z2423 u45 45),Z7187,(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3530⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3828,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z823 1),Z5146,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1808,Z5843,Z1808,Z1808⟩,⟨Z2684,(R Z7474 u104 104),Z2684,Z2684⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4619 u63 63) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1023,Z5296,Z1023,Z1023⟩,⟨(R Z2056 u36 36),(R Z6343 u116 116),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R (R Z2927 u104 104) u116 116),(R Z7790 u104 104),(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨Z488,Z4862,Z488,Z488⟩,⟨(R Z1230 u96 96),Z5458,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2254,Z6923,Z2254,Z2254⟩,(R (R Z3315 u96 96) u127 127)⟩,⟨⟨Z637,Z4959,Z637,Z637⟩,⟨(R u32 Z1556 32),(R (R Z5737 u63 63) u127 127),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7241,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3610⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3877,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u82 Z904 82),Z5173,(R u82 Z904 82),(R u82 Z904 82)⟩,⟨(R Z1897 u45 45),(R (R Z5861 u63 63) u127 127),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2764,(R Z7603 u116 116),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z338 7),Z4746,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1078,Z5322,Z1078,Z1078⟩,⟨(R Z2159 u46 46),(R (R Z6682 u104 104) u116 116),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2951 121),(R Z7834 u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z529,Z4889,Z529,Z529⟩,⟨Z1384,Z5478,Z1384,Z1384⟩,⟨(R u100 Z2282 100),(R Z7022 u104 104),(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3382⟩,⟨⟨Z683,Z5015,Z683,Z683⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5756,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R u57 Z2518 57),Z7274,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3670⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4082,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z938,Z5193,Z938,Z938⟩,⟨(R (R Z1948 u46 46) u54 54),Z6018,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2821,(R Z7707 u104 104),Z2821,Z2821⟩⟩,⟨⟨(R u1 Z398 1),Z4770,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1135 7),Z5375,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2198,Z6784,Z2198,Z2198⟩,(R u57 Z3021 57)⟩,⟨⟨(R u28 Z554 28),Z4907,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u32 (R u28 Z1405 28) 32),(R (R Z5505 u63 63) u127 127),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R (R u109 Z2342 109) u125 125),(R Z7116 u116 116),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3451⟩,⟨⟨(R u7 Z723 7),Z5054,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1712,Z5781,Z1712,Z1712⟩,⟨(R u82 Z2596 82),Z7306,(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3800,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z788,Z5093,Z788,Z788⟩,⟨(R Z1787 u36 36),(R (R Z5810 u63 63) u127 127),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2663 u116 116),Z7454,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R Z294 u69 69),Z4359,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u28 Z978 28),Z5233,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u7 Z1997 7),Z6118,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2878,(R Z7732 u116 116),Z2878,Z2878⟩⟩,⟨⟨Z476,Z4810,Z476,Z476⟩,⟨(R u32 Z1193 32),Z5410,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2237,Z6895,Z2237,Z2237⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z594,Z4941,Z594,Z594⟩,⟨(R u62 Z1507 62),(R (R Z5583 u63 63) u127 127),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u109 Z2429 109),(R Z7197 u104 104),(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z849 65),Z5151,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1853 100),Z5848,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R Z2692 u36 36),(R Z7482 u104 104),(R Z2692 u36 36),(R Z2692 u36 36)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4690 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1049,(R (R Z5302 u63 63) u127 127),Z1049,Z1049⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z6515 u104 104),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u57 Z2933 57),(R Z7796 u116 116),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z492,Z4866,Z492,Z492⟩,⟨(R u57 Z1239 57),Z5464,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2267 u36 36),Z6937,(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3328⟩,⟨⟨(R Z646 u69 69),Z4964,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R Z1600 u96 96),(R (R Z5742 u63 63) u127 127),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2487,(R Z7246 u116 116),Z2487,Z2487⟩,Z3616⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3951,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u82 Z908 82),Z5178,(R u82 Z908 82),(R u82 Z908 82)⟩,⟨(R u109 Z1905 109),(R (R Z5867 u63 63) u127 127),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2770 u125 125),Z7652,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4750 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1101 u18 18) u54 54),(R (R Z5326 u63 63) u127 127),(R (R Z1101 u18 18) u54 54),(R (R Z1101 u18 18) u54 54)⟩,⟨Z2166,(R Z6710 u116 116),Z2166,Z2166⟩,⟨(R u121 Z2961 121),(R Z7845 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z540,Z4894,Z540,Z540⟩,⟨(R (R Z1388 u89 89) u92 92),Z5490,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨(R u100 Z2286 100),Z7033,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3388⟩,⟨⟨(R Z702 u94 94),Z5027,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u1 Z1666 1),Z5768,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2542 121),(R (R Z7285 u104 104) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4107,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z943,Z5201,Z943,Z943⟩,⟨(R Z1971 u104 104),Z6031,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2849 u63 63),Z7714,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u65 Z424 65),Z4778,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1143 7),Z5380,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2217,Z6814,Z2217,Z2217⟩,(R u121 Z3046 121)⟩,⟨⟨(R u28 Z560 28),Z4919,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5538,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z7156 u116 116),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3458⟩,⟨⟨(R u71 Z739 71),Z5058,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1741 100),(R (R Z5785 u63 63) u127 127),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2619,(R Z7381 u116 116),Z2619,Z2619⟩,Z3755⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3762,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z748 71),Z5073,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1751 100),Z5797,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2633,Z7419,Z2633,Z2633⟩⟩,⟨⟨Z268,(R (R Z4186 u63 63) u127 127),Z268,Z268⟩,⟨Z952,Z5208,Z952,Z952⟩,⟨(R Z1976 u104 104),Z6050,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2855,Z7719,Z2855,Z2855⟩⟩,⟨⟨Z450,Z4793,Z450,Z450⟩,⟨(R u71 Z1158 71),(R (R Z5389 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2223,(R (R Z6876 u104 104) u116 116),Z2223,Z2223⟩,(R u121 Z3060 121)⟩,⟨⟨Z573,Z4926,Z573,Z573⟩,⟨Z1455,Z5549,Z1455,Z1455⟩,⟨(R u126 Z2386 126),(R Z7168 u116 116),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3818,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z802,Z5099,Z802,Z802⟩,⟨(R u100 Z1792 100),(R (R Z5815 u63 63) u127 127),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2670,Z7460,Z2670,Z2670⟩⟩,⟨⟨(R u7 Z304 7),Z4562,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z989,Z5270,Z989,Z989⟩,⟨(R u71 Z2022 71),Z6166,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7782 u104 104),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z481,(R (R Z4825 u63 63) u127 127),Z481,Z481⟩,⟨Z1212,(R (R Z5416 u63 63) u127 127),Z1212,Z1212⟩,⟨Z2242,Z6900,Z2242,Z2242⟩,(R u126 Z3204 126)⟩,⟨⟨Z599,Z4947,Z599,Z599⟩,⟨(R u62 (R u32 Z1516 32) 62),(R (R Z5716 u63 63) u127 127),(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨(R Z2452 u127 127),Z7223,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3863,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u82 Z894 82),Z5158,(R u82 Z894 82),(R u82 Z894 82)⟩,⟨(R (R u100 Z1868 100) u116 116),Z5853,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R Z2743 u54 54),Z7584,(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4730 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1067,(R (R Z5311 u63 63) u127 127),Z1067,Z1067⟩,⟨(R u121 Z2125 121),Z6529,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2943 57),Z7820,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z515,Z4874,Z515,Z515⟩,⟨(R Z1313 u18 18),Z5470,(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨(R u100 Z2273 100),Z6988,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3355⟩,⟨⟨Z663,Z4975,Z663,Z663⟩,⟨(R Z1605 u127 127),Z5748,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2503,Z7262,Z2503,Z2503⟩,Z3645⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3990,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u82 Z913 82),Z5185,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R Z1920 u69 69),(R (R Z5872 u63 63) u127 127),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u126 Z2807 126),(R Z7673 u104 104),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4759,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u82 Z1108 82),(R (R Z5339 u63 63) u127 127),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2185,Z6739,Z2185,Z2185⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7852 u116 116),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z546,(R (R Z4900 u63 63) u127 127),Z546,Z546⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5496,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R u109 Z2326 109),Z7071,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3427⟩,⟨⟨(R u7 Z710 7),Z5042,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1695 65),(R (R Z5773 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2551 121),Z7296,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3778,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z758,Z5082,Z758,Z758⟩,⟨Z1755,(R (R Z5801 u63 63) u127 127),Z1755,Z1755⟩,⟨Z2656,Z7436,Z2656,Z2656⟩⟩,⟨⟨Z287,Z4286,Z287,Z287⟩,⟨Z966,(R (R Z5221 u63 63) u127 127),Z966,Z966⟩,⟨(R u7 Z1986 7),Z6074,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2864,(R Z7724 u104 104),Z2864,Z2864⟩⟩,⟨⟨Z459,Z4799,Z459,Z459⟩,⟨(R u71 Z1167 71),Z5401,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2228,Z6886,Z2228,Z2228⟩,(R Z3092 u64 64)⟩,⟨⟨Z579,Z4932,Z579,Z579⟩,⟨Z1472,Z5570,Z1472,Z1472⟩,⟨(R u126 Z2393 126),(R Z7183 u104 104),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3521⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3824,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z809 u96 96),(R (R Z5114 u63 63) u127 127),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u100 Z1797 100),Z5840,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2677,Z7470,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z314 7),Z4582,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1002,(R (R Z5276 u63 63) u127 127),Z1002,Z1002⟩,⟨(R Z2052 u36 36),Z6315,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2913,(R Z7787 u104 104),Z2913,Z2913⟩⟩,⟨⟨Z485,(R (R Z4858 u63 63) u127 127),Z485,Z485⟩,⟨Z1224,(R (R Z5430 u63 63) u127 127),Z1224,Z1224⟩,⟨Z2248,(R Z6912 u104 104),Z2248,Z2248⟩,(R u126 Z3301 126)⟩,⟨⟨Z631,Z4952,Z631,Z631⟩,⟨Z1553,Z5723,Z1553,Z1553⟩,⟨Z2463,(R Z7236 u116 116),Z2463,Z2463⟩,Z3589⟩⟩,⟨⟨⟨Z88,Z3874,Z88,Z88⟩,⟨(R u82 Z901 82),Z5163,(R u82 Z901 82),(R u82 Z901 82)⟩,⟨(R Z1893 u45 45),Z5858,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2757,Z7599,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z335 7),Z4740,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1074 u69 69),Z5318,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2138,(R Z6611 u104 104),Z2138,Z2138⟩,⟨(R u57 Z2947 57),(R Z7826 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z522,Z4886,Z522,Z522⟩,⟨(R u28 Z1347 28),Z5475,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u100 Z2277 100),Z7016,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3373⟩,⟨⟨(R Z678 u46 46),Z5009,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u32 Z1614 32),(R (R Z5752 u63 63) u127 127),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2507,(R Z7267 u104 104),Z2507,Z2507⟩,Z3661⟩⟩,⟨⟨⟨Z184,Z4058,Z184,Z184⟩,⟨Z917,Z5190,Z917,Z917⟩,⟨Z1931,Z5978,Z1931,Z1931⟩,⟨(R u126 Z2815 126),(R Z7703 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R Z386 u104 104),Z4766,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R Z1126 u94 94),Z5371,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2189,Z6760,Z2189,Z2189⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z551,Z4904,Z551,Z551⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5500,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R u109 Z2334 109),Z7079,(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3445⟩,⟨⟨(R u7 Z719 7),(R (R Z5050 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1703 65),(R (R Z5778 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2582 u18 18) u54 54),(R Z7302 u104 104),(R (R Z2582 u18 18) u54 54),(R (R Z2582 u18 18) u54 54)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3793,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u32 Z777 32),(R (R Z5087 u63 63) u127 127),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1763,(R (R Z5806 u63 63) u127 127),Z1763,Z1763⟩,⟨(R Z2660 u116 116),Z7440,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z291,(R (R Z4310 u63 63) u127 127),Z291,Z291⟩,⟨(R u28 Z975 28),Z5230,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u7 Z1993 7),Z6102,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2875 u127 127),Z7729,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z470,Z4807,Z470,Z470⟩,⟨(R u71 Z1174 71),Z5405,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2234,Z6892,Z2234,Z2234⟩,(R (R Z3121 u92 92) u116 116)⟩,⟨⟨Z587,(R (R Z4936 u63 63) u127 127),Z587,Z587⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5576 u63 63) u127 127),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2426 u63 63),Z7191,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3829,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u82 (R u65 Z840 65) 82),(R (R Z5147 u63 63) u127 127),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1817,Z5844,Z1817,Z1817⟩,⟨(R Z2687 u36 36),Z7478,(R Z2687 u36 36),(R Z2687 u36 36)⟩⟩,⟨⟨(R u71 Z319 71),Z4658,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1032,(R (R Z5297 u63 63) u127 127),Z1032,Z1032⟩,⟨Z2083,(R Z6430 u104 104),Z2083,Z2083⟩,⟨(R Z2928 u104 104),(R Z7792 u116 116),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨Z489,Z4863,Z489,Z489⟩,⟨(R Z1232 u96 96),Z5459,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2255,Z6925,Z2255,Z2255⟩,Z3318⟩,⟨⟨(R u109 Z638 109),Z4960,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R Z1579 u63 63),Z5738,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7243 u104 104),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3611⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3878,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u82 Z905 82),Z5174,(R u82 Z905 82),(R u82 Z905 82)⟩,⟨(R u109 Z1899 109),(R (R Z5862 u63 63) u127 127),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R Z2766 u125 125),(R (R Z7625 u104 104) u116 116),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z339 7),Z4747,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1079,Z5323,Z1079,Z1079⟩,⟨Z2160,Z6690,Z2160,Z2160⟩,⟨(R u121 Z2952 121),(R (R Z7835 u104 104) u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z531,Z4891,Z531,Z531⟩,⟨Z1385,Z5479,Z1385,Z1385⟩,⟨(R u100 Z2283 100),(R Z7027 u104 104),(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3384⟩,⟨⟨Z689,Z5017,Z689,Z689⟩,⟨(R (R u32 Z1630 32) u64 64),Z5758,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u121 Z2535 121),(R Z7276 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3672⟩⟩,⟨⟨⟨Z188,Z4094,Z188,Z188⟩,⟨Z940,Z5194,Z940,Z940⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6023 u116 116),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2825,Z7708,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z415 65),Z4773,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1137 7),Z5376,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2200,Z6789,Z2200,Z2200⟩,(R u57 Z3022 57)⟩,⟨⟨Z555,Z4914,Z555,Z555⟩,⟨(R u32 (R u28 Z1406 28) 32),Z5506,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R (R u109 Z2344 109) u125 125),(R Z7126 u116 116),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3452⟩,⟨⟨(R u7 Z725 7),(R (R Z5055 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1729,(R (R Z5782 u63 63) u127 127),Z1729,Z1729⟩,⟨(R u82 Z2605 82),(R Z7341 u116 116),(R u82 Z2605 82),(R u82 Z2605 82)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3801,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z791,Z5095,Z791,Z791⟩,⟨(R Z1788 u36 36),Z5811,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2664 u116 116),(R Z7456 u104 104),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z4365 u63 63) u127 127),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u28 Z979 28),(R (R Z5234 u63 63) u127 127),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u71 Z2016 71),Z6126,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2884,(R Z7771 u104 104),Z2884,Z2884⟩⟩,⟨⟨Z477,Z4811,Z477,Z477⟩,⟨Z1195,(R (R Z5411 u63 63) u127 127),Z1195,Z1195⟩,⟨Z2238,(R Z6896 u104 104),Z2238,Z2238⟩,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩,⟨⟨(R Z595 u92 92),Z4942,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u62 Z1509 62),(R (R Z5585 u63 63) u127 127),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u109 Z2431 109),Z7198,(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3547⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3859,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u65 Z853 65),Z5152,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1859 100),(R (R Z5849 u63 63) u127 127),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2719,(R Z7484 u116 116),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z327 71),Z4702,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1051,Z5305,Z1051,Z1051⟩,⟨(R u121 Z2117 121),Z6517,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2938 57),(R Z7801 u116 116),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z493,(R (R Z4867 u63 63) u127 127),Z493,Z493⟩,⟨(R u57 Z1242 57),Z5466,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2269,(R Z6941 u104 104),Z2269,Z2269⟩,Z3335⟩,⟨⟨Z652,(R (R Z4965 u63 63) u127 127),Z652,Z652⟩,⟨(R (R Z1601 u96 96) u127 127),Z5743,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2493,Z7247,Z2493,Z2493⟩,Z3619⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3959,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u82 Z909 82),Z5180,(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R u109 Z1908 109),(R (R Z5868 u63 63) u127 127),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R Z2771 u125 125),Z7656,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z343 7),Z4752,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1102 u18 18) u54 54),Z5330,(R (R Z1102 u18 18) u54 54),(R (R Z1102 u18 18) u54 54)⟩,⟨Z2171,Z6713,Z2171,Z2171⟩,⟨(R (R u121 (R Z2964 u89 89) 121) u125 125),(R (R Z7846 u104 104) u116 116),(R (R u121 (R Z2964 u89 89) 121) u125 125),(R (R u121 (R Z2964 u89 89) 121) u125 125)⟩⟩,⟨⟨Z541,Z4895,Z541,Z541⟩,⟨(R (R Z1389 u89 89) u92 92),Z5492,(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,⟨Z2287,Z7038,Z2287,Z2287⟩,Z3390⟩,⟨⟨(R Z703 u94 94),Z5036,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u1 Z1672 1),Z5769,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2544 121),(R Z7286 u104 104),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3690⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4114,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z945,Z5202,Z945,Z945⟩,⟨(R Z1972 u104 104),Z6034,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2850 u63 63),Z7715,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u65 Z428 65),Z4782,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1145 7),(R (R Z5381 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2219,(R Z6816 u116 116),Z2219,Z2219⟩,(R u121 Z3047 121)⟩,⟨⟨(R u28 Z563 28),(R (R Z4920 u63 63) u127 127),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u32 (R u28 Z1413 28) 32),(R (R Z5541 u63 63) u127 127),(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨(R u126 (R u109 Z2377 109) 126),(R Z7158 u104 104),(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3471⟩,⟨⟨(R u71 Z740 71),Z5059,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1743,Z5786,Z1743,Z1743⟩,⟨Z2620,(R Z7383 u104 104),Z2620,Z2620⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3763,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z749 71),Z5078,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1752 100),Z5798,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2651,(R Z7421 u116 116),Z2651,Z2651⟩⟩,⟨⟨Z270,Z4274,Z270,Z270⟩,⟨Z958,Z5216,Z958,Z958⟩,⟨Z1977,Z6058,Z1977,Z1977⟩,⟨Z2857,(R Z7721 u116 116),Z2857,Z2857⟩⟩,⟨⟨Z452,Z4796,Z452,Z452⟩,⟨(R u71 Z1161 71),Z5397,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2224,(R Z6879 u116 116),Z2224,Z2224⟩,(R Z3069 u127 127)⟩,⟨⟨Z574,Z4927,Z574,Z574⟩,⟨Z1461,(R (R Z5550 u63 63) u127 127),Z1461,Z1461⟩,⟨(R u126 Z2388 126),Z7173,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3821,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z805 u96 96),Z5100,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u100 Z1793 100),(R (R Z5816 u63 63) u127 127),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2671,Z7461,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z305 7),Z4566,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u28 Z990 28),Z5271,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u71 Z2023 71),Z6175,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7783,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z482,Z4853,Z482,Z482⟩,⟨Z1215,(R (R Z5417 u63 63) u127 127),Z1215,Z1215⟩,⟨Z2243,Z6906,Z2243,Z2243⟩,(R u126 Z3205 126)⟩,⟨⟨Z620,Z4948,Z620,Z620⟩,⟨(R u62 Z1518 62),Z5719,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2454,Z7224,Z2454,Z2454⟩,Z3570⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3866,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z895 82),Z5159,(R u82 Z895 82),(R u82 Z895 82)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),Z5854,(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨(R Z2744 u54 54),(R Z7586 u116 116),(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u71 Z332 71),Z4733,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1070 u69 69),(R (R Z5312 u63 63) u127 127),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z6582 u104 104),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z2944 57),(R Z7821 u116 116),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z517,(R (R Z4875 u63 63) u127 127),Z517,Z517⟩,⟨(R (R (R Z1337 u89 89) u92 92) u94 94),Z5471,(R (R (R Z1337 u89 89) u92 92) u94 94),(R (R (R Z1337 u89 89) u92 92) u94 94)⟩,⟨Z2274,Z6991,Z2274,Z2274⟩,Z3357⟩,⟨⟨(R Z675 u46 46),Z4977,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u32 (R u28 Z1607 28) 32),(R (R Z5749 u63 63) u127 127),(R u32 (R u28 Z1607 28) 32),(R u32 (R u28 Z1607 28) 32)⟩,⟨(R Z2504 u104 104),(R Z7263 u116 116),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3647⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4010,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u82 Z914 82),(R (R Z5186 u63 63) u127 127),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1924,Z5954,Z1924,Z1924⟩,⟨(R u126 Z2809 126),(R Z7676 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4761,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u82 Z1109 82),Z5366,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2186,Z6749,Z2186,Z2186⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z548,Z4901,Z548,Z548⟩,⟨(R u28 Z1398 28),Z5497,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u109 Z2328 109),Z7073,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3428⟩,⟨⟨(R u7 Z713 7),Z5045,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1698 65),Z5774,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2556,Z7298,Z2556,Z2556⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3780,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u32 Z770 32),Z5084,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1756,Z5802,Z1756,Z1756⟩,⟨Z2657,Z7437,Z2657,Z2657⟩⟩,⟨⟨Z288,Z4290,Z288,Z288⟩,⟨Z967,Z5224,Z967,Z967⟩,⟨(R u7 Z1987 7),(R Z6082 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2872 u127 127),(R (R Z7725 u104 104) u116 116),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z460,Z4803,Z460,Z460⟩,⟨(R u71 Z1169 71),(R (R Z5402 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2230,Z6888,Z2230,Z2230⟩,Z3103⟩,⟨⟨Z581,Z4933,Z581,Z581⟩,⟨Z1487,(R (R Z5571 u63 63) u127 127),Z1487,Z1487⟩,⟨(R u126 Z2394 126),Z7184,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3525⟩⟩,⟨⟨⟨Z35,Z3825,Z35,Z35⟩,⟨(R Z810 u96 96),Z5139,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u100 Z1799 100),Z5841,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2679,(R Z7472 u116 116),Z2679,Z2679⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4586 u63 63) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u82 Z1008 82),(R (R Z5284 u63 63) u127 127),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R Z2053 u36 36),Z6334,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R (R Z2925 u104 104) u116 116),(R Z7788 u104 104),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨Z486,Z4859,Z486,Z486⟩,⟨Z1227,Z5454,Z1227,Z1227⟩,⟨Z2249,(R Z6915 u116 116),Z2249,Z2249⟩,(R u126 Z3302 126)⟩,⟨⟨(R u109 Z632 109),Z4955,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u32 Z1554 32),Z5733,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2472,Z7239,Z2472,Z2472⟩,Z3596⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3875,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u82 Z902 82),(R (R Z5164 u63 63) u127 127),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z1894,(R (R Z5859 u63 63) u127 127),Z1894,Z1894⟩,⟨Z2758,Z7601,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z336 7),Z4742,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1075 u69 69),Z5320,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z2145,Z6639,Z2145,Z2145⟩,⟨(R u57 Z2948 57),(R Z7828 u116 116),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z523,Z4887,Z523,Z523⟩,⟨(R u28 Z1349 28),Z5476,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u100 Z2279 100),(R Z7017 u104 104),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3375⟩,⟨⟨Z679,Z5010,Z679,Z679⟩,⟨(R u32 (R u28 Z1617 28) 32),Z5754,(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,⟨(R u57 Z2509 57),(R Z7270 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3663⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4062,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z924,(R (R Z5191 u63 63) u127 127),Z924,Z924⟩,⟨Z1937,Z5994,Z1937,Z1937⟩,⟨(R u126 Z2816 126),Z7704,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z387,(R (R Z4767 u63 63) u127 127),Z387,Z387⟩,⟨Z1129,(R (R Z5372 u63 63) u127 127),Z1129,Z1129⟩,⟨Z2194,(R Z6762 u116 116),Z2194,Z2194⟩,Z3018⟩,⟨⟨(R u28 Z552 28),Z4905,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u28 Z1403 28),(R (R Z5502 u63 63) u127 127),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u109 Z2336 109),(R Z7080 u116 116),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3446⟩,⟨⟨(R u7 Z720 7),Z5052,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1704 65),Z5779,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2585 u18 18) u54 54),Z7303,(R (R Z2585 u18 18) u54 54),(R (R Z2585 u18 18) u54 54)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3795,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z780,Z5088,Z780,Z780⟩,⟨Z1765,Z5807,Z1765,Z1765⟩,⟨(R Z2661 u116 116),(R Z7442 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z292,Z4330,Z292,Z292⟩,⟨Z976,Z5231,Z976,Z976⟩,⟨(R u7 Z1995 7),Z6110,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2876 u127 127),(R Z7730 u116 116),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z472,Z4808,Z472,Z472⟩,⟨(R u71 Z1175 71),Z5406,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2235,Z6893,Z2235,Z2235⟩,(R (R Z3123 u92 92) u116 116)⟩,⟨⟨Z590,Z4937,Z590,Z590⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R Z5580 u63 63) u127 127),(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨(R (R Z2427 u45 45) u63 63),Z7193,(R (R Z2427 u45 45) u63 63),(R (R Z2427 u45 45) u63 63)⟩,Z3534⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u82 (R u65 Z843 65) 82),Z5148,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R u100 Z1846 100),Z5845,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2689 u36 36),(R Z7479 u104 104),(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨(R u71 Z320 71),Z4667,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1044,Z5298,Z1044,Z1044⟩,⟨(R u57 Z2086 57),Z6457,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z2929 u104 104) u116 116),Z7793,(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨Z490,Z4864,Z490,Z490⟩,⟨(R Z1233 u96 96),Z5462,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2258,Z6928,Z2258,Z2258⟩,Z3322⟩,⟨⟨(R u109 Z641 109),Z4962,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1590,Z5740,Z1590,Z1590⟩,⟨Z2481,Z7244,Z2481,Z2481⟩,Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3879,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u82 Z906 82),Z5176,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u109 Z1902 109),Z5864,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R Z2767 u125 125),(R Z7628 u116 116),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z340 7),Z4748,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1098 u18 18) u54 54),Z5324,(R (R Z1098 u18 18) u54 54),(R (R Z1098 u18 18) u54 54)⟩,⟨(R Z2161 u46 46),(R Z6694 u116 116),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2955 121),(R Z7842 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z535,Z4892,Z535,Z535⟩,⟨Z1386,(R (R Z5480 u63 63) u127 127),Z1386,Z1386⟩,⟨Z2284,(R (R Z7029 u104 104) u116 116),Z2284,Z2284⟩,Z3385⟩,⟨⟨(R Z699 u94 94),Z5019,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1659,Z5759,Z1659,Z1659⟩,⟨(R u121 Z2538 121),(R Z7278 u104 104),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3675⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4098,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z941,Z5197,Z941,Z941⟩,⟨Z1956,Z6029,Z1956,Z1956⟩,⟨Z2826,Z7712,Z2826,Z2826⟩⟩,⟨⟨(R u65 Z418 65),Z4774,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1139 7),Z5377,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2207,(R Z6791 u116 116),Z2207,Z2207⟩,(R u57 Z3032 57)⟩,⟨⟨(R u28 Z556 28),Z4915,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u32 (R u28 Z1407 28) 32),(R (R Z5507 u63 63) u127 127),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨(R (R u109 Z2345 109) u125 125),Z7141,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3454⟩,⟨⟨(R u71 Z733 71),(R (R Z5056 u63 63) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1739 100),Z5783,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R Z2607 u116 116),(R Z7348 u104 104),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3803,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z795,Z5096,Z795,Z795⟩,⟨(R Z1789 u36 36),Z5812,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2665,Z7457,Z2665,Z2665⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z4366 u63 63) u127 127),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z980,Z5261,Z980,Z980⟩,⟨(R u71 Z2018 71),Z6134,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2885,Z7772,Z2885,Z2885⟩⟩,⟨⟨Z478,(R (R Z4812 u63 63) u127 127),Z478,Z478⟩,⟨(R u32 Z1197 32),Z5413,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2239,Z6897,Z2239,Z2239⟩,(R u126 Z3200 126)⟩,⟨⟨(R Z596 u92 92),Z4943,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u62 Z1510 62),(R (R Z5586 u63 63) u127 127),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2432,(R Z7200 u116 116),Z2432,Z2432⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3860,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z856 65),Z5154,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),Z5850,(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨Z2735,Z7485,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4706 u63 63) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1054,(R (R Z5306 u63 63) u127 127),Z1054,Z1054⟩,⟨(R u121 Z2119 121),Z6519,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2939 57),Z7807,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z500,Z4869,Z500,Z500⟩,⟨(R u57 Z1248 57),Z5467,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u100 Z2270 100),Z6942,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3337⟩,⟨⟨Z653,Z4969,Z653,Z653⟩,⟨(R (R Z1602 u96 96) u127 127),Z5744,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2499,Z7259,Z2499,Z2499⟩,Z3620⟩⟩,⟨⟨⟨Z141,Z3974,Z141,Z141⟩,⟨(R u82 Z910 82),Z5181,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1909,Z5869,Z1909,Z1909⟩,⟨(R u126 Z2800 126),(R Z7658 u116 116),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4753,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u82 Z1103 82),Z5333,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2175,Z6727,Z2175,Z2175⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7848 u104 104) u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z543,Z4896,Z543,Z543⟩,⟨(R (R Z1390 u89 89) u92 92),(R (R Z5493 u63 63) u127 127),(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,⟨(R u100 Z2288 100),Z7044,(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3422⟩,⟨⟨(R Z704 u94 94),Z5037,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1689 65),Z5770,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2547 121),(R Z7288 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3691⟩⟩,⟨⟨⟨Z247,(R (R Z4118 u63 63) u127 127),Z247,Z247⟩,⟨Z947,Z5204,Z947,Z947⟩,⟨(R Z1973 u104 104),Z6041,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2851 u63 63),(R Z7716 u116 116),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4783 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1146 7),Z5383,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2220,Z6835,Z2220,Z2220⟩,(R u121 Z3048 121)⟩,⟨⟨Z564,Z4921,Z564,Z564⟩,⟨(R u28 Z1414 28),Z5545,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u126 (R u109 Z2380 109) 126),(R Z7163 u104 104),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3498⟩,⟨⟨(R u71 Z742 71),Z5069,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1746,(R (R Z5787 u63 63) u127 127),Z1746,Z1746⟩,⟨Z2623,(R (R Z7390 u104 104) u116 116),Z2623,Z2623⟩,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3775,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z751 71),Z5079,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1753 100),Z5799,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2652,Z7425,Z2652,Z2652⟩⟩,⟨⟨Z272,Z4275,Z272,Z272⟩,⟨Z961,Z5219,Z961,Z961⟩,⟨(R u7 Z1981 7),Z6066,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2858,Z7722,Z2858,Z2858⟩⟩,⟨⟨Z453,Z4797,Z453,Z453⟩,⟨(R u71 Z1163 71),Z5398,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2225,Z6884,Z2225,Z2225⟩,Z3071⟩,⟨⟨Z576,Z4928,Z576,Z576⟩,⟨Z1464,Z5557,Z1464,Z1464⟩,⟨(R u126 Z2390 126),Z7177,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3822,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z807 u96 96),(R (R Z5101 u63 63) u127 127),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u100 Z1794 100),Z5838,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2673,(R Z7463 u104 104),Z2673,Z2673⟩⟩,⟨⟨(R u7 Z306 7),Z4574,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u82 Z997 82),Z5272,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R Z2024 u104 104),(R Z6214 u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7785 u116 116),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z483,Z4856,Z483,Z483⟩,⟨Z1220,Z5427,Z1220,Z1220⟩,⟨Z2245,Z6909,Z2245,Z2245⟩,(R u126 Z3207 126)⟩,⟨⟨(R Z625 u45 45),Z4950,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u62 Z1519 62),Z5720,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2459,(R Z7225 u116 116),Z2459,Z2459⟩,Z3583⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u82 Z897 82),Z5160,(R u82 Z897 82),(R u82 Z897 82)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),Z5855,(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨Z2748,Z7587,Z2748,Z2748⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4734,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z1072 u69 69),Z5316,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6585,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z2945 57),Z7822,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z518,Z4883,Z518,Z518⟩,⟨Z1341,(R (R Z5472 u63 63) u127 127),Z1341,Z1341⟩,⟨Z2275,(R Z7004 u104 104),Z2275,Z2275⟩,Z3359⟩,⟨⟨(R Z676 u46 46),(R (R Z4978 u63 63) u127 127),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5750,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R Z2505 u104 104),Z7264,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3649⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4030,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u82 Z915 82),Z5188,(R u82 Z915 82),(R u82 Z915 82)⟩,⟨Z1925,Z5958,Z1925,Z1925⟩,⟨(R u126 Z2812 126),(R Z7683 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4762,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u82 Z1114 82),Z5367,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2187,Z6755,Z2187,Z2187⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u28 Z549 28),(R (R Z4902 u63 63) u127 127),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u32 (R u28 Z1399 28) 32),(R (R Z5498 u63 63) u127 127),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R u109 Z2330 109),(R Z7077 u104 104),(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3430⟩,⟨⟨(R u7 Z714 7),(R (R Z5046 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1700 65),Z5775,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2560,Z7299,Z2560,Z2560⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3782,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z771,Z5085,Z771,Z771⟩,⟨Z1757,Z5803,Z1757,Z1757⟩,⟨Z2658,Z7438,Z2658,Z2658⟩⟩,⟨⟨Z289,Z4298,Z289,Z289⟩,⟨Z969,Z5225,Z969,Z969⟩,⟨(R u7 Z1990 7),Z6090,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2873 u127 127),(R Z7726 u104 104),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z467,Z4804,Z467,Z467⟩,⟨(R u71 Z1171 71),Z5403,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2232,Z6889,Z2232,Z2232⟩,(R Z3118 u116 116)⟩,⟨⟨Z583,Z4934,Z583,Z583⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z5572,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,⟨Z2401,(R Z7186 u116 116),Z2401,Z2401⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3827,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z811,Z5145,Z811,Z811⟩,⟨Z1805,(R (R Z5842 u63 63) u127 127),Z1805,Z1805⟩,⟨Z2681,Z7473,Z2681,Z2681⟩⟩,⟨⟨(R u7 Z316 7),Z4614,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1021 u92 92) u116 116),Z5293,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R Z2055 u36 36),Z6338,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R Z2926 u116 116),(R (R Z7789 u104 104) u116 116),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z487,Z4861,Z487,Z487⟩,⟨(R Z1229 u96 96),Z5455,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2252,Z6920,Z2252,Z2252⟩,(R u126 Z3304 126)⟩,⟨⟨(R u109 Z635 109),Z4956,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u32 Z1555 32),Z5736,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7240,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3609⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3876,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u82 Z903 82),Z5172,(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R Z1895 u45 45),Z5860,(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨Z2761,Z7602,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z337 7),Z4745,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1076,Z5321,Z1076,Z1076⟩,⟨(R Z2157 u46 46),Z6659,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2949 121),(R Z7832 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z525,(R (R Z4888 u63 63) u127 127),Z525,Z525⟩,⟨Z1358,Z5477,Z1358,Z1358⟩,⟨Z2281,(R Z7020 u116 116),Z2281,Z2281⟩,Z3380⟩,⟨⟨Z680,(R (R Z5011 u63 63) u127 127),Z680,Z680⟩,⟨(R u32 (R u28 Z1618 28) 32),Z5755,(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,⟨(R u57 Z2512 57),(R Z7273 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3665⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4067,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z935,(R (R Z5192 u63 63) u127 127),Z935,Z935⟩,⟨(R (R Z1945 u46 46) u54 54),Z6002,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 Z2818 126),Z7705,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4769,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1132 7),Z5373,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2196,Z6775,Z2196,Z2196⟩,(R u57 Z3020 57)⟩,⟨⟨Z553,Z4906,Z553,Z553⟩,⟨(R u28 Z1404 28),Z5503,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u109 Z2339 109),Z7081,(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3449⟩,⟨⟨(R u7 Z722 7),(R (R Z5053 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1706,Z5780,Z1706,Z1706⟩,⟨(R (R Z2586 u18 18) u54 54),(R Z7305 u116 116),(R (R Z2586 u18 18) u54 54),(R (R Z2586 u18 18) u54 54)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3799,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z785,Z5092,Z785,Z785⟩,⟨Z1779,Z5809,Z1779,Z1779⟩,⟨(R Z2662 u116 116),Z7443,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z293,Z4350,Z293,Z293⟩,⟨Z977,Z5232,Z977,Z977⟩,⟨(R u7 Z1996 7),Z6111,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2877 u127 127),Z7731,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z473,Z4809,Z473,Z473⟩,⟨Z1182,(R (R Z5407 u63 63) u127 127),Z1182,Z1182⟩,⟨Z2236,Z6894,Z2236,Z2236⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R Z593 u92 92),Z4938,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u62 (R u32 Z1504 32) 62),Z5581,(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨(R u109 Z2428 109),Z7195,(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3833,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u82 (R u65 Z847 65) 82),Z5150,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R u100 Z1848 100),(R (R Z5846 u63 63) u127 127),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2691 u36 36),(R (R Z7481 u104 104) u116 116),(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4670 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1046,Z5301,Z1046,Z1046⟩,⟨(R u121 Z2112 121),(R Z6513 u104 104),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z2930 u104 104) u116 116),Z7795,(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨Z491,Z4865,Z491,Z491⟩,⟨(R Z1234 u96 96),(R (R Z5463 u63 63) u127 127),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2261,Z6935,Z2261,Z2261⟩,Z3326⟩,⟨⟨(R u109 Z644 109),Z4963,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1591,Z5741,Z1591,Z1591⟩,⟨Z2486,Z7245,Z2486,Z2486⟩,Z3615⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3881,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u82 Z907 82),(R (R Z5177 u63 63) u127 127),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1903,Z5866,Z1903,Z1903⟩,⟨(R Z2769 u125 125),Z7639,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z341 7),Z4749,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1100 u54 54),Z5325,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R Z2162 u46 46),(R Z6695 u116 116),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2956 121),(R (R Z7844 u104 104) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z538,(R (R Z4893 u63 63) u127 127),Z538,Z538⟩,⟨Z1387,Z5488,Z1387,Z1387⟩,⟨(R u100 Z2285 100),(R Z7032 u116 116),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3386⟩,⟨⟨(R Z701 u94 94),(R (R Z5020 u63 63) u127 127),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u1 Z1663 1),(R (R Z5760 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2541 121),(R Z7281 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3677⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4106,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z942,Z5198,Z942,Z942⟩,⟨Z1957,Z6030,Z1957,Z1957⟩,⟨Z2848,(R Z7713 u104 104),Z2848,Z2848⟩⟩,⟨⟨(R u65 Z422 65),Z4777,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1141 7),Z5378,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2213,Z6807,Z2213,Z2213⟩,(R u57 Z3033 57)⟩,⟨⟨(R u28 Z558 28),Z4917,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u32 (R u28 Z1411 28) 32),(R (R Z5508 u63 63) u127 127),(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z7143 u116 116),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3456⟩,⟨⟨(R u71 Z736 71),Z5057,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1740 100),Z5784,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2613,Z7366,Z2613,Z2613⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3805,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z797,Z5097,Z797,Z797⟩,⟨(R Z1790 u36 36),(R (R Z5813 u63 63) u127 127),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2667,Z7458,Z2667,Z2667⟩⟩,⟨⟨(R Z297 u69 69),Z4383,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u28 Z987 28),Z5266,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u71 Z2019 71),(R Z6150 u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2888,Z7778,Z2888,Z2888⟩⟩,⟨⟨Z479,Z4822,Z479,Z479⟩,⟨(R u32 Z1200 32),(R (R Z5414 u63 63) u127 127),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2240,Z6898,Z2240,Z2240⟩,(R u126 Z3201 126)⟩,⟨⟨(R Z597 u92 92),Z4945,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u62 (R u32 Z1513 32) 62),Z5711,(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,⟨Z2434,Z7201,Z2434,Z2434⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u82 Z891 82),Z5155,(R u82 Z891 82),(R u82 Z891 82)⟩,⟨(R (R u100 Z1866 100) u104 104),(R (R Z5851 u63 63) u127 127),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R Z2740 u54 54),Z7487,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4707 u63 63) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1058,(R (R Z5309 u63 63) u127 127),Z1058,Z1058⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z6526 u116 116),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u57 Z2940 57),(R Z7817 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z503,Z4870,Z503,Z503⟩,⟨Z1288,Z5468,Z1288,Z1288⟩,⟨Z2271,(R Z6944 u116 116),Z2271,Z2271⟩,Z3351⟩,⟨⟨Z654,Z4972,Z654,Z654⟩,⟨(R (R Z1603 u96 96) u127 127),Z5745,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R Z2501 u104 104),(R Z7260 u104 104),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3642⟩⟩,⟨⟨⟨Z162,Z3979,Z162,Z162⟩,⟨(R u82 Z911 82),(R (R Z5182 u63 63) u127 127),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R u109 Z1911 109),(R (R Z5870 u63 63) u127 127),(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R u126 Z2803 126),Z7659,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4754,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1105,Z5334,Z1105,Z1105⟩,⟨Z2177,Z6731,Z2177,Z2177⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7849 u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z544,(R (R Z4897 u63 63) u127 127),Z544,Z544⟩,⟨(R (R Z1391 u89 89) u92 92),Z5494,(R (R Z1391 u89 89) u92 92),(R (R Z1391 u89 89) u92 92)⟩,⟨Z2291,Z7059,Z2291,Z2291⟩,Z3424⟩,⟨⟨Z705,Z5040,Z705,Z705⟩,⟨(R u65 Z1692 65),Z5771,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2548 121),Z7289,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3694⟩⟩,⟨⟨⟨Z261,Z4179,Z261,Z261⟩,⟨Z948,Z5206,Z948,Z948⟩,⟨(R Z1974 u104 104),Z6042,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2852,Z7717,Z2852,Z2852⟩⟩,⟨⟨(R Z436 u89 89),Z4789,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u7 Z1148 7),Z5385,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2221,(R Z6837 u116 116),Z2221,Z2221⟩,(R u121 Z3058 121)⟩,⟨⟨(R u28 Z565 28),Z4922,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u28 Z1418 28),Z5546,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u126 (R u109 Z2382 109) 126),(R (R Z7165 u104 104) u116 116),(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3500⟩,⟨⟨(R u71 Z745 71),Z5071,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1749 100),(R (R Z5788 u63 63) u127 127),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2629,(R Z7393 u116 116),Z2629,Z2629⟩,Z3759⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36103 ok36103)
