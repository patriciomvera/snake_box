import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s33708 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 85770966990876) (lf 1044923081460154400) (lf 57349)) (node (lf 12953329809) (lf 954873077803057192) (lf 12953329809) (lf 12953329809)) (node (lf 56630687883331) (lf 134700106678280) (lf 56630687883331) (lf 56630687883331)) (node (lf 7315742821) (lf 1044942872669356040) (lf 7315742821) (lf 7315742821))) (node (node (lf 1269899) (lf 13422878792) (lf 8191246172719034187814) (lf 1269899)) (node (lf 90068884532267569981440010) (lf 1008900881376870444) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1513262256791076936) (lf 765696606900404250) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1827007) (lf 828755799320117260) (lf 1827007) (lf 1827007))) (node (node (lf 10182981046450943836164) (lf 116554004594699) (lf 8191264204709729747014) (lf 10182981046450943836164)) (node (lf 30239992635415) (lf 136354475212896) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101272277) (lf 134705074077790) (lf 15101272277) (lf 15101272277)) (node (lf 3260715) (lf 7305766418486741418004) (lf 3260715) (lf 3260715))) (node (node (lf 10478164982626875768844) (lf 8043600157037493141532) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 12819325111) (lf 1026926274868330560) (lf 12819325111) (lf 12819325111)) (node (lf 12986944728738600517712) (lf 747682203089190920) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3391835) (lf 738675006653104154) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597573) (lf 1008892087766876188) (lf 828759099465662500) (lf 1597573)) (node (lf 12013887651) (lf 1026943867054456872) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453641) (lf 134705744510984) (lf 44535120453641) (lf 44535120453641)) (node (lf 2007251) (lf 6051198665889813790732) (lf 2007251) (lf 2007251))) (node (node (lf 6346382602072256233604) (lf 1106022) (lf 891806190077001770) (lf 6346382602072256233604)) (node (lf 11068532859376786243596) (lf 105565599039546) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14295916691) (lf 134700912476192) (lf 14295916691) (lf 14295916691)) (node (lf 3178765) (lf 8191246158425383026700) (lf 3178765) (lf 3178765))) (node (node (lf 84023517546408279781031942) (lf 1008926172358901850) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651925142) (lf 8265042165009354391606) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584816600607743361050) (lf 1103503967784779846) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3391803) (lf 6125012669280108625942) (lf 3391803) (lf 3391803))) (node (node (lf 8117414157133615939732) (lf 954848888681562140) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115557171377) (lf 8265123239698251857992) (lf 106115557171377) (lf 106115557171377)) (node (lf 7181475939) (lf 972865486348091400) (lf 7181475939) (lf 7181475939)) (node (lf 3391845) (lf 891813891624452122) (lf 3391845) (lf 3391845)))) (node (node (node (lf 4630585349) (lf 105562176487464) (lf 7969885242734605287460) (lf 4630585349)) (node (lf 1368103) (lf 11543560236) (lf 1368103) (lf 1368103)) (node (lf 119310502125765) (lf 1103509461450686476) (lf 119310502125765) (lf 119310502125765)) (node (lf 2023543) (lf 7305586270103599759372) (lf 2023543) (lf 2023543))) (node (node (lf 1140957193) (lf 981884783653765174) (lf 8560262124484747264048) (lf 1140957193)) (node (lf 3288719403) (lf 12885737536) (lf 3288719403) (lf 3288719403)) (node (lf 117112149942421) (lf 1103509463061299236) (lf 117112149942421) (lf 117112149942421)) (node (lf 3162391) (lf 7969687075554907602964) (lf 3162391) (lf 3162391))) (node (node (lf 101165808402580) (lf 136348770959466) (lf 101165808402580) (lf 101165808402580)) (node (lf 103916399648939) (lf 8412724203990356328502) (lf 103916399648939) (lf 103916399648939)) (node (lf 6510321749) (lf 101164465094664) (lf 6510321749) (lf 6510321749)) (node (lf 3227973) (lf 747680006884605974) (lf 3227973) (lf 3227973))) (node (node (lf 10805829783) (lf 1026906483793362972) (lf 10805829783) (lf 10805829783)) (node (lf 14161584323) (lf 1026937269984608340) (lf 14161584323) (lf 14161584323)) (node (lf 128108474179749) (lf 891803990382395400) (lf 128108474179749) (lf 128108474179749)) (node (lf 3482023) (lf 7305649331493499338784) (lf 3482023) (lf 3482023)))) (node (node (node (lf 581639) (lf 11543863340) (lf 7969786164642314584102) (lf 581639)) (node (lf 26940786663461) (lf 864785693569187884) (lf 26940786663461) (lf 26940786663461)) (node (lf 14832722061) (lf 1103472078725873686) (lf 14832722061) (lf 14832722061)) (node (lf 1121531563521933528) (lf 7231844329804901122060) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1812111379) (lf 1116994971498381370) (lf 7305793463174249873470) (lf 1812111379)) (node (lf 12953460881) (lf 14227947604) (lf 12953460881) (lf 12953460881)) (node (lf 103367511405016791359471638) (lf 134701583564842) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3178785) (lf 8560027921910960783380) (lf 3178785) (lf 3178785))) (node (node (lf 120409073901723) (lf 100066027552796) (lf 120409073901723) (lf 120409073901723)) (node (lf 12684992669) (lf 981886980462428218) (lf 12684992669) (lf 12684992669)) (node (lf 53332690001999) (lf 81369229328392) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244369) (lf 1044917583902015510) (lf 3244369) (lf 3244369))) (node (node (lf 53330676293649) (lf 835624) (lf 53330676293649) (lf 53330676293649)) (node (lf 15369543875) (lf 1117015860944044118) (lf 15369543875) (lf 15369543875)) (node (lf 66527500755017) (lf 104465953177608) (lf 66527500755017) (lf 66527500755017)) (node (lf 3219847) (lf 882806692772347936) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548869) (lf 10469212171) (lf 6494001601647080685604) (lf 548869)) (node (lf 8265006124671624773776) (lf 109958008471592) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 98531217821735768159698950) (lf 134701180551176) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1900720) (lf 999907975236206600) (lf 1900720) (lf 1900720))) (node (node (lf 24740957921293) (lf 14227767307) (lf 972868784883367974) (lf 24740957921293)) (node (lf 102266125508746) (lf 1116987273641803820) (lf 102266125508746) (lf 102266125508746)) (node (lf 12396644407632502259728) (lf 1103489671180615706) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3195139) (lf 7969759128750899150860) (lf 3195139) (lf 3195139))) (node (node (lf 10537312389) (lf 116557293076564) (lf 8191327255104513048646) (lf 10537312389)) (node (lf 11437512784544503578646) (lf 868454) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136904298930377) (lf 134702925742142) (lf 136904298930377) (lf 136904298930377)) (node (lf 3506477) (lf 8560172037099036901396) (lf 3506477) (lf 3506477))) (node (node (lf 121506840682651) (lf 8412553052910864777244) (lf 121506840682651) (lf 121506840682651)) (node (lf 1581121) (lf 1026926275271098432) (lf 1581121) (lf 1581121)) (node (lf 12986944727638820388896) (lf 909811792090447880) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3539291) (lf 828753601236353050) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1597575) (lf 85770967531548) (lf 7969786163542802956324) (lf 1597575)) (node (lf 55528357437477) (lf 1117018059967332392) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933703852101) (lf 1103464381473275916) (lf 48933703852101) (lf 48933703852101)) (node (lf 2023603) (lf 828743704692031500) (lf 2023603) (lf 2023603))) (node (node (lf 647179) (lf 868363) (lf 891813893100847152) (lf 647179)) (node (lf 103915460059301) (lf 119859250413626) (lf 103915460059301) (lf 103915460059301)) (node (lf 1744981) (lf 1103473179177041956) (lf 1744981) (lf 1744981)) (node (lf 3293453) (lf 8560289126291302236172) (lf 3293453) (lf 3293453))) (node (node (lf 100615985488019) (lf 1117012563684425818) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953526455) (lf 8043735279319965663286) (lf 12953526455) (lf 12953526455)) (node (lf 121510733373595) (lf 134704670638160) (lf 121510733373595) (lf 121510733373595)) (node (lf 3277119) (lf 7969687076654419230742) (lf 3277119) (lf 3277119))) (node (node (lf 1302559) (lf 9150539909450900865052) (lf 1302559) (lf 1302559)) (node (lf 869299194305118384) (lf 9150566955237920948296) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15369789603) (lf 765702099425329160) (lf 15369789603) (lf 15369789603)) (node (lf 3539301) (lf 7453376403172240179226) (lf 3539301) (lf 3539301)))) (node (node (node (lf 4630683653) (lf 116557561364520) (lf 1044925280483409956) (lf 4630683653)) (node (lf 56628540137507) (lf 7822239236948668891180) (lf 56628540137507) (lf 56628540137507)) (node (lf 118760746303684) (lf 1103472078591655956) (lf 118760746303684) (lf 118760746303684)) (node (lf 7986798679) (lf 6272586616372495335436) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214731785) (lf 100064618659894) (lf 972885284000301124) (lf 2214731785)) (node (lf 4228243499) (lf 13422477384) (lf 4228243499) (lf 4228243499)) (node (lf 9003002018649834406084) (lf 101166210834470) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3293463) (lf 7010483405318030360596) (lf 3293463) (lf 3293463))) (node (node (lf 118759605141652) (lf 900805692213231644) (lf 118759605141652) (lf 118759605141652)) (node (lf 105015911211163) (lf 1026920777712959542) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305051) (lf 675621309442588680) (lf 15101305051) (lf 15101305051)) (node (lf 3260743) (lf 7305676347593705472022) (lf 3260743) (lf 3260743))) (node (node (lf 12819095707) (lf 864785690750451752) (lf 12819095707) (lf 12819095707)) (node (lf 15235342531) (lf 8412697198885266473044) (lf 15235342531) (lf 15235342531)) (node (lf 1099005867796758692) (lf 1044926379994693640) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3473779) (lf 6494001599448057430048) (lf 3473779) (lf 3473779)))) (node (node (node (lf 40134925950981) (lf 94567328989228) (lf 891813892429758502) (lf 40134925950981)) (node (lf 57727649128487) (lf 8412616112101741101100) (lf 57727649128487) (lf 57727649128487)) (node (lf 13557596300) (lf 134702523662358) (lf 13557596300) (lf 13557596300)) (node (lf 1007723) (lf 6125057699778824273932) (lf 1007723) (lf 1007723))) (node (node (lf 12013707411) (lf 105562176798784) (lf 972881979022901310) (lf 12013707411)) (node (lf 3691405347) (lf 15301640278) (lf 3691405347) (lf 3691405347)) (node (lf 48934106603593) (lf 1103486374122078256) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326241) (lf 747678907372978196) (lf 3326241) (lf 3326241))) (node (node (lf 8043618172539944263818) (lf 116558702215196) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35738356211759) (lf 7822320312737077985344) (lf 35738356211759) (lf 35738356211759)) (node (lf 12913153249393488019486) (lf 693636807732150280) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3391829) (lf 6272613645666841002010) (lf 3391829) (lf 3391829))) (node (node (lf 10805829789) (lf 900819985864507432) (lf 10805829789) (lf 10805829789)) (node (lf 13490495621) (lf 8412724223781565628506) (lf 13490495621) (lf 13490495621)) (node (lf 66527500738601) (lf 12348686344) (lf 66527500738601) (lf 66527500738601)) (node (lf 3441021) (lf 7305766425083811184672) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 286739) (lf 837755296490422283) (lf 7969741127546529169444) (lf 286739)) (node (lf 2886000675) (lf 1026937269984591912) (lf 2886000675) (lf 2886000675)) (node (lf 13356253318) (lf 16443179016) (lf 13356253318) (lf 13356253318)) (node (lf 1007715) (lf 122052099571720) (lf 1007715) (lf 1007715))) (node (node (lf 9887652997285959254020) (lf 14630838362) (lf 8560289140584953397286) (lf 9887652997285959254020)) (node (lf 26941055131661) (lf 116560447045686) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107603027) (lf 1103509462390210586) (lf 6107603027) (lf 6107603027)) (node (lf 3547567) (lf 7969786150348663422988) (lf 3547567) (lf 3547567))) (node (node (lf 954848892909928580) (lf 1117009265149542484) (lf 1044946171204337738) (lf 954848892909928580)) (node (lf 105015777091751) (lf 7379562420672666271798) (lf 105015777091751) (lf 105015777091751)) (node (lf 1117015867454554312) (lf 134703328395332) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3244337) (lf 8191246162823429537812) (lf 3244337) (lf 3244337))) (node (node (lf 103914386186381) (lf 864776897207730204) (lf 103914386186381) (lf 103914386186381)) (node (lf 1441187619047604256) (lf 8265096218100487585864) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123709890961569) (lf 738678302235164680) (lf 123709890961569) (lf 123709890961569)) (node (lf 3342687) (lf 6494019610548032061466) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1335443) (lf 94567328481320) (lf 891813892295540772) (lf 1335443)) (node (lf 125905692565667) (lf 102266124582956) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166948361) (lf 1103473177566429196) (lf 48933166948361) (lf 48933166948361)) (node (lf 1108019663920054450) (lf 7453151215494289850380) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 81605370723245044590002182) (lf 16644137080) (lf 7969849220534656024624) (lf 81605370723245044590002182)) (node (lf 97318390243469) (lf 12483117114) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933972254741) (lf 134702523777060) (lf 48933972254741) (lf 48933972254741)) (node (lf 3244303) (lf 675621313334919188) (lf 3244303) (lf 3244303))) (node (node (lf 14563860629) (lf 123154631311456) (lf 14563860629) (lf 14563860629)) (node (lf 136352328261814) (lf 9150539923744552026166) (lf 136352328261814) (lf 136352328261814)) (node (lf 999920078253867210) (lf 1103509466550960216) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3408193) (lf 720658409120333846) (lf 3408193) (lf 3408193))) (node (node (lf 6375612447) (lf 1116978477548617756) (lf 6375612447) (lf 6375612447)) (node (lf 869298094524989600) (lf 1026930673049174088) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 107598678076773038304280644) (lf 90165322481672) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3457383) (lf 909811792493494298) (lf 3457383) (lf 3457383)))) (node (node (node (lf 13221601413) (lf 123154631229480) (lf 828755801064947750) (lf 13221601413)) (node (lf 88859811120682653817520134) (lf 9150404810258172526636) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 1103486372243030036) (lf 1663051) (lf 1663051)) (node (lf 16712130743) (lf 7305604284502109274124) (lf 16712130743) (lf 16712130743))) (node (node (lf 5436088337) (lf 954865384912748602) (lf 972886383511928902) (lf 5436088337)) (node (lf 35737416605737) (lf 13422608456) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232775721031) (lf 134701315129382) (lf 52232775721031) (lf 52232775721031)) (node (lf 3244315) (lf 7969714097152671875092) (lf 3244315) (lf 3244315))) (node (node (lf 85232590831888008332066826) (lf 85768752398364) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 855787295844155546) (lf 8412580091001303466042) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15101305045) (lf 747678904554258440) (lf 15101305045) (lf 15101305045)) (node (lf 3457353) (lf 891813891356016662) (lf 3457353) (lf 3457353))) (node (node (lf 14966841503) (lf 12482723880) (lf 14966841503) (lf 14966841503)) (node (lf 1613893) (lf 9150593983432754987092) (lf 1613893) (lf 1613893)) (node (lf 13208400238713586335782) (lf 891806189405683720) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3375481) (lf 7969741125347505913888) (lf 3375481) (lf 3375481)))) (node (node (node (lf 9740205152082650513412) (lf 12214255627) (lf 999900283486847014) (lf 9740205152082650513412)) (node (lf 57727112224777) (lf 8043735273822407524396) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436465227) (lf 1103492969447112726) (lf 5436465227) (lf 5436465227)) (node (lf 893021) (lf 7305649320498383061004) (lf 893021) (lf 893021))) (node (node (lf 14161207443) (lf 981894679258415176) (lf 8191246189211708604484) (lf 14161207443)) (node (lf 12282388643) (lf 123159932829786) (lf 12282388643) (lf 12282388643)) (node (lf 66526426882121) (lf 1103500667773452336) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162407) (lf 765693305882492948) (lf 3162407) (lf 3162407))) (node (node (lf 18143888236565) (lf 125354795368476) (lf 18143888236565) (lf 18143888236565)) (node (lf 11732417495893667069982) (lf 900825485436059712) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123160269373598) (lf 891795194289242120) (lf 123160269373598) (lf 123160269373598)) (node (lf 3359063) (lf 720660608143589402) (lf 3359063) (lf 3359063))) (node (node (lf 15100813471) (lf 864793387331960872) (lf 15100813471) (lf 15100813471)) (node (lf 14295801989) (lf 1117012562409209946) (lf 14295801989) (lf 14295801989)) (node (lf 15638241481) (lf 891817184522125320) (lf 15638241481) (lf 15638241481)) (node (lf 3383707) (lf 8191237162221244547104) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1106053) (lf 85770967367708) (lf 7010528450110397169700) (lf 1106053)) (node (lf 15235063971) (lf 136347495612456) (lf 15235063971) (lf 15235063971)) (node (lf 57729259987013) (lf 134703730999304) (lf 57729259987013) (lf 57729259987013)) (node (lf 679987) (lf 1044957166320730120) (lf 679987) (lf 679987))) (node (node (lf 11611021453) (lf 15033524320) (lf 8560081977201117233194) (lf 11611021453)) (node (lf 26941055082509) (lf 125356540198966) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107586627) (lf 134702523744288) (lf 6107586627) (lf 6107586627)) (node (lf 3227913) (lf 972878683977744396) (lf 3227913) (lf 3227913))) (node (node (lf 10256632915856606773254) (lf 125353654517846) (lf 1044957166320730192) (lf 10256632915856606773254)) (node (lf 135802102669463) (lf 864791190858891318) (lf 135802102669463) (lf 135802102669463)) (node (lf 50033349713947) (lf 134703462613062) (lf 50033349713947) (lf 50033349713947)) (node (lf 3408183) (lf 999880487445594132) (lf 3408183) (lf 3408183))) (node (node (lf 103914654638221) (lf 8412616103305648078876) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691421873) (lf 9150539933640156676168) (lf 106115691421873) (lf 106115691421873)) (node (lf 123709958062240) (lf 101165807435784) (lf 123709958062240) (lf 123709958062240)) (node (lf 3490145) (lf 7453250302382673575962) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1089541) (lf 100064618266664) (lf 1044936279626416164) (lf 1089541)) (node (lf 1026915284114751620) (lf 11543429164) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874249) (lf 1103490769752735756) (lf 57729796874249) (lf 57729796874249)) (node (lf 958549) (lf 8559955859918876213260) (lf 958549) (lf 958549))) (node (node (lf 1302667) (lf 954863185621057590) (lf 8191246178216592326704) (lf 1302667)) (node (lf 792728653582860428) (lf 12885606464) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 102762974708232082422267924) (lf 1103492970386636836) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3178773) (lf 7010456383720266088468) (lf 3178773) (lf 3178773))) (node (node (lf 12416458901) (lf 125353386098788) (lf 12416458901) (lf 12416458901)) (node (lf 11585104751532957909018) (lf 100062672371766) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1810525) (lf 720652908340805640) (lf 1810525) (lf 1810525)) (node (lf 3522881) (lf 8560027923010472411158) (lf 3522881) (lf 3522881))) (node (node (lf 4228112407) (lf 981870487788011548) (lf 4228112407) (lf 4228112407)) (node (lf 6644342851) (lf 1117002666804559944) (lf 6644342851) (lf 6644342851)) (node (lf 107598678076773038304034852) (lf 765703198936973320) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3441003) (lf 6125057710773940551712) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1105927) (lf 9329000488) (lf 828759099599880230) (lf 1105927)) (node (lf 11208507526) (lf 7379562415175108132908) (lf 11208507526) (lf 11208507526)) (node (lf 14698504387) (lf 1103500665894404116) (lf 14698504387) (lf 14698504387)) (node (lf 1693419988264583272) (lf 6051252709085342334988) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 11879587985) (lf 1008908580441292858) (lf 122058139484240) (lf 11879587985)) (node (lf 11215908654132681310224) (lf 119860995244116) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 52232641372183) (lf 1103478677137915946) (lf 52232641372183) (lf 52232641372183)) (node (lf 3440925) (lf 828752501322055700) (lf 3440925) (lf 3440925))) (node (node (lf 120407194837147) (lf 7379472334386467536924) (lf 120407194837147) (lf 120407194837147)) (node (lf 12685107373) (lf 8412616119798322495546) (lf 12685107373) (lf 12685107373)) (node (lf 14832803997) (lf 855765297221763080) (lf 14832803997) (lf 14832803997)) (node (lf 3244363) (lf 891795194960723990) (lf 3244363) (lf 3244363))) (node (node (lf 53328528793629) (lf 704552) (lf 53328528793629) (lf 53328528793629)) (node (lf 11953868501719538221060) (lf 119853881704534) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1908841) (lf 909823886718533640) (lf 1908841) (lf 1908841)) (node (lf 3473785) (lf 8560054950105794822176) (lf 3473785) (lf 3473785)))) (node (node (node (lf 221195) (lf 12483387450) (lf 8560145025396877279270) (lf 221195)) (node (lf 1400875) (lf 9150539918246993887276) (lf 1400875) (lf 1400875)) (node (lf 6375989323) (lf 1103509462121775126) (lf 6375989323) (lf 6375989323)) (node (lf 1810621) (lf 828753600296828940) (lf 1810621) (lf 1810621))) (node (node (lf 1220629) (lf 109960223309896) (lf 1044942872669454404) (lf 1220629)) (node (lf 837769598262853778) (lf 136354072559706) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 66526963769417) (lf 134703463465030) (lf 66526963769417) (lf 66526963769417)) (node (lf 3522857) (lf 891813891221798932) (lf 3522857) (lf 3522857))) (node (node (lf 18143888187405) (lf 6863008536317934354460) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691372703) (lf 8265096213702441074752) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332689952801) (lf 999881586956746760) (lf 53332689952801) (lf 53332689952801)) (node (lf 3490135) (lf 6272631660065350516762) (lf 3490135) (lf 3490135))) (node (node (lf 15100813469) (lf 981890277923356712) (lf 15100813469) (lf 15100813469)) (node (lf 1630279) (lf 1117015860944093280) (lf 1630279) (lf 1630279)) (node (lf 13355992207901063921738) (lf 891820483057057800) (lf 13355992207901063921738) (lf 13355992207901063921738)) (node (lf 100064618266635) (lf 8191246169420499304480) (lf 100064618266635) (lf 100064618266635)))))) (node (node (node (node (node (lf 90117) (lf 85771235426332) (lf 8560262115688654241824) (lf 90117)) (node (lf 15100813457) (lf 109956934729768) (lf 15100813457) (lf 15100813457)) (node (lf 56630687948871) (lf 134700240912392) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315742765) (lf 909835981346619400) (lf 7315742765) (lf 7315742765))) (node (node (lf 1400971) (lf 13422362635) (lf 8560181054193896308774) (lf 1400971)) (node (lf 102815948431523) (lf 1026915279886385196) (lf 102815948431523) (lf 102815948431523)) (node (lf 12396644407632502259728) (lf 1103475377529241626) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16510599358) (lf 7010528436916257636364) (lf 16510599358) (lf 16510599358))) (node (node (lf 1243039678052057092) (lf 981901276328181844) (lf 972886377069412422) (lf 1243039678052057092)) (node (lf 34638307581975) (lf 15301656676) (lf 34638307581975) (lf 34638307581975)) (node (lf 136903762026697) (lf 134705745166440) (lf 136903762026697) (lf 136903762026697)) (node (lf 3309867) (lf 855765298430066708) (lf 3309867) (lf 3309867))) (node (node (lf 88521223397525) (lf 8412535038512355262492) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819325087) (lf 8412724209487914467392) (lf 12819325087) (lf 12819325087)) (node (lf 12986944728738600517664) (lf 765696601867108360) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3440987) (lf 7969732114849716273178) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1138823) (lf 1026906486007955484) (lf 7010555471708161441828) (lf 1138823)) (node (lf 15235113123) (lf 123152416636968) (lf 15235113123) (lf 15235113123)) (node (lf 57730333745223) (lf 666609718516678668) (lf 57730333745223) (lf 57730333745223)) (node (lf 2007219) (lf 6124985642184786214924) (lf 2007219) (lf 2007219))) (node (node (lf 139275) (lf 835595) (lf 7969885246033140170794) (lf 139275)) (node (lf 97318390292645) (lf 109963645616186) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569923) (lf 1103500666699710496) (lf 14698569923) (lf 14698569923)) (node (lf 3195149) (lf 972854491232206860) (lf 3195149) (lf 3195149))) (node (node (lf 10671546515) (lf 1008926172627337306) (lf 10671546515) (lf 10671546515)) (node (lf 9076626847213796245654) (lf 8412616117599299239990) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610379350227) (lf 1103509465343000646) (lf 122610379350227) (lf 122610379350227)) (node (lf 3473723) (lf 6272586621870053474326) (lf 3473723) (lf 3473723))) (node (node (lf 8117414157133615939724) (lf 8043735265026314502172) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115557171361) (lf 8412697192288196706376) (lf 106115557171361) (lf 106115557171361)) (node (lf 7181492323) (lf 999887084514967560) (lf 7181492323) (lf 7181492323)) (node (lf 3424613) (lf 101165405175834) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1409392645) (lf 109960223064104) (lf 8191246171619522560036) (lf 1409392645)) (node (lf 30239724216359) (lf 11543593004) (lf 30239724216359) (lf 30239724216359)) (node (lf 128106595147973) (lf 1103464382010146836) (lf 128106595147973) (lf 128106595147973)) (node (lf 8121147495) (lf 8559964867118130970636) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214731789) (lf 1008906381149601846) (lf 891817192172601406) (lf 2214731789)) (node (lf 3288719399) (lf 12885770304) (lf 3288719399) (lf 3288719399)) (node (lf 121510599237829) (lf 1103478676869480486) (lf 121510599237829) (lf 121510599237829)) (node (lf 3211543) (lf 6051252713483388846100) (lf 3211543) (lf 3211543))) (node (node (lf 118757994446996) (lf 10469310492) (lf 118757994446996) (lf 118757994446996)) (node (lf 103916399648923) (lf 1008906378935009334) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510321693) (lf 855760899175186440) (lf 6510321693) (lf 6510321693)) (node (lf 3342661) (lf 8191102048734865047574) (lf 3342661) (lf 3342661))) (node (node (lf 12819112095) (lf 1026906484061798428) (lf 12819112095) (lf 12819112095)) (node (lf 15235326147) (lf 116555346788436) (lf 15235326147) (lf 15235326147)) (node (lf 1099005867797004484) (lf 91264834125832) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3359091) (lf 7969732118148251156512) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1237127) (lf 837764098019508268) (lf 8560081975002093977638) (lf 1237127)) (node (lf 22542605918217) (lf 900814489246040108) (lf 22542605918217) (lf 22542605918217)) (node (lf 14832672909) (lf 1103473178237517846) (lf 14832672909) (lf 14832672909)) (node (lf 1121531563521933496) (lf 7305631306099873546252) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1812127763) (lf 105562176667712) (lf 891817185193279550) (lf 1812127763)) (node (lf 105564995944592) (lf 136353669906516) (lf 105564995944592) (lf 105564995944592)) (node (lf 103367511432038939215052822) (lf 1103500667370799146) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3211553) (lf 6494001592850987663380) (lf 3211553) (lf 3211553))) (node (node (lf 120409073868947) (lf 102265050841116) (lf 120409073868947) (lf 120409073868947)) (node (lf 864795044787617948) (lf 8412724206189379584058) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 53332690001951) (lf 972858889278226440) (lf 53332690001951) (lf 53332690001951)) (node (lf 3260753) (lf 8560289131788860375062) (lf 3260753) (lf 3260753))) (node (node (lf 10625612834976808796176) (lf 868392) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 125908377182403) (lf 1117018059967332438) (lf 125908377182403) (lf 125908377182403)) (node (lf 66527500754985) (lf 107764488110088) (lf 66527500754985) (lf 66527500754985)) (node (lf 3375485) (lf 891813892027105312) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 155659) (lf 10470121500) (lf 828753601907441700) (lf 155659)) (node (lf 1335331) (lf 1117002666804314152) (lf 1335331) (lf 1335331)) (node (lf 109964519030918) (lf 134701314785288) (lf 109964519030918) (lf 109964519030918)) (node (lf 1007735) (lf 1044943972181000200) (lf 1007735) (lf 1007735))) (node (node (lf 80999653353768227677749252) (lf 1106006) (lf 999890383050244134) (lf 80999653353768227677749252)) (node (lf 102266058326154) (lf 102266795671606) (lf 102266058326154) (lf 102266058326154)) (node (lf 1513262256791027728) (lf 1103490770692259866) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 3285391) (lf 8560054939110678544396) (lf 3285391) (lf 3285391))) (node (node (lf 14295474325) (lf 116557293109332) (lf 8560262136579375169606) (lf 14295474325)) (node (lf 11437512780695877238806) (lf 16643981414) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101272265) (lf 1103500668712976446) (lf 15101272265) (lf 15101272265)) (node (lf 3522861) (lf 7453376399873705295892) (lf 3522861) (lf 3522861))) (node (node (lf 86322065875085) (lf 837755299443458076) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356162593) (lf 105560230641728) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025212121) (lf 84667764260872) (lf 123710025212121) (lf 123710025212121)) (node (lf 3178845) (lf 7305658335394219212826) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1204363) (lf 85771235967004) (lf 8560081973902582349860) (lf 1204363)) (node (lf 10773096719422698307588) (lf 136347495743528) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 57729796874309) (lf 1103466580496564236) (lf 57729796874309) (lf 57729796874309)) (node (lf 1859795) (lf 7010429357724455305228) (lf 1859795) (lf 1859795))) (node (node (lf 385055) (lf 1138794) (lf 972878686393663536) (lf 385055)) (node (lf 95119232770189) (lf 123157785346106) (lf 95119232770189) (lf 95119232770189)) (node (lf 51132995625029) (lf 1103475378200330276) (lf 51132995625029) (lf 51132995625029)) (node (lf 3326221) (lf 5682272796012252938260) (lf 3326221) (lf 3326221))) (node (node (lf 819742003734659206) (lf 1026943869403299936) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 136902151184567) (lf 8412670160794827784246) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245066955) (lf 134705073340496) (lf 122610245066955) (lf 122610245066955)) (node (lf 3309887) (lf 8559982887014198624278) (lf 3309887) (lf 3309887))) (node (node (lf 2214846491) (lf 981870486714236956) (lf 2214846491) (lf 2214846491)) (node (lf 869299194305118368) (lf 8412724213885960978504) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 125359560868002) (lf 792723697592205320) (lf 125359560868002) (lf 125359560868002)) (node (lf 3359079) (lf 891797393983979546) (lf 3359079) (lf 3359079)))) (node (node (node (lf 4630814725) (lf 9060401192) (lf 8560262117887677497380) (lf 4630814725)) (node (lf 56628540203047) (lf 819749695953223724) (lf 56628540203047) (lf 56628540203047)) (node (lf 127556839325892) (lf 1103473178103300116) (lf 127556839325892) (lf 127556839325892)) (node (lf 7986798647) (lf 6493947545257412608012) (lf 7986798647) (lf 7986798647))) (node (node (lf 3288473609) (lf 100064887095350) (lf 1044942878038360132) (lf 3288473609)) (node (lf 4228243495) (lf 119860189937736) (lf 4228243495) (lf 4228243495)) (node (lf 9003002018649834406036) (lf 1103486373450989606) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3326231) (lf 7231844334202947633172) (lf 3326231) (lf 3326231))) (node (node (lf 1269787) (lf 954848888546983964) (lf 1269787) (lf 1269787)) (node (lf 102816351084699) (lf 1116992771199909942) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832853205) (lf 693635708220506120) (lf 14832853205) (lf 14832853205)) (node (lf 3293511) (lf 8560054944608236683286) (lf 3293511) (lf 3293511))) (node (node (lf 14966579355) (lf 94563771711528) (lf 14966579355) (lf 14966579355)) (node (lf 14161633475) (lf 981901274113589332) (lf 14161633475) (lf 14161633475)) (node (lf 57731273482311) (lf 792726996127137800) (lf 57731273482311) (lf 57731273482311)) (node (lf 3506547) (lf 828753601639006240) (lf 3506547) (lf 3506547)))) (node (node (node (lf 9740061023700435124228) (lf 1116987274916986924) (lf 909828290939273254) (lf 9740061023700435124228)) (node (lf 57727112241161) (lf 900814490319781932) (lf 57727112241161) (lf 57727112241161)) (node (lf 14765605004) (lf 1103486372377247766) (lf 14765605004) (lf 14765605004)) (node (lf 1007707) (lf 6272631652368769122316) (lf 1007707) (lf 1007707))) (node (node (lf 14161191059) (lf 105562445234240) (lf 1044939574134571070) (lf 14161191059)) (node (lf 3959840803) (lf 835670) (lf 3959840803) (lf 3959840803)) (node (lf 66526426882133) (lf 1103490772168654896) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195173) (lf 8560036929110215540756) (lf 3195173) (lf 3195173))) (node (node (lf 8043618171440365453450) (lf 10469687324) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 34638576148527) (lf 900825484362317888) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101321435) (lf 765694402843820040) (lf 15101321435) (lf 15101321435)) (node (lf 3424597) (lf 7010483408616565243930) (lf 3424597) (lf 3424597))) (node (node (lf 106113677910173) (lf 1008906378532012072) (lf 106113677910173) (lf 106113677910173)) (node (lf 125908377215173) (lf 1008926170412744794) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731139051561) (lf 118759604551688) (lf 57731139051561) (lf 57731139051561)) (node (lf 3473789) (lf 7305793446681575456800) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 548883) (lf 864776899422322716) (lf 8191102056431446442020) (lf 548883)) (node (lf 11208532131) (lf 1117009263874179112) (lf 11208532131) (lf 11208532131)) (node (lf 1646665) (lf 134702925594632) (lf 1646665) (lf 1646665)) (node (lf 1007699) (lf 127550328799240) (lf 1007699) (lf 1007699))) (node (node (lf 9731940485) (lf 14630469643) (lf 7010555475006696325162) (lf 9731940485)) (node (lf 24741897609229) (lf 12214517814) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107619411) (lf 1103472079396962336) (lf 6107619411) (lf 6107619411)) (node (lf 3383707) (lf 8560081960708442816524) (lf 3383707) (lf 3383707))) (node (node (lf 1237015) (lf 119855827861590) (lf 8560262138778398425162) (lf 1237015)) (node (lf 105015777091735) (lf 7822284278442500816950) (lf 105015777091735) (lf 105015777091735)) (node (lf 1794139) (lf 1103500669115629636) (lf 1794139) (lf 1794139)) (node (lf 3309873) (lf 8560181044298291658772) (lf 3309873) (lf 3309873))) (node (node (lf 121506572230797) (lf 7822320292945868685340) (lf 121506572230797) (lf 121506572230797)) (node (lf 1441187619047604256) (lf 8412670170690432434248) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123709958095064) (lf 747685501624123400) (lf 123709958095064) (lf 123709958095064)) (node (lf 3375457) (lf 828755800259641370) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1597587) (lf 1105960) (lf 101166076264484) (lf 1597587)) (node (lf 125905692565637) (lf 105564659515436) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259970569) (lf 134702523580428) (lf 57729259970569) (lf 57729259970569)) (node (lf 2007157) (lf 666609716033650700) (lf 2007157) (lf 2007157))) (node (node (lf 1187979) (lf 837769595577647158) (lf 7305793455477668479024) (lf 1187979)) (node (lf 103915728511117) (lf 136351925076026) (lf 103915728511117) (lf 103915728511117)) (node (lf 51132995510293) (lf 1103486373316771876) (lf 51132995510293) (lf 51132995510293)) (node (lf 3260687) (lf 6051225691885624573972) (lf 3260687) (lf 3260687))) (node (node (lf 12416458903) (lf 1117015861950873696) (lf 12416458903) (lf 12416458903)) (node (lf 1531963) (lf 981884780365398070) (lf 1531963) (lf 1531963)) (node (lf 999920078253867162) (lf 666609712007053320) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3440961) (lf 6272631657866327261206) (lf 3440961) (lf 3440961))) (node (node (lf 2080595991) (lf 8265123215508996046876) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 1026930673317609544) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304280612) (lf 972867685371379720) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3539303) (lf 1044919782925271066) (lf 3539303) (lf 3539303)))) (node (node (node (lf 11074183301) (lf 125353386082344) (lf 7010528451209908797478) (lf 11074183301)) (node (lf 88859811120685952419553286) (lf 7084387488397454164012) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 58829979639883) (lf 1103489670777962516) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023607) (lf 693631313797922828) (lf 2023607) (lf 2023607))) (node (node (lf 5436219409) (lf 102263641784378) (lf 999907981276201030) (lf 5436219409)) (node (lf 35737416572945) (lf 13422641224) (lf 35737416572945) (lf 35737416572945)) (node (lf 52232775720983) (lf 1103500667102363686) (lf 52232775720983) (lf 52232775720983)) (node (lf 3277083) (lf 8191075026037589147668) (lf 3277083) (lf 3277083))) (node (node (lf 85232590957988797898440714) (lf 85769020833820) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 846779546229620890) (lf 7822320309438543102010) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1843421) (lf 765693303332175880) (lf 1843421) (lf 1843421)) (node (lf 3490121) (lf 101165136740374) (lf 3490121) (lf 3490121))) (node (node (lf 8191210140627843104918) (lf 12885426216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 55531042021443) (lf 1026937270387376212) (lf 55531042021443) (lf 55531042021443)) (node (lf 108203214755541699262988326) (lf 1044928579017981960) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3408249) (lf 8191102054232423186464) (lf 3408249) (lf 3408249)))) (node (node (node (lf 9740205152083120300038) (lf 12214951990) (lf 1044936279760633894) (lf 9740205152083120300038)) (node (lf 57727649128457) (lf 8265096202707324796972) (lf 57727649128457) (lf 57727649128457)) (node (lf 5436465223) (lf 134700241387542) (lf 5436465223) (lf 5436465223)) (node (lf 1711434936395595868) (lf 7969732107153134878732) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 12013756563) (lf 1008916276754251848) (lf 8560181070686570725444) (lf 12013756563)) (node (lf 12282388627) (lf 125358956118106) (lf 12282388627) (lf 12282388627)) (node (lf 53332287332425) (lf 1103503966308384816) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227943) (lf 7969759133148945661972) (lf 3227943) (lf 3227943))) (node (node (lf 18143888236557) (lf 10469818396) (lf 18143888236557) (lf 18143888236557)) (node (lf 11732412989545260630046) (lf 9150485886046581620800) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1843297) (lf 909809593067159560) (lf 1843297) (lf 1843297)) (node (lf 3408215) (lf 7969714100451206758426) (lf 3408215) (lf 3408215))) (node (node (lf 123708011454623) (lf 900822184887795752) (lf 123708011454623) (lf 123708011454623)) (node (lf 15369543813) (lf 1117012562409242714) (lf 15369543813) (lf 15369543813)) (node (lf 136904835899593) (lf 104458973855752) (lf 136904835899593) (lf 136904835899593)) (node (lf 85770966892555) (lf 8560172043696106668064) (lf 85770966892555) (lf 85770966892555))))) (node (node (node (node (lf 1138821) (lf 981870489734168604) (lf 7305676355290286866468) (lf 1138821)) (node (lf 11476983971) (lf 1008926169741606952) (lf 11476983971) (lf 11476983971)) (node (lf 40136939708425) (lf 16442327048) (lf 40136939708425) (lf 40136939708425)) (node (lf 111830139851395718072385586) (lf 5534689831825006821388) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10537246853) (lf 15301927012) (lf 891813892698193962) (lf 10537246853)) (node (lf 11068262641749675245580) (lf 12214648886) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6107586579) (lf 1103486373048336416) (lf 6107586579) (lf 6107586579)) (node (lf 3260681) (lf 8560145011103226118156) (lf 3260681) (lf 3260681))) (node (node (lf 10256777031044682629126) (lf 9060532310) (lf 8560289168072744091736) (lf 10256777031044682629126)) (node (lf 135802505322663) (lf 9150449851752004452406) (lf 135802505322663) (lf 135802505322663)) (node (lf 104576584825608357357961290) (lf 972886379015635014) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3473719) (lf 1044916484390387732) (lf 3473719) (lf 3473719))) (node (node (lf 103914386137229) (lf 900805694226759708) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115691389105) (lf 1008916274136924232) (lf 106115691389105) (lf 106115691389105)) (node (lf 123709823844512) (lf 882793492458504200) (lf 123709823844512) (lf 123709823844512)) (node (lf 3514795) (lf 765696604417376282) (lf 3514795) (lf 3514795)))) (node (node (node (lf 872488965) (lf 100059182333963) (lf 7305766427282834440228) (lf 872488965)) (node (lf 125355399856260) (lf 119858310889516) (lf 125355399856260) (lf 125355399856260)) (node (lf 57730333745161) (lf 134699570298892) (lf 57730333745161) (lf 57730333745161)) (node (lf 2040053) (lf 5682272791614206427148) (lf 2040053) (lf 2040053))) (node (node (lf 1302663) (lf 954863185889493046) (lf 8560181059691454447664) (lf 1302663)) (node (lf 846773498580123788) (lf 119859653066816) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 102762974726248130400518164) (lf 134701180911652) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3195157) (lf 7231817312605183361044) (lf 3195157) (lf 3195157))) (node (node (lf 14563942549) (lf 125353654567012) (lf 14563942549) (lf 14563942549)) (node (lf 11585104751532957843482) (lf 1116992771199778870) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6510321755) (lf 738667307118723080) (lf 6510321755) (lf 6510321755)) (node (lf 3547567) (lf 6272640665065582018582) (lf 3547567) (lf 3547567))) (node (node (lf 6375596055) (lf 9150566931048665137180) (lf 6375596055) (lf 6375596055)) (node (lf 5033746499) (lf 1117002666804592712) (lf 5033746499) (lf 5033746499)) (node (lf 128108474425541) (lf 792724797103849480) (lf 128108474425541) (lf 128108474425541)) (node (lf 3457387) (lf 6272631663363885400096) (lf 3457387) (lf 3457387)))) (node (node (node (lf 73735) (lf 136348502523944) (lf 7010555472807673069606) (lf 73735)) (node (lf 100066766635142) (lf 864785692227010604) (lf 100066766635142) (lf 100066766635142)) (node (lf 119860392116362) (lf 1103509461987557396) (lf 119860392116362) (lf 119860392116362)) (node (lf 1693419988264583256) (lf 6125039685380314759180) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 96767761850508) (lf 1026922978950807610) (lf 127555697705040) (lf 96767761850508)) (node (lf 106114751766673) (lf 123159530176596) (lf 106114751766673) (lf 106114751766673)) (node (lf 65426780905495) (lf 134702523826218) (lf 65426780905495) (lf 65426780905495)) (node (lf 3473693) (lf 7305649324896429572116) (lf 3473693) (lf 3473693))) (node (node (lf 102814874558611) (lf 8412490002516081475612) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685107357) (lf 900822186901176378) (lf 12685107357) (lf 12685107357)) (node (lf 1810589) (lf 882786895388639240) (lf 1810589) (lf 1810589)) (node (lf 3342667) (lf 7969885235038023893014) (lf 3342667) (lf 3342667))) (node (node (lf 53330676293663) (lf 14630469672) (lf 53330676293663) (lf 53330676293663)) (node (lf 11953940559313576148996) (lf 1117012562409111638) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66527500755045) (lf 96762392346632) (lf 66527500755045) (lf 66527500755045)) (node (lf 3506553) (lf 828759099197227040) (lf 3506553) (lf 3506553)))) (node (node (node (lf 352267) (lf 12886007872) (lf 7305793449980110340134) (lf 352267)) (node (lf 58827831877675) (lf 1026915279752052780) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989319) (lf 1103469879971020826) (lf 6375989319) (lf 6375989319)) (node (lf 16376365244) (lf 7010510422517748121612) (lf 16376365244) (lf 16376365244))) (node (node (lf 46731190509587) (lf 109960491745352) (lf 8191327254005001420868) (lf 46731190509587)) (node (lf 1499191) (lf 125359358771296) (lf 1499191) (lf 1499191)) (node (lf 12691792317210438565960) (lf 134703731900490) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3162411) (lf 101165002522644) (lf 3162411) (lf 3162411))) (node (node (lf 10478164982626875818004) (lf 7379517370382741323804) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12953575607) (lf 9150539929242110165056) (lf 12953575607) (lf 12953575607)) (node (lf 53332555800609) (lf 1044917583901540360) (lf 53332555800609) (lf 53332555800609)) (node (lf 3178841) (lf 6493992588950267789338) (lf 3178841) (lf 3178841))) (node (node (lf 106113677893777) (lf 105559961894952) (lf 106113677893777) (lf 106113677893777)) (node (lf 47833655337027) (lf 1117018059967348836) (lf 47833655337027) (lf 47833655337027)) (node (lf 13355992207901063921706) (lf 107757508788232) (lf 13355992207901063921706) (lf 13355992207901063921706)) (node (lf 9060401163) (lf 8560181050895361425440) (lf 9060401163) (lf 9060401163)))))) (node (node (node (node (node (lf 155653) (lf 774704906874748956) (lf 8560289137286418513952) (lf 155653)) (node (lf 15101075617) (lf 1008916274136809512) (lf 15101075617) (lf 15101075617)) (node (lf 98530627489893313900199942) (lf 134700509380616) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315693613) (lf 108857020432392) (lf 7315693613) (lf 7315693613))) (node (node (lf 1663115) (lf 13422911560) (lf 7969903258232626429990) (lf 1663115)) (node (lf 837764100167843978) (lf 9150611975841031946284) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1513254010252492816) (lf 134702523695130) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 3162371) (lf 7453250294686092181516) (lf 3162371) (lf 3162371))) (node (node (lf 10537312403) (lf 1008922873824018516) (lf 999907975236288582) (lf 10537312403)) (node (lf 65425170161703) (lf 15301689444) (lf 65425170161703) (lf 65425170161703)) (node (lf 14564368585) (lf 1103490773108179006) (lf 14564368585) (lf 14564368585)) (node (lf 3375405) (lf 7305793440084505690132) (lf 3375405) (lf 3375405))) (node (node (lf 88521223397517) (lf 9150404801462079504412) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819292319) (lf 1008911876761583680) (lf 12819292319) (lf 12819292319)) (node (lf 12986944728738600452128) (lf 101165404733448) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3473755) (lf 8560027925209495666714) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1204359) (lf 85770967498780) (lf 7305703376888051138596) (lf 1204359)) (node (lf 8338730055520019054755) (lf 1117015860944044072) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933166964745) (lf 1103463281961631756) (lf 48933166964745) (lf 48933166964745)) (node (lf 2023651) (lf 6272559594774731063308) (lf 2023651) (lf 2023651))) (node (node (lf 253969) (lf 868359) (lf 8560181056392919564330) (lf 253969)) (node (lf 103915728511147) (lf 116560715481146) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698569875) (lf 1103503965234642976) (lf 14698569875) (lf 14698569875)) (node (lf 3244301) (lf 1044912086343876620) (lf 3244301) (lf 3244301))) (node (node (lf 12282159251) (lf 1026940571136852058) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651826838) (lf 900819987877920822) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610379350171) (lf 134703731048522) (lf 122610379350171) (lf 122610379350171)) (node (lf 3522875) (lf 828747003898052630) (lf 3522875) (lf 3522875))) (node (node (lf 8117414155484147122316) (lf 8265096193911231774748) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115557105825) (lf 981894676775387208) (lf 106115557105825) (lf 106115557105825)) (node (lf 6913024035) (lf 1044923081459761160) (lf 6913024035) (lf 6913024035)) (node (lf 3457381) (lf 7305793443383040573466) (lf 3457381) (lf 3457381)))) (node (node (node (lf 2483134469) (lf 109960491499560) (lf 8560181053094384680996) (lf 2483134469)) (node (lf 56628003282983) (lf 136350985551916) (lf 56628003282983) (lf 56628003282983)) (node (lf 128107668906183) (lf 1103466581033435156) (lf 128107668906183) (lf 128107668906183)) (node (lf 8121147479) (lf 6051225687487578062860) (lf 8121147479) (lf 8121147479))) (node (node (lf 3288473613) (lf 1008906381418037302) (lf 891820490707484740) (lf 3288473613)) (node (lf 4228259887) (lf 136352327729216) (lf 4228259887) (lf 4228259887)) (node (lf 119311307415701) (lf 101166210785318) (lf 119311307415701) (lf 119311307415701)) (node (lf 3227927) (lf 6125039689778361270292) (lf 3227927) (lf 3227927))) (node (node (lf 118759605059732) (lf 819740897712603164) (lf 118759605059732) (lf 118759605059732)) (node (lf 103916399583387) (lf 9150593966940080570422) (lf 103916399583387) (lf 103916399583387)) (node (lf 6241820701) (lf 891789696731021320) (lf 6241820701) (lf 6241820701)) (node (lf 3162439) (lf 8560036930209727168534) (lf 3162439) (lf 3162439))) (node (node (lf 14966595743) (lf 11543085096) (lf 14966595743) (lf 14966595743)) (node (lf 13624729795) (lf 1117009263874195540) (lf 13624729795) (lf 13624729795)) (node (lf 1099005867797004452) (lf 972868784883023880) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3391859) (lf 8560027928508030550048) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1368199) (lf 900814488306286599) (lf 855785095410728998) (lf 1368199)) (node (lf 57727112241189) (lf 8043681230626878980140) (lf 57727112241189) (lf 57727112241189)) (node (lf 14765605060) (lf 1103475377260806166) (lf 14765605060) (lf 14765605060)) (node (lf 1121531563521802424) (lf 720652911562194956) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10134659219) (lf 1008911878707740736) (lf 7969885257028256448574) (lf 10134659219)) (node (lf 1466419) (lf 14630469718) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 1103509463463952426) (lf 1777753) (lf 1777753)) (node (lf 3244321) (lf 828753600833699860) (lf 3244321) (lf 3244321))) (node (node (lf 6862900449933387776138) (lf 105563585773596) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1564735) (lf 1026922976736215098) (lf 1564735) (lf 1564735)) (node (lf 105784551419033653416149022) (lf 999880487445102600) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3342673) (lf 6051252716781923729434) (lf 3342673) (lf 3342673))) (node (node (lf 10625756950164884652048) (lf 16643981352) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14295834821) (lf 136347495743574) (lf 14295834821) (lf 14295834821)) (node (lf 57731273269289) (lf 108863999754248) (lf 57731273269289) (lf 57731273269289)) (node (lf 3391869) (lf 101165807829024) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 286731) (lf 819740903148535836) (lf 7305658340891777351716) (lf 286731)) (node (lf 2617548835) (lf 116554004594728) (lf 2617548835) (lf 2617548835)) (node (lf 109964519030918) (lf 134701583253512) (lf 109964519030918) (lf 109964519030918)) (node (lf 974947) (lf 972888576092618760) (lf 974947) (lf 974947))) (node (node (lf 9887580933094851559428) (lf 704523) (lf 1044926379995037734) (lf 9887580933094851559428)) (node (lf 1417261) (lf 105565330604086) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 134700509823002) (lf 1728595) (lf 1728595)) (node (lf 3318163) (lf 7010555458514021908492) (lf 3318163) (lf 3318163))) (node (node (lf 14295408773) (lf 116557561544788) (lf 8560289158177139441734) (lf 14295408773)) (node (lf 101717107957927) (lf 16643981418) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711950553) (lf 1103509464806129726) (lf 16711950553) (lf 16711950553)) (node (lf 3178801) (lf 891794095449096212) (lf 3178801) (lf 3178801))) (node (node (lf 103914386186389) (lf 7379562406379015110684) (lf 103914386186389) (lf 103914386186389)) (node (lf 175926223028272) (lf 954873077937373256) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025212065) (lf 972862187813158920) (lf 123710025212065) (lf 123710025212065)) (node (lf 3162463) (lf 747682205907861530) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1335435) (lf 1116978478555529244) (lf 855785095276511268) (lf 1335435)) (node (lf 88255274378863047984037892) (lf 136347495776296) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535120437257) (lf 1103469879031496716) (lf 44535120437257) (lf 44535120437257)) (node (lf 1859763) (lf 7231790286609372577804) (lf 1859763) (lf 1859763))) (node (node (lf 647199) (lf 16644104312) (lf 1044936280431722544) (lf 647199)) (node (lf 103915460059277) (lf 125356808634426) (lf 103915460059277) (lf 103915460059277)) (node (lf 46734814781461) (lf 1103478676735262756) (lf 46734814781461) (lf 46734814781461)) (node (lf 3162383) (lf 6124994653782087483412) (lf 3162383) (lf 3162383))) (node (node (lf 10805764245) (lf 1026943869671735392) (lf 10805764245) (lf 10805764245)) (node (lf 16711622839) (lf 954863183406465078) (lf 16711622839) (lf 16711622839)) (node (lf 122610245066907) (lf 134705744511056) (lf 122610245066907) (lf 122610245066907)) (node (lf 3350935) (lf 6125039690877872898070) (lf 3350935) (lf 3350935))) (node (node (lf 2214846487) (lf 1008892084881113116) (lf 2214846487) (lf 2214846487)) (node (lf 869299194305052832) (lf 1008916274539659336) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1876069) (lf 101166075904008) (lf 1876069) (lf 1876069)) (node (lf 3408231) (lf 7969885237237047148570) (lf 3408231) (lf 3408231)))) (node (node (node (lf 10000375941) (lf 119856096297000) (lf 8560289139485441769508) (lf 10000375941)) (node (lf 88858040197222780681601030) (lf 8412535047308448284716) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127557845983430) (lf 1103475377126588436) (lf 127557845983430) (lf 127557845983430)) (node (lf 7986667575) (lf 7010456379322219577356) (lf 7986667575) (lf 7986667575))) (node (node (lf 5435957257) (lf 100064887128118) (lf 909835988728627270) (lf 5435957257)) (node (lf 1450033) (lf 123158724870216) (lf 1450033) (lf 1450033)) (node (lf 9003002017000365523092) (lf 1103490771497566246) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3162395) (lf 7305631310497920057364) (lf 3162395) (lf 3162395))) (node (node (lf 50031738724379) (lf 1008892084880736284) (lf 50031738724379) (lf 50031738724379)) (node (lf 855787295844221098) (lf 7379562422871689527354) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1810651) (lf 720657306387382280) (lf 1810651) (lf 1810651)) (node (lf 3342663) (lf 7305703369191469744150) (lf 3342663) (lf 3342663))) (node (node (lf 12819095703) (lf 1026915279751708712) (lf 12819095703) (lf 12819095703)) (node (lf 15235375299) (lf 9150566961834990714964) (lf 15235375299) (lf 15235375299)) (node (lf 57731273252903) (lf 101166478606344) (lf 57731273252903) (lf 57731273252903)) (node (lf 3539315) (lf 7305658338692754096160) (lf 3539315) (lf 3539315)))) (node (node (node (lf 9740205138888510980100) (lf 12214255623) (lf 101166210482214) (lf 9740205138888510980100)) (node (lf 26940786647049) (lf 900814490588217388) (lf 26940786647049) (lf 26940786647049)) (node (lf 120959836651660) (lf 1103489670912180246) (lf 120959836651660) (lf 120959836651660)) (node (lf 1007675) (lf 828752500785184780) (lf 1007675) (lf 1007675))) (node (node (lf 10403111059) (lf 954873081225707592) (lf 891820483728162884) (lf 10403111059)) (node (lf 3959840787) (lf 868438) (lf 3959840787) (lf 3959840787)) (node (lf 53332287348809) (lf 1103492971191943216) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227941) (lf 7010528441314304147476) (lf 3227941) (lf 3227941))) (node (node (lf 8043618172539877081226) (lf 119857237147676) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 34638576148511) (lf 8265042170506912530496) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101321375) (lf 792716001010696200) (lf 15101321375) (lf 15101321375)) (node (lf 3473749) (lf 7231844337501482516506) (lf 3473749) (lf 3473749))) (node (node (lf 123705863954589) (lf 1026920777309929512) (lf 123705863954589) (lf 123705863954589)) (node (lf 125907571875973) (lf 9150593986731289870426) (lf 125907571875973) (lf 125907571875973)) (node (lf 66527500509225) (lf 122058139484168) (lf 66527500509225) (lf 66527500509225)) (node (lf 3506557) (lf 882793493264105504) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 548899) (lf 900805696709787676) (lf 8560036937906308562980) (lf 548899)) (node (lf 11476967587) (lf 123151745466408) (lf 11476967587) (lf 11476967587)) (node (lf 44535120453701) (lf 134703328296968) (lf 44535120453701) (lf 44535120453701)) (node (lf 811091) (lf 999917870841004040) (lf 811091) (lf 811091))) (node (node (lf 95118293082253) (lf 14630871130) (lf 7305703380186586021930) (lf 95118293082253)) (node (lf 59926403964965) (lf 119858981978166) (lf 59926403964965) (lf 59926403964965)) (node (lf 5839151171) (lf 1103473178908606496) (lf 5839151171) (lf 5839151171)) (node (lf 3178761) (lf 891813890684928012) (lf 3178761) (lf 3178761))) (node (node (lf 47832446984211) (lf 123154362794070) (lf 999917870841004112) (lf 47832446984211)) (node (lf 101717107859607) (lf 864791189785149494) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398212635) (lf 1103509465208782916) (lf 51133398212635) (lf 51133398212635)) (node (lf 3326257) (lf 909808493958610964) (lf 3326257) (lf 3326257))) (node (node (lf 88521223348365) (lf 8043681221830785957916) (lf 88521223348365) (lf 88521223348365)) (node (lf 175926222913568) (lf 954873079011115080) (lf 175926222913568) (lf 175926222913568)) (node (lf 1013431976714764448) (lf 765699900402040840) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3408225) (lf 7010528444612839030810) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1597603) (lf 327691) (lf 972878685588357156) (lf 1597603)) (node (lf 94569074278532) (lf 109962706092076) (lf 94569074278532) (lf 94569074278532)) (node (lf 57730333810761) (lf 1103486371706159116) (lf 57730333810761) (lf 57730333810761)) (node (lf 991349) (lf 7969660049559096819724) (lf 991349) (lf 991349))) (node (node (lf 1187975) (lf 864791193073483830) (lf 891809488611885104) (lf 1187975)) (node (lf 103915460010125) (lf 109964048269376) (lf 103915460010125) (lf 103915460010125)) (node (lf 102762974726248130400632900) (lf 1103489671851704356) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3293455) (lf 6125012668180596998164) (lf 3293455) (lf 3293455))) (node (node (lf 14563942551) (lf 1117015860944044043) (lf 14563942551) (lf 14563942551)) (node (lf 34638576050203) (lf 1008906378532274230) (lf 34638576050203) (lf 34638576050203)) (node (lf 999920078253801626) (lf 675616911396012040) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3473729) (lf 828752501456273430) (lf 3473729) (lf 3473729))) (node (node (lf 4228112411) (lf 8412697168098940895260) (lf 4228112411) (lf 4228112411)) (node (lf 5033730115) (lf 9150611991234194735176) (lf 5033730115) (lf 5033730115)) (node (lf 107598678058756990325784612) (lf 999889283538255880) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3359083) (lf 8560262112390119358490) (lf 3359083) (lf 3359083)))) (node (node (node (lf 13221666949) (lf 9060532264) (lf 765703201487142950) (lf 13221666949)) (node (lf 88859811120685952352403462) (lf 7379535393577343860780) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12175256455500754599946) (lf 1103490770289606676) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2039929) (lf 7969687071156861091852) (lf 2039929) (lf 2039929))) (node (node (lf 10805715085) (lf 102263910219834) (lf 1044943977549987910) (lf 10805715085)) (node (lf 91880723694654925561987088) (lf 136352864600136) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 48934106488855) (lf 1103503965637296166) (lf 48934106488855) (lf 48934106488855)) (node (lf 3375389) (lf 6125057704176870785044) (lf 3375389) (lf 3375389))) (node (node (lf 85232590957989897410068490) (lf 1116978477548240924) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 855786745484361882) (lf 8043681238323460374586) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101304989) (lf 792714901499052040) (lf 15101304989) (lf 15101304989)) (node (lf 3162443) (lf 972878684648833046) (lf 3162443) (lf 3162443))) (node (node (lf 1318945) (lf 13422362664) (lf 1318945) (lf 1318945)) (node (lf 55531042054213) (lf 1117009263874359380) (lf 55531042054213) (lf 55531042054213)) (node (lf 13208400238713586106406) (lf 101166881308680) (lf 13208400238713586106406) (lf 13208400238713586106406)) (node (lf 3424633) (lf 8560036935707285307424) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1138699) (lf 12483354682) (lf 7305766428382346068006) (lf 1138699)) (node (lf 10920940892388331929636) (lf 8412670155297269645356) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 6376005711) (lf 1103500666028621846) (lf 6376005711) (lf 6376005711)) (node (lf 2007261) (lf 8560027917512914272268) (lf 2007261) (lf 2007261))) (node (node (lf 14161240211) (lf 1008916277022687304) (lf 972885277557784644) (lf 14161240211)) (node (lf 12550824099) (lf 14630568026) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769429) (lf 134702926594110) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260711) (lf 7305703368091958116372) (lf 3260711) (lf 3260711))) (node (node (lf 51129505521691) (lf 10469851164) (lf 51129505521691) (lf 51129505521691)) (node (lf 106115691405495) (lf 954868679890862144) (lf 106115691405495) (lf 106115691405495)) (node (lf 53332690018385) (lf 82468740972552) (lf 53332690018385) (lf 53332690018385)) (node (lf 3424599) (lf 8560009910810986151962) (lf 3424599) (lf 3424599))) (node (node (lf 10805813393) (lf 1008908577555300392) (lf 10805813393) (lf 10805813393)) (node (lf 125908377182341) (lf 1026943867188707424) (lf 125908377182341) (lf 125908377182341)) (node (lf 16712016073) (lf 972881979022753800) (lf 16712016073) (lf 16712016073)) (node (lf 9060024331) (lf 891800692518862880) (lf 9060024331) (lf 9060024331))))) (node (node (node (node (lf 1204357) (lf 981870490002604060) (lf 7969759141945038684196) (lf 1204357)) (node (lf 12013854883) (lf 119853613269032) (lf 12013854883) (lf 12013854883)) (node (lf 48933703852103) (lf 134704670638088) (lf 48933703852103) (lf 48933703852103)) (node (lf 2023669) (lf 5682263784414951669772) (lf 2023669) (lf 2023669))) (node (node (lf 11610988677) (lf 15301640203) (lf 909828291207708714) (lf 11610988677)) (node (lf 11068532859376786292772) (lf 12214681654) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14698586323) (lf 1103489671583268896) (lf 14698586323) (lf 14698586323)) (node (lf 3293449) (lf 891789697402585100) (lf 3293449) (lf 3293449))) (node (node (lf 10256777044238822162438) (lf 9329000534) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 7010591510958326464662) (lf 7822320307239519846454) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357961242) (lf 1103500669249847366) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3522871) (lf 8560262109091584475156) (lf 3522871) (lf 3522871))) (node (node (lf 6936696433977169445004) (lf 900805694495195164) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115691389089) (lf 1026930672914841672) (lf 106115691389089) (lf 106115691389089)) (node (lf 1859683) (lf 891800691847462920) (lf 1859683) (lf 1859683)) (node (lf 3539297) (lf 8191120065332397817882) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1409359877) (lf 100064886702120) (lf 8560145024297365651492) (lf 1409359877)) (node (lf 1026915284114751620) (lf 123156845821996) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99135754527527676485877828) (lf 1103500665357533196) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 2007269) (lf 6124994649384040972300) (lf 2007269) (lf 2007269))) (node (node (lf 86871083401350) (lf 100064618528822) (lf 972874282441506864) (lf 86871083401350)) (node (lf 846771849111306380) (lf 123158187999296) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 119311307530437) (lf 1103500666968145956) (lf 119311307530437) (lf 119311307530437)) (node (lf 3227925) (lf 7305604288900155785236) (lf 3227925) (lf 3227925))) (node (node (lf 14564139157) (lf 9329000550) (lf 14564139157) (lf 14564139157)) (node (lf 11585104749883086422042) (lf 8412697182392592056374) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6241869909) (lf 765688905285599240) (lf 6241869909) (lf 6241869909)) (node (lf 3178821) (lf 828753600967917590) (lf 3178821) (lf 3178821))) (node (node (lf 6375858207) (lf 8412724189696705167388) (lf 6375858207) (lf 6375858207)) (node (lf 13356277955) (lf 981901273039814740) (lf 13356277955) (lf 13356277955)) (node (lf 128108474425509) (lf 101166210138120) (lf 128108474425509) (lf 128108474425509)) (node (lf 3539307) (lf 6493992592248802672672) (lf 3539307) (lf 3539307)))) (node (node (node (lf 188423) (lf 11543830572) (lf 7305703377987562766374) (lf 188423)) (node (lf 12215181446) (lf 8412580083304722071596) (lf 12215181446) (lf 12215181446)) (node (lf 14832722117) (lf 1103466581167652886) (lf 14832722117) (lf 14832722117)) (node (lf 1693419988130267224) (lf 6272613637970259607564) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1204243) (lf 102263910350906) (lf 1044953873154637912) (lf 1204243)) (node (lf 12953460909) (lf 125358553464916) (lf 12953460909) (lf 12953460909)) (node (lf 103367511432038939215151174) (lf 1103489672254357546) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3490077) (lf 738671708118220820) (lf 3490077) (lf 3490077))) (node (node (lf 120409073885339) (lf 774704904660156444) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953559213) (lf 8412670162993851039802) (lf 12953559213) (lf 12953559213)) (node (lf 1826911) (lf 891794094777597960) (lf 1826911) (lf 1826911)) (node (lf 3178833) (lf 8191246163922941165590) (lf 3178833) (lf 3178833))) (node (node (lf 53328528777233) (lf 15033172008) (lf 53328528777233) (lf 53328528777233)) (node (lf 125907571876035) (lf 1026943867054456918) (lf 125907571876035) (lf 125907571876035)) (node (lf 57731273498697) (lf 972874282441244680) (lf 57731273498697) (lf 57731273498697)) (node (lf 3539321) (lf 7305703374689027883040) (lf 3539321) (lf 3539321)))) (node (node (node (lf 614411) (lf 12885426187) (lf 891803991053746214) (lf 614411)) (node (lf 58827831861283) (lf 8265123224305089069100) (lf 58827831861283) (lf 58827831861283)) (node (lf 53331750412361) (lf 1103472078994309146) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023647) (lf 7305658327697637818380) (lf 2023647) (lf 2023647))) (node (node (lf 46731190509573) (lf 109960223342664) (lf 8560262135479863541828) (lf 46731190509573)) (node (lf 34638307680295) (lf 15033221216) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709622493385) (lf 16443179088) (lf 123709622493385) (lf 123709622493385)) (node (lf 3195179) (lf 972878684514615316) (lf 3195179) (lf 3195179))) (node (node (lf 10478164982626875817996) (lf 7822239228152575868956) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12953575583) (lf 981890277923536960) (lf 12953575583) (lf 12953575583)) (node (lf 53332555735073) (lf 720660604922314760) (lf 53332555735073) (lf 53332555735073)) (node (lf 3342681) (lf 828752501724708890) (lf 3342681) (lf 3342681))) (node (node (lf 123705863938193) (lf 105560230330408) (lf 123705863938193) (lf 123705863938193)) (node (lf 56630151028807) (lf 1117018059967381604) (lf 56630151028807) (lf 56630151028807)) (node (lf 109412288167125515646877738) (lf 972885277557686280) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 123154362793995) (lf 8560199065293870940192) (lf 123154362793995) (lf 123154362793995)))))) (node (node (node (node (node (lf 286725) (lf 10470088732) (lf 6272640672762163413028) (lf 286725)) (node (lf 123708011454609) (lf 1026930672914726952) (lf 123708011454609) (lf 123708011454609)) (node (lf 98531217785703672605851654) (lf 134700912082952) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908913) (lf 972886377069330440) (lf 1908913) (lf 1908913))) (node (node (lf 1155085) (lf 14228185172) (lf 8560199068592405823526) (lf 1155085)) (node (lf 94569476931722) (lf 94565114363948) (lf 94569476931722) (lf 94569476931722)) (node (lf 1513262256791076880) (lf 1103486372645683226) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 3187075) (lf 765688907835981836) (lf 3187075) (lf 3187075))) (node (node (lf 14295408787) (lf 1026937272333533268) (lf 1044943972181082182) (lf 14295408787)) (node (lf 11437512784544503578662) (lf 136354743648356) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16711885013) (lf 1103492972131467326) (lf 16711885013) (lf 16711885013)) (node (lf 3457325) (lf 882786896194338836) (lf 3457325) (lf 3457325))) (node (node (lf 103914654638235) (lf 7379535384781250838556) (lf 103914654638235) (lf 103914654638235)) (node (lf 864796144299327646) (lf 9150593972437638709312) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 12986944728738332016672) (lf 891797393312530440) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3490139) (lf 6272640667264605274138) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1335431) (lf 85771235934236) (lf 792723699739787300) (lf 1335431)) (node (lf 1351717) (lf 125351171489832) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 666609718919331852) (lf 57729259986953) (lf 57729259986953)) (node (lf 2023635) (lf 6493920523659648335884) (lf 2023635) (lf 2023635))) (node (node (lf 253963) (lf 1106026) (lf 8560262121186212380714) (lf 253963)) (node (lf 97318390292621) (lf 12482953274) (lf 97318390292621) (lf 97318390292621)) (node (lf 981901281160872082) (lf 1103509462792863776) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3260685) (lf 8560262104693537964044) (lf 3260685) (lf 3260685))) (node (node (lf 12282224791) (lf 119856096428122) (lf 12282224791) (lf 12282224791)) (node (lf 9076653868811560468630) (lf 954863182332723254) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733439131) (lf 1103500669518282826) (lf 121510733439131) (lf 121510733439131)) (node (lf 3244351) (lf 7305604289999667413014) (lf 3244351) (lf 3244351))) (node (node (lf 8117414157133615890572) (lf 8412670146501176623132) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115288670369) (lf 981894677043822664) (lf 106115288670369) (lf 106115288670369)) (node (lf 15369789635) (lf 747687700647411720) (lf 15369789635) (lf 15369789635)) (node (lf 3506533) (lf 8560172040397571784730) (lf 3506533) (lf 3506533)))) (node (node (node (lf 4630618117) (lf 116557292929064) (lf 972867685371740196) (lf 4630618117)) (node (lf 56628540153895) (lf 7379517379178834346028) (lf 56628540153895) (lf 56628540153895)) (node (lf 128107668906181) (lf 1103469879568367636) (lf 128107668906181) (lf 128107668906181)) (node (lf 8121147447) (lf 6125012663782550487052) (lf 8121147447) (lf 8121147447))) (node (node (lf 5435957261) (lf 1026920779927552054) (lf 107764488208452) (lf 5435957261)) (node (lf 3154468903) (lf 116561655005256) (lf 3154468903) (lf 3154468903)) (node (lf 121510330671253) (lf 134702523793446) (lf 121510330671253) (lf 121510330671253)) (node (lf 3277079) (lf 6272613642368306118676) (lf 3277079) (lf 3277079))) (node (node (lf 118759605141654) (lf 837755296490520604) (lf 118759605141654) (lf 118759605141654)) (node (lf 105015911276715) (lf 1026920777444524086) (lf 105015911276715) (lf 105015911276715)) (node (lf 12839366271999406669852) (lf 972854491231649800) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3227975) (lf 828755799991205910) (lf 3227975) (lf 3227975))) (node (node (lf 10671579287) (lf 837764092583575592) (lf 10671579287) (lf 10671579287)) (node (lf 14161600707) (lf 8265123246295321624660) (lf 14161600707) (lf 14161600707)) (node (lf 1099004218327990436) (lf 999890383049900040) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3424627) (lf 6272640670563140157472) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1630343) (lf 1008900883591462956) (lf 882806693175001126) (lf 1630343)) (node (lf 26940786663433) (lf 8265042159511796252716) (lf 26940786663433) (lf 26940786663433)) (node (lf 120959836651660) (lf 1103478675795738646) (lf 120959836651660) (lf 120959836651660)) (node (lf 1121530463204868280) (lf 7969714092754625363980) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 10403094675) (lf 1026926277485690944) (lf 8560181067388035842110) (lf 10403094675)) (node (lf 3959873587) (lf 15033172054) (lf 3959873587) (lf 3959873587)) (node (lf 53332287348821) (lf 134702523875376) (lf 53332287348821) (lf 53332287348821)) (node (lf 3277089) (lf 7305658332095684329492) (lf 3277089) (lf 3277089))) (node (node (lf 8043492070650799079562) (lf 109961632350236) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738356244535) (lf 1116994970223198266) (lf 35738356244535) (lf 35738356244535)) (node (lf 12913153249393756454942) (lf 1044916484389896200) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3375445) (lf 6125039693076896153626) (lf 3375445) (lf 3375445))) (node (node (lf 10625756967207516225552) (lf 864791188308672552) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15369576645) (lf 136347495776342) (lf 15369576645) (lf 15369576645)) (node (lf 66527500738633) (lf 111063023042568) (lf 66527500738633) (lf 66527500738633)) (node (lf 3416479) (lf 1044936279357980704) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548875) (lf 819740903416971292) (lf 747687703466000420) (lf 548875)) (node (lf 2885984291) (lf 1008922871206674472) (lf 2885984291) (lf 2885984291)) (node (lf 13423403142) (lf 134701985955848) (lf 13423403142) (lf 13423403142)) (node (lf 974931) (lf 118753162035208) (lf 974931) (lf 974931))) (node (node (lf 9887652990688889487364) (lf 1138774) (lf 8560262118987189125158) (lf 9887652990688889487364)) (node (lf 26941055131685) (lf 109963377180726) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839167571) (lf 1103500666297057306) (lf 5839167571) (lf 5839167571)) (node (lf 3514795) (lf 7305703363693911605260) (lf 3514795) (lf 3514795))) (node (node (lf 117108525670533) (lf 1117009264881107028) (lf 999910174259544138) (lf 117108525670533)) (node (lf 101717107957911) (lf 7379535399074901999670) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711885001) (lf 1103490773510832196) (lf 16711885001) (lf 16711885001)) (node (lf 3211569) (lf 7969885233938512265236) (lf 3211569) (lf 3211569))) (node (node (lf 121506572230805) (lf 8412580074508629049372) (lf 121506572230805) (lf 121506572230805)) (node (lf 175926223028256) (lf 8043735289215570313288) (lf 175926223028256) (lf 175926223028256)) (node (lf 123710025179297) (lf 1044919782924828680) (lf 123710025179297) (lf 123710025179297)) (node (lf 3318163) (lf 8560036932408750424090) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597579) (lf 1116978478823964700) (lf 882806693040783396) (lf 1597579)) (node (lf 10773348923200854310916) (lf 100067101294636) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57730333745221) (lf 1103472078054785036) (lf 57730333745221) (lf 57730333745221)) (node (lf 1728691) (lf 7305577262904345001996) (lf 1728691) (lf 1728691))) (node (node (lf 647215) (lf 16643981323) (lf 7305766433879904206896) (lf 647215)) (node (lf 103915728511141) (lf 12483084346) (lf 103915728511141) (lf 103915728511141)) (node (lf 51133264076869) (lf 792723702625468452) (lf 51133264076869) (lf 51133264076869)) (node (lf 3211535) (lf 7305586274501646270484) (lf 3211535) (lf 3211535))) (node (node (lf 12416376981) (lf 123154362843232) (lf 12416376981) (lf 12416376981)) (node (lf 16711688377) (lf 954863183674900534) (lf 16711688377) (lf 16711688377)) (node (lf 122610245001371) (lf 1103503968992739416) (lf 122610245001371) (lf 122610245001371)) (node (lf 3375425) (lf 7305631311597431685142) (lf 3375425) (lf 3375425))) (node (node (lf 4228128799) (lf 1026906483659030556) (lf 4228128799) (lf 4228128799)) (node (lf 869299194036617376) (lf 9150593976835685220424) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 57731139018789) (lf 891802890870751240) (lf 57731139018789) (lf 57731139018789)) (node (lf 3424615) (lf 8191246166121964421146) (lf 3424615) (lf 3424615)))) (node (node (node (lf 11074117765) (lf 123154362794024) (lf 6494019617145101828134) (lf 11074117765)) (node (lf 88859811084653856798556166) (lf 819749697295401004) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127557845983428) (lf 134702523645972) (lf 127557845983428) (lf 127557845983428)) (node (lf 2040055) (lf 7231817308207136849932) (lf 2040055) (lf 2040055))) (node (node (lf 3288604689) (lf 900822189115768890) (lf 108863999836230) (lf 3288604689)) (node (lf 35737416622121) (lf 125357748158536) (lf 35737416622121) (lf 35737416622121)) (node (lf 9003002018649834291348) (lf 1103492970520854566) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3195163) (lf 720657309608706068) (lf 3195163) (lf 3195163))) (node (node (lf 85231410240267290920763402) (lf 1026906483658653724) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 855787295844221082) (lf 8265006138411358617658) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14832853149) (lf 738671705165299720) (lf 14832853149) (lf 14832853149)) (node (lf 3408201) (lf 7969786155846221561878) (lf 3408201) (lf 3408201))) (node (node (lf 14966579351) (lf 12214255656) (lf 14966579351) (lf 14966579351)) (node (lf 8338874188302428700867) (lf 8412724220483030745172) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13208400238713586335814) (lf 855777391849848840) (lf 13208400238713586335814) (lf 13208400238713586335814)) (node (lf 3252619) (lf 747685504442744864) (lf 3252619) (lf 3252619)))) (node (node (node (lf 79791760605864921497911300) (lf 12214919222) (lf 972878685722574886) (lf 79791760605864921497911300)) (node (lf 57727649128485) (lf 9150485875051465343020) (lf 57727649128485) (lf 57727649128485)) (node (lf 14765555852) (lf 1103490770423824406) (lf 14765555852) (lf 14765555852)) (node (lf 1007725) (lf 7010501415318493364236) (lf 1007725) (lf 1007725))) (node (node (lf 12013723795) (lf 109960223178824) (lf 7969885260326791331908) (lf 12013723795)) (node (lf 12550856883) (lf 16643981398) (lf 12550856883) (lf 12550856883)) (node (lf 66526963769431) (lf 134701986218032) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326245) (lf 7305676346494193844244) (lf 3326245) (lf 3326245))) (node (node (lf 1286173) (lf 123155772080156) (lf 1286173) (lf 1286173)) (node (lf 96111964126363120197550110) (lf 8412616123096857378880) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14967070879) (lf 101165136265224) (lf 14967070879) (lf 14967070879)) (node (lf 3490133) (lf 7305631313796454940698) (lf 3490133) (lf 3490133))) (node (node (lf 12953329823) (lf 100062672109608) (lf 12953329823) (lf 12953329823)) (node (lf 15369674949) (lf 1026940568922259546) (lf 15369674949) (lf 15369674949)) (node (lf 16712016101) (lf 127555697704968) (lf 16712016101) (lf 16712016101)) (node (lf 3539325) (lf 7969876233336327274528) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 77978150488493595035746308) (lf 954848891969896476) (lf 6494019616045590200356) (lf 77978150488493595035746308)) (node (lf 12013838499) (lf 125351037157416) (lf 12013838499) (lf 12013838499)) (node (lf 48933166964805) (lf 134703462531080) (lf 48933166964805) (lf 48933166964805)) (node (lf 811059) (lf 1044953867785797640) (lf 811059) (lf 811059))) (node (node (lf 10537279629) (lf 15033491552) (lf 7969786166841337839658) (lf 10537279629)) (node (lf 59926403964941) (lf 123157516910646) (lf 59926403964941) (lf 59926403964941)) (node (lf 5839151123) (lf 1103475377931894816) (lf 5839151123) (lf 5839151123)) (node (lf 3211529) (lf 101164465651724) (lf 3211529) (lf 3211529))) (node (node (lf 47832447049751) (lf 125353386082390) (lf 1044953867785797712) (lf 47832447049751)) (node (lf 135802102669479) (lf 8412580088802280210486) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232909840411) (lf 1103492972668338246) (lf 52232909840411) (lf 52232909840411)) (node (lf 3359031) (lf 972858889278717972) (lf 3359031) (lf 3359031))) (node (node (lf 103914654638229) (lf 8265042150715703230492) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115691421881) (lf 954873079279550536) (lf 106115691421881) (lf 106115691421881)) (node (lf 123709958095008) (lf 792721498568917000) (lf 123709958095008) (lf 123709958095008)) (node (lf 3440993) (lf 7305676349792728727578) (lf 3440993) (lf 3440993)))) (node (node (node (lf 7158066364012550996100) (lf 1138728) (lf 999900283352629284) (lf 7158066364012550996100)) (node (lf 125355869642914) (lf 116559775957036) (lf 125355869642914) (lf 125355869642914)) (node (lf 48933703852041) (lf 1103489670241091596) (lf 48933703852041) (lf 48933703852041)) (node (lf 958565) (lf 8191020978444014092300) (lf 958565) (lf 958565))) (node (node (lf 1302673) (lf 900819990092513334) (lf 7969885249331675054128) (lf 1302673)) (node (lf 846773498580123812) (lf 116561118134336) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 102762974726248130400632852) (lf 1103490771363348516) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3326223) (lf 6272586620770541846548) (lf 3326223) (lf 3326223))) (node (node (lf 14564139159) (lf 1117015862219309152) (lf 14564139159) (lf 14564139159)) (node (lf 11585104751532957909034) (lf 1026920777310191670) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 990912328639266970) (lf 693631310173929480) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3506497) (lf 7305649325995941199894) (lf 3506497) (lf 3506497))) (node (node (lf 6375596059) (lf 981870487519576092) (lf 6375596059) (lf 6375596059)) (node (lf 5570601027) (lf 109958277152840) (lf 5570601027) (lf 5570601027)) (node (lf 107598678076771388835266596) (lf 1044925280483049480) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3391851) (lf 8560289133987883630618) (lf 3391851) (lf 3391851)))) (node (node (node (lf 13221798021) (lf 9328967720) (lf 8560054953404329705510) (lf 13221798021)) (node (lf 100066766635142) (lf 837764095804915756) (lf 100066766635142) (lf 100066766635142)) (node (lf 12175328513094792527882) (lf 134700107169812) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13872496543863466164312) (lf 8559982881516640485388) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 11879456909) (lf 981886982677020730) (lf 118759604551760) (lf 11879456909)) (node (lf 11215841098488869093392) (lf 14227783764) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 47834326425623) (lf 1103509463195516966) (lf 47834326425623) (lf 47834326425623)) (node (lf 3391773) (lf 6493992585651732906004) (lf 3391773) (lf 3391773))) (node (node (lf 102815008792731) (lf 94568469331996) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953559227) (lf 8265042167208377647162) (lf 12953559227) (lf 12953559227)) (node (lf 1810645) (lf 101165002031112) (lf 1810645) (lf 1810645)) (node (lf 3195211) (lf 1044936278686892054) (lf 3195211) (lf 3195211))) (node (node (lf 35736342749213) (lf 14227767336) (lf 35736342749213) (lf 35736342749213)) (node (lf 55531042021381) (lf 1026940568519524438) (lf 55531042021381) (lf 55531042021381)) (node (lf 13208400238163494748198) (lf 891809487940616200) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3449251) (lf 7305676353091263610912) (lf 3449251) (lf 3449251)))) (node (node (node (lf 106507) (lf 12482723851) (lf 7969849215037097885734) (lf 106507)) (node (lf 10920940892388331913224) (lf 954857686116761644) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 5302214727) (lf 1103503964563554326) (lf 5302214727) (lf 5302214727)) (node (lf 2007229) (lf 6272640659568023879692) (lf 2007229) (lf 2007229))) (node (node (lf 7748434236364146507923) (lf 1026930675263766600) (lf 999906875724660804) (lf 7748434236364146507923)) (node (lf 12550824083) (lf 14630600794) (lf 12550824083) (lf 12550824083)) (node (lf 66526426865737) (lf 134703329247300) (lf 66526426865737) (lf 66526426865737)) (node (lf 3309863) (lf 792714903646765076) (lf 3309863) (lf 3309863))) (node (node (lf 15944730714125) (lf 136349911810076) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953575611) (lf 8043735284817523802176) (lf 12953575611) (lf 12953575611)) (node (lf 53332690018337) (lf 972859988789870600) (lf 53332690018337) (lf 53332690018337)) (node (lf 3473751) (lf 6125057707475405668378) (lf 3473751) (lf 3473751))) (node (node (lf 12953329821) (lf 900825483422728232) (lf 12953329821) (lf 12953329821)) (node (lf 8412670170696942895236) (lf 1026943867457142880) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136355080077512) (lf 1044939574134423560) (lf 136355080077512) (lf 136355080077512)) (node (lf 1105931) (lf 7969885240535582031904) (lf 1105931) (lf 1105931))))) (node (node (node (node (lf 1335429) (lf 1008892087498440732) (lf 8560054952304818077732) (lf 1335429)) (node (lf 15235080355) (lf 1117012562409111592) (lf 15235080355) (lf 15235080355)) (node (lf 57729796874311) (lf 134705073340424) (lf 57729796874311) (lf 57729796874311)) (node (lf 2007267) (lf 5903624713299868942348) (lf 2007267) (lf 2007267))) (node (node (lf 11611119757) (lf 15301959780) (lf 1044936280029069354) (lf 11611119757)) (node (lf 11068532859376786292748) (lf 136351656640566) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14295916739) (lf 1103490771094913056) (lf 14295916739) (lf 14295916739)) (node (lf 3326217) (lf 7969885229540465754124) (lf 3326217) (lf 3326217))) (node (node (lf 10256777044239291965446) (lf 136348502523990) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9076653869361651925158) (lf 900819986804178998) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357895706) (lf 972886379418288198) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3359035) (lf 5903651740395191353366) (lf 3359035) (lf 3359035))) (node (node (lf 8117288054694580748428) (lf 9150485866255372320796) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115691323553) (lf 109958277021768) (lf 106115691323553) (lf 106115691323553)) (node (lf 6913040483) (lf 87966299193352) (lf 6913040483) (lf 6913040483)) (node (lf 3375461) (lf 7305703371390492999706) (lf 3375461) (lf 3375461)))) (node (node (node (lf 2483101701) (lf 102263909990440) (lf 891802891542118436) (lf 2483101701)) (node (lf 125355869642884) (lf 125355869110316) (lf 125355869642884) (lf 125355869642884)) (node (lf 99135754527523827993837576) (lf 1103503963892465676) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 2007253) (lf 828744804203675660) (lf 2007253) (lf 2007253))) (node (node (lf 1187857) (lf 100064886964278) (lf 999895880608383024) (lf 1187857)) (node (lf 846773498580074636) (lf 125357211287616) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 119311307530389) (lf 1103503965503078436) (lf 119311307530389) (lf 119311307530389)) (node (lf 3277077) (lf 693635711844433940) (lf 3277077) (lf 3277077))) (node (node (lf 14564139169) (lf 136348502524006) (lf 14564139169) (lf 14564139169)) (node (lf 105016045559963) (lf 9150566945342316298294) (lf 105016045559963) (lf 105016045559963)) (node (lf 6241869853) (lf 792710503452475400) (lf 6241869853) (lf 6241869853)) (node (lf 3195205) (lf 7305658333195195957270) (lf 3195205) (lf 3195205))) (node (node (lf 10805829787) (lf 9150593952646429409308) (lf 10805829787) (lf 10805829787)) (node (lf 13624713411) (lf 1008922871206690900) (lf 13624713411) (lf 13624713411)) (node (lf 125909316706469) (lf 855775192826560520) (lf 125909316706469) (lf 125909316706469)) (node (lf 3285391) (lf 828752502127362080) (lf 3285391) (lf 3285391)))) (node (node (node (lf 319495) (lf 11543085067) (lf 792724799251415078) (lf 319495)) (node (lf 100066766635142) (lf 864785693300752428) (lf 100066766635142) (lf 100066766635142)) (node (lf 13624713357) (lf 1103469879702585366) (lf 13624713357) (lf 13624713357)) (node (lf 136904835801273) (lf 7010483400919983849484) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1543675923) (lf 102263910383674) (lf 1044957171689521246) (lf 1543675923)) (node (lf 11879686289) (lf 14227914836) (lf 11879686289) (lf 11879686289)) (node (lf 103367511432038939215151126) (lf 1103490771766001706) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3522845) (lf 7969732111551181389844) (lf 3522845) (lf 3522845))) (node (node (lf 120407194820755) (lf 774704904928591900) (lf 120407194820755) (lf 120407194820755)) (node (lf 12953559197) (lf 9150539925943575281722) (lf 12953559197) (lf 12953559197)) (node (lf 53332690034775) (lf 909808493555515400) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211601) (lf 972859988790345750) (lf 3211601) (lf 3211601))) (node (node (lf 53330676293661) (lf 15301640232) (lf 53330676293661) (lf 53330676293661)) (node (lf 14295802051) (lf 123152148201558) (lf 14295802051) (lf 14295802051)) (node (lf 57731273498665) (lf 1044931877552914440) (lf 57731273498665) (lf 57731273498665)) (node (lf 3187075) (lf 792721500716531744) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1155211) (lf 13422362631) (lf 7969885243834116915238) (lf 1155211)) (node (lf 90067113590792198824411146) (lf 8412724198492798189612) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 53331750363153) (lf 1103473178505953306) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023615) (lf 8560036924712169029644) (lf 2023615) (lf 2023615))) (node (node (lf 1243008891726479364) (lf 116557292945492) (lf 909835981749305414) (lf 1243008891726479364)) (node (lf 34638307680279) (lf 15033253984) (lf 34638307680279) (lf 34638307680279)) (node (lf 136904298930389) (lf 134704671424600) (lf 136904298930389) (lf 136904298930389)) (node (lf 3244331) (lf 1044936278552674324) (lf 3244331) (lf 3244331))) (node (node (lf 10478164980977407000588) (lf 819740899860201500) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 105015911309471) (lf 1008911876090413120) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332287299617) (lf 738675003700232200) (lf 53332287299617) (lf 53332287299617)) (node (lf 3359067) (lf 7305649328194964455450) (lf 3359067) (lf 3359067))) (node (node (lf 123708011454621) (lf 1116998268757737512) (lf 123708011454621) (lf 123708011454621)) (node (lf 56630687899719) (lf 134699569741832) (lf 56630687899719) (lf 56630687899719)) (node (lf 13355992207350703931434) (lf 999906875724562440) (lf 13355992207350703931434) (lf 13355992207350703931434)) (node (lf 9060532235) (lf 972865486348484640) (lf 9060532235) (lf 9060532235)))))))
set_option maxRecDepth 524288 in
private def p33708 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e3c39552638cf20ea23adc72d0eb5498635086cd8fbe1b3292fc0df02311ace2bf84828a33070405e4281a3ee0a02144c0830511145628c8515226502c635980b0a44f017c91351eb8a16166a35fd1eb011d1ac63df86be84af016c058805b0d621f3c36282570231497614682d6a4b71d1434a525980fe0214235425384a602c28dec2c72379495e3ae84888eaf1f843ab5255810602f2356c05b01621ab43ef869500de001c11f525385be02f2928d1ef08d5493e02d924ea3bf02c48ef811aa49f01b40048404a49b019405e524b885a120a924d1f503cd04860da80790241491e18180108243038c1818120a48b00ec0475243864e04cc18f52418d321bfa91fc05b0842101a343c0b10d0e1ab291ed23d016147068e080b0a47b1ac434c806e8d6f1adc058523b80b6046a91cc36703c5095e17d8256a46f15e48a152358d321d82919c6ad016108fe11f824e8f8b1f9c3e2861aa46315cc244522f80b6098c01f806aa45b0b741d647118d321c42915d1b900e5479e0648267058600428e4c05b008210cc036471387160b6237bc5790911004602d87130f1e1bdc1268011000e4722389c05b0d3a1b248f342538e26094a394c7bf0e5148a614682e2a44f038c0d9807b066a0c0c0a79215244b478436846af802e02c435786888e071e3c38151d38106474a3a0c7cf0e81488e11b823b042a0aea3a6c72d0e9947ae8f580b0a443013c15582150469474619a80b123a2053a8a1c0b10912450c356521f81ae0b8a90ed1f503c5486e16e82baa38b084c8e2521980b60304045806d242f1a64352521581c6046213fc33504fd484e29d84930abe14728dac0652369484604f82bca41f01ec13f520d85a20e52905c0f909ca050a390c7e70e41482602d80c9035a078c08c9207a3c21b92380c7bf0e0148163b2872d0d55480e381878f0d51480606b82b105c547be03f80d7056247ba8ffc2050b351cce3ea8732a3fb19648fdc6730fa61f9c3f2468f8d1e1dba8cdd16b0b051e063f387808e3f466c38f47d58fae1f5235ac6b501611da63f387688d270e34349871ea3f3176c89851dd81aa47728dbc0b7017246da8fbc0b10d5e1bf237dc7df0df51bce3e786f2a3eb1b9434cc7cf0d3147c602f826723e1048602e80b123be04828f9c7f10e3d47c601e806a8d471f8435151bba3760b5a899c61b0ce644cc3e151c38c36470c3cf51ef809e02828f6c7e10df91c4e38986f2a3d71ab43ef86a0a3d31ac405847478f9e1d1a8f3c06b000a04628f2c08b05aa1a8c387c7e10e1d478e8ef80b08d171a2c05851e18f9e1b128efc6c50e271f3c358468b8d161aca346c68d0e25477603f8195236d1b063ef86c0a3b7017401f80c923b301ac8dcc0b123721a528e2c0650622095a363c7bf0da51a2e34586c702311bc68e286f0a3af06cc08c51d58fbe1bc2367c7e10d9d474e10a828a8e8b1f7c3a251d18d9e1abe3f086aea39f1b840f251c1a3821ad20b4c08102d1473605b82e2a3971b1c3df86f4a393046403591c78d8247163ef86948d771f8435d51c38fe21f0a22dc08508b5470612691bf8d1a1bda3dbc7e70f6d08fe37b80b10d1a1ad211bc237003e08fa8dec211049946ee058870d23731f7c35651b7809a02828dac21304ad103603383bd081946ce010803504691f8e3f1867282db02040b6471d8c7e0f942ab84c88d231a4438e421f843a087c318517186be156c8b851b18c9e46be28391ad8c760cbc332468f8d1e1f6a8d5c35f235318fc33d51a7812e11ba8d2c6430bc2195a8c3d1870e3d1a1e343875d0909468e32483ff09b94686328919f8c760cb4332519d8ca218ec19586648e5f086401b46938d261cba8cdc6930e5e0e3a8ccc38f06121cbc38bc7f10e2d465e2ac867aa32b0d6c89b51938a1e460a8c8c35b0c7644da8c7c54f0cf529ee2778a7a8cb718d432d518d8a9a19ea3e3c7c70c351dae3eb876a8eff1dfc3f886d4a3171fc43bf51898efe461e3f887d0a30b036417151838c7617d433051818a3a186c3c187d70f8d45fe26e917d8ece1dc63f88770a2f70d3c1a882f5050d45e68ba8630a2ef0b8405e5175806200cc2d5517384460a1a8b8c1fb012e068a8b7c35f0cf51cf62ab83ef08c9126e248849b07b2005c39e87df0d0945b62c0916b8faa1f5c3cb45c38c7a170a8b4c63909d2123c25a5167842e08541a9516586a6458e0418215050d45861bb834ea2bf02141e2845a8847108c707841f1c0d108e8aa8e13084638128aec35906a5456e05b8570a2b3073c2b8515786ba19ea8aac435083a382a000c009000a0004239841d09aa101408d874922a71efc36351518ce61e8c3eb87e88433085c10c86308817019c205514f8aa611aa8a6c1c50ae1452e23884868f1b1f7c3c651498aa611ba8a3c0b501760822333c63b0ccd451631d864f0cc9450e3ef875ca28319cc1c687e50fce1cc289fc621227b156c89dc3610cf544e6310835f226f156c33d51358a3619cc3bf91338fe21f8a898c6350cb216cc897c7d30f431f9c3d0512d8aa619ea895c53b0a3944a607a8166a24f18d4323865aa24b127c2508036a24719b41738367066d097e10d825ea24314ec335855f0926146a88fd11f09de13c45b6511f96d613e45bf511da23a2c7c27c8b34a23b13bc2788b2084eb091c13a46578c6a195a21ec3ff0879) (ReplayFast.packedGroup 6 0x4cf63d58704a6770fbc2e353398aba14ca99bc4e50b254cd60ff83aaa6671e542c053318b5200da997c7db0cb54cb63b584b6821f043c266532b8b52169c01b53078a864c1a994c4f5264f12d41e8846ea64b1274298532386b219ea97ec53d25f94c86322865b263f1ccc1c741fd83fa07b405e531d8a02164a98dc10b09954c6619f867aa62f13ac98453158f6a1f2a989c365071d4c4609e81a0a61f47ec32b530d8a06460a985c07d00f64bfa984d1fb0cb54c1e03c8077260b077c0be5303a4264c063c187d50cb54bfe2d085fca5fb1244290474b80be1d2c3a391bf23d2003412752fb80fe035405e52f9803a08d297bc67908c94bd62a68536a5e70ef4220840a8f1717443d8878aa5e30cd41b952ef88b60efc8a452ed80a608ea975c04300ba030c97387e125d31b0435052e782f2022a972c63d04754b8e2aa81a6a5c3010420d840725bf496c03652dd838e03b40b252db8a5a44a2953c08b254e079296cc631043200dc2d3823ca5af0e2c0d79266a5ab06e41818118808f031c023808e81eb05940b480f50a614b4e03c805f059606d48e0510f807e01ba880c5130ae143fe880847508f643fa880d10f08e64402968c03308214ad601d92b48793098c8de43c787920f1c31851d180f60b248e8428180f60b2419a8280a59f154c23251cb8de2093a3c7c3030f1e472c12643a5874a19ea966c20d245e4b2e378824ca59311d43aa52c780c6073405e52c5874219ea961c03b085a4ada960c437257f01b495ec69f0eca122295dc03b02e602328e7c6c1239d4ae629d87c88a33018c28c52b78fe201b295ac6a101191aa638186a90f994ace19a81b5029d4ac6159867aa55f074405e52ad87661012955c36105794aa6072812aa54f1a8c37152a587820fda951c6bd0d494a868fa81e4a53f1a94046529d85f60e1a94dc55709954a6601a823aa52f15fc0f252958886102a949c2b50cf54a468f987e2a51f48d4245528d886e01ca945c63b0cf54a2608d86c10d714a1e3aa91cea50b1c9430d528382de0442940c3bd082149fe0138234a4fb155c33d527b843208f293cc69900dd49de1d98406a4eb1ce43395273877a110c1fb5271809e035415a926f8332028292fc5c107ed492e26e92458ef21f0a91fc0e303561a9435086a723c21b343738119029e078c17d833307120e1a91dc437246715fc2455219877a0fda8f3c67323cb1ce41c743c38aa608221e0c3c3078218c28edc1b70ea94556035912ba38e475a35fc0c5008a0a6435f47f18d2e1a8c04647ef8ab61fb60cc867a8deb46f437a915323ad0c7618e86290649095e03282568d7f01dc8f2449b80ee1afa11fc05f047d094e02f82528933126424d47eb835a476a13fc07b04fd1fa6066924a8def11d437b4713858a1c4a090c2cb02411f9e03b92188847176421147e1835a497a3efc1ad24751f5e0d691e68f9f11cc91f47cd80ee49123e3c05304691f0621b915480df016c037406b80b601aa038c05b00e101b602d806c80e7016c03945ff8cd217fa2fec6690bf917ee33485fa8bf319a42fc451f8cd6147a28dc66b0a3516d631b85b48b6f18dc2db414f80f2053a126c05f0499023e03b808e812301dc048415180f205420aac07902a9101e0308406811701dc045445780fa115a202c06108091026030840884a3017c128425580be0952127c05f049d046e02e811a823b017408e411f80ba047a08cc05d0231115603e8454811b01dc04644b98c7212e225dc639097512de31c84b68cb318d432c43378cda0cda290c66b0a411476335851c8f7f19ac895433d8cda0cf219dc66d06750ce633683388cbb18d432e44b58c7212d20a9c07902a516e631b85b88b6318dc2d845b38c6e16ca3ddc7d70f8d1ebe3eb87ae8eeb1f5c3ba47a38fae1e8a3cdc7e70f991b5e3f386d68ddb1f3c37646bd8f9e1af23aac7df24651a163ef86848e771f7c3aa47398e761ce2392c73b0e491c2e39d870a8df31cec37c46df8e761b7a3ccc79b0f311e1e3cd87868ef31e6c3bc476f8f361dba3a9c79b0ea51b763cd86dc8f6b1f043dd47b18f821ec23a8c7c10ea11e963e087a48d131fc434447ab8fe21ed23c8c7f10f551cb639687908efb1cb43be47658e5a1d923a1c72d0e851b9e3df86e6802f1f8400b473f8fc21cfa375c7e10dd519ce3f786728fcb1fb433947cd8fca19ca3e5c7eb0ce51f263f486728c371f3430d47c38f96186a3c5c7c90c351a263e1861a8a8f1e2c2a340178d12005a342c685002d499e064805b24cd49b61bb828aa37b017c8de51d781c601748eb526583564992909c66b242545ce04191728b8b18f42e2425b80ca096a12cc06504b10976032825c8517020c145428581060a12143c083050d198631d8660899718fc265412b80c604aa050c07f0141172631e85c88b8f18f42e344cf8c7e133a264c63f0991133631f84cc8cc718ec33146658c761992894c0812251059e040816682cb02040b2416b810205aa207c067081d49ae1e2840a84bf019412f52698dca078a933d21d00d5499603c80e102e2053a383c7c10e0d47c606591f0833f0d7415b419d833e19e40ce470f858a033c1c582d48dfb1c3c37e521584c20b5a903c1b50f1e481c0f146c58dfe1f3c362878f836a017c18192148e4f1d74243441180ce1042380d1e10e4d1b4e38086d28e57)) (q (ReplayFast.packedGroup 6 0x22643086350cda150c41e8089279222ec3f193db231623040a69213117d02269ec880f10c220f431a85430cda022430287e323160b9c323816f06da4f6c42c8927277a484c48e48598cda18143f187ab04f616162d085fa86db19b430287e3010a0204486827b0b423204344814d091a4bd448140898c8e150c31a866d010a01fc03a8083010221643f2879b0f321f4c32d84ef123a0b9c2a1827b1d923e4c7a38e81213a0db41b5808902e64ec423884790b092166042807f0c0624ec486855707de11b241ec861101e13d42a186350cda20f471d88590106233413d909f0bc6232a71dc6350cda176471d93c9119a1f8c3cd827b0f561f4c32b860d0bf538ee31a866d10b3449c3e98ef30f3520f62a184f50c6a19b442c879b0fa6449c41e48598c0621626e7c5491d6d203e4078eab10c124f603f801b010600b411d82bc91ab01fc04182ba90f313f4264480f901e21e2428c35f00fe020480c484da24e13bc46a48498c06237a415cec302e63882407c32f11624f6490d8f331056203c40188491c9a3972424c803005a096c1d3839d1dda0534426854b0a924f2c4248851027e3a0c27a8e5e901f00b4146801b046a203c016825b051a020c803893d202e099c6d4493d8102020c7bc802d04b60e6c9d98e6a901f00b412d828d010624f44078db904e209b482b8607209d203e03f808304c6414c6b58d3d07364ecc6e78d95060605cc407493d810602047c382631b0520ae79993d9243600b412d828d04f624f41cd93b3119a20ac7468e3b1c9b155c9e54e3b80fe020471d8e4c927b09ec799921b005a096c1468e6f1f2a4f949ee87c7119a21644159291048e24f27cad21b04f63a362a693bc9cdf0a3403f801b005a0e747ca83351d1a08d47374f95851a006c01693c69e674f6479990229ddb00b412d808301023c8c7c38f911f2a360c1818eeca0a7098c1308dca9ddb099c41e4e8380fe020c776909320a63a0c6e7817704ce200a746c293051e3a32799c3a3073a00b412d887327be0a3400d802d046a020c79993e327cf18f433d5023a436408a735cf331cd6203a9efc27b11554f1e9f2823527b9408e9e3807f010602041d093e720464f7c9f2c07f01020a4c1478e4aa0470e5c405814d27ca408c72e53e7872e0e84405828d003600b411a93dd029a39ac9f29023866a3932737ce6f0522408a9f2d3cb27b622529f1c8370452227a7ddc27b19013b1e2d085b29d6f0214040856b0a6939760418eb71cba05cc0bb8ec69cbb3adc03f80831c4a05c472e4e6b80fe020c73581731f754f1e04280810cf618849e385371016225403f8081029a30ac622817918f54ef69de882aa03315540ff81a29e6740647998303200d4f8624884b6a7b70214040854b27b5486e2ad921aa7bf392414c8f90a7bb01fc04180811c8a3de41488f7aa7b7127429b521b86be01fc04081f703453c7e00d802d04693aae90d93d69c774a441818eab1e3e05e471d53d9817200ac095529180fe02047b38eb502f2391a640c66d0106020419e8c8125214f5e1ae807f0036020c016915727ab4b9415e53d38c0609ec19e85fb0e471ed439153d18f961e942d84eb780fe020c0408e491ed205e475b53cf8f6a17ea9e6c2bd2787006c016823aa62b4c542fd521b8cf201fc041921aa77b05344934f6b8cda1e6a779c8610c0622aa764c66d2779393603f80810d23393434843098c8e0c2272fc07f01060cd474481771de539369e18ec902ee397a38cc7210e311a467268f6a86130c2432d86910fb94f2e015801b02214f2630188cca78f00ac00d863f0221485e01d806d242e1f329e2c1f707554d5e03f80810aaa07e40d14e5382f205c4729532da65a1f2275cd3570969393675c81791c994f0e0b881731c55399e0bb8e66a783086c12c51c9a392471c08c53bf8c1a185426e53bd8c0609ec3f191f3066d4eee11082230c614ee689084ef0abe1e043ca8582a76f084c12c53b5877a4a529d9c0d9074e0b8a9d8c0e323bd4ebe03e84790ea94eb616581bd23d14eae2bb857f1c2143ee06580cd204d3fc687d85750afe3fc287dd0fb0af23fba9d4c1c9069205929d3c0d9274b070c05e53a381b24d0a9d0c40f207e10e4822539f85460854142539d9fc642a486181c3073e0e1a9cdd12f0cb116de2d085b6a733495405e808106a54e5e8fd9126a5bf4b7c202539581aa38ca9c9c03b0119480e108808b2406483a9c8c1b301c6053a9c7d23509094e3614891f12717485c04553898f321f929c3c0df01c638729c2c0170d2d477e02e91dea707037c0bb92258366053c912811aa4834904907538185224dfe108920ea6fb170411d537b80ae00da9bcc2db06ba1bf604c82ba85ab0b0416a86fd241d4dde0e380ed0255478e0d691e3023d4dd60e48349070d4dce1a48284897715042c087950f2e1da43ea84bb096e10643078656a6e30dd4177834ca6df156c04f81a6a6db167c2d9536b891e139c25b53698bd2195a9b3c55109914d9632885ef0cc54d8e0738164a6c318ac2e1535f893a1c729aec49d09914d6e3d187b8a6b318ec89d53578ede1f929aac5ef0b854d4e29d8582a6a3152c24e84caa6171804985534f8ed21e842d8861509694d3624e84cca69717c42e15349893a0fbc266534787d6133a9a2c0d90b264d0e0e280bca6831f2c99fc7b50bf9) (ReplayFast.packedGroup 6 0x18c9b78d7b1b4a37dc6e98d8f1b92077c913536f8826019c03284212742098c841533383aa0502970c1170a1e220245bc32f022e141c45b8852a4f3010403683db0e7e1a5a2dcc6050b71472e24791a2a13f0d7416e83b0916f045c84f91cb0a1e0c94033802900323ccc2f783f7211622da8e5c1170a1e0c94033806520d210844405109884210b42f783f72189427e08b850f110200a400c909f201b40346f1509f864a019c20a8de49ab7019c6ad8421085a3c126adc0671aba10546ad508b884210b486250578ca20cac331505380ce210c88684391c11214e32786629087108420f8e189073019c70a84212211045e429832500ce4514327832d0cc2415c42588390bde045c85f908b1c0d045e066884b109e1fd4033806500c6016400c80270476414c85f884308fa10847ad811710aa41fc849d22f0d2a092c3aa505f891e12d2829c06720821084829505780ce019400c802720ae417c210907f0bde098c11d9040a0bf01948e58dc4a0af460c440505380ce414a429c06710a6213c42584ed20a73cb442148ed865e4512429d1a100ce3cb4476832500ce006401390570476414c429841d086e36bc13086071bad414e0339052a0af019c2f790538f82214a476d27911d940362f783f69e870ecc97048ed80ce23b4796c5f5089923ce03380651b8223be806826d20b923b61928f630176019c03288f311da15fc47790692102414c7e648ef8176019403188ef09aa3cf47a18f2d20a715c409c93509ec7019c032841d086e3702192c3252126193c1968f63213e414c327918300ce01940318dc31e82415c83e500f80ca370c807826d20bd493e9279332a4f342fc93c933391e613a448a5279a17e493e27384f311dd42fe3279182a13f193c427909f09da212a829d24f217e13b4829524fa306214a8e5c86f048e22827b1d093065a3d8c19291caa48b09841318ddca43720040ef8ff6a39701948448019004e193c33085ef0476472c82382631c1d472e8cc8838a3571c4416b519980c63d7c181868121d142fe4618247125d42761af918c9ec70c947b19114a117210c1ff88549ec70c94845909d2126019c0328063217e3d0c7ae8425065a22dc03180671eba01947a1909d0bea3d8c2e6918184d621528bec8c3125e091c42750bf80ce422c26a9104a13f460c421509d80ce018c70a8d7909aa3822845c0652116212c192864f1c2219841338607217d424e1929144a0af109426a88eea0a7246c45e82471095413e29c867a9bbf09846ef502f86c2027c15f4fd386c24dba6d1cfd31b4609ac802502386ee0d5c1d650198ae21a0a470c8e110b93d1e032806307020bbc1934939a2fa12d247cd00f04d636c2464c26704c6408245bc84310a722dc12388f8864b1394287850710a60c9486c48538a0e143c272865f065a214c49c80651e8e23e44978909123623242a0848f0c9a16043ca87970ed21dd425a84dd0832106c6e44f479e8e222a80bc369060d3d1e80388f311da15047a38580a00f019c03285e51f770ffc8414f47891e1e5c3ba91a3110124e642988a1048e22dc46188bd1e8e22e2467c2631c25214e427884b1086211c2a0848f0b021e5c3ba91a310a90c967dd864f0cc617bc4298f95005200641fb88cf064a23e4484893907aa378c131902e864b091c8038324919f019c6f2826320610c960328063119e0c9445b500780ca018c1ff8681064a22f2429c02900320fdc033884b1086211c42a885307fe0f5486248f780ce379413390a8919f019403188ef11da23cc47c88f70c9218e42478541048e167c45b83810646233c172866d0f8a4cca7ddc06520d93e5600c802704753de6324924523453d1e2a0848f234616043b887929e670194031837b06393bce33b93d49ddb1a6c3a48421249d3ade0d981b523313a36315862f04493a0e1ac834e9cdf49e43b04e6b81b20e7c104858f0289397e8ca80a09cbb145c0aa4e4d81aa06140504e3b879a18c212ac2c704a93206078812a9283062c9b1493ba63e197249bc0e702d924c60fe886a92531f2c48ec7b50bf12446977914e921b0d5c9b848e1913608a441948df80ca096401680bc91bb1f4c3d085b091b714fc33582e7029a46023bfc77f02f923661ab867a91af190c32b48d18a061c72459c3d510e716842d8486b8aaa165a431c65306f61a0a42cc1c324a90fb61b0809f05750f761ee83ed006d2136302822905a20a82424c24720e520fe7558088905f472c0374089811220bc47086351166218c424886111b2213441f87d30f3619a446f483f8a8214ec46893db11ad20be04488631166203c00d802d1196193c33188dd0bde236c11c883f0452091c805408990c20224042807f0ccb155c23540898112199448889370a8221ac439808500fe11ac2a6855b125220bc0a68859128116e611485b89207156c1af928a91830b1c3aa46658c9e203c3328507118123361dd86ae9183203c4608663010a01fc017801b0bde0fdc23448cb805a096a462c54d010a01fc462844708cd2316042807f005e006c2f783f708d923062fa8662917f0be431848bba712160a410c50d0cc902260448821118a21862a992589043496443080892436154c29c88210a9a248c0a6893110b30b9c3018fba8f871f0c405c76f09690226044880a907b15648d5480ba436202a1b6c55b08d5))) (q (q (ReplayFast.packedGroup 6 0x1f743cc87390b0e160429c853b0a8639ac728889126ba221a735c0651a3639aa780c59f0b6139ae064806500c63d7c8449115208e06b401f92671cd60e34750c2cb248d39ae032908900c63d7c8cc87d690b72154212841b108e11fc034811700ca009c87a885b1ca31704976485b90b6346e82382632111215608b8f7900d2346a423c47f0eb201a44238855027a10ec68dc0672205215608b8f7900ce04f48854847884a1d6423f813d084e01a488b447f80d211fc42384271e35211e23f811700ce01947738f1304d621542f0885a88ff01a40338f0d0eb201a420d84251e0e11fc1f788471f2a3b72423c847116f181c77b48479e2e3c640328ee90586032c13180631d6204fc76781ad248e1a04781447f884a104c20d8f0700ca3ba408b857d1dba098c23f48398052006431f863d07ee314a411c03b23b11d660348efb0eb204ec03490d7022e3de23acc063028e104c08b8511098a019c03486b1a19e1aae20d90c68afb00a400c925e88ff216c25d8846864b009400c818d022101a6209811700ce0c940348de5086e422c868847f1df21314288447f80d2019c1928de5086e4344845843921a6018c7a8806520d211f423f8413022e02ec07c803d01be15f434a86970d3a1b0435186bb0d1a4b5486186ab1d2a1ac40a08e6b02de040425485108d63018c0338f5101f2019483480b500b2006485488f705860b5c14680a108be433403e8755036605040c28fa08d57019c6f2803d01f202ec0318027011a1f340b7817902ee0a347f18fa126e639ac84d8291215115f60338de521aa0194834922f206212f62e08f9480d30c9403380630afa01a475788231eb901a6209811708fe0c9445b857d1072144409f843908fa02ec03386b11ab63c447898ecd097a130c2b885131a3601a4009800501c63af42978f0b08aa1d643ad86990d5639440468e2e80d3019c76681ad00ca3b9c02c8019004e35ec7178ea1245e394476d80690b8208e47e988009d4301940338ee70d2a1b0496a86811e01394603280671dce0064013806b245e099c76d8ef50b820ac411c4d7b80ee00ec04686a50d421a648f0875500d6090c08c4d1b8c7e019c0b78d1b1c5e05cc75e8d1f8a5e11aa68dc0bb016a009400c80a108be4bd499181648d63104c08b847f064a22dc2be88390a2212a409f842d0176019c012803d01be208c7fc90f1035a12f42618d1b1d421ac40b781711f5e117c29881668d6301940339081007a040435e86b10dca1a6c0f1922f23e20e2482192012171346e0bc8d7a904722dc209811708fe0c942be88390a2218fc09f842d087210dc05d85710a9619ec24e854b099a02d400c83ef1a36208c22f80a106b24032411c06708d614bc411882990523dbc0bb8e62905305e40b88e50904720b441188290cba168430088dc9a370d6c80688e38a5e117c0ce4839885a10e421b84130176019c03280630052006468e8839221643bc7ad907f1e1e050c2b8803d01be4d442a683f70b82410491786950d2e1b0435192d521ca0e748a3867b02de06640468e9e8afb04e445b842d087210dc192847d08fe104c08b806700ca018c02c8029003204f488590ef1eb641fc7fb857d1a3e346c3fd90a320a643941fb83970216238c0ef88189a3f02ec45b8437027a20e42b8832500ce153468e867a9a37019c09e8d1f1a3643bc9b887d3277b197445653718ed21e6c8b49370a7431b0408c5371910e042c1f788071136077c302887b06ba21729b7c46325614b863fa8754a3c70acc17150a386060b2c8f1505380c6019c7ad81ad00ca41fc01385ad0b824104131803f245e083434a86970d821bac3ef811f045a002c0718303051a1fac7d690e5058e4dcc85148b7822e22dc7bcc4f909da247a45bc32500ce382445b80651b82018c6b8847d08fe0164703813d027e35746ce80df035a3de434583031bfd3de603280671b820b2c6ffc6811be122de0338c1700fa01e47018d870a5e470245ac09f08dd1ffe08b8510864b108420f847d08fe37fc8298def083e01942108dc9116e107470b813d027e359c45a80df035a0c943408df6864b016418182cb0d160c941ff87fe9bff1054210841d022e02ec7bc8dfd1bc637fc9708571093a152c09e84cca5c31054210841d1bfa104c2885007877611527bcc413022e3de42889006a54706cc9d851c1817600940b3919502d944260888140a01b153405d802525ea11ac0c88164a00f00a400c84131ef20fdc2e08421083a11f423f88391b661a040328dc5041a018c6bb80591bea06e418182cb0c0e377413087f523813de6209811707de17da6e9cd391a9a34cc0b98d4a9a73374c69c81771af9374e0bc81711a6d35ee04692a30201209603b807d1a82117c6f343258ff6477a08bc325022e209432f92e10a0e104c0338029003235ec8848de49af7104c0148019084210548064939a1163792474c48f1272468a45bc06700c635ec20f8d70916b019c6d2841f1b39209645b92e110a60cb441288b51082238c6e988e8904b0c9497090530176045c2b88853065a04fc09e88b7104a2454427892f22fa401a6e9c247200d20962a6863b1066209433d4d8f8b463de2412c0b5104a0b8c304482581760d641c38609004a0d6405d836102ca009c1458067055e0acc6c7841f087217946c38d451aba05dc4124d8f80ca) (ReplayFast.packedGroup 6 0x940b6891b86b6059a2c3c0c90b0d102625d806708121314425cd571df2108477d440989760c94209806500c6016448d847b10963bec6f48f5320da109c0dd84d921b615f409d90331fca00fc13180c900d61a543a286c1023e1f7c005801321261022425c3251236212c25d855d0842355c09d8d990af2165c0318f951add15a6365872d0ad1246e25d832500ce3be4867813b1fc615e40338de51f5e3f8a425c413073212ec19280670aa6153422e91c11236212c77c90cf219a3e8428b813b124215e47f1491b873215348e0845d0aa637a46ab8de71b0a145c09d89210af23662425c0190976130c2ad80250842044477d484187fe41fa3e3c6450cb5161e071891a897712ec192855d00ce009c6f685870f8e04e44208e6b1ac612e442591031fee10b42bc8d5921dd212e209806700c6493c218843721da3d6426384d311fd21062ae87c70272104c420924f084a1074268841711fe131c6fd48419bbe019403180271aee106c21090f521123d7c72884d9208e098c42547c78272166225dc3250aba12ec6f685870f8e210468d8593027235da68dc8410aba10742688593122a04e468d484180ce15740318e051c0e35c42ba84d30b2624523e3cded00ce018c4208d631e2e10dc7ac90b509a61f1a78bc0670972358c2ae8063004e440c85b8f5b085a11d413382c321de3944495859302723fdc2bc87fd0fd521060328063084a10848448f5f108242f2787c0cb04ce0b0c3aa91df0d2a0014035484189b21f1e133884a897712ec2c3c0670b0e1f1c78784371e191f1e21284211e2d161e03385871ab912ee192855d004e12ec6f685930f8e04e44208e6b1aee134420e89151a3715dc6cf484180ca018c420842508423d7c68d84d9109521061d080b500ce358c495826305c6212c420884f06c213b490d4ded80ce37b484084252137108486b5081a1a2414e21b90ce9bbf019c24a84231bbe107470944bb8826019c33d839909763fe4210841b084a43d27fccd19085a343a24ac425092935de0318da11c1e35dc2bc8f9589b22452735c55d00ce018c6ce8e07275635c426989149bbf019c2118e16892b10842139116864b377c2a98ff91f2a109421084951bbe0c9473590d69f2b12546ef83251ff2019c82984371f2a433a829c0671f2a43423e3c2af0f8d410e13192cca01b0b3413388f29ff30c946ef84951bda3e562a98e6b8272166a6f6c0671bca37ac20e8de89bc3361c6e6c35902c92096161820d0532126c04783fd0d4a1bcc12744bb80ce307460b8417182911fe3278660873300a400c863f0c7a0fda192c325092a0e6409e8dec873312546ef83251cd611fc05a80650b1e162c25d813d1b7a30446cc867b104a0b1c16582c31b9a37846ea82a507320b8a412c4151bc6209406880631ade06b423980591ef31d5439344bb892a0c9425d4f5d82ba0bbc1a74e6b864a39ac24a4f478ca63d1a781d3bf0b9d0fee29e93e0864b1254192842d07a23c0a192cddf092a11fc209806700ca018c02c802900323d742c7858b1ef2032409e85011f2a0fdc31e867b064a3ebc8678f531f4641b4213807901c6436c2be9033007e083491786950d821a141fd87de9f5f006420980c900ce01940318025084210e47a890d520d206b42be9031245e1a6c373928303c93e5684590c69ef3019c09e8f6f9fca10847f14f639fd610847f64f5d80ce3d7409e90d29ebb108409e90d89e23378c20a8de89e07019c09e86b09de3108487a4eef9c0e3b6e877842d220539ae033813d1bc9377e23f88969af70c0c8714d599ca235644954d6380ce019483f8f6320f924ae8208437207d12e625c84370872442a25cd1030876441a24ac47f0972019c6ae8f0d08723c4c77c84371e1e197c6b189330ffa10b40668d5b00ca3b9c02c8d7b07de245424a892a9af7019c6ae84391e26356c0328ee7082615f46ac8eda9ac712e40338d5d1e1a10e478984371e1e03346ad8c551e22018c75780651dce11fc20980b5005200642c7858b1d9a06b4280857d07ee3b6c33d85ad007e0834131922f0d2e1a6c37586e7045a07940f3828d02de0e241b180a11c5e05cc1498ebd068a3bba24ac6450cae1f4c3e887a10ee24efc26e85b5092a125c01f820d270a48ba41cc5e1125d12e625c8421084e3c6c25c847f1072358a6b2c267109d358e20d84211e0e358c25e8edc9ac701947748d5984c6213a41cc4130972106c41c8425084211fc05a806500c600a400c8f191d623ba47838f170b1e162c76780c9035a14042be83f71dba19ec2d6803f041a098c91786970d361bac373822d03ca079c146816f071202841b18e3302e60a4c75f83451de124fe1ad867a923705cc6bd485b80ca354416186071aa9215632b87fb8d121f4225ccd570972353409f85879ac610746b044b99aca161c03181d50286358428080d1082a107c239850d09ca35243fd83ff09711fee0328d5100c6352402c87fb21461a046ac44b9927e242448d84d709b612e434786568b0f11fc48a83ff125d11fe2b9806908fe161c6b047498e921d1c8a991e90016046a2c3c5730b0d106620c8dfa908f168430085b28b0f11fc2c347599bbe37223a9c7530fb5161e03481170b0e3de4707458780d212ee09e8de888ff11fc25d813d0eb112ee42385d908fe01a40138855084a216c25d865d0fb6)) (q (ReplayFast.packedGroup 6 0x205c40c882d091e191426e8779265d0e5e1b98325007a03e46ae8397109e021c0bc8867033a356c469806500ce41f44008d7704ce1d4c15790b4909f35741cb832501f2019c427819d10523a7445bc8d3103d213e1cb86790cee0dcc19288b71aee234c42788f3258a24ba6bbc0c9007a02ec033806500c641f47ac8fab207e06b40b8826324ce20048aa838906b60bec181838721c50e5e1b9806700ca35141cb8e9d1cfa234c6bb8d651d1d35de03280671cfa19e433b80b5258a213c1718263055e39c26aec32501f2018c0a04397864a05e46a2886706e600f405d8067004a356c4698d5d02ca0d641a28805072e42826aec06500ce41f405a802706b60d841af82852142357417190b49abf4a748714d5d82f2032401e938c9ab706b406480b5254e207c358828d06be3566171875311e5219e192806700c63d447ac8e4111a6219a6a2c0bb016a009400c81911b9a0282433c06700c6009c0bc881f06b60d8414288671e920e5e14882930cf219dc0338753072e4092497c0b523c523ce806806711e6244e13190248fdf019c00c802725ca32da3a9c01924fd0e5e05a92c505c50dce03383251bca1d4c1b98d9d0fde38142b98067182e03441cb912c8fdf019c0318d71064a37943a983731b3a06b406f811b23c21b9470280d111a607940b781790fde3512469c57900d11fbe03380631ae206b406f811b0d921a3405a801901420a3446987ef1ba1234e068806700c635c40d680df0236478437286c323da01946e080bb004a01ec163821123be483c23e833303ca05940b88d868fdf02d400c80a1051a01940338dc10fde0a9c6d78dd704c20b0c06782d6874705e41d147ef816a006415580a08747030c046437380ce0dcc09f8e0686e7019c05d80b50fde13cc25884f71bf2234c1d183730aa6082419789328747018c905437380ce305c33d806700c635c406f80651b8202ec01283a31ab6046c364872b1226361c0b28187066637c4165830306e5244e03380631ae2037c08d86c30d4600640328dc1016a01e44898d4508be02847018e05055a0acc2388dd70976034c9d8491380864e0c0bb809106660a341b148d388261fbc03384b11bf213cc0318d7101be156c469891300ce351407c8d9d034e030c1cb491383f2493a469c0190ab601940338dc100c635c460b845f013e380c702807d08e220946eb82c301a6477c0d681b31b3a39346c347ef80ce018c27280f9017600944978d591a8a1fbc6c38167030a050a3f7c06701f224bc6ac8d45182e02d400c87ef014220646ae8913029a4c8c4694d5d80ce118c70284291bf11fbe03380631ab2351427280f90286019c60b87ee9ab3019c0318d7101be35646c381b32512357a6acc04300ce018c6b880df00ca370405d802502ce05b40b781010d721af436086a525aa046c6f880a5035a0d240458d9d1ba20a3414893b31bad24be272935111fd1d4e192806700c635c406f80651b82305c05d80b5004a00643a9892f1c0e134c2748e090aa6166c6ac86811be24b5436186bb1aba35dc6c3892102ca14bc1ac8e5f229d35de03380631ae2037c0328dc125aa1b0c35d8d5d23da0b2c05a80191abe351493880a1055a36bc1468dd1041a09fa6afc04302ee04026aec06700c635c406f816f033204040218d44830f02ec01281869ab7019c0318d71017600940dc81b31be2361c0c3c187067e05926acc067182e44b2497c32500ce37943a9813f1ab10e5e03380631ae206b406f80651b8202ec02c892f03ca1b9437191e10d9e1f8496a82fb1be20e5c1c38333067e49946c3492f80ce24ba6acc0671c0a367406880631ae206b42b98c170aa6165c33d8d5923c21b940f2892f82f224bc6a24d5980ce018c6b880df00ca370496a8dfe925f02ec05a8067004a00640b781711bc2028245bc019004e4a4c11a48398b861ff631584cc8ea7019c70283251bca018c6b884091c0e04fc6ce87530af211d406881ad01be01946e087fd00b224bc8be884f05f60914345475380ce018c6b884091c0e0c9407c84130176382408b80690ae21444499849d0a96191426683d11072195c3a9843e8813134c27684f1022e24ca192c409064a019c45b8f111bc922de1928409116d35366cd8d9f082a367245bcd59116d12ee16184ba8833107c20c48b79ab6358225dc2c71b95121e2ad84cc8813121c21684090976019c867813d1e19216e18187d68d634a84035449b8532023a243c067064a102486284bb027a3c12204c421064a019c35884bb064a106c210813d1e0d0c9620484bb027a121c6ae832500c6126c26c8eb08937121c1928d5d08f61024209839900ca018c6b084271e363ac477481bb093638cc231845f1e2a209477b807d00b23c3a412c0b5258a4ac4171449b916e030401d80651dd2016400c802704ce0b0c412849b1dba0a342e08238890f35742108409083e12ec192847b1aee359c42d80631a9206ec02c813f1a9a0344243875d275e1d546af807708be34ca6bbc4bb0812357421083250af204fc6a64d5d881212ec19280671aee3c346ae8579027e3b326efc4c30cf535760338d5d08723c4c6f380631d5e06ec23a80cd00b2377c7bc4e518eca121a6f6c20d0499379e03280671dce0b0c3038ef49bbf019c03b807d1c5e117c7854d778812356609e84ba9a3709ec89149218176) (q (ReplayFast.packedGroup 6 0x454c35d869b020248bc254857d2061045e03180671ea201948348059063a430c16583030ff21a2a034c36f00ce090c0318f510786433c2ec84e500ca41a42ae811700d224cc25e839306ca0c0c18e88c28727019c85481d521860e7c47283930e66197225ec37300ce0dbc867855d00d201946b2906887870c94031836f01f205121b7c24306e6019c1b7872b078642dc21b90b487871cac20983c30732090c1928373007a019c05a80290032032c3a980df0d521de46b18267058647c434b869d0d761bac34684bd12560834231856107ee16b4116828d0fda02822b0c0b5003212a4080816f0ac11de603384b88d53019c25c80cb007a019c6b191f10d2a1a5c36086a3097a1aa474e84371d3d1aa60338027011a023c0bb849b051a0a443548f7f26e6406a3a9c06700c63d6c21b8f588e5704fc12146a980ce018c79b903b01be4b521e1c24306e6019c09f86a886df104c033836f07851ac6358842d0866441a358d0ed087243ca354cedb086e10c487643c3874e019c1e1867b27660abc09f8d631256098c419440983723a821e1c0bb016a156c1e1436f87323fe2121c373064a019c1218fe308123f741b78067193e209423186a886df019c01e8e6301820dbc94f836f00ce398c06080631e5e037c0328fcd007a104c34c86bd00d648bc080826b1f8212a47fd857d0d533fac2168ff486df019c73180c100c63cbc06f80651f9a02ec05a802502de20a40b283330d623fa40dc82cb06064b5492386c904c61cac7e0836f07120b8c14682a30d523f5a358c0250176059419980b500ce0e6c9d48fd724521aa603280671f9a084416380c10d52483a204c32500ce018c1218f2f01be01947e68373017600948f882c30d2a1bec36092d51fd210240b786b11cc620a49d481651fae0ccc9c046b1864a0dcc1218067081205bc0328fcd23e21a7434682c304ce032c05a80190ac34974050440980ce018c79780df01f201947e691f10d2a1b0496a8fe90d2e1bac35d86a3007a04042548ff500ca019c7e682670196104c05a80290032009c21684391ec63fec2be83f71f8216b4106808d045a398c146828f08c602847eb828526e60d6c0d04243864a0dcc033806500c603243bc8243081202b40d68f3f1eb23d343a991f11ca21a7a204c373064a032401e841300ce019403187f320fa3d6485a80df23e2099c16186950d621b042b987df0812440c3fa85608fe70dcc19280c9007a104c033806500c610b421c875303ca1b9434c86bd00d623cc3ff91f11e7e41ec3f990828fff019c03190b321763d343f9c57d01be12a408046e180ce019447b90688487090c6ae43978aaa19ea121c243064a03e405a839707361b823a9c57311a50e5e209832506e61de43f9842d08720e5c121881b1002037c3ff83890ea5206e0338065199a44da400c06700c631bc89b47ff819200f403381ad2412078c93383030dca098c87090e70d7a40ec08084a90af91fce121877906e60c94033806500c6433c83e8f5901be1d4c1c4839b1af648223a9c0f9016a1b867e982e284871de41cb8373064a032407c841300ce019403187f30282050c3ff824320fa3d647d586e127220ccc3a983890736481c871475380c6019c7ac806520fa00f405d80590ea61a542b086c10596357c3f0475380c6019c7ac806520fa032405d80b5245e40fc17182b1273e0a3474e90a10116489c91f90e28dc3037c01e86d10d7a03fa121c4e50fe60dcc19280c9007a01642168439116e15cc280850d0ea6205c40c882d036211d4247864503ca195c37286e10fa61f4434c91e10eaa1da43b8806b096a138429e87e11036090c42747ff8fe60dcc19280c9082602ec02c802502ce1ffc21c884f100222dc2b98753036211d49434801817600940b3806705960b1c40093a90c0e4292400c0671a0a46323ffc0250176059419987f300ce019483e87ff05960b1c87193a921411ffe03180671eb2019483e80c9007a00640138561245e40fc11a828d05620a8c74e9203214115860d680df019200f402c86950d2e1a6c36087550d761b9c3ef810103ca12a42b985610ffd1de61b98325019202ec05a806700ca018c012801902de05e40b8877920fa3d6474e8fab035a02840b2828d066620048f782a7207e4284917820d058e4902400c02501760594199806300ce3d64032907d216a20048f88267248e1a5487186fb27524dfc850492188c619ea427c06700ca1534666867a8ef30c9405d816f004a0dcc216877902ce05e41cb8067109e30e48c648678a9a11aa427c39706e6213c05d802502ce1534033845f1ff219ea427c0bb004a059c2a6841308ca0e6433d480180ce009416182cb058e42bc9d490948ef305c4064806700ca018c02c8c8b10523e2c7d08f271f4a06b4231845f1f52209403e84711f3e47c416191b8872f0dcc1928067016a019403180190cee19e41cb85971002213c0b7817110ce10b43bc88291f163e94050845f055a0ad47d48fa1104a3e5c7bf807d08e23c9c47982c70fd5219e0338e9d1a8a3eaa427c373064a0e5c33c859b0b2e15743a98573019200f403380630ef2213c035869b0dce07940d681ab1e4d213e1af8361016a35623bcc9211a8a1de2400c679072e165c2ae859b064a03e405d8025010e05e43a9835b033a05b43bcc52f229d1d4e27285010a1a) (ReplayFast.packedGroup 6 0x25c472a89429f572b8457b8aff13c62c145868e55a5fa39548c493689f3f39f422d803302ce06fc0e3834b004204441df83cd07963abc14183591f3e0afc7d5863d0b8617bc31886531f2d3ebe3008b829f5739ac22d4793a3161e4a7d2ceb115e62bec5838ae903be4ee2735c02104751e167358785156d3e7e1a4835908c2397a7cbc33102813d7e30e867a8f0b2aec55f92fd0b424cfc3c24eaf85060d6416e845b00663abc9368ed39d0618a43414eaf8692059c0df83ac9cfb3abc73e48f791ee051a1c8d27507213abe769854d1d5d3b4e0428ed3013e0d840ac828b004e085492982be9da715340ae8eafa27e14ca73ec54d1cfa14cc310862b1ebe3abc2a6845104f219ec1548ae115ae2b7c2d186491da617fc2e385c50f720f9c2ec87af158e3e561ff85ce9ee717bc2e24eaf9cfa3dcc228854d0a66123431086270c563d7c7574f7987aa45a2757c2790cf61a0c15482ad06ca0a2c0138f791d5e171c2e283d107ce17bc7ca84b51f2e39745734f97a2d2139c5664f958eda1d9c3da91f30bfe185c2d18337155d3abe13c8eae9eff17d43044eaf8c723abc7588ae91606139c2d185ff0f721dac9934f739cfa3d7c2a68533114e18ac3138621091a15347b986831ef3165c10188589ee72bb457f854d08b219ec15282a9055a139c58486491ee6171c2e283d107ce17bc25a8ad3161a1dbc3ed91a49ee70a2c00f8b0508de18241e883f70bea12d44f18b0d0ede1f6c9b44f5f8a9a14cc31093229eb7015c2374f5983be3d4e98f91269ea308cc2e34eed8be20f9c2254e7d9dda39f27a4c7bb0f713bb62a68eed1dcd3cfe31a863915c53b9e2cb81bf1dcd3cde0df80bc9e5f0fcc2374f1b8e4a0cf278cc66926813c5e03488809e2b18dc7584f0783be05ea73eceed1df23c1c73e4f11978213b45c94f0d89e6139c5644f0b84360a2a783c01f05153be605b8ee7851600c40b24e7d9dce15342378eed1cfa18f41f3867b06ba3be2782c64f0d053bee07381109df3021476d92dd0d06193c329828b0a2200c40888ef78662051273ecee70a9a11bc77692dd08b20fdc73e835d054a3bd414580310c12044422381429deb06fc1044eed8a9a0d641a48e5e9dcf153404c8ee69d5f2bec7338eaf15fd3ba60b080bc9dcf0ab473ec0851db6397e73e867a994b397c2ba857f19493b6e9d481c9004a02f2769cadd15c2399c757c6371d5d3ac63348eaf8c0216849a04e8fa3f6197273ec61d0d0539562728e550aea15fc7f884b11da5395672a90f70aee3fb2738cb070c022c32735cac30c022afa733c66d0cd22ac2731c4f509ce2bba3bcc639114e22b433487792611397e65185791a5d397627984f515a939562588f190aee3b3a728c4ef26111aa60ef86a89c9b226c30088a69c83073c0954e07836a4742140c1b50501040e024810291df0334477484f8192213a3f9c5db0fe5380e0668eec918b4f6c46248498bc621226ffc05f2759379e06481e49bc30b24978478f85961e3a495c62d1255244e06c89128f8319143e0449b808a126a20cc4270831377e0db8e5c916718044594dd181c648926e6c04325cd366e06392c284ff0b2413f46f781a21bda389c0cf0e251f9e01d87e690f3154443c4d598a96356211cc0570471115623884549af7072c2be43a380860e8a45ac55b116916de30085b69aef15049b547e180ba1f823e6c0c10f9935961ab91609ac7072c96d4d5f8c520d3227ec4fd0b2535763ea86589ab707fc4354d5982ba23726a2c2ef063d322e3228656970f4c048904b7b8bbe08a4302936c820712c4081492f8062007411d492b869e0d541ac9172922b03549374913874e0822482c62f064523fe8e3806c91ef4aa40a4470f851e1c3a12ac21104a923ce02981108f8313ac24784e086e70dcc7338f72892b10843584423892a108a25cc4951c261f0470b4495892a12e2477c4370d65239610682cb049908e615185c1042a08e246ec49d0a65234e0e5936288ab0ed422a48c384360a1a45bc8ef04ce244a427c1b3239e475a412c04b085616bc1ed481b9286255c1148970900320045bc84eb170d200627384ef16f51ffe02880a08fe7190c2cf88dd0cb11fb63bc890509de23fa3bcc4f509d624523a9c55b034d1bb635286ed04591cae2ab84cc8dc314f424884b48d534e242c4457d8a5e059a2b4c2350b8d158631d8510897b0bec9ba406980d20f0e44583ff11410e4e253863086e705e40b88e5486df13642b48100864b154c2cd42438c4e18bc193411780c60512080c1bb09b2046a034c06706e60dbc034908b219d01a61b9806706de01a486a8439219d01a6033836f06e601948348019004e433c06680690d2a48bc9be903080d30dbc1b9832500c6019c7a880df04860f0c86780cd00d2163c86981bb08ea045c1b2859119f2075405a80190d821b3408c82fb02024e74199867b030e0d6c1ac8fa101424e440bb8e948203019c032906900b2099c16192e080d30dcc1b78067064a018c7a890cf019a0194834805900d2434c0dd8475020242a437082c323e24b8434a410186de0dcc192806300ce3d4406f841304860f0c86780cd00d2434c0dd8475022e33e405d80b5073e08240b7810102320bec1c3835b1bbe00a400c83f70bde1442080c37306de019c2098325007a018c7a890cf019a037c03290690d86))))) (q (q (q (ReplayFast.packedGroup 6 0x470422d4b8780d22e1c8e7863908a239328d3c55b234d2e1e2288afb160e2bcc58184f50c862e1c5745225a2a221ca8fcd1f90b2d486e584920f8bc6278a5f5c53d0a822faa905c4f307aa12d2904c53d0a8226ca901c63b2646074e29c81d2a3f7154c99151f9a04a021422d92ef0042035449880a0a3e3015c1fb51e78c061f928f1c4911d7147461149130a39f14f42a08af0a38300d414351b989ea2d028c4c63b231129763018a5ca313154c22d92ef0cf6165c0108914a2d3154c2c950f78ad2116a4e2c3ff0bc213c44e24f138c9e464a3b5c161070614cc294c6270d0501a6294854d218a4334034808508a228dc5708adf1522180c2d1864b0bf21ee43d187af0ed62b7487b8ac715ae0ffc2e785e513ad1dae56f8b7b13ad14a62a6881f219a116403480850a5218f487b867b24d61dac862897515a62bb44538a9d161213a432683ff22d217bc782911507060cfc47980bd0c12035c9d38f1313c545a658691a50bc21f643d885d52167091c4f149c5a312196a3b5c6690a9a18e440f90c508a21dac4ab897312c2259c4b586030b46192c24783ff09d217e43dc87750f5e1eec27085d78602175a3b5c5450a9a18f433d926b103e43148668459010a11444e286030cd218e43e487cb0faa1dac3da85f90b3a168c5758ad1153645a485983d126aa2c2a4e2d0c510ba29045178a351472168c1ff91b9148a17bc782911507060cfc47980bd0c12036406b89c51e2720a42f28f12a373192c85985e123131f643d885ce8a53153440f80690a5225d42a6881f08a225c44ab897322c216842fc87b90f462dec4a1452980d214a28bec59f0c8647e2294c529218a11648be8ac3160a290c54e8b092312104457691990bea181c4f1825d15a60b4412383ff20b946665848a9d14862c1411b89e304ba08a42ef8247202932be5218b050c0a181c11b89e304520b446579140a313167c3258a430c0a2c342ed91310452278a8bec54522d718e422891611253393449451618c02180c51f5147960e1774585513789ea2bf288ac5c90b8a0fcc998500da01a2f3a87bc54d21ed440e1969364973713ac27b8b9aa1ef0f9c2f885c30c5a3bb4033863d07ce17c423785c30b9218ac312804f25b13ae631c8eb8a18f194472f4fed812e3fb2859c4f7224d3e7e2f388b29cbf0cb43314e3b8c9618dc2ed91fc9abb14248c1452986ae14a2494c6691606168c494490b8c86431a484c2050b29241e1e58e3a917313ac27a8bdc8ad300d40108568903f0d6c0ae85331027188433d480d86ae0bbc1ba834e8ad30f341df856880d311441ac80690ce214e494590c50a52397c42c932306ca188431e853306920574859880d120e242c48788b91212168432385db1aba17e2406c5390a821514409881f105a20347cf859703aa3d4a879c4ef134143c60ef91e6a1df176c46b480190022dfa870c4eb15cd43662a49322a19b12940b185328a530ddc72f86830a5235963148d64a18f176c32c50c58702430e3298682a17317a44f14f15960e3c5458650b3810a1bf20e9c1d300d2409404283591abe0e0c37e4d5f9abe1a0a857c6010f3526b627589ac80d31534034863d264518ce929863304620ada854c6690b4218043bcd1510b6518ce9298037013a0aea034c3590a9a4a2c0e9808508a2216499186330dfa1de42c9850b00d2226c726c6690b4218044944779910e393445688a10c861de237ed2530dfa02f2850c0b72141289e2f685e1144d428e2c1916b0cad42860b3803308b53b6e1df8eda821f155c1f8810e9fd30d749454ee78f721e8c4394edb8a0e1322758c6350c6e2c1a154c5570c7e44ec042849d0aae14cc47e8ef91db63c1431f915708b209e42288e5f1dce0aa43418ef50c4a194c208907b26763fa431a90a11d622afc5748afb155a2a644b884ef03be4252850cac315fe25d45588ad3153a077c27c909586ce3d4a7f4cab312ee2b1456a8b0116162bbc54f81df07fe0d9c7f448fd8aae18fc991406980d223f2840c635115941ee282871c9dd3058c14185571dd200dc04c83f108dd0d1e1ac90250d06116c1a3838307960f341df8631273219d404c846e9fc719147284e7d89ea3f8c32e41d39cfa074c7d5503b87ce22d2812c02908b53abe166839483a739f40e9809f06c2156c757500d89de2f027fcc60125fd3fc60f480bc9d5f397c42c83491d5e3fb60fa81a29fd718f489e4fe5879a116a7f1c55b0fa61da499441d39cfa074c7d54ed38cd2168c32187c51da53f7622d83cd077e170a7ebc6830ca62a727e6c223042a17127e0c329063d3eae145803508b52e7e27584f7173d3e960e380ed02cd3e7e2a993369da71f4c32c4d5d9aba1ee2757c45b0052495272ac4ef09f22e3225ccf0d09d22b9a211c42309711e169a787d283a739f4042845b00521e140e9925307063b4a0e9c7851cfa116c1e683cb03a618f472a86290cfe3a0a0e9c2831cfa116c010823b03a5395631883470d0521661c18e5e83a739f422d80290f0a0d6415f8461010a026405e8359057e02640e988591cbd074e72a838303a539561ac81cd1cbd1e1673e845b00660efc1e68eaf04f2052c1a5834902ce06fc7cf82a705464bbc2e38f050f091cce1ca87330cb11e16019802102220efc1e683cb08a23cfc23786750c6219047d587851f4a25b44b4896f12ee) (ReplayFast.packedGroup 6 0xd6c9739199069e009c1c18fed01794cc6483845aa65f019c05e480b89e6202a98cd19906a600c498c5329a3161e7a993c3c708214c6601a84a7277542a631b90a8a62f170c02b82348be7143c2f9847ea3cf19a48f353038c8a4c0a988c45107a2119228ed18b0a39199e2878666a61f15741b28f04a60300c401a84a6a5ff04fc9884e5195c22a4456b86691ca14a761bb929ca5e303e40d052ed8c8a4c5a970c55d0d053cbe1ad8f2ea2db45b432d47bf89221efa797d23f02ae15c48624e5d8cd619a45e54e558ab6026c7974bd185a20e325c8cb911cba39549704bafa22e400c2bc911a97370bd41a64b9197222e6c5d74b91977e2f442788b90a5cf02040169198975f2ebc2748be080d301a423252e1978a13b45cc52dd89de2b2296cc4ef15c94b36335866915ed4b0e32392b18c8a2a4a747c6351d1d4aa61a7835101060bd2953c08101060d42950c15b23310bd617a82f7006d4a761a88083253935966b29282a53f0ddc1d54bf38cd619a45f9529d86ee45ea59ac6450c8e2cd2944c2ef0702194c9138326a50f0d348b9d1730c614a0e1bb86828ccf0cbc3334fdb8ab23f6a93fc55902161414267527583f60eb2937c48d0991499e31e91949ca3191c728525f843208d292ec14b0a413f6e2838fdaa47f0bbc1c0834ea3c70bbc1c0834c9e2b19ac8f14a878fe62a1a76dc4dd0eea1e0a6acc04d014118ce03486331ab205ec034863f08a2155c76d8f1515ee2bfc5828eb1247e4c8c521523f8a7619ac30287e3231644845764fdb8216133a78ac0691ab2155c31f932321ed3566034854b263a48fc034854b093a14cc6ac817b0c7e409483d90c51e2a19ec99186411fb62c145868ad316122bb42cf89c49e0f150c78352418bee18227edc62507de170c2e3846f0c0e49c41988aff158625d452189e303be0b447ed495f938618144af417b82f601a49208edaa49f124c28d4edb8aae116c1e58edaa48305ec91fc0690c7e12742a585330c9e3c52914c65122d7141c8cf417b80d218cc03485570c7e4c8c8b58b0102f619a4522860315f214ec22890f71d621f8c8c5912115dd2fb69148bed0a7e26fa914c53b0a8626ea8b5c63502f619a4034863f08a2155c3199195264643dc86c91610fc6462c726916aa44f230c1a651f98c7e46528ccc28706a545ae5798afb22422ba286cd0d912de14fc57850d98a76150c4b650258c7e155c46c4ee98c6a4c22738c4f9173924a62ab810b0999247631a930e8e67077c399485989ca197236dd19b0cb518ce2ab931c82f701a431f854b11b205ea0bfd12f0cad05ee0bf817b00d212742a58533029643346ac808508a211641f784cd01f222b45628977161618cc2d18e71148a409458086031e0e247436d42a98ca618c20bfc17b00d205fc24e854b07de132427284cd1ab214cc83d84590ce243340428451055239c442c854312ce25cc2d191f890b32bf48b585a310b10aa631f90d90c66225c2a1880682ff05ec034866912520aa46ac866907de12742a584c909ca41ec31a87c90faa05fc4c691a5132105fe33486350fca1b741f7849d0a96133407c8533029605fc043846e8c6705841ac8ee90c650aa603483ef093a152c26680f9099213946ac853320f618d40a582a91ce21f243f287d50dba45ac7838967234a25ca8b5cafd234a2b32494c92902f53c5698c86829ce3165c8ee91489253180c03483ef093a152c26484e520f60aa45208a350b46190c8d285e10fb21ec42e783ff147116de0439148855301a424e854b0a6641ec22c8161219a02141ac82a91e2e18ca0bdc069093a152c2998d59125245ac0a58451148a4c748128977160e2b147388eb10cd22c043e487e51e2a077c3d186dd02f605f407c8293099a0f442db516ba33245aa904c5a313894666034849d1ab241ec8cc897112ce16848fcc9730c8627144b5519980d2152c3388543233247e4034849d0a9641ec2c9849d0a9613241e885a108a22b342f388730f3e1eac2fc520389e22b9a8fcc49d20f614042d08acd15fa470632189c515cd256e300860312b529763008a5ca2d724a40348d5922c245ac4b889730cd238ec8628960a2d724a48b0806908a245ac55f86351c9945ae31a854b08a245ac7269199a63a2bea8b5c6350cd21f9436e87c90faa12742a585330296114478380f90996133427283e51c9a2b3c8d28b02a04b2c042a18976925323f403446fd8a0a132a0e9c54b093a015c02984cc80d3074c57080690dfa43dc4944a7385a2450237ed2030df924a60e986fd0c7646540348ad912d214fc56e86010c6e11444944a7194e214ec5394bc7978e14ec29f89a4978f2f1c2a189a2995f0bbc1aa4beb8c024e6c4394bdb89262f1237ec1d300d22b8c37e81d315be168c2288601121621663e987b70bf11bf642c8adc83a701a442c86fd17b6431431c806922d63c14812836517d6074c5618caf233145ae03481d322d6154c8fc516b80d2431437e81d317d645aa8c4c6050f3545ae57b8b0514862c345848a9d0cd6181471d502580d2074c8c44bdb80d2074c8e046fd80d21bf42a981d323f1202e1ea880b10e522ce1ea88b31017202c3d34b87891e2f6a37ec0690dfa21660e990f68dfb01a40e98b870c7646548b583478a8a48220e9c069204a02141ac81d32646216430e83470df947061ab83771abe)) (q (ReplayFast.packedGroup 6 0x50ae2a084ef0c6a1f4c3e887db0ed21e6482f85830082032403686950d0a0ba42d28688a853194c43788a1284f091c41954258c9e22b20f1c0c903c647d403654238a9e4a2aa10c41b21f141ee313907a8db7150427a86daa83f019c032906909b241c29c2d38500dd507626c87de860f0b9c1b38306a83718043d087b726da4e6e2c2822704f20ada9aec2dd0c114d3e0338eec8ffb1ff42e349338d3201b2487c7ed121e139c4994de1836a378287fc55d21fd4c0e04f939aa25f180489752a18a9e4a825e3c559269d1616300858490e7155c9814347868e2f1a24dc60110e50316062849a9b9b030c6e652df8a964d72410c651065a2082849c05f2125145633585148b0f01742c3468b80ba1a2a75bc1ab1d6d1d2602e87489c0710b4020806c8fbf380c21091530fbe004c00292dea31318dc8c4541985b602f2a04c5492811505e2a98596a82b0ddc1d682db2539504e2b68596a823080c05e531fa63e1962a07d3a3075150361be80bca817081c1d649098a022422a04c56b0b2d4a7e1ab929ea80f077c2a18582a80b014402a819ca80701fc042846ca80302040428536a7ff145c80353fd824a0c8a1f1c5a707c6170a78ac53d1e294fee3678696a5c70d7c0ff92e2a7f316a411885c49f9b3f3414553f7884e1f9a825d04b1c2e098c84753f585160af29f9c4e526310a7613d829c96d32da427584f716d54f960e5819ca12f0f8c24f84cca03b020404183529d2302149f24e8983a20d3a739ce73212e3a4414990289ce739cc14782991d1139ce739829120394fc62a08588a7df02cc17153ed84f60cda9f5c0570b854c5e3168217262d4fa60e4816ca5f300c497c53e5877e00da9f1c0df02354f8616e82bea1ff11e487f53cfa79e2912913c62f0c5a489a9efcdeb2156099c8374193832619ea18fc31f026e0c9a951c4d925453dbe22c8464970f3dbc6cc446788ce2e1c5e653dd82b214ca9ecc03d00d9381e0708e069bab37546d688c920154f560ea920ca79f2acc13d8b0ca21b44344219118a7970bc49e553c7824a050a769c6351da537569e38dd4a7970bcc01b4f0f80be3c3a9e4d06f206a098c6f553c784da09846de50ad9bde42b41339072a77317844ea53b3824e050a1b6c09f06d9375682c88c91ba94ec617c83c0a75b1a040e7831ca75703a40758630a73f143c3304ff183ea3fc29bfd37f20b209ac6ea539d883e1f9a9cdc55b08d94e5e70b87e71d4d4e360e292fa97f328941238bf8a7071294299537f84d209cc6de537d848e2a2a9a0c06909ca2f3c98cc55523cd2f0e977846a973f2e7c5cb84f117852da65b484f116e94c261ea9224a5cf17a44ea528984f24a22950c15d0a6d4a2622885fc80d301a431f8bee83fb07f42cd5227879e0bd2897c5a10bf12fce6d68f3520164084816885b1f7d2fbe5e7893f8aaa24fa034cbef00d121ae0fc855d10d501a6034912f244e4a845f98af70cd614f452186370c0a4e5c54e4bf3a44e4e24897835b25ce18dc334860117e614f49448bce97e728ec54a864717e6276a944d3092705489e5e7835b0aaa4a243298381244e07e49bf52a186b64b9c8979389179e221c9c14b7d8922123c5be406997de01a228ec51d0fc50a869a082a0a35b1d5c3af43cd8a1a46b2034c069079a4a8429e8ae2a54344bc57c43cda25e2f3c950835b25ce18ec327931926fa18c41e68027005216aa1e6c63b0c9e0f34318538986b60e0c0ab834ea70702f49c0c09712214dfe09b859a879b055c31d912f06b64b9c5e783cd270216ac00f83f726fd4e062aa850923cf07e42cd4bdb83f247aa034d381179e18dc2aa8bdb15122b8c5868a4508ce479c3c38f1507a201a25edcbcf06b61554945446789222f6a1e6c3c1079a119a9c0d12f179e0d6c2aa928b15f14dfe22d8466a6fb055c31384a700520f041e584678aaa119c04b80bca6e3168c2fd4fe38c6a3f8a984d39710dd4c0e1f28464a4df0f4493752f18c8e2fca8e8c7650dd12fce2d0860117e53fb60688686979f47e45e74f2f8702194c9134ec78c023b1a773c4ef26052fce2f491d080d301a4232855d08a2146a544c6050c022a225f7c62323292f3e5f9926717de29fc7738bcf17ee180c3348635225e2fa429e92ed17b92fbe5f99267147e3b9c9338bf315ba0d6c8978b0517de13d42a086350c063cbc8f182792612183498a4f2f8c6a150430184f5272e2a62773cbf324ce46445834e519dce16125f9cbf315b6394431b835b15fe2b9c33486011e5e48fc0ae91cf25d93cbe5f98adb15ce123c72884eb0c8a2bfc2d086010cd218dc54b9127272e1f4c8e78fed0f8939468c88b0097e72fcc302860114852fce7288bf3225e3cbc961912f259a13d42a0937097e739448c8835b225e2fcc2a08637148a2bbc57c8e63161a479c2af876f0f0e22ec3df8d7703aa052c2ad92f09fdb0b947f64e51a3222b8c53b912f1e5e4cfc728512fa32a188c7f64a778c0a180453b4e518c6e39427f6c15d1fd93b1e32b912f1d8d4dc631b9308909b021c426536ba2ee4da693a80bca44f0bbc9138d44a5430d6c01892a0a6cb15c478245b98b72278a333c5f50ccd4d562a08a70a69f042c28384caa44b19a491253418e161ea299fc5410a762b625f7c66b0cd22fba541c5a315054cde3e585a1279d49fe12385d0a3330f9493f4fed8ab6) (q (ReplayFast.packedGroup 6 0x218a011c023005e104272dc08500fe0f9c2344e4d84f64cda69fc2c90d15232e03f802b003602040888139034520ae31b8e4c902b150c87846b18bb2109c35840239a7e008c458480390563aca0cece591eca05dc761402380461944a494023a91a008c40a819d100601fc04085d90c9e11fc9cf813f108a109c414419d833a20562ec813d08fd067603f80810bb2067409f847e8047176423f864f04d6523401180b90166232c03f8081273e04f409f819d1cb62052804c26b04e609c480448cd88ee233275ec0c1242d396e9488eb502e236a60bb8e5a9a7f22c4327807f010217643308663273e04f409f819d1ba62052414c8291d79209e6d488271a760a3c69f482785220a4c6d546a98a861aa240ac803104e179440a549d817202241c3549b81060204a4cc381195d525e0b981e4a92b13141fb54938bb2397aa48c83f1b97020c040835706a136a669e8da90532372aa47c50f08fd52362ec8852a91719e41f385f108de17248f78608a91300d401982f8a90f1564a42c35f27cd520e2ab83ef0ff950fe01984a326d34bd4a1f853082ff05fc24d4f9f8bce3e7a7a8c36126d10fd61fa8f50a90316a4118933aa8ff150c3cd54778c7a51daa3ccc2128f234b2a3ec421196d51e62108d22a8eb4b9c5674a278bce289aa33c4211a3903f607e92bf8c7618fca3e8ad69def14bc8a64bc58cea11ba447c0cd019633ba3a6c71105b10946106826304a112c6239848481fb51e410284e501f218ec5e28ef705f62f14272947903f2222c31d863f15ae2bbc447896b096213dc07e80fb15922f8c2b9874d182a31b408e91530d3601b40668d108e9b110ca33874d18de346408e80cd11fd1d3695f8c73023a1b2c8a9874d0d3650a40368d250182117c61d5467982e306c6018473023a1b2c3b28480978b51e40fc8573178a18ec099947515de25ac25884f701fa2b24608946719f233f495fc473019a4afaa3ece6315cd51ee4ee8afb045228f2a3cd47509ca19d431d8e630b362b9a94cc05725320fdaa3bc2b1046d51d631f8ad6a8e719d42cd54718c7e2b6a9b4d41926d1496e92d9428a8df10c421b8d10a8db026415f546b8cea18848ac9377047e14daa34c59f27a1519e681844319ed51960668e02a8c718ec56a52258c024892a30c647263d4d163f6891ea43318f431f921897c719d49a24bc5978a276431e863b122e2f8c2ef8be4922f176427286750c7a13d42f48bdd1232245c9a2c609268a166a5e2c63b0c7e2f1431e863f178217a4506545f8406166aa2ed4010ae1516e13d833ca4ff192c93f5459838a06fc6b2529f86ee3c141ab929e86970d2c6b19286a53f503c94f54578cda45028cbc63f06c2465a295c229108d0f2e1e5852b08b5234e97a88d30a6140fe6d88425207d51562ab83ef09913a260e58e88a0c715342984759a0c61d646db5063a0c6099c131902aa0c740541369062a07b016c81e54538196033c0698d9ea07b01740308d709fbf03340648fde8d7f0e2c16286be9e733f1480a8f391b6e216c81e539ba7360dec1d782010179514631f854b0cf5513e33c82ba9f3f3e7c27b817ea2ff417c247917e9edb05e40b88e46802b173400a4ed1818201ba766c64b048e0c1a349d12306ce1a4a765d40d0d053b162ab84ce9cc318e42a2879a9c9f393c0bb81711cc1393e72781791ed93af675e8e2e9d6b3ad47114ec19c6a3b040b98ed09d773aec0b98eca9d7b3b340b98ebc9d6b3ad40b98ec4a89b08a458346ed953208a45174045808a0a6437680c49197232c05e4f27807e3c9a7a7c27300e53d3601f806c9adb3d3c6b684251e99512e071811aa35315448d4544986be068a794c1ad03c53c9e136806a9ad335a479484251e4d511e26a84fa880f0eec23b8406a88b00ec03654438c8e191458f544183aa4ec62a893b086730b9c19c543f839605929d8c5010b35392603d80791c910b56107828f05a94a5e01a803327611d2e0689296847f0f1420840158e96101c0078015047d1ace20e86b2a87b15242b58532a877032c8d5806ea6a7157c9a954398d1e1f1aa1bc7d10f8d50d62388484847b015c11e44fd8aa213f29cdc1ef06f20eba3dac5a10f4a1ed49cd85b2a45b0d74916543385ce150c98283670daa47cc19c543180ae3a4299bc637266d48f602d923ca85f087c12d542d810601fc15c88308e2b034c16b84850eca1c52a15c03d01c205c4064815127f601b2a14c47707761012a13c0e103560542a12c5770362379a974c0ed1af5390e0d9811a9c7b0e8c97487e09a6b390c69a826b1c7923762a588dca637141c8a252e183aa0e7c9708582a427032c037507b81921f8401e88fe91030f9422446fda1ba43442e6906e892f037c24b84de8c2f156498d45d184f617f2200c54d0a650f0e0a692128617156408586fc822b222c44b8115284a13bc320865b0fb21f443d88717080250a4329886f11421904185861707861742200c6411142194c43784d9284e13bc32d87d90f6217541e1c5e310650456a128897111613bc320806700ca50a408a907f1e2e1f1c28287d1110e1dc424784dc822b225ca1294290ca621bc44584ef0c82019432d87d10e2e0f0c08a867d1b8d0f0e30c84d7061504563209425112e222c27788a10ca621bc1e188810cb61f443b884010fee016426f811520f6221ca158669114d) (ReplayFast.packedGroup 6 0x30d265ccc89051a033490b4c899972322268ac28d242d32e661780ad0fcd32260568c7d98760a3475e4c2f815a0a3461780c1242e2f8e31e863b1267104c2fb8ef2815b0ac44998c7d015a104c2169219196902b604e8c7d00ce24cc05682b100fe011c08e8be308ea4e8c65f4c7d926602b4158811d196e10843038cc118fa112c6444c9d809a0442644c63d28ea518a63ec42108e60ac40288be38c7e027c24281110ec2312434c93d892670ac465d40ad8562033465d404785ba011c06480c1192648046164047808e02b42098933056232d465d921928f924ce20986750fce32ec210846b24d632da3f3c4130cea527c23740ad85ba0a340568cbb2402485c61d40ad808e047431f828d12662f8c0568c9d186e1f9c0b7817911e6314a056c675051a11ac0569217185902b631e80570476084c013863f0546345408e828d191223cc90b8c25007a01b434f8765090a31f40568c2b08b6144ca154c898cea19dc146816f03461f9c6188c7d0ec21a64039826b0c0e310263ec6f7187e072c0924be38c7e324c65a8c2f0fce05bc0bc8c49178b01540884933808e0ac465a845f008e0ac465a8051023a18fc65c812300da00f4624809f0221048e238938e808f0b7414683d10082011c09182b1197610b403686990d3e1d844999435197124ce158806d0d2a1b3465d82a71956047431f87650dee32fc45a809d022235ec6248c7d24ca1a0419a8cb28f1f1734654412387a22f12023c04119263284900842d185a048c02341258c7a19dc16f925324aa01fc9e6412392661a9208ec63d0c760b74497812502460394073878f066204e409e82fb023a32f46308c7d1926475c36587651976032491d411d82461e3c09c8125255618fc31e8c89003a00cc1fb8675024618ec16e878f027a04e42cd841306620bec072812501ba2f8c7a6848b0d2a1a7c3608765023a317c9198c729913049416e863b0f1e0cc417d81230272039c07292ab17c644ac6448c6d23ae454c34d946f1e994aae06680c9194144ae16e863b0f1e0cc417d8123027a04e4072812501ba19d431e863f17c610c47a686950d82166c245811d0c0e31e413885af142228a427a8a2097c70b7431d878f06620bec091813d01ce03940928c8f17c631d48958f4c8f1f4b0409180e518d2039c642863d125e32c40928025005600c43c781d1274e340464c8147255651c467b52ab819200cc00e863d0c7e0fdc2208cf9255633f2a38c125004a00ac018812301ca18f44978cb101ce32143c793a71932032463480dd006651c434a86c10202104467c54719c0633f23c7cc690c3a188c1908cf504b6331c131820d0f1d048e01892c10c46188409180f70392187416e863b037e05041988259064d4b06012802b24a54afe9c7806ca4e7106c68c4d13819a0324650813f19f92f8e0928033003a18f431f841307ee344c2168d28814b0bec05580a50372410c685831119a52f8606692c0977f122c07e4917a57e122e31d863f0916139c2778ae2891718eca529470890318ec31f8bbf142a245c5f04125824a306a1ccc4eb1739049616e801d294e04946018033006218f430e86230c7e122ca5183f7073249cc2238c1704b2307419184d5027203f460043998c7e18f4a51801d00660fdc1cc848b05ba0b7ca53812518060bec06e802500564e8c60f8475037604643658765090a1204063857517fe307404f813b17c5528e24582dd294e049460182fb0c7a24bc60480dd004a00ac018828d182a012c3038c210b5e4e8c60f81bb02321b0c35186eb008e2ffc1538c0d041e08b4132825918150e6631e863b0731122e31e863b09160e6620985f70731122e60382dd294e0bec06e94a301ca039c6018c050366046436587650915529e31d83311821122e068848b0afe307409e8c10a9470b7416f94a31802301c60f86f70ec24784608863b06620bec09287e1180552962758b00a947009401586230c4202f40e781cb01ed2f8e012802b0c4618845f181c1037e03da902d20509092f8e104850b17c5528609383269de70e647798d2d1a32109c60d5479a7824edc15e4ef39de60e64209840d1a213bce1cc8ef3086634b2779c3991835345601a80211de50e661cc842b085a30821ccc413073251e468a921980a24862a3cd479083e10e460b4399882619d431e86230cee18fc16f8d15293e11ac15e8399077e49541fb801f05163a243194d159a2a10e460a549f8cea18f431f805708d6524e1df83f6a91b477c3a493378026101281cd337207241cc1318deea66f4cdc13582651b594cde80582711b794aae23a941ca47345740e4834c8b2b07c42ca50ada6fe42b2882d317046d36ee6d38dab9f7209ac6c84da784e209946c9475981e60592137c75904de40246d3875904de40246d5426f8eb209bc13882651b75369e1348da691f72dec4ea414f81c61a9435086a723c21b3437391d72472053a42bc421082a380211ec3f7006a08f2422ce11084e441241bc50d0cc1008e4228857004617b442288371cb623ea422c0230bc620dc2f08e5b108920de011889f0bd220da5edc55517b54a46042807f10cd461e24784eb096d43c6042808301020d441aa86790c5e14da760d127230e448a1b9c3731d8123d629d886111e924b64308f65125a14ec4924f658aae0fbca014ec380fe020c9554eb38aba)))) (q (q (ReplayFast.packedGroup 6 0x304a092c54f27b90476335866d16c103f62ad8464815b033473794348117031c23892050115011e0238015180e047409c813f0266300460e8c0301fa13542698c17183e019c056411d808e3042056c1c50249005602382dd002a0beca53401583aa011c16e828d002a01940f494a71836300c06881ad015a0504600831125d6037c3f08c1317fe1b0c15382b123da3034604820f0d9209fc23a8c05024a072c60f40ad8c3a188c0f482dd008e529c056813d0642300c60d801500ca047433b82df28f206b4068863f00fe32740c5816f180a475c8f086e503ca4abc2bc8c1e83d302b402380a4815b07540238675183a166c48b407184b200d42084015808e302c023801500e2029609b8c1080e3011c0ea8c1d28e630440978bbf180100560388015008e187431182dd051a529c6018c1717fe0c8c0d680c325d6300409e8c1d09aa047c3658765183611cc3594071802a075402386750c3a188c33b863b0c7e0b7c16e828d00ce0294198832718062ffc9758c01119604f460e859b183615fc3038c1d18424abc60f84d309010056023861d0c460b74303801500e2188c30e863b05ba0cc419380470562302403382a7024a07246018c0d1842301413286f4802b181c77982b1054e011c610801504ca302200acc03181a306c60b81ad058e03442398014814b011c30e862305ba01c619194a6808f181c05280c903d20b7431d833100e20c4c18882fb0fce0a9c023803f023a0a347798f4d0d2a1a5c36091d50dd602b41288263041a46f41168ce50b9a16bc66f928119b902b631f8c630fc2475c6258c7f03163272052c1e905ba18ec19880710622029417d87e7054e011c64b8c95058e410c0668ca080e3029416e863b03d20cc417d8047007e02b409b813d0456326c6238c5f0372037c08c91530d36181c7798ca704e201c2115c607091607a431d82dd015a04dc1158c6b059206bc0648047041e01ec311861d06620c9c03287e7007e0a347798c791e9a09c434a8697247a1bec375827f045a049462e85af039631b463b845f08f231c2115c0c9008e122c10781e9015a04f401f828d0792181c7798c5b1e9a09c434b86eb04550f26064804705ba18ec0f4833105f600fc31e83c90fc1122e16e863b03d20cc40568137027a029417d87e7054e011c01f863d18ca313464b87e101920f268a9869b126601b2056c0a505ba18ec0f4833105f61f9c1538047023a18fc05683c9028632740b7818b0916320c6328ce3192e213c2bf8ce089171f9c31d82dd03d2029402382a7066202b41e481430c7e047464e818b05f60a3410786d30192122a369cc9b18be1b4c63d448b8fce18ec16e81e9014a011c1538331015a0f240a1863f023a32740c5816f05f6122c6358c871a16213c2bf8d088917011c10787e70c760b740f480a5028618fc08e8c9d03160cc417d828d091631d464786d38da6475a245c047041e1f9c05281430c7e047464e818b007e0a342458c5d04fe1bfc34c8be300d9122e0d787e70c760b740f480a5028618fc08e8c9d031605bc19882fb0cea1c9c6f386e523c2047c2cd848a8e4f06bc023820f05ba18ec0f4833105f60a342b9857f0916047c36191ed04fe32321e4c2fb025e0c546238c4d18a2312c06482c9208502b605282dd0c7607a419882fb0fce0a9c023867501f2050c18a80ad0b362efa056cca319c6334c06482c72085029616e863b03d20cc43f3807f008e187431182df026602940f883c901591b2603d8d3e87930c441e48833274d0f2613882630c0e335a052c1e90c760b74099813f02720cc417d87e7054e011c16f828d014a31646268c430916083c393816f030a31148eb8dd10d920cd48df8c5106220f24625472792263bd40d481c3188a047c62886d38d8647b413f40a583d218ec16e8133027e0cc417d87e7054e011c16f828d177e338c63a820f01be029408c86c323da027c4898ef50386323c13f8d0a890b519c69441e98c7e04743f384850fde0a9c03f80470c460b7c16e828d19b6083c627872702de06140fc81e922ba32145df80e119fe04d46148cf504fe1b4c9594c298c3a188c1c3924d06451c9e24287e700fe0b7c28c863f023a1f9c24287ef054e336c03f804705be0b746278c69028a083c03d805b051a33f4689872704123bd40d481c5038632146808cf508ea0b248fb827e8e4f016c2b9858f1a0211d43938d01037601ec360875527c60b24163941f274e33d23f7c19519391216023848504e21fba242cc990192011c3f382a719b6083c01f828d00d61a5c34f86eb0eca08b46148cf708be33ec67e8471090a104c210921919f130a62d787ef8c0e340a3f3c047007e089c08e867705be0b7415e8be30fde033403686950d8230c4619863b066230bc17d8c250fce04fc09b8c2d0fc230a23f3cc2f184a19d461e80fd0916166c0fc863b06620bec09987e71852475c6154c2f8c760cc417d8675027a04bc09c8c3d1852166c6178c2c98631fbc0668be31a2930be24581ad023d1f9e04193a9037e1f9a3f7cbe318f91f9e30e86230c760cc409980ada49a0c9a023c0ad185e1f9c64480cd015a30bc31e93c3008e32e46188c371c061a7c3b2848508ea11cc61f87ef274530c665c80ad185e18f402b823b042630c46448027019a4f0c02382df0c0e310428c8125274e09ac61481a91d42) (ReplayFast.packedGroup 6 0x6cc03c92d11c5e251c06e82951c6611cc951868b01e238da129c6f504b503c61818c2e81df09ac3598252816314540158025023e02f405f80ef1c563034711805f01da387403c80f1128e037401980310d0238dc0db84011c6211e49d780b10d6a1c3436391bf1bbe0ccc1458e25237a0bec1c3838922ee0b647134515805600940778e2b181a388c0768e1d00f2251c01982811c721454717840b088611147168e331a6638d41338e27274e387c0d588ff1855145601980ed01e200ac012811f017a30347118c43017e03bc715805f1c3a01e44a386811c6e06dc35b875b27fe10047184305862638a2140c26b1a6503be62086c701da38740da836501de03740198031050238c4613845b1c4a144c61e42818066314414a80ed1c3a01e44a381b5181a388c02f80ef01e2310c35a870318821ca4363836501ba00c46118c25184e389433e8211066a378413f86310502055418282fd0b3a180c28a4c5181da387401980ef01e23104363836501ba00c471b84011c62377c19a8c271c491006200845a9887104462e8e2e98830a540768e1d036a3034711805f00f2251c0588c2d985a38ca618c67d0c610a5614a8e32984f0a2c7418286981b1bec018825a928f251c4fac03104b1271e74188c306a9251e012802b0062047c71182c3058e389c7129253050d23fe02d857508ea0a543aa875d0fd11d260d88c0c8d5b06e434c805d052a2efc712869500161d5416593c11c4516be0dc805d052a0604356869900e238bc2398bbf0b5d1ab614a8c251c0638b41e0806d082610842058e2e8497099c90941c788e2120a0e0c0c900d904863a48404823f34cc08f8e33024238bc21b842d184e38d208fce33052a0484717811f1c46070423a84711c6e38c40e781d103960f1470d8e2b1c3a0c0c69989c723ae09ac8a98e390d364a547018e2c838334cc7198295023e388c0e080790006002c70e81c70392386c71588ff25a907060e08e1f1c660a5408f8e23049638e413589c71c6e01cc30bc69f0eca1bda125c11f1c46310c71982950496047c71181a90d5a099c62041c19c660a5408f8e23035207040df81c318a2386a14ac0cd1a65092e69981211c5e38cc08f8e2300be06a4125861724d638c403e86868497047c71182cb049609147158c310529185e0908e2f023e388c4a38e3518b638b49da8e3904d627d4001861698b738cc08f8e2300be06a40208e030c2e1a5412386c10eaa01e40058e1d0232071c70d4947824238bc08f8e23035211142208e391c5a09ac020923d00fa251a090ce33023e388c02f81a90242386c0e681c7039e07047158e1d1c6e387c165807901a234cc2108c0c989f105495641219c6611cc08f8e230352048470f80d1189e136471b81d1039631467158e1d270e0b2c1818c50989f38cc0908e1f08e603443ef8d32824338cc239811f1c4606fc0e281c31a66387471b8e2b019a136409048e586062392618d1c700e5309e9798e2c93eb047c711826b138e38dc21d80730d2a1a643608dff1c5607340e48e1b1c3a134c9c38e428c2f047c711805f0352476403c8e1d038e072430b49f1a7760a2a4e3c11f1c4606a40e781d11c363a8471546178c2e38aa4a3c23f1c611c3e0658d328da7032c7934295839a07243698e1a823f34cc0c0811f0382387c064805b039e38dc0e68e2b18b606a40358699052a097c7128bbf08ea38ca14ac6fb023d060601f8c4e823f386c08f82591c3e070c71581bf1c3a316c05d80b91846309c10e8213043638847128355066a07c47f881ef13ea251c4f8854303021b7c36e86730e6e0a544e38eaf0571047e6998c5b01920964109821b1c42389401f806b0d2a1a74360868d186238ac08f870f187d30c60d481c918624e1c08d4c5b9a664edc62d4c5d88e638ca62dce2104e209b461f4c5180f21a2a08fcd33023e09c4627d3b71c41047e08f82fb04b9047e69980c903524edc710803f22aa01ac70e86950d2e072c360873f1c6e047c08c84d909a6004c7178e3525e638b44128e32989b097c03d8e24986300d42088c311c5d1fae16087eb1c4d312e0e6812a988f097c712451981b2146222bc471076a115a622c01f04b1310e1618c418c0e389a61fcbff1c4d30f619a8154986b0b0414782d69863136461547eb9c6630b405f8d331c66036470f87eb1c4630c40388e2e9863036470f8d33035a016c71980bf08421f7c26c8f4d1c6e1a645df8c2f8d0238aa616c47108e638c411f8e2e8fd701ec0d682c704c61fac75084751c5630ae3408e3698531bd412f4c0d88ea48da602ce29238a38825ffc6071c71122e71b848b09a224cc71a448b9c6e122c3a28917017e101400780091c5201b418a83130d32388c6ff8e2a97c706bc1628754977f01ec16491e8922f24cc48b8b61826638a2499c1371c51245e612814906320c3c7198473264e38ba378c24d0de201ca465ce29062a388a427c3c126f520be88084548fcf0334037472781a6122237fc28f24291bee18a8e288deb0c4471446d3a3ae3872364c2fb0d8738949ba8e1c8d67000c006882e8c2f491c70d4481890238a22d7d3c11c49122e71481371a66109471a44818266387c0d593771c39069e1b08095034d0f26265861726c509461288ef11bf9094620a841b1c1d0476334811c84570b9c764420f86b248e20f4cc0f0716)) (q (ReplayFast.packedGroup 6 0x9946e385791b850a5614a8fc5209a15e48244295852a0c141318fd50af24242182cda50af2386214ac8cf21190a4e57989db14762dec57a428f8c2244c2140c64515c9095e15c82bf0cf20d647d5846a84ab11bc23583bf08b5093e48d834c849b15144ca4239810a4d0a055c0ab1d2639d41478e8a837b19e41d541a7839615c20c3c6270c5e0c820c0c35f2669048616e83a8823f0d7c1ab81648233517c05e40f188ea06f43aa40efa3de156c8b7920081630d7c1d640ab81564264149902a81570a64148901e801b0344964400b88d2457c2a6846e80130324a0e400780120bec0068e2301de386c0038121236a38843f58c468013002409080db001a388c00380ef1c3604840558e2b001638943f58c04801702ac715800d1c46002c0778e1b1a66002409080bf0162047c10d80f11c3a455401c803f1c420a8c11a40ab824238cc0068e23001603bc70d8d33000e02bc05580bf030201ac34a86ad274103c61a493a926e605b42a781a680230cc432f8142801b34cc0048e1f024202fc0068e21245e1a7c3b28007059638ac71982c31c4e181c71c84390dee30aa006c0070586389c1638e250546458a005c007052a388c1618281187d002609080d91c4e001c1628e2b058238941618c291c45001e616800d000e388c37a825c800f002409080bf01e2389c00883890e9a002409080bf1a6601ac0058003000d0046004800d01de386c0088007037630aa005c12101de386c0d68e1f272a02fc6998e030015001e0788e27001203bc70d8121017e34cc02d875523d2476478786950de6001c039824f08260ffc2078e2e802303bc70d8121017e34cc03d8079014e389470e84bd002103c6004800d01de386c09080bf1a66036470f81ad002238a417d839b01e201ec03c86c281e303bc70d812101b2387c0d68e33017e34cc02d875523b21a54020800b80e64a3408c8e2c801300340778e1b024202fc699805b04ce0a041318e271c72388471480d9073638cc70f81ad00161d548f486950e8e380c0c38e2d0012001434582470f9e03c2005c0ef1c36048406c8e1f035a01ec03c86c90015061e09080bf1a66380c0368e2d086e04662108e3525e638ba006c0ef1c36048405f8d3300b638ac0dc800d1c4e38cc14a8e2306063a8413590431c720464710400d830e34cc006826d04ce095c71082131c45003609080bf1a6603bc70d8e2b037200347508e22801b061c699800d007e46d4710400d81de386c71581b91a66016c09080bf23b2061c71580ef1c3601ec001800d1c4a08e4710821504ae095434a91d5049a46d4711424d8606093212bcd3304ce096c7114255824202fc0358d328473061c0778e1b1c5634cc13682391c460c0c41d4239989a061e0c382391c4509062c78ef6847338cc12b8d32830f0bec0778e1b1c5606e409080bf1a66016c750904304d6099c7108e391c4e38cc08cc00b0eaa1a2c34a80051c0601b4716842101e34ed4717400b824238cc0778e1b017e34cc03d800b1c4a046411c91531c5a1a6c70140ef8162047c09588cb01de389c0c38e2f0162047c095891705f6048405f8d3300b6090413382c31c66036c21081f5026601cc078869523aa122c126800d0d02194c8f48e2b1a8a06d418b40ef8162047c09580ef060a38aa077c1871c5e02c408f812b122e0bec1878e2301de17345ff40ef824202fc69982cb2086388406c8e1f035e38cc210805b1e8603bc7168e3904720954712430f8162047c37d812a830f24cc058811f0256048461281871c4e03640a48319061e4c9a16bc4ef09ea2dd20c3c121059a2d8406d4121830e38bc69981210b5e388c133811f00ce495471282c30e1e1acc34e868d05ae1bfc1468e2123661042359ce33030e38bc69981210b5e388c133870f031201cc716841308191206209926a8313010421687e6830f38cc09085af1c460b0c69982670e1e047c21084730312389404180bd00c6386c0c387f50d65061e0dc81871c5506262408e2b0d6a061c70d92c7010238740db8c2a830f02c408f8c25036606ec0d68e1d1c6e387c04080bd030e19ec0c486f18a4a059a35ac5af1c4601ec2398d330842048416182670e1e1ace02d922a890316bc711821100f611cc699842102420b0c133870f00b648ac6998421024216bc71182c304ce1c3c37881b9090116be08f88de8243048471340ad808202b2240c2fb0902386a12acbbf0de6095228ac4210fcd02b621680ac82432ffc69981210a290a5614a8d3282430484011811f0b9a4cbc71741219a66048403291811c45145614a8e228803087c12c41218046047c05e400f88e606b420e84d50242003ca464121883a048218bc1651c3904860d684d502410c36239841524ed0a5612e8e3304af38a418a8311062e0c3470d85af1c5503c6133870f0d3201ca058c03325a238bc0788e1d016211ec23b8e371c62094e297845a81630a540588e1b0a2a38dc12981b9185d094e1298e2b0a2a30aa129c0b11c36094c711894701ba0c0c200868a84a734cc0588e1b1c660a544a380dd00621acc12b81b91c5600c412946b3a5a238bc21085151c6e03c470e811f00fa000c718806d0a5e1a7c2b88765246114560588e1b03764b4471784d9128e037414a91df080303c470e8033006201ec03e8e251c620a2c0b1845a81e327d471180b11c36) (q (ReplayFast.packedGroup 6 0x25d20edc58b15fe0c3456181db15c2077c4ba855902161e445698aed0f0a2c2438787d10ee21fec1f784868ff7162c57f848d093a468c2af8af68f2314149a341db95da0c34561858b15fe077c4ba85d5161a12a40ed855f15ee153c9f38361128e1e1457687910ed2162c57f854116121c3c3e887710baa2c34254918701f2123c32281d515a614441ff84e10226050a28dc51b08a203f23c8c7850fa61c3c58447858b162bfc2ea890916191c3e2ea8b0d0c86196a35cc7850cb917562c58aff0e1e175457086b90a762bdc24e8bc68d731fec3c88b050c6e18ec38791951cce1f2c3d285d515c2465c35c8b088ff71754570870f0f222c143028a43227e2f1a2eac791160a1c3c31d85d50c0a44f452145d58f222c147898ad307aa162c57f85410c761c3c8ca8e670c6e17543e58eb90f4a18542d885eb13c51f86468862726191ece1f385c30c4a4e7a387c70f160a1e462f790c7153a2bb4327919315a62c241ff89e304ba103c530470f92ea193c576858b15fe150c2ea830d1586464c5698b090f221574a03870f13c51e461ff8649061a2b0c2c58aff03be3c141b28bff23ca1eca387c7950f2e1da43d78f790bc22b848b58a9c8bc317ac32683ff0b3e091c2e945d595da13942c58aff09da42fc569450386ae5052186c30d160a175428182dd128d140e1868b050a0617565848aed0c92308c569840f07fe1e4458685e1234a1f643e887b10e1e17542ae886321662a723c8c30d160a2c242f7905713c609745308a9c8a0717c4304430d861a308c576430d861a2c342818863153a2c242cf85db21de1f643d8927f13c51ae64fa8a428a072bb41868b0d181a162c57f88a711561ae42818a430f220754340922c8f2315742c58aff181a0c34586849715d91ae62ae92cd1cce15bc1ab837722ee0eb40ea84968a0718141868b0d15da191460690b912390c3618688a711560cbc94f430d96120c343248aec861b2c241868a9d20ae17d45698e67181a140c57083d515da0ffc759917e8a07278c31b8c0d052a0d74521860522a22dea186caed15620b9c584859f1cce18dc35c89750b162bfc281835d25160c343dd87830786153457b430d891e0c32281cab105ce0bec584859f1cce18ec31b85ad1486193c4f18237048e08a42ef8b7b0f3e1e44344848d091e50bc57090110a06174c1ff8ad28d73162c57f835f0d7215745768c230abe2bdc431854f16122a749f38b050b3e18dc325854f2846514440f8b0d15c2399c558848f05ce1fec87746b995da0d7c0b783890b162bfc35c8903161a0ddc73388a50fc2465c35e8ae0914b162c57f8c0d1fc51f8652186050ab64f9c58246b986be07dc1d5832f0b16308c0fb922d179e399c521816f181a0e2457f8b0d0c8a3ba435e860515c2521c5824497a3361f1a186cae1092612f457b4249916a2f3a0f0c5430f91076e5708aed091e19142c58aff09ea150445288a91586196c36d87d30fa21f6c0ef81e103b61da438b87710f32461c82f84df09ba125c2c08049076603fc23986b90e8a1b043428755061a1f8412482e9202d1af6247864509ea150432d86db0fa61f443ed87690ee21e648c3905f09be125c2c08049035a03fc06886bd24d130a646e8aed0aba30a45698c2b8a0a4d7a614c58b15fe13bc3228c290cae1f4458483ff0e1d30a62f08b08889f113c940844c984b052c29b4c238b162bfc27784ed161a199c569430b893a0c2a379c35f0de530362c58aff0a8630141af8974980b162c57f85410a762b84a288af68a3b14fc0a6851c978716e4582458b8b16229c4558bbfa82e07c4a0849f596f6278a484c4ef15d91dde2a889088b17154c5df84e50b162c342ae856b15ee2bb43bb8b0915c2483c29e89f50fa61da43c0905f249e0f4422892ce977f22ac453859b038a04623bbc5010aa2166c453856b038a154497d8bc28b172bb45df84ff15c2123c2848ad309ca1574584864907fe468c3bb87b116121424569858b114e22ac5ff8b050bde18242b5856d017a035c5e14bff8b3e17742e74bbf95da229c4558b090c9215ac2b6864f08fe35742ec85ef15a6278c58283ff0b3e02f42e787ad0f422dec5218b6181322442530c5e5048e420a4facc8b15d9251e2f888f90e520f9c2d4844b046a002e027800a83a7074c93d412186ba0482499c3f700a2453a411c07700b60304411491b8c02181453049178c6e18e45c948ff857e0ae41ac828a91f30f9c9a548dfa7461822467c5570991233602a94949177469c1b1432388020c8a381c7030d050e462a086390cda0e4498788ba9197191c41dc63523f91fd633682e70f891fae8bb80b08fcf402c81683031e691f7e06180c11b291f3e23987de8e9b1804984472987ce1722387c6490ee21e447814703a81e0eaa37fc031006a44541fb46fb80a24a9237ac46f0a9a116c23446f386524f12364c3870d050b56067838b066a0b52362c26d25ad1b0ea1291f503811ad603e88cc84ff0844362827e8d67070c1c346ad816602e410445af8f9218442d843378bf61c8c19b44bd86ba5142245c0e702cd0f1e07381bf02cd0c861e3840a863313d448e4317862e0c646cb82631f910c6613682611b250c5e7de8d9104ce3ee2150c2a10b650c3e3368ee8852b155c9454265852a09946d5830f0af223e2187d01304d636d2132cda704e2) (ReplayFast.packedGroup 6 0x78a681c2dd009133ee024835f19f619ea616c019004e30b411a4ce599ca377267dc0650032009c9728c1d19a6098c65e4ce380920d7c0328019004e19ec9728cb11822098c66348a180ca22846718d5104c23552671c26304da3b8a616c04906ba006401392e50cf52286032889b9daa353c1338ed68837106c7fa48818092009c0cf926d245921ee02487fb840a1fea43ac54b269921760328dbb1f8a36941318fd4900f0d6c7ae44b7a3aa1a54125404999c6228402484b7065a22b4440889b009212dc1968f170a0a21ec2858f47106630b43ee87390fa61e843e88643022a420403280630b3e2dec445887510ba221c247866d0d120b944039313064d338e671888a99cb019413682611b89338e02484b7065a228432488ad1e2e019c22483d1089a1764440889b17d60052403c1d51e2e012443d850b027a225c7e981df100d28ae334914091034d3c78b44b7896e3c5a347c3d125bd16260888142896f012403383310a1e3cb208bc4eb287203fe2a28a2a8093012407f88871e2e02ec05a80630a0a045c0a3810b041103fe0318f170a16051c0fc8b0d1e2e019c440404999ba22b4024889709523c5c2858ce28093018c2a084f5009207540a0888b01f21a3a024c06300ca012418e836509ea21ec990888a8093222c27a854100c61f1c24787d30ed212dc07c9333091e150427a87c70fa61da425b905f009203e43ed87990ae602ec05a80630db6162467294650d2e1aec0a0820902de366c07f80df01c238fc0c28f248db722f436d4ce580ce018c6b784d91bc9338e0318ce3028d1a3e3e3868f230d338e0fc8b0c99bf15148c34cdda28a143c78b4bfb8bea214a5dcc0651ba921562478854945713ac82f4a0b84da371245ec6450c8e22f242bc85714162fec2f58bb8941717942ef8bb490af282c51485dd1455125624a8e132842441a24ac49510ae382a66dc2e7152d32e6810865f205120e61f78557107110fe2cf85eb087d326e2ef8274842716a410985c48013437c86a847b0011325e24d8803a6b644ba004d0d51fce436c7ab80091bdd06760ce8802992b32540bb81731d9d325600381711cc9323e7f98fa702e23c22646c0811e6d06760ce817902e23912645c70b05393226802857f2231093e127816c990f0d641a64c838be208ea63fd12509992dde2498b7698fb18c463dc4a5094600da50ac4eb09ea28523a8c59b038a164a2dac8f3178a171a21fc7a50ea21ec42da843f04c6174a628c90527f63142484c06f121200f4003424f849e0d5263bc07923b531ae26985e6876319e493183b118cb08049d24c5f8c7e49f262ec37706ae0d322bbc577200215d45d745778aee2eba62dd3a30d05314601e80c900d5313e03d82c123d12e162a9860908d6035c54443dd8be22e149fc83dc989b1814168822905412a2623587ff08c92a165448a850c062ff2623c6790cee4a4c157846f0b821822621c2af0c113106949846e987f5154315933a8e3f077c0a6871e8e330ce438c8ecc987b18dc91242558cf20952617c1cb02d11c7e1b3871f0671308e9dd82b88f7f1a0c3cc855d280d0fee27a83fa8f271efc3c994068bdb308c56885ed13c130b632185e30cb130a62d1927e9847178c9dc4c0d83861b22602c2c301a6519413391aa970b2e142e14bc3806600840884b0d803200945864b85a65608cc2e44b0d8222051219cc36706712c262a0896e8eb31d648bc81648faf3e447b48f871e461f5c6c14b0595f625c40ef8abe95ff3ebc5c24af785960b248284aed82964ce2570c107021a00da569d2a722f51ae60d586b8801f03440074ac38a82482a42bc41f10ad2ac622c943e953b0d7c93a429d8c060a72521c0cb1e9d27d62d6934080d316b403449e38a864c1230fc477200d063630f818c938b11cc627497581963f7a49cc0c12889067e16e819e921300ec768490582e2509a468c54b26490f1e0c183c6915701dc72448a98c724bb23e1c6390f85202e2a0880a914f19144e24587835a161a25cc413097122962a68f6e903f0d749f047fb8aa647aa3c8c57326a91e163008e508ed70d5c94e472f8ade1daa387d26b08d5069e29781a68de3014c39746b98186525a2f3c1b3289516e60f783ae831f072c073818f0de10c36313890484a30c341288425083a105c6fd430d9dde0c3421884291c090c3687684371bf1092649c90ce83b7154427f8592831b1894316832082130f9c2324015802a175490d8b0c802b162c57f85d5161a2bb427780150c8a195c3ed879926a62bdc3e987a1021215042a18c0515c225d41b0849d1852290c0c6872b07a20fbc5e141098baa2c3457686450b162bfc2778015061a2b0c851855d02122ac449d830d15860d941b38fd68213162c57f830d15861754586801515da13bc32290a30aba195c3ed879926a62bdc8628633153a51841b286830c4e418a00ac1db160a175458690b9002a162c57f85b915c215040ed8b050f0a0c3456181df12ea175458685e707a2092473383190c862c2200ac1db160a0c34561858b15fe077c4ba81d50c0a290c7e9809f227a0d84084801524460afa2f3c5410d7116e60ed8b050f0a0c34561858b15fe077c4ba85d5161a18fc0858aed0c8a1c3c56985e70cae1f4c3d09195232e399c52191890a762bdc24e848707a216e2387c30d1586162c57f81df2332)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x157c50147978b3e0b9c32582470bbe1e2a38fcbad164a1c7c4cd479385ce192c94283388e0300642c480590c76154c33d83630de63c14a0b8595070a4bec12a46f3803221842b68b61017916563278f05181a505a2c4c0590c76245c89e8acf159614f41a3c067146a181456887c90f4623ea07ec55b0a1a479a02ccac700b203f45c884e50aa647fa07ecacb01fa245c56a8acf0d0a1fb2142c86105090c3e1bd86f2850b00640ff8d5b0ada1a043f540fd80b2245c2c080fd068e2e5c5c78b5317262e644c986010a7e0a14307830e868f016407e8581122e019c551834717462ea44ca8ba70a8a18043e487d50b290d1e56a8acf122e259c29e84910d7a0a1603382851d661472142c0670f921f548778b25176e168414241a580323aac0908c65213d016602c8ac681fb16245c84059954601640d2870117220d1c48b806701fa2e8c5d48a6517422654302947f0fa6165207ec91700ce1e5c3c98b7314b22db44c6860528fe1f4c07e47938fee18144ac8a67029a1e4c2af8a628fef2b5403387c90faa43bc0338a6b1c9a2eda3cbcb6f175626640a687930abe2e72380cacb034a016448b8b910f2e1fdc3028a6f14ce1c0453147f795aa1fb629e87c780ce0fee3e487d507f51e5e5da8bab173a1c0629e84910f8e157c3e987690f021b841e8851a834b01645678acb1722245c0d286bd8c02005232dc7930abe2b222c0d13d008e0fb681791d307d906960d2855b0b01069629e849100ce3c543f1932d07a2462c07c858106c2027c98181a508a249722cad0ef174903f68778b7080b3245c32d870101fa016456540fd8aa61654272859b1222035454486bd014101662a9805909ca479a02cc68500ce14f42488eb907a203f4228886b00b11c060338ba3176a29a45d9853d0c0622a45ce46db8aa6166c48880d5122a2a2435ec02108b51a16302860114d9196e56783eb0b121652126c53d0499165600a86010b01162600c88610aa613942c1c751023116060338ad512ce39843e983fba1de2b421f5c09f25de0db21cec39d108d0f260288914874b19145ce439f96f608a4168839d99161ea2142c2e70c8e1eea138c493171908ee2f18a0683c71534991411786b6463a08ac54b269102ee2a584ff00c902d62a5856b2639019e334801480cb15ac2c940638ad650f42ca83c880b319ac89a4049803201fc64e8037224a00a61ef88ce8033012400c832f19ba0062012c3b307b100664198f17004a153443d801900920ca408a8025112e0e2401488ad110e21bc44884f5224e1f4c3ed87690f320fec4458ee70abe4d4c0b886bc8053019c28280bb098e1122013c48f0fe90066012887b115a012479981150a72225c03288bd0052196c3ed879900b2141401381d50032160c856855d073e1a0a013c55b1619006602485390032009c0ea85830aba1a0c1cf8c8317710166024806500c6051c97093de8053225c277888a804b019400c8027004a00a411d8bb90c0e40e2014c05907d617c461685c8804b02d402c887b0052009c08a85050be202ec2d580248177012405d8063022d009602481150652141431f8067004a009c46c82f90c621304224411782864d441ce9018816b016431f804900ca30b4380405990f602ec03287ed11020a1405a805904e609ac08b8913027e418208bc06526fe331c1d24059816a012408b839d0652016208bcc2d016a0124032806317720e7c18e805990f602d43f681d5050a220444b8413022a1a0c2ae85810db6150c02c891f117a428a05ac28510f622043f688970826012405d80b500ca009400c8c110b1204f41948115185a078c08b835d023e0e8405088a1062e402442e86da822f30b41428065022e09ac1388ca90cf5045e43d88970fda0a146088589027a012408a8c2d03c60ca444084130b021b6c4458059915a221c32e87d10ee21f643d887d30ed219140668059091e045c6bb84dd0fee21bc02083b328ca03ec23986951e861a142d2927e8db701241c4882d102e2064322865d091e1b6c3e987d10ed21dc46bb84df007a3ca22c0c581105a205c40c86450a8245b22c0c5430b021e5c3ea93bc83c70124209838901760194012855d25061a0c0b2839b11420c5c01e85790362078c807817104c63e022c4c7ed0b110dc67df90370af240ca142cc2d121e23843f6804919c60ca409e8ce506e2034403287f911420a1433d8c09181e20161308c0a850b012405d80b5004a0064013835d023e0d5c14247f98092019c0328063258a0e6c6098c011816300c60b81b905960c0c06f84730ff21a2a142c0a1050a34e4413880499cb01240328c07258a0c5a671c90f18231fb4586c063004a0064884490f91c204fc48743a5874a0122487c04900ca304461683a51ba9238643d88810fda02ec0318589185a2c346d9891319c92206487934486e31fb40128019022207540328063028230b41b88dc28e034b14137437180920e240318d611aea36c40d680df04c2376c1cd8df305960c0c96a870106e1162603180250032162242ec17902e23db41338e4a8fdb01240fb88ad10f630b467187ed19f604f442e888100920d7c6168d03073619ec032863d11c2302465482671959340e0248c2d075a181c394867b11c232ca42ec04906be30b40b7841307120d941d68d030c0e4f9c33d885d11c206bc6248c09007a) (ReplayFast.packedGroup 6 0xe94567863500c60164033858b09322a8c56685430fc647cc54782e7146a2b2c24e854b002a168413d8f19067a1144612449980b212f4565427d874a2b3c31a806300ce2a8c30d88630aba1c8c37f814d0a7e1f8c3e5851d231647cc3d286150c32147c19e807d04fa4f4c00a427d8c2a21945368a6b04fa176c7808499009616ca37fc0630e46019c37f8959132e267429d8e4c8e470dec4318eab245a17dc437461b959e019c2c5853f151e38ec568458b92ce1bfc03143a5959e018c55183a50b16218c48989168b17016430d8a8f05ce162c3918aca8c3718fc2a8915714ca15ac3bb43a580c60e944308916874b2b3c1d28aa300b218fc031855122ae510c51a8a8f12ce23440a682e70c6a019c30d801491a3124c564472384f612742b5943d11a2052c228833d0e463fe230dc5a104f6186a48bc8630ada0f4c92047f380b21624031475190c60ca42b783d310311bfe41e80588b130d7462f43a5850a018e0318ad4816b1d4408c406380c602d411d83590d0a018c05a823b06b229a43018bb28477317c02c40b580c602d411d83a515a2019c2ed8643159a121e2a1883a874b01648fc8966847702d4031805900ce2eac8fc8589133102d602c823b02ae02d40338ac91596259c322853f25ce20ea11dc059016a2e8c0ab89990a7e0e9411d8bb080c72b3c35e806283fb13bc0fe4063959e0164031891f0c7e121c0b78363209e245a243c91712ce1bfc085849d090e0f443f98ad0923f018c478c0590c7e055c1b1912c80c7016403188f111be245e0338acd1fc62b22478d19712cd018e02c8acf0a02018c48b88f10de621ea48bc0670c6a1e6c3e9890b15a116262a18588922b1b6c896477f8efe148230dcf1b0c3523d613d858491e34f6c47a88f0922715ac478490f8ca60ca438148fb87d60ae2470c79f0f5616121d2c067074a20ea031c551093a018a46fc5431599236e4bd8543164123161bd949d0fed22f69f4816d115b15b434148a1a29a1a0a43fc16d2891213696e8acc8dff2b3429d8aca86430d8490841a5a9120c820abc5590a02479a02cc1a500b20ddc6e58157065e21fa2eac0570de90e3e2b683d3281602f20abc059034a055c1bb85f7071e07bc91682370baa072c3b545d5816e0ddc6e583571abe18cc143801f0dfe0284234438f86ae0ddc6e583d3075a0c3610080bc82af055c18682dd179d0c361bb8dcb030302c454e81eb0179055e1bb8dcb06ae07fc2aa8181075a0c3497f815707a50d1e2b89282866f358c0b382f7250d0c362aa816485d7191441d41a5958e2ad40d282eb061a18ec02c81a5232a245c56783470a9a4c8c342854d066e019c339870b146a0e3c1e8846f109a27521a3c3470c0217521a3c63b232a0cdc033879b0f2a2b345648acb068e259a00cc01918fd225e00c8c8c9123006463e488b803231ea1d8c01907611bc600c86f0910f006462d488180322b821eec01907b921fe00c929e8e070064381487b80322efa437c01911bd08e600c82388dff006437f411980320462427c019109d21ae00c943090bb00649d2483380323d42416c0192655206600c939a902f0064765480780322e6a3fcc01928311fde00c940c8fdb00647f847eb8032489a3e3c0191d211abe00c93ca8d5300649b542f580320bd232dc0192551165600c91148b0700649d1454f803249522a3c0192731125e00c93a687f7006492943eb80324bea1ebc019255d0f4e00c9176817b006405e4037803200da1c8c01922490c360d28acf0fd60c3456a434783be4d4a176c381218a201c2b841a580320694286855310c2160a126c7ad24fd069656a801905da21841a381a504990d1e567830d8d7a019c4548ac885db2b3c02c835b26ae0bb41f589f485db00642b5893085d73c3456642d383aa51820fec55f092d059600c81fc80b32b1c02c854d159e0fec0b28aa300b2245c7f482eb15920b4c56842eb8032415c195919d118a196a169c649091e27542cf8067146a2a3c5bd82e72385059656380590a9a2b3c551834700b20fec48b8165066e2b3456486bd156a275400a8ad100ce1f8c3d5930b0b42139c2478eb907ae0f4c3f287990c9244cc17582ed09ce019c4b3887f03be1aa4a03839108ea158c16782d30d5d059600c864f0c7615ac6e780650d060594a1e84a3282e165409a93a70386182497d865f08de0c3462283f682cb07240b284a50eb10d1e56383fb00b2153c9ac89170a8e2b3c5668541068d151e2b58dcf0a8d0fee56380590f8e1c0448b8b91159e2b5419b8067002a18041fd47c780b2245c2c08701159e2b545c887c70fd7150456647c78d0a1f1a380c0190ad6373c5df45899fc62e722a3c01912610e3e30280671d72123c56443378a8a15044cb430984f60cda07ac0f50a6905d6173833906ce0c2475b838f01c605d40a886cd0a8d09c61978852834b15ac5df4059922e019c02c85890e022a8c0d28b8f1726280458e8b9504e21e5a0d2caa300b216243808917034a2b3a380c01920ae0cac1bd88630c0e0ea41d7938d04a906965658903079a0694380849100ce1e5c5684701892228144a48a090b3e192c3f588da834b240c4bd89e9164a0cbc0d243cd8c9e0f320d2cb21034a2c7c52383c326522dea32dc6072735162656385890e022a8c5658ab512ce2b340a68f0d0cb51e4e2cf87928fd7)) (q (ReplayFast.packedGroup 6 0x2adc18c86030ab6285c89d8a5a942f180c32386570fa21dc43ec87b1091e29f452c830114bd1ac655e8aff0bd2191c28d82d70cae1f4c3348635156e0c6481d86030d622f3c52d8a1714a52bfe28d8b4d0bd2191c16b86570fa61edc3d0863516f22dfc5c18aff091e168424d88470fea0f441138b4f064201a25a6c51b169929f604f8a7c969b17a455f86470cd2180418c8ab68a37146c8cc911e8a372d3455e85e90c8e195c3e9878102160fbc4948875091a2aec55c855f0a352d362f486470cae1f4c3d085e9232e2c225a4c3e509fb13f462f4b4787a230f25a1c5e90c8e19a441d4b2d8cb21f4c3db86010b422fac43c9130914b0f8445241e18cba1f54334863503c12ca62ad93e6964b168c591c24716430ffc2e947298be21ca258fc247158129361338a4c8f8f22d43e3836c961f168c3fa4b0d8a863a3a584cabf108e2b864e9822914652b3e31a895f03c12ac62a08a96953b0b9c550490d8c022432180c48f0c8e0c0253fc3ff0f81243676385a102fe21e611383d1064120663008e608603168c76983ff0ba60c043e044fd90f24bdc1e584fc83c325840f08a96874b0ca440c437f86fe0e92462c37711891bce2b586f290af243442b428f8c160a3a3e7c0c90f9d264e2a68ab08b4f169c4c9451b8a76146a53ec5411cf90d2e1a4834a94f719a498a45af8c6e16ba53bc05b27091aa61af86a88d6b018435a42a18c0a0a8218cc5410631053e0da814e8d8b00fc362428f8cde0a3a067c0cf17c500360d8800c925b4f6c496480b8c02202a403d2a7100d0c86190928926051a3e34790d892b3256427a90f2895718d42d08beb09561a2253ac9a10a7e2ef24dac53b0a8626d24bec97d0a8a14f44c0497d965214fc4be4a6994d22fda538cb2b0a822d022a3c3830a8d29be5bb8b7494db07fc2aa92e301ce5122535c6e120be2b92534c543138526264c4854316c5299e57e854115bd2996100814094c729ec53f4a5d8cd619a44dc4a57952e13d45484a5589ea4382527cb410a86260a0a4c14901ca051a526c2c32875289e0e781cd0d050a8e17b82a29443191c3218b46942f168c013416182c2285c29a862f1d11285e0b08536942b011c89642a387f60a8c1074a118c6614d2507c023017928369f285709413005455c8aa71472346c5494a079d6a3db46d48f66932b1ca41f388f90c1247bc4ca48b991724032397c54d0e5d0e3e340838e940b1c8c7744a0387ca21cc11f844a93ef44dc56f49f3968613d4596495f92be29343008a4e92bf180c3028b489237246c52e8b8892b7256c4af49e994ee29d43018bd28f9319a430187c8917b2b742758ae88b6716cc51046b19716180c52f433783960cda20cc6b1083237e42158e0482b322f40ac856b0d9126b600a8603146d13de27884f71781269613d8ec0933b0ea41d581ef07a5266e2a888ad0a0204624ccc66d0cd2295a3c8c79114e214f453e499795ce461c56d499387c2170a2f6c6531f8117a62f4899307ce17b24c9c5e9132e18f42ec85c30b4e264a4cbc5e90bb21ca42f646858d0a25a42a18ada932b169c37a49938bb2182407786f4931b0fbc2e144cf942a133a1bcc32906f2049e093831c85af0b5c5bf84eb16f125664d689a48017002c77648398c5a20e2498c3ef26c251522cac5c907c2165241cd3170b890f8e1f183ef1072170c2d48880923f45d49d548ad8ca60e1445645e98bd2277c2f18b028bd3176c2f489e0922f4f049db82b6922708148f5458b8cda162a0c3c1870801243e50b905f14212436513947491e30f4c30448dd893a152c46948d19036150ca3d48658c7e127431847f3804617643dac3fb0c11133e50684ef141d132e2ab83f1099613241ef888087e3155c24f839111020fc426747978a9a219c298809311151e4e33a84648df7119437d846a8eef011c8e64723a2c2005238fc60901ae244237fc1350b2d1a4e0ef896a83a712740e946858a8a2c220fec53b03f91526101885c816b142c05a40658a920192339c5450a7a26d230dc2f327f918661bd890e83a718fc0e945b389de285a2c5c66916c914761bc80bc897b40bc1b688b500ae524a1ccc3991725126630087b481770d8404f855b0345018e0ff80b080b3016403191b101750e9617781cf0396271c193427d9f4a0c9a05dc059017609f41d291f9159e1a145668967156a150c31b806703be19cc39c839513aa0b4451a43a580c601642838551110a02d213ec0bb11fa016205dc06300b248a405d805900c609f424e8bc7074909f655a80bb04fa126434284bd151e18dc1b38acb13aa28d456682d10a76515a25ec63700ce2d345ab8b0f13e629545aa860504520b4429d86730df2326c5ad4499817623c21d2c363052909f605d805900c62dbc5ac8a69140e09f4168869304f62eca184c367061102ee02c8063159e02ec9ed864f03b60fec2a59197093a18fc55887590a6e141c96f935108be041c44086f11845076e2b78f050392237205dd2290176465c5518967151e2b2c0a68499074a076a24cc71f16e10e960a6863700ce1c643cb849316d5076e31b806713ee27a45018a0909261e4a05dc0bb0de6076a13ed229164508ee1bb83570ca608ec431406380c62b5211dc34b1219018e031827d06ae08ea13ecacf04fa1fcc342427d80c6016413e83a515964f6c3a843a584fa) (q (ReplayFast.packedGroup 6 0x8d40ba80690c7a191c16b85e90cb21f6c3cc87d10ee21c5c3e987690cd2195414686850a36144419884f7219208bc11991b520de044407c8145022616cc25682fd15fa25cc5758ad103be1f0420a93f085fb3b4c12382fd13ba3d644a145b393ae091c56f41118caa144434289971dfa2f0c08880e508163d5486883030af63d4c6bb869289ef0f4420690d10af6417c5358aeb13b2153476684f68af72b5c56383ff15bd08be81a863d0b5a171c864862b0c4a0634025942f21a241bc1d9820d045e1bbc3a183db082a435a28dc28d0c8e17a432c87dd0e721f4432a86350be223e41f38e5b0e520cc42ce90cb21b60f748da90730a363bfc2bd84ad0d120bf41c68c051bdd15ee4eb884915bd146e0728f571bde0c0c602838c897b12f44b3423582ea01a431e864705ae17a432c87d30e4219a42ad823527ce46541b08a09060220ec27e89a5095f28dc2a08a3c8603191c2f486590fa21dc43ec87b10c0626b45208301146908d647c87290b5239547f5823487332064237417582ea140403483ef064a452476283f123b905d6034864705ae17a432c87db0f321f643d887d30dae19540ba839921b230ac46f84bd0a8612bc57344bd92d625cc59289428733155c31e86690c8e0e6441d8603097a2b9c51c81df212a13de9918aa6897b155c31e86470cb21f6c3cc87d90f621f4c36b8635095e12f451e8afd15e2168c24987f514bd12f6a0381df0abe425451d9323155112be1f785571856127443a80f909562b3457e8b2513b912aea038aed1e0d0e664b589730b464f9ca4588a712cd05d61f7855702164f9c49494830c4e128423792711f2e312c720868280d317a40ba8069117a191c334860117d60e64257883a873318043348399119625a429f8ad902fe1394032439995ae13c45638bdb02ff295456b84ef15b503fe27b839880d305d432385e90cb21f4c33480ff00d205fc4b8889f15ba398443d916082ff191c32c87d302fe0f443db92cf08a244ba0bdc86110f501a607f817500d205ec8b0406982ea01a456e80ff03f217a433488cb0a7a5024579417b86c22f6c50a84bc80d303fc0ba82d717b6191c2f486590fa61edc486806900b23e7c51b89a5154903fe0ba864705ae17a432c87db0f321f4c3b484ab0d0a23ac4b88afb15d22c1456e80ff280e42540fe83d10aba2ab4579817b0a9a1192255c4ab02ea17a457d8ae915ba123c28d8a7d22c1146e57d8541168512ae0ba864705ae17a433486011076191c2f486590fa61edc3e88669121a27d427e82e7134a12ac51b44fd954a150455542d38216285a0bac64705ae17a432c87dd0e7205d416984e50a36055c48a84fc8a37191c2f486590fba1ce4334851b14c616cc301920d119615ec57d451b89ca19a432386010b422fac89888cb07a251ec29d92df25b10b4e0ba864705ae17a432c87dd0e720b4c280815714a613f651f89df27aa0c92169c1750c8e0b5c2f486590fa619a431a82d309fa1c8c57d947f12e113f633486470c023b1c46888ca85a717a45e782d3147e269455642d38cd2180428d88ca82eb18fc16b85e902ea13943478551264613f4556832506ce0b4a27ec55109ca191c32c87d30f421f4431a860117d6296c47b83d105ce13c427e8aa28d1f17a40ba919709ca1c74347417582ea1404379916882eb0b5c8cb81750c7e2c142ab909526462ab20bac5e905ae465c32386590fb21ec447590d91856237c0ba854314b225aa0bac5130a7218fc25486470bd219643ee87390fa61c840ba8a5fa6462aaa52cc543128617844b949158a0218fc32385e9122a2faa529c5010c7e191c2f4817f122b0f4496f891491ef191c32c87d30f421f4431a860114b60b9c55348df91be259a347c64709ca23dc5f5868f11d523de47b8e7117b923de278805891d719a430088ca8a37042c32386590fa618d42d0817f07a224a443a848d0fea2aac29d8aa889670f4443a43f19eca52041f8945485af12cc16b851b0cd2191c2f486590fa623ac47b8a330c062adc730896491ef146c2f482d7096623ac28088f7093a1b6c8d448eb8caa0cc455c88eb156e13ac529850b0be24372475ca5911ee12343158ed307ea23aca40839091ef1404a2a48a996fa29ba259c8f70a3617a4259487b8de621ea259c6690c8e19643e98abf14be2fac3008ab9156e12cc4544a5f8ed2259455c8cdf156d23de16b851b11ed296e33485a10b6249bc3444a598aa218fc9918a9c91ef17a428086470cb21f4c3348635157e18045f589650f360f4429f92df15750b5e16b88f694a7191c32b87d10ee21f643d88ab9156a296455b48f78bd2191c88f86570fb21ec455c8ab515822c944e94819a36e477447b42d78caa0b5c2f888f90b522b0412d83311092274a16bc51b0cd2191c2f4887305ae195c3e98965157e206455b48738a0a1c76615871d10e6127c22d471f8c0220ea358c71f0179146e28d86b114a6055c0fc8bdb0bd2191c5b486570fa618f43348635127e2a74a0b856b16fa1f142d18ac094b30c045604a5382ae2ada358c6b10cd2191c2f486350cb21f4c5298ab9157e13ac24785a100d22a743e24a538c8e1edc55f8ab909d62432358c5e90a362f6c358815716d11ac632386b1142e195c3e987a11611285e0fc8fd28d63042c55b451b957a1ac457f863d0bd2191c28d82d70cd2) (ReplayFast.packedGroup 6 0x4861948375024116be31f85ae851f0a3c36b883a91bf474437b48dba912241a468c081010a14d2463d15b0a9d22de44088748feb22dc3fa8dae917b4eac2da487f83fe1554536887e8e070dec3298702914f111c2cd489fa8260f4a43dcae5029a25aa103d0351bd609b485541f383e6081a43cc55d2345213642684f925b921b633c82be909b2b9c2788acc84fb09f4741484984d64182094c65302512116140844b00b1206603f84f71031210e980821e8157020c05548199ce650b2055c02300fe02aa3eec6070fb902ae055826f2859200e04c80bc8ffb0e1405e4129870a04a419347f5916e37041308dd68fbb036c05e47cb91c2211a107c20f02cd1f06173945a8d573a3c355883a8f4b1e944d08493134509362ef85a1283609323d2c491091e26aa0d1c1a3167619245a541a38c9619345f24115822a068a3ccc4e716611de62678a251432139c509474d87fe29823a1c5f113291ce64df89a909ce26c2088c9b502211cce2b7815f27051c5e00f80a0800f393c75d80068e2319b43348b668ddf05a40e481cb0d0504962b781248a2b00fc28a439387820e4a376c08501662a2236bc60d0ba51aae321864713e51a4e2a08b628a8b18dca34441b9a9a3d8c216841a886b10d46a3453d8a7a15144d543958c5e0e52256c8cb09591a3e422843910863822345cdf721d6108487342d385a62f3429f89a88ce743a46fa842121c9174e31b87788af73af4754443b881a108a18cc647063110d62bd8ea2885f40042108ffa8857174c215843b085e10d46fd45d38856174c21884291c25174e700843721f1146e01983f68867377485e8421216d10ae28d8433085610b470b44339c1e10cc88b45a98b52171a2bdc43708423a7a1cbc3970af5158e2b18dbc8b67233c7b283908b5f15448ab457ba1a2426c6f54563a0d21084836451ba1fa43d421c8dfc89ef13dc9228db304ce40a227bd06114164042271cdb3208e108482044df80aa0fda103c207017910661618418896740c42109032847b170411e44ab8956370c20e8dc08957109421b907c892b371483f842121111066065826700d70b64388806a87e32e7c5f38bd509d22eea1e7d2c312390e764018846873300f401d800683cf03240f3428188321252124c24905021aac6f44397872e37a420e8de4872f109482943958c5a0f3a17ec22907390b4e2a2853d13750a0684584151bc508be31b874c83f318e43e587a507aa16c430a8eb883c31bcc2cb41a38aae425c22d873c8233154c4568861023105660ac896d0a7a25a20acc5450a7e2b620abc7a10f6e043624d9311225d03ee3398bc90a7e269a07cc2ef13261aba034c6452411019632284ef1239006600a8065003203e403480fb0e0225f2032c5e90032019407c81f90caa0c9496184e50cb21f4c3e887210ee20bf207dc5e900d219a407d8603145e05ec00c40f98caa0064280815700cb01940348a9880cb01a42f48065072e1f4c3d08399108d019603280f900d217a400c810d152215144b0410d8a7207e4596809f1fa60d8432086450346041459381590a7a0574599406581f20064034850105a60434322897f00ca14fc140410d8bd200642808beb07a24d9c96f849f08b64b3a07dd2c3107503e603485e9003219a407c860112be01a4463887a81f34ac441d4019803201a407c830100d203ec54b854312c1041e7b294832676041c086882c81f70fbc0858875045e2a5207cc01900d203ec07c801900d219a42f4865d0fa61f54567822f03c20c065588a9083c3042c0f0422f8a762a5a0f0ca990f42126c2598a9481f3006403485e901f203ee52b8a9709f214ec2a180fb130230ac46d40fba332447207cc67103c219c4961822f1531006600c80f900d219a42f48a571d1e0c0407d8a968603180c0348a2e81f7295c32e87dd0e721f6c3cc87d10ee21f4c3b48a8d1fd621b44388a91152625848c381df280e03ec180893b072a11d42b182c501a62a6c3458a7f0d0d07f62a693e681f300640348a5700d219a42f486350cba1f4c3cd86011531006603484df0032139488e85f1126100660348a970bd201a433484df1d1e180c51785e900d219743ed87990fa61b5c7b283ef0aae52041f884e309ee006407c8a92803300643fe40f98aae03e425f896103be12ac0fe8a9489ef01a454644e387de22d226fc0690cd217a426f84e31682180459a883a89c713bc54944df80d219a42f48e8f0c02257c58b8b41166e195432291971306077c39981fd059a2cf425ecc2b248112b68dc8b2a87331bb44e74397a58619621b6c6590fa61f543d085ae860313d49f84019846600620bac1f902ea2f6c04f91491fa60c941b683bf119901a60348014845f19643e987b70f4216845f58879108d05d631e839682232fa429f89bc80d31954034811109ca05d40ab93f3045d055e2a983f102ae0fbc19883991d8905d6272817f02ea24c42f8884c82eb13e4901411180d205d40888301045f05ec4a386470bd219643ec87b10fa619a425684bd045e3982256cadf0af616cc2d185d2860304440ba80690c8e17a432c87d10ee21f4c390865505fb07e42a9863d17b624fca0b93e71fd628242ae856b04aa066c7cb811309be138c247857a85af168c5904235819a01b2088c17500d208d408889470bd219a434288cb045f180c1808a388223)))) (q (q (ReplayFast.packedGroup 6 0x12bc31d8685232a13f4142815b13ae0e7e1cf80148d27056c14686850ce22f3c27e86930fa61edc00a827b26e2299a349c17f0cb90a164fa87c70d0a0a140ad828d179e1e4429c9139280217a4349837b0d511a4e29c828528021e440ad868502da1a4c5388a2105ce196435487d30e560d9439093ec8f8f1a1429c94848f2322cc48186848e572fdc2a08bd28d53049435446938d262d72257cb0f15f5056e3c884af0f8e056c40688b282b712bc342858105de1a1458b8283232a25fc023815b0e5640ba58bc68506c20d4c0ae82848f8f1f1c3428feb15f52c3e2a08adc8f8f15043428feb15b91cae39587c68f2318ec3428539161e4d64342918f0f212c3e3428361095d27d655b8541157913a627491ca9117222c3b991a315dd222e3b484b517aa2cc45878b5e903f4bd4405ce8d11151246248880a82eb0d840ba474985821d22339cf0b0f2e218c1458289064e073c10a922d07d6207a21dc43b085512ae33984ab13e92c2601d80431acd03de315862d01ed260631b8980885f2c242174b0d961a2c5c6cf841d1b412c5e21084251ffd2c367fa8d9d086e3fda584cb09084e107c6cf4b099fea10e46ce44ab886e109487144958956125257fc0c9243a29ba576c0c9019a3cc2570c05708d12b3e11b8cc115872794a268a4495630d7c5944aa989ca0462184c60306112a762d6805889c7138c81f8437083a36ba545cd8d083a361a0cbc19706c509a61ff826892b308cc118803687330e64036442f885e369239cc9590e7129fe17a835494fb0d8c882835484d329f453f8e0b04d2370253fc27304ce420a53ed0bb1bae09ac82e4a6f819201ca536c0d1091129ae16182611bd9298e32f860894bf1d944604a5b95c22afa328c651187a005252cc49b0029287e5f88b3f048e287a52bc27b053a4cf42c24a558aa618242ec8156834b06942054455942e46b422a4a53816e0e1a50bc4710fd1230620a84b088f701ec46041018d821d1426c847b266e040250ac04100da51940648fce94174c0410c4a098386071478249f59be210746f949f38872107c6f8451b803a146a4dfc41d1bb526ee6e989a7084220a24dacd851f4610847d049ad9d2a35042108e9693570bcc8bc49a988a20e724d3cc951ee232547298ebe87eb4fe401b82330b290e4631583f50721269631d913c80170f9c39488f925f2002c416468f8d1e44324d0c6450c862f7a0c6c18d081a170a4cbc4f31e212656421825893070f841f986ae930318e456e47038e0619e4489497f86b248fa4bec6771ac6087a4b4c09901b5258e1ae8702887f0ffc7bc843f0ed919462d6947b0a8212bc11489d6863b276c1148a3a830f194431d8187063925860a68af892bf15c4431461387aa184a49fc09706c522ce580854115c521e624784e911651e9e1f582ba8c270ffc324905f0eda1ec45ff45b18c2616c23b7c48f10f1184e309876f0f4d24c65808e6315c520ce3298832923b3a3426449158aae1192483c5430a7613bc4d5476f8ede2b0a475c6232279238622883d1192d21ee00d802f07ee500a093c385024d2156854801490670e046a2480d82da0062395c55b01363d6a142d1cf267e2b6a0b6c5e902d904162ad835f0ea6512408293e882db0c642ad816d22ae4f5c311858106ee4e24419416d863207dc18c816d06fa0ddca4e8285017a025c406428582da0b84462416d8632156c1af838902de0eb40b6807f012e19ec7af86830c0e02f412e8ca719ae34340e781cb1a5a31e464880d1240d05b618c835f050a156c3a99449020a2f3c7af86830396347c0b646d78c1a1bc2142c2850631183601a8e6a86330c6400c449987aa2b62243c6550bed0c662f483190c7e155c8ab8319204a4b0c00a860109320c6424385570c0219a441d865917d643643e983d1093a1edc3958ff908a2234a243c6690c1a121c42a8a3c8c1b258c13d895689330c642ab863f22ae1262295c3d10f09126618c9025002a4b0c32c87d30f6e2fac30085a107a219a4044883b093214fc30692cf155228ec22885d089331edc2d0860112c6255c13d85fa863314ac18c80150d0a23ac24c464791c2207a24cca570cba12643ec452b802a19a430083190dae14ac323868510751b5e00a896112ae4bc44a1431986320e3e1ab8377254e44b430e838f25050c6618c80150c0219a434288cb12c214ae52b8b0d152d0c6648a80150a56180433483190d0a232c483452b802a19a42d08089123a4b0c31b89310c1a14ac51b8aa515ae2b64173814d092624fa295c5a10c6e1b5c1738a31154e13ac32b87d30a56274236bc6690dae2a9c51c8ae510f6124449fd2850f8124c69618a2f15222a4c27586570fa6273c295c7a10a552476961896312c225a44b582e70dad24562a993d703e60782486c7fb00b1241e5178a5715162a5c302866d16190c664ab896312c225a44b786050cda0c62306c1f3281112661ae82dd0931182e019816686db18d41b6860d0c164f42406c20101b507862a981e08b670fbc2d9479784420a2a094c2f3025100a624f802886970d141a5477f81661e5a026c53f0efd012602680488e9303443a442a380560a8a2f6c37b0bd908ee11d880c8aef15742bb40efa8ee03ba47bc201075d12b62568e8e91c30ddc916945907d5215613d8aaa8daf18d4275885486eb3074678826d1979) (ReplayFast.packedGroup 6 0x41bc2bf80d107b2104c9479464801b41b41ec84130006139409d81311f9636f479e818f20d21104222906720e6519401186950d3a1cec34680af20e2005c7c4800d20b242b438983ba815f519434f87650af211d43f44017834e072c417906a801b519434b873f0d2a1b04011804120d206b402d80d100063314664807901c6179c8eb864d015e00343aa907108e241ac1eb92d1078a419417f82e9002e082c01b8053104a402a174c3b70772492a057d4650d2a1b048eb869f0eca010400180af05d24194536857907ae41c2174c00306d22bdc794816f02e639e41538d58831f04ec7e581311e7a06b46de805b20da03441ec841308e61f3c26c9071031e111c839802308963e2403c84b10d4a47a41f2905905d24aec73c43e580060b141ddc3d720c90ba66de805b02763f2c0988f3d035a41b406883d90f9e1364838818f088e112c7c4807908e6104c25891e90da2038c83983d109ae136c28784e5004a056c6628cc907ca29bc34a87450d82475c1f3900b007e0ba422f906a85d3056c1dd840714ee172c17487c30d1250dc50943e7882629bc34a86c123ae0b340d691ef056205bc1f38aff27220da4a2b85e9150912c66de8699127201cc73c83e52159112e83981cb00460ece00180bc831f04c479e813b1f9641b46de87cf09b241c423983f901a20f646628cc920ce112c020946507663d0c2ec86950d2e1b042588f89031e069c23244b18f9e135c26d805b00f2038c8eb801705d216943c543e581de40e21edc03b256d06560b7819507c90f661ed83d902763f2a1eccdbd07b2419c836857d20ce41b4a32869f0eca0324258906924d613f21f2cd9b1cf10f661ec83db804a41bc8a28b9087b30094206856300b214441dec5ef10a500961f29069004a0ef41ed840a804b36f4836802520de0f6c1f2906920ce4b7c1ec94650d3e1d9450b858287cb0094837906d083a0f6c56484d51e7a04b47e5857f15990f6e012906f20da0f9483392df089236f4a32869f0eca0f641ed44c588ea15d45f043d98afe15d47e5914d20e10096282906d098a419c2be84a91b7a0104a3286970e7e00941ec9069076a160e935906a8a33135492d893881db03b434b4457a7861b5a214c1351e790e7e23a858320e103b639f802481671cb437481e4811f15fc92481c0800741b422b906908e602cc73c80ed20de36f406a8fcb01ae416404784290a320704001839f050b016c06782848a3341b4393845788ae419c6de80b31cf203547e580d720b2023c21483bd0816110c83990ad14861a743468713073d115e076906f1b7a02cc73c80d51f9641b42bf808f08521a4c50a869f0eca0f6e50b8518816702cc04783db1f96160c82c8dbd0852115c75e43db9b7a00ec076906f011e10a4836857f03821a5c34f86a30eca10a483680bf016e0e8c04684831dca11c435440ed847a39e407690691b7a41b42398429017e4e3c49c423d81da41a4047842920da02fc06b8dbd20b21a4c83380510e560f6c0368a43007a41cc7728447098a026411e472ba0da03b4393d06908e610a405f938e8d2736f48348429017e010403686950d3e1d9483680d51f96035c82c847300c210a405f9435091241ac2b981a71f1201e4067839e8a2b297c34f40eda0da4bcc833851501da39e406b8dbd215a02b428cc23f20d503b6214906d017e36f4076823f09fb50d483540ed81da1d82047c4fd011d1456222840e89fb41c405b906d0af23f2c1f58e7901b2416422b80b720da15e47e583eb1cf236f423a8429017e48143e64457851a0a6427e408fa0e2023c22b8e78831304b479e40ed88521a6449c408f811e41a483880ed20e241ac03e80d51f96035c82c806120da10a40c4874920a1062606b906d031248841edcdbd1baa145480540ed81da062634f8765031103b68368475085202fc0768488831310a483684750a3103b606a8fcb1b7a41b421480bf01e2035c82c82c120a236f40c4906c811f41b48388475011e0f6c83586931cf2035c6de9059058203b482887610d32062604c845f22c6419c6ea81888d2741c422bcdbd20da11d421480bf257a10a449c43dba0da11d421486930ec21d7c34c87410eae0f6c82c80d706030c0473c43db858210a46de83db148641ca1edc42920da17649da9067008206241da845707b609b43e54693885241b428cc0bf0905023e836907108ea023c73c80d701aa41640768dbd1f9641b421480bf01e3016c3b0875d0d320034001806c81db10a4393906c811f41b48388475085202fc03b808f1e7a01740dd9142811f01dc836907108ea02fc059872b1f9614646de805b0d2631dc0788f8920ca03b46de803b20b210a405f89390d2e1a8c047472b80ee41b483884750d26003402d8dbc8d2710a483680bf24ad10a683684130d2641bc214841d20ce103483446a981ce41aa349c5630d264bcc8334693a0da15f62168dbc81cf05bc0b98f8901ce15f2342cd7b1f11031675e80c5051a13f6148900b22c641421cfc68120c90c0649c8dbc811f023c046829102de4ea482842858eba23ba0adc301073e0a140ad801505ce0c242d18a66873f1a140ad828d179e13f2180c39f060112be8d992f9094d0e7e1cf85d90bd2431c459439f8d260e7c88188b2873f22cc31d8685232a299c0ad828509fa12bc354839f13b91aa64598a670a82)) (q (ReplayFast.packedGroup 6 0xc83580af20ce0ed46de80cd085a2a7493c40af881a01ce6de856300023b9401e800320d641a423b906d019a4afa024d465019a048a012c713019e1c3200bc51528c9000e0008ee5004a3f2c00180c51cf1000e001823f20d1000e0128fcb20da005c83380731f1201e40d580af01be01240428003017a07448328af7058a41641538717050d037e00080251f9601cc7c481ab00f201248368461002e419c0428003116a06841ad80af017a0744832828915ed02be20a847300c23fb2039c003010a038c024d06d002e419c20a8473004a3f2c0689071009206c42bc81e5090605bc0788dbc8093005c83380af0dc9009600b906700920214001906d1b7a016c06694650d2a1b34012807320d20f14935844520e604d479e80bd0472225c0d481c320e23e248e4906508ea31dc1b581550a26116a039c01720ce36f4a32869f0eca033400b88c120cd00960008ee501be10a200bc04900023b9422f8e79004a41a48368017018e05e40bb8fcb1f1236f42b183990d2a04d479e8101048241c2024c001009239e422f90671dca01cc7c480e120da0004772906f1b7a519434b86bb020501ce042800300e641c4071c1cb017901260008ee5009203147e5404980023b940248f8902ee005a024c07320e214bc6de906f009241a421280c120da005c0b792e9229a038c79e404980e641c46de800100923e2400b816f25d20512024c0011dca05dc240804881c7000c2b980e3047241c2071c4730202495a062c179002d01ce83780011dca36f401e84c520d901260008ee50086003200bc0011dca010c6de801700190096220926a802f41b46de8d9b20ce104c2068562800b037c1b740018002005c07380051e7a039483680251b7a01cc07140258aa204b42cd4005804a00149689068804b009483380e720de01242188dbc8093044c02480e7028d012601280e7002e00040018cc7018a41c40e2858d20da36f40398e791ab24a4c2a787ef123a0122062c0c51f12039c83780010ae6134c63586cb22a61df434d84fb095236f400b893901c7327473c40c5804a419c06290711b7a41b423a80e2818b005c0e58d7b091641ac289802520ce00042b9906d08aa36f2002c02520ce039c8378017000215cc20b80050952154426480eb018a3cf426a94470ef61d1436081012852179c838868520d50316002802501ce12a4833906f082e04b47e58dbd00820324076806c800b005c0628e790236001479e411b81ce41bc0129067082e0fe426a84491591031600085b7004b41b4012906901ce41bc20e811b0ec21a64062906b08be0c0208dc02520d2039c837841d08e600042b98dbd019a120a062c0e720de107400b80010ae61d1c34c942909a213548388f3d1b7a04b449c8fcb031639e2012cdbd20da009473c92d100e7039c837843712721a7c3b2869b0dce1a5c35180c1002e00042b9848308ea11c4838906b1af602140628f8920b21ae41cf8fca804b039c837801720da36f40668437004a1d8434c8f4d00e6402c8f793b52159009683680e720de00042b980cd086e0092073c0010aa6039c08d84650a1649aa08dd2f301cf000c00080171b7a15cc83480e720da158c23980cd01c6419c24187610d3212c449c8f4d1cf2402c6ac85530b820ad494585f681cf142c00040e3800215cc0714017802e39e4000819b198e44b2012c45f031d005e000816f002e419c6de80251f9641b40a885550b364bcc2b14025802e419c0b78001030607b40ff8f89031236f4060805b00ee41b401290730236039c239847120d241ac221926a823736f406092b481cf06cc36086cd0eaa475c9c8836b05f60ccc1c39064804b00ec21c800c802f05bc6de8d9b20d9004e0bf8930801b24e406087f0800b039464e4001a0da003483780010afe3f2c096801720ce003483783d908263cf4002807f010a008c73c906b20e6110c6de851920d100168368001001a41bc2bf8fcb027641c40e283b2800304ec838906d000600140968f3d000211c411c906a8003005c833800d20de000426a928120d10006002801720ce0154012801320d200040d98f8903063bea009c13b20e2071400b906707b2000c2218a0f20e50006006906f20da0f64209800100261a5411a8dbc80271d1436084050026046a002d06d1f96034409d9071002e419c006906f07b2104c6de8005031639e449c8151028e1a7c0e7876501ce063e0e3906a83170344001807f08be41ac03e847109061d8434c8f4d201647bc82c83d7050a4192002cdbd20da3f2c00683d9082605bc0a88e79000a051a0a8c0d107b500160b78dbd027641c4006906f20da0f64209818b1f1206ac3a586e50dc61a6436781c1000a0544289915882770034837906d07b204ec0b78dbd031e06547e5418f831e06220cac41311be50920c7c13b02de41b423a800d20de15d41ec84130376134c6de818f0d82065408d8fcb000a1b0a09dd06d08ea0034837857507b204ec7e5812d1e7a06546de818f8826063a0cac4d303761b043c68c6b0aca3e2428983c6831f033423a857524ad04ee836800d20de15d41ec84131b7a1bdc078c1b101a21d843b180f10d321b9c49c80731e9a079c73c82cf201647bc82c40e3a8ca1a7c3b287e8815f36f434c9464802f00941ec800d07a2005c7e5906d1b7a11240ca8bc30821005e6de906d001a) (q (ReplayFast.packedGroup 6 0x33426e8159096a2b7c1ff8a01172e30a458e40cd95ae14f425a40c59e7e2c2c16981a311162b5205fc08f2812154ca0988610d6102be0018362811f07c41018861017902364d689b502ee212a02ac5910b1a45a2028c0cd13fd000e0b0854d007208dc9f380030c662844298833f0a51000e2a6803902c2014411b93e700064bdc2e092510c11000e2a6803902c2014411b93e70c7a23648d98253079601542de85ef00060bbc1544003803246d404683311616023c123800280ab458c3408a7c80a315340ae835b0cf6188c8b240398a9a00e431e88d900a201540b18019010216542f78b0b06621ca4046808f048e0974057408f80322a7a046c01913c901562a6803900a2284402a808d0a9a18f446c80191422023c19885c504ba181c00088c913c9015601c854d0c7a284404793e702c2041c02a9259114a02342e383f307920bd443383cb1861023e0468f7280ab153401c863d11b2014400c872924ce0cc45858055081e36646c28d411bca05cc08940558072153431e88d900322c2c02a8d84811b1a0449540558072499c6cc854d0e52103c6f2811302e2355c64e90cd029215ac28840518a9a00e431e93e70e52499c0b0851305f60bbc0289259114a02341f783f3011e11ac5448055079202fc06b856b0702194c419840d0c12440c5c88511064e16ec27b812f0c622244296820b018a383c6e28d8d1c1a37d423892d2818b016c06280df210a41fc83b8fd120c201f423b802481bf410c16182cb216103167c18fc318a23b7a047c039011a0fcc452854d24b218f40b0863304a60f2c17783810ca645cc53f408d807222942a693e702c24bdc2d4863304a60a1ca4c405591a2433429a8531006e0d1474640518072499c9e09499218a18f46b18653080100e6047805108b218cc12983cb01be00e412e818f195d00e6397854d011e0144319845904a6037c46c83cb02c2045c0ca8039103606cc00c8ac30ad6193ca3d8189047e02f402a808d08fe45148c185d900b22c3412880d501b20f443288997018a39cc4e6408d94b651ec2a18019158608fc0c4864f0aba094c27294070f2a1da48c98059011a035443780d9027e11bc2ec8dd507a21944487413987ee11ba046c41b08be137c4dd4055903606243f0850700b2451494d8139161900e604780510c661164129949903621cbc2a6808f00a218cc22c825301be23642288161022e0654199851308de1a041aa8a7f05ee00e41f48055038221bc05e819d017e075c0ec808d1dba3b540a98d4e83b33e047bb8d7f02a710e41358948811b03840a986c70d4e02347348e591a7609ac62841d79dc23f147c28e75120a49841d141c18032070419889771efa39b40bb8ed883834ed430385d90d02016409584e30cbe37543f389ef073a27b20d9c051011e18cc22c8253293106c60b0808f022e0144397863308b2094c0ca868114fe024c05e41a180220502028c161011e045c02881958a9a1bb20c5cac319610626a3d81df14b501460478161022e014412e8259043a478c1c08653218625f41aa405182c2023c08b854d08d62a2406a80d7204650242328609276a176405f805107a2021c289881f0296062c6b1867d0d02062433b83430c6216740ca81a103620c5c3fa8061160a00543c28c9700f611dc30f875b03661adc16082450592416a0d9c1d703b22af20d8c9df03621b643d18a588363274c4f189dc8343250c18b8965160a31344ab4195832a25444c889c1189a25720cac9e1062e2b040ef8a81189a2fd20c5c54d0a623a343bf41898cf6188c1a6411782ba2fbc06fc6770c460d4a047c08f01be14bc31940df82c2023c1438223044218cc1e586810cfa0d3c33b8630811f219c2a68161011e045c544808f022e153433d834525ea12742528c9d02c2128c313834111b2020c28980d701aa024c304803708ca1bec2ec85f50436111c453818901be1de47c18edf1f8631446d940df89ee037c18b873902e2226a0c4c81b158651ec52d80130245023e4338621254218fc97a8163193a05841a4854d1512119405f80d701aa024c33b83ad0c12176430e863b0c7e15344618287006a0fdc2098447114e023ca3d881b1586296c0ef8123062e133a047ccb31892324c6048cad197632f401e81af0716023a0b0c54d06b206240b0867b008e062c15f82b70132153a0c5c1890a9a0d6433d93e7031606541558866832b011c3118359127a0aec643809907ad063e18d84008313062c1ac854d0a5e063c33d83590c46011c74483530a9e02640c4418f831614bc042835905ee3a241a9854f07f6026415f854d27ce24ba0c5c6330a9a0d64409853083130d6415d82bf08de0a0c4354183844e1f2a0aac639152105464f385e51631051e34589f321c6109c6f94145802a17a45f5413b87de1404014812d88b62452091c1df127619741b287bf0fb5046e1238000822726c41ff899e820703fc3fd88b88203097480a40f1a45a08040f780bc81db0b741ae837b10c6194c91681c50ce61e9a075c5e905d5039e21b902681cb27641148a3881bf35fc7bb82671ef50316062865f09ed03365168669144a2f3c40a8954818b100413740738aee32245d7406d84fe395a000cdbd015e104c0008ee5007a41b4066806d0d3e1d9400184fc809302bc2098dbd00e6000c835844120da012483340afa0da) (ReplayFast.packedGroup 6 0x203a096c497110d040e31b89de81ff36247d884211f5103ee272812d01f609f407f84f1027616bc081413b987e243207fc4e501f609ec40680ff187e2ba207fc27d01fe0d740968103811e08da07fc0fb235204b207dc27d0476040c09680ff09d6090432280fb0bd21c7c0968655027503fe096865504fa03fc09dc7fb07e103fe11d827d050604b413e8205027608ec07d84e50bd203fc406832906f606f48ff40ff81fe246412988cb166d0a0e300810284fb006413dcaa90259094e1948702827704b433586690e0204ea120c7011cb908ee047812d847605fa014c02907de4b7c096423b909a139438e42398c8a4c7a11ac359247e478c86281cb118d03ee11a84e5263203ea09dcbd909d62f2a07dc23902b203ec2d68235027613c411d413b847225ac29f8ae481f708e411a80fb0482094c09d89ae84a7090429f813b17ad090629e8a7481f708e411a84f101f604ec11dcb4900b103ee04780fa84731c0411ac4e5046a002c27c84ef120e2b249af815a846b056c005822389f213bc8cc8ac884431c049c0421d93fa254c0ef8a2283b307644f5421b802a17a442341f18b4e18320f6c0310056132c28d41e7856a066c6ac41e5a206141c0ad85ef0a1e27540c6828109ca275c1e889d5091e417c3b687670f621dc44e789e1002a19341ff86690b4613842eb87c283b3279c0ef894483af27ec0ef8950801b00ec00640c7818e4e4a02fc05f08f506765fd819c83833d941f141a3a586068a0d9c337185d06c603f8802833f020c40c419d877a01620cac03f096e29aa0c7cbf91689002e0a28b010016012416e818f0c1217c457d816d024206720c7c1450016012416e835d1132317c5c88511074a2b3457e8ae707fe2774024800b152e063c123840f20fd063e8da825f033d053612e8dc8828b0124333800b0092226457e89dd159a053454b82710bde2bec325835d052a05120a6c32b12c5012657e8049029a2c042ec89dd0bca177c56687b315f505362f189dc828b2b6c1ea815b15ce12e421f4049828a193c0249193159901260a2800b134a25bc02490d915e22af4573818f15f6065456d829506b22aac0a689dd24521c6454b41958972184a0c7c1450bde431c0a2800b0bde4fe412d8413152e27741238ae7081e3eea0c4c3dd02521ed20a2cb010c8619643e987a1001605147f58361227a027c57d8047057e089c0c74145960205140ad86430cb21f4c0c48afb002a1d0c2d191c11599062631a80150cd242ba0a2cb010c8618d4005919703122bec2cf890b0fa61edc62f8359155600540a2860107a23dac86c887511ba11442fc418f908e00520c4c00b015f18fc2ab83ef1882041a01cc4b31b59002e57e818913ba002c56685e5002a2beca3d80af21520704555400b93ba005401c8b0100162beca3d85df21521f840ad400b9132002a0c4c039160217bc23f89dd002a28f42d3850f08162b342f2818915560a2413d818f214906262f7847f0a1e2b342d3840b0092193c0c490c506fe15c20c4c9dd152e09740ca40af947a09ec2d689dd28f6177c3e54039947a2bf40eb80af15f6181400a81890cd2176c321917d1076089c01c90d8815f075c57e8643147a00542f486690c0606c441d853921b202bc9f341b195fa00542d185e90c7a075c4b78643147a1d0c0ec8acd0362195c3e987d903661ec411d8a9713ba2c8c57341d98bd200540eb896f15fa190c51e874303b206cc3e9884d0cad0766566863d03ae2bf432a823b204a2a5c4ee91b3236a2e4457385110816091c42041b38f6e1c842d186030cd2190c31a8aab0366336c13d833d0f8a17f40a5814d091a114497a8af083af28f40eb86030029075e57e8643147a00542f48bcf0b46196455587d304f61edc2fd41898bd228f400a86030cd206240ad90d915f600542d08a3d155609ec301854b093a075c3dc85fd08a223742668ae707a219140a241d78bd200543ea87a309360f4442c92de83832f3c00190d883672aac0768a3d0c8617a444c801504f6168c2fd87b90f7a1f5438586570362089c14e82cd074906c627286550e5230fc5c8419d955617a42d680ed147a005413d947b0f950126024819d218e0126024832d228a139402485f5159a17bc57d8afd15ce48a40ad861315b501264ee8afd152e097412381b1009245120d8c9dd15fa2a5c123864b0bea2b342f78afb00062aac32f88ed157a0c1c38d87b10bc22b9a0cec64f273e09744ee8afd0c9e000c54b863b159a2b9c0d2874c832b29840c7c3ff15cd06264d0883a82ef0e04177928725b648fa0b9c25d000105c6074862d1fd60fbc2da41638c7a455a0b0c5a707e90306060938b1211057605c895f107d054e001845a829302f42b78816822f23d400a4113a18a0064303902281bf4fac2e240cd8b820e544ac40c585de09f205fc56d07a5023e04794170cfa023ca0b81e1281202fc2f790f7259e0fcc48885f1064a154ca098861017a1a0404b85d909ca157431e83d107de0f842dd80df05ca260c17a8159018a185430784670cae1f4c3ec87690f6203340898ad70dc22b92089d05f1f2a2b7a066cac920be124c5c740c5823a3cfc06292c30cae1f4c3e887690f8a1dc406684b5277e2b7c1ff85a3172d037e4ca84e50aba18c418f848d22524c046138355018a4b0c32b87d30fb21f443b487b10ee2))))) (q (q (q (ReplayFast.packedGroup 6 0x2aec51d8237063a0a4c4ed87a905a21be4815827701ce32e2155c2e70611081600380b50826193c2d688ed046e0c741698205017202dc504837d102e073c20782ab075e197c195825d1e7240aa155c6070537411482484211b6d081600383cd12be0aac1e6829b05c20f344af825d000e081215ac8ed14c60eba155c8c5292202f214dc29b26c908162d682371baa276a003c0071d56081418682b4840b28241be922c800f26944b68007013a26940f082cf0556282405a84130b5a18ec102840d26de118c304932325260ba41759145065a09741308a1b03be27e2175c64f0c76141c32f92a507ee2654093948885d32e1c32f8b0c840b02d42098205081e141c1284205800e269432785ad0c76081448f8c9c840b07844d282cf0556072450480b515b20b4c00580b507aa13cc10242d38bd6177450e4205991e08140ef8aba840b3f8432f8fee800f26940f082cf0556072450480b505a60ba410282eb0932001a175c9a505d22f0c37a4205840a02d2174c25505290b4e4d281e1059e0aac0e48a09016a104c2d6840d04aa317c28d8bc5137608164db89b31372268c2ee8204839307240e58f04859f16b403f80850046248c49e881d124e19e42a18b4708d90aae05a84130b5a0aaa164c67908d50afe32f824885570aac15ac3fb12d202f2155c3fb07d6095462f82bf0c1a47c437a41e183c22d844308a0901790aa63278a090ada166432f8836853f27c4980828a853723b432f839b0c110a66000865f2105055e1ea86110cde16c205ac0b5021201647898af8824351648114109959617cc57c40b5816a2b2a062c12101d902d605a80c5156202d43a180c58212055c579816d0ca60dec14d835d05ba03b448b80c482af0c3c0b68af28213023c48640b5816a04242f48af3023a2bd4321890b0fa60054300883b0a72055a148c55b24b20a3e4568221844202f2084c2910ab62b2c47c8fe5021102d605a828f1fd60a42147c0b500b200641478234816b0a6402c801915e602d414dc065147502d6a4d855301690a6631e919505231d0c565428f86b2194c1c091e327822f6c062428585220a6480d4273850a099c139908e850b21248604229a122421c23c8004823f059c08f817c800b42447a28fd521063bac84681bb0af200120c9cf45026e423a0bfc56f07a505f630e918c82d3194ca48899c828b2c2c50f818f0abe043208dc247153d043659d811b143102ce86f85cd21a502a603e85b9017901f617088f680f705a40b3801d050901de1fe84031591013602685e900ee03ec46b88a280f315a40a940778fa61edc03e807b002a228c2d185fe80eb17a407d865c809b043443e804d10be20d403a807900ee01ec16880a901660a7c338817d0dba1cdc90640a980ea22bc0ef8145015208a4047889c81530b4403b807b053602a4059c7070e6a4832054c07505a201dc03d829b0e121b749838705231601e403e81d500161c0444992fd2762222203ac0751011029e2af9121092619241ff84ed1db5013603a8809014e02a4086807900fa01dc449887d001622340ef84930099029e0548075014e224c29f8808814f22bc054807900fa029c2a884ff0b26157405987890a3e224a059c0a7115e18ec2a8932300ea043403c86df0e4a21f40598339104221c2059c07900ee2044a20817c814f02a4053889300f201f405992fd0a42124c48040b3915e20843c48725115e18ec03d8871224647ec43b40a9815222bc03a810d0e02202443b887d028a0d6498381df28a21b744448737262602ca0b2d23f0a4a4312054c075101202a4380800a8153029c457807900ee01ec98394330daa47cc19d836501522224059d3070dbe1e74782855d111a139ca0340a9915e48a443840a7821a21f203ac075115d028e9c482ec80eb04340b29191134a18ec0b780a30152029c03a807900f6193c0c9817f051e3c141448f9d0552294c46d885d1ed2116c7cd85130af202cc2b342a9870a01d405e82fb00f201ec4558f9307d6035c18983110fad0a3e0bf8193134a193c31d807900f60a24147832d1f250a3e4558075044615bc0c84223a662522422d4191812e02f20bfc9a50512064c0c881a71e0a07240bf83868327269403c807d00f6064c1448f988327269411181918c7606440c9422380fa01dc03d82891d0905fe03b807b065a3a020b2c55526b204340bf85090aaa01d40b2417f90fa220c42f8077011e2274451859f0bba313441a410d821a0f34457410d82fe0434457889311da141c28782230f061dd444688831112157c27488a2844701e403e92fd224224020bfc10d115e18ec84e88090a8623b4327832f235e143c44686631112220c2ec85ef002a21e444e410d828a24d2032c5e900ca19743e987a10f6e05fc29c810d002905fe032860505550196005806509de25ac005822302fd01962f48605051e08a4154836d07a217a4154800b00ca133c747866b0cda276c00189d080cb0ad44ed866b00ca276215ad2df09ca0aae0338e8e851f17a4302828f0553150c005429d8a9a455a130c4e3092a098413184f7137e1fd2142c8070c160d42141c961156509ee4ff895503be2892129c259276e16a211dc9f712e6048c560421783d602c210ac1c50179083e10b8215041e459a117c63b0c9e4c9a102c541045d06f69be8aae81cb0394574413ba54e) (ReplayFast.packedGroup 6 0x3e40668af908a2029a117c2251fd625dc458863d112218c43778283072214447d6422589ca16cc5c842138bde03c402291b5040f0cc400081e180322c2c0deca9f048e2792094ce890ae10116022822b0251063e0c7827a833f0b7ca364045808a04a62f78129187e17c40478b9101e20cc412e840f27920e5c4ea41298be217bc0478128808b17c42f7808f008a04a60838510808b067c33c9259187e194c2f8840f1fd618f40228995037a275412889830b760e4c0268129278e0a7c09688fa808b49642f7808f0be230fc5c88653081e18f42d681e113aa181c12884e30866260c2dd83f31122082c02284350132081605e838503cb15bc86141e1a4b2181c27b820727820c4415c90c3013215bc05e41bd8bde023c2f88c3f1722194c31e89950c0e13da0cfcc3f0ca618f48c6829f0c0e0ada0c7cb0b031e091c58d81df1309065e1ae81fc81e318f414e85890c7a3aac07887f706ee19fc14f9378831b00545208603031a005433485e901f63a3a0c6c08f00f2056a0b7c6530bd2048a0b5d19700f1057638081e0818b031401641558cd64ae20a8ce9b1cf609ac6a1410d9b7e41e49fb907481ef0cb430d40c18bde013e016800d0032084c03c808f01de057408680c106ca023c006804f07a220e4109802d00f2056c07b81510ed2417c0b78155162629240b58b2e82df091c0008331045e523c3a68ac682a303dc086815d01820d94016800d0032013c1e88839042601e4398874f0ee605bc0a8824700020cc4117948f0e9a28d45e88ab482a30634429847f045e523c09f819716222c4c0a883ff09d210f42bc8ffa832f0e345e882cd04d2291a0c6ca5117a22c6a0b7c00d011e012207bc10d005a003400c89e501ee11fa0aec10d01820d94016800d0032023c02783d100f2056c585847f09ca057439881e515822f44520415d8ed2417c56f410d95d60034016821300320434a478839045e023c060836500f2056c4ec815d02aa2c545258b3902d70b443018a2a82bb2b242f2824714c20534210908c821b0cc408640c18156000c0478079005a084c0068019009e0f4441c80c113ca11fc08dc9d901ef023c0f240c1803203bc0ad80f708fe08bca478f050aba03040ae816b02362a4a0b5c16b15a22abc1b3814682d700542d1816b0bca1d3483c8367154d05ae55182ab146905760ae8ab515721d34560415d9622054458c8b1507fe0a62060c0c1163e2a32060cf050aba056c00a81bd0182046c12383670409046e5478a9b11d22a4207bc01906622c2c08d800081df139423f83310ef203bc00040ab811e03dc2e286250d0615c40e580aa81ef00b40068019009e20e403c808f0c7a4be48d985bf0726104405940ab805a003400c8213011e171405586250d06456c2b882e3039e09bc4f288530cc204f407b8594801b09c44a3800c81df2c2c0c782470f322cea006c07902ba023c5c88511001a17a456a400d82ba275441c821300f218f470b904b21ba09cc8b192f901de0e841d38c5d1d4e4634558816b001a23cc1b9415d84e2104c0c68079011e104c2888422809f172478f85c325f2013c41640eb8d06228450640c19526091c575402da2060bd403c808f0ca618f40ae80eb018216f431891b325f2129c4a393b70bda17041218b91005a02f417f88bb231903060478079128e2e440ae802d0c7a0bb4075808f00f2251c5c88607081e0304129825109ee2752060c243011e01e44a38b9102ba00b405e82ff0c7a030449f89208183090c0478079128e2e440ae802d0ca603ac1f985bb05fe0a2430385d9081e18f43ee8e7303aa03044ca88a109ee0d9452289cb04722722060c653051239cc31e8631231a219c4488363032e0f2c112816f0d060c446f59035040e3a641cb803f018100b60168f1f04b217b49f7819e82bb194c075815d0b8218f4317925f009f013c8d986f482bb023c03c894717220bfc317862d0c7a194c20082eb011e02040428f1f25ea067c0ae93ee8487194c03c863d01720e14861856f038a073c4ca832704860c0402993b2860318b4175c9830b8d03ae3298213107203ac14bc385294103ae4a38213011e01e45c880eb25f210ec4ea8ad50bd2412a075c94705fe0c0404788390ca60a2403c8b9102b618f417585c3072646343048363243e10ec033816f15922b5407585e9214e3a9c14b939685d70c1c8d982eb105a16fc02786f4860f0bac2ca430191e20bae1098f1f05d6171217fc08f0ca6526c862837f017a000c8ad42138426096217ac08f00f2251c28842ed8ca61d444318329132a4eb44af42eb8c5a17b405542d3a7b622da03cc3ef0aae119462f83ef059e01e41b18929093a43da0a2c2cf0c4e0fbc62f8929122a01e41b140b38c9e2c2c3298331236a000433e814501650b3e1f782ce83f322840fc42cf907a18f416793db0a964b7c24e887511b2234c2b488b7020e04f410c846f1ab219fc03e405380a6497a167d0f70e7907e630383ac82af13cc0ab81f8809b18f445e4025809a0092067c04d019d0a4e026909284ef01343434275809a46ea055d3ef015508ae047835927ce059411a410d821a2c2a102cadf155e290431c822a81cf4f0c76140078b5a001c11b831d01ce0b3400380b508262bd451d85dd0c0a4db43d486f913b609d454a832d081e00e2073c205000e02d42d68af50bba)) (q (ReplayFast.packedGroup 6 0x2dc05c881703960eac01185e903f24bfc698407b804600ac031807b179e020c03b80890179020e1af81fb22e2025c49b875280f7018c011807b0106228403d802b00ee020c0fd835f01160ea409d80bc81170e9c0b44083a45a01ee03d837700ee00ac0fd883f0fed01ee015807b06be24f203dc02b0fee0254015837700460412031c02b10a2008c03d806306ee064443f4063805607fc2aa8851113e018a03dc1ff0aaa21441be889f042d01de187802b805601dc282871d005501de041807b004600ac20980b50cd618d40ad807700ea03b43e987230f3501de0118083005601ec0b68a21082602d42f480fb0cae002c3e9878112e201dc55640838ff600aa03dc08306ee0d5c011876b011601ec0b38031050d022e011808301f61dac2f4802b082602d433581bf0396218ca0b816d02221c8c1e7408386ee008c16e8647245a0e3c090914d068e24bc08f8d64805700ac243935c80570164015816d090e2a64581825d13be103c3a68ae880ef0f0c574402b80560e94243802300ee007c01a805905c2116c0508a8908d210ec26183f680ef00ac1e9825906f100ae01580230172257a015c487005602145c2402b90c602fc243860880471954011802b00ee4f6c0bf84bc80ef00ac2a680770046000c2b780830dda03ec033870102b61d440b68a211409020e1ae893d017a4de48e9819e80ef00ac2b7800300460c3c03b8083011205fa041c0e70ff101de01581f70d0202c2015c003005615348ab88d10c42187429986830fee0b6c9bc83ed1df100ae011872300ee218c001816d0046162c2f48701107a00aa03bc54d0106000c431816d0046162c2f487010a661c8c03b408390c6000c0b680230e02052c2a687230bd203ec51086570fa61edc390858b00ee0f3c2988a4f14d2262422887c1150617e203bc49d0057056c2564023805618f4011835706ee43c446c817d0d0614940a482010a05008e07d85d90e02008c0ad8067032e00b4021d2c3079e195c3e98027a58618d400a818d0c06168c5178a311472009c51b402b832e013a011c54b02c60b3a002c0c1000a0114312866300da008c9fc82590cc200ac09f82650235008e00285bf0c7a18b431280232662011430482b108d1008e31e918d000a0114312862b01e219e41ac809111a214cc0b0815f22061b22002c0450b8a310c31e918d00463fac00480f1008a170c0158655051a440c2f9928b08c6117412e806d1e0a19fc1c386b308fe1bbc206804d0352073481e811b008610bc4dd868f21fe00142f28972800b037c0d8800480872b2456881090abe368c4b38a071052269c0ee824500ee09da015c08f0015008e022898c803701b402293f901e2023c01786ad04b2104472d80a70116008c042807f0056006c04180811eca08945e28042814f011404788850856022e7b285108087423c8858ea7214e3ed488d900322263c740618043058e08440db80e10d6901ce02293f904b603c4198800101e20782036c06d011e15c404881fc80db011400493f904b23f3404893e7011603c405c856f038a072c0e781d1045e3f7400c80a7018e01b42df846880db01149fc825901e2023c31e828d0b864a04059884f0c6203749d5839101d603bc3a1807308fe214c036800a818f01141588608814f4fe42e4846327e902460228c470b8a023c33c862b0c120b7c15980910ade0952048d45d0179022e022862d0b8a310c068808b008a073c3da408b808a18b42e180d110de1a049f3845d00121e5c0748171008a18b42e1928127f209649f3808f0c7a0a340a0814309ca130c288832d00160be406e80f31fd62484036c11b014e022c0368f8f140e3bac0c9814d1faa39fc6e680c9029d01b60488d3500da3a2a048cb090122374c4dd8ebc8123024435286a123c21b3496a8f2b25663d2a053c151028e1a444bd8ad1048e0432045d03d014e34d4063808b04d62bb475e8a071d5a3d04790847d1c0d022e6e98d711ae635d46a4841f0086022a063cd6b04d63cea053c129019a029c13583031aa64bac69e40a7814e41545038e771b723e1c0a780c6825304a45038189066a37444c3898b0e9a25e20c4cf8d1f1636049ce8e46825309ac181827f1afa34dc71e8d4a81d301149fc825901e20624a4783dd0f6a0cc407481c502810346047863d017246342b840cd9fb23f1c1358d94814f03443ef8e8680e70cc42888b910dfa2c2a004c359008a029c004862d0c4a4074039868307061ed2039c359011e04a2004c0a701e208ac00c808f019a0e0c2b88633008a170c04780f10456006405385c5019a4a041c193f904b60d6414686090fe60b7c15183fb2402151c09580811fd605c41048009113208a419880730236037c0d88da3085e3ff428b80b4836306c48888f61220e3a9470984770b0d06c618285790d1e15ea06fcfb71eea15e47d940cd808a170c2e280f1011e03343419281016503361ac92a7008a037c2e2808f22b6038c0f8865a814f18f40f1404584263fac07880450b82023c31e80a7019a01241298231036215344c992930de908c602285c10c7a155c62041b184fa194c2ec81b105ca005411d8ed31152048c3d241b18ca608bc0d8933108d108be3298296819b08ac10940a7842608ac2f780450be22b547f5808f001622c458582130b7a08c41198653081e2bbc1ff822f05e6) (q (ReplayFast.packedGroup 6 0x301c2cd857f00960eb40f4880080971a04009402f805e004c33a81c507d611ba019c0470c1100be01280470886182200bc025008e18242218445111e00cc209863d0c7618fc2088071047e00bc306804b014e01bc34f876500ba1de4023888f004a104c02580a700de1a7c3b286750ae6166c0ea806b002e071c6884017804a104c023888f014e01bc34f87650d2a475430485d90c7a18ec056943519a232ec63982c3149a23940ca8017051a5184561406b98e2333c20485491a0d017601284131a5250d469340338026009420980470c7a18ec31f81cf0c12111420880710c1a00bc01980a702560bec02e86810ef20244045405d8166152404840258142009402c805d084a10dc68c4025804a017631e863b10ae17dc610402581420164012805d085a49ca02ec0b100b100960128d1d0c7e18ec288804719d618fc31e867510f60164009858f193e017468b83bf08be137c8f880db1872315405183d702f209b4044405d8026163c64f85731a32011c67580cb00b611c48a5875d019e1a0468240258c7a18fc33a887b00b2004c2108d2900ba163c03589331a4a00d423b80a5004a32ea052c63d0c190096650804719de223c02d801304da1b4c012869d1a121a341eb8c3512d20a1c670406b9942011c67780130c7a18fc1df845f09be47c461d80db18ae32ec1eb81790d8a342202ec63f00b210842b08d28802f032c035401380ba004c0238609017e029444780c318e631d4222844718de005c63640c3814a011c30480bf0826030c2238137026a33dc6808cfd1932185ca3240c3808e029444780bf0826004c6948cff1a5e11d4099812f194a3164244923527b1029602e80131806029460e40bf80ba004c33a863b0c7e103c05f8c03183a1bfc28840bf80b219d431d863f090a14442cb813518e6108463740b19a1e34442108c14815b011c6778c0f015a33b202ec05d016218ec577405d808e18f405f860d082208dc14693b700ba34ac60f8cf31a423354161842108e6099c38a405d80ba06ec26c80471a3233ac60b8ccd016a11d4161826704e902fe023863d0cee18ec31f80bf0182029c9e08071056e025465f84d9196d030631d80b113c902fe31d863f017e019c50c40bf808e182431d863d0bee01740098677014e4f0403882b7017e111c0608c09197632fc6568cab196e32d444781bb08ea313c3a389c4818318f407240bf808e0dd2009c4e50c7e19d42c9863b002502d6023888f01a6303a059c67523d502ae42d8c68814f029c0558c0904ce32a2055c26d1009029e0238c0f195a098c66140a3a8fa32ea044c04719d6341464f86bf1871012e0538c1500963022023c0470c7a08dc051808901560286935867501421c3a055c08900b202ac68c84390c0e348a055c08900b218f431d863f0842011c11b80951975029e020803f1969028e31d863f012a3022050d21908c90226044867524b1022630380888123187431192428113104c05380b10122036422682e101420bec023863d0c7608dc56180a31812324c09e8137011102460588091016602c4053863d0c76011c11b8ac3196e02ac31d8b0b04ba1e3a059c04705c502460238090816318fc03340ab8cee0ca405182db0ff214740f783aa814f18fc03386750c7a187433b863b014e011c1708913046e2b0c30c88c50d0651ac659807118c232a41818a9e814f029c06b823f0cea11aa053c7770179022e6518cd31a1632f406482cb0115028e31e863b046e062a050c0470c760cc431e863f046e32c404ac0671585024631e863b159d022e10682632596443a044cc6120f6312202cc089000a0162044c08900b200b40188ad48113016402281c100ce2b52039c1af04ed019e0338073011201d43e9815b0c6a1af43cd408980ee022400dc0310caa00b4022806d0036430c1c287b4811301dc4b8807700e6014c045800b09ea0222045c00d0bd201cc0298adb156e03ec0914089801a17a4005897102462afa03bc0770061020e2c5879a80ef01dc03988eb0146160203bc63500e6056c03a87d3179e01da03dc99900ca162a03bce670f3600b439140738062218445682210e0218d403980750fa6023c03b815913d209043cd4077811e01cc380807700ea1f4c31a895b02b229743cd4077811e01d43e980730e021c8c9668e6080e7218401888ad0e02018e5b080bc80a7014c01488610cfa07cca0b40538c9e194c021c03116160cc40de81728053194c0148031801a0062015c59f0b462ff2014c15b0c9e3cfc3298029005601cc583402b8c9e27943298b0b037a2a7c12e800106620d7416e824d002900a63278a450ca62c2c0de89e515de190431280290f461ebc5bd8b07009e23e400a85d905ae2b52014c64f148a1f2400a40279086096a011c2bf0501003601580f101f6008c031811d00562ac42f4800d020e00b40ac8042801b00ac013863d001a045402984bf00510036031802b004e18f40118077006216f40064077818a00aa031c02b1562009c31e802306ae0ddc94181b30ed500c697c8a0b095e22fa013c02b011e008c314802b00c6009c1ab83770ed6317405582870062047ca2c8e890225009e32085e901f6195c3e9802b028a056c3298023023a009c3554063956200ae015835f0ab63d7c015855b06be19ec03b816d00f60df4031863f117200ac0f5855b06be) (ReplayFast.packedGroup 6 0xe7415d944f08a203d412a4021803e00842ea88fe80ab00f40e180d906b2015410480d5057609e400a8009001a16843008eb114f623f40ad4055838607d41b088d5017900f606c81c302ea036c02a803c81b7015401940d981b20b74078924081b30054078800d06ba0b7430485d901b64de406c819e81b721cc75587f7245a0854029881681b309e40c1400d801a2c1a025c00d009500ae006802a81a700340c740d1801a06f2028c00d00a1033e0069146819b003458540cb801a2b0a064c00d279d031e0068466818b003438840c3801a2a12060c00d2899028e0068bec810700344584081801a2bba03fc00d158901ee0068ab280eb003454f4069801a2b8a033c00d14f101960068a4480c700344f24049801a27fa018c6530702430c1bf82ef06b23a0c00480331ac605940518166804b00340168a84803721cc2fb400d8092002c0068291006100360188067001a009400d8551115a00f6380804710c2095440183628037006c01e804900ce2fdc5ee887300b201a45fa40498092006e033816b00350126033804901f600c403a87d30f0200342f4803d0caa465c012806300f6263c4738b5117020f0c003887300ca081203dc03d0ca6019c09189af10e6016403489c080cb0b7c9204063807a003401889c302de2e22024c04900c61c8c0338573179e00c403a87d30faa194c01e863502aa020c003892d093a0494062810f017a0f7c35780970cca2194228859d147e01d43e987b7007a2ab42e8801480c701e4033404980ce0034032403d807a317c033403d901a17a403a87d30f42005424d83d10436089c3db8601007a168419083590092264c033865310ea127496f82d305e204f40988080809300f41ae880d0bd201d43e987a1002a126c1e8860100f61f540038049115a018a03dc03d0b5a24f433c9402809318d40aa8048807b0034033803d00cb00941b18c5e807b17a406087a100ce156401e807f10c211bc03283d1093621a201ec0250b5a2034147807b01821c8c147806500ce17a43d086350f36030c1e8803d018b15640238875033611ba061c49b150d03063e98074817f130426f402f8a1a0c9485f916902ba02fc8d080fd228a0aa402c847f04ba181c06180c1040609843ff802f018a20c405e40c59ce6209c21b84251d3a0a1485a40c3817e4ed423f40bf88fe17d420780be818305740028236817f09442248058805f15b42a7401d803e0074010802f05f2129c02b40b59516362a059c1ad035635a2009c0130445009e00980268163004c8c640ad80260a7a055c01302ed029e0099326814b004c0d240a3802626aa050c0130801027e0098994812b004c22b4091802627c2045c0130365022600986f0810b004c3ac408180260c8a03bc013252d01ce009834a80e3004c952406f80264b12035c013043d0186009912c80bb004c1e0405b8026086202bc0130c61012e005897715660f0c5774047802619ea01ec0070a76002a017c01f004216aa00bc0132139001e003802f002d001e003801795f2011c00b8077232e05ac01e8a95112a0a3a023caf905f6203400b8af900ee05ac579403b802644f200cc0132329005e00c808f15e6005c0038af8802f019c00b83190032140408c40178032023c00c8017124a266a019c01326450066019803b1576002c4b68af90076006496c816e802f00ec00b83191679010600991fa807b28ec0328af2807700cc0068af8806700140038af2805f0014579402580ce0064329838121860dfca4d8003133615c200bc2fb0031004e0098681006619d4310802f002e14dc0098047004a012c31186770c760eb48f58571039e08bca53833119ce33d400080ab193100ce33a8017002607141f5846a802f004c04280330d0215bc05e803b07d6011c017804b002e18ec0488201294e0cc467e8ce719ea32140008cf918660b140da826708e6208a01dc047004a004c3408085006615bc05e804b002e187431186770c76036c1d6845f08920c7ca53833119ee339c67a823d193201041c584188067114400980470c121764017804b0c7a188c33b863b0c7e019c340845b069e18347d580a7056e28a45168ac3073900be0098081039600bc297803308be02f48d390a08067004c017852f25de069a017c793005e00cc33a803d0096029c1e8802f04f218fc2ec8067007500f6910846a807718f431d8a2d0f0a28a2017c0130396009400b804b0826011c33a863d0c4619dc3108681069a00ec6078c17181630646098061058611dc0178237125e306c15d824f26d202d40c28073180d00be023867718120adc017403b8076004c34081cb007a012c05380c0807b19dc311834d008e19d431e862100ae08dc4979223013e4da4127403b80b619dc3118025002e012c0098681069a072c20980470076223c224803d00ba33346688ccb08e60b1413b8001037204dc631405d80960094209861d0c4618ec13382c304961a7434682d90712279418f8018807b009400b84490096004c3408413008e33bc6758ce919b2330c23982c704ee339c0dc813718cd00ee01e80410076314c4a08c368097005c0128413008e19dc9db825d27820adc0178c09197632b465b90fb195632c402d847305820c541888c61196606e413b402f8c7a18ec31f8094802f005c0128033088a307460d80470cea19dc31d863f005e)))) (q (q (ReplayFast.packedGroup 6 0x74c065830b00b2103c42b829a8093003c057802c803f000400786530c124a44024856f017a035c00f80a10796148c235401f8c120004007801f005a0b340278015001a032c03d8a5700c9013e000800f0ca6007c016832d00690126000800f0ca61824948812d003e00b401790c3009e0c44024404f846e198c00580cb06e101263048001001e194c948801f005a04b44c082cd005e056c01a832d0002003c016823721860d940178863018a00940058265009100d611b86632072018a00fc6090002003c948800985be1ff40f283fa8003000401980170c120fec1c180090a9615bc06a400980020d6462f8001002e18241fd806109ca001c335802f046a0e0c16f800906b2014c4c0805b025a00d4172855d01c60d4413c82a70056198ca47813d00b2103c4d289bb0f4a25ac00a8d8f12e50006000802f0052280c0178001005201e4207884500060004327802f07a203340148079001a01642ee80150cd2030c5e780a30a8900060178bcf00d6007c31780690c12015c0009185239a487c02782f7108a000c003816704aa317c5698bc506ca1a040288331291e016434789bb12d6157c00540578c120ddc3b5928305c2372c0714001809e08dc017918500ae032c1988fbf01a6000202bd48f081d007e053801f050e3174304921f009e00bc5e7884500ba054c2d580570592017a02dc0351d1202f201ac683070602f200fc035003e01ac017825d009e01bc941868306ca014419886610a0e464c1fb805a80a308dc33190391d62030c028406f8d0200bc5e7806f006a007c1a680730cb501be304803502a619e41ab921f08d501ae0178bcf0ca643141bf80ab0cf21824035949b0ca643141bf80bd01ae00d40a9846a80d7194c1c082ef04b220cc193813700c3113c21d805880bf011c02f83530a4e00fa015c015000e19ac066800d0056068c0638f490b09017e1c18ad30396357a01fc167225203cc035401d819642a200bc00906b224f2007c01300c2193c0028017001e0074789807d00b5004e030864f002e0014007801d0bea0164207807d00e900464a58953129e12444a6400f80de005c030864f005e003c4508a09070d003e030931b00c2141c030864f002e00bc0079365144e07240d480b91e0a456c009930d081e01bc00380050cc20974303801100be233a008c5d900b20f4403b81ed0956004424a8b0d098e042c05f888115120244044820b051a138c13081d9043a0c0c01f8d691ada0b546b5400f80c2193c040866100de0974529930d000a003c250849f1896017c05f801080bf3f6c14a855728063b1423783630996079c1568e8c801f0204467801700c2193c0378081178e1bbc048866104ba1764986840f00b2001c002802f07a207b46258011012a0a541b1828d0c0e0ae422f849509c62c341308681016608740ec8085001e083401f400fa07a12ec00790ff0a2e3764a298274801f38547088e09001e35e201fc975007e48bc34a86970dd608b464b878508a6017a042cb0d01fe02d4005845312ea0a4c0eb40818a0e0182037c06111da141c030864f107e01bc476865f0bea005c00280130c0e02a41d887f708d61194049807d80ee0fda037c27100c101ae8ba805680d301ac12d405b881e211200bc54d00b601a4030864f000a4964037825d046e021c00b8149016e01f41f58093056a202c34080850a6501f603780610c9e153492c8087029202dc30488ed0cbe020400b8993000a11bc466808f010a14cc340807c811f02dc6408a64810f016c0308005046e09742a69259016201a41b1808714120724092880b280a026c23740878162016c1b18061000a193c040854d24b202f436491a7012e01dc23583cb0fda2f1c26f88e280df181c03080810a9a4964327812d0162016c00286610cc60294037884506c6487c8e6813d08d6238c36440819e26018202dc0611e2601842a68fe90076193c4c98069000a496412e80870c12020405e86c9013211ac23782b9079624bc02d886a810315347f4803b0c9e28240ed81c9144e15bc399853301020ae404e880a810f153492c8059016200ec3278411000a00bc09683fb0c0e0acc15781db039215bc330866308d6056c09e84511376021c4158014810f253c13289bc810323cc0d0407580460942034c0610c9e024424e82890516007c25180050a9a02c415282ad1efe04e2030c25d00c203641034061819a005406285a300ea01ec03280c90c960b9c30180611e7e01a42fd87b90f76123c040406180ca018c06680d110e601e442b80c1046e17dc080405586620152020c0cb0ba500be380806104aa023c017804100b2033c06d82cd001a00540bd80650b42021c06582a081b700bc04080db0c110106380850b0081036e380804102f600bc047800d002a168452a87ad019a19242e783ff00b2111c96780cb135103560298682808345a4030832512221bcc0cc86da807b23f401d803d006f0d64004893d000624bc306820f02a600dc04e8ae0807b0054004800d0c020d6406c8003000e19ac020803d056e0b3479f815b06ca450403f405581a2000201ec015069209e4020803d0012003475886010b4202ec00180a314f501268a08048807b00f40e1808307f500f63048045001a03640e180550c12176401e8581002a082434080d501b60ae443682790a5611ba06dc22723a6) (ReplayFast.packedGroup 5 0x2f3a003c0030032003a001c017001e000c003400980c600144ef40078002007c2fa840f003e193c0028017001e00741c1803f0002181c2fa80590012097400385d9005e008432f80230a0e146c5e28c4b046e37540a0801107d60232011c65f04920162010c01f002e007400086070bea01640048005046e09741b280070cd60084017826109c6040c3918030803f008400b8042803b002400085d9005e007c3418f05003a00a200fc01f004600840048001005e009c2fa840f26ca197c504823700b200dc27140278042005c198401f801200042ec802f003e00a4327801d80f2007200fc02b002e003c495801f144e071401a8027007200cc0268140807300043038021001200bc00285f5081e067411b8bf3006f51ec52d881b03be0ba201ac00900f24c6c019c00900021764017801d802a028c00e402b8056072c2458fa5004200bc8ad8209028100ae01181cb0cfa00fa011c021002e00141984021802e003c004876b06ee0d5c0018c5f00a6022c941401780120004016802b0c0e00841bd85f711da0ad409a80168043000401180470056002401683630bee43141778381000200ac004802d0ca6008432f8833138e358c0504031a8f6296c40a881a80570004004802d0bea032c00680150046194c2ec80470f9609e4015836307024314657837f000600fa015c0010bea181c04183a48047002401680010bb214e401185f5002a007600e800c804719e40588001001200b42fb92290ca619e4011865f1e5e08dc2078059013e1bbc07b80750072118c5e2808d1035008e004802d00020086329919f0bed005e000865f030d002600486290ca6193c007803d019a0364643825f00a9002600080450012003c1ac8c5f1302000c00b80330c0e00dc15b8257033e09e4231809d08c2016c3f582e5081e17d40154009802a00240108001008a0034041854d00021764102809908de23842354021805e002400a80a3000e00040228eb1001a00c4017804a8013008c0189229000217d4022887b006a002410289930132008437a80f900e100d600092290bea011443d928b065a027c093880304a9008e018832d228a48a400085f5081e01640228679016202b4011867908c64a6415e401f805e15c2000c6090002003c00f8005005a01b416f90c301061ff200fc001001e194c72f8049005e007c000800f0ca60b7c01a808307f61ff409690c3039602ec003800d1d620054051804b8c0219ac3f287870095012600680cd003e001c01780cb001614ec42a85df00c500d600090c7001d007e000800f0ca6007c24e854b27b6081405b80490c120f4c16f804701420d8c01a832d0ca6)) (q (ReplayFast.packedGroup 3 0x342fa8059005e004400284a902b6003c00584f30bb2055c31c8aad001228fc581866d0fc629cc3b883651e0a1dbc574400d8002176401780cd0032004c00b802d001a167c00d84a902b600740628040803b000400c8013002e009200dc0010032004c00b802d001a0074302801b00cd007600b80190002004c01680cb0002176406680190026005c01680c5005e00342cf85d30036056a00cc01900050046008807f0006000401780d9179e004c1bd80830c0e0602008c011002f00ec0014011800e00440028abf000e003c008800512362b040008a5b0bb24db43cf87ab1542045c5194011861e000a007c003005e) (q (ReplayFast.packedGroup 1 0x2b72000c00f001200340009229146d0006008800b0002176416882fd0029003e004800d2452275a005c009001a005c007922915490026001803b0002) (ReplayFast.packedGroup 0 0x3400b80050e46001c001803b0012003400280012452)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33708 : (runProg 6 (evenMask 217) (s33708,get4 s33708 0) p33708).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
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
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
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
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6637 := (m.poolC false [34, 43] [57] 0 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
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
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h26 h28 h30 h64 h68 h76 h84 h90 h102 h104 h107 h119 h120 h127 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u38 := (R u102 Z1924 102)
  have u55 := (R u119 Z2825 119)
  have u117 := (R u127 (R u120 (R u119 Z2853 119) 120) 127)
  have u115 := (R u127 (R u120 (R u119 Z2856 119) 120) 127)
  have u103 := (R u127 (R u120 (R u119 Z2859 119) 120) 127)
  have u87 := (R u127 (R u120 (R u119 Z2860 119) 120) 127)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s33708 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4050 u84 84),(R Z7481 u104 104),(R u1 Z3 1)⟩,⟨(R u76 Z801 76),(R Z5128 u84 84),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1779,(R Z5958 u68 68),Z1779,Z1779⟩,⟨(R u62 Z2777 62),(R Z6861 u68 68),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4266 u26 26) u90 90),Z7615,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1049,(R Z5293 u115 115),Z1049,Z1049⟩,⟨(R (R Z2051 u38 38) u56 56),Z6245,(R (R Z2051 u38 38) u56 56),(R (R Z2051 u38 38) u56 56)⟩,⟨(R u127 (R u119 Z3257 119) 127),(R Z6972 u28 28),(R u127 (R u119 Z3257 119) 127),(R u127 (R u119 Z3257 119) 127)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4555 u107 107),Z7820,(R Z462 u12 12)⟩,⟨Z1355,(R (R Z5401 u26 26) u90 90),Z1355,Z1355⟩,⟨(R u76 Z2281 76),(R Z6558 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3522,Z7138,Z3522,Z3522⟩⟩,⟨⟨(R Z678 u30 30),Z4958,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u127 Z1592 127),(R Z5619 u107 107),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R Z2475 u64 64),(R Z6766 u68 68),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3735,(R Z7315 u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4096,(R Z7512 u28 28),(R u65 Z23 65)⟩,⟨(R u65 Z854 65),(R Z5172 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1825,(R Z6022 u68 68),Z1825,Z1825⟩,⟨(R u121 Z2952 121),Z6887,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z294,(R (R (R Z4294 u26 26) u90 90) u115 115),(R Z7668 u104 104),Z294⟩,⟨(R Z1102 u30 30),(R (R Z5327 u26 26) u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 Z2119 121),(R Z6330 u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3372,Z7019,Z3372,Z3372⟩⟩,⟨⟨Z519,Z4622,Z519,Z519⟩,⟨Z1390,Z5447,Z1390,Z1390⟩,⟨Z2320,Z6642,Z2320,Z2320⟩,⟨Z3591,Z7175,Z3591,Z3591⟩⟩,⟨⟨Z701,(R Z5012 u107 107),Z701,Z701⟩,⟨Z1643,Z5680,Z1643,Z1643⟩,⟨(R u57 Z2512 57),(R Z6789 u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3776,(R Z7355 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4138 u84 84),Z7548,(R u1 Z39 1)⟩,⟨Z917,(R (R (R Z5203 u26 26) u90 90) u115 115),Z917,Z917⟩,⟨Z1846,Z6094,Z1846,Z1846⟩,⟨Z3018,Z6910,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z335 7),Z4340,Z7728,(R u7 Z335 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z5347 u26 26) u90 90) u115 115),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2171,Z6394,Z2171,Z2171⟩,⟨Z3422,Z7064,Z3422,Z3422⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R Z4716 u117 117),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1478,Z5488,Z1478,Z1478⟩,⟨(R u62 Z2360 62),(R (R Z6721 u28 28) u68 68),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3635,(R Z7222 u104 104),Z3635,Z3635⟩⟩,⟨⟨(R u71 Z736 71),(R Z5042 u115 115),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1694 65),(R Z5755 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2602,(R Z6811 u68 68),Z2602,Z2602⟩,⟨Z3830,Z7404,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4192 u26 26) u90 90),Z7584,(R u7 (R u1 Z101 1) 7)⟩,⟨Z971,(R Z5243 u117 117),Z971,Z971⟩,⟨(R u102 Z1959 102),Z6178,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z3118 u128 128),Z6938,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u1 Z392 1),Z4416,Z7769,(R u1 Z392 1)⟩,⟨(R u120 Z1228 120),(R (R (R Z5378 u26 26) u90 90) u117 117),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2213,(R Z6474 u104 104),Z2213,Z2213⟩,⟨Z3469,Z7093,Z3469,Z3469⟩⟩,⟨⟨Z641,(R (R Z4937 u26 26) u90 90),Z641,Z641⟩,⟨(R u126 Z1546 126),(R Z5562 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2406,(R (R Z6743 u68 68) u104 104),Z2406,Z2406⟩,⟨Z3691,(R Z7285 u104 104),Z3691,Z3691⟩⟩,⟨⟨Z778,(R (R (R (R Z5083 u26 26) u84 84) u90 90) u115 115),Z778,Z778⟩,⟨(R u102 Z1744 102),(R Z5800 u107 107),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2674,(R (R Z6839 u28 28) u68 68),Z2674,Z2674⟩,⟨Z3868,(R Z7445 u28 28),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4059 u26 26) u90 90),Z7490,(R u1 Z7 1)⟩,⟨Z808,(R (R Z5133 u84 84) u115 115),Z808,Z808⟩,⟨Z1791,(R Z5974 u68 68),Z1791,Z1791⟩,⟨(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R Z6866 u68 68),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨Z261,(R (R Z4275 u26 26) u90 90),(R Z7623 u104 104),Z261⟩,⟨(R (R Z1073 u87 87) u117 117),(R Z5308 u117 117),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R Z2055 u56 56),Z6262,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3319,Z6978,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z477 76),(R Z4570 u115 115),Z7827,(R u76 Z477 76)⟩,⟨(R Z1364 u28 28),(R (R (R (R Z5408 u26 26) u90 90) u115 115) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2285,(R Z6582 u104 104),Z2285,Z2285⟩,⟨Z3533,Z7150,Z3533,Z3533⟩⟩,⟨⟨Z682,Z4973,Z682,Z682⟩,⟨Z1606,(R Z5639 u117 117),Z1606,Z1606⟩,⟨(R Z2480 u64 64),(R Z6773 u68 68),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3741,(R Z7322 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4106 u117 117),Z7518,(R u65 Z27 65)⟩,⟨Z877,(R Z5181 u84 84),Z877,Z877⟩,⟨Z1829,Z6034,Z1829,Z1829⟩,⟨(R u121 Z2957 121),(R Z6891 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z310 7),(R (R (R Z4299 u26 26) u90 90) u117 117),(R Z7690 u28 28),(R u7 Z310 7)⟩,⟨Z1107,(R (R Z5332 u26 26) u90 90),Z1107,Z1107⟩,⟨Z2136,Z6350,Z2136,Z2136⟩,⟨Z3378,Z7034,Z3378,Z3378⟩⟩,⟨⟨Z531,Z4644,Z531,Z531⟩,⟨(R u76 Z1426 76),Z5465,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2330,(R Z6674 u104 104),Z2330,Z2330⟩,⟨Z3610,Z7184,Z3610,Z3610⟩⟩,⟨⟨Z705,Z5019,Z705,Z705⟩,⟨(R Z1654 u128 128),Z5685,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u121 Z2542 121),(R Z6794 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3783,Z7377,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4152 u84 84),(R Z7559 u104 104),(R u1 Z44 1)⟩,⟨Z932,Z5212,Z932,Z932⟩,⟨(R (R Z1866 u68 68) u104 104),Z6114,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u57 Z3032 57),Z6920,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4350 u115 115),(R Z7744 u28 28),(R u7 Z339 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5354 u26 26) u90 90) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2183,(R Z6411 u28 28),Z2183,Z2183⟩,⟨Z3428,Z7073,Z3428,Z3428⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R Z4909 u84 84),(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨Z1487,(R Z5495 u117 117),Z1487,Z1487⟩,⟨(R u126 Z2377 126),(R Z6731 u68 68),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3647,Z7231,Z3647,Z3647⟩⟩,⟨⟨(R u71 Z745 71),(R Z5060 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1701 65),Z5762,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2612 u118 118),(R Z6816 u68 68),(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3839,Z7412,Z3839,Z3839⟩⟩⟩,⟨⟨⟨Z157,(R Z4240 u117 117),(R Z7590 u28 28),Z157⟩,⟨Z977,Z5252,Z977,Z977⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R Z6194 u28 28),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6946,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4450 u115 115),(R Z7787 u104 104),(R u65 Z421 65)⟩,⟨(R u57 Z1250 57),(R (R (R Z5384 u26 26) u90 90) u107 107),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2244,Z6498,Z2244,Z2244⟩,⟨Z3475,(R Z7102 u104 104),Z3475,Z3475⟩⟩,⟨⟨Z649,(R (R Z4942 u26 26) u90 90),Z649,Z649⟩,⟨Z1558,Z5588,Z1558,Z1558⟩,⟨(R Z2426 u63 63),(R Z6748 u68 68),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3708,Z7295,Z3708,Z3708⟩⟩,⟨⟨(R u76 Z785 76),(R Z5090 u84 84),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u102 Z1751 102),Z5817,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2681,(R (R (R Z6843 u28 28) u68 68) u104 104),Z2681,Z2681⟩,⟨Z3876,Z7454,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4067,Z7497,(R u1 Z15 1)⟩,⟨(R u1 Z823 1),(R Z5151 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z1817 u103 103) u107 107) u115 115),(R (R Z5990 u28 28) u68 68),(R (R (R Z1817 u103 103) u107 107) u115 115),(R (R (R Z1817 u103 103) u107 107) u115 115)⟩,⟨(R u57 Z2942 57),(R (R Z6875 u68 68) u104 104),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4282 u26 26) u90 90),Z7630,(R Z272 u38 38)⟩,⟨Z1079,(R (R Z5317 u26 26) u90 90),Z1079,Z1079⟩,⟨(R u57 Z2089 57),Z6286,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3339,Z6988,Z3339,Z3339⟩⟩,⟨⟨(R Z491 u90 90),Z4584,(R Z7835 u104 104),(R Z491 u90 90)⟩,⟨Z1372,Z5431,Z1372,Z1372⟩,⟨(R Z2289 u107 107),(R Z6610 u104 104),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3547,Z7155,Z3547,Z3547⟩⟩,⟨⟨Z686,(R Z4986 u115 115),Z686,Z686⟩,⟨(R (R Z1630 u30 30) u64 64),Z5665,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2493,(R Z6779 u68 68),Z2493,Z2493⟩,⟨Z3757,Z7332,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4124 u84 84),(R Z7524 u28 28),(R u65 Z31 65)⟩,⟨Z897,(R (R Z5194 u26 26) u90 90),Z897,Z897⟩,⟨Z1833,Z6050,Z1833,Z1833⟩,⟨(R (R u121 Z2964 121) u125 125),Z6895,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4308 u26 26) u90 90),Z7701,(R u7 Z317 7)⟩,⟨Z1114,(R (R (R Z5336 u26 26) u90 90) u117 117),Z1114,Z1114⟩,⟨Z2151,(R Z6362 u28 28),Z2151,Z2151⟩,⟨Z3385,(R Z7048 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u76 Z576 76),(R Z4660 u117 117),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5471,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2342 u125 125),Z6694,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3615,(R Z7197 u104 104),Z3615,Z3615⟩⟩,⟨⟨(R u7 Z714 7),(R Z5027 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1658 u128 128),(R Z5693 u115 115),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2581,(R (R Z6801 u68 68) u104 104),Z2581,Z2581⟩,⟨Z3789,(R Z7383 u104 104),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4164 u84 84),(R Z7568 u28 28),(R u65 Z68 65)⟩,⟨Z941,Z5220,Z941,Z941⟩,⟨Z1871,Z6134,Z1871,Z1871⟩,⟨(R u121 Z3048 121),Z6925,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4384,(R Z7750 u28 28),(R u7 Z343 7)⟩,⟨Z1193,(R (R (R Z5358 u26 26) u90 90) u115 115),Z1193,Z1193⟩,⟨Z2194,(R Z6430 u104 104),Z2194,Z2194⟩,⟨Z3445,Z7078,Z3445,Z3445⟩⟩,⟨⟨Z621,(R (R Z4916 u84 84) u115 115),Z621,Z621⟩,⟨(R Z1497 u125 125),Z5515,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u126 Z2386 126),(R Z6735 u68 68),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3656,(R Z7250 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5074 u26 26) u84 84) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1712,Z5772,Z1712,Z1712⟩,⟨(R Z2635 u55 55),(R Z6822 u68 68),(R Z2635 u55 55),(R Z2635 u55 55)⟩,⟨Z3858,Z7419,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4255 u26 26) u90 90),(R Z7594 u28 28),(R Z165 u12 12)⟩,⟨Z986,Z5269,Z986,Z986⟩,⟨(R u7 Z1981 7),Z6210,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z3191 62),Z6952,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z428 65),Z4484,Z7800,(R u65 Z428 65)⟩,⟨(R u121 Z1276 121),(R (R Z5390 u26 26) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2250,Z6518,Z2250,Z2250⟩,⟨Z3498,(R Z7113 u104 104),Z3498,Z3498⟩⟩,⟨⟨Z653,(R (R Z4946 u26 26) u90 90),Z653,Z653⟩,⟨(R Z1578 u63 63),(R Z5593 u115 115),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2449 u103 103) u107 107),(R Z6757 u68 68),(R (R Z2449 u103 103) u107 107),(R (R Z2449 u103 103) u107 107)⟩,⟨Z3716,(R Z7302 u104 104),Z3716,Z3716⟩⟩,⟨⟨(R u76 Z791 76),(R Z5102 u84 84),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u102 Z1756 102),(R Z5830 u115 115),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u120 Z2704 120),(R Z6849 u68 68),(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3881,Z7465,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4086 u107 107),Z7503,(R u65 Z19 65)⟩,⟨(R u65 Z847 65),(R (R Z5163 u84 84) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1821,(R Z6006 u68 68),Z1821,Z1821⟩,⟨(R u57 Z2947 57),(R Z6881 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u102 Z289 102),(R (R Z4288 u26 26) u90 90),Z7641,(R u102 Z289 102)⟩,⟨Z1088,(R (R Z5321 u26 26) u90 90),Z1088,Z1088⟩,⟨(R u57 Z2100 57),(R Z6310 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3353,(R Z6997 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R Z514 u12 12),(R Z4600 u107 107),(R Z7846 u104 104),(R Z514 u12 12)⟩,⟨Z1377,(R Z5438 u115 115),Z1377,Z1377⟩,⟨Z2313,(R Z6634 u104 104),Z2313,Z2313⟩,⟨Z3574,(R Z7164 u104 104),Z3574,Z3574⟩⟩,⟨⟨Z692,Z4996,Z692,Z692⟩,⟨Z1634,Z5670,Z1634,Z1634⟩,⟨(R (R Z2505 u104 104) u128 128),(R (R Z6783 u28 28) u68 68),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3762,Z7337,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z35,(R Z4130 u84 84),(R Z7529 u28 28),Z35⟩,⟨(R Z913 u84 84),(R (R (R Z5199 u26 26) u90 90) u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1837,Z6074,Z1837,Z1837⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6899,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z324 71),Z4330,Z7715,(R u71 Z324 71)⟩,⟨(R Z1125 u118 118),(R (R (R Z5343 u26 26) u90 90) u107 107),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2160,Z6378,Z2160,Z2160⟩,⟨Z3412,Z7059,Z3412,Z3412⟩⟩,⟨⟨(R u76 Z584 76),(R Z4674 u115 115),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1470 u30 30),(R (R Z5477 u107 107) u117 117),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2348,(R Z6716 u68 68),Z2348,Z2348⟩,⟨Z3619,Z7213,Z3619,Z3619⟩⟩,⟨⟨(R u7 Z722 7),(R Z5032 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1669 1),(R Z5700 u115 115),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2586,(R Z6806 u68 68),Z2586,Z2586⟩,⟨Z3805,Z7398,Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4176 u84 84) u117 117),(R Z7578 u28 28),Z88⟩,⟨(R (R (R Z966 u84 84) u87 87) u115 115),Z5235,(R (R (R Z966 u84 84) u87 87) u115 115),(R (R (R Z966 u84 84) u87 87) u115 115)⟩,⟨(R u102 Z1902 102),Z6154,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6932,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),Z4396,(R (R Z7760 u28 28) u104 104),(R u71 Z368 71)⟩,⟨(R Z1207 u56 56),(R (R Z5374 u26 26) u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2207,Z6450,Z2207,Z2207⟩,⟨Z3454,(R Z7085 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z629,Z4925,Z629,Z629⟩,⟨(R u126 Z1535 126),Z5526,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2393 126),(R Z6739 u68 68),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3665,(R Z7273 u104 104),Z3665,Z3665⟩⟩,⟨⟨Z762,(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),Z762,Z762⟩,⟨(R Z1734 u38 38),(R (R Z5792 u107 107) u117 117),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2666,(R Z6833 u68 68),Z2666,Z2666⟩,⟨Z3862,Z7432,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4260 u26 26) u90 90),Z7603,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1023,Z5275,Z1023,Z1023⟩,⟨(R u7 Z1992 7),Z6226,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3209 126),(R Z6961 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z440,(R Z4494 u115 115),(R Z7810 u104 104),Z440⟩,⟨(R Z1282 u90 90),(R (R Z5395 u26 26) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2259,(R Z6542 u28 28),Z2259,Z2259⟩,⟨Z3515,(R Z7130 u28 28),Z3515,Z3515⟩⟩,⟨⟨Z663,Z4952,Z663,Z663⟩,⟨Z1585,Z5610,Z1585,Z1585⟩,⟨Z2463,(R Z6761 u68 68),Z2463,Z2463⟩,⟨Z3722,Z7308,Z3722,Z3722⟩⟩,⟨⟨(R u76 Z797 76),(R Z5119 u84 84),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1765,(R Z5845 u115 115),Z1765,Z1765⟩,⟨(R Z2740 u55 55),(R Z6856 u68 68),(R Z2740 u55 55),(R Z2740 u55 55)⟩,⟨Z3915,Z7471,Z3915,Z3915⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4052 u84 84),Z7484,(R u1 Z4 1)⟩,⟨(R u76 Z802 76),(R (R Z5129 u84 84) u107 107),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1782,(R Z5962 u68 68),Z1782,Z1782⟩,⟨(R u62 Z2781 62),(R Z6863 u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4267 u26 26) u90 90),Z7616,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1054,(R Z5298 u115 115),Z1054,Z1054⟩,⟨(R Z2052 u38 38),Z6246,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z6973,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4560,(R Z7823 u104 104),(R (R Z464 u12 12) u26 26)⟩,⟨Z1358,(R (R (R Z5403 u26 26) u90 90) u115 115),Z1358,Z1358⟩,⟨Z2282,(R Z6562 u28 28),Z2282,Z2282⟩,⟨Z3524,(R Z7140 u104 104),Z3524,Z3524⟩⟩,⟨⟨Z679,Z4960,Z679,Z679⟩,⟨(R u127 Z1595 127),Z5632,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R Z2477 u64 64),(R Z6767 u68 68),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3737,Z7316,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4098,Z7513,(R u65 Z24 65)⟩,⟨(R u65 Z856 65),(R (R Z5174 u84 84) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1826,Z6029,Z1826,Z1826⟩,⟨(R u121 Z2953 121),Z6888,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z302 7),(R (R (R Z4295 u26 26) u90 90) u115 115),Z7669,(R u7 Z302 7)⟩,⟨Z1103,(R (R Z5328 u26 26) u90 90),Z1103,Z1103⟩,⟨(R u121 Z2126 121),Z6334,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3373,(R Z7027 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u76 Z520 76),Z4624,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1391,Z5448,Z1391,Z1391⟩,⟨Z2322,Z6646,Z2322,Z2322⟩,⟨Z3594,Z7176,Z3594,Z3594⟩⟩,⟨⟨Z702,Z5013,Z702,Z702⟩,⟨Z1644,Z5681,Z1644,Z1644⟩,⟨(R u57 Z2518 57),(R Z6790 u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3778,(R (R Z7357 u28 28) u104 104),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4142 u84 84),Z7549,(R u1 Z40 1)⟩,⟨Z922,(R (R (R Z5204 u26 26) u90 90) u117 117),Z922,Z922⟩,⟨Z1847,Z6102,Z1847,Z1847⟩,⟨(R u57 Z3020 57),Z6915,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4342,(R Z7734 u28 28),(R u7 Z336 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z5348 u26 26) u90 90) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2173,Z6406,Z2173,Z2173⟩,⟨Z3424,Z7068,Z3424,Z3424⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R (R (R Z4905 u26 26) u84 84) u90 90),(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨Z1479,(R Z5489 u115 115),Z1479,Z1479⟩,⟨(R u62 Z2364 62),(R Z6722 u68 68),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3641,Z7224,Z3641,Z3641⟩⟩,⟨⟨(R u71 Z739 71),(R Z5043 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1695 65),(R (R Z5757 u107 107) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2607 u118 118),(R (R Z6813 u68 68) u104 104),(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3833,Z7407,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4200,Z7586,(R u71 (R u65 Z125 65) 71)⟩,⟨Z973,(R Z5249 u107 107),Z973,Z973⟩,⟨(R u102 Z1968 102),Z6182,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z3119 u128 128),Z6939,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4434 u107 107),(R Z7777 u104 104),(R u1 Z398 1)⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R Z5380 u26 26) u90 90),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2214,Z6478,Z2214,Z2214⟩,⟨Z3470,Z7096,Z3470,Z3470⟩⟩,⟨⟨Z644,(R (R Z4938 u26 26) u90 90),Z644,Z644⟩,⟨(R Z1547 u90 90),Z5566,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2408,(R Z6744 u68 68),Z2408,Z2408⟩,⟨Z3692,Z7290,Z3692,Z3692⟩⟩,⟨⟨(R Z779 u12 12),(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1746,(R Z5805 u107 107),Z1746,Z1746⟩,⟨Z2675,(R (R Z6840 u28 28) u68 68),Z2675,Z2675⟩,⟨Z3873,(R Z7446 u28 28),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4060 u26 26) u90 90),(R Z7491 u28 28),(R u1 Z12 1)⟩,⟨Z811,(R Z5136 u84 84),Z811,Z811⟩,⟨(R (R Z1813 u103 103) u107 107),(R Z5978 u68 68),(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R u57 Z2938 57),(R Z6867 u68 68),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z268,(R (R (R Z4278 u26 26) u90 90) u107 107),(R Z7624 u104 104),Z268⟩,⟨(R (R Z1075 u87 87) u117 117),(R (R Z5313 u26 26) u90 90),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R (R Z2056 u38 38) u56 56),Z6266,(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨Z3324,Z6980,Z3324,Z3324⟩⟩,⟨⟨(R u76 Z479 76),(R Z4574 u117 117),Z7828,(R u76 Z479 76)⟩,⟨(R Z1365 u28 28),(R (R (R Z5410 u26 26) u90 90) u115 115),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u76 Z2286 76),Z6586,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3534,Z7152,Z3534,Z3534⟩⟩,⟨⟨Z683,(R Z4974 u115 115),Z683,Z683⟩,⟨Z1614,(R (R Z5643 u115 115) u117 117),Z1614,Z1614⟩,⟨Z2481,(R (R Z6774 u68 68) u104 104),Z2481,Z2481⟩,⟨Z3742,Z7325,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4108 u117 117),Z7520,(R u65 Z28 65)⟩,⟨(R Z885 u26 26),(R (R Z5185 u84 84) u115 115),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1830,Z6038,Z1830,Z1830⟩,⟨(R u121 Z2961 121),Z6892,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4300 u26 26) u90 90) u117 117),(R Z7693 u28 28),(R u7 Z314 7)⟩,⟨Z1108,(R (R Z5333 u26 26) u90 90),Z1108,Z1108⟩,⟨Z2141,Z6354,Z2141,Z2141⟩,⟨Z3380,Z7037,Z3380,Z3380⟩⟩,⟨⟨(R Z545 u107 107),Z4650,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1427,Z5467,Z1427,Z1427⟩,⟨Z2332,(R Z6678 u104 104),Z2332,Z2332⟩,⟨Z3611,Z7186,Z3611,Z3611⟩⟩,⟨⟨(R u7 Z707 7),(R Z5021 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1655 u128 128),Z5687,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R (R Z2556 u115 115) u117 117),(R Z6795 u68 68),(R (R Z2556 u115 115) u117 117),(R (R Z2556 u115 115) u117 117)⟩,⟨Z3784,(R Z7378 u104 104),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4154 u84 84) u107 107),Z7562,(R u1 Z45 1)⟩,⟨Z935,(R Z5213 u107 107),Z935,Z935⟩,⟨(R (R Z1867 u68 68) u104 104),Z6118,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u57 Z3033 57),Z6921,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4352 u115 115),(R Z7746 u28 28),(R u7 Z340 7)⟩,⟨(R u7 Z1146 7),(R (R Z5355 u26 26) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2185,Z6414,Z2185,Z2185⟩,⟨Z3430,Z7074,Z3430,Z3430⟩⟩,⟨⟨Z599,(R Z4911 u84 84),Z599,Z599⟩,⟨Z1490,(R Z5501 u115 115),Z1490,Z1490⟩,⟨(R u126 Z2380 126),(R Z6732 u68 68),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3649,Z7236,Z3649,Z3649⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5064 u84 84) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1703 65),(R Z5764 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2616,(R Z6818 u68 68),Z2616,Z2616⟩,⟨Z3840,(R Z7413 u28 28),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4248,(R Z7591 u28 28),(R Z162 u12 12)⟩,⟨Z980,(R Z5253 u115 115),Z980,Z980⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z6198,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6947,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4452 u115 115),(R Z7789 u104 104),(R u65 Z422 65)⟩,⟨(R u57 Z1253 57),(R (R (R (R Z5385 u26 26) u90 90) u107 107) u115 115),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2245,Z6506,Z2245,Z2245⟩,⟨Z3489,Z7105,Z3489,Z3489⟩⟩,⟨⟨Z650,(R (R (R Z4943 u26 26) u90 90) u107 107),Z650,Z650⟩,⟨Z1564,(R Z5589 u107 107),Z1564,Z1564⟩,⟨(R u127 Z2430 127),(R Z6752 u68 68),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3710,Z7298,Z3710,Z3710⟩⟩,⟨⟨Z787,(R Z5095 u84 84),Z787,Z787⟩,⟨Z1752,(R Z5819 u117 117),Z1752,Z1752⟩,⟨Z2682,(R (R Z6844 u28 28) u68 68),Z2682,Z2682⟩,⟨Z3877,Z7461,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4070,Z7498,(R u1 Z16 1)⟩,⟨(R u65 Z840 65),(R Z5155 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1818,(R Z5994 u68 68),Z1818,Z1818⟩,⟨(R u57 Z2943 57),(R (R Z6876 u68 68) u104 104),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u102 Z286 102),(R (R Z4283 u26 26) u90 90),Z7634,(R u102 Z286 102)⟩,⟨Z1082,(R (R (R Z5318 u26 26) u90 90) u107 107),Z1082,Z1082⟩,⟨(R u57 Z2095 57),Z6294,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3341,Z6990,Z3341,Z3341⟩⟩,⟨⟨Z493,(R Z4590 u107 107),Z7838,Z493⟩,⟨Z1373,Z5433,Z1373,Z1373⟩,⟨Z2295,Z6614,Z2295,Z2295⟩,⟨Z3550,Z7156,Z3550,Z3550⟩⟩,⟨⟨Z687,Z4992,Z687,Z687⟩,⟨(R (R Z1631 u28 28) u64 64),Z5666,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z6780 u68 68),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3758,(R Z7333 u28 28),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4126 u26 26) u84 84) u90 90),(R (R Z7526 u28 28) u104 104),(R u65 Z32 65)⟩,⟨Z909,(R (R Z5195 u26 26) u90 90),Z909,Z909⟩,⟨Z1834,(R Z6062 u28 28),Z1834,Z1834⟩,⟨Z2965,(R Z6896 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u71 Z318 71),Z4316,Z7705,(R u71 Z318 71)⟩,⟨Z1116,(R (R Z5338 u26 26) u90 90),Z1116,Z1116⟩,⟨Z2154,Z6366,Z2154,Z2154⟩,⟨Z3386,Z7054,Z3386,Z3386⟩⟩,⟨⟨(R u76 Z578 76),Z4666,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1447,(R Z5473 u107 107),Z1447,Z1447⟩,⟨(R Z2344 u125 125),(R Z6713 u68 68),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3616,Z7203,Z3616,Z3616⟩⟩,⟨⟨(R u7 Z716 7),Z5029,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),(R Z5694 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2582,(R Z6802 u68 68),Z2582,Z2582⟩,⟨Z3792,(R Z7390 u104 104),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4166 u84 84),Z7569,(R u65 Z69 65)⟩,⟨Z942,Z5222,Z942,Z942⟩,⟨Z1885,Z6138,Z1885,Z1885⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z6927 u104 104),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4386 u107 107),(R Z7751 u28 28),(R u7 Z344 7)⟩,⟨Z1199,(R (R (R Z5359 u26 26) u90 90) u117 117),Z1199,Z1199⟩,⟨Z2196,Z6434,Z2196,Z2196⟩,⟨Z3446,Z7079,Z3446,Z3446⟩⟩,⟨⟨Z624,(R (R Z4917 u84 84) u117 117),Z624,Z624⟩,⟨(R Z1498 u125 125),Z5522,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u126 (R u102 Z2388 102) 126),(R Z6736 u68 68),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3658,(R (R Z7252 u28 28) u104 104),Z3658,Z3658⟩⟩,⟨⟨Z754,(R (R (R Z5075 u26 26) u84 84) u90 90),Z754,Z754⟩,⟨Z1720,(R Z5775 u117 117),Z1720,Z1720⟩,⟨Z2637,(R Z6827 u68 68),Z2637,Z2637⟩,⟨Z3859,Z7420,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4256 u26 26) u90 90),(R Z7595 u28 28),(R Z166 u12 12)⟩,⟨Z989,Z5270,Z989,Z989⟩,⟨(R u7 Z1984 7),(R Z6214 u104 104),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6955,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4486,Z7801,(R u65 Z430 65)⟩,⟨(R u121 Z1277 121),(R (R Z5391 u26 26) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2253,Z6522,Z2253,Z2253⟩,⟨Z3501,Z7114,Z3501,Z3501⟩⟩,⟨⟨Z654,(R (R (R Z4947 u26 26) u90 90) u115 115),Z654,Z654⟩,⟨(R Z1579 u63 63),Z5596,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2454,(R Z6758 u68 68),Z2454,Z2454⟩,⟨Z3718,Z7303,Z3718,Z3718⟩⟩,⟨⟨Z794,(R Z5103 u84 84),Z794,Z794⟩,⟨(R u102 Z1757 102),(R Z5833 u117 117),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2706,(R (R Z6851 u68 68) u104 104),Z2706,Z2706⟩,⟨Z3899,Z7466,Z3899,Z3899⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4090,Z7505,(R u65 Z20 65)⟩,⟨(R u65 Z849 65),(R Z5165 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1822,(R (R Z6010 u68 68) u104 104),Z1822,Z1822⟩,⟨(R u57 Z2948 57),Z6884,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4290 u26 26) u90 90),(R Z7645 u28 28),(R u102 Z291 102)⟩,⟨(R Z1097 u30 30),(R (R (R Z5322 u26 26) u90 90) u115 115),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u57 Z2102 57),Z6314,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3355,Z7007,Z3355,Z3355⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4602 u107 107) u115 115),Z7849,(R Z515 u12 12)⟩,⟨Z1385,Z5441,Z1385,Z1385⟩,⟨Z2316,Z6637,Z2316,Z2316⟩,⟨Z3577,(R Z7165 u104 104),Z3577,Z3577⟩⟩,⟨⟨Z695,(R Z4997 u115 115),Z695,Z695⟩,⟨Z1637,(R Z5673 u107 107),Z1637,Z1637⟩,⟨(R (R Z2506 u104 104) u128 128),(R Z6785 u68 68),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3763,(R Z7338 u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4131 u84 84),Z7532,(R u1 Z36 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5200 u26 26) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1838,(R Z6082 u104 104),Z1838,Z1838⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6901,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4332,Z7716,(R u71 Z327 71)⟩,⟨(R Z1126 u118 118),(R (R Z5344 u26 26) u90 90),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2162,(R Z6382 u104 104),Z2162,Z2162⟩,⟨Z3413,Z7060,Z3413,Z3413⟩⟩,⟨⟨(R u76 Z585 76),(R Z4680 u117 117),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R Z1471 u30 30),(R Z5479 u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u62 Z2351 62),(R Z6717 u68 68),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3620,Z7215,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z723 7),Z5034,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1672 1),(R Z5703 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2589,(R Z6807 u68 68),Z2589,Z2589⟩,⟨Z3806,Z7399,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4182 u84 84),Z7579,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z967 u84 84) u115 115),(R Z5238 u107 107),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨(R (R Z1923 u103 103) u117 117),Z6162,(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6933,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),Z4400,(R (R Z7761 u28 28) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨Z1222,(R (R Z5375 u26 26) u90 90),Z1222,Z1222⟩,⟨Z2209,(R Z6454 u28 28),Z2209,Z2209⟩,⟨Z3455,Z7088,Z3455,Z3455⟩⟩,⟨⟨Z631,Z4931,Z631,Z631⟩,⟨(R u126 Z1536 126),(R Z5527 u115 115),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 (R u102 Z2394 102) 126),(R Z6740 u68 68),(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3670,Z7274,Z3670,Z3670⟩⟩,⟨⟨Z768,(R (R (R Z5080 u26 26) u84 84) u90 90),Z768,Z768⟩,⟨(R Z1735 u38 38),(R Z5794 u107 107),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2668,(R (R Z6834 u68 68) u104 104),Z2668,Z2668⟩,⟨Z3863,(R Z7434 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4262 u26 26) u90 90),Z7605,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1032,(R Z5279 u107 107),Z1032,Z1032⟩,⟨(R u7 Z1995 7),Z6234,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z6962,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨Z447,(R Z4496 u115 115),Z7812,Z447⟩,⟨Z1341,(R (R Z5397 u26 26) u90 90),Z1341,Z1341⟩,⟨(R Z2264 u12 12),(R Z6546 u28 28),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3517,(R (R Z7132 u28 28) u104 104),Z3517,Z3517⟩⟩,⟨⟨(R Z675 u30 30),Z4954,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u127 Z1586 127),Z5615,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2467,(R Z6762 u68 68),Z2467,Z2467⟩,⟨Z3725,Z7309,Z3725,Z3725⟩⟩,⟨⟨Z798,(R (R Z5122 u84 84) u115 115),Z798,Z798⟩,⟨Z1767,(R Z5855 u115 115),Z1767,Z1767⟩,⟨(R Z2741 u55 55),(R (R Z6858 u68 68) u104 104),(R Z2741 u55 55),(R Z2741 u55 55)⟩,⟨(R Z3939 u107 107),Z7472,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4054,Z7486,(R u1 Z5 1)⟩,⟨(R u76 Z803 76),(R Z5131 u84 84),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1787,(R Z5966 u68 68),Z1787,Z1787⟩,⟨(R u62 Z2790 62),(R (R Z6864 u68 68) u104 104),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4268 u26 26) u90 90),Z7619,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1070 u87 87),Z5301,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z6254 u28 28),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨Z3317,Z6976,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z467 76),Z4562,(R Z7824 u104 104),(R u76 Z467 76)⟩,⟨Z1359,(R (R (R Z5404 u26 26) u90 90) u117 117),Z1359,Z1359⟩,⟨(R u76 Z2283 76),Z6574,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3527,Z7145,Z3527,Z3527⟩⟩,⟨⟨Z680,Z4964,Z680,Z680⟩,⟨(R u127 Z1598 127),(R Z5634 u117 117),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R Z2478 u64 64),(R (R Z6769 u28 28) u68 68),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3738,Z7318,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4102 u115 115),Z7515,(R u65 Z25 65)⟩,⟨Z859,(R Z5176 u84 84),Z859,Z859⟩,⟨Z1827,Z6030,Z1827,Z1827⟩,⟨(R u121 Z2955 121),Z6889,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4297 u26 26) u90 90) u117 117),Z7671,(R u7 Z304 7)⟩,⟨Z1104,(R (R Z5330 u26 26) u90 90),Z1104,Z1104⟩,⟨(R u121 Z2128 121),Z6338,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3375,(R Z7029 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u76 Z522 76),Z4628,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1392,(R Z5449 u115 115),Z1392,Z1392⟩,⟨Z2325,(R Z6654 u104 104),Z2325,Z2325⟩,⟨Z3596,(R Z7178 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z703,Z5014,Z703,Z703⟩,⟨Z1646,(R Z5682 u115 115),Z1646,Z1646⟩,⟨(R u57 Z2522 57),(R Z6791 u68 68),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3780,Z7370,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4144 u84 84),Z7550,(R u1 Z41 1)⟩,⟨Z924,(R (R Z5206 u26 26) u90 90),Z924,Z924⟩,⟨Z1852,Z6106,Z1852,Z1852⟩,⟨(R u57 Z3021 57),Z6918,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4344,(R Z7741 u28 28),(R u7 Z337 7)⟩,⟨(R u7 Z1137 7),(R (R Z5350 u26 26) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2177,(R Z6409 u28 28),Z2177,Z2177⟩,⟨Z3425,Z7069,Z3425,Z3425⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R Z4906 u84 84),(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨Z1481,Z5492,Z1481,Z1481⟩,⟨(R u62 Z2367 62),(R Z6724 u68 68),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3642,Z7225,Z3642,Z3642⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5057 u26 26) u84 84) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1698 65),(R Z5759 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2608 u118 118),(R Z6814 u68 68),(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3835,Z7409,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4205,(R Z7588 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z974,Z5250,Z974,Z974⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z6186,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R Z3120 u128 128),(R Z6941 u104 104),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u65 Z415 65),Z4442,Z7778,(R u65 Z415 65)⟩,⟨Z1235,(R (R (R Z5382 u26 26) u90 90) u107 107),Z1235,Z1235⟩,⟨Z2242,Z6486,Z2242,Z2242⟩,⟨Z3471,(R Z7097 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z646,(R (R Z4939 u26 26) u90 90),Z646,Z646⟩,⟨Z1553,(R Z5573 u117 117),Z1553,Z1553⟩,⟨Z2423,(R Z6745 u68 68),Z2423,Z2423⟩,⟨Z3696,Z7293,Z3696,Z3696⟩⟩,⟨⟨(R Z780 u12 12),(R (R (R Z5086 u26 26) u84 84) u90 90),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u102 Z1749 102),(R (R Z5809 u107 107) u115 115),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2676,(R (R Z6841 u28 28) u68 68),Z2676,Z2676⟩,⟨Z3874,(R (R Z7448 u28 28) u104 104),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4062,Z7494,(R u1 Z13 1)⟩,⟨(R u1 Z814 1),(R (R Z5148 u84 84) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1815 u107 107) u115 115),(R Z5982 u68 68),(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,⟨(R u57 Z2939 57),(R Z6870 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z269 u38 38),(R (R (R Z4279 u26 26) u90 90) u107 107),(R Z7625 u104 104),(R Z269 u38 38)⟩,⟨Z1076,(R (R Z5314 u26 26) u90 90),Z1076,Z1076⟩,⟨Z2083,(R Z6274 u104 104),Z2083,Z2083⟩,⟨Z3326,Z6983,Z3326,Z3326⟩⟩,⟨⟨(R u76 Z481 76),(R Z4576 u117 117),Z7830,(R u76 Z481 76)⟩,⟨Z1369,(R (R (R Z5413 u26 26) u90 90) u117 117),Z1369,Z1369⟩,⟨(R u76 Z2287 76),Z6594,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3545,(R Z7153 u104 104),Z3545,Z3545⟩⟩,⟨⟨Z684,Z4979,Z684,Z684⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5663 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2484,(R Z6775 u68 68),Z2484,Z2484⟩,⟨Z3750,(R Z7327 u104 104),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4114,(R Z7522 u28 28),(R u65 Z29 65)⟩,⟨Z887,(R (R Z5188 u84 84) u117 117),Z887,Z887⟩,⟨Z1831,Z6042,Z1831,Z1831⟩,⟨(R u121 Z2962 121),Z6893,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4306 u26 26) u90 90),(R Z7695 u28 28),(R u7 Z315 7)⟩,⟨Z1110,(R (R Z5334 u26 26) u90 90),Z1110,Z1110⟩,⟨Z2145,Z6358,Z2145,Z2145⟩,⟨Z3382,Z7040,Z3382,Z3382⟩⟩,⟨⟨(R u76 Z573 76),Z4652,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u76 Z1430 76),(R Z5468 u115 115),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2334,(R Z6682 u104 104),Z2334,Z2334⟩,⟨Z3613,Z7189,Z3613,Z3613⟩⟩,⟨⟨(R u7 Z710 7),(R Z5022 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1656 u128 128),(R Z5688 u115 115),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2560,(R (R Z6796 u28 28) u68 68),Z2560,Z2560⟩,⟨Z3786,Z7379,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4160 u84 84),Z7564,(R u65 Z66 65)⟩,⟨Z938,Z5216,Z938,Z938⟩,⟨(R (R Z1869 u68 68) u104 104),Z6122,(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u57 Z3034 57),Z6923,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4356 u117 117),(R Z7748 u28 28),(R u7 Z341 7)⟩,⟨Z1182,(R (R Z5356 u26 26) u90 90),Z1182,Z1182⟩,⟨Z2187,Z6422,Z2187,Z2187⟩,⟨Z3441,Z7075,Z3441,Z3441⟩⟩,⟨⟨Z609,(R Z4914 u84 84),Z609,Z609⟩,⟨(R Z1495 u125 125),Z5509,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z6733 u68 68),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3651,Z7241,Z3651,Z3651⟩⟩,⟨⟨(R u71 Z748 71),(R Z5067 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1704 65),Z5766,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2623,(R (R Z6819 u28 28) u68 68),Z2623,Z2623⟩,⟨Z3841,Z7416,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4253 u26 26) u90 90),(R (R Z7592 u28 28) u104 104),(R Z163 u12 12)⟩,⟨Z982,(R Z5254 u117 117),Z982,Z982⟩,⟨(R (R u102 Z1975 102) u118 118),Z6202,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6949 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4474,(R Z7798 u104 104),(R u65 Z424 65)⟩,⟨(R u57 Z1254 57),(R (R (R (R Z5386 u26 26) u90 90) u107 107) u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2247,Z6510,Z2247,Z2247⟩,⟨Z3491,Z7109,Z3491,Z3491⟩⟩,⟨⟨Z651,(R (R Z4944 u26 26) u90 90),Z651,Z651⟩,⟨Z1565,Z5591,Z1565,Z1565⟩,⟨(R u127 Z2437 127),(R Z6753 u68 68),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3712,Z7299,Z3712,Z3712⟩⟩,⟨⟨Z788,(R Z5096 u84 84),Z788,Z788⟩,⟨Z1754,Z5821,Z1754,Z1754⟩,⟨Z2686,(R (R Z6845 u28 28) u68 68),Z2686,Z2686⟩,⟨Z3878,(R Z7463 u104 104),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4076,Z7499,(R u1 Z17 1)⟩,⟨(R u65 Z843 65),(R (R Z5158 u84 84) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1819,(R Z5998 u68 68),Z1819,Z1819⟩,⟨(R u57 Z2945 57),(R Z6878 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z287,(R (R Z4284 u26 26) u90 90),Z7636,Z287⟩,⟨Z1083,(R (R Z5319 u26 26) u90 90),Z1083,Z1083⟩,⟨(R u57 Z2097 57),Z6298,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3351,(R Z6994 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z509,(R Z4594 u107 107),(R Z7843 u104 104),Z509⟩,⟨Z1375,(R Z5434 u107 107),Z1375,Z1375⟩,⟨Z2304,Z6622,Z2304,Z2304⟩,⟨Z3551,(R Z7158 u104 104),Z3551,Z3551⟩⟩,⟨⟨Z689,Z4994,Z689,Z689⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5667 u115 115),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2503 u128 128),(R Z6781 u68 68),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3759,Z7334,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4127 u26 26) u84 84) u90 90),(R Z7527 u28 28),(R u65 Z33 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5196 u26 26) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1835,Z6066,Z1835,Z1835⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6897,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z319 71),Z4318,(R Z7713 u104 104),(R u71 Z319 71)⟩,⟨Z1119,(R (R Z5340 u26 26) u90 90),Z1119,Z1119⟩,⟨Z2157,Z6370,Z2157,Z2157⟩,⟨Z3388,Z7055,Z3388,Z3388⟩⟩,⟨⟨(R u76 Z579 76),Z4667,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1461,(R Z5474 u107 107),Z1461,Z1461⟩,⟨(R Z2345 u125 125),(R Z6714 u68 68),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3617,(R Z7205 u28 28),Z3617,Z3617⟩⟩,⟨⟨(R u7 Z719 7),Z5030,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),Z5696,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2584,(R Z6803 u68 68),Z2584,Z2584⟩,⟨Z3801,Z7393,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4170 u84 84) u115 115),(R Z7573 u104 104),(R u65 Z70 65)⟩,⟨Z943,Z5223,Z943,Z943⟩,⟨(R Z1893 u38 38),Z6142,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z3071,Z6928,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z362 71),(R Z4388 u107 107),(R Z7752 u28 28),(R u71 Z362 71)⟩,⟨Z1203,(R (R Z5361 u26 26) u90 90),Z1203,Z1203⟩,⟨Z2198,Z6438,Z2198,Z2198⟩,⟨Z3451,Z7082,Z3451,Z3451⟩⟩,⟨⟨Z625,(R Z4919 u84 84),Z625,Z625⟩,⟨(R Z1499 u125 125),Z5524,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2390 126),(R Z6737 u68 68),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3661,(R Z7253 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z758,(R (R (R Z5076 u26 26) u84 84) u90 90),Z758,Z758⟩,⟨Z1726,(R Z5784 u117 117),Z1726,Z1726⟩,⟨(R Z2638 u55 55),(R (R Z6829 u28 28) u68 68),(R Z2638 u55 55),(R Z2638 u55 55)⟩,⟨Z3860,Z7421,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4258 u26 26) u90 90),Z7598,Z194⟩,⟨(R Z992 u28 28),Z5271,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u7 Z1986 7),Z6218,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3205 126),Z6957,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4488,(R Z7808 u104 104),(R u65 Z431 65)⟩,⟨(R u121 Z1279 121),(R (R (R Z5392 u26 26) u90 90) u115 115),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2254,(R Z6534 u28 28),Z2254,Z2254⟩,⟨Z3503,Z7121,Z3503,Z3503⟩⟩,⟨⟨Z656,(R (R (R Z4948 u26 26) u90 90) u117 117),Z656,Z656⟩,⟨Z1580,(R Z5608 u107 107),Z1580,Z1580⟩,⟨Z2459,(R (R Z6759 u68 68) u104 104),Z2459,Z2459⟩,⟨Z3719,Z7305,Z3719,Z3719⟩⟩,⟨⟨(R u76 Z795 76),(R Z5108 u84 84),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1758,(R Z5838 u115 115),Z1758,Z1758⟩,⟨(R u120 Z2709 120),(R Z6852 u68 68),(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨(R Z3903 u84 84),(R Z7469 u104 104),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4092,Z7508,(R u65 Z21 65)⟩,⟨(R u65 Z851 65),(R (R Z5167 u84 84) u115 115),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1823,(R Z6014 u68 68),Z1823,Z1823⟩,⟨(R u121 Z2949 121),Z6885,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4291 u26 26) u90 90),(R Z7646 u28 28),(R u102 Z292 102)⟩,⟨(R Z1098 u30 30),(R (R (R Z5323 u26 26) u90 90) u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2115 121),Z6318,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3357,(R Z7017 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4608 u107 107) u117 117),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1388,Z5444,Z1388,Z1388⟩,⟨Z2318,Z6638,Z2318,Z2318⟩,⟨Z3579,Z7168,Z3579,Z3579⟩⟩,⟨⟨Z699,(R Z4998 u117 117),Z699,Z699⟩,⟨Z1638,(R Z5674 u107 107),Z1638,Z1638⟩,⟨Z2507,(R Z6786 u68 68),Z2507,Z2507⟩,⟨Z3764,Z7340,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4132 u84 84),Z7537,(R u1 Z37 1)⟩,⟨(R Z915 u90 90),(R (R Z5201 u26 26) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1839,Z6086,Z1839,Z1839⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6904,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u87 87) u103 103),(R Z4334 u107 107),(R Z7723 u104 104),(R (R (R u71 Z333 71) u87 87) u103 103)⟩,⟨(R Z1127 u118 118),(R (R Z5345 u26 26) u90 90),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2164,Z6386,Z2164,Z2164⟩,⟨Z3415,Z7061,Z3415,Z3415⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4696 u115 115) u117 117),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1472 u30 30),Z5482,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 Z2354 62),(R Z6719 u68 68),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3632,(R Z7217 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u7 Z725 7),Z5036,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1689 65),(R Z5753 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2590,(R (R Z6808 u28 28) u68 68),Z2590,Z2590⟩,⟨Z3809,Z7400,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4190 u26 26) u90 90),Z7581,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z968 u84 84) u87 87) u115 115),Z5241,(R (R (R Z968 u84 84) u87 87) u115 115),(R (R (R Z968 u84 84) u87 87) u115 115)⟩,⟨(R u102 Z1955 102),Z6170,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6934,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z387,(R Z4404 u115 115),(R Z7764 u28 28),Z387⟩,⟨(R u120 Z1223 120),(R (R Z5376 u26 26) u90 90),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2210,Z6462,Z2210,Z2210⟩,⟨Z3456,(R Z7090 u104 104),Z3456,Z3456⟩⟩,⟨⟨Z635,(R Z4932 u115 115),Z635,Z635⟩,⟨(R u126 Z1541 126),Z5545,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2401,(R Z6741 u68 68),Z2401,Z2401⟩,⟨Z3689,Z7275,Z3689,Z3689⟩⟩,⟨⟨Z773,(R (R (R Z5081 u26 26) u84 84) u90 90),Z773,Z773⟩,⟨Z1741,(R Z5796 u107 107),Z1741,Z1741⟩,⟨Z2669,(R Z6835 u68 68),Z2669,Z2669⟩,⟨Z3864,Z7437,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4263 u26 26) u90 90),(R Z7613 u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1041,Z5285,Z1041,Z1041⟩,⟨Z2035,Z6238,Z2035,Z2035⟩,⟨(R u127 (R u119 Z3254 119) 127),Z6964,(R u127 (R u119 Z3254 119) 127),(R u127 (R u119 Z3254 119) 127)⟩⟩,⟨⟨Z458,(R Z4498 u117 117),Z7813,Z458⟩,⟨Z1352,(R (R (R Z5398 u26 26) u90 90) u115 115),Z1352,Z1352⟩,⟨Z2279,(R (R Z6550 u28 28) u104 104),Z2279,Z2279⟩,⟨Z3519,(R Z7133 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R Z676 u30 30),Z4956,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u127 Z1589 127),(R Z5617 u107 107),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2469,(R Z6764 u68 68),Z2469,Z2469⟩,⟨Z3732,(R Z7310 u28 28),Z3732,Z3732⟩⟩,⟨⟨Z799,(R (R Z5123 u84 84) u117 117),Z799,Z799⟩,⟨Z1771,(R Z5858 u117 117),Z1771,Z1771⟩,⟨Z2744,(R Z6859 u68 68),Z2744,Z2744⟩,⟨Z3947,Z7477,Z3947,Z3947⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4058 u26 26) u90 90),Z7489,(R u1 Z6 1)⟩,⟨Z804,(R Z5132 u84 84),Z804,Z804⟩,⟨Z1788,(R Z5970 u68 68),Z1788,Z1788⟩,⟨(R u120 (R u119 Z2911 119) 120),(R Z6865 u68 68),(R u120 (R u119 Z2911 119) 120),(R u120 (R u119 Z2911 119) 120)⟩⟩,⟨⟨Z247,(R (R Z4274 u26 26) u90 90),Z7621,Z247⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R Z5303 u115 115) u117 117),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R (R Z2054 u38 38) u56 56),Z6258,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨Z3318,(R Z6977 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z470 76),Z4566,(R Z7825 u104 104),(R u76 Z470 76)⟩,⟨(R Z1363 u28 28),(R (R Z5406 u26 26) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u76 Z2284 76),Z6578,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3531,(R Z7147 u104 104),Z3531,Z3531⟩⟩,⟨⟨Z681,Z4967,Z681,Z681⟩,⟨(R Z1600 u87 87),Z5636,(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨(R Z2479 u64 64),(R Z6772 u68 68),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3739,Z7320,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4104 u115 115),(R Z7517 u104 104),(R u65 Z26 65)⟩,⟨Z864,(R (R Z5178 u84 84) u115 115),Z864,Z864⟩,⟨Z1828,Z6031,Z1828,Z1828⟩,⟨(R u121 Z2956 121),Z6890,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4298 u26 26) u90 90) u117 117),Z7683,(R u7 Z308 7)⟩,⟨Z1105,(R (R (R Z5331 u26 26) u90 90) u107 107),Z1105,Z1105⟩,⟨(R Z2131 u107 107),Z6342,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3376,Z7032,Z3376,Z3376⟩⟩,⟨⟨(R u76 Z525 76),(R Z4636 u117 117),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1393,(R Z5464 u107 107),Z1393,Z1393⟩,⟨Z2328,Z6658,Z2328,Z2328⟩,⟨Z3609,Z7181,Z3609,Z3609⟩⟩,⟨⟨Z704,Z5015,Z704,Z704⟩,⟨Z1649,(R Z5683 u117 117),Z1649,Z1649⟩,⟨(R u121 Z2541 121),(R Z6793 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3782,Z7375,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4150 u84 84),(R Z7557 u104 104),(R u1 Z42 1)⟩,⟨Z926,Z5210,Z926,Z926⟩,⟨Z1858,Z6110,Z1858,Z1858⟩,⟨(R u57 Z3022 57),Z6919,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4348,(R (R Z7743 u28 28) u104 104),(R u7 Z338 7)⟩,⟨(R u7 Z1141 7),(R (R Z5353 u26 26) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2180,(R Z6410 u28 28),Z2180,Z2180⟩,⟨Z3427,Z7070,Z3427,Z3427⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),(R Z4907 u84 84),(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨Z1484,(R Z5494 u115 115),Z1484,Z1484⟩,⟨(R Z2370 u38 38),(R Z6727 u68 68),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3645,(R Z7228 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u71 Z742 71),(R Z5059 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1700 65),Z5761,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2611 u118 118),(R Z6815 u68 68),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3837,Z7411,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4226,(R Z7589 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z976,Z5251,Z976,Z976⟩,⟨(R (R u102 Z1972 102) u104 104),Z6190,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R Z3123 u128 128),Z6942,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u65 Z418 65),Z4448,Z7780,(R u65 Z418 65)⟩,⟨(R u57 Z1248 57),(R (R (R Z5383 u26 26) u90 90) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2243,(R Z6494 u28 28),Z2243,Z2243⟩,⟨Z3472,Z7100,Z3472,Z3472⟩⟩,⟨⟨Z647,(R (R Z4940 u26 26) u90 90),Z647,Z647⟩,⟨Z1554,(R Z5582 u117 117),Z1554,Z1554⟩,⟨(R Z2425 u63 63),(R Z6746 u68 68),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3707,Z7294,Z3707,Z3707⟩⟩,⟨⟨(R Z783 u12 12),(R Z5089 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u102 Z1750 102),(R (R Z5812 u107 107) u117 117),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2680,(R (R Z6842 u28 28) u68 68),Z2680,Z2680⟩,⟨Z3875,(R Z7451 u28 28),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4064,(R Z7496 u104 104),(R u1 Z14 1)⟩,⟨(R u1 Z817 1),(R Z5150 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1816 u103 103) u107 107) u115 115),(R Z5986 u68 68),(R (R (R Z1816 u103 103) u107 107) u115 115),(R (R (R Z1816 u103 103) u107 107) u115 115)⟩,⟨(R u57 Z2940 57),(R (R Z6874 u68 68) u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z270 u38 38),(R (R (R Z4280 u26 26) u90 90) u107 107),Z7628,(R Z270 u38 38)⟩,⟨Z1077,(R (R Z5315 u26 26) u90 90),Z1077,Z1077⟩,⟨(R u57 Z2086 57),Z6278,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3337,Z6985,Z3337,Z3337⟩⟩,⟨⟨Z484,Z4582,(R Z7834 u104 104),Z484⟩,⟨Z1370,Z5419,Z1370,Z1370⟩,⟨(R u76 Z2288 76),Z6602,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3546,Z7154,Z3546,Z3546⟩⟩,⟨⟨Z685,Z4985,Z685,Z685⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5664,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2487,(R Z6777 u68 68),Z2487,Z2487⟩,⟨Z3756,Z7330,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4116,(R Z7523 u28 28),(R u65 Z30 65)⟩,⟨(R Z889 u26 26),(R (R Z5193 u26 26) u90 90),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1832,Z6046,Z1832,Z1832⟩,⟨(R u121 Z2963 121),Z6894,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4307 u26 26) u90 90),Z7698,(R u7 Z316 7)⟩,⟨Z1113,(R (R (R Z5335 u26 26) u90 90) u115 115),Z1113,Z1113⟩,⟨Z2147,Z6359,Z2147,Z2147⟩,⟨Z3384,Z7046,Z3384,Z3384⟩⟩,⟨⟨(R u76 Z575 76),(R Z4654 u115 115),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u76 Z1439 76),(R Z5469 u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2336,Z6690,Z2336,Z2336⟩,⟨Z3614,Z7195,Z3614,Z3614⟩⟩,⟨⟨(R u7 Z713 7),(R Z5023 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1657 u128 128),Z5691,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2576,(R Z6799 u68 68),Z2576,Z2576⟩,⟨Z3787,Z7380,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4162 u84 84),Z7567,(R u65 Z67 65)⟩,⟨Z940,(R Z5218 u117 117),Z940,Z940⟩,⟨(R (R Z1870 u68 68) u104 104),(R Z6130 u28 28),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6924,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u7 Z342 7),Z4374,(R (R Z7749 u28 28) u104 104),(R u7 Z342 7)⟩,⟨Z1187,(R (R Z5357 u26 26) u90 90),Z1187,Z1187⟩,⟨Z2188,Z6426,Z2188,Z2188⟩,⟨Z3443,(R Z7077 u104 104),Z3443,Z3443⟩⟩,⟨⟨Z620,(R Z4915 u84 84),Z620,Z620⟩,⟨(R Z1496 u125 125),Z5514,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u126 Z2384 126),(R Z6734 u68 68),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3653,Z7244,Z3653,Z3653⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1706,Z5768,Z1706,Z1706⟩,⟨(R Z2634 u55 55),(R Z6820 u68 68),(R Z2634 u55 55),(R Z2634 u55 55)⟩,⟨Z3854,(R Z7418 u104 104),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4254 u26 26) u90 90),(R Z7593 u28 28),Z164⟩,⟨Z983,Z5256,Z983,Z983⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),Z6206,(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R u62 Z3181 62),Z6950,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4478 u107 107),Z7799,(R u65 Z427 65)⟩,⟨(R u121 Z1274 121),(R (R (R Z5388 u26 26) u90 90) u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2248,(R Z6514 u104 104),Z2248,Z2248⟩,⟨Z3496,Z7111,Z3496,Z3496⟩⟩,⟨⟨Z652,(R (R Z4945 u26 26) u90 90),Z652,Z652⟩,⟨Z1574,Z5592,Z1574,Z1574⟩,⟨(R u127 Z2443 127),(R (R Z6754 u28 28) u68 68),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3713,Z7300,Z3713,Z3713⟩⟩,⟨⟨(R u76 Z790 76),(R (R Z5098 u84 84) u117 117),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u102 Z1755 102),(R Z5824 u117 117),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u120 Z2703 120),(R (R Z6846 u28 28) u68 68),(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3879,Z7464,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4082,Z7501,(R u1 Z18 1)⟩,⟨(R u65 Z845 65),(R (R Z5159 u84 84) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1820,(R Z6002 u68 68),Z1820,Z1820⟩,⟨(R u57 Z2946 57),(R Z6879 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u102 Z288 102),(R (R Z4286 u26 26) u90 90),Z7639,(R u102 Z288 102)⟩,⟨Z1086,(R (R Z5320 u26 26) u90 90),Z1086,Z1086⟩,⟨(R u57 Z2099 57),Z6302,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3352,(R (R Z6996 u28 28) u104 104),Z3352,Z3352⟩⟩,⟨⟨Z512,(R Z4598 u107 107),(R Z7844 u104 104),Z512⟩,⟨Z1376,Z5437,Z1376,Z1376⟩,⟨Z2310,Z6630,Z2310,Z2310⟩,⟨Z3572,(R Z7163 u104 104),Z3572,Z3572⟩⟩,⟨⟨Z690,Z4995,Z690,Z690⟩,⟨Z1633,(R Z5668 u117 117),Z1633,Z1633⟩,⟨(R (R Z2504 u104 104) u128 128),(R Z6782 u68 68),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3760,Z7336,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4128 u26 26) u84 84) u90 90),(R Z7528 u28 28),(R u65 Z34 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5198 u26 26) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1836,Z6070,Z1836,Z1836⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6898,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z320 71),Z4322,Z7714,(R u71 Z320 71)⟩,⟨(R Z1124 u118 118),(R (R Z5342 u26 26) u90 90),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2159,Z6374,Z2159,Z2159⟩,⟨Z3390,Z7056,Z3390,Z3390⟩⟩,⟨⟨(R u76 Z582 76),Z4668,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1469 u30 30),(R Z5475 u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2346 u125 125),(R Z6715 u68 68),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3618,Z7208,Z3618,Z3618⟩⟩,⟨⟨(R u7 Z720 7),(R Z5031 u115 115),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1668 1),(R (R Z5698 u115 115) u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2585,(R Z6804 u68 68),Z2585,Z2585⟩,⟨Z3803,Z7395,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4172 u84 84) u115 115),Z7576,(R u65 Z71 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5231 u117 117),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R Z1894 u38 38),(R Z6150 u104 104),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z3092 u64 64),Z6930,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4392,(R (R Z7759 u28 28) u104 104),(R u71 Z363 71)⟩,⟨(R Z1205 u56 56),(R (R (R Z5373 u26 26) u90 90) u107 107),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2204,Z6442,Z2204,Z2204⟩,⟨Z3452,Z7084,Z3452,Z3452⟩⟩,⟨⟨Z628,(R (R Z4921 u26 26) u90 90),Z628,Z628⟩,⟨(R u126 Z1530 126),Z5525,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 (R u102 Z2391 102) 126),(R (R Z6738 u28 28) u68 68),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3663,(R Z7255 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z761,(R (R (R Z5078 u26 26) u84 84) u90 90),Z761,Z761⟩,⟨Z1732,(R Z5790 u107 107),Z1732,Z1732⟩,⟨(R Z2639 u55 55),(R Z6832 u68 68),(R Z2639 u55 55),(R Z2639 u55 55)⟩,⟨Z3861,Z7427,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4259 u26 26) u90 90),Z7601,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z996 u28 28),(R Z5273 u117 117),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u7 Z1990 7),Z6222,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3206 126),Z6959,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z436,Z4490,(R Z7809 u104 104),Z436⟩,⟨(R u121 Z1280 121),(R (R (R Z5393 u26 26) u90 90) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2256,(R Z6538 u28 28),Z2256,Z2256⟩,⟨Z3505,(R Z7123 u104 104),Z3505,Z3505⟩⟩,⟨⟨Z657,(R (R Z4950 u26 26) u90 90),Z657,Z657⟩,⟨(R u127 Z1583 127),Z5609,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2461,(R Z6760 u68 68),Z2461,Z2461⟩,⟨Z3721,Z7307,Z3721,Z3721⟩⟩,⟨⟨(R u76 Z796 76),(R Z5115 u84 84),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1762,(R Z5839 u117 117),Z1762,Z1762⟩,⟨(R (R Z2716 u84 84) u115 115),(R Z6854 u68 68),(R (R Z2716 u84 84) u115 115),(R (R Z2716 u84 84) u115 115)⟩,⟨(R (R Z3911 u26 26) u90 90),Z7470,(R (R Z3911 u26 26) u90 90),(R (R Z3911 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4094,Z7510,(R u65 Z22 65)⟩,⟨(R u65 Z853 65),(R Z5170 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1824,(R Z6018 u68 68),Z1824,Z1824⟩,⟨(R u121 Z2951 121),Z6886,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z4292 u26 26) u90 90),(R Z7650 u28 28),(R u102 Z293 102)⟩,⟨(R Z1100 u30 30),(R (R Z5325 u26 26) u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u121 Z2117 121),Z6322,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3359,Z7018,Z3359,Z3359⟩⟩,⟨⟨(R Z518 u12 12),(R Z4614 u107 107),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1389,(R Z5445 u107 107),Z1389,Z1389⟩,⟨Z2319,Z6639,Z2319,Z2319⟩,⟨Z3589,Z7173,Z3589,Z3589⟩⟩,⟨⟨Z700,Z5000,Z700,Z700⟩,⟨Z1640,(R (R Z5676 u107 107) u117 117),Z1640,Z1640⟩,⟨(R u57 Z2509 57),(R (R Z6788 u68 68) u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3775,Z7346,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4136 u84 84),(R Z7547 u104 104),(R u1 Z38 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5202 u26 26) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1842,Z6090,Z1842,Z1842⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6907 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z334,(R Z4336 u107 107),(R Z7724 u104 104),Z334⟩,⟨(R Z1128 u118 118),(R (R Z5346 u26 26) u90 90),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2166,Z6390,Z2166,Z2166⟩,⟨Z3417,(R Z7063 u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u76 Z591 76),(R Z4702 u115 115),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1476,Z5486,Z1476,Z1476⟩,⟨(R u62 Z2358 62),(R Z6720 u68 68),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3633,Z7220,Z3633,Z3633⟩⟩,⟨⟨(R u71 Z733 71),Z5040,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1692 65),(R Z5754 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2596,(R Z6809 u68 68),Z2596,Z2596⟩,⟨Z3823,(R Z7401 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4191 u26 26) u90 90),(R Z7583 u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z969 u87 87) u115 115),(R Z5242 u115 115),(R (R Z969 u87 87) u115 115),(R (R Z969 u87 87) u115 115)⟩,⟨(R u102 Z1957 102),Z6174,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z3117,Z6937,Z3117,Z3117⟩⟩,⟨⟨(R u1 Z389 1),(R Z4408 u117 117),(R Z7766 u28 28),(R u1 Z389 1)⟩,⟨(R u120 Z1224 120),(R (R (R Z5377 u26 26) u90 90) u115 115),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2212,Z6466,Z2212,Z2212⟩,⟨Z3458,Z7091,Z3458,Z3458⟩⟩,⟨⟨Z638,(R Z4933 u117 117),Z638,Z638⟩,⟨(R u126 Z1542 126),Z5549,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2402,(R Z6742 u68 68),Z2402,Z2402⟩,⟨Z3690,(R Z7283 u104 104),Z3690,Z3690⟩⟩,⟨⟨Z774,(R (R (R Z5082 u26 26) u84 84) u90 90),Z774,Z774⟩,⟨(R u102 Z1743 102),(R (R Z5797 u107 107) u115 115),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2670,(R Z6837 u68 68),Z2670,Z2670⟩,⟨Z3866,(R Z7439 u104 104),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4265 u26 26) u90 90),Z7614,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1044,Z5292,Z1044,Z1044⟩,⟨Z2048,Z6242,Z2048,Z2048⟩,⟨(R u127 (R u119 Z3255 119) 127),Z6969,(R u127 (R u119 Z3255 119) 127),(R u127 (R u119 Z3255 119) 127)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z4554 u107 107),(R Z7818 u104 104),(R (R Z461 u12 12) u26 26)⟩,⟨Z1353,(R (R (R Z5399 u26 26) u90 90) u117 117),Z1353,Z1353⟩,⟨Z2280,(R Z6554 u28 28),Z2280,Z2280⟩,⟨Z3521,(R Z7135 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R Z677 u30 30),(R Z4957 u107 107),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1591,(R Z5618 u107 107),Z1591,Z1591⟩,⟨Z2472,(R Z6765 u68 68),Z2472,Z2472⟩,⟨Z3733,Z7313,Z3733,Z3733⟩⟩,⟨⟨Z800,(R Z5125 u84 84),Z800,Z800⟩,⟨Z1773,(R Z5954 u68 68),Z1773,Z1773⟩,⟨(R Z2745 u55 55),(R Z6860 u68 68),(R Z2745 u55 55),(R Z2745 u55 55)⟩,⟨(R Z3955 u115 115),(R Z7479 u104 104),(R Z3955 u115 115),(R Z3955 u115 115)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33708 ok33708)
