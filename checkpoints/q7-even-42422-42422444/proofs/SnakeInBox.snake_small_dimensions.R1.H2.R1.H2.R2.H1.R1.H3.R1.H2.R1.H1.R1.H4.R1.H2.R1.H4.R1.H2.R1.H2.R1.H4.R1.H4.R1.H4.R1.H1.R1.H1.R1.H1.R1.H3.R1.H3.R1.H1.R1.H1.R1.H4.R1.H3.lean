import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s36085 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 85771235524636) (lf 90117) (lf 90117)) (node (lf 106113677893777) (lf 1026943867054456872) (lf 106113677893777) (lf 106113677893777)) (node (lf 125908377182403) (lf 1080990361923141690) (lf 125908377182403) (lf 125908377182403)) (node (lf 61030076604459) (lf 1130511268944838682) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 24740152582149) (lf 954868683447631936) (lf 24740152582149) (lf 24740152582149)) (node (lf 58827831877675) (lf 9150593961442522431532) (lf 58827831877675) (lf 58827831877675)) (node (lf 112713566560397) (lf 8412697192288196706376) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523800679) (lf 1130522265135022122) (lf 8523800679) (lf 8523800679))) (node (node (lf 7748434236364146507923) (lf 1144000075715215388) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106114751783085) (lf 1080981565829988404) (lf 106114751783085) (lf 106114751783085)) (node (lf 1777753) (lf 8486529217773582450784) (lf 1777753) (lf 1777753)) (node (lf 3326223) (lf 666609716033650700) (lf 3326223) (lf 3326223))) (node (node (lf 85232590957989897410068490) (lf 139646432870440) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356244535) (lf 981884781439172662) (lf 35738356244535) (lf 35738356244535)) (node (lf 17114521759) (lf 1130514566540247052) (lf 17114521759) (lf 17114521759)) (node (lf 3211601) (lf 828753601236353050) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1335435) (lf 126453166161960) (lf 1335435) (lf 1335435)) (node (lf 11476983971) (lf 1144046255204073512) (lf 11476983971) (lf 11476983971)) (node (lf 14430052547) (lf 8855337980866691924032) (lf 14430052547) (lf 14430052547)) (node (lf 140203907735783) (lf 1103486373048336416) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7527046286980775231620) (lf 1008923973604081750) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288703019) (lf 116553870164020) (lf 3288703019) (lf 3288703019)) (node (lf 62128917192781) (lf 9372026963314640552008) (lf 62128917192781) (lf 62128917192781)) (node (lf 2039929) (lf 134703731900490) (lf 2039929) (lf 2039929))) (node (node (lf 10256777031044682629126) (lf 1080949679992553500) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12282388643) (lf 1144039658134208564) (lf 12282388643) (lf 12282388643)) (node (lf 119311441764553) (lf 1130480481410842632) (lf 119311441764553) (lf 119311441764553)) (node (lf 3178785) (lf 882806691430170636) (lf 3178785) (lf 3178785))) (node (node (lf 2214830101) (lf 131948912001064) (lf 2214830101) (lf 2214830101)) (node (lf 140200551833775) (lf 981890277923356730) (lf 140200551833775) (lf 140200551833775)) (node (lf 7181475939) (lf 1103478675661520916) (lf 7181475939) (lf 7181475939)) (node (lf 3227993) (lf 828759099599880230) (lf 3227993) (lf 3227993)))) (node (node (node (lf 9463472261) (lf 112159514787892) (lf 9463472261) (lf 9463472261)) (node (lf 125355869642914) (lf 7379517379178834346028) (lf 125355869642914) (lf 125355869642914)) (node (lf 5973352521) (lf 8412697187890150195264) (lf 5973352521) (lf 5973352521)) (node (lf 16175186096) (lf 138001058660388) (lf 16175186096) (lf 16175186096))) (node (node (lf 95668115996810) (lf 774704900767809564) (lf 95668115996810) (lf 95668115996810)) (node (lf 4228259887) (lf 1026926274868150324) (lf 4228259887) (lf 4228259887)) (node (lf 14430134467) (lf 8486484175180238897236) (lf 14430134467) (lf 14430134467)) (node (lf 210015244632126) (lf 134703731048522) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 14563860629) (lf 8486529180390187106332) (lf 14563860629) (lf 14563860629)) (node (lf 101717107859607) (lf 1035927976698921014) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711950553) (lf 134702523547656) (lf 16711950553) (lf 16711950553)) (node (lf 3195179) (lf 828753600833699860) (lf 3195179) (lf 3195179))) (node (node (lf 1302559) (lf 1008916274136809512) (lf 1302559) (lf 1302559)) (node (lf 106115288670369) (lf 1080973869248479290) (lf 106115288670369) (lf 106115288670369)) (node (lf 1892455) (lf 1103472078725873686) (lf 1892455) (lf 1892455)) (node (lf 3359083) (lf 8781532981377116962864) (lf 3359083) (lf 3359083)))) (node (node (node (lf 79791760605864921497911300) (lf 1116992772475125814) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 100067236438178) (lf 9371810775139363586092) (lf 100067236438178) (lf 100067236438178)) (node (lf 99740291233317385788735498) (lf 1116998268758081600) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023603) (lf 1103489671985922086) (lf 2023603) (lf 2023603))) (node (node (lf 11879456905) (lf 8412490002516081475612) (lf 11879456905) (lf 11879456905)) (node (lf 16040452263) (lf 954875276826345524) (lf 16040452263) (lf 16040452263)) (node (lf 9003002018649834406084) (lf 9371927891819419615318) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3178761) (lf 8781388844198808289288) (lf 3178761) (lf 3178761))) (node (node (lf 14564139145) (lf 1080958476085461032) (lf 14564139145) (lf 14564139145)) (node (lf 136352328261814) (lf 8412616117599299239990) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832853149) (lf 1103466580496564236) (lf 14832853149) (lf 14832853149)) (node (lf 3309887) (lf 7453277321781414592534) (lf 3309887) (lf 3309887))) (node (node (lf 1564831) (lf 1117009263874179112) (lf 1564831) (lf 1564831)) (node (lf 1859779) (lf 1117010363385823290) (lf 1859779) (lf 1859779)) (node (lf 8121016393) (lf 1130522263792844822) (lf 8121016393) (lf 8121016393)) (node (lf 3408249) (lf 8781560013969997512772) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 155655) (lf 1080949681804935196) (lf 155655) (lf 155655)) (node (lf 15100813457) (lf 1035953265466703912) (lf 15100813457) (lf 15100813457)) (node (lf 117111478853765) (lf 136347495776314) (lf 117111478853765) (lf 117111478853765)) (node (lf 1957999) (lf 1103500666297057306) (lf 1957999) (lf 1957999))) (node (node (lf 81000834017446539126980612) (lf 105560230330375) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90067113590792198824411146) (lf 9150620983040286703660) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 112713499443340) (lf 8486511190180933402696) (lf 112713499443340) (lf 112713499443340)) (node (lf 7986798647) (lf 1130507971886301232) (lf 7986798647) (lf 7986798647))) (node (node (lf 10182981046450943836164) (lf 9150404801462079504412) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 132504104607917) (lf 1080983764853276724) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332287348809) (lf 9150666047623862812768) (lf 53332287348809) (lf 53332287348809)) (node (lf 3277077) (lf 828744804203675660) (lf 3277077) (lf 3277077))) (node (node (lf 711654513434574986) (lf 1008906378532012072) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 69823350956087) (lf 9371972910223507357750) (lf 69823350956087) (lf 69823350956087)) (node (lf 139653010866334) (lf 1130534357749841932) (lf 139653010866334) (lf 139653010866334)) (node (lf 3342673) (lf 828753601639006240) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1597603) (lf 131950724382760) (lf 1597603) (lf 1597603)) (node (lf 15235113123) (lf 900814488306352172) (lf 15235113123) (lf 15235113123)) (node (lf 14362935490) (lf 8486421113790339317824) (lf 14362935490) (lf 14362935490)) (node (lf 139654084813030) (lf 1130514567882424352) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 253963) (lf 1080983766665396314) (lf 253963) (lf 253963)) (node (lf 97318390292645) (lf 125351036928052) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553901350691461298487312) (lf 8486529206778466173004) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1121531563521802424) (lf 134704671424600) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10671546515) (lf 8486367050803601473564) (lf 10671546515) (lf 10671546515)) (node (lf 1387137825643986964) (lf 131948912394292) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15101272279) (lf 1103466580228128776) (lf 15101272279) (lf 15101272279)) (node (lf 3326241) (lf 5903633724897170210836) (lf 3326241) (lf 3326241))) (node (node (lf 88521223397517) (lf 954868679756480552) (lf 88521223397517) (lf 88521223397517)) (node (lf 1144019871287656606) (lf 105560230330426) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15369789603) (lf 1130507970007253012) (lf 15369789603) (lf 15369789603)) (node (lf 3359067) (lf 101166210482214) (lf 3359067) (lf 3359067)))) (node (node (node (lf 10000375941) (lf 126450682724363) (lf 10000375941) (lf 10000375941)) (node (lf 125355869642884) (lf 981879282807029804) (lf 125355869642884) (lf 125355869642884)) (node (lf 14564270277) (lf 9371927879724791709760) (lf 14564270277) (lf 14564270277)) (node (lf 974947) (lf 1103492970386636836) (lf 974947) (lf 974947))) (node (node (lf 3288473613) (lf 900805692213231644) (lf 3288473613) (lf 3288473613)) (node (lf 7449468971) (lf 1116998268757737524) (lf 7449468971) (lf 7449468971)) (node (lf 8043744303020015894674) (lf 8855446078252865290324) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3162371) (lf 1130534361910591562) (lf 3162371) (lf 3162371))) (node (node (lf 12416376969) (lf 9371981903129110954012) (lf 12416376969) (lf 12416376969)) (node (lf 105015642841239) (lf 1144014369366425654) (lf 105015642841239) (lf 105015642841239)) (node (lf 190221619183690) (lf 1103489669972656136) (lf 190221619183690) (lf 190221619183690)) (node (lf 3326251) (lf 8781559987581718446100) (lf 3326251) (lf 3326251))) (node (node (lf 2080595991) (lf 1080973869248479272) (lf 2080595991) (lf 2080595991)) (node (lf 106115624206496) (lf 1035940071326974010) (lf 106115624206496) (lf 106115624206496)) (node (lf 15504007335) (lf 1103475377260806166) (lf 15504007335) (lf 15504007335)) (node (lf 3506539) (lf 909831590682116158) (lf 3506539) (lf 3506539)))) (node (node (node (lf 13490069641) (lf 116557561364538) (lf 13490069641) (lf 13490069641)) (node (lf 1035927981531652258) (lf 8412616112101741101100) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 119860459298954) (lf 9372062987713613070400) (lf 119860459298954) (lf 119860459298954)) (node (lf 1859795) (lf 1103500667102363686) (lf 1859795) (lf 1859795))) (node (node (lf 1543675923) (lf 85765799706652) (lf 1543675923) (lf 1543675923)) (node (lf 35737416622121) (lf 112157300195380) (lf 35737416622121) (lf 35737416622121)) (node (lf 9003002018649834291348) (lf 8486529212276024311894) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3293449) (lf 828759097586614280) (lf 3293449) (lf 3293449))) (node (node (lf 972878684649324680) (lf 105557411659816) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 34638576050203) (lf 8265060179407863906358) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832804045) (lf 1103472078054785036) (lf 14832804045) (lf 14832804045)) (node (lf 3195205) (lf 909828289865531414) (lf 3195205) (lf 3195205))) (node (node (lf 10625612834976808796176) (lf 1026938369496236072) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 46734412161093) (lf 1117012562409111610) (lf 46734412161093) (lf 46734412161093)) (node (lf 7584129097) (lf 1103472078994309146) (lf 7584129097) (lf 7584129097)) (node (lf 3539321) (lf 8781623067663315697738) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 548883) (lf 9328558120) (lf 548883) (lf 548883)) (node (lf 1335331) (lf 126450951569448) (lf 1335331) (lf 1335331)) (node (lf 125907840311429) (lf 1144050653250650170) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129856929839) (lf 1130493677161185312) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 95118293049477) (lf 1080973871060746312) (lf 95118293049477) (lf 95118293049477)) (node (lf 96218878664867) (lf 100059450884148) (lf 96218878664867) (lf 96218878664867)) (node (lf 5436465227) (lf 8855464086054305038408) (lf 5436465227) (lf 5436465227)) (node (lf 16712130775) (lf 138000521101360) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537312389) (lf 918820090991296540) (lf 10537312389) (lf 10537312389)) (node (lf 1080969475564880044) (lf 1035951066443415604) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 66526963769429) (lf 1080990361923174502) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277079) (lf 7010456379322219577356) (lf 3277079) (lf 3277079))) (node (node (lf 981871590588432522) (lf 112155286781992) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 96111964126363120197550110) (lf 1144014369366818870) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 193520556769360) (lf 1130488178797658132) (lf 193520556769360) (lf 193520556769360)) (node (lf 3473749) (lf 855785095008075808) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1409359877) (lf 94567328596012) (lf 1409359877) (lf 1409359877)) (node (lf 55528357437477) (lf 1008900880973856812) (lf 55528357437477) (lf 55528357437477)) (node (lf 15436792002) (lf 954868681233039424) (lf 15436792002) (lf 15436792002)) (node (lf 1144046262788341934) (lf 1130534359092019232) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 647215) (lf 1117018061242564708) (lf 647215) (lf 647215)) (node (lf 792728653582860428) (lf 136347495383092) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5839167571) (lf 9150621000632472748108) (lf 5839167571) (lf 5839167571)) (node (lf 2056411) (lf 1130514569895690302) (lf 2056411) (lf 2056411))) (node (node (lf 14429708439) (lf 8265042150715703230492) (lf 14429708439) (lf 14429708439)) (node (lf 11437512784544503578662) (lf 1144046255204073524) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123709622493385) (lf 1103472077786349576) (lf 123709622493385) (lf 123709622493385)) (node (lf 3309861) (lf 6125012668180596998164) (lf 3309861) (lf 3309861))) (node (node (lf 121506840682645) (lf 1035933474257109032) (lf 121506840682645) (lf 121506840682645)) (node (lf 1581121) (lf 918844280247222330) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 134700107169812) (lf 1876069) (lf 1876069)) (node (lf 3490139) (lf 8781623047872106397734) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13221666949) (lf 100059450884103) (lf 13221666949) (lf 13221666949)) (node (lf 56628540203047) (lf 94565114003500) (lf 56628540203047) (lf 56628540203047)) (node (lf 118760746287240) (lf 8486529200181396406336) (lf 118760746287240) (lf 118760746287240)) (node (lf 2023669) (lf 1103512761596231716) (lf 2023669) (lf 2023669))) (node (node (lf 5435957257) (lf 1080949679992406044) (lf 5435957257) (lf 5435957257)) (node (lf 11879702699) (lf 963880277192015924) (lf 11879702699) (lf 11879702699)) (node (lf 1531272257522515988) (lf 9150611997831264501844) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3227907) (lf 1103512765085892696) (lf 3227907) (lf 3227907))) (node (node (lf 12416458901) (lf 9372026939125384740892) (lf 12416458901) (lf 12416458901)) (node (lf 9076653869361651925158) (lf 8412580088802280210486) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733373595) (lf 137997836746760) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260721) (lf 828747003898052630) (lf 3260721) (lf 3260721))) (node (node (lf 10805829783) (lf 1026932871938015272) (lf 10805829783) (lf 10805829783)) (node (lf 5570601027) (lf 963886874261880890) (lf 5570601027) (lf 5570601027)) (node (lf 1108016365720846502) (lf 138001058545686) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3342703) (lf 909834889216999492) (lf 3342703) (lf 3342703)))) (node (node (node (lf 221195) (lf 126450682773515) (lf 221195) (lf 221195)) (node (lf 26940786663433) (lf 8855355984270085161004) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388921925) (lf 8265096218100487585864) (lf 44535388921925) (lf 44535388921925)) (node (lf 2040053) (lf 1130500274902138922) (lf 2040053) (lf 2040053))) (node (node (lf 10403094675) (lf 963856087936040988) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446957) (lf 1026937269984591924) (lf 62126769446957) (lf 62126769446957)) (node (lf 1777879) (lf 9150666042126304673878) (lf 1777879) (lf 1777879)) (node (lf 3244301) (lf 6051198665889813790732) (lf 3244301) (lf 3244301))) (node (node (lf 32437673631771) (lf 117653515960360) (lf 32437673631771) (lf 32437673631771)) (node (lf 483357) (lf 8265096208204882935862) (lf 483357) (lf 483357)) (node (lf 15101288663) (lf 1130496974353940492) (lf 15101288663) (lf 15101288663)) (node (lf 3162443) (lf 8781505945485701529622) (lf 3162443) (lf 3162443))) (node (node (lf 10805829789) (lf 1144031961552699432) (lf 10805829789) (lf 10805829789)) (node (lf 97926090784102505085681668) (lf 1117015860944044090) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6778593321) (lf 1103475377529241626) (lf 6778593321) (lf 6778593321)) (lf 3359103)))) (node (node (node (node (lf 1204357) (lf 109960491499560) (lf 1204357) (lf 1204357)) (node (lf 11208532131) (lf 131948912394280) (lf 11208532131) (lf 11208532131)) (node (lf 8412634141899923931268) (lf 8265042170506912530496) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61030076833871) (lf 1130496975696117792) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 6346382602072256233604) (lf 1144026464867303500) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 94569476931722) (lf 1116992771199516724) (lf 94569476931722) (lf 94569476931722)) (node (lf 62127843434569) (lf 9150620998433449492552) (lf 62127843434569) (lf 62127843434569)) (node (lf 17114783927) (lf 134702926594110) (lf 17114783927) (lf 17114783927))) (node (node (lf 954848892909928580) (lf 1008892084880883740) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1466419) (lf 1035953265466703924) (lf 1466419) (lf 1466419)) (node (lf 12691900403601495457864) (lf 1117024657037197418) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3195163) (lf 828753600296828940) (lf 3195163) (lf 3195163))) (node (node (lf 2214830107) (lf 123151745237032) (lf 2214830107) (lf 2214830107)) (node (lf 106115691372703) (lf 900825483422728250) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101272225) (lf 1103473178103300116) (lf 15101272225) (lf 15101272225)) (node (lf 3408215) (lf 828753601907441700) (lf 3408215) (lf 3408215)))) (node (node (node (lf 2483134469) (lf 1116987274916986924) (lf 2483134469) (lf 2483134469)) (node (lf 88255274378863047984037892) (lf 1080958476085526572) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535120437257) (lf 8265105220901695832128) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584210993) (lf 1130496975964553252) (lf 7584210993) (lf 7584210993))) (node (node (lf 1433745) (lf 136348770959466) (lf 1433745) (lf 1433745)) (node (lf 96768634421388) (lf 954868679756480564) (lf 96768634421388) (lf 96768634421388)) (node (lf 14698586323) (lf 8412679184486756958292) (lf 14698586323) (lf 14698586323)) (node (lf 2089087) (lf 1130534361105285182) (lf 2089087) (lf 2089087))) (node (node (lf 963870386419851410) (lf 918820093004709916) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 101717107957911) (lf 918834384642457654) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564368585) (lf 1103475376321282056) (lf 14564368585) (lf 14564368585)) (node (lf 3260711) (lf 6272613642368306118676) (lf 3260711) (lf 3260711))) (node (node (lf 990879889489084564) (lf 1144019866924613672) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 4362477601) (lf 1008916274136809530) (lf 4362477601) (lf 4362477601)) (node (lf 134155788370116) (lf 1103466581167652886) (lf 134155788370116) (lf 134155788370116)) (node (lf 3514795) (lf 7453367404769078444074) (lf 3514795) (lf 3514795)))) (node (node (node (lf 319495) (lf 981884783653765174) (lf 319495) (lf 319495)) (node (lf 88859811120685952419553286) (lf 7527136367765052981292) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 58829979607107) (lf 8855473088855513284672) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007219) (lf 1130500274633703462) (lf 2007219) (lf 2007219))) (node (node (lf 9731940489) (lf 7084324429206577840156) (lf 9731940489) (lf 9731940489)) (node (lf 11745452199) (lf 1035937872303685684) (lf 11745452199) (lf 11745452199)) (node (lf 117112149942421) (lf 1080980466318524500) (lf 117112149942421) (lf 117112149942421)) (node (lf 3318163) (lf 7969714090555602108424) (lf 3318163) (lf 3318163))) (node (node (lf 14564139157) (lf 981879282806915112) (lf 14564139157) (lf 14564139157)) (node (lf 9076653868811560468630) (lf 9150449851752004452406) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224362949183415074970) (lf 1103463281961631756) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3408183) (lf 8781370837496880168982) (lf 3408183) (lf 3408183))) (node (node (lf 12819095707) (lf 1008922871206674472) (lf 12819095707) (lf 12819095707)) (node (lf 14161584323) (lf 1117009263874179130) (lf 14161584323) (lf 14161584323)) (node (lf 6913040425) (lf 1130514567211335702) (lf 6913040425) (lf 6913040425)) (node (lf 3473779) (lf 1071967774337515594) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1269899) (lf 131950724382778) (lf 1269899) (lf 1269899)) (node (lf 3288670245) (lf 9150539918246993887276) (lf 3288670245) (lf 3288670245)) (node (lf 1495239061920104516) (lf 9150539933640156676168) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 8523817079) (lf 1103489672254357546) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013723795) (lf 1035913683047710748) (lf 12013723795) (lf 12013723795)) (node (lf 91880723694654925561987088) (lf 1144030862041055284) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1761491) (lf 8855473103149164445786) (lf 1761491) (lf 1761491)) (node (lf 3211535) (lf 828743704692031500) (lf 3211535) (lf 3211535))) (node (node (lf 50031738707987) (lf 126450682724392) (lf 50031738707987) (lf 50031738707987)) (node (lf 434221) (lf 9371909859828724056118) (lf 434221) (lf 434221)) (node (lf 17114603679) (lf 138001058463756) (lf 17114603679) (lf 17114603679)) (node (lf 3391821) (lf 6272613645666841002010) (lf 3391821) (lf 3391821))) (node (node (lf 15100813471) (lf 119853881704488) (lf 15100813471) (lf 15100813471)) (node (lf 117111478853827) (lf 1080989262411497530) (lf 117111478853827) (lf 117111478853827)) (node (lf 8120770601) (lf 138001058578458) (lf 8120770601) (lf 8120770601)) (lf 3506559))))) (node (node (node (node (node (lf 155653) (lf 85771235573788) (lf 155653) (lf 155653)) (node (lf 123705863938193) (lf 1035951066443415592) (lf 123705863938193) (lf 123705863938193)) (node (lf 117111747322053) (lf 1117019159478976570) (lf 117111747322053) (lf 117111747322053)) (node (lf 1630363545429098570) (lf 1130514567479771162) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 42334217805837) (lf 981890281211904064) (lf 42334217805837) (lf 42334217805837)) (node (lf 32438747488291) (lf 8486529189186280128556) (lf 32438747488291) (lf 32438747488291)) (node (lf 121509793849485) (lf 8486484168583169130568) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523800663) (lf 1130534359763107882) (lf 8523800663) (lf 8523800663))) (node (node (lf 1220629) (lf 819740897981153308) (lf 1220629) (lf 1220629)) (node (lf 132503030849709) (lf 1117010363385823284) (lf 132503030849709) (lf 132503030849709)) (node (lf 53332287348821) (lf 9150612004428334268512) (lf 53332287348821) (lf 53332287348821)) (node (lf 3178773) (lf 7969660049559096819724) (lf 3178773) (lf 3178773))) (node (node (lf 87421711769747) (lf 100059450884136) (lf 87421711769747) (lf 87421711769747)) (node (lf 35738356244527) (lf 9371927874227233570870) (lf 35738356244527) (lf 35738356244527)) (node (lf 139653010899158) (lf 134699570298892) (lf 139653010899158) (lf 139653010899158)) (node (lf 3244369) (lf 855785094605422618) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1597579) (lf 9329000488) (lf 1597579) (lf 1597579)) (node (lf 12013854883) (lf 819749693805723692) (lf 12013854883) (lf 12013854883)) (node (lf 15503794371) (lf 9150485886046581620800) (lf 15503794371) (lf 15503794371)) (node (lf 132507192058031) (lf 1130507970812559392) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 253969) (lf 1026938372113596502) (lf 253969) (lf 253969)) (node (lf 26941055131661) (lf 117653516009524) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192777) (lf 9150539935839179931724) (lf 62128917192777) (lf 62128917192777)) (node (lf 206716307161176) (lf 138002266783818) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10256777044238822162438) (lf 1116978477548388380) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12282388627) (lf 126450951569460) (lf 12282388627) (lf 12282388627)) (node (lf 136903762043093) (lf 1130484879457419272) (lf 136903762043093) (lf 136903762043093)) (node (lf 3211553) (lf 909828289194442764) (lf 3211553) (lf 3211553))) (node (node (lf 2214830093) (lf 136347495383080) (lf 2214830093) (lf 2214830093)) (node (lf 140200551833759) (lf 1008911876090232890) (lf 140200551833759) (lf 140200551833759)) (node (lf 7181492323) (lf 134702523645972) (lf 7181492323) (lf 7181492323)) (node (lf 3277145) (lf 855785095410728998) (lf 3277145) (lf 3277145)))) (node (node (node (lf 10000343173) (lf 116557561364532) (lf 10000343173) (lf 10000343173)) (node (lf 1026915284114751620) (lf 864785690750566444) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933703852041) (lf 8486484164185122619456) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175186096) (lf 1103486373316771876) (lf 16175186096) (lf 16175186096))) (node (node (lf 1187857) (lf 85765396955164) (lf 1187857) (lf 1187857)) (node (lf 7449485359) (lf 1035933474257109044) (lf 7449485359) (lf 7449485359)) (node (lf 14430134419) (lf 8855419056655101018196) (lf 14430134419) (lf 14430134419)) (node (lf 17114783983) (lf 138002265931850) (lf 17114783983) (lf 17114783983))) (node (node (lf 10805764233) (lf 9150611967044938924060) (lf 10805764233) (lf 10805764233)) (node (lf 135802102669479) (lf 100062672142390) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711885001) (lf 138001058430984) (lf 16711885001) (lf 16711885001)) (node (lf 3244331) (lf 8781442893991406600212) (lf 3244331) (lf 3244331))) (node (node (lf 2214846491) (lf 1026930672914726952) (lf 2214846491) (lf 2214846491)) (node (lf 869299194036617376) (lf 1117002666804314170) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 7986864231) (lf 1130493676490096662) (lf 7986864231) (lf 7986864231)) (node (lf 3391851) (lf 8781560002974881234992) (lf 3391851) (lf 3391851)))) (node (node (node (lf 9740205152082650513412) (lf 105562444922938) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 126455515504802) (lf 7822320301741961707564) (lf 126455515504802) (lf 126455515504802)) (node (lf 120410282221763) (lf 1144019866924957760) (lf 120410282221763) (lf 120410282221763)) (node (lf 2056419) (lf 1130514568285077542) (lf 2056419) (lf 2056419))) (node (node (lf 11879587985) (lf 9150359765465805717532) (lf 11879587985) (lf 11879587985)) (node (lf 16040583343) (lf 981896874993221684) (lf 16040583343) (lf 16040583343)) (node (lf 9003002018649834406036) (lf 8412724221582542372950) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3211529) (lf 6494001586253917896712) (lf 3211529) (lf 3211529))) (node (node (lf 828750302433935496) (lf 1116987273641295912) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 4228341803) (lf 8486403093894271664182) (lf 4228341803) (lf 4228341803)) (node (lf 15101305045) (lf 1130488178260787212) (lf 15101305045) (lf 15101305045)) (node (lf 3350935) (lf 792716003158392854) (lf 3350935) (lf 3350935))) (node (node (lf 1318945) (lf 1144030862041055272) (lf 1318945) (lf 1318945)) (node (lf 14161633475) (lf 1026940568519524410) (lf 14161633475) (lf 14161633475)) (node (lf 8121016361) (lf 1130534358420930582) (lf 8121016361) (lf 8121016361)) (node (lf 3424633) (lf 1071964470836330564) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 155659) (lf 94560953106439) (lf 155659) (lf 155659)) (node (lf 15101075617) (lf 1080989262411497512) (lf 15101075617) (lf 15101075617)) (node (lf 125907571875973) (lf 139646433312826) (lf 125907571875973) (lf 125907571875973)) (node (lf 62129856929895) (lf 1130522264061280282) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 95118293082253) (lf 1116998270033264704) (lf 95118293082253) (lf 95118293082253)) (node (lf 90068884478223274941366282) (lf 1080958476085968940) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120960038027404) (lf 9150593976835685220424) (lf 120960038027404) (lf 120960038027404)) (node (lf 7986667575) (lf 1103489672657010736) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537312403) (lf 9371765730346996776988) (lf 10537312403) (lf 10537312403)) (node (lf 132503030833297) (lf 1117012562409111604) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526963769431) (lf 8855473108646722584676) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162391) (lf 6125012663782550487052) (lf 3162391) (lf 3162391))) (node (node (lf 8043492070650799079562) (lf 1144014369366392872) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 34638576148527) (lf 1035927976967716918) (lf 34638576148527) (lf 34638576148527)) (node (lf 139652608213150) (lf 1103464382010146836) (lf 139652608213150) (lf 139652608213150)) (node (lf 3375445) (lf 747685504442744864) (lf 3375445) (lf 3375445)))) (node (node (node (lf 873787397950750852) (lf 136348770959400) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 8338730055520019054755) (lf 954857684640104492) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15436677314) (lf 9371864829330008408128) (lf 15436677314) (lf 15436677314)) (node (lf 1144046262788341934) (lf 134700912476192) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 253959) (lf 1117015862219309152) (lf 253959) (lf 253959)) (node (lf 97318390292621) (lf 126450682773556) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553901350691461298454544) (lf 8855464088253328293964) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1121531563521802424) (lf 134706147819630) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12282159251) (lf 864776897476165660) (lf 12282159251) (lf 12282159251)) (node (lf 1499191) (lf 136347495776308) (lf 1499191) (lf 1499191)) (node (lf 136903762043081) (lf 1130488177992351752) (lf 136903762043081) (lf 136903762043081)) (node (lf 3178789) (lf 6493929535256949604372) (lf 3178789) (lf 3178789))) (node (node (lf 121506840682651) (lf 963875879145439272) (lf 121506840682651) (lf 121506840682651)) (node (lf 1144019871287591070) (lf 1080969471201902650) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15504007363) (lf 1103489670777962516) (lf 15504007363) (lf 15504007363)) (node (lf 3391835) (lf 972878685722574886) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11074117765) (lf 9329000500) (lf 11074117765) (lf 11074117765)) (node (lf 1368103) (lf 1008900880973905964) (lf 1368103) (lf 1368103)) (node (lf 13490495625) (lf 8412724209487914467392) (lf 13490495625) (lf 13490495625)) (node (lf 974931) (lf 1130514568150859812) (lf 974931) (lf 974931))) (node (node (lf 5435957261) (lf 963856087935942684) (lf 5435957261) (lf 5435957261)) (node (lf 4228243495) (lf 1144019866924613684) (lf 4228243495) (lf 4228243495)) (node (lf 1744981) (lf 9150593983432754987092) (lf 1744981) (lf 1744981)) (node (lf 3187075) (lf 134704670638160) (lf 3187075) (lf 3187075))) (node (node (lf 14563860617) (lf 1080949679992946716) (lf 14563860617) (lf 14563860617)) (node (lf 105015642742935) (lf 7379562420672666271798) (lf 105015642742935) (lf 105015642742935)) (node (lf 190221619183642) (lf 1130511267736879112) (lf 190221619183642) (lf 190221619183642)) (node (lf 3178801) (lf 1071938082557263892) (lf 3178801) (lf 3178801))) (node (node (lf 4228112411) (lf 1117002666804314152) (lf 4228112411) (lf 4228112411)) (node (lf 106115221553312) (lf 112157300195386) (lf 106115221553312) (lf 106115221553312)) (node (lf 16577847527) (lf 1130496975025029142) (lf 16577847527) (lf 16577847527)) (node (lf 3244399) (lf 104465953325118) (lf 3244399) (lf 3244399)))) (node (node (node (lf 109960827576452) (lf 117657073008698) (lf 109960827576452) (lf 109960827576452)) (node (lf 26940786663461) (lf 8486403088396713525292) (lf 26940786663461) (lf 26940786663461)) (node (lf 981896882577490058) (lf 8855355999663247949896) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1859763) (lf 1130522264866586662) (lf 1859763) (lf 1859763))) (node (node (lf 1812111379) (lf 864776894657495068) (lf 1812111379) (lf 1812111379)) (node (lf 35737416605737) (lf 1117004865827602484) (lf 35737416605737) (lf 35737416605737)) (node (lf 1761367) (lf 8855464093750886432854) (lf 1761367) (lf 1761367)) (node (lf 3326217) (lf 5534689831825006821388) (lf 3326217) (lf 3326217))) (node (node (lf 972878685320429704) (lf 109955995041832) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 532539) (lf 8486421108292781178934) (lf 532539) (lf 532539)) (node (lf 14832803997) (lf 1130493675819008012) (lf 14832803997) (lf 14832803997)) (node (lf 3227973) (lf 1071957876451164182) (lf 3227973) (lf 3227973))) (node (node (lf 10625756950164884652048) (lf 1035945568885194792) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 55530505183301) (lf 1144034160575987770) (lf 55530505183301) (lf 55530505183301)) (node (lf 7584129065) (lf 1130493676758532122) (lf 7584129065) (lf 7584129065)) (node (lf 3187075) (lf 1071975465952673872) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548899) (lf 100059182333963) (lf 548899) (lf 548899)) (node (lf 2617548835) (lf 1080990361923141672) (lf 2617548835) (lf 2617548835)) (node (lf 125908377182341) (lf 7527172407557188288576) (lf 125908377182341) (lf 125908377182341)) (node (lf 69826572574823) (lf 1103473178908606496) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 112710479093893) (lf 1117002668079775816) (lf 112710479093893) (lf 112710479093893)) (node (lf 783720904639398026) (lf 864791188308672564) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449747535) (lf 9150611991234194735176) (lf 7449747535) (lf 7449747535)) (node (lf 16712130743) (lf 1103500667773452336) (lf 16712130743) (lf 16712130743))) (node (node (lf 14295474325) (lf 954848888547131420) (lf 14295474325) (lf 14295474325)) (node (lf 1080961229026328720) (lf 123152416636980) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 66526426865737) (lf 1117019159479009382) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293463) (lf 6272613637970259607564) (lf 3293463) (lf 3293463))) (node (node (lf 1286173) (lf 116553870164008) (lf 1286173) (lf 1286173)) (node (lf 96114251527134608588390430) (lf 9150666024534118629430) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 193520556769312) (lf 1103469879568367636) (lf 193520556769312) (lf 193520556769312)) (node (lf 3490133) (lf 1071957877122252832) (lf 3490133) (lf 3490133)))) (node (node (node (lf 2483101701) (lf 981879286095626284) (lf 2483101701) (lf 2483101701)) (node (lf 55528894308389) (lf 1026915279751774252) (lf 55528894308389) (lf 55528894308389)) (node (lf 1646665) (lf 8855392024062220468288) (lf 1646665) (lf 1646665)) (node (lf 139654017630382) (lf 1103473179177041956) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 81605370723245044590002182) (lf 1080990363735162982) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 96768634470564) (lf 139646432919604) (lf 96768634470564) (lf 96768634470564)) (node (lf 6107603027) (lf 9150666036628746534988) (lf 6107603027) (lf 6107603027)) (node (lf 2056413) (lf 138001460625470) (lf 2056413) (lf 2056413))) (node (node (lf 14429905047) (lf 8412616103305648078876) (lf 14429905047) (lf 14429905047)) (node (lf 11437512780695877238806) (lf 1144050653250650164) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136904298930389) (lf 1130493675550572552) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162407) (lf 6272586620770541846548) (lf 3162407) (lf 3162407))) (node (node (lf 121506840682637) (lf 105560230330408) (lf 121506840682637) (lf 121506840682637)) (node (lf 4362592305) (lf 954873077803057210) (lf 4362592305) (lf 4362592305)) (node (lf 6778560549) (lf 137998642053140) (lf 6778560549) (lf 6778560549)) (node (lf 3318163) (lf 8781442906086034505770) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221798021) (lf 100064886734902) (lf 13221798021) (lf 13221798021)) (node (lf 88858040197222780681601030) (lf 1080958476085575724) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663051) (lf 9150611986836148224064) (lf 1663051) (lf 1663051)) (node (lf 2056437) (lf 1130534359360454692) (lf 2056437) (lf 2056437))) (node (node (lf 3288604689) (lf 1116978477548240924) (lf 3288604689) (lf 3288604689)) (node (lf 11879702695) (lf 981894675969933364) (lf 11879702695) (lf 11879702695)) (node (lf 1531272257522401300) (lf 9371972926716181774420) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3252619) (lf 1130534362850115672) (lf 3252619) (lf 3252619))) (node (node (lf 14563942549) (lf 94561490010152) (lf 14563942549) (lf 14563942549)) (node (lf 9076653869361651925142) (lf 8486367065097252634678) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14698569931) (lf 1103500665089097736) (lf 14698569931) (lf 14698569931)) (node (lf 3309873) (lf 8781343815899115896854) (lf 3309873) (lf 3309873))) (node (node (lf 12819112095) (lf 1035940071326973992) (lf 12819112095) (lf 12819112095)) (node (lf 6644342851) (lf 1008922871206674490) (lf 6644342851) (lf 6644342851)) (node (lf 7584145509) (lf 1103486372377247766) (lf 7584145509) (lf 7584145509)) (node (lf 3482023) (lf 107764488208452) (lf 3482023) (lf 3482023)))) (node (node (node (lf 352267) (lf 126453166161978) (lf 352267) (lf 352267)) (node (lf 3288670247) (lf 9150503889449974857772) (lf 3288670247) (lf 3288670247)) (node (lf 44535388921869) (lf 8412670170690432434248) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007269) (lf 134702523826218) (lf 2007269) (lf 2007269))) (node (node (lf 12013707411) (lf 981870486713958428) (lf 12013707411) (lf 12013707411)) (node (lf 62125695672337) (lf 116555346772020) (lf 62125695672337) (lf 62125695672337)) (node (lf 14564384919) (lf 9372026971011221946454) (lf 14564384919) (lf 14564384919)) (node (lf 3260685) (lf 6124985642184786214924) (lf 3260685) (lf 3260685))) (node (node (lf 50029725442067) (lf 119852807651368) (lf 50029725442067) (lf 50029725442067)) (node (lf 532533) (lf 9150539923744552026166) (lf 532533) (lf 532533)) (node (lf 17114603739) (lf 1103478675124649996) (lf 17114603739) (lf 17114603739)) (node (lf 3195211) (lf 8781532967083465801750) (lf 3195211) (lf 3195211))) (node (node (lf 106113677910173) (lf 1008926169741606952) (lf 106113677910173) (lf 106113677910173)) (node (lf 97926681079912863791333380) (lf 1144037459110920250) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8121098313) (lf 1130496975293464602) (lf 8121098313) (lf 8121098313)) (lf 3383707)))) (node (node (node (node (lf 1335429) (lf 117657073008680) (lf 1335429) (lf 1335429)) (node (lf 11476967587) (lf 136347495776296) (lf 11476967587) (lf 11476967587)) (node (lf 8412670170696942895236) (lf 8412616123096857378880) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 69826438324303) (lf 1130500274231050272) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7526974222789667537028) (lf 963886877818667092) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 95668988559498) (lf 105557411708980) (lf 95668988559498) (lf 95668988559498)) (node (lf 62128917192783) (lf 9371981927318366765128) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577781975) (lf 138001461477438) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237015) (lf 1026906483658801180) (lf 1237015) (lf 1237015)) (node (lf 3691421747) (lf 125351439925300) (lf 3691421747) (lf 3691421747)) (node (lf 12691900407449987498056) (lf 1144050653250650218) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3244315) (lf 7453250294686092181516) (lf 3244315) (lf 3244315))) (node (node (lf 15944730714125) (lf 125351036928040) (lf 15944730714125) (lf 15944730714125)) (node (lf 140200686117047) (lf 918839882200645690) (lf 140200686117047) (lf 140200686117047)) (node (lf 123709823844512) (lf 1130494775867523092) (lf 123709823844512) (lf 123709823844512)) (node (lf 3424599) (lf 8781397866791225835556) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4630618117) (lf 100064886702132) (lf 4630618117) (lf 4630618117)) (node (lf 125905692565667) (lf 1116987273641361452) (lf 125905692565667) (lf 125905692565667)) (node (lf 5973286981) (lf 8412679173491640680512) (lf 5973286981) (lf 5973286981)) (node (lf 62129856716849) (lf 1103478676735262756) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1302667) (lf 1117024658312331376) (lf 1302667) (lf 1302667)) (node (lf 1433647) (lf 963875879145439284) (lf 1433647) (lf 1433647)) (node (lf 14295916739) (lf 8855401042256591503444) (lf 14295916739) (lf 14295916739)) (node (lf 210015244697710) (lf 134703328395332) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 10805764245) (lf 8412670146501176623132) (lf 10805764245) (lf 10805764245)) (node (lf 105015777091751) (lf 981884780365168694) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711885013) (lf 1130496974085505032) (lf 16711885013) (lf 16711885013)) (node (lf 3309863) (lf 828750302298767380) (lf 3309863) (lf 3309863))) (node (node (lf 990879889489084556) (lf 918844280247222312) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 106115691389105) (lf 1026930672914726970) (lf 106115691389105) (lf 106115691389105)) (node (lf 134155788370084) (lf 1130488178931875862) (lf 134155788370084) (lf 134155788370084)) (node (lf 3506533) (lf 7969903260431649685546) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1122313) (lf 1008906381418037302) (lf 1122313) (lf 1122313)) (node (lf 88859811120685952352403462) (lf 7822284272944942678060) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99739700883462732043010058) (lf 9150620994035402981440) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056439) (lf 134702523793446) (lf 2056439) (lf 2056439))) (node (node (lf 10805715085) (lf 7822194192156302082076) (lf 10805715085) (lf 10805715085)) (node (lf 12819226795) (lf 109958276907060) (lf 12819226795) (lf 12819226795)) (node (lf 121510599237829) (lf 9150666041026793046100) (lf 121510599237829) (lf 121510599237829)) (node (lf 3514795) (lf 6125057697579801018376) (lf 3514795) (lf 3514795))) (node (node (lf 12416458889) (lf 1026915279751708712) (lf 12416458889) (lf 12416458889)) (node (lf 12953526455) (lf 9371810780636921724982) (lf 12953526455) (lf 12953526455)) (node (lf 15101305051) (lf 1130484879725854732) (lf 15101305051) (lf 15101305051)) (node (lf 3522871) (lf 828753600967917590) (lf 3522871) (lf 3522871))) (node (node (lf 1302683) (lf 1026937269984591912) (lf 1302683) (lf 1302683)) (node (lf 15235326147) (lf 1144030862041055290) (lf 15235326147) (lf 15235326147)) (node (lf 8121098343) (lf 134700241387542) (lf 8121098343) (lf 8121098343)) (node (lf 3506547) (lf 130854232637520) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1400971) (lf 136348770959418) (lf 1400971) (lf 1400971)) (node (lf 2751766537) (lf 8265105209906579554348) (lf 2751766537) (lf 2751766537)) (node (lf 1495237412451287052) (lf 8265105225299742343240) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 8121147495) (lf 1130514568553513002) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161207443) (lf 85769020932124) (lf 14161207443) (lf 14161207443)) (node (lf 91882494582086001678942224) (lf 1008923970718318644) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14430134423) (lf 1080983764853407834) (lf 14430134423) (lf 14430134423)) (node (lf 3244303) (lf 7010429357724455305228) (lf 3244303) (lf 3244303))) (node (node (lf 85231410240267290920763402) (lf 7113965608) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 434205) (lf 8265123229802647207990) (lf 434205) (lf 434205)) (node (lf 17114554583) (lf 1130507969470382092) (lf 17114554583) (lf 17114554583)) (node (lf 3457357) (lf 828750302701420570) (lf 3457357) (lf 3457357))) (node (node (lf 10805813393) (lf 1080983764853276712) (lf 10805813393) (lf 10805813393)) (node (lf 125907571876035) (lf 1117018059967332410) (lf 125907571876035) (lf 125907571876035)) (node (lf 13282196226605658701896) (lf 1103486372645683226) (lf 13282196226605658701896) (lf 13282196226605658701896)) (lf 3539327))))) (node (node (node (node (node (lf 286725) (lf 864776899690758172) (lf 286725) (lf 286725)) (node (lf 123708011454621) (lf 1080987063388209192) (lf 123708011454621) (lf 123708011454621)) (node (lf 125907840344261) (lf 1144040757645852730) (lf 125907840344261) (lf 125907840344261)) (node (lf 1630363545429098538) (lf 134700509823002) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 80999653353768227677749252) (lf 1008911876090232839) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 58827831894059) (lf 9150611975841031946284) (lf 58827831894059) (lf 58827831894059)) (node (lf 121509793800333) (lf 9150566955237920948296) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523800631) (lf 134702523875376) (lf 8523800631) (lf 8523800631))) (node (node (lf 46732801187861) (lf 7084369465202851627036) (lf 46732801187861) (lf 46732801187861)) (node (lf 132504104607919) (lf 1008926169741606964) (lf 132504104607919) (lf 132504104607919)) (node (lf 48934106603593) (lf 8855473106447699329120) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195157) (lf 8781316788803793485836) (lf 3195157) (lf 3195157))) (node (node (lf 120407194837147) (lf 864791188308672552) (lf 120407194837147) (lf 120407194837147)) (node (lf 69823350956091) (lf 9150593966940080570422) (lf 69823350956091) (lf 69823350956091)) (node (lf 123159933796510) (lf 137998105182220) (lf 123159933796510) (lf 123159933796510)) (node (lf 3260753) (lf 972878684917268506) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1335443) (lf 131948911853575) (lf 1335443) (lf 1335443)) (node (lf 15235080355) (lf 94561892728876) (lf 15235080355) (lf 15235080355)) (node (lf 15503909065) (lf 9371846814931498893376) (lf 15503909065) (lf 15503909065)) (node (lf 140203907735727) (lf 1103489671583268896) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 385041) (lf 1117010364661170262) (lf 385041) (lf 385041)) (node (lf 26941055082509) (lf 119852807700532) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553310987325458780586000) (lf 9150548943038434689100) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 136905708437720) (lf 16443179088) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10256777044239291965446) (lf 1144000075715264540) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 100067571941522) (lf 1080990361923141684) (lf 100067571941522) (lf 100067571941522)) (node (lf 14564384981) (lf 1103464381204840456) (lf 14564384981) (lf 14564384981)) (node (lf 3244321) (lf 101164465651724) (lf 3244321) (lf 3244321))) (node (node (lf 1946329101) (lf 139646432919592) (lf 1946329101) (lf 1946329101)) (node (lf 864796144030826654) (lf 1026926274868150330) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15504023779) (lf 138001058529300) (lf 15504023779) (lf 15504023779)) (node (lf 3293529) (lf 882806693175001126) (lf 3293529) (lf 3293529)))) (node (node (node (lf 11074084997) (lf 119856096297012) (lf 11074084997) (lf 11074084997)) (node (lf 125355399856260) (lf 900814488306401324) (lf 125355399856260) (lf 125355399856260)) (node (lf 5436416009) (lf 981890278997311552) (lf 5436416009) (lf 5436416009)) (node (lf 16175186096) (lf 1130507971080994852) (lf 16175186096) (lf 16175186096))) (node (node (lf 1140957193) (lf 85765799608348) (lf 1140957193) (lf 1140957193)) (node (lf 3154468903) (lf 105560230330420) (lf 3154468903) (lf 3154468903)) (node (lf 14698569923) (lf 9150566961834990714964) (lf 14698569923) (lf 14698569923)) (node (lf 17114718399) (lf 1103500669518282826) (lf 17114718399) (lf 17114718399))) (node (node (lf 12416458903) (lf 8855473069064303984668) (lf 12416458903) (lf 12416458903)) (node (lf 135802102669463) (lf 1080963973643714614) (lf 135802102669463) (lf 135802102669463)) (node (lf 9150593986187843240136) (lf 1103486371437723656) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3260715) (lf 1071957876316946452) (lf 3260715) (lf 3260715))) (node (node (lf 2214846487) (lf 1035937872303685672) (lf 2214846487) (lf 2214846487)) (node (lf 106115624272048) (lf 1144024264971190330) (lf 106115624272048) (lf 106115624272048)) (node (lf 7449927719) (lf 1103473178237517846) (lf 7449927719) (lf 7449927719)) (node (lf 3441003) (lf 972874282441506864) (lf 3441003) (lf 3441003)))) (node (node (node (lf 9740205152083120300038) (lf 109960491499578) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 126456052375714) (lf 8043681230626878980140) (lf 126456052375714) (lf 126456052375714)) (node (lf 981896882577490058) (lf 9150666030031676768320) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2056403) (lf 134701315129382) (lf 2056403) (lf 2056403))) (node (node (lf 792721505079361672) (lf 9371720694350722990108) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 8781505959783715651750) (lf 1008918473160097844) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9002984002601856041108) (lf 8855446079352376918102) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3227913) (lf 828753600028393480) (lf 3227913) (lf 3227913))) (node (node (lf 972865490509791368) (lf 1144008871808172072) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 4228341787) (lf 9150485880549023481910) (lf 4228341787) (lf 4228341787)) (node (lf 15101305037) (lf 1103469879031496716) (lf 15101305037) (lf 15101305037)) (node (lf 3547567) (lf 7969786155846221561878) (lf 3547567) (lf 3547567))) (node (node (lf 53330676293663) (lf 981902372551442472) (lf 53330676293663) (lf 53330676293663)) (node (lf 15235375299) (lf 119853881704506) (lf 15235375299) (lf 15235375299)) (node (lf 6912811049) (lf 1103469879971020826) (lf 6912811049) (lf 6912811049)) (node (lf 3449251) (lf 8781623064364780814404) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 286731) (lf 94560953106443) (lf 286731) (lf 286731)) (node (lf 123708011454609) (lf 1117018059967332392) (lf 123708011454609) (lf 123708011454609)) (node (lf 125908377247941) (lf 1117024657037197370) (lf 125908377247941) (lf 125908377247941)) (node (lf 69826572574827) (lf 1130534358689366042) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 112710479126669) (lf 918844284475113544) (lf 112710479126669) (lf 112710479126669)) (node (lf 90068884532267570048622602) (lf 1116987273641803820) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 990904631520952460) (lf 8486529204579442917448) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17114800375) (lf 1130514568956166192) (lf 17114800375) (lf 17114800375))) (node (node (lf 14295408787) (lf 864776894657544220) (lf 14295408787) (lf 14295408787)) (node (lf 132504104607889) (lf 1144034160575987764) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526426882121) (lf 9150621013826612281444) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211543) (lf 6272586616372495335436) (lf 3211543) (lf 3211543))) (node (node (lf 981871590655615114) (lf 105557411708968) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 69823216705591) (lf 8855473083357955145782) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843297) (lf 1130485979774369812) (lf 1843297) (lf 1843297)) (node (lf 3391829) (lf 7969786161343779700768) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1089541) (lf 139647305891880) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 963864884029063212) (lf 1351717) (lf 1351717)) (node (lf 126458200129730) (lf 8265096213702441074752) (lf 126458200129730) (lf 126458200129730)) (node (lf 131957436235950) (lf 137999447359520) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 385055) (lf 1035953267949748324) (lf 385055) (lf 385055)) (node (lf 95119232770189) (lf 7114014772) (lf 95119232770189) (lf 95119232770189)) (node (lf 101553901350691461164236816) (lf 9150611993433217990732) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 136905573990584) (lf 138004682702958) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 14429642899) (lf 9150449837458353291292) (lf 14429642899) (lf 14429642899)) (node (lf 34638307680279) (lf 139646433312820) (lf 34638307680279) (lf 34638307680279)) (node (lf 14564384969) (lf 1103469878763061256) (lf 14564384969) (lf 14564384969)) (node (lf 3195173) (lf 7010438369321756573716) (lf 3195173) (lf 3195173))) (node (node (lf 86322065875085) (lf 981890277923356712) (lf 86322065875085) (lf 86322065875085)) (node (lf 9371810785588483047582) (lf 1116998268757737530) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15504007331) (lf 1103492969312894996) (lf 15504007331) (lf 15504007331)) (node (lf 3440987) (lf 1071957877524906022) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13221601413) (lf 131950724382772) (lf 13221601413) (lf 13221601413)) (node (lf 30239321546787) (lf 1026915279751823404) (lf 30239321546787) (lf 30239321546787)) (node (lf 14564270217) (lf 8486511185782886891584) (lf 14564270217) (lf 14564270217)) (node (lf 811091) (lf 134701180911652) (lf 811091) (lf 811091))) (node (node (lf 2214731785) (lf 1026906483658653724) (lf 2214731785) (lf 2214731785)) (node (lf 7449468967) (lf 918844280247222324) (lf 7449468967) (lf 7449468967)) (node (lf 48933972254741) (lf 8486529211176512684116) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195139) (lf 134706147213392) (lf 3195139) (lf 3195139))) (node (node (lf 14564139159) (lf 1144000075715657756) (lf 14564139159) (lf 14564139159)) (node (lf 135802505322647) (lf 7527136373262611120182) (lf 135802505322647) (lf 135802505322647)) (node (lf 14832853195) (lf 1130514566271811592) (lf 14832853195) (lf 14832853195)) (node (lf 3211569) (lf 8781623037976501747732) (lf 3211569) (lf 3211569))) (node (node (lf 4228112407) (lf 1144024264971190312) (lf 4228112407) (lf 4228112407)) (node (lf 1597507) (lf 1117004865827602490) (lf 1597507) (lf 1597507)) (node (lf 16040911015) (lf 1130500273559961622) (lf 16040911015) (lf 16040911015)) (node (lf 3285391) (lf 972881985465417790) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1138699) (lf 119856096297018) (lf 1138699) (lf 1138699)) (node (lf 22542605918217) (lf 8855337969871575646252) (lf 22542605918217) (lf 22542605918217)) (node (lf 119860392116362) (lf 9150503904843137646664) (lf 119860392116362) (lf 119860392116362)) (node (lf 1728691) (lf 1130534359494672422) (lf 1728691) (lf 1728691))) (node (node (lf 1812127763) (lf 900805692213329948) (lf 1812127763) (lf 1812127763)) (node (lf 26941055115281) (lf 963886874261880884) (lf 26941055115281) (lf 26941055115281)) (node (lf 1540295949653041234) (lf 9150611998930776129622) (lf 1540295949653041234) (lf 1540295949653041234)) (node (lf 3178765) (lf 5682263784414951669772) (lf 3178765) (lf 3178765))) (node (node (lf 972878685320413320) (lf 112155286732840) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 483381) (lf 9150503894947532996662) (lf 483381) (lf 483381)) (node (lf 14832738461) (lf 1103473177566429196) (lf 14832738461) (lf 14832738461)) (node (lf 3260741) (lf 7231979443291280621590) (lf 3260741) (lf 3260741))) (node (node (lf 87046201075363972919820304) (lf 1080981565829988392) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 55531042054213) (lf 1026943867054456890) (lf 55531042054213) (lf 55531042054213)) (node (lf 8121000009) (lf 1103473178505953306) (lf 8121000009) (lf 8121000009)) (lf 3219847)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100064886702120) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 1117019159478976552) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172896167502018) (lf 7822320312737077985344) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 69826572574799) (lf 1130494776672829472) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 112711552835717) (lf 981896878281670732) (lf 112711552835717) (lf 112711552835717)) (node (lf 783720904639398026) (lf 100062672109620) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449731147) (lf 9371972920119112007752) (lf 7449731147) (lf 7449731147)) (node (lf 17114783975) (lf 1103512762401538096) (lf 17114783975) (lf 17114783975))) (node (node (lf 14295408773) (lf 963856087936090140) (lf 14295408773) (lf 14295408773)) (node (lf 1080969475564880016) (lf 1080987063388209204) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 66526963769417) (lf 9150666050922397696102) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326231) (lf 828750301761896460) (lf 3326231) (lf 3326231))) (node (node (lf 18143888236565) (lf 117653516009512) (lf 18143888236565) (lf 18143888236565)) (node (lf 96114251522628260181950494) (lf 9372026953419035902006) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15101305049) (lf 1130491477332590612) (lf 15101305049) (lf 15101305049)) (node (lf 3539285) (lf 8781532972581023940640) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4630585349) (lf 94567328989228) (lf 4630585349) (lf 4630585349)) (node (lf 55528894341157) (lf 1035922479140732972) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933703852101) (lf 9150539929242110165056) (lf 48933703852101) (lf 48933703852101)) (node (lf 1974385) (lf 1130494776941264932) (lf 1974385) (lf 1974385))) (node (node (lf 1187979) (lf 1117019160754192486) (lf 1187979) (lf 1187979)) (node (lf 96768634470540) (lf 900825483422728244) (lf 96768634470540) (lf 96768634470540)) (node (lf 6107619411) (lf 8043744303011894837332) (lf 6107619411) (lf 6107619411)) (node (lf 2007261) (lf 1103500668712976446) (lf 2007261) (lf 2007261))) (node (node (lf 100615985488019) (lf 8486403079600620503068) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015777091763) (lf 864791188308705334) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101272277) (lf 1103473177297993736) (lf 15101272277) (lf 15101272277)) (node (lf 3211559) (lf 828747003763834900) (lf 3211559) (lf 3211559))) (node (node (lf 121506572181645) (lf 1080969471201902632) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362592289) (lf 963880277192015930) (lf 4362592289) (lf 4362592289)) (node (lf 1603336999258325028) (lf 1103500665894404116) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3408225) (lf 855785095679164458) (lf 3408225) (lf 3408225)))) (node (node (node (lf 73735) (lf 918834388870463542) (lf 73735) (lf 73735)) (node (lf 88859811084653856798556166) (lf 1116987273641410604) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 58829979623499) (lf 9371972915721065496640) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007267) (lf 1130496976098770982) (lf 2007267) (lf 2007267))) (node (node (lf 5436088337) (lf 774704901304713244) (lf 5436088337) (lf 5436088337)) (node (lf 12819243183) (lf 1008916274136809524) (lf 12819243183) (lf 12819243183)) (node (lf 119311307530437) (lf 8855473099850629562452) (lf 119311307530437) (lf 119311307530437)) (node (lf 3260675) (lf 5460866824533992112136) (lf 3260675) (lf 3260675))) (node (node (lf 12416360585) (lf 94561892663336) (lf 12416360585) (lf 12416360585)) (node (lf 9076626847213796245654) (lf 864791191127326774) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14698569883) (lf 1130522262853320712) (lf 14698569883) (lf 14698569883)) (node (lf 3522869) (lf 7231844335302459260950) (lf 3522869) (lf 3522869))) (node (node (lf 1319071) (lf 1117004865827602472) (lf 1319071) (lf 1319071)) (node (lf 1614019) (lf 116555346772026) (lf 1614019) (lf 1614019)) (node (lf 8121016421) (lf 1130507970141470742) (lf 8121016421) (lf 8121016421)) (node (lf 3391859) (lf 1071964475802632260) (lf 3391859) (lf 3391859)))) (node (node (node (lf 614411) (lf 7114014727) (lf 614411) (lf 614411)) (node (lf 2751782921) (lf 7896161321232462676012) (lf 2751782921) (lf 2751782921)) (node (lf 42336231399437) (lf 8486457146985404858440) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007253) (lf 138001058709546) (lf 2007253) (lf 2007253))) (node (node (lf 14161191059) (lf 1008892084880834588) (lf 14161191059) (lf 14161191059)) (node (lf 62126769446953) (lf 1080980466318344244) (lf 62126769446953) (lf 62126769446953)) (node (lf 16577667287) (lf 8855446081551400173658) (lf 16577667287) (lf 16577667287)) (node (lf 3326221) (lf 6272559594774731063308) (lf 3326221) (lf 3326221))) (node (node (lf 50031738724379) (lf 123151745187880) (lf 50031738724379) (lf 50031738724379)) (node (lf 532525) (lf 8043744286519220420662) (lf 532525) (lf 532525)) (node (lf 17114603735) (lf 1130500272888872972) (lf 17114603735) (lf 17114603735)) (node (lf 3244363) (lf 8781623039076013375510) (lf 3244363) (lf 3244363))) (node (node (lf 123705863954589) (lf 1026940568519524392) (lf 123705863954589) (lf 123705863954589)) (node (lf 97926681115941660810297348) (lf 1035953265466703930) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8121098281) (lf 1130500273828397082) (lf 8121098281) (lf 8121098281)) (lf 3408255)))) (node (node (node (node (lf 1597573) (lf 119856096297000) (lf 1597573) (lf 1597573)) (node (lf 12013838499) (lf 139646433312808) (lf 12013838499) (lf 12013838499)) (node (lf 8412670172895966150788) (lf 8486403099391829803072) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 110620845065368920025317422) (lf 134702523744288) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7527046280383705464964) (lf 1008922874092453972) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1417261) (lf 109955995090996) (lf 1417261) (lf 1417261)) (node (lf 53331750395977) (lf 1117002666804592712) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577781943) (lf 134703329247300) (lf 16577781943) (lf 16577781943))) (node (node (lf 47832446984211) (lf 1035913683047759900) (lf 47832446984211) (lf 47832446984211)) (node (lf 3959873587) (lf 1080989262411497524) (lf 3959873587) (lf 3959873587)) (node (lf 12691900407449987481672) (lf 9372063014101892137072) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3277083) (lf 792710505600253964) (lf 3277083) (lf 3277083))) (node (node (lf 1946378253) (lf 126450682773544) (lf 1946378253) (lf 1946378253)) (node (lf 140200686117039) (lf 954868679756480570) (lf 140200686117039) (lf 140200686117039)) (node (lf 1859683) (lf 1103475377126588436) (lf 1859683) (lf 1859683)) (node (lf 3490135) (lf 882806693040783396) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4630683653) (lf 9328607284) (lf 4630683653) (lf 4630683653)) (node (lf 125905692565637) (lf 1144008871808237612) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166948361) (lf 8855401031261475225664) (lf 48933166948361) (lf 48933166948361)) (node (lf 7583965233) (lf 1130500274499485732) (lf 7583965233) (lf 7583965233))) (node (node (lf 1433739) (lf 1144046256076603504) (lf 1433739) (lf 1433739)) (node (lf 3288719403) (lf 981890277923356724) (lf 3288719403) (lf 3288719403)) (node (lf 14295916691) (lf 9150548947436481200212) (lf 14295916691) (lf 14295916691)) (node (lf 1720444884563640382) (lf 1103500669115629636) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10134659209) (lf 9150539909450900865052) (lf 10134659209) (lf 10134659209)) (node (lf 105015777091735) (lf 1008906378532044854) (lf 105015777091735) (lf 105015777091735)) (node (lf 136904298930377) (lf 1103478674856214536) (lf 136904298930377) (lf 136904298930377)) (node (lf 3326247) (lf 7010483405318030360596) (lf 3326247) (lf 3326247))) (node (node (lf 990878240020267148) (lf 954873077803057192) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115691389089) (lf 1035937872303685690) (lf 106115691389089) (lf 106115691389089)) (node (lf 1099004218327990436) (lf 1103469879702585366) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3228009) (lf 1071957878195994672) (lf 3228009) (lf 3228009)))) (node (node (node (lf 9740061023700435124228) (lf 100064887128118) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 127005875298467) (lf 864785693569187884) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291179273090748661770) (lf 9371981922920320254016) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023651) (lf 138001058676774) (lf 2023651) (lf 2023651))) (node (node (lf 11879456909) (lf 7895981168451274506268) (lf 11879456909) (lf 11879456909)) (node (lf 16040452267) (lf 1080973869248479284) (lf 16040452267) (lf 16040452267)) (node (lf 119311307415701) (lf 8855419057754612645974) (lf 119311307415701) (lf 119311307415701)) (node (lf 3547567) (lf 6493992579054663139336) (lf 3547567) (lf 3547567))) (node (node (lf 14563942537) (lf 1035922479140667432) (lf 14563942537) (lf 14563942537)) (node (lf 16711622839) (lf 7822320307239519846454) (lf 16711622839) (lf 16711622839)) (node (lf 14832853205) (lf 1103464381473275916) (lf 14832853205) (lf 14832853205)) (node (lf 3244351) (lf 6494019608349008805910) (lf 3244351) (lf 3244351))) (node (node (lf 12819095703) (lf 1035944469373550632) (lf 12819095703) (lf 12819095703)) (node (lf 1663171) (lf 1026938369496236090) (lf 1663171) (lf 1663171)) (node (lf 7584145481) (lf 137998776270870) (lf 7584145481) (lf 7584145481)) (node (lf 3252619) (lf 1071975470918910040) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1663115) (lf 139647305891898) (lf 1663115) (lf 1663115)) (node (lf 3288670217) (lf 8855419034664868462636) (lf 3288670217) (lf 3288670217)) (node (lf 1495239061920055308) (lf 8855401035659521736776) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 8121147479) (lf 138000118448170) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013756563) (lf 1080949679992504348) (lf 12013756563) (lf 12013756563)) (node (lf 91882494649641645491191824) (lf 1026938369496236084) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 2023639) (lf 1144034160576118874) (lf 2023639) (lf 2023639)) (node (lf 3260687) (lf 7231790286609372577804) (lf 3260687) (lf 3260687))) (node (node (lf 85232590831888008332066826) (lf 131948911951912) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 368669) (lf 8412697182392592056374) (lf 368669) (lf 368669)) (node (lf 14698602655) (lf 1103489670241091596) (lf 14698602655) (lf 14698602655)) (node (lf 3490125) (lf 7010483408616565243930) (lf 3490125) (lf 3490125))) (node (node (lf 12953329821) (lf 1117012562409111592) (lf 12953329821) (lf 12953329821)) (node (lf 117111747289283) (lf 1144039658134208570) (lf 117111747289283) (lf 117111747289283)) (node (lf 13282196226605658472488) (lf 1130507970409906202) (lf 13282196226605658472488) (lf 13282196226605658472488)) (lf 85771235426332))))) (node (node (node (node (node (lf 548869) (lf 981870490002604060) (lf 548869) (lf 548869)) (node (lf 12953329809) (lf 1117015860944044072) (lf 12953329809) (lf 12953329809)) (node (lf 125908377215173) (lf 131948912394298) (lf 125908377215173) (lf 125908377215173)) (node (lf 1630361895557480490) (lf 137999044706330) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 81000833945388945089052676) (lf 1008911878976176192) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 58827831861283) (lf 9371972904725949218860) (lf 58827831861283) (lf 58827831861283)) (node (lf 120960038027460) (lf 8412724213885960978504) (lf 120960038027460) (lf 120960038027460)) (node (lf 7986798679) (lf 138001058758704) (lf 7986798679) (lf 7986798679))) (node (node (lf 10182836931262867980292) (lf 7527091322972686172188) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 106114751766673) (lf 1026940568519524404) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526426882133) (lf 9150621011627589025888) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227925) (lf 5682272791614206427148) (lf 3227925) (lf 3227925))) (node (node (lf 120407060603027) (lf 900819985864507432) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356211759) (lf 9371954895824997842998) (lf 35738356211759) (lf 35738356211759)) (node (lf 139653010899102) (lf 1103500665357533196) (lf 139653010899102) (lf 139653010899102)) (node (lf 3293521) (lf 7969903251635556663322) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1597587) (lf 131948911853579) (lf 1597587) (lf 1597587)) (node (lf 12013887651) (lf 864785690750517292) (lf 12013887651) (lf 12013887651)) (node (lf 15503909059) (lf 8412634137495366893632) (lf 15503909059) (lf 15503909059)) (node (lf 140203773452463) (lf 1103492970118201376) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 647185) (lf 119856096428122) (lf 647185) (lf 647185)) (node (lf 3288702989) (lf 123151745237044) (lf 3288702989) (lf 3288702989)) (node (lf 101553901283135817486237712) (lf 9150593979034708475980) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 136905708437688) (lf 16845832272) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 84023517546408279781031942) (lf 7379562406379015110684) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3557072917) (lf 1117019159478976564) (lf 3557072917) (lf 3557072917)) (node (lf 136904298930391) (lf 1130485978969063432) (lf 136904298930391) (lf 136904298930391)) (node (lf 3277089) (lf 5682272796012252938260) (lf 3277089) (lf 3277089))) (node (node (lf 88521223397525) (lf 900825483422728232) (lf 88521223397525) (lf 88521223397525)) (node (lf 1144019871287656622) (lf 1035933474257109050) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15369789635) (lf 1103486372243030036) (lf 15369789635) (lf 15369789635)) (node (lf 3342681) (lf 909828290939273254) (lf 3342681) (lf 3342681)))) (node (node (node (lf 13221568645) (lf 123154631229492) (lf 13221568645) (lf 13221568645)) (node (lf 1026915284114751620) (lf 918828887084318764) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5973286921) (lf 8855419045659984740416) (lf 5973286921) (lf 5973286921)) (node (lf 1974448) (lf 1103489671851704356) (lf 1974448) (lf 1974448))) (node (node (lf 2214731789) (lf 864776894657396764) (lf 2214731789) (lf 2214731789)) (node (lf 4228243499) (lf 1080969471201902644) (lf 4228243499) (lf 4228243499)) (node (lf 14698569875) (lf 8412724220483030745172) (lf 14698569875) (lf 14698569875)) (node (lf 1148555360443678910) (lf 1130522267282505802) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 14563942551) (lf 9150620974244193681436) (lf 14563942551) (lf 14563942551)) (node (lf 105015642841255) (lf 1116992771199549494) (lf 105015642841255) (lf 105015642841255)) (node (lf 1794139) (lf 1130507969201946632) (lf 1794139) (lf 1794139)) (node (lf 3309867) (lf 909808493958610964) (lf 3309867) (lf 3309867))) (node (node (lf 4228128799) (lf 109958276907048) (lf 4228128799) (lf 4228128799)) (node (lf 106115624272032) (lf 981896874993221690) (lf 106115624272032) (lf 106115624272032)) (node (lf 16040911075) (lf 1130494776001740822) (lf 16040911075) (lf 16040911075)) (node (lf 3457387) (lf 8781623053369664536624) (lf 3457387) (lf 3457387)))) (node (node (node (lf 13490004101) (lf 112159514787898) (lf 13490004101) (lf 13490004101)) (node (lf 126456052433063) (lf 8265042159511796252716) (lf 126456052433063) (lf 126456052433063)) (node (lf 112163810721930) (lf 9372026958916594040896) (lf 112163810721930) (lf 112163810721930)) (node (lf 2056371) (lf 137999850012710) (lf 2056371) (lf 2056371))) (node (node (lf 1204243) (lf 819740897712701468) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 1026932871938015284) (lf 1450033) (lf 1450033)) (node (lf 9003002017000365523092) (lf 9150593984532266614870) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3260681) (lf 8781397851398063046664) (lf 3260681) (lf 3260681))) (node (node (lf 972878685320429716) (lf 3892740136) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 3959775259) (lf 9371846809433940754486) (lf 3959775259) (lf 3959775259)) (node (lf 15101304989) (lf 1130491476795719692) (lf 15101304989) (lf 15101304989)) (node (lf 3178821) (lf 8781442895090918227990) (lf 3178821) (lf 3178821))) (node (node (lf 53330676293661) (lf 1008923970718318632) (lf 53330676293661) (lf 53330676293661)) (node (lf 1613893) (lf 1080983764853276730) (lf 1613893) (lf 1613893)) (node (lf 8121098341) (lf 1130491477735243802) (lf 8121098341) (lf 8121098341)) (node (lf 3506553) (lf 1071967769371213898) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 286739) (lf 94567328481320) (lf 286739) (lf 286739)) (node (lf 8265006124671624773776) (lf 1144039658134208552) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 117111747289221) (lf 1144046255204073530) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129856929871) (lf 1103472079396962336) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 112711552868493) (lf 1035937874786959432) (lf 112711552868493) (lf 112711552868493)) (node (lf 90068884532267569981440010) (lf 1144008871808679980) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 120960037978252) (lf 1026930673317609544) (lf 120960037978252) (lf 120960037978252)) (node (lf 16712130791) (lf 134701986218032) (lf 16712130791) (lf 16712130791))) (node (node (lf 117108525670547) (lf 900805692213379100) (lf 117108525670547) (lf 117108525670547)) (node (lf 864788446912544912) (lf 1026943867054456884) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332287332425) (lf 9150666049822886068324) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227927) (lf 828747003226963980) (lf 3227927) (lf 3227927))) (node (node (lf 981870491076804746) (lf 109955995090984) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 69823216705567) (lf 1080963973644107830) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332287299617) (lf 1103466581033435156) (lf 53332287299617) (lf 53332287299617)) (node (lf 3424597) (lf 8781442900588476366880) (lf 3424597) (lf 3424597)))) (node (node (node (lf 872488965) (lf 94567328546860) (lf 872488965) (lf 872488965)) (node (lf 29140078370853) (lf 981879282806980652) (lf 29140078370853) (lf 29140078370853)) (node (lf 15436792008) (lf 8486457142587358347328) (lf 15436792008) (lf 15436792008)) (node (lf 139654084812974) (lf 1103500666699710496) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 647199) (lf 1080989264223535204) (lf 647199) (lf 647199)) (node (lf 97318390243469) (lf 131948912001076) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728595) (lf 8855473095452583051340) (lf 1728595) (lf 1728595)) (node (lf 2089211) (lf 1130511271360757822) (lf 2089211) (lf 2089211))) (node (node (lf 12282224791) (lf 7527172387765978988572) (lf 12282224791) (lf 12282224791)) (node (lf 34638307581975) (lf 1117024657037197364) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711885015) (lf 1130491476527284232) (lf 16711885015) (lf 16711885015)) (node (lf 3260709) (lf 8781325800401094754324) (lf 3260709) (lf 3260709))) (node (node (lf 88521223348365) (lf 1026926274868150312) (lf 88521223348365) (lf 88521223348365)) (node (lf 1144019320927797406) (lf 1144019866924613690) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1035953273856082082) (lf 1130514567077117972) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3473755) (lf 8781532975879558823974) (lf 3473755) (lf 3473755)))) (node (node (node (lf 11074183301) (lf 136348770959412) (lf 11074183301) (lf 11074183301)) (node (lf 56628540153895) (lf 1035922479140782124) (lf 56628540153895) (lf 56628540153895)) (node (lf 119310502109321) (lf 9150593972437638709312) (lf 119310502109321) (lf 119310502109321)) (node (lf 1666396739890462770) (lf 1103500666968145956) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 3288473609) (lf 1035913683047612444) (lf 3288473609) (lf 3288473609)) (node (lf 7449600047) (lf 954873077803057204) (lf 7449600047) (lf 7449600047)) (node (lf 1531272257522516036) (lf 8855464092651374805076) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3219847) (lf 138004682096720) (lf 3219847) (lf 3219847))) (node (node (lf 10805747849) (lf 9150666010240467468316) (lf 10805747849) (lf 10805747849)) (node (lf 7010591510958326464662) (lf 8043645207327418089526) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832853147) (lf 134699301863432) (lf 14832853147) (lf 14832853147)) (node (lf 3244337) (lf 5903651740395191353366) (lf 3244337) (lf 3244337))) (node (node (lf 10805829787) (lf 954875276826345512) (lf 10805829787) (lf 10805829787)) (node (lf 5033730115) (lf 1144026463994478650) (lf 5033730115) (lf 5033730115)) (node (lf 16577781927) (lf 134702523662358) (lf 16577781927) (lf 16577781927)) (node (lf 3309935) (lf 1071961177267748926) (lf 3309935) (lf 3309935)))) (node (node (node (lf 106507) (lf 123154631229498) (lf 106507) (lf 106507)) (node (lf 2751782949) (lf 9150485875051465343020) (lf 2751782949) (lf 2751782949)) (node (lf 1679437) (lf 7896161336625625464904) (lf 1679437) (lf 1679437)) (node (lf 9224480056518695862450) (lf 1103478677137915946) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10134659219) (lf 954848888547082268) (lf 10134659219) (lf 10134659219)) (node (lf 62125695672361) (lf 1008922871206674484) (lf 62125695672361) (lf 62125695672361)) (node (lf 14564384979) (lf 9371972927815693402198) (lf 14564384979) (lf 14564384979)) (node (lf 3195149) (lf 5903624713299868942348) (lf 3195149) (lf 3195149))) (node (node (lf 1269787) (lf 116553870114856) (lf 1269787) (lf 1269787)) (node (lf 483373) (lf 9371864823832450269238) (lf 483373) (lf 483373)) (node (lf 8265136760400524181660) (lf 1130494775330652172) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3342661) (lf 7969849206241004863510) (lf 3342661) (lf 3342661))) (node (node (lf 10625756967207516225552) (lf 1117010363385823272) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 55531042086981) (lf 123152416636986) (lf 55531042086981) (lf 55531042086981)) (node (lf 8120999977) (lf 1130494776270176282) (lf 8120999977) (lf 8120999977)) (lf 3416479)))) (node (node (node (node (lf 1138821) (lf 9328607272) (lf 1138821) (lf 1138821)) (node (lf 2886000675) (lf 1144040757645852712) (lf 2886000675) (lf 2886000675)) (node (lf 7822338331541218279556) (lf 8043681241621995257920) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 69826438324327) (lf 1103475377931894816) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 112711552966797) (lf 1080976070084001868) (lf 112711552966797) (lf 112711552966797)) (node (lf 95669055742090) (lf 1080963973643681844) (lf 95669055742090) (lf 95669055742090)) (node (lf 53331750412365) (lf 8855473093253559795784) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114783959) (lf 1130534360165761072) (lf 17114783959) (lf 17114783959))) (node (node (lf 117108525670533) (lf 981870486714007580) (lf 117108525670533) (lf 117108525670533)) (node (lf 1080969475564863632) (lf 1117015860944044084) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 12691792317210438565960) (lf 9372063008604333998182) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3162395) (lf 7010483400919983849484) (lf 3162395) (lf 3162395))) (node (node (lf 18143888236557) (lf 119852807700520) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691372719) (lf 9372062982216054931510) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101304993) (lf 1103472078591655956) (lf 15101304993) (lf 15101304993)) (node (lf 3359063) (lf 6494001601647080685604) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1409392645) (lf 1080958477897957420) (lf 1409392645) (lf 1409392645)) (node (lf 88253503491431971867082756) (lf 94565113954348) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436416069) (lf 8043744292016778559552) (lf 5436416069) (lf 5436416069)) (node (lf 7584211025) (lf 1103475378200330276) (lf 7584211025) (lf 7584211025))) (node (node (lf 1302673) (lf 131950724382826) (lf 1302673) (lf 1302673)) (node (lf 95119165653132) (lf 918839882200645684) (lf 95119165653132) (lf 95119165653132)) (node (lf 14430150867) (lf 8265105231896812109908) (lf 14430150867) (lf 14430150867)) (node (lf 16779215068) (lf 1130522266477199422) (lf 16779215068) (lf 16779215068))) (node (node (lf 118209782145171) (lf 9150485866255372320796) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107957927) (lf 900819985864540214) (lf 101717107957927) (lf 101717107957927)) (node (lf 136903762026697) (lf 1130494775062216712) (lf 136903762026697) (lf 136903762026697)) (node (lf 3227943) (lf 7010456383720266088468) (lf 3227943) (lf 3227943))) (node (node (lf 720662262378037388) (lf 1116998268757737512) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 35738356162593) (lf 981894675969933370) (lf 35738356162593) (lf 35738356162593)) (node (lf 125909316706469) (lf 1130534358286712852) (lf 125909316706469) (lf 125909316706469)) (node (lf 3490145) (lf 972878685991010346) (lf 3490145) (lf 3490145)))) (node (node (node (lf 188423) (lf 954863185889493046) (lf 188423) (lf 188423)) (node (lf 88859811120682653817520134) (lf 1144008871808286764) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 58829979639883) (lf 1035933474525855808) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007251) (lf 1103478676869480486) (lf 2007251) (lf 2007251))) (node (node (lf 5436219409) (lf 774704901707366428) (lf 5436219409) (lf 5436219409)) (node (lf 16040468655) (lf 1026930672914726964) (lf 16040468655) (lf 16040468655)) (node (lf 121510330785989) (lf 9150621005030519259220) (lf 121510330785989) (lf 121510330785989)) (node (lf 3285391) (lf 630578719991365640) (lf 3285391) (lf 3285391))) (node (node (lf 14563844233) (lf 900814488306286632) (lf 14563844233) (lf 14563844233)) (node (lf 9076653869361651826838) (lf 8855301946572114755638) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14698504347) (lf 1130534357481406472) (lf 14698504347) (lf 14698504347)) (node (lf 3359031) (lf 7969714098252183502870) (lf 3359031) (lf 3359031))) (node (node (lf 10671579287) (lf 963886874261880872) (lf 10671579287) (lf 10671579287)) (node (lf 13624713411) (lf 1080980466318344250) (lf 13624713411) (lf 13624713411)) (node (lf 6913040457) (lf 1103489670912180246) (lf 6913040457) (lf 6913040457)) (node (lf 3424627) (lf 111063023091786) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1155211) (lf 9329000506) (lf 1155211) (lf 1155211)) (node (lf 26940786647049) (lf 8265096202707324796972) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535388872717) (lf 8855392028460266979400) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023543) (lf 1130507971483648042) (lf 2023543) (lf 2023543))) (node (node (lf 10403111059) (lf 1026906483658752028) (lf 10403111059) (lf 10403111059)) (node (lf 62125695639569) (lf 1117009263874179124) (lf 62125695639569) (lf 62125695639569)) (node (lf 14564384919) (lf 8486529214475047567450) (lf 14564384919) (lf 14564384919)) (node (lf 3162383) (lf 6493920523659648335884) (lf 3162383) (lf 3162383))) (node (node (lf 50031738740763) (lf 125351036878888) (lf 50031738740763) (lf 50031738740763)) (node (lf 532509) (lf 8855401025763917086774) (lf 532509) (lf 532509)) (node (lf 15101255839) (lf 134702523580428) (lf 15101255839) (lf 15101255839)) (node (lf 3375437) (lf 6125039693076896153626) (lf 3375437) (lf 3375437))) (node (node (lf 12953329823) (lf 1035947767908483112) (lf 12953329823) (lf 12953329823)) (node (lf 97926681115943860034904068) (lf 125351439925306) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 7583899689) (lf 134702523695130) (lf 7583899689) (lf 7583899689)) (lf 3441023)))) (node (node (node (node (lf 1204363) (lf 125353654517800) (lf 1204363) (lf 1204363)) (node (lf 15235063971) (lf 1117024657037197352) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172896167501956) (lf 900825485704495168) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 110621361578709332299202606) (lf 138001058627616) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 7527046286980976582794) (lf 1117009265149542484) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26941055131685) (lf 112155286782004) (lf 26941055131685) (lf 26941055131685)) (node (lf 62127843418185) (lf 9150666034429723279432) (lf 62127843418185) (lf 62127843418185)) (node (lf 16577650871) (lf 138001864130628) (lf 16577650871) (lf 16577650871))) (node (node (lf 10256632915856606773254) (lf 85769020981276) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3691405347) (lf 1117018059967332404) (lf 3691405347) (lf 3691405347)) (node (lf 123709622509781) (lf 1103458883646619656) (lf 123709622509781) (lf 123709622509781)) (node (lf 3293467) (lf 855785093665898508) (lf 3293467) (lf 3293467))) (node (node (lf 18143888187405) (lf 7114014760) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200686117023) (lf 963875879145439290) (lf 140200686117023) (lf 140200686117023)) (node (lf 6913040483) (lf 1130496974890811412) (lf 6913040483) (lf 6913040483)) (node (lf 3178841) (lf 828755801064947750) (lf 3178841) (lf 3178841)))) (node (node (node (lf 4630814725) (lf 105562444922932) (lf 4630814725) (lf 4630814725)) (node (lf 94569074278532) (lf 7084369473998944649260) (lf 94569074278532) (lf 94569074278532)) (node (lf 4899512329) (lf 8265123235300205346880) (lf 4899512329) (lf 4899512329)) (node (lf 1974510) (lf 134702523777060) (lf 1974510) (lf 1974510))) (node (node (lf 1433759) (lf 1144050654123114616) (lf 1433759) (lf 1433759)) (node (lf 3288719399) (lf 1008911876090232884) (lf 3288719399) (lf 3288719399)) (node (lf 14698602707) (lf 8412697198885266473044) (lf 14698602707) (lf 14698602707)) (node (lf 210015244697662) (lf 1130534361507938372) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 12416376981) (lf 8412724189696705167388) (lf 12416376981) (lf 12416376981)) (node (lf 135802505339063) (lf 1026920777309962294) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101272265) (lf 1130500272620437512) (lf 15101272265) (lf 15101272265)) (node (lf 3162411) (lf 8781370836397368541204) (lf 3162411) (lf 3162411))) (node (node (lf 990879889489035404) (lf 981894675969933352) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 106115691323553) (lf 109958276907066) (lf 106115691323553) (lf 106115691323553)) (node (lf 134155788124324) (lf 1130491477466808342) (lf 134155788124324) (lf 134155788124324)) (node (lf 3309929) (lf 8781505959779352690736) (lf 3309929) (lf 3309929)))) (node (node (node (lf 9740205138888510980100) (lf 1080963975456096310) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 127005875364007) (lf 9150449846254446313516) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291233317385855918090) (lf 1080969471202246720) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2023635) (lf 1130507971215212582) (lf 2023635) (lf 2023635))) (node (node (lf 10805715081) (lf 8043555121041219354652) (lf 10805715081) (lf 10805715081)) (node (lf 12819226791) (lf 1117002666804314164) (lf 12819226791) (lf 12819226791)) (node (lf 121510330671253) (lf 9150566962934502342742) (lf 121510330671253) (lf 121510330671253)) (node (lf 3383707) (lf 828752500516749320) (lf 3383707) (lf 3383707))) (node (node (lf 14564139169) (lf 94565113888808) (lf 14564139169) (lf 14564139169)) (node (lf 16711688377) (lf 8265042165009354391606) (lf 16711688377) (lf 16711688377)) (node (lf 14832853197) (lf 1130485979237498892) (lf 14832853197) (lf 14832853197)) (node (lf 3277119) (lf 7231916392896497319958) (lf 3277119) (lf 3277119))) (node (node (lf 1302679) (lf 1080980466318344232) (lf 1302679) (lf 1302679)) (node (lf 1728707) (lf 117654858416186) (lf 1728707) (lf 1728707)) (node (lf 7584145449) (lf 1103500666028621846) (lf 7584145449) (lf 7584145449)) (node (lf 3375481) (lf 8781623061066245931070) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1155085) (lf 900825483422728199) (lf 1155085) (lf 1155085)) (node (lf 1400875) (lf 9150566939844758159404) (lf 1400875) (lf 1400875)) (node (lf 121509793849541) (lf 9150548940839411433544) (lf 121509793849541) (lf 121509793849541)) (node (lf 8121147447) (lf 1103500667370799146) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161240211) (lf 1116978477548339228) (lf 14161240211) (lf 14161240211)) (node (lf 91882494649641645491159056) (lf 117654858416180) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1761431) (lf 9372026973210245202010) (lf 1761431) (lf 1761431)) (node (lf 3293455) (lf 7453151215494289850380) (lf 3293455) (lf 3293455))) (node (node (lf 85232590957989897477251082) (lf 136347495333928) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1564735) (lf 8486484158687564480566) (lf 1564735) (lf 1564735)) (node (lf 17114554527) (lf 1103492968776024076) (lf 17114554527) (lf 17114554527)) (node (lf 3178833) (lf 8781370839695903424538) (lf 3178833) (lf 3178833))) (node (node (lf 15100813469) (lf 1144034160575987752) (lf 15100813469) (lf 15100813469)) (node (lf 125907840311491) (lf 126450951569466) (lf 125907840311491) (lf 125907840311491)) (node (lf 13282196226605524254760) (lf 1103489671180615706) (lf 13282196226605524254760) (lf 13282196226605524254760)) (lf 774704907143184412))))))
set_option maxRecDepth 524288 in
private def p36085 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1abc847909301563a5c1dd83ab213302dc18750938d5e074c1de83aa8157092474180ab053e394c1518d89009601dc15e908f0d6238c484390991aae426c0c98099016e40ac0c6832b067a0cec7068de31cda03b410b9092a137078415e80730d5e0ebc1d5833b076212647365099809601dc35980d9047e026401281550372425e0ec906aa11f02ac1248e8300e61acc35780b9017a02fc15d82df05aa39b474b829f0546394c6c4804b0132064c84783a707620ef471884991aae08fc0aa802520d606e224cc27101a6421c02c81e90e421c9439386cb0da61b5c37b86e50ea202cc03282ff09323b3a847c0b9017a092474180ab05aa3a5c14f8e5305463624025809905be39b410b82bb017e0cac19e908f1bc5425602c82530e661b2c37080cf210e424c001805ca11f012c11f802520d638340e480ed211e424c0aa8d56a1270164138811f04a6424638887cd0e71423e70680ed039201643598db70372056c6ab803104e2033c845c11f00ba41b6385904d8fd61b82407c72307531fb438240aba09a3ab41dd8e9703c202ac1d486af0482394c1358e6d101e0cec1d7504d83c21abc1d5880f81560ea416f82d51cda3a5c13582411ca5202e1de8eac8d830eec756424980f60922142c285050f039c076906c850b015c35783a707560cac15d82df024e39b4389821704a6090e36c873a81570784121895f12aa203c1248e83050a0a1c1d4904d0b42202c40686b112b21abc4b280ab0cce196c1bf908b074e0eac19582df05aa39b41aa8e9704a61cdc36986fb0d8202cc06980cf1c6242360ad8d568d83115c36086030f871fd43f787c2a1173ab41d8895f12aa203c1248e83050a202c40680ab07763a5c831d07b1d9d090e4aa880f0d62256435981dd210638340ba8243118206ec0dc9063211604fc1e5508b83ba0b5406e80c0a1131cec05986d90dfd418e3579063074d420e358908284930b6c14b40aba10e38c40558e0d0392378c121c1071d590906120801b0491041e357833d077a0e9a055d0871c62070405480a3075241343588079031a06440d381930352006401280e71b6e362401b80850dde1bc436786d30e9a1c1c05582431ca608cc08340aba10e38c40e080ad01461abc05583ab07620efc17c8e96a10f070435881c3038a38346f1908580f2420a0b8c21704a502ae0e080ad01561ac435780bd05be0b5416d8e6d1d2e3a0c10b858b0b0e13ac0b883a70656094c39c86d70e224214706819101ce03dc0918de2a10b072446fd0631bc505c60e080ad0152028c35883b1210a0be4706874b03861b2c718873f040a0a240bb817111bd4216358818d0322081407b8e31038a378a841c0f70321420617c907f81661d2c83ec7eb0ded41ee35880d705f21d2c36586f701661244235507981aa3b3a83bc193032a065c6db8d8912c3012404c446b99563b221d4c3a90cc6196c23582df05aa39b474b827312c619042e889610bb62572235c46b20eb1abc833c1e1075d40ae3578a8d816e02e41d74a7f85be29f610c826087530ea4235c46b0cb6194c1ae86a694e70b7c538c21904c529b605c80e110730f2c1d5446ba0ce198c32985b9107229cc536863f08d529b632986630b721124815446b8d6229b441b8a8b14fa10141fd846b14e129ce2f985f90c7e258241cc6630ca616e432d883914de258c2f28a8920ca174241cc8390d6229fc546840507f629ca839c3d5085541c600e906f805208fa836d06b1c1929ce539846b88d611547645067a0c6419a835c6b120d301e40c85067a0ca1ac435786670cc6196c32983550b7616e42e8805303c232ac1ea85871d9210ac7fd8ecf0c7e10141de83ab017202f416a809d1d2e362431e847314e1419619d8eaca0c70cf475643a98d5e0e9c1af8eac874f0ea405f83a6a0c31abc82fc2e30c65417631086c6a0b71a7c1ad813306420d4a201c675080615a427046dd8dba1d6a82cc223044a19ba817c56d205d14de33885370d49415e26886db8f261a8c36d87e68dbf1b7c3f8505582660d52829c08d091d414633c86be8dbf1b7c3ef86a2a09f1a1c276504d949a0db4519504b8cf21a8a824d0130055411e2c8878d0fde1ed2822c1fb022606e2821c675096e14942b5811309c5410625984d0a07f157c35b503d8d2240ee29790368faf1f5c327478f8fca1e3a3d4c7f30f5140e6071830ea06f19c4352479789da1e2c3f98796a06b0f24819c30d060a0302818c22905ba0a52817c201011a06ea149c2db052540b633985b8a05717cc2fa8956a0531414813c4b1099d409600c8027082d408e27f902189f20402658c3dd08c932be2789008995701f41ee846c995332a465585d30bce32c2655ccb30baa32ba654ccad1956176c654501f9802178c4d0501d85f6406e39987eb0e9540660ef84ff0b09405e35786b6a02b1f343885013843a087c337501180fa11b2807c63f0c8e403616b80c0a0171594245500983aa1612355c68f0d55401e24884a8a00b159424746ad8a7a1ab2801c6710d594006338868d0d513ffe3578c0a9ffb0384035463185ae18c2232c07d08c93fee359859a9ff315b435b4ff78aca1ada7f7c5cd1fdd3fd635e87df19cb1fcc3f84cc981fe062a65dccbb1992141c6724cbb8a16144465d4ff38cfe1a8a7f8c4bb097a00aa7f7c22105b209a27f6c4b50a91) (ReplayFast.packedGroup 6 0x1abc10b90f502e20a1c2e0832b20ca0e9c50e83b10c260bfa89cc07b05b60a5c14d829d04220a1a89bc7dd0e6d44d606780c91a4144ce06791170c023532891c26b04e234ca88ec2a5054638e2889c72521df1f7437250a18d6232ac6a64a8b80b209c4889406d811e0b0c10686af2252448c0368a8b03ba20e419e81071bde0e9c70a83b10386052409f8d371b3601540ca90a0951708340369123011e1ac46e3911d038207140e48e151bde424c03c906b217a0b6c01390ad1ade190c7338e5508da0a8c31d8e630c022a2a036c06d00e201cc6f78e5503b243ba891c0d32246385288ec20d1b8e447402b808f22520b0c35780b30dee1bec36586d30e421c3c8998e15077a0e9c195811ea267447402b86b10d5e047c090832b09d60e9c1d881ef226316342c1512f8c02398a896c19303d144ae6558e62a253124c733512783fe161a892c0570166435c0935123819e44860ad8d36a23b039c076911ca23f035c059511da12e37ba88dc6b11955446606980cf1a5d315e3578c5721b6184c6314d118cc6196c32085d11a21445e12480d3019e38640ad8d3a8d9f09240ec906b01e2367c84e819300b20b0c35783bd217a0e9c6b8832b006e021437686ef0d961b3c399874d04b20bec3058613151d44560e281c91bcd344631c85c51a2135ae14f8d6a971f1abc5c88b8f0c262e2a889c03100b9444635786670cb6074c8498355075d443e3f686eea21b41fc17d510b865605c267ec6130c1633f2884c04b0131441e0398059042e43d41458735220b1fb43a050d5a1aa1cda881c05921e944067318d4d21ea033c80e50ff8dee1fac37650fd80ee010404c4c058d5e30143068bfea1f71acc0208043037943e637d80b2a1ef084414d50f5842e0952879c6b10d5e439a878c07100e637d473890efa0d60b6c876c025053543ae16d829aa1c71abc19590e3074d43a685e8e1aa107070c0e28df521063732873c4ff0b15438e1de8e86a1c31ac424a8d7999563a3241cc0792105083641c90ad0492438473a90e105be1abc10683cb215d0836871808f1072438485682df0d5e074c1d5820d1af1439650c82811341434602e8003023d1d4e3a980b2906b43442498d50841b0a8c41a80c10d621abc1068586906b01f441a86011d45438e74390e185be1abc19d9066a1bf435c0594285850a02ca86ec7dd0e1d436e3578c6718be185c62c50d98d5e26cc4dc860d1369435e38790d58fba1bea142c2850df9434e03b80c0a1a30b0c8658d51016618ec3a9c6ff05fa1b6636c8752a19f18046ec50cd80e201cc6f950cb81ae033c6a8483985be01dc35781e1075e0cec41c80c0a19337d40e48dcca18f37cc0e48dcaa18b01dc0d78960a1871fac38550bb80ae00cc06690b380ba41f6059907d0dc1425631d8ea6a10f0b7c19d8260a0f31f3438e48398d5e02dc06d8838a0cb1abc14089a50c2e2672831c6af12be259430b895c91bf088414d46c186760e9a055c32b076242da047c6c100ee023c0558e9705aa1262405d0791c611b5e39c82858dae1c4408f40ab850a02ac17382b305b61b0403b808f093307840604287857e016435780b321021bec1d886d3074e1cdc1958252850b078436080ab055e3a5c1568e83057a01cc14e86af050e064c84e8e0d09320a1416f83af07560d2c1d88de300ae0724831428589320a1c0c9909d1c1a1b0405582ad1d061ac43578ead101638c41de81071bc6072484a828490171b0405582af1d2e202c6ab82ad1d0639b402c8499057a01cc14e86af210e237c1d383b120c54136826873290170a1c0c9909d1016383224cc2870326427470686c101560abc74b84991cda09c46ab880b9d5a056c0aa8e31032a36da24cc2df0432419413042878d8202ac1578e972166355c405828704e2419473642878d82126471890bd1c1a202c19590b31aae015405582af1d2e0ab474182bd21761b2c385873302e239b41a58de3050e43060e4811ea177202c36080ab055e3a5c8598d57019e015424c8e31055a3a0c15e829d0d5e199c32d86e10e96017485d82f900620ec46db83ab02a242fe16f8354a17b06a484e480b893238c4357880b074d42ee02a813b00ba00c46db50b3893238c40ad8eac89331b0405582af1d2e1ac4357908701a642cc16f8e6d00b212641958ead067a378c143811f0e161b2c39081eb0b1a161a24cd0b305be39b424c8d5700b21b0405582af1d2e034c84381e30d621abc1d3908f076205240f48de30e420a1c365870b2173048484ac4eb0b15126636080ab055a3a0c85982df1cda0abc74b82bd00e61abc46f83a70762126246fc6c101560abc74b8271055a3a0c10b82bd0656425446f50b785f2406c12950b58fd61cca859c1e30d8202ac15786af075e0eac1ad83caa1631fb438c46c1815642b416a86af0d8242be0f083aa8d8302ac36090ad856a0ae403d82db20f5023e05586af016a02dc05c83ab060e023c15a90ab857241ee10d829a811f02ac05b86af01720eac1838e97076240ac05a829d0d62023c06d80d908d23b3c71883cb1aae3b24843833b00aa01d473682bf04e241ea854c7ed0df1429e0e986af05aa0efc1d540ab81563ab2852c6cb21471c840f54a6d8d5e29b2850c1e90166427e83e8720a13b1ac484dc079031941de83b819700ee3622847c6af074e0ebc16a83ca8157)) (q (ReplayFast.packedGroup 6 0x6e23c6c22105b20a6a3adcdef04e237d23abc2d304c10cce00c8041037e063a083c3330eb60ccc08386af071a45ea2a5c14f02aa0f1a199c107172245a41bf854b066636ec3ab813f02760f1a3abc54b066636ec0838b9122d21acc32986b10cb61abc3328d910eae2fbc2c184f309c6382c7038bd50b1e14446f38c09028a1aa23abc6b30ca619943ab8bd50a6a138a3abc6b3041606e448f810515590cce43b86b11a222a545a18fff0d0a1acc32986650666138c3ab8bdf18111d5e35886af0a4614cc2c143339072152c0838b9122d20dfc8b686b317aa0ccc8b88aad03fa0d7c1e481bf18121d5c28085110b362fba3abcde102c2349c1368dc3055e0de4528433397aa2ab42a58b431ffe1a140838b9122d20c6c19991710eae0d7c3f98c090fbe420c351454b96863ffc34288770d622f940838b9122d20dfc3c68bff06be30245fb90f117be2f5425990830a961a8a5efc6b117ca1acc329866509c6410c2808bdf0d4612d42a5c7e10f56152a878c8770d6234460ed818c97ef041c5c8916906fe1e3443b8b4317fe34441e48aad065e45b435986530cca37bc6c881b905a6093448f82611bd63654082801b046603745ea8bf7013610342734d1186be302443b86b30ca61ac433281f703fa082c0af818d17de138c6888e0a97ff1ac46fc9183078d1e360838877172245a41bf86b10f1a30241af8df922a20f1a3c6c10716863ffc3428b9122d21e348418bff17a9420e28086b30a222fbc105859a8f1b040c3588be50d461f843f7878d17fe41045ea4bff82262ab41bd891e849b0b4c53e4107a2da09340838dfd0d6221dc54a81db031a1acc329866517fe3adc2718bd521062fbc847c1ff0b35420e329865b0a221a946044bff8d62076c35785870a8214fc60485f9177d2a56078895f83b641aa083c24d155a21dc8b686af074e041c54a81d9075e0b7c16a8bff12be3974743826b1c812ffe357824d16862ab41d3916d10ee041c54a81d9075e0b5417182df0cc6196c036824f0ba22ffa54ac6b10d66194c35786651bf236441de81b9123e04145ea84e30a6a14942c14107a27e37e454a8df5210637ac117826b020e37bc15982df11bd420e89f8a951bea29fc6f7827102aa34aa688c51117a92a5635783bb074d1fc63f887de849b09343adc36d152909361b5917f0eb6093474d895f92be37e40e990a7212e42f40128019215a08fa4afd08f03b237e2126c75b22fa0dac8b686af230a0ef481583bb230e0ebc05e82bb05b60b7c171806d011e09344af8839212e009400c80e7047e0a748418d111c35420e03680590d621abc1398dcd21e2420c738828b0e8646263ee870f217144ee2cd858692bf023c3598de71bea37cc06982711a56257c022913b02aa0a7415181b90132358a8c3c1e1230b1d6c6fe91851d120f048c0c1db00f21ac40c8818d0d66009400c80f1230208fa8c2c0790d620b9c1e49183839e07f40c65181855e06fa036c06d1cb11d6e1b5875b22ff0db456247ab8fde1eaa3add17d0d0a0c748b6875b066209cc1378e411c8a0eec71e475b8d0a1d6c3b287fb0d7d45f6357917b86da2cb28bcd0dd0e851f8e3f287e2a2ef1bfc05951759bfa20e46ea5173a14e42b28b8cdd1107237e28b7c7ef0f1945b64cf836d12f5458614d8e7697230ec45c891611ffd45ae31d8c06951f1abc5288a8f070a29728b4cb911751459e6f78dfd0cce196c6dd8359065e2e445a15165877637e25c8c6af17220e041c68c6297231abc5c8838516a9458e31785d0a2c30e245a1515f840a0f228aec6830d7d456e88d8eb0a2b33ac424a8eb8a2ab01e48aa515783b20eba8aac299052e009405f906aa2a7084414c5151839e453e07881909073075c41c514980f21ac48a4514d80f21ac401780311af636a48a4c0f1035a063a862c0db21891fc63f987f120a11c1638287ed0dc5445e8a49116a29737cc3008e02a2930b9c8a4820d020e09cc72e4a6d816e037c536514985c60b9c8a3c6af228b191c3175143857a0afc72a514184ee38d289fc0f1212d445e4aa836d12a5041e1738107222e01b289ec36d11ad258605b80bb12c136566ca913d1ab606546b1513d833e065c6c84d959b2a379c0cd8d66901b1abc4064107820e445e17186af03c22032849c2e3057e016435786330c5e170431a901d21e920361d7835b0755041e083815b101a041c4af81c10d6220e4125808f04921b3c3008cab20c738a40e28dd892bf056c0a490c6849729441b68a36820f041c139895e820f20340e0808f057e092c02c82490d621abc08386cf0c02424c863906b004a006411f912320c5431e88a8dbb038636fa849c80d038243ca367c1c11c32070c0e28df31072372a083c80d0152028c0478249020e424c05e9117218e34ec13886cea22f0afc12580590d621abc300911704e2418e83189650b8244ce3068cab2201445e0e086b11a4e35340e4846d1a56009c835480d84e62032832c11f01da03a46c8480da0ca023c15f80590d62257c406860d0c3632ac8869133222e034c0ad86011c5144ee15f805900e644ec306861521530a2c05990a90e8144ee03982bf00b21d4c17e861b0e960a2c88ec7eb0e7d41963578a5706da28f26b5d11d1ad635c2369c4950926446c76146cb8d6232ac73d428780b20b0c05986fb0da61cdc37b86cb0e96) (q (ReplayFast.packedGroup 6 0x154174805d005a00bc6b78bdf01323964156914285d3076c6f780710762033405b80bf05d239645ef830f1ade0a748dec02f2381434635886670cb607841ac8e5f234a2e4422b912a97df03340ed81c1237e2fbc6fa90d11bd645c46f982c5237309d484550d1819a076c0e080bf00aa1abc13682132116434416687b31c1a1cec8e24bef838246fc5f780cd00aa01c488a870b0e221fac3e686e10dfa1ce48dc8d75237a00bc136805ca37f033413882bf211546e602a81c1222a1c443e687390e161fac37080cd017e1abc8dc8275211601741668005006646fc8e2c2572387170431951c1832e02128dfce8322e2394a8dcc0550382445438887cd0e8a1ce437e8071019a02dc05f86af042e0b14059825b0b820c3c319829d05160a2430c836903c23ae25f7c1c100aa2fbc88a870b0e221fac3e686e10e7209d48dc51bd838202fc3578e3d042e0b14059825b21c217043198e9687070ec40f181db0d6606ec1c18bef00e21acc0f181db037601540e08bef222a1c2c3f586e10e221f3439c91b904da09c438787dd0e3603b40c980bf02f646ec71e827f03c245f28ddc0bf2316237c71c81e1233239128dcc0cd038202fc02a86af2116017415f82c5059a00140198e3d04ae462c2e086331d052fbe06681db038202fc5f7908b057e0b146fa918b1be52fbe0ed80bf04e209b45f7513183d613ac8984bef97de37d21c1c1db0326033408d81c100aa1ac46f7807101da4454388870f0f9a1f7437e871b02f605f489580710382199c32d81e106b2397c5c8838308ae02ca8dbc2c7057a3a228dac5cd0c6546ce01780311ade45246cd51b1859e3a0a8d7c0cd01a238b28d6c3b705fd46ae8bd91a71c7146a671c827b2175469e05f8a7ca1ef02fc05d817104a643dc70c508b80aa43443d9873b04a6003c002908aa1a30154374871321a1435686a8258a34b1ac43578b83070a2cea8d1ccab1c5146863e6875ea33f38648b88e10a13f02cc84f81eea33b3a241978dcca3371abc16a9156a33303b40e4807306d20cbc0bd9115232f437438d519597222ea283dc7b30e8d38f671e8e7100f641ea8c9c2d70c65463e8c78e0ca2e3086c8b8519188da392a8c7c3691d051dae3ee876aa31b086c15a518b80ee0aac14b518786da243a87fd0ff0165461602582ad043608fa8c1c6f9016545fe16b863ea2fb39c41b48e888d831abc360517b80f61e328b8c07b05520a628b6d11303d1421e10c908697f30db45fc51678cc6196c3579162a2a30154062808500be44ee87786f0a22b03b408f510986d20a22835c6af03b23ffe16a83aa9c17092c1ac480d8966133a150c07305110636083873f031a0a8402d8e0b06b6203260fc36b183d2036406837306d62ab2547cb2906da301a406d17f17510a8641c80790cce196c0e790bd22e60d643c682b501c6092e16980c0831b092c39f810722da016c8848fff1c160d6c0c6833b03b2203471a82d504e238f20c6d1551c7220e4333865b06b23914547818d054238f20c6c0790d661ac4169830f016e03740c6906b01e206fa7ffc73f1072092c884915500f245b408386b10cce196c0e7818d217a39040fe81fb222a0d647228a8f1ad63ffc71e5115a14e0cec71e82711c69442639f8107221208fc41c86670cb6009410c909706b1442603c86b30d620064027804b031e06440e781be9fff0b4c187424b8e7e041c02d824b1ffe382c1ad9065a0ca2ab2125d16d049608bc878c36f1559092e39f8079045a073c85e906b004a092c15c82b721070b4414d506586d62b127ffc1070e7e016c705835b06da0dcc5d44e0b9072199c32d8163227e0d4a688c055019a07140f4811f17ef4374392475b8f9a1d1239fc75b1b221cfc5fb8d2a8e7f45b439f827d1be92fde0aa8df88e7f1d6c6c881070d661ac4333865b0d5e1cfc0aa8157029e04f41a98bf7073244ea618c6b30d621abc5ffc59b0b051cfe695873f0eb636440ac8df88e7f382c223873e97ef1abc16a90ae97df37ac46fc0dd055e0c3a39fc0550eb63644083832b22da09ec13a8df91bd637bc027821906820cec11f8dbb1bfa054414e82af055244546f38d631be64334066802f058e017c37087eb0e161cfc08f800f05151d6e083832b22da040c6fc835b11be05140ad815f1b7634ac705805700621d6c6fe9167039a419438587eb0dc209f46fa80e305a60c3c223805f018a358c157827b1bd51d6e19d90a70eb5237e6fc81071bce237c0e390c7067a37f246fcbef1bea1acc08181b91bf2041c1ad8bf71b2a2f7c6f580dd00ee0cac6188dfd1a220d041698dbb11be0c3c02b90651be6433414e8711058e08543e68bfe9a23041c6fc835b22da37bc8b3826d029234aa618cbef1bea1acc08181b91bf2041c1ad8bf71b2a2f7c6f580dd06560cec19e82d51bde36ec18780590426419414e82ab0e2237cc86687cd058a2ffe3a2828a97ef24ac1b5891e97df1acc08181b917de23ec1b6891e97df379c3598103020e37e41ad916d0ca619945fb84e317de0edc6fe833b04e637ba5f7cbef15892fde0818d951bce034c0838df906ba0d6c195916d029a05846dd90c71a56015c832803104ee09c43858deb1bde1fac025833b04321b843a58dfd047e017c16083b7053a0bf42f98c6097df04146184bdf80ee0374157910897ab429c6fa4a9583fa) (ReplayFast.packedGroup 6 0x2fc317820d03c60f2462f82f122f643dc0ed90d90726383474191bb056608640f3917b03b6463c70681c1017e01541308ead06560d041c88de31c6a1d721c9c1db03ce45ec86681c1017e02ec02a86b10c2a420413b839304c246ac8b48029043218048c8439383b6079c8bd90cd0382015430a80b30dfa1f343af86f70fd61c84358832b07260e44306873f188a05d40f450d983b6079c8bd90cd038201546fe8eb90c2a02cc8cf90808c2b1abc307861518c50bc635780bf0c5e0bc417790e521b23ae2872c2ef05e2263417782f10d5e02fc31781db03ce45ec86c918e98bf078c0f386af017e191c317820d079245ec0ed86b122b643946338c471756317c1408df31cee05e40ba838d03be34446e550e5a2f60edc17590e51ced456e0f3917b0d5e02fc323862f041a43dc0f183c903b6070402a915b219a1abc3a98c671756317c30d918f1d71456e1db8eb9234e12548ad51a7876e076c6fe81e722f643340e08055221a02cc8cfc2770df639148cf87dd234e3754387832b222947160ef8dd4a37b1bdc05951bb876e0da4521519f9c8a3a6c1a091a6a1ef46dc1608e76a11343346f982171891315e62b82cd059e397a62bce6d05963ae2624d08904a9079e0f381df1b8e09d40f381df1b8e07846ea81d51b7e199c32d835918922e445a7919f03b636ec03882cb019a070402a8c570e761ecc37f80b308ae446c6ec4c5785961abc129838107122692624c1e703be371c8cf81db1b7601c40f08dd5059607546df80cd0cce196c1ac81c1017e015435886af21ee09542e08c570c6637346f18cab1bb2125405986f70df21fac3f686ed0e8231246e583690c020a3a62bd19f03b636ec0388dbf019a37540e0805505ce0f248b491c71bc6186462b519f817e02ec10882170536372a87bc1df03ce07546df80cd03b636ec0388dc703c2375416581c100aa1cec3d986ff01661ac46ee8cab09223762624c1db03be36ec03881d51b7e033405f80bb052e462c14e91bd1abd079e0e080bf00aa079c62491bb238a0b2c19782752396474406281d5233e43dc6b3873723161f7470c875d071547460e08bef865e2fba8e7c6b1092a468a8cfd1cb06fe07541e4919ea39b0a7414b501b817e1abc319862f0b8218d480d8258a397076c6cd51c98c0239da62bc2cd00aa033c05986f70df61fac3ee874b0e6e0bfc12a86350c16170462b51c7857e02fc35786330c5e170431a82552037406c17f51c583ce46fa8ddc1e7237646fe0ea81e11c451f563f787d50c9d46ee1d88c4903ce076c8cf8d9aa34b1abc4c58983870a260a8cfc071065e0b2c0e080b7017e01540ea91150e221f3439c874521ee09c41368e1b233e0c3c10b8369053a0a2271ac7dd0e1e44526cdc1d51bcd31260f381d51c292d3e35886af234a0e041c48bea8f0b1ac43578b4f18920e345d041e783c2079a174c05504da00cc02e41e783ce03340ed81c100aa0ba43c291bf1b3637f474480ed222a34443858193032e1fac5f98d7b0dc2017c5ef80331c89366e0e082e90f0a03345f7c2cb23711e1617481db03ce03340e080bf00aa37bc72f80ed222a1e14688870f1ade064c0ca87dd1b361d744b08bef1caa0b1c1c5c36907210ba60ed81e705d237bc72f819907152fbe14e805523160ab472c8e35058209dc01982f900ba1d46877874e87171e146b781db1bde079c06681c1017e02ec02a81e907061c9c1c583690f9a39543a8829b052e462c10d829d1cb238d413b82f88f0b076c6f7807103ce03340e080bf017601540cb81e907061c9c1b487cd1caa1bcc14b829d005e02121c1c0ed00e20e0c0bd42e983c6076c06681c100aa1acc35886af065e37f4735807101da0ba40c981b903762fbc0f4804907921c9439387dd0f9a1b44372870f0f0a048427585830b1a46ec02f801508660f3421451bb816e02fc05d8033006a391475782af013a0c4c23784810c6a3acc8038eb085d3076c1978dfd00e239ac066811b038202dc05d805517e63acc8dd802d005e00cc01a8d7b1c8a3abc04c809b17be0a74240919d1d6209c415f84912101079e066811b03b6070405b80bb00aa1abc1d882e906560e9c0f3832f1bfa01c45f78bf31cd63acc8dd802d005e00cc01a8d7b1c8a3abc04d8bdf090246747588271057e12448e0d07d00c946ee0ed8dfd01da01c40f180cd038202ec02a86b30d621abc02f86e10fd61b24385801502420f34275846d0b063ac42cd83cf1d5e458622484289cd702fc05d8211042e45825f9ceb3088639ac8dd4bef83b61abc19583a7065e37f407680cd038201540c98bf303d61c943ee86e50e1e2fbc09084eb1d6646ee21984391d5e43461ea842897e71abc19583a7065e1ac42c6858317e639ae2788eb697e7163c7594bef8d66078c0ed81bb03261abc19583a7065e37f408d80cd00aa017c032803304e246ec8ce43838d621abc38d87190fba1fb43878723226204820f3c3b10d5e0ba419583a7019a078c0ed81c100aa1acc6f78e5f00e203b41c083891cba079c0c981b902f6044c0ac871b0e322f6c73587dd0fda1c3c39181210a0607aa0f3c1db1bde078c35986af124a06540f38d9b17e605642cd42e98762033408d81db038201541c18bef1bde01c488a870b0e221fac3e686ed0dc21bf486880b305d238d4019827b00b90ba606680b70176)))) (q (q (ReplayFast.packedGroup 6 0xda40e58071013e015435886af200e162c27591e321e6376407681210e221f343a291ed23a63b242498ec2a3db3764163837f013e199c32d86af1cc60d6410b832f051e214c5a4908b0c3609c476491e91d19478e8c8900706d21254248845723c6474c76751e390ee1ac4357809f0b0e0dfc333865b23da47a48f18e6d21e60cbc1ac8b42a3db0dfc04f86670cb643cc1ac8b911752082c1e451eb876e2ea28f4c2d723b14386032911303dd401e8c882c7039601c404f80550d621abc05986f90df61fb43ee87190e821c3c8038c5f21e643846ec5007a3220b1c03881cb00aa02cc37d87dd0e1e027c35886af0b1613ac8f391d323c2401c8cf90f31bb1479e35886af013e162c275805521b2478a803c6b10d5e027c2c3858d0b1613ac8c882c700e2072c02a80b30df61f7438786f90fda1d0437b87eb0efe0da48f08217051e11548cf91e3070618a431a900723cb43cc6ee438380aa0e0a8f1d0f31bc5467e0e58071233d0e0e2e0838298bf0da416381cb00e2317a8eec2e12289464688d9190a3af0edc4935191a3ae464424984951d8546468eb82cf039601c404f80550d621abc05986fb0fba1c3c8c8917b21e643846e55191a3ae47548ee81cb059e01c402a80b30df61f74387919123c3027c02a86b10d5e43cc6e390e1a1c2162a8c8c07b059e015405986fb0fba1c3c37b87eb0e960dfc04f86b10d5e162c27590f323be09c48c88299053a0ecc17c51918df61f7439b86f70fd61b8402a80290422086c12a82530b820cbc2158dc3086646428efc055233a04946e651dd80f6027c8edc2d123b31acc35886af0b16161c06084f101c6166a8eac2cf00e2072c04f86b10d5e395487991d51b95475e8e88ec923763a0c03d878d1cda0dfc62b81cb00e2027c35886af21e6378c8eac58b01da0cbc2759124a3a347448e9c2e10c29474604f81cb234e46d487991af1caa39c46e591cf84e24716197908aa36b0b041658e58a3631ac4357858b09d6072c03890f3235e39548cf8dcaa35f1abc16e9144a34f1ac4357858b09d6161c0e580710d660b5c87984f10b36038c060807b1cf6395473e8dcb059612448cfc0ed065e44928c5c2d1231546460198060a263033406780d11d663a448538e2c80db01b472e50cf86560eba83bc3d701ba123a75cc08f1d712526357894892a318fc18a494d805e02224a4c951129a182c4a44bf387823a8a380c271050d0e0e13a8c4885e3033c0628d7482e705cc05941e7853e445a0b9c6fb21de018204fc1d5235e079c05f86b1013e32ac30a91a6813f075404f81db03ce45ec86681c1017e015435886af03c2077c1c991b505e232ac0b987010e321fb437c80b30dca45641b48beb17ca0e0c30d8e308e0305f40bf80ed06d237520b9c0bf03ce07841c981db22f643340e08055236205cc05942f1a36a078404f86b10d5e064c38082f1195645641b48beb17ca186c8e242f183261c048da80bf03ce07841c981df013e076c8bd90cd038202dc02a86b101661bdc37c87eb0fda1b8438c87410ee60bc4655896101da06041b48eb117e61184003805e92c337546ec801308c11c068da80bf03ce07841c981df22f646c48cf42f19c623ae483b8369053a0604007828882f31c04059409f83aa079c0e080bf0d6207840ef809f072605e43688cab0c2a45641b486e507060bc2372cde3092a37621c1c05507051b468bd861523610e4e1c982c70592185475c4393a2f639dc30a915a82f3027c0ef81db03ce45ec86681c1017e015435880b30df21fb438c8741195618540b9817902f6003c076828f219e378a0bcc09f02e61bec3ee870f0dee1fac39081e103821ac4357817906d244c471141738df61f7438786f70fd61c840f081e722f6464473b409f83be027c8da817305e30e4c718417383ce45ec8d880b102e605d40c982f103b643340e08055032a065c8e28495223637646d78d8117be2584725829d0066085414487430fba1b44372870f002a017c8d583cd239710cc8e3c4eb0851471623591bb89223b3a8d8c6cb092a3a0a04fc1e103ce45ec8da809f2353456c8d8409f83c2077c8da81750326076c0f3917b219a070405b80bb00aa1ac405986f90fda1c643a08773233e32ac0cc8e31237e38a4009860108ba0a342378083053a027c6b3519f83b6079c8bd90cd0382015405986fb0fba1c3c37b87eb0e420bc473b8e191b96467c5ef91a8a36b079c05f861488d71ac423551b19cee0b2475c5131a38a44c48d55191a32238628d5c0550241469e0f3917b03b6468e0c6914ba2963832230c60108c146460ed81e722f637cc0e080552321467e0f3917b1c32076c6f981c100aa35c40cb919183be372c88a8383070207a28adc2c7236143961958260a1c313ac86cc0ed024138d6877878285e30bc471a81e11d1138d617880bf0d5e38d487091451d2d38d60f3917b05e239c416381db1bea0da486681c1017e015435880b30df21fb438c874119563a3430a8e9718bf1804147828d001e0df40bd46158d5e46d2009c2c706d20044009818108b20a3a178c0bf0d5e451417891bf18be079c8bd820d05e2076c71a81d51bce38641e483691752180430a4e3583aa38c262fc2f1076646fa30ac6b103aa468a1c9c1d5239d0bc60f380bf0d5e191c317820d18be0bc41db86391d710bc632381e70d5e) (ReplayFast.packedGroup 6 0x46a489581cb01661bec3ee870f002618ec5f3836921b2162a009c17f014245ec8d4807100aa05dc1c9864321ce44ac0e580b30df21fb43b987410e321bdc3f586e102de1ac400940a1813e1ac4357845f02fe315c87383930c8605dc038805501423ae472f912b0c7647c4138807b0b824434624829d22a502860bf8c5700e2015405986fb0fba1c3c37b87eb0e96439c1c9864302ee1ac435780a10c7633fc5f3838505fe09c48f040a192c201ec0bf8c5700e2015405986f70fd61b84873846b1cda09c405080610866110c21c8ed31d7e0f5421484eb09ee467c6f140a180e2015405986f90fda1dcc38c8177005a001c0018005005e116c0be91431b1211bc0c9829d014125860bf8c5700e2015405986fb0fba1c3c37c87ed0ee61d0438c86b102ee32ac04f86af0b1647848f391d509fe13ac8cf8960a2571ac475c8e770c7632ac8d3401388d63a0c8c78013225646428a1c07100aa02cc37d87dd0e6e05dc138908104a60cac5a7512b97ce127c22d50e7872605fc321817700e201547448e972286072c167807b0f1a02cc72c86fb0fba1c3c04f86b10d5e162c27f84eb23bd05fe0bf839323ed05fe1c991dd013e1ac4357817f08bf072c0e490e682ff47fc1c9817700e2015435886af2256397c65591af04e20afc7588e770166085c37c83830fda18cc31487190ee602f405c8635221a0a74151829f1af63914025809d013211bc0c9845f050205fa895c3930c8e01c402a91ff058202cc37c87ed0ee61d0438c86f70fd61b840bb86b10d5e18a48e48369232206045f38011001e127c1c1845b2255472635791ff0c5e0b7422291c8a3ff0e4c03886af1d12072c8d791d31ce239648da8217070647e63238628a3e318ec5e551c980e2015405986fb0fba1cdc37c87ed0e321bdc3f5874b0dc205dc3578e551cee09c48e080610b82000c00286290302094c31a838105fd469e758860119f546460bb807100aa1ac40c08be70006003c03082ef0511450e35886af22fa3a5c5f28beb181718345f34bcb8d621abc67f8cfb0c2e33e25c0cc571796023a368d143058a396230ac369132d0e4e04f8b8105a60e4c60586d10c2a469c75c84952321469e0bb809f0d62469a8c8c6b10d5e3b0c8c885869817124c24891d308d50e4e5c082d3013e1ac435783930396072460590a721cf439c6ea4393813e1acc35886af0726429c453c58b21c6161a1c9cb8105a605dc038809f00aa1ac41c980b30df61f7438791d323923ae465591d9114e3ac28e4c2d322f605dc04f86b10d5e162c86c91a786d221b48ec50d989d6015427f90d91b952256239889497ef2fdc0f74b81a3fa2e0270fc09f0d5e0b541d583bb214e387a86ad0d501652e0e1628170970347c45c08eb2914f1ac403d91c9114d2e068f88177013e1ac4333865b0d5e47fc8d38cab21e60d643728ecf22520cbc5c1861b170147c690091f9092612448f8846aa3f34804038809f00aa1ac4357858b23e213ac62b91f8a4071fb43b9520182ee027c8ff84930922469c23551ff839605dc038809f00aa1acc35886af0b16161c27591a718ae02cc37c86fb0fda1f7438c87410ee61c3c8f391e1195643cc278919f12c2166c8ea80e323f701ec16880c0a34f1ac416b8cab23b2469c1b4886ca383015405986f70fd61b840308005189144c603d8297200f0c2c0604e819caa462c6b742879af6462c73b4177a00e44c414381771d02301616f9147041905de0bb86b10d5e027c2c3858b200e3012143c177238247ec8ff8071013e1ac47338e9123ca09c465581c91d86125414391391cf947fe8fd91fd8d621abc04f91fca3f7470430490070d6248046559158a38305dc35886af013e161c2c590071d7230148fb8e81a00e05dc7594c058d6630148714177a00e05dc8e98eb909263a041068e89058647ea740c6b10d5e027c2c5858702ee1acc1698e81214e438e278859a9d03401c0bb91d31d72124c1c991fa82ef1ac4357809f0b0e16342c584eb200e1acc8e08eb9092648048ff8643179643cc278859b22220b6c871863b1d0207240bb8dc704e22682740c63b092601c402a80b30dee1bec3f587dd0efe1c3c25591e1088609c41438e80a1c701c40b790c91b9a03b48719124a403315c8fd51ff8d621abc8fec5870b161acc333865b05aa429c1d583af0b360eec2798354a3f71ac4357809f0b1613ac803807100aa47e68798dd501da072486bc0b321ae04828e0d0070d5e47c48e082bb2289470680391f10d6247dc8e08cab09223ac28fbc6af05c645128e0c6b10d5e027c2c5900700e2015472f8e8904e243cc2788dd51d6e072422191c0a3e31ac4357809f0b0e162c35982d7195613c48ec86330b3601dc21290a71af6122c7588473088a22328eec6af23b9302e0b786af0386431c711834b075d30168538eb2979f1ac48084a218c6a1abc6058613179d28665098a190c2e28825e7cc0518012f2e16182cd1cb12f26359807f08e6122c3578bcb179e185c5e45007813e401c06180cf018a034474891ef06d2361403b824b223647c28fac32f23e718045a151f186fe199c32d8ec321e647947338359065e47a45a186011d9d47be6c2918b1cf9317e38c874118bd47b6357849323ba11aa803c6b11956401a8f1c4390949464603e86b108da0f5c23482d3018203748025007a322)) (q (ReplayFast.packedGroup 6 0x1abc62b84f71072427405081cd038e449c6df40a182ee083462b84f705e220e43b98b8101411dce1068c5702ee13dc41c86670cb60d645e58773113312548dd4773a2aa0a7403a86b100f2027c0c880e7213a064c178883900aa02cc37b86fb0fd61f7437686e10e1e22643b98b4f236602146b7805d055a45025a7c07500aa02cc37d87dd0e6e1bdc3f5874b0dda0a74009818d04e20bec840860b169e312412c8455000a084c19780891b860ab46af477380aa37343b98e5897971ac403c809f0322039c41c8bcb17c913de009809f1c1a27e46fa8e031bde01d424a84f719fb07348798dba89ef09c4067807b0026063402a80b30dee1bec3f587dd0dc21cdc67e8dbb065e4354129860b042213da67ec271019e004c67e80ef1516364267ec07b00260154174805d1bd600b401a821b00560f547004c0b876e07a23c2c7851bc50e0e7468e710c023a5a106c17723ba05dc04f86b10d5e302c03c8839213a06440c980f1228e0b7410680a9039a071c6e68d8d1b9636fc2c584f1006242f46f08d5f23ca0a8c2219150841b05dc60580791072027c17886b1032203c48a382dd01ce46d402a86af0b1613ac1c18e551b8e398c03981210e161c443f587cd0dc21bf410680b287071abc0bb91f90d621abc04f858b09d605dc605807910720bc40c880f1228e0b7407391b500aa170467f827119fa43d403982170e760e0c3d986e90e2608346ec832f024d08360bb8491041933fe0bb919d2372373267ed1c51b95302e8da8013013e1ac43578df51bde033c138858b09fe36ec0e691c49703398c8e78dd885e3027c06680cf21d20bc2235c6b100f2027c0c880f11ce2367c5458e5488d346dc87b8e70841b11ac7338db315163a420bbc013031a027c358820d08d237f475c80790322009c0bb860108db11b4758417788d205dc1688e7688d3083404f86b30d622e048bd82d302fe27e403e846908da41dc1254b818d6232ac1068c570026063404f80550d621abc5c08079107206440bf80e705a2162c2758be5181618047318dd9042e0cbc09187110f9a1ce42e2825a981720e473d8dcb039a2f2a5f2c0551bc63a0c73681cd065e226438887cd0e7209d40b84bcb8d6201e404f819101ce20e4009818d00aa01d424a86011caa372c197811f0e221f3437e80b3019a031470c90bd1ae12e0604f89f913ff01ec8ed49f98026468a4b0cdcb1a22386244cc0551bc61dcc7364895839a378c6ec87858c02372a3b9c32f023d083616b8013013e1acc3588785041a004c3b9878d8d661ac403c807700fa358c24588951c050e4e1658e54841b0b5c009809f0d661ac410683931bf9083616b8013013e1acc358820d0f0b381c1c9c079213a0644078838f87260302106d1d30d5e0b5c23586330b820834163827f0026063402a86b30d6232ac3b9807900ee37bc701848b0922115413a886711320e3c8444773813e47a2235c013013e033406280d11c5a361485e8e068727037407181be82ef004c04f86b11bfa39dc03c8176841b0b5c009809f0d5e18bc8988df302ff01e48ec4177a1da0642036ce7b22e2392a009c013019e0344748806d0026033470f406d82ee004c06780c501a201b43588e911d663b3c8f7836917ca1804106406d8026034406280cf0186027c7488d8505ae434a009c06d0726004c0bf846b02ee1ac474891dd1cce09c48498997050227e2235c46b1d2105fe036817f00260e4c0bb809f0d62199c32d8eb323ba0da473391e521e60cbc1ac8b3a8c2b2d3c3c2417f82fe01b222fc3b70f0901b603680130d623b3c24a820d99563b0a0bfc393235e39dc365845323a101b61c9817708be05fc30a808f041a2e043b9806d00aa016c35886af132e27fc4fc861705021804899477382fe117c009846b9cfa0b6c235461580260e4c30a91dd1ccd185622f8615057a027c357817f0e670b8c1d7832b07560ec402a827102e21ccc3f5874b05fe18d4317461582fe0b8c22f801308d7027c35783af06560eac1d880551cfa01ec3c682490536399c14e821104e20afc85b417f80263acc0bf846b00260e4c0bb83690d5e1ac45f58be50c86302c767417f82fe45ec0098e7c88d705fc1c991dc82ff004c235845f00e201540bf8c5701661bdc37c87eb0fda1b8438c86151d6605dc358836917ca446c3b9912f1cd91dce009846b00e205dc1b4818100060154138805c8c2b004c759801308d601c402a817f18ae02cc37d87dd0e1e4784009846b00e201540bf8c5708be0e4c0bb82710d621abc73e86431d9e18542e08cfd1795185603d80b30dee1fac3a590d518920cac1088b4f05320a7417c44f785320a74886446b83963aca0bfc46b08be004c0bb86b11cce05fc759446b88be004c7338e7d1d660b2c03d82dd05360a5c0e58211053a450a22fc01307263a42009c39302ee027c35886670cb6004c249849108d647b48fb8cab21e63ac473191d106b237641b4832f167505fe138861481431ac46bc4013872605dc358817f0c86004c106808f014218ec4fd806d84e201b2050c39302fe004c106808f170201c40b7809f00aa396405080b321e64322050c09f00aa1abc37d87dd0e6e0284738807b05b60a6c1d78e3d04220cac136825281431ac46558e8d02ee180413a89f880270e4c0bf864302ee01c404f80550d621abc87380a122f6) (q (ReplayFast.packedGroup 6 0x18cc05b80bb00261acc35886670cb61b441ac873b22e2462c14b829b09160c2400d81d50376183c4338d3700d6217472e4867865e36fc6af8dc310a2065c1378381118d183e30a870902ea183a39dc6670cb61b441ac808100e2070405b80bb00261acc04781d50e6621541b4873b1b8e34dc7338e1500ae03b4020849101aa02cc37c87ed0e3205ec0c9846b88d6026a39dc1d5017e1abc31980b700261acc358873b065e349c6e8804100d621760b08859884a2ffa39dc21700b202fc35786330b82070435986b10e122d0c59d825b090e115c39d804d0f661bfc05980a108963ff242ac1d5016e004c35986b10d5e34ec73e8e191caa372c020849101aa467c275858300d61e3629f859a8e671acc24581bb0f1a0da43848851065e399c70a87331add21466df8ddd0e66357a3c6ce7d1c3239546b88dcb08e6065c19789068e67065c23989108e131ac45a18b3b08aa2ce2380c15503711b561378c488da3077c04046cb86d247ca27bc0131a760da427b408193fe020230cc6af0c322e3c30b860b17290d2e0098d57092a34dc02c834a8c331ac45bf8b8b08aa2daa307c6af1216240c1c289048697004c69b8d511a663484165803908e6032c178d0ff0111020604082f119fa37f2178c1cb039243cc6ea4081a19a004c35986b10d5e43cc178818d069602046a38e9b02b6229a22cd0e30b150206333865b06b2023c35886af06d202047318dd91d92016410b80ed065e2d245a1861704b6162c39d84eb0f661c4c09340818cce196c1ac808f06d213dc07080810d621abc2c3858b09d613c422c8e6d1b8e317c02b80ed0fda1c34090445986d21acc19787851ba22e445d483c10b3502061b486b10d5e21444298b3b1686115c3c2860108b203b473682170b1613ac8cf81270e221c3c3e687dd0daa1d1438d8015051205ec0168081053a064c04c8d8889ef004c69b8d2723ea355a1a5c2f1031a43cc04786b10d5e39dc73d8e551b963a0c24a858b09d6467c35886af0b1613c42c380131a7603843598e7d0b36032c6b88041069611ae2438393889601aa1a5c04100ee03840ff809a85e3199c32d90f306b2004c35982d706961cfc6fe8e031a5637bc6dd8e0701c20cbc060807705e21e321a5c2d70cce196c87983590d661ac4357834b0c6647642c3858b00ee13c4212848b0b360e4c7588eb31af63adc239844111190e4e35886af06d2214c43e886d10ee219c1c4845517e6218a1a5c2d70cce196c1ac80130d661ac469d8e771cf639546e580e1065e030403b885d10b20bc6245845510a906368a5873e82ff18045108c0682ef3b0c06a8e2881573acc06a8e228143004c69780d51aa1027e31b8b8c811f023c16382c51cbd023e1c98e7680271abc04f80a105e2004c16f83af0696023c853817f218d023e0098c050141004e3588cab0142027c35880ab00f2064401290eb0d6202ac03c809f03220064012883902ee0284009818d09ee023c1c1846b217a42b488b823f1ad511b63e6870888d70bc4009818d0d9e180483140ab82ee0bc405180ad0142004c04f80550d5e37bc6fa827108d601ec12482db05360a741d583af042202aa235c01305e2028c05680a1013e1abc4fc87331be50bc688d80a105e2027c35782df075e0cec1d5846b00f2427423683cb04020302236c09f01420b7c0bf446b81420bc404f86af05be0ebc19d80131bf10bc605086670cb611ac236883905e241ac8cd83bb06a911b606780cd0142004c5ea8de688d7028404f86b10cce196c357846b05760eac1d783b1065611b403c8839213a064488883550326009407383bb05361b444b0446d8142027c35782bb0756004c6f782bf22ca37d2235c0a1013e1ac4236807903220094875846b02ee0284009818d00aa016c35784f7011e0e0c24a91290c32183c30d86cb04e22694140910089ef02840bb91f688d711b405084f705b611ac03980751cf511ae009818d02ee028423684f705b60b8c1c1808f00aa02cc37b87eb0dc211ac30087011cc513de3588079013e06440738025213a064c41c80a100aa1abc1d583af22220a6c1d8832b12c201cc05986f70df61fac3ee87210e1e07a408f8dbe88db05dc0098df51c0637bc23684911c0d11b613880131c0601d4050809f00aa1abc05991390df627e46f987dd05c61cdc88583ae82ef47f4050c013013e1ac40508dfd00f20644013846d002602840bb818d09ee397c8bd8e770c02477475c477380aa02cc02a86fb0fba1c3c872811e89ef01d400980a122ea37f43588079013e06440788da9213a064c0bb82f1229a3a2454586e30fda1bbc27b81c51c463acc85e8d7b08e6021a27bc17701423a2400991751bfa1ac403c809f032203c46d482f115161b843f5870b01ce015435790b881431ac465580a0841b18ec25340a18026063410680a122f627e441c8895041a02848bd89f90d6201e404f819101e2039c013817705e220e48ad805509ee37646d78e7b006201cc3b980b323da3b0a3b9c0550dee1bec3f587dd0dc21c3c3b944f7841a02848bd89f90d6201e404f819101e2039c013817705e220e4009818d0706456c02a807509ee226405944f7802606348bd878500aa1bdc37d87eb0fba1b8438784f70c02367c018877380be472c09044f78dee1fac37080551b6e00c413e805c814308340bb809f0d62) (ReplayFast.packedGroup 6 0x2ca14cd1d300d905fe0bf8e2d0196359a0bfc0d5018e3612040c35b049901b603680811bf2004c0ad8d2a80db02046f780591c0601d40368dfd236a37d439f83c91bce071c1db80d302fe0634706807b092a02cc37b87eb0e9609cc84091ad053a182c14c8211189105fe0698dfd076e37bc02c873f0cce196c0bf845708be09cc1958359203643ca0bfc07502fe18f4703417f81a6071c02c80b30dee1fac3a5827323590206040817f05c90ece009815b1a8d0b96040806d0792388c1728eb91d12198c32d86410ba218e41dc90da8697011403542e58d5e0d2c05f91448103004c1da8619010201b41da86430cce196c17286cb0e8e1bfc1a883b3212a1abc5d58c67071a2d5a37fc3b50026448403881cb00da46d404083b50c861b2c24a86ff0e8e1d7c0ad86af0026199c32d8d510c7605141ac8d27065e2d141c28b948e8f1d1c74347098d5e1c241c28b6e8dff01b404083b503aa0b9436586670cb61bfc3a983511cea1b5e1b486d68ea7190c3a986cb8d963ab2172d1b5039601c41d883c50d96125417287470ebf056c03d80131a6e432c6a88059016618ec41a86f7053a1fac14c874b0436448c17f42e5878a1b2c32182e50ea7056c1c1c0131a7635441b4860122d50b9617281d5002634fc1c1917d01be21dc06047478026056c69f46cb802642321dac08100da46d40e580710cce196c35783c9069602ec05f83b51cc63a347648e2900b20edc06981df06b237648b4832f166a2d6c1b4861b0c1a39ec8e68752876b0d2c05f80bb00da0f2404086670cb6077c1ac86cb052e1d0415683b51c2a386c6df8e11065e09ac8d28746876b0a74333865b06b218548da81cb00e21abc1da83b701a645a422b875f10aa371c02b87530c1a0d945d74855a2d21abc02c8753210218341358b5b065e370a3afce6d1ca601641359080876b199c32d83591cb246741da87468d97199c32d8359079246d442a875f1c2a38647188dbf065e1b2a3afc615039601c41db80d322d2115c3c2805701661bf43e6875f10ba180472a832f0e8d21760e58e6d1d060cbc1c54855870645f48ca48518c1a190c5d5474786ca2cd23a0c07b21560a5a39dc0131aae34ec697860106d247aa37fc6670cb60e0c8be8ba9172243cc1ac46198c323532368c0db0181020603691af01021abc05f862f00da191a040c013010235341a5861982b63a8a307c15b078911ae37e80b2851305241ac408180da0204144834b02b63972144c06d010246d40e580710d621abc02c834b0b0e183c2358369042e1b4414e86190512056c3a387b30dfe3a9c38cc491223d1b4606f81ff21f918660ad8e8688d746d47388e7d01ae11aa307c6b10d5e162c27591b50d660ad4245860f06d218647488d85054629445248455148d186624886191aea035c8cf90f31abd18662488369019611cc8cf8a470546050c6e6460fa36a39c46b88e7d019211ae24891b086971acc35886af114d0a1e24880b301ae035470d4081a36a072c03880131a6e354469d8d3f00b2035c2488369042e02cc37c86fd0fda1f3438c87410ebe0a2414e82a3053e348469980770096020486280db1a460264075819302f502060e580130d661ac43578d2f076e161c2c5838b0b360cbc2798d2680db020405d80bf038201b46fe8e031bde01d402c82cb050e0634706917123160a5c24a8deb1ac60a7401c834b05e2031c6cd434b88e6381a143cdef059601647018075038202fc05d86af0c66381c2e08491050e45c48c5829b1bd6358c108826f0c310a1e7018e07092202fc35786330b8201d46f780131a56070414380cb01aa358c1a58de6850f37cc10b82cb00b2004c69580b30df637e43ee87370292096c1978dba80db02040e0807100da397c02c8e6b08d6315c75c91590c1e39dc14391711c8a17141378eb30c33032c624460f810201b472f8eb108d63ae4300865b237e07548ac8c571cd601640098d4700e2070405b80bb0d66198c05580b30df21fb43a0828b053a183c020809d090e17441ea844b0855183e7598eb10d6635ec24581bb08e6065c49c446b80da397c75880131a8e020405b80bf01761acc32986631d6611ac13f917123160a6c1438e450b76122c00d847304de01ac4e8844b0b663aba235c06d1d623acc2488081017e1abc31985c11cbe39ac02c80131a8e01c40e086b30d62023c0ea80ab189209bc74d8e45008a21747fe434b83e2010405b80bb0d6611aa0bfc013013f351c0ad8e9a80db020405f80bb0cce198c32d860f02fe398c76486d106b23764197834b0ba21714036809f1d850d2e76486630cb61abc1b48b491686185c2e88b4082ff020405f80bb02fe0a6c0148297053a1acc0ea918b037645c413f86670cb61b441ac860f00e2070432986630696122c31f85d10b7610ac22686a50e66186439d8851065e399c5e48e808e771acc0dd838d129205d46ca854b0c291cce31f8ecf1b1211cc654417f8102199c32d86d106b2183c62b817e8daf18048ca44f780b246620bfc4f703aa198c32d87330c7e174442a836902fe198c32d85d10c7e1acc7368de3065e2d043848b45090e17742258b368c1f02040e080bf0176199c32d86af0c6618bc2e0860f1cc6016416581df06b23764076832f00da085c36b825a80db39ec036829704de0c248d289848c1f020435780bf0c5e))))) (q (q (q (ReplayFast.packedGroup 6 0x30c21c1c0c105c22262059c7110f9a1bf4059418f80ea02048bd8469079201b441c8dbf1b9a0edc1c1818f23a61b921c1d17b1112474c3c243639072004c69f91191a4e34bc0e683b706c6348c07481db002620e469380570d621abc84e819303d246243924363802634ec69f91491a420ad41518363148502ae040806d107205bc00980ab22ea351c7588e8902c20a6475b8e231cbe0afc0e2838305e3064c759828781a601d438c858f214a1bda055c06d10720e0c0408013015635347318e8d20c638a46ec8155065e034c1db8daf013e05843858ec70fd61c840f7858f1d8502ae03680811072199c32d8359079202ac0b0865305e102ce03a828701663a440698e2c831f20e46df8dcd038e034c1db80b30dee1fac39081e903260a62055c61502de041c22b8075236a20e41c1807900261ac469b8d3f2232349c697832f039a0edc05986f70df61fac3ee87210e1e027c69180f1225a063a04fc0e9023d023e013841c8103020403682d300f2076c8ec408180da01e43588081039e0644012908300da020441c86670cb60d64009808f013e1ac403c81cf0322039c84e80e3217a05bc0838839015607f40d0845f07061acc24586191cf63b246ec8ec31b0201cc0e6811f0926032c86f445f80f24032172c60f0c2906862dc8dd0831b004c6a140ab8782056c30a80130d6634dc6a68d27065e1154245845e810301b40408eb10026351c03c86b30d6202ac8c582d1053600940c781bf02aa3a6a055c0751c4605bc8ba81c510720e0c0478eb30156124405986f70fd61c8474d81c50026351c0aa81611b523adc2c781a103d505fe172861482ef39d43008eac810301b441c86670cb60d640408333031a315c070816f020e01e435986b100d610cc0bb915523160b4414d829d004a063c0df854b02aa0c5431a817f1d4505de03688390cce196c1ac8081031a315c0b781070c560f1c365863f02ed0cce021833282ef038441c8317056e45240bb46cb8102038431f80790d620c5436580bf229d0cce03c86b30d620cca30cc6150f0a115430c845e8c5702040b781072302055441c8177870618ac73190631cf605dc7648e4b042e01cc36985c50da918ae1c180750f0a22640e686cf0c0236dc40580e90c551b3e0e68e551c323a0c73e8e39065e03542e2826f21a91b2e3598315062e02fc15781bf213918ae1c180750f0a226405986fb0fba1c3c08f8619865e39543008e6c831b0b5c03688390cce196c1ac808102de041c03c86b30d6206348c5829b091600940c781bf0a96055430a8ea305cb11546e885b908bd05fe03a817e831b0b5c03688390cce196c1ac808101c2063417283c7061e0adc8a4804102ce1864035460f88aa117a2dcc32f1cb9117e3848b4c85cb0204329865b02c20b94178c6a506c10b9604080e100f21acc172804100d60bc404e844b090d0bc616b86af0612459c31542e58d6602040aa81bf0533076c84e418d80da20e4333865b06b2020407082d7011e0634039816f020e01147fe843305320f1c18a830f11be18d414e8ea302ff05fc30a838308ae11546e881cd01660b9437b80030fd60bc43bf84a71b090a66040865b02c20a641d9d03706c10e0e02b80591b8d0b9605986f70df61fac3ee877f0e1e129c08f832f1ccd0a660228ffd05ae194c33186af0c5e112c18485b90481063641c8e7b1caa38643678dcb1cfa01d402c832f0922035405986fb0fba1c3c39b811f00b21abc00791c304b502060b78107107201e40098d371a9a34bc69382cb038e0cbc0408d570c0234ec168829b014300944af408180ea016400982d71aa2028424880b30df61f7439b808104b6084410b829b1a75020616b86af238501b6040806d22f6474c0c6408185323a6c14c83b301010a661728299010201b4333865b0706117c0ad814306a6477436b8eac88bf02041c182990c1d0e0e14c806d22f647740098d3f1a9a355c32183828533020403686670cb60a64172845f0286056c1a98ead0d961b5e36b8ea28d9701b4040829922f6117c3658701056e038c03b81f704951c0607182d30e020c3a22fc0e305a6117c4a846cb82b61b2a380c3c101c6199c32d814306a607dc3ab802104951bfe0ea80c083a3074406046cb8cce196c126814306a5117e00983c11a850b960368081002645ec69d815b1ce902061728eb100da45ec73b808123ba3ae43008e890026351c35986b10c863acc31d8c0719f605d474d870112950b9604083c900da45ec35782e51d1a38a473d83b706d22ebc5d491dd10a23b221dcc21904890d96095810085cb01b404083c905ca45ec1dc836506d2117c35986530d62199c331865b0d5e1b2c03586190896166c35284870b72160c2c39019084a02ec05f826304ce08641a982b302aa02740dc8d950e66180448f46cb8d661ac435780b7114d186635886af0a7e14b42c143658c8639c47418e191cfa0edc31d83651755117e35986b10086010487d80471b2a123448b891f08aa24421dcc06d01024772172d17b002634fc8ee873a81030b940368299002602046a342e585ca004c6a6806d05320202172c29900da45ec86682e5010318fc07082d322f61acc35886af062a0c4c1e38081056e0104035835b02c2216413343b5884a160a172c1cb22f646a40098d571a761254300836910ea317c3f686f90142) (ReplayFast.packedGroup 6 0x13404d4c5f996240441eb900498af013c1224c4981a203140678f1c8def073c27c86f70aaa080c2c24c07806e015c0638c05013e430c3764c05833e02125ffc2c1076e0e425f9c67304892f9601a80cf04fa10fc0304bd58ace06fa5e5c55b0aca062c00c809a9793010404d4b9583ae03dc0c446f78aaa1bda5c8c6970d8d247e042891f03d52e3e0e6832f023d2e3607881cf034e06225c5c3d5170713fc2144b81819600ec23b808896ff009c07980f50862171e2e385cb0cdd2dbe2d7866e96d719d435b4b5b84da1c2a5a7c56b0d6d2d361f083df0cdd2d262b28486968b413412a4191865e06448488252816702cc7e44b43a2f20a3a5a0c4b30a912cee10982e9209a094a59cc02f087211dc02f8a8ba276021a528c7370955291e1dd83a49443430c85149ff85ae0c3a4fcc4930ee125861b481cb02f5257e0f087ea92a3148425b8402929b03bc09c494b80a6105a4a4c5c1085524e60f58087123f443c3914911869a0d24337490b857e171431c861c920f1c1c3784905a1220962453c4430b1e019444cd11303d5225623b8086911b15a427148898b1e07aa43ec1212122096a43ac3d5082d219e014841890bb110c03248598ce21ada42ac2bf0b8a18e480e825490a31dc48514835899a04221abc29d06ad202e1ea84308fe70a7404e47ef89d617042184247a026091a3f6d0ef00c11fae17180c08fcb1dfc25247dd8d8a0b8c1d647db89da1d8c32747d98f5215223ebc3b107491f4e87780648fa30f5420d47cf83661ada1edc3db07b219ba3e6c05d0f8f41b438447c18ede16421abc19301310d3e1a7866106ad0bc602a82f08f7f016462447bd80b243523dcc1c5217505de02c81768f6f01cc88447b381a2478a3d8c2c12359118603a84608f4f01bc8a8409f838a027a3d1c1c523551e86037894c8f3b0b14883479b809e08fa356c6710d59018602a806080bb015402e406380aa018a02fc05500bd019602a806482f701c40bd425380b2094a044c06f01110a2e039828a82fb01c40be418180e20602042c06f0109117603a845c84af016412b425b80b2096a12ac05904a9096602c8258824f015c093412180ae0482091c0570245049602b8124823f015c08f445b80ea116a043c06f010d1e4e2508478851f01cc147428d80e60a32172c67105c91e263f287d68f0b1f943cd47798fde1de23bec7dd0f791dee3ee87a08e0f1f7438347718fd646f2364c7eb0d911d963f587708eab1d943aa476f8f721eda3b4c7b90f611d8e3dc879c8ec31ee43c9475f8f721df23adc7d30f8d1d4e3e9877a8e8f1fcc3e0473f8ec61f4239dc7630f4d1cde3b187888e671d8c3b747318f661f3a396c7b30f7d1c9e3d987308e3b1f343d147198f9a1c9a00ac7ed00291c5e3f687688e231fb4396464f8fb6193a366c7d90c9d005636680148d931b2400a4363819a01541b1470f86d2072c16383908e1701645c1470981da015c86047018ad64112199c1c306651bf6357905c8df701ec818429380f60a4a37cc599195d1aae33886aa813b01dc04e45bb8ce616ea233c07d08cd0a6e03d829a852b01ec14a429780f60a5a363c6af0d8d138e33a84e28ab31ac42ac409b80ee026a04cc077013116fe33985be8b7b19cc2de44e98cea13a2272c67509c9138633a84e089cf19d427346a78ce21a9a354c6710d511bde03c8cc8831701e40c5418980f20622055c45301551bbe03d90828027004c85046e58d1e40da36bc3dd08511b560228ffc8da7004c6ab46cf80263552365c0131aa11a960098d4c8ca7004c6a5462b802634fa30cc0131a7518560098d368c1f004c69945b9802634ba2a5c0131a4d11a60098d2288bf004c690438b802634aa1c1c0131a8d0d8e8b6805c866701c4075819502f50bc62c7844321c10b9629586910d49068614e90c48323072c02c832f2229063e2c38589097e15620bfc75b0e3905c63d98760820f0b2c02c81cb0716041c0b841778596072c1b48171072a041e39b87dd0eb902ce7d3832f1ed102ae055806d05aa41d2055c06d214e199c32d80ab06aa02cc0a58133186102ce0c680ab80da0b5435783bb215d02063f5871680db02ac751806d01563a6a036c06d107202ac05981cf02de199c32d8353020e02048bd86b100f20644012826105c205da040c06d02de199c32d883901560d4c0838081078a02cc0e790bd0d66068424582e4816702ac74d806d010202ac0c680b302de199c32d883906a6041c1e2817f12be0ccc41c802501e209840b380b9089a01aa059c06d066602ac41c86b3031e02dc03582f1229202cc0b342f18d66122a0c7c06d066602ac41c80790d661ac484e819101e206fc0b380d900d602ce22784868157020403680130156056c6a68d4700ea073c84e81a7032642f441c80131a7e349c89a8d211a460b0402b81cd006e02cc04286ef0fda1be438c8d508167004c14e82a322aa34ea055c06d002602ac0598d4702c23adc0ed806d02de45d471180811d123ac40e2805722f611a4178909c816702040368013016635347468e2902aa034c1db816103b620e46ec8daf01d2015c7149063213a064c0f487250fba1c3c22f812081670204055917b079201b41b1815502c2076c0368081079245ec2348363031e073402b80790d661ac484e8191037e039c06c838308be02cc090445f89d6)) (q (ReplayFast.packedGroup 6 0x38f4401801f0176395409d81030272410c434885300ee01e433f81bb0ac2159c436886f0966144482b4e559c7a200c03b8079036e07f4431c86306e620f2729c6910d51392e03b80790282051c0db4e458d2214bc3544e3d86f620f271ccf37033e3c42718c195032e3bea716cf1f032e3e42714c2d90442098a711d06d023d387e1698a709c37013404e49cf93b6273c1f589bc844f089c114866e9c3301cc15e91769c2b16642c44e1181da366a706c0dd05560272703c1d90311380e07181d30181380607186fe9bfb0aa468845b58b4216d26fcc0db1e0137d60178473010d37ce2e682689bdf41e437980869bd70b541874de79c6a129a1d9c32b0765021689d808487670ef40af86610765378e0688de18922366a41ac03d1069376603d82db0181373616f82609b9715840de4705887a1334382805e9b8f03f4834857b074d370e07480ed1dd91c1638281088367165c0d9820e9b6703f48344d9f802a1b8a6cdc05721ad2ea60e4817b232e0482551c05300552a4e2d58a578d3a19ba492c63b05fd24660eb80f70271244e278842e91eb071486f812491cf076416d83a48ed30b4c18946498ed21fe43d7875b0c1a180c32486ba862f037404e4311862e02e418848d783621ada3b7c56d012e06fa2c9c5930cef19dc4bf85eb163d19de2fa85e712ed164e597897d0bde2c72201c68d0d2636cc201837106da0dbc2c98677123223d46cd8a308cef0db41b8836b0ca2196c4758dbb157d164e34686931b66100c1b5837106da0dbc33b86910d1e194432d865f0b262aec4758a93071a45743fa87f922de1eac3b786b70ad615b42b08ab9156e378455e459386de0db41b8835f0b26244c46a459386be0dac1b8836d06de19dc6cd88f911e2239c1c6915d0ff21dbc46b83cb078a078c0fb82071b86164c1d788ef0a02142416d84e509c623b42b48dca91af0c2447e85df118519de5658a3d1b362402201cdb30d261a3433b8aa306f60de446b8403124a366c52b4aa38d1a1a4c6d9867712322acc2018aa692330d7c2a0820b02ce0f1c1e581dd122b0b541d748d78cee36cc349868d06f6235c6cd8dd51231235e1bc837b1bb2235c481c5411b5d100e33b835f1b661a4c346840306f60de448188d7122707f41e383cb05aa0ebc05b81d903ba06e40db81630ada010404e490388060dec33b835f0d1e36cc6cf86930d221a346cd891512060f2c1e281e306fe370c489490392060c241808921118a099c309824f0c623eb2201c67706be1a3c6d98d9f0d261a44346865f15462a445d488e906fa28942018dc70789100e474837d144a0dfc8ae87f90ede371c1e581e303ee081c2c98dc3075e14042848aa105b62a7427284031b970ad4204809a9b8f0c2455785df12cd2ea60fe83c706fe45743fa87f922de1eac3b78dca952319446c446778d261a4434686510cb6371c33b837706e623a45518a9107122ea4553915d0fea1fe48b787ab0ede1adc6e5c56b0ada15845508a9f1bc22a925d4c67706e60ddc6e588e88cef1a346d98dc7153619dc6e68ba28cef0dec4868691173e1a3c6cf86770ca2196c5d486bb0fea1fe48b787ab0ede378c35b4ba98c2e2ea26f1c56b0ada15845ce8b9b174237862588503099e3fb423885909b9b373454d44d189a21e2c6eecce50d7537361bd8dcb121936ee2b386b69b671a346e68dbb1b8e040c34986910ca2196c6ee8aa315222a6c1c4837711d2044c35b8aa10ace36cc5534ddd9b9a36ec08186910cee194432d837b06e624345cf8113173a1adc25885671746134428187969b8f2ebc1b98ab29b771a4c346835f1b76371a6eccaa706f2292a6e3c35f1b9a040c348868d1bba0dec48a89251baa24646e389139bb2244a6eac35f1ba937761af8dcd02061a443468ab3154637445508dc71baa2a9a6e8c35f1bb137366e6835f1ba2376629d90029ba337341af836d06e2040c34986910d1a374448088f111ce23bc1c68db311ea37562a090029ba337341af86930d1a36ea6e6c36d06e20dac08186930d221a3454988eb15962aec1c68113157236cc55f8dcb8a82159c8474dc79b66140c268837f22de0f1c3da81e30b251346258850309a136ce2588db29b87140c8ae85931b7f1dbc3fc4dbb83fa0f1c1e58db785aa419a6d9c50322ba13443c787f69b5f07f46d4c5670b35367e349868d15560dec1bc8373123a293c5d38d9b83fa0d7c1e383cb05aa0c1c1d781d903ba06dc0b381630122150c0354d958ac613826c8c6930d4d363607881889b13196c35b4d85a05a0f9c2674d81897213826bdc35f0d5135e61ee842a8e8f1ac435b441f8e8e11ea20ac415003a107a6bac04d09020f5c20b4d718aba12e42714d6f896245bc2674d6b8972139a6b3c2e10c65358e34f83529abf101c6abc4b709c9355620384e89aa3038c0ea900e87b319a42dd902d00a60f6420b4d4d896e138a3bbc69f02660d4a3a3c7470eed352e3da85909a8f101c8164d438b5200aa3f3c7e70d4534fe3f086a29a77157c69bc6730d6d34ce2d485a7005534be18190069a5718940604203840607d40604d2786120f22438c3090c8d2126424836d10e1348e3a987ae9a430c243214d1184360a523f1c7ad0fc61a8a67fc075092a1dc2368c0770da133f600c823e99f715b481780c100ee06ea664c55f0ab132be1ea91609953) (q (ReplayFast.packedGroup 6 0x176c2fa89c4a05f272c2ef8c9892672b5c63981051265407634f9054a037401c64985f51385401e2fb85f3141926ee1f783ed13753ff627c858a90df03fc4374ff381b21faa7e4c4430b1e12aa7dbd09102492f2606c8bc89b1b076c6c64fb58cde0f6c7c3c5ad00553e1658f836d17f53e0e1e7847108b53df601f84370b660fca460c8c11efa235411988e09efb08bc11888f691832304466823511853de67bc8c2d0a0e313a7bcc5030a1630d27bbc2d304c53da602680989e9f15b40df4f3d8352026a79dc6730aca405a79cc3bb0c8d1b7e36f86ba927300dc49c4f378aae062a79ac1c501a6366a799c23f0b793cc619588e689b7136c35b4f2786ea0bea78fc37705f11f9e2af848a8ec712c433e84ed0ec61f9a78bc19f1e2d3c76039821700293c5e06380869e271a7c1ac4939833e24e2483c037018e241a44cc89900b9022615280889e23033c13882bf0ee2366c370800300b93c2e10b87be9e0f0b148814b3b84da2cea769c1c503dd079e0f386189d9f02ac35245278d22149c81b4ec98b4a16ea763c2cb2389241e0cf89069d87430c08f4ebf865e0b2c47a4eb9812e123a75bc6c50c7d38460e48e109d67157435b4907810e241c0844eb18d1a1a9a757c46f08393ab601a805f07e61c5c3714ea786120f2a128c2e90dc209443b84e978ea20bea748c71707e13a1e34690369cfb1afc3e087f89cb3158435b4bff838e2ffa71ec69f169938e615f87be845719a4336822a952f15840df48bf84260b3412a48bd894a1fb63f687828eeb1244238845b07e21dac3ba48bb81721b1431948b98902223e1eb846490f71a64363486f8aaa41a2432c1c901da049a3cec0b507ae014401547498aae32c227dc2c504b50bde07d84fb02710bce0e6812685df036403542ed80ea180410b82ed0f7e09543ce873d05e61cfc30e42ed85da0a2c3a491050e7e460c17b861c85db0bbc1768e870c39217e1b98aae9047208c337484f86e62a5a416c1bb17aa03c4834482387ca119a3e1c75b0f5d193625b864b8d3e19ba324c6490c9a192c30187c30d7519263248548904306ec0dc80490139205e2d2902c902b025c15a46ad87f6102c015408f8032023a1b3cf9f1f4e18047d640b39062200c3f480b306ce1a9c35685dd116a177c41546ad905222cc2f188ba86cf02cc41888030fd20d9c41488b30bc6179445d8e3d11210d9e05983670bbb17d42ed882086cf02cc3f4836710562084348868d0bba206c40c86ad1c710d9e3f485f70bbe22d471e888e8167205c41888030fd20d9c05e80bb109e1a3c34a83af0166205443088bf071a217c45c4815817a17d440a882d071a208c42fc62f0c1a3f3a059c0bd0042098403e807b10be22f4059838d1f6a22dc31786011f9d213e40b8831100621bc40b884f0bea0db4408484f8fd21a9c42788179062200c43c87e9102e17dc2fa886510f638f62a19002968b14ec354487380ee01e40fe81b690872d140304831908621cc4184e39817613ac2c446fd8d2a1bf2443c561037521a634786a690870dbc421464f8c9e1d84267485b8ec2193a42bc4551fd9211e2b6848a90773cec79a81971df11fa6740836706be39c474887e91076210e1b6882e907720ec4218077002e01ec0108245056d210e43580bd004209841e083bb00ee01e433986b7108606dc43488569087040c42d867f1cfa3a342b08843110e211a421c6a30fc245bc1b6884320822112437c36d109921a671c886906d23962435c07700f60ad2429c53109c1200e03b807b06120ad23f4c35f1ce2214c74888310fd238f440147e99cfa399c437822d1d2e040c41e831b06521d543f4886b102d3a5e03b807b00f206dc1e082b49d230dbc4394e8d80ee01e42b58113037939f603b80791cf921ce1bc883c90d73fcc2fc850b10ca178c435842510e53a262b1851f1a993a1e3989176915b178c2f788ac9cb301dc03c8e5910d13a0e03e8077091538e603d8e391d06065c0cd8f389d0738e403b807b1dea06547894e81817a02ec03e86af075e01b273ec567040a06ea73dc36d06f220c2291c5231cef1a4481b4e6b80fa01e42ae8e6a9ceb215c4014e71909e21ea736c5a1050211543034e6b89721562733c07700f60ada731c0171cbf008411f4e599cb20cbc7938f4f033e3c1a72cc07700f23ddc798819f1e15395603b801700f6008480b8e4b97e60ada71cc07700f601e47868f79033e3cca718c2b5017a02d418a4e2d856e33ee00b80210489222e2f785e7105121b67168f8290d301dc03c88691c623cf40cd8f1690d338e47be484786da211a1b3c36710d2216e1b8885786da2002420c02f00be44ec3d0436790d2007c05d81391c96222c436885710da007c05d8e4b0272410c43480bd00ee01e41d281fd19f6216c0dd856106cd20ee1b6883a86cf0db44218841108e2114288884b00fa01ec03c84551f760d9c7c348878a220db4421485790ae22060fe83c690af3954821807b00f2216c42b8fb506ce3e0a42dc07700f2159c0ff81ba90af216c28888810702215a42dc8870702216a72ac07b00f23e147db83691f99222e03b8079028a04fc0db486d803e02ec725813910d221b40fe81451ca60dac445486d803e02ec725813900ee01e40db813f1ca6213e1b6884e90d3007c05d81391c7a200c7258e55027e21a4729887a90d3) (ReplayFast.packedGroup 6 0x1a6c3378f798b563e1a61ccf79187146ee1fe84e69f6b1a6c7da51b9a2de453a3f8c6790fe129d6285851114e946de2908d4c92cb17bc4c0837912c91a1618d86850f1134fe2598d3ea36b17542f78a029a7f19fc69f51798c4218fa3b0d179018116d63b085b492b308cc4ac4a87950e0de459051b38a0644ba8d8c35f110146be1ae86a6a35b0dcc62c4ac5827e05140dc47c38f86180a55ccad706e6306a23cc45508f1297652e8ac494b7296c55c4a5994b20de455b51ab969a10c28d4c6d50b75469e81691a580a608fa8d1c5431d0d3fd67fa86a2a29f1fd48a7519f898219ba8cec50f208e40a28cdd04710191e3e3d6878f1019453e341914ea3330d7c75851978a8645fa8a9c6ad205941be029906f082d45361f49028a1af16942de50a386b61dda3c8c4b308aa143c1f4849d099e11e43a9c7530f213c4e691847899cf04cc7894ccb803600a420b4cb78266143252bc6730b4a295a3f1c4550fc5322e64585e10bc626f252fca5f2299322e63a85f913b9024e2b6809321ad31ee5c2850f16c930b663d8c2c98ff31fc56f8b170a1e2bda63fcc7f214614545674c7f95aa144c5774c7b8a2a30525b8cb710a262d7a638c5e322a531be17781628a1b143463f8c6f232d14362868c7b1915143665b8ccb0a1a31c263dc5070a2631ea645cc8b0a0a339a8cbccbd0a1231e255ec45515791c062b581130e02386c0de4a2386ea288a302c5a30c1618128caca2d06ea2aea8c9d1930be617d44b5519392fa17e456e51918bea178c5924de380ea378a8c7c1fb037e03640b247ab88aa1eaa8c5c109101e07aa8c4c40d230f0f5c233464988aa19228bfc35f20051eae3d58feca2fb15ac280916889d315ac089853909d145e610083c8a2eb404c11f516d8a861aaa8b5c049013129761b98a5ca2d3044c2745167871245728a6d14d159116b634e85ad0cdd459611a823312c541de2b59076a2c317b44d34959846a25628adc69b0cdd456629c84e29e671a747da4cdf8c46080a562cac5146d23ae2588cde91b3236479988ea91b30dcc1bd88d891c30dec47050538ada414a541c3791505454e5618375146945462f1897aa29f44d435d4a5f86e6297a69fc31b0faa34fa52fc37914bd45361ba8a3a957b2af41ba8a2e94c345341b9837914c1453651e8375159543a634790e891ef0df447b4d438b7e16ec2088d42a29745fc3235147a326191a8a2cab50bf225a2562c375158923661bc88d891d723541ba88eaa28714f481b51418a0e144467143e5805200741f24f3386ee3cca52dc37914b523861bc88e094bb0de452e4f3386fa289a1f2c3e507ae3cca89cc04b013544d6304863ea267340c2818ceca263127423c512f87de409a896c3dd08cd44ae17186428d2f1abc34b866ea1fb02e487e51298bf217845045095a12a0dec8c348ed86e223b2893c0272021427684e837306da2e62891c36d175520b6102882ca24302fc87e4d4b83b20eaa3d5c7ab1a95447e2808d7aa22b0dac5555111954e0dac55f510b86da2f62884c36d17592ebe1b68bae97430dcc1b68ba097d70db45f55107954a0dac55e510383fa0f22619c3731865314e1b98c52a203101475c50ff8ada216235ec68507121af2479c1f101811eee1b888f28ec31d843dd50eba0220f9487542298452086c2dd50fd853600a480847e38cf214443f18b40a1ef178c4ef50f5880a205a879c1d701ee062a876c3e7102d43ae1eb902ca1d30d7c35350d38d02184c35d50bda17a434a0fbc1f7078d31be285851518dd439e261866ea1c7150c81b4b9d803a09123f9c7f302d52a86550836d06e62e72550caa106d62ae2870c36b15651fc63f886a2a1bf0fb481450db882208f42de494f929e041466d47c58f121f1286cc1cf0181435e208848e91eb015c47a50d585a20c52850c90d2141113e0b3844f02c5434e47d83771589433616e8640a1970db45f050c9955e0dc447e50c7817202dc14d802503114316078811898ff143c288850318fd43060e7820e921b0dcc1bd836d121942f61b9837b125542ee16e862ea1732aa41b888f6a14342ac85050b78a22140c58150ab86ee0dac47450a586c23aa2851c50f0a222b7a850c8eb06e22a6a84ecab506d62a7284ac8ed06e22a7244cc0cd113122f606888bc905b159c416491f818e247a453c0d1114d0bc606882f09f9303447e44939818e24e23bac3cf0ee9249606b8924a12703340f544d18d0613426e3c1e11b8d0646165819090ab09cc42a43c181c60f027f9c0771fe5022601c80889e3b016478e46498c1a1922326c6750c9922560658894836707540d94e0385aa380a70ac1d51c292ea60768ba89797159c5e54c05806e301259cc0cb16711ede16387b68f63034c3d847a7805e1e9a429c56310a5415e11190569f0712447c1508d83b63cda78bc0371e2d3ae62b68eb8968b0d7c5a2476981c21da26f9c2e11be51f760f087dc813f015c04f47a1818a1e82437c1db10dd0bbe02082eea1130d7c722508385ba0302840c4f1195d41de08984e6a0eb12842c8506b8a421382833c39b10f5418e1698266a0bb009400c8244a0af0cdc13243c18782083a4a6c21904c91fce4a6816c83cb1e0c31d82c321f212ac25381e508de1fcc17e505583c21b142c344fb842e13ea822c04f023140c62b184e2a00f17a4803502fa05e)))) (q (q (ReplayFast.packedGroup 6 0x30643808413080201e428091f7004a41a40e78113037d25763328f3909c6445c0a8818c88bf117c764881700a61694339895d22060bf411f8021043236ec32d8f3919be174222fc67312ba0bf422f900520160ffc4c2445f8ce625749168a58849318ac124845e94b332c4881879b0ce6418452e864292bb48ec530879b0ce6257440b8ec907ce10342098cfd234e08fc010918914b21ac425c8fb51e21296652f8a5906ea412c3ef8ce5246e0e148284a59a0961f8452c9216956f1034247495d8f36257452f4a5d9bd6484a52ccab714ba29641bc8abc956f1de45cd8abf0ef20db455b913115692e6e5cd8ba322622e62662c69b21cd2986530879b14bd326e03e8f1c94c31e6c530910305fa2574890848b1d92448440b8411047e08642d28cc50c121b7a4aec95d0f360dd464d4a6b817e482a4aec95d14d647ba91cc6b1247148ee3cd8a60a473483432541e78c5601b40f3860ea42f485c521523786e62892911c36d173d47961b9836b06ea2892662d1d30dad326e64d8cc4942f17e42f08a168c9712fc32543e587ca119a89fc79b1831448640b906f1d91288e1b98a22a22f011c8f25103a206191a644cc8b0a22144c64485e31381426605f9098a2071e6c2b6856b220618fc5d7906f102d37ae90f8deaa2073b243cd863f175f483c4ff479b85fa19cc5d78567040a36ec0dd81bf0f3644fc6934baf85fa19cc5d7856b0d6e1ac48818309215a0ad403691210b0d440e2b581fd0f35092612491170546186244ac03b11291e6e33986b70cc63ce43cd85bc975f0bf43398baf24461adc91b8309215a440a91bc1fd0f3706ec0df80a10f35488e0fe9222a34f19ac10e91a6a44721c4911523583b241a2911c56d175e488c088823f005216a420b902ca44715845d782fd036e33f40ed906899fb009467e509780a640b279cc1bb037e01e405080f1227e01440368f1d87ae00aa5dccf1d1772144c5e94f1d8a22488a6bac4650b4e0f5c2de4a4b86f2292a5d7c63f1d92191c182863296ab2c2c1b68be8952b048400587708e9b03a409044f786120ae21c1c0cd03d10bf65aa867305fa15ac35b82ef031a3ce4339856b0d6e1ac40368cb1012e0f945e742fd85fa0e0c2b685bf009a47fa234c2db05350e0e76486730d6e198c83985bc83cf09240f342fd96aa0bbc33982fd0ace36ec1c1866320590a2e300828a85fb012c5aa82ef05fa0e0c2b68417005221c411f43839aea19cc35b818d1e7201b217ed18516aa0bbc339881705fa06d40d686b7031a1864358838b03260d6c562894d0a96185427b858703c20e0a17ec81716aa0bbc17e856d10e22eba17ed18500960ec431a86730d6e1ac4329818d0c3211a401e8a95047e0a7404b8309196218ac03686a5057a421c1de83cf0c2a06e488c909705fa039c78e874c952b028454a5233979e01b2870c3e308c92ebe0258a8901392dc65d7837321c12d765b8851516b948c605b858aa45f0d440a68358a45b1ac46dd522b826640746b1922985be098a913c1a9035a05b2912c67316bd33165d385e117312d56662804b244a2d5411f85a920592e5e6088381172d2a2606e8a88a44b4814662cb550b7d23ae2b088ea96bf1ac472c48eb898e061c2338558896b12d44758cc4957f0db455f4b5d96ba2d7c2888b64a3df25744ab4a6b8bc629aa8a2c69d241a19ba5acd1ef16b12cde1c28b3699370db48a249cd9936178c4e6520986de268a4c2cbcf1b75260e90489831309488e28a8bb2a4432bbc1b68bd2a43f02e405b83aaa43b48341a84a89a41e190a4aeca890bf225725aac2ef16aa013432380dd013a120418782d31d9e15b469b521b8d3e439a4aec5e112b92a2654485e512c54866533851114c5485e1b68a26a41b0c849064a8194de2a042878a78a42b077c0b54a4b86da292a830d0610d6d484e03686b6a42304ac0b2520f817218ca788c58309723c42906c3230055482e3198644a4130e241c6898ca40f0b841314b5596aa48161578646a0c341840364ff58cf23fd2788c5830ac215640c2858885db0b3417646df8cf21b7a5d6c0591e212d665d6838d16b148067e5858f1f2147fe20b85a70b752d56026809723fd2d4e5aa861716a547fe33985bb0cc6169c5a78416a3fb060c08581f1036d47e634f84c3064619ba8fbc56b1fe200ac08784e2a3b7476c1b5837312cd476e8ed8968a3eb2f0c1b68adea3e717844b551f1837e06f40f89068a21725fc4dbc373136d306660c837318fd2f6e8858af695f32be45ed4c7b812e211a627c133069d30b6336835096e731ec5b94c199832308c61a850f189d306661685130a223062884d10906e60dac5585109a2122b228f7c389070a2d1a57cc36d15f12ebe5d78acaa3db159c42c51eb81e603d433751e981f60d628f3d1230bea476a8f2c1fb00d5478e0ea858891e707ec47951d983a60eaa774d1d91f4209d477451af8d2646ba8f0c38512cd477e1b68c0ca3bb0db44d151db86da26328ecc27304fa3b9262fcc5f2015475662f848aa3a71a6c2e84cf38cf219f467943ad817202dc1d651d187aa10b28e7c5ed0bde179c4e44cdd896612c466e4c6d87de31b235ec7f70d7916d62da880ca39b14fc22849fb8be227ea8e5c68f2285472629e859a98db0fb463644b5896612d465e51c38ad6138a8dfc50b197146f681983ca9f0f) (ReplayFast.packedGroup 6 0x451a45ac46f011d22b602387d0914719cc33a87d091271ad42cd481b8ce619d449d8511127d0e3e35a88ac83eb140435a86730ce20e3c44988a312e227bc40d89e9020a14442f388cb13ce07d44f648a3914619c48658b0283eb49c40fa48a38a021ad433985110bea17bc6718ceb114622b63238d510b35224e3388675197232f21c7c501137a224c1c785130a2222b44de8673116a24cc0828977084a17544bc49338ce623342ea8425119d22d64b58105119122b635a908f0ce62704500842523690e3e4498501137a040c339867112fe20ac08288d3115a174c49986711056452c1c78646915b19c428089bd12fe0414469882b020619cc21289cb0a1e401c5038a1f03fe314a449c501115a26f42ec85ef0be217ac44981030ce2300c8a58647084a22d45938105128e24cc1c7c6b5071d300e3398671084a174a499c13103e224ca49bcb2706da300a449c1030ce22b7c4498c9f020a24dc629914b11e5314e35a8671037e0bbc0b68165026604c41b08b1fa066191a458c6230c8122b628089bd0d6a19cc33888ad0a26143c58f8d03020a423c4a148ad937a040c3398671115a2c7c6498105128619c43398501084a174c338867311622c7c27f893303fa314a499c6b5231e3dec0ed900e915b14044de81030d6a19cc33a851109fe22b4643893303fe06fc1778164915b14042f186730ce219d42128d010ba622b49388577201d26f633986710cea26f466b8cd10bc617e46664cd78ce219d42ec85ef0be2335c2128c78937b19cc338867513b627842f685d5137a10944ee4ccd8ce619d46398425199932e63398675197217bc4eb52718d6a49be104859a9e231ad432b8f110b09249606b8924a4db1a741ac4b4f8cea2d3a935c4f10dad0f8e1f185532021219e00d8866a4d315a420684e09bd737ac0154f33a41a3cca3e7c6730f9d079e15981e6a4cf033c13e863d2489315e10c8c568ea3493c13b87509d6719d43588eb2a31703a40e2918a98d301046345265a4660f5c0364f159d12158c28f8a1580a213823cbd02709621e5a504cf1514122852931c56b09cd41ae25b906a9ef71ad40dc4f15833e2852616c2cb04b1197e32f8c2c9e1f03140304d0d838e03540bc4d0b85ba0a6a50acf15032a3c3a504c19b1ef5174e5048d0d141a287c2e98a14846b28344bf823512c508be1178231163d282668592631416176c50452638baa179c5094d0b8bc617bc2fa8d0aa2eb01148ba4d0da4c6343c2ef8d0ca4c717642f58d14a4c317c4687524f8066493a92fc27d00c94976019805ea4b70b8c3175259804610623f4c35b0fd1495e076812096d7158c5b5525581da05f214ac2270529494e2ab888ea4a307140f447518ea20be2927c27700b94936017805ea227444c0f7524b81f604e2923c019248d294e1b68a52a493076c0c4507f8a6a166a492c2c320fe2492923c02708312fde0e28bf7023d491615e82fe8e671ccc37a5243808a40b4122488981aa2222920d05d027148fe11082d904c134066808ccd0a22343291ec3dd086148ee1708266a46f033c74b8060a45b109c906901ca42f12442534c9b8d62158442c479380a6326a3a9c5030f261d4c813504b8a0e412a1abc96106ae1eda106c0d7041905ce02a8172956f00c40758195019a05f455b805ea42711c47be520ba0ae10c48d58029068609928ffc0f721191c160188704a3ef033c03051ef8dce017a8acc56b02264562276c4b109d907a606681e92227444c02f4d9f9b3e0182825d04b1ade1f828f2d0ef00bd47262038816a33f17349034925858624928c4c565239145f63578d369fe707847f950ab86e642aa044c0c9011106ce06d81b2980b031c6024d818aba36028b9ccab00d907963a781e484a301641284ebf80b23afa142c057050945a60e2874ca28f10e401a805ea27f1ce4373805d000a0952708c0711c2144c60229048860f0c1c18080c08b5716ac21451218d2a189c363511780a2105a818c5352061440e1cf90e78d8e0f1c1e290cd85ae38021cfc39f073a0302853d1470c7d4186099852d02d1414605c862e9f6b02fc31741f58b3607d48074f1d80ee01f42464f1180f201f42ac4e8d826e0d526f5d20d2435337e170864098d3036404e4c198b4e10048164b73a3fe16fa5aed0a700d92afe335865d06a52ade85886e2930b08145ea445f96ba2dca17ec2fd157e15ac55b8abf130a205c200856b08be0bf43398c19157e15ac22f82fd022606f474689851d9208ec40b8413080200ac0c38abf2086160a25ec4b9097a41a260ccdbb0d623ce48b9846500d92e6e2d4823b0b752e5e8bd8ad30ba108a6114829a957f117c17e89851d9208ec55f82b50c8a2b4e311829a957f261440b8abf07fe117c17e884700fa3b2411d823d005647f46974abf930a205c22f8ec9047a21d24c2c2fd08be2afc15c82b50436261255fc45f060618cc31f4abd972e31a2530cbb714bb0db4569495da2e2257252dc5a90b75261615a895da19a0a6a3cdc69f233d1e3e15b82b906060a6a380c78f1681117e3cd8a5f0e02117c280910305fa19cc4c28dbb12ba19946ca498588be1e6c8f2898494b30dac5124985a13a144c52d47018f36440c22f87010a02306420691688e031c044c2845f0a02044c6b84985a27e117a380c79b08be1c048be8c188e031e6c22f910305fa)) (q (ReplayFast.packedGroup 6 0x376c2c784ac912f04a401983090ce206441b0832b108a054407880ef113a226c13d8896913b03440668e2a913719c40c8884502b2054409486b50ce619d43e3859b04f616cc4ed8a0d0a2228023e3c3090ce206441b0832b108a056407880ef0252382421f8ddf0f8e497244bcdff0f9a375a0c8c191003e34ba0c8c84501de03c46fb867320ba38fc0948025060607846e786510cb20d4c74c82611cb609b4109819091230334443d0150dce220e21f805e90f3467c31f4877865602b405181cd16763ad419d8e68907f19c4852483d81a2110c2558e3500bd207e71f8da3100307d432bc6710cea195c40085030a162bda400c6570ce220fc4e046578ce619c432b89c10a0e340c1198a068caf19cc33886750a06142c62941298616006440f806b061219cc82e801f0ce219d41818801018204a441e86570896113421283611c7e3a747548e5b0b6609bc4ed8a0d0a0e27a241ec63f0252009432886590eae21dc1a98155107921de00f895e8caf194432c865724da0d540ec815502012006181802504c60c2c00c881f00d619cc82e80e7004e007c32c88771c9a38cc226843101820e3c727813103aa07846e08e0f0b02339c72180d50b1e0cbc5fb8801170d21de181830b103e00941318027003e10c4060813103c220f40ed81551b9e396c74c8df7042609bc0c8481f903e353a431c37315ad207e40f801f1aa1207e40f8d2d061221cc195830b01ce18d442280ef01e2349469481c9023e1c5439b886290e719c41b08d4090c7042c43180d5095a163c6a981591a81218e01380190ce619d4237841d0136352423b8d1e908b0c2c41e483f8a0e2c5a41ec01f0cb2195c80781df03b60402419c473033e389a417ce291c3e0ada21fc833087e207c2198d4f1d7626f4414882f056d10fe21f881f1066353a41bc029003a392a419c81f08660c2c03580471d76207c21d8ecb02c23a9240fc4370866207c1778829088a3522414c04d1145207e21986b50ce619d41818829082a207c24582b707ae106c00d829a905f195432883d5114610ac00d8b96905311142208d491d7a058474e481f8d6a19cc33a841500a6122c1eb841a903b034492e91471c8d206640c827504de3b7a40ccf9904f63b922a0c541206d20460ed854f213520268d38240900f09bc13a8ee090030e141c48b3c831f161c0c780c0831303f40c447fd90023e5c3fe88011f2e3b72402c389166d200613c827b04de3b8a3fec2731db51d1e1bb836b121d18be60e837315b11776070854d808e01aa23fc47f0a9a223a041c0830363218c041836b06da20fa041cccd010505d62b381ff0f19020e738881f10621ffc3fe808302ea151c0d885dd017614fc29685848bbb19cc40b87e90e8e151c05d8021089610942ee919f20ce162a2eec01f0046132434e807700f60ad43f485a50ce602f405d807d002e3b3c2e885dd14ae18bc1a48e55078e165c2c247478176007c00b8e810896109409c85dd82d205ac46b8118836339c42ee88290bc622ca041c02101061ff43ff8539080e06c478e8451105e205c0aa866b245602ca041c747010639c42fa8017004208fc2ee88371031020e3a38d5502ea224420384e9010620223ffc0bd016a01dc03d831505691ff67388747112217d440c47479ce217e42f98828836314e46af8f1c82eb01dc00f801700f205d40d887470232221c4228e7106e60de44418833100620723a3ce6b02ea2114089906a836305d43a381b103fa1ff473d883d107d1ff603e8e6710d633ec5ae8d368e8f05d400f8017023239ac40241758ffa201c408874710ee21cc0ba837b0ffd05d60ba880090ef02ec05a880310e6083a3a3c55b00f201f42ac86570e8d2046408887380ee01e46e5484d909a141c28888a0909b226c285889c902339d41bd8810905f16f49218450900f2114835884510e646d2402c80706f621123fec07700f206dc3fe880510020ddc4174805900a0dec03b8079036e49ca402c07700f206dc1b9837b10091ff603b8079036e1ff4454884c8ffb39c403b8079036e17d43fe4837880e435a041c83710f2020c44b482f907e200c0bac37d105d020e03e807700f601e40418f1b1e1a11540ba8876a4e7200c3ffc3790ffd41ae1bd88069e3b101c0118817086135562b4840d1e3922a61bd8808903b22a42fa881c915f101c835488b8ac614c46aa48119ce221342fa8810903f222c40f85f5115d222e4458e71a4e639c23e1c4550f86152293bc07d00ee10142445275a1da409a0c7c6b1017601f403c818ea4e7008c939842b05ca10c2939c02324e210a481dc68f20751ff6408837b0ff949c634790e2907b0dac41e51b586e6220a7cbc27504fa09ec7cb518f9de216cc77e50cb8b12156c2ac48b7832e07aa43cc837116e0a0443c508f9af2122a680c029004e0c92675c56b22f9338e15b80dd0135300e3398c02997b32f457b49bd887e11144de8eba99af01ec03b82b5106133364018830997b0fbc5754cb9877a1f72643c0d1019e3a3a12bc21304da095a629ccd104662782601c2af04812d1e1b68b46964f033402f48c1833e23024f6c673008a091410d824105de1b5415a49c18ce619d466389d904662bba3b0c3070ec126f602988a29287084c49fc2bf04a924ee8878f169267120420e481b8ce619c440d89428e9b07343a648cb81a2) (q (ReplayFast.packedGroup 6 0xaac09480331b92367470b8891013d0f0619383090ce205fc1b0832b071e0aac094803300b6023c33a83c11052059444b81ad106e09ec4194837871e016c338830902fe0c9c09482ab06c20f0441481650cea023c44b81ad06560a7410a8877019a20da43bce211b7a0d8c6f24837871e016c338830902fe0c9c09482ab06c20f0441481650cea023c44b81ad065600cc41b8dd31bf609ec3e64837825208541c7805b0ce20c240bf832702ca19d40478897035a0d84195829d106e377c704836386c61c2241bc129042a0e3c02d832702ca19d40478897035a00cc14e88371b721edc3a190ef110520de0e3838f00b60c9c0b28675011e225c0c98129006620dc13d8898906f071c09483090ce205fc1b0832b0066163432b8887024920a6195813f0682364c6ce8da71b3203341638b3a87830c9c184867102fe0d84195838f055604a402d86b5020605941a083c10b3620021e0ce2f1cfe39a406682c516750c9e184867102fe0d841c780770ca219641858145064e07e47018e0a864f05fc3388309028a057c0a8836106560e3c155812906160a741938db51b3a362c32b82150782064c0d48d8f0e122ea438983690486369c19d8b5b1b310f061e090c10382074c6c781251b4e0d8e38691050f6d0c9e0bf8671061205140af836106560e3c155812900660154185829d100239fc6ef8073042a03a443b811f0e1a441400a8327078243040e98e090f6e3ad2193c3cd0ce619d40488097083a3af41e7912d1d8905fe33a808f071e0c9c1b182ab00ee04a4185830306120a7473982151b4620a40c981a903fe07c46fb880101d63aa40a388371d321edc0bf8960906f194432c83a504960d52414c327071e01dc185830303a219d4047838f064e0d8c185830900b605a42cc81d5041d0d8e0d78896864f04a413d8e1d019a04a41c782ab1ce60854019830b053a017437186eb0e221cdc11c8237105222740c98327035a37dc0e1837306c50c9e1938da2905318d423785b31d3a20dc7508ea50922129c2198828913b32a42d98e9c908310fc03148339be2372470b80cd0f990e3e0948033045a023c1858309056e10fc45180d100be1b84861838f1aee19c41b0883306563564420815f029a359404f8d5c908320cc6ac86b51b0e07d432b859b03fe19c41b0832b028a22746ae87091ac120ce338836106561ad40ac813f02a2361c6ae859b11ae35921c7c8a301a210fc094803300be1b8c887829d10822e04237847311660c24185843f053a1e9c0c988a301a204a4019805f0dc6443c5c088410dc2430c11682b7011e1ad4338867506c20cac1c788330232056409f815100a2166c7128ebd1bae235e32b88b5838a0492419c43f053a228c068884108e611bc094803300be1b8c8878b811b56461c6d6438f832611bc0cf819b071e20cc8c38e24871f01ec0af889d1c1207d41c78656913b01ec70381cf113922ce74e91871d41228e21f8129011e19d4184829d116622d408c801d00a2235c062884108de228a4dec9af12670dcc4bb48d78ce635f413d85b3135e23361bb88cc916b064c3d38d82916736c421f8129045a0adc047830b06120a7403d8d830f4e064c0cf819b1c56381470381cf1d4a227632886590ce20d840a28e0a825322743398cfb025122a606288409147119c76084751d75227644e82b700f604a244ec0770253354409448978092046241bc04d0ce619d444b481d88e22114300878124061172094c303061204a406680c51c1e237c6b24129887e04a4339867506060c2414e881d1c9a3aec46f82a900a6360c41b8eaf10812076094808f0cea0a7440e889d114638946be87a70326067c8228daa91470aa441b86b50ce619d414e8053083a11bc24588a310823592451c67300a619d41548837083a11bc047829d0c6a228c82288411ab200c402f86eb0e6e129c45080af1ac240442a38ab691471ad40dd88a183b6064244ec6751c1e391c6b487a70326067c6cb889b80a2046240ec1290ce619d41578e47009a207444bc3d71265207609482af1c8e0134707808f0ce619d431a8e49103a017c0188d970232025c1ea841c903b124437587371f924204727412986060c2414e863507ce00d440e8129055e393421c805f21de1bac3c18897108a392244bc2af00be1b840408e4d055638dc04786750c6a1cdc44b8cb108de3ae404a84ad094e0464846858d0926365c6f48e51066641541b48e42912f151c2ab8de9038619d402f8ab70dc21b9c6cb80810e32012408c8193111205f472780ed02823702094c29d06120c0c40e803507ce023c35a86750c6a123c0948d831ad210e4154883700be1bac39b88451afe11942a385571ac206ec0e18ab7208a3562422c471242d04a6047829d087e00d442281291c99211601a867500be1e9c3718193033e443c8228b811b61207601a8e0f1c56237c21c8d65025304a45c047c792f20db44ce41918ce60c2c69791fb00ee38b2094d1e50de1023e3398671061218d482e8129108a03bc078819106c205440ac832b011e393c6e08de91c1e1c2438a90150e6e1b9c72680cd0ce619d4221858f103a22d4256408f908a06440a88129113a19d43398897011e0064013841b0d6a21143388309032205640a8859b086611bc1b0832b01de04a407386350f8e497432b86e10dd6430c39b81231b7a) (ReplayFast.packedGroup 6 0x3bbc0e28eeb09fe42145ca89190a9e0d344008294907f17141398f070e7a1cfc42a8601107e3bfa439c211042e11a477a48559216210e2498f00908318e42e282730f7e01cc0068ef510aa0b6c14e82968f7f0afc02c87bf221a084410b829d05263bd241fc27308ff171405781c11e020f74655883f1df611fc6ec8ef51e0e1cf439b820d08de119a41fc1cb0aae3bb2355c7310f0d11fe30482e70c8a18e42ab8eed038607247778eeb09fe48f40a2814704121aac7818d711976287a1d9c001001a210a17bc5c103aa173477982bf04e6020c41f80c11e02037c76a844508fe3bfc17b83b288ff01d424891c085ef3c0406f8ed5088a173477982730b8207546ad8d5910823bec17b8eeb08fe0cbc77e8c2d209a2f9217bc42504e6170417b832b185a42d4370925e9083109406f86c51c2a11fc22843b383aa020c41f80c101be3b542e68ef304e60afc6ad8d590dae13fc27c8eeb106e171c8458efb07663be241fc5cd1de609cc15f85c105c60b743138efb1dea01cc10b8f070f7e1cf439b883f1e02124477f8ef90dae13fc0ad88371da920fe0ea8433084a16242c68f010c7a12442568eff107711bc896447f88fe356c6ac86b685ef04e417b80f90b8d20de8e28eea90671ae42c4482f84ee3bc2414c0cd028a3bba40fc1491df1206e31b8f009003022c0df47ed9a56190a27ac19106de0dd454d44ef941220ea22fcb8918aa0e045fe443f87122d441c68ba487130e241c28b3e86c713d4277866e86af13e427e9058864f2d6455e4237a41a358a0c8c37306f20db4521417f82fe3d1c23a8f0082ff11dc2388efe825303443f68844813f0b842e6838f011f1604319406380c6023c04f81291a59027e1848671013e0d840478e1d025307540c8409f813e023c32886590252056c0b081491b2638bc419835903c20642094c08f1c3a050c0478e1d0ca219641a981d30321027e0478155029e3872047c063011e19c433a830b061218d404f832b06c221cc0948043027a01ac08c81571b9e10cc0c9883f038a3a9406a858f11121ca439b84ab095a1244237912d1d4104a61848671013e0cac1b08da3053a04a46bb8c050de61c640cf806310e6078c35a86731d4a05fc6e7814b107e166c0fa881f111213ac0e0924082ff301437987190de243740cf80370ce219d40e29169123e2224275858d107e11342a24129861219c404f832b06c2368c031887303c61ad415782ef1c7e1e34400844d107d027e1848063025221cc04f817f06060c9c1318029085614b4218412982fe08dc04f8129247e0adc22682ee825305fc11b809f02c204a4328865906160c0c1a98363003601041318357056d0d8e0f186b500d61e34296863f12be07847884237808a0ee2094c09f00c6052c40d409f83c61ad42cd809f046e05fc094813d1d520d8c03383b9103d0d8e3388675196e117a094c1e30d6a166c04f823702fe023c32886590cea0c2c1848167008604641dc8e6706c60aac0d6812906a620fc7528e731bee3a642c7836916790d8e1dc882f056e08841abcad30c7d08de0f1843f02d5027e0bf81e300c6023c339867106120d841a0833b013e34940b28d4518ae34c411b882f064f097443c42378cea0a7415588971a7206b410a83631a51027e0aa817f061219c41b08341013e362c0e2833b1b4e36d40f1808f061636c441484eb024a1c3486e8191220a42c439281db1112363c0cb80ed1ab20aac02082371b3a08441ab409f82aa19c4184817f06c20cec1a0829d1066377c1938eb5013e0aac157870d1cfe393c88282150f6e2284704483383ea13ac414c38f0c7d0ee633983b8871f467c2e68029086105fe03186510cb219c4184829d02fe34d472d836102aa05241ac8d991b8a301c6b68ff30c7d05fe0bf838f087d206e0a68d40887f0c240318873025e06421c7c17f027a05246d181e302fe0c2409e814b112605241818ea903c61ad414e88011c7e237c15481bf1aee39cc0cf8c0510361bc489b870b0bb213ea150c15506a905fe32c8651061219c40bf82a106c20e3c1ac43c1803a10aa1c7c30b0c7e020c4af43279b0e377c6038db48543078c03186b50ca219641858309053a0d544398d771b9e301c6d1804302ae01ac754878d08963a942478e9d0b1e11dc5b4417f83c6018c35a86510cb20c24157817f06aa21cc71f82ef089a09bc3c68ea91312163c752417f8cb21944338830906c20d64185817e846f01dc35a804105de0554225802b1ef60f742438bc882ff01dc094c95f0c7d018e11b80cd02fe0c24338836100c60cf419d832b071e0aac0948033011e0a7421f925d0dc21b8c86190b50e220a8459d8257015a09b42e082130e1608e46e481250b6613ac4058e78854319d46e2809f0e1236646f681ad112d08de0bf83090ce20d84031833b064e0cac1c782ab025200cc70b8e1304da1c2c85a86e11081018e19383090ce205fc1b0832b025200cc1e0814d02b208dc7108d931b7a0734074811f202a1b9c21f827b00c508de414817f0782053411b8dd3019a04a410a829d087e4974370911d0f6e06440ed8db8846f03340948829042a05fc1e0815900660a744198da7058e10fc92e827b0dc21b8c88e871105420db411b4833819a04a4184867102fe0d841958033110e027a414c3090ce205fc1b083c1029a0564193832b071e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x294779808f10f23b52047cf01011e124477f8b5b1e0611349354b5b814a3bcc780808f03c23bec0ef8eeb065e075477781db1b86124477f81310b1e2e3c5fb871516b61cdc31a8989907612b2047cb871e0204c4047898917052d6e05b80bf07620edc18a8ef69313029477980591e0204c44c481c1059643e489b832f04b6003c142498980e22d6a0cccf01131204c606880d50331023e2e08f01014a3bcc05f89891daa221c77781310896113477e8f030b8a163c782808f1e020294779805903822e2491e8b970ee21dfc252846f0afa32c25cbc0a51de60b2c5c34b899e0202947798059038202fc77f817f079e12943c1877f0ed61dc490982c5057e3bc477a8dfd1ded04c64438eef014a3bcc2178d7909d63bfc03a81311dd63afc5c3c1e11df5023e03a8eff011e48f25c1c1df1dd52da686e872511120ddc0f74b3f903e3b52528d06d00c9088e162822293130294779887984ea029477981c103be07847758ec71df50ac606980cf03333bbc4438ed4814b077c0cc80a4844b228477d419991060662111cef722e23bd20ccc199110e3bbc111816706760d6c77d809f233e3c1443c8ef70c720edc32289b48333221c7778223247e3bd40f081db1df63bb40db836903322312111c2231dd6207c5b4422384460ac45b44223a47e3bd403980bf04c2088c11280290036099c02b80b71ab635645b4888700d63bbc21985cd13122cfc7828f031e023bec16484930c6e03542c78a511a190ac615880b704ba046c43c8ef704f23bc4022834b048a16942259242856302dc05f8a7104c6099c77882791df23bdc1ad82b1061d2da60ef80a583aa3bac0528eee83bb158c27340a59daa02947828b6904f607747784b69814a3c145b4832b0b9a48ea5b4ced5019a2da477880330f9a2d6a5b4c0a503ba3c12052ced5019a02945adc1db1dd920fe3dc8773a47e01cc77a41dd817e173453840a580e2029476a8d5b1ab20774014821906ae3bc4218827b0b9e1ee482c849507c63bfa0eec0a51daa210c0768071038202fc3b940a5817e3b5405282c9059e0b0c77a8efb1dee08840ee81d91dd63bb48b88ef1006609ec87287cc8fd7020c0608dd905be0b5477a8ef31dee01cc10b87eb019e38e441f8b59888a3c0259fc2df00421262437c2c91e0a0af477b85cd10dd2cf60ee8138967748fc77a4b37839a276a43cc88701c20b4c1318b3700d621e4226816690f30384169835b10f20c5259bc2d31df20cec0238efd02c23c0c21d8efb008a435c8c780e106b6019c18a8c1b22f232541c28bba83a3038c0e84ad389220f3c22e4905920a04923f5c0830b8a1fac78242d99e0205e616c8ef500e60b4c77b82e11e0a015c15d80bf01ae124c31d817923061cfc858861d0c3e180435c8eff0b16151c2ab8eed1b860da40c0487d9e0a18ec24980d70b820aec2758425166e3bac02b81cd10fa3bcc16c8ef51c321cc430e86011dfe2b4c655487d839a015c197887d21f2449489b800f04b521f6005800d10f92cde2138b8295a72af427584ff1dd617042ab8eed15a63bdc15d8b371e012b4e15d82d305aa3bcc77d8217065e2b4a59bc0d71c212b4e12d909110c92af64218f0485db12541764aa38c7a3c0254dd04d00c121be06180e11daa3c040718eef10de3bcc05c82630186038476a8f0101c63bbc4378ef30052356c6ac8357086121be03981c5058a09b459d87b91d8e0cac2498ef91df63c14408c3bb0fb91f5e29684ff02c91d4615e829f0fae1d422a7d0cb0b1506ae8bd8ef3057e078416d8d5b1ab20ebc3628f05202e153c4089069210a06ac5ea8ff901ce3bac7778585196213ac77f8075092a3cd2143c86f03c2376406182db1ab635641438ef701c245c476a8ef115363bcc59d832b148e3be254dd23f1c521a741a385c90cdd2a5677c90871de10a1e0f08dd9050e3bfc2ab90fc850f07846ec82db050e3c0c278842900520a6a143c057050e064c8634a438f061dfc86e8a94941f03840604a09838e0b043b849db80e60b1c87c49c1938205344ed8a01828a3be24f4c0a7015e12442498eff1e0a01f491e90cd05ee3bda0a6c14d1df127067808149026612442498eff1e0a01f41ee923d0dae270434e85cd00ce48724edced502da0d0477982751daa04cc19580a71e06356c6ac816d068a0ce419e8efb1e02110c03291ab0dc2170485a8c2c938301f42498f0507ba10a4034895e8ed30f6c551472f8c7a2112395c81f1dd50e262498f048563088410c82b6813f008410c8ef1045a088400d806b044a112c2de918f0562092c77e803f1ab2356c014822313123bd4108809f053a08e4395872f223a1c641c481d3039e3bec3db8eec871307047808f0300523bbc06a858f140207bc2bb857903c210c45078efb04ba0e2204fc2190442006c778822d00d6089422585bd231e0ac43b4809f0c7d0ac677a8ef11dee0ac414f89da845b08941108ef5045a038477b82b1053e270422585bd231e276e13c895a938300a46ad8d5906ae10a24c4c44d06c610a24b0c0d100c1242e39d851a91af035c31e84aa91670a7c13582fa91470d0477c48a186763be244ec3cf1dfa2266225854c912701cc78548919dea239c776488782b63be2441c1611df1215642a8ef51e0e1cf439f861d0c023bfc43bc557195521560f08d5b1ab20b6c6ec80df10de) (ReplayFast.packedGroup 6 0x220c0b7c00504a503fe21980f71dd6009c0478d5b1ab20a3477d82d1014602bc0e281c903023bbc7768ef7110e03f407f8ed502de3bcc13882ed08620bac2e38df905e71fac78242ed81ee3bac07384eb02450bae0c08ef7044a009c0478d5b1ab210c42e085c704b23c1439e863b0e6e1cfc255861f0b1a20ca0b7c2df02dd0b4607b8eeb01ce047a146c0f71dd6039c0e6811e83a309d41d987bc830303dc77580e703020b5c16982d505a23c147798efb1dea171427d82430e262e3a0c0c0f71dd60894073801f011e030450780c301c63c0476a8eef038a047c142901500021b9c521416f803e023c06080f71dd600946ad8d59038a07247778eed0dee03f42e78262824f01cc07b8eeb044a039c01281cd02de3bdc0938ef305a6060414281cb90862e24782418185a60094872412781ee3bac197821702de3bdc0e6807300ae08940738027003e049c3a1875d21f20a3c1ca861b1e0a0b5c1458ed502e3301c845416f81ee3bac0e6807300ae0894073802703023bfc0b78ef3065e049c87c84911e0105be6ac8d5b02de3bb407e80ff0b9e060477f8073004e0094218842b08fe13ac219849502e23c141958df282e303dc77581cd044a039c179870d0e26405488281710dce0e441ca8bff1dde221c76a81cb051e0a3400282eb00c1072e35c861b1ace3c120c0c16f10ee3bb2093d0dd226e049c3f784fa82df03dc77581cd01ce072c0c08547170e039c07b8eeb039a072c0c0822500e6151c0b78ef3065e085c02b802703a210c4275912510ca115c5a141d18b820bb427d8f050e720bdc8d08bff1ddd05be039822501ee3bac0e6805702de0da423590151c321cc4013802503a23c1423f85c119563bfc31c86010c3911fe07b8eeb039a08940738027004a10c42759125065609920e8c2e10b9a07421b4c0f7004e00941b48df30b9a0c8c810843086d33c1424a8b86839703dc77581cd00e6015c112871b20f2437423581cb1de60da41708abc86d303dc7758027004a0744134c5cd157907461348431065613ac43241cb8e3e05c483d871b226e085c19787b704a60bac38740f7804e2fdc07b8f0501f603e46ad8d590b8d03de0e8847f1dee0b441698ef51de60da439a80f70b822cfc78340f786d2074423f8ef705a63bcc02c80f71dda072c0388225172e460c40f8ef910523b521b4c0f71dda074423f8ef705aa3bec1688ef506d20b4c7798217039608940738027220a42c414781810c0230b223fc0fb01f2009c0128d5b1ab211fc77985cf086204dc132447f84e611fa2a7c4471e0511fe42180590562072c0e880f71dda01c411291770db211fc77d854f1daa221c77786390f61153e0e580f71dda01c4112802709fe10c421485c10866470223fc0b9103e11fc76a41cb83a202e407b8eed003e02bc0e181cb1dde3bec4af88871c060b7c7828ed51dee3bcc138847f811e1faa0e8c027003e228c7798c5318ae3c142a78eff10e63bbc0e88ef70e8a13fc214843308fd1d1600f808f018221cc7778df918ae3c140e88ef70c76124c62980c30e8a3bec4518ef301ee3bb403887cb0f7d21ce62b8f05108603dc77681c30f96314c00f808f0182030c4518ef3044a00944498ba88f97315c78288a30b8a3bca2a7c54f0d72315c782849518a61d1477d88a31de608940138c6b0862170440d861f0f9644dc439825498d703dc07c90228a9f023c3a28efb0a9e04dc1d7454f88a6023c07b80fb0a9d315e62b87451df603ec07c8d5b1ab2171c82f4c578e8a1b1477d4c53803e228c602cc071de52cfe13a8b3e8e8b1d1407d80f91ab635642e38c04985b151c8088efe980f023c13982751dee283c76a4c05804e2fde27f84308e8b1d145eac1311e012ea614d8ef48e8b3c144518ef30b8a1d125cbc0f901ee125477f902324791d1607b8eed0396228c7798059044a009414d8ef5042e0da43a287b71df20a740a48ed51086224c1368cfd1de11d16038822501ce1d1488290792306060424a8547170f32ac77f48a391462e1a2e7c5c90b9e19ba5c3c02504c108965c382bb004a09845c38b971e0a0b3c1124b97970e0aec0128b898b9a098a5c3cef3058a3bd415d802505352e0e34e825d0ba1276e0e690ef00ae04c44ed8ef50dc2002c3b882cb1de617347144b5b839a015c098898916b61b8487790c3024a047c275800b120a0e3c7824b5b8262290e222805e9313073402b81310002000c019811f1de2437470f85cd1e0a241624982cf21f1220e13891f690f310cc2c781310c7a262236ac1311dfe05fc24884a48517023c16b8083141d0a1e164828a814b02941ee8eff07aa3bf41e68f01091205fc24888831e0210dc09888871dde3c0c2c784a50f061dac7be8ef10daa3bdc31e864718d502964438eef085610a427584f109fe3c0c77580a51de61734782808304de3c040ccc493033109be04782bb05860a1a0ccc1c500ae04c42c786370882290c25540a584de3c044438eef011e020c052819905760afc143ca0f1ded066621585c1085213ac27f8eeb038a066477d81311126384477a82871dd909be78088871dde10a427f8eeb038a13ac21585c1011e02c42498f05014a066477d86c505c6433c4824199865e3edc61640a584de09cc77886d51ded023e0cc8ed5011e10cc78080b71df20584781854d086a3bf2047cf010262)) (q (ReplayFast.packedGroup 6 0x43bc12d8efd07aa10ac134c09f1daa05bc0bc8ef3086609a212dc03508722582125c1c51ddd090e780816f02f23bcc15f82b1013e3b541388243044a3bec24984911e0a3bfc03e895e8487029404789c109fe04e20bcc17904860b84782816f1e0218ec173809f1daa191413e8445139105e61218f0105be3bec04f8ed5014a023c17585c1084a097c09c8eeb039a05e2121c08f010603020b7c16f1ded04a601a8439025105fe21c817f02520f3c4b0860b0dc21d9422e417784da084c019896104721c9c374416f813e3b540bb85c102de05dc041808f0b8a4034782422d80662a6a0bbc083013e3b54047817704ea090a0bbc09f1daa023c0bb8ef323f63bd45ea8f07216a1b84032809f16b23b520ccd0811e0505de041808f049505be1768ef282634164131410789fe3baa04fc199013e3c141458ef70106221c777808f01820aec17082dd05c63bcc77a8efb04e6085c08385c104aa44dc3a78aa30f61041e4438eef013e3c141718efb038e0b7477a807305163bdc1708ef304e6016415d82b11e0218f43d8874f0e9644dc3b8870b09220cbc77f8eeb07ba2fda04fc083014a027c2e085c51de638a477a8f010262124c31b816f1de2011410c8a71005602e41e683d507ba041c77e8eff086620720b7c09f0b8a3bcc2e0816f017208b4131416f813e17047808637092604c42e28ef31c523bd41648083110e3bbc047810708661134781858f09561e1c36c824b1dee09e414f82fa820f0f04035409f8106029404f81071dee09cc13c8ef31de2011410c802b07aa0f849214107810609bc4438eef011e03848fd8a0f04963bd416a8ef300e6085c40f8efb00b23bac0e3832f1e02096c09891371209027e041808f020e3bcc04f8ef701c2092a04fc1071de6027c4438eef02de3bec0e383b71e02124c31c82e70c123c043228827104a2492083c08304de221c7778107015e071c0e18efb1dda206c42a4107810609bc4438eef020e3bdc158863902ee1ec477d8843108105de02c8083014a1d3c3a5913719fe095445f8eff04223bc41ee80450055041e041826f011e03848fd8a0f1dea0b5477d8107065e1caa083cf070e6a480c07080a5011e041c147817706810a3e7838735220a085c1c2828f0c362f544494107814a023c08383419dda41a42a385571dfe125444e846085ef0b5c50742eb85da0bdc78184431ab6356477b8341086213ac27f83571dd60bac37090c304ca098c19582df024a073477d434185ee3c0c221813100520f341ea83dd1dfa3bfc2488e29240e3bd4782863b10390bde840844509e23bf491e80351dfe0bb477b827d0c7a04a2176d0631e020b6677c828d86560d0419d8eeb16b63bea134c27105621f4a112ceeb039a20da0d5ce071dd9049e16981268303155c808416f85be049e450826081ff1b1491840f787621f72052c0a51daa05bc2e080ff065603dc7758225004e007c0938ef3065e3bec77c8181014607140e48eef1dda0ef44738e031dea3bdc10b827104aa42d43708065086610a4278854e8303049c77980f71dd603fc1978efb044a05bc2e08181014a3b540d5832b011e3be41348a471ded09a607b8eeb014a3b540c0816f0b8208940738027056209c489f9015024213ac2148433076647020d5c2d505b63bdc77a82b104e2224a093c0a51daa06040b780ff065603dc7758057004a17343ab923f04c23c1477b8ef505be18e4158827d1df607340938e1907021b6492240a582de170407f832b01ee3bac01288871dde07140d58efb065e3bcc0528261084a0b620d5c0a501ee3bac4438eef038a060400f808f00d23c04060813105c60b5416f8f051dee210477941818356060477d41ab82de03fc07b8eeb065e06aa0c0c1811daa007c047819901820b8c55e419980d202920c0c18101fe0cac00f8025011e066405c827d04ea3bdc121c24b1de5066613081988303060405380af02de170407b8eeb044a039c0138065086610a42758121202a44fc0d5c2691de5060602d80af01fe0cac07b8eeb01ce1b8486190b5024213ac7808491092627a477f8f05051a3bcc197827503023bec77c881101c906060b785c101fe03dc775808f065e3c1c77d8dd91de905be7808027085603fc19580f71dd6089400f818102de07140e681c91dde3bec7768e031dee06ac1218ef485a300d40988129094e3bfc237874884873b54098843324be18f413e86e90db23c9c933416f804e10c407b81811daa04c4215843309d63bac11280e7024205bc6f190151dfe1b9c1468065033309d47794181804e10c42788f03085610cc27580f71dd60894073888708963bbc77e81c50b1e06640908f050e2a0a2c39b8ef710f21b520b7c027085610cc21884eb01ee3bac11280e70242366c80a800123dd03fe780802701fe10ac2e08429044a04c42788f03014a3b540b782ed08863bdc38990150302090c3738ef300be001412d416f804e03fc21484f11e060bb480a84430dce0baa07fc43301fe405437382d11daa05bc77981811dee0bae158925e851b03dc01284931e0a37cc191887707c604020c0c02503020b4c0e5416f85a23b5407f90150dce1c4c1218433044a0a340b78ef7014e0602168c0ff0e2a1cdc2198887089611347778f011dfa3c0c2c786d510f23bdc0c0828b071105be219822504ea05bc030428d84e2) (q (ReplayFast.packedGroup 6 0xc4414e8213015200cc11c82cd1e0a463c408814d1dd6027c76a8107018605c477882e90dc242d4861800505963bec0568d5b1ab20cac19f8335024a095c1ed87ee82f3027c76a8107018605c477882e90dd61cdc00282c51dea0b2c77d82cd1e0a3c0415f8ef70162023c6ad8d590c6a0c2c37d84450956163440886c520aa162419a864a82e3001415f82228153041c05c80b5180a001404f8ed501523bec1608ef71e020b6412c400d820e038c005cef7000a0b0477d82bd1dea0b0c78282bf1de622847f74005829a041c061809f1daa00140b8800b033237e4249800d1e0a3bcc1128ef919723bea005c1791dee027c76a827100163bca0ccc09f02f20394083400b82f23bdc002809f1daa002c417417982e20014057814d1dd6041c06180b9016a027c76a88431e023c140068ef31df2204477d8c071d8d05c600280af029a3bac08380c3017202d404f8ed5065605e40b88ef282f33c04006c09f1daa124c78285cd05d5002e10c81070172072a002c00b000a3bcc00680a99142027c76a8a7f03a100360a68eeb0152092c054800b000a3bcc0068347020e37e40a68eeb03923bb404f8ed51ab6356417586f70b9d003608380a9029a3bac0e48eed00160014779800d04d23bdc06180b9013e3b54052808f02f23bd43a88a9482f3381c10088e681530014779800d029a3bac08380c3013e3b5402a90b3000600cc1428ef1065605e2006c0a5011e356c6ac807500e23bfc77690690aa21ada002c00b029a3bac04f8ed5014a00340cc8ef1000a1b9c38c8ef901520ec41de8eef038a0e0c3dc819300e206aa054c09f1daa023c0cc8ef10426041c06180b90016003400286e1216a094c195826f1dee1d4477a8255029a3bac05488e704a207247764199801a002c0a68eeb020e030c04f8ed504de3bdc0cc83b1000a1b9c374828d0e321b6477782f9038a0df41c14005801a041c061809f1daa0174145800100090a361de8ef8833309bc77b800d001602a4002828b0dc21bac85a8737020e053477581c51dde37e40e48eed001a02d404f8ed5014a356c6ac86f703320a3477e863d05a10a3602983d500560844809825509fa17044054199820e053477581c51dde37e404f8ed508720662145c107029a3bac0e28eef1bf2030c04f8ed5228e01940cccefd08860662002c26f1dee00340a68eeb020e030c04f8ed500aa1dc487c90b3175a1b8489b800509d6019412a84330b8210ba054c14d1dd6041c061809f1daa01cc03880a91dea3bb4798908a84df0034005814d1dd6041c061809f1daa038c77781c521163be419583bb04d201cc038889084d30534775810701c63bbc0e28f010186027c76a80550ee242cc3708003006a21746cd8efd1e0613ac657400d820e02e405a8c068017053477581070186027c76a8efb039a002c5f78ef280170534775809f1daa041c0068ef701c63bbc005824d1de220fc12cc09f1daa09340e8c27b1de10036005809f1daa003413b827103a23bc410c8ef2801b041c061809f1daa05347758efb039a00347638ef2801b002c04f8ed5001a00cc77881798432041c0b7c0b904c100360a68eeb1df6073404f8ed500aa041c06190b300163bec0a68eeb020e02e40398001001a3bd40b78ef1043607440bc86e1216a096453e8ef284b30cbc12941d1820e02e404f8ed504e209847794179820e030c04f805d1da905be005814d1dd63bec04f8ed504ee05bc779832f102505be3b9800b9df605bc77981d104b23bf478080a500e63bd411080751dfe041c3c98ef100160cac0a68eeb039a030c04f8ed502f23bdc08f906d249d09660e8800b00020cac0a68eeb039a041c061809f1daa3c0421c8e2300bd07460a68eeb039a041c061809f1daa01543b886e11e0205e40e88ef717ca3bf20e8c14d1dd6073404f8ed5020e030c05a80a51ab635640bc8ef71df20cdc1a1817f1de200cc13b844502e505fe10c876882f3027c16c8ed482df05347758efb039a041c061809f17de3b520a6c4ff029a3c0478180a5011e04e44e0832b020e030c04f8ed51ab63564221816f1dee038c777816d051a0cf41a283391de63bec8d582cb038e17040e8416f813e041c1738a0101c9041e04f8ed502de05e4779827104d205fc77581cd1df6023c0e48eed00f2257c7828f010c76376477a8107057e0ac413786e10dd242d436c8f0705f622cc2e0829d1de2090e838843082ff041c780824302de05e477982bf013e3b5413880a5011e04e4195826f0dc242d4385825304b23bd400285c100f648f440580c11dfe3bf416e817f1e0909be0838f01013e3b540b781791de609c4158825b00ca3bf421990d0820f041c77d82690486027c76a816f02f23bcc138808f09fe3bac0e48eed00f2257c179410784d2073408342699e02090c0b781791de60afc04f8ed504e20ac4047826f1dea09a477e80350872096c0b983b30dc201d400685c1216a3bfc6bc923d04a6376477d832f1df23bac0a287d684d309bc77a807b1e02090c0b781791de60afc04f8ed504e20ac402a808f07aa09a487c80751dfe37640608efb05ba3c1414585c110fa0ecc147c4330dad0a2e0bc8ef30b8a2122134c26f1dea01ec780816f011e09a42158dd9018210a477d82dd10f909be780824302de05e477982bf013e3b5413882b100aa01cc44990f90b82) (ReplayFast.packedGroup 6 0x3d607a8a57048921be07a904490cb168c30587c290bb411444d85bc890b1214654485580960912425c37106da23fa424c20901c9210e65d8d0919e2140c66d484194a2048241fc83f1eb2070c7a9483f839207147bf483780c21c6c01880048e5f035c21b872e906701ec841482f819e09f474b8be4905320a446985d5119d20a62ec85ef128d144e289851114cd05be0b7806a904f0dec1bc913c904b3fac31c8fc4903f06dc54b81d6885b01cc15e90f887c310b41f0481b8f6e2e6c356481389163da4243436586460d92408c1db2135203e25b852520e61382403c4b7024e149408683d509c120064028bc48ff3037c1a547cb8f962b642fc89788fdf14b40b247eb90f6481c6734017802e49623ebc9350bc623223e9c5e313511f361b081668f97178c8f947c18f7e05921d5c3ab05aa44aa3dbc7b720591efe013801d02311ef63358669026e04023dcc7b90bde17e460d47b9a2c226ba3dbcd33047a16fa3cccb9b22a51e4e48587148ea302f409985290e223a243a7815107aa1d423b9c0bd0ea348343a8475d9db205247ab4755a04a226a3a8c69f217e08da3a7c4b71b29117e1db8f6c85972fd41b58c50858f0b2c1638f9e83b307640c4443f887e117a3a5d0c906da0dec490474581f22cf23a1d2490ab119e633f867916f11cfe24e81708e7b149429c8428821b043408a802a8e7304ac79944fb838613ea39ac1c3156d1aee34186ba8e67033c92f420d89260832395c47115a51186222846088d714e4235424b8caa092a111c35d04450bde03e82f689eb0a7427a47278ad246ea124d0ad04911c7e062924c8e3700bc78742518a42357a0e7c1af04a1069e0d381ce8e2312dc78a41d783ae4212387c6af0d6232ac92d806c83cb034c0f2470b843625722f4c5e913f5192e358864a8b5b0c842d646fb8bda44a237bc6d709151b5606d8ca88d53036c79e41798aae05e22a8c04f209113ee06388b6891b0b4c70042858392495a132c26504c60cac15d828488ff0abc04744638aca166a230c03304f6258216ec2dd1a21092e32e866b0cc6092a087c117021e3de222bc2df04cd0d1e832834708c62caa1a3c55115fe0d1c59684571652123427d434788fe2ba42308b1308ae2ca425086a908c62cac346855115fe16443da916f068e35ec5798543229a2b6a354c46316561a3488f447f88c62cac33886af08fe3fe447d45518aa2118e22b8462861b0c34323461b8d5e2d3a19bc309066e13da2a8d0891655153e405845089f7465c56d448d88c22c4c251835f091a1fe48698869164512362308b130a121f02235c1150812139222bc87108ad118627d8b2b08c22ca424684fb16561184594914308d514ce1fc84e089f71184231448d8d1e25ec2ef8b2288d711ac56d447f86e22ab2235c5f712f5118e59485f512f5118631f84611656182423584630a0211fc23084fb165511ae30484611656158c2b38af308d62bfc283848d09f718848a88b22891b2cac23fc6df165911ae42585770c8e40cc85e44638b36082c0ff90bc88c3149c57f84610a6614f45798adb08c645e431f8b2d0c1211ac3c590df205243b458d446b8d063772231caff08c214cc57984b10a7a2b6c2808b23209e1e648b7914d15d218fc2ca884b214e191c2b985791a5603748ea446188c23a1c59644618dca1ae48534457a1e228da216c42d1a2a185c68c442d8c1a184c68943e19a2e34743058d1a87b7157c23183ff09190f0607c83248767101481643959aa2191a1c8c56909c10e2603990a8870748047e6436999fa41121abc5a522b504c61a9835505be04c21a3c68d16890d161b68a5486531d541944343989e416c903403b80760fc4399808686830d74722433f82560d6219ec1df0b110cde120918d04890ba681e836085930b8c36282c903c206ec174833500f246f41ad83ae866b1b1492d432f86da2682188c36d13350bce8ef8b2e85db2cc41b68c0e85d72f041b68adc85d30b8c36290ae85b31b1482f42d1838a07aa164c5610ace4152162c66b06460c848a942b18b0234aa146c4050b7d0a2e145828d13a10aa65a68428853f2b5c149cacd07de2b3a146c9cf05160fa44e1428b9376273a137c48f0abe4044244426987020e3461242599112203c41a41d383a6083c05c83a484af02d405d820e84a703c40c541cf81e2073c0c5425181b60936024809a84972d3421642398076031c0cb8def02f908964038ee704f63e6a111c5430d261aa2110cbeb1619074619b825d210e499490d876883970f5c80841ab8ac6166a0ccc07d0dfd05e60ed858482e311547898856829b49bc06041278a4a3532083c65d1a8d02b62f789e68153042c3b740a586de2a9a04fc1e10b11023e06e804b013a3fe45ef405d9ea2065c784400d8432387c12091a5102d002e2448cab0abe123a002c00d065605c4779814d1dd60014083800b049a3bc44378b3a801b002c0b88ef3000a0534775810700ba3bec0068ef510de3bc410c8126801b017477d81711de602a40a68eeb013e3b54006810701860294047822102f23bb43e6802d00663bc4154823e80bb041c78081711de602a40a68eeb013e3b5400280b1015a030c16789891e0a017437089db1d8505e6703829320d2158440041719df2027c76a8107018605c477882e90dc61c4400282bf1dee0b2c77d83bb02f2)))) (q (q (ReplayFast.packedGroup 6 0x205629f8dae900b20145fc8b1c8c4f189c06048058bea1a844cd836d0b251d6e1cd875a90031a748b147f186ee2502260c4c11f0d1f663c491f48f8b0dfc3f847898f8a24142f787888f8b23dc5dd47c3812e15b40dd42698f862d2c3e1826917311f0e4008381100a2d9a3d7c5e319191eb6537837915bd0a0614090948eb71a641ad90e68d8f18b43634747896e3e1a303c36d131d170e2e1860708e611c479046079fa211dc79145c39e4a3f5c23a8fd285031abc5a782808ae73404154431d8e8e249c1bd8ab485030a042b9429f95b20dec49a428185020a7c2b089a8853f0c74303829f0b861eb43ad429f853e15ce303831c853f0a042bd8281063a15cc28685450ac2105480b8ebd06da0a7a3adc75b0639170e2e1919908bd170e22f831d050219c4357836b06e23964493431d93822eec47b8bc285031b3414085c30f5a181c14085c3063a1eb63578ff90ca2018c46d881504360a6c68582db0d8d1b363ad86cc8f130db44b5475b86de0db451446cd948a0de454e45c388be19c414086af1ff2170c303c36d11d9170e35786711ff20c76487837b15390a5e04b82b685030a048cc896112ba0a0455c82971312279c60f4297976e279c5df4281924a26cc20a87d9128e181c2e1862119620a04690897a85031884366862109660a0464e84550a921ebc690875b13950a0625983ef0dfa0e7431090670bde348414b89c708aa16842a48fb90f5a0a04520831d0cfe1e222e1c6070b8632142ea8c828b87181c2e18c790baa31d2366c36f1a42298a2e1c4b30cf6327464c85a10d9a18242e190671a422d94537831d0f8a39b2366c5a10f8519ee2f785d51389181e6408c73191e181c6468621139d181e22a84b31926168c33d87c30c12419c5b0831d0d9a1d6c30382811375273e1b789bb9a4229a24a3c7d91366251c8bc89ba939739b453749bb86d6308c2ea8c1c928f251c3eccbbb17662edc5e183ef09662efc22a89bb0fb126ce49289cb14ba117c4e789db13ce26cc4e549e788aa0fbc2598e870a021f6640687d90f15276e4e589d186da0d1a4e7c90513972eec5e085eb131d27068cc909c93772ecc5dc85070aea2ed24d9c36d159d26a6357885892c325845d8498986d6305a4aec95d176525ee1b78a6490f321e45dd496186d6304a4aec36b1829251e1b58c1a924b2ec41b68acc92172eec482c36d15ad23ee63c8c6d192523de2f7898e87fb0ff41c8461f812e236c181830b0ada1dbc30f81bc91eb038c86a426b84d634d2473c55d1ad514ae2958e8691c303b42a3817c91b7025c15c48a191c223dc5194891840e0f2a43cc36f14d121de33a91eb09b215423e9c5a9043216ea158c2b10f7b0e7c5c847b794ea29ec2838a768e27010c035470d8c6e18f47e346ab96922f2230fc07921b1173e14f8af107d22b9a2e4c55b0ac6132222fc45f239e406c64885f91415117e22f8c9f24c2287a22fd007203617ac4e543f586f6236a176c4e30d66173a0b7cec9083501ce0228219077201cc035816f016a02e4538869d0b9222741ea920d005610a409581d109ca29b411b42c38aa64382039c07302aa117c08d844b043222844a692291209099643986ab09260b0c31d861e80e7117c08d844b043222844a6922900e6058448240739142253410c9207245221ec03941e589260792039c7d310f2086445092071c5225340228263048a16c415d80bd065648a47bb845f0236112c21984eb047e0a74111890524861edc473815b0f7a039c43b81230e1a1c4c38b86d905da0fd44488fbf1f1e3ecc7e181cd01aa01cc248826487eb3f8c7a58fe7007a13341e783f49123035c31e82fb1216178c17948798fa62244450894d008a08641318245047e13ac71482bb017a0cac9148f7708be046c2258223120a490c3db88e702b61ef41f0887710f223ec7e28f8d0926035447a48fb8c72286445bc5e312152246450894d008a08641318245047e13ac90380bd24523ddc22f844b1f8e3f7c7f28f4d0e9a1c5439b842124861edc7f587bd0e5e06047f447d3843222844a680452452117c08d844b07722414921866324151e6e4ea8cb30bd632b233cc67d0cf11d761c68baa89cb1e6c6f5445f8896086422f889d043201144a682630256091405e8d332485117e225821911422534914845f02aa241222fc8a1129a088c10c920724523ddc47d844b120a056c1ad8161248619a427287d3124a117c7958f2d076e3ca222fc05b089623ec45082191eee25341118045048a48a4482835b02c2490c33484e5240e056c3e9892520ae098c05e823f0f6e04042d38e29116e18e44a3875d099a117c7aa475d91221d724a3ccd521ee336a45bcf651ebe13347b181810c6e22dc66c4925924a316c4d885f518b1249649285e318ca182c6304925936a182c4d947d39eea3dcc7ac8f711ece3cbc1db84cd185e1f4c61a42ed87c224944a382ed0c2e2a3a4a3c5f50c26182c50e4925921624862fa87c6921730041b68b24920b2afc92148fb8896086444e88e78432234e7bb92070c89232608684e4917f064c84648b79eba3d9c3008f60898f1ac433784c5898e131401548b38a22277a451cb9318ca0e0460648a18896086444ec045048a169492148938c6e210a448c3b71edd221e580904b166121f6283851113cd21e603980751f7521ce249863b0955) (ReplayFast.packedGroup 6 0x166c280851f24621ac425c86df14ae08da448c01908261354273cc190ce6020c81686690cc61974273436383e604c43668891214e07cc2d2836303e60f5440b4891a14e191c1848673102e3b241ff8ff7112248ca366c9530bf21b32467c1e10b0d13a6699902c87b3101c27443bf92a606446384353880e14e41a9433d85a60aca12fc0ab1d4504c6853813103e610942d2825f102e112c04182c5077e0f6447988cf0d5a1f4c04f833c92972f442858bd292233b3c32348cf8216484212fc69d0c46097c2e84821a4462aea3fcc98122891f16095869d06aa01cc0b4818d01e90f660f98131102e020c162869d0ce6169420583d917360ed626383b4881b04ac1aa80730d9e47ac0b443d983e604c446c881708163b2404182c5061a21c4458823f073204bc3e9926c877f04c40f98449102d0da6025923d09110d8e816894b0b7504c61b181310d4220840f9434d86f6233a182d1390569087e34f84b70cbd04c610f83630d4207cc17e88710ff204c41a6830506a60f9c1b48d710e7e1b321b4c6a103e60bf41b1821f02620d34095830509aa0d6c1a985b70ce6136409e813b078e063448843539832020c81686690b522322182c12b07b221c41a9907106d2469c182894b20590c161ad86730106198c32e85a922620c121a9c35b0b7e16ec5b98a5b0eaa19ac32e8047060b0c141df816c869b0d6c4388673069a1f1481685bb081a469c26f8d8906a51f1633589aa869b0d6c438834d0b7e2dcc3aa804702d10d361b4840c826307cc1b1835b10e21fe43508545026204ac0a384d5234e1f142db83c7069a255239fc5f90bc221bc50889eb13ee1cfc4e947c58d4207cc1b1835b10e21fe42a28131025613548d38501046e40b432e85a90f8a0c124b2c99d06e2233a26ac0830b7e16ec2098d3282630d6c3398131234e0d4c32d865d09b640b2098c6730b7e16ec26a86630cd6197409847f986b6259433587f8937319cc0418d330ed240b2182c35104c60c141e249b38fa6481c690823e935f16fc816866b0cba16a41ac92071c3e19024d5c65d06a526a62df83ff1a851fe68d385ba843f26a41b1821f23a110360b487f902cd0d4e1aa840d06a526a61b1821f03e6092c81643bf877e191a4d0c5a70855260614c810092cb48ac3e9901c843f0d8c0f986a1043e208617e831d0bf2178441088ce91430dec56a486f8bf217845014237942e273210fc21f08220ffc1ad81330106483411b901d081b1f4c914421f86b616fc816821f0cd648aa1b1c1f3102e3b241b1840d114220a660c8428881b07cc40b83ff08520d8e0f985a5102e3b24029867301060d8c60c9239241a161c0f081d086c71a840f98363102e3b240298427082d0d8e04188171d92014c1ff920d0ce61694206882905fa04cc0e8889114ae13941b1886f1706188c8ec8165243e01aa448c6b3179e0eac323848b055e42621b1c5a50ce60d8a0e8c1330d3a1ddc0e883589053205c76480530b4a1a74041882911223064906895589ae160a448c891119b205c76488a180a621d2448c81707fe10a2414cec906b6020c40b8053245a191c438800c8e870dac1b98aa88ab7156c35b45d590521d0c2ea88cc8fe3020c0fb45d58bc61fc20fbcd2f0c8d07ce0f981f7059717544de85e3059517562ea85ef0f8d20a635085d50bde20a4410c37713611ebe28889dc8e8731442f189ae83e707dc402887103e50d0e1ad834283e7254c2f785e315062c620c2c1f30ac2061441046fb83e60f1a33dc6fb0cf61bec3d789c2870b255445041ab8a6a082c0d541f7870a0d6c3a1839903ed1d0e402838506b61d0c1cb808320662244060474381060e14402835b20660f122acc4b90aba1d0c07885589163020c81988b1018125562f7895392a60db41bc895492a7259c1b7895291ef26941b6898091db25644b94763816e162239cc965150d197e33a866f0d66138a26bc6750d6212e4337438591ee20140418425070a0784476863e84933b3c12444bd85aa19021c2c8f7070a10940418763097a04bc4d044bd900a23dc1c284250ec6188c29c867501060304034845108460e3c4d0840924ca1ce432f84d7097a2b1448649a188460e3c936866d08d64832482c9050055262633a8ff122890e161c288f7084a0e3c3b1c63f10090e1640288f7084a020c1c281e10ec623b6310862311d91d8e1c281e1100a23dc21280830c8a0b548bc88ec870b201447b842501061bf431f86090c4623b40ef81d524da0c8c211920d00ce268405686df070a1d8c4c449a18a7e05d48e6889b02c923b62c4858b018214fc10488ec933735bc3fa490da1562432144c28906a1263e34e922f0d9e108c34e83590b8e04ac264498993c617bc66940ad815a251c2f7897ba37e331a4a3c9d70a162762493c4f50f6d02b68a085070a2202b219ec69d0dfa0cf41ac4385924e251c7fa838517ba17bc4ca49619fea2dc24aec6b30846171c07d85c8926b0e3c936490d921a24d24a3c9ab0bde30ea4a0c9b90bde315249ac9690bde2b02493ccef0bde27c22d5c5ab0ba124961598855056923de3dc836b06e623da487c37706e60c742fc88c290c717bc2fc8862920b2854271474f8e22147c20c874e89cf154427348f7953a17b455442038ace080c2cd48d191a20dc44d04805900a1a842c985ef0bce0cba476c55b0b35)) (q (ReplayFast.packedGroup 6 0x4ac362835883f30ffc81641ab9c520cf2047c083001a1d6c04781ab03f20dac4b385f5155d07e64b485f5158d06ae1b991e682ff012c02781be81f7464c00680830eb60dcc19a85f30355023e00681f322f204d415083e300a6023c11f81f90ce61abc34c85b701060b14337830f22f20f9407d817f051248bc2a743e594e20d6211fc083058a45e44d983e4811f0a841f18053001a023c665823f081a15e43f8440d801a0f8c1508053095e023c665823f07ce1fc40069179026a15fc39f909c87c700340f99179026a1a643578673205a19ac8d5408f826a020c00681f322f21a643578673011e16dc02983ff241a19bc75b869910f60f8c20684c9004a234c8f4440d810615fc695864701ba1f9a047c6af0ce640b42d3840d0746023a206d1790d5e1032257c0830eb51036339902d135e169c0ef808e8543003404181f322f21a642df85bb0cd616a446982a10d5a0f9419f81f9874607e21f2c30f0d320c341cd80c106c7077c1ac433f8cd60cfa150c13503e600348bc91d10b7d04d609a82a106c60ed68c8887c86c70d8c150c42505410d0e46185f511f90a861da800d068604fc04181f30d5e19cc1f285b700a6103415084e4881b0c8426343b5801a0d0c09f81f3076a16ea1dfc66b0b521faa1a1c135001a45e48c94135877e04d4006834306e61f4c2fa85e318b10d0e1cd834317210efe09a8363801a0c3c041858101820c340fcc7f1077d04d6212813503e607e409a800d027e10340f984af1996131c1b185ba898f00342c080530fe208fa257c135081a07cc1ff842a881b07cc09a813f001a0f9681683b58b520d8e33588d31d6e339a047c7f10c8e023c137430f8742189443d4135801a1abc0f9867301060c3c25b85ad102e100409a430f861e17cc19dc5f50c0d0c3e1b18083001a07cc8bc86af06e60c3c19a839b0b0244842bd857500ce34dc3b0856e866b06ac2fc89b4861f07cc339800d0d5e16948fc808308220ffc01582a197361b320fccc190855074651a836f155503d61bc836d149d019e1bc8a52801b00340f9806701ea074409f888b080e14c442985bf020e19b42288073027a0a820e8c1f3001a03d403381d103f109761bc895683f3472441441d18ac607cc3398083115e12dc28f8711027e49a46ca85a5080248e48a2888f00da020c4038335170503d6033800d01ea07442f185f5164a04fc1bd8945102a46b20e8c1d103e6169407a85f5001a40b41f381f9110e2bd20fcc1f31d9203d42fa800d03a233cc03381f90a7e09741ad830f06760d6c619433b801a141c1b98c3c861f020c0f985a5205a3b2402983fb089617d433986cf228a12bc61986a30fc245bc6c241f981ea07cc2d2902d07ce17d400681d10bf231dc63e904b19410746033800d03e614a421285a50d3a19cc0418ec9205a014c2068b9b084e483401581d10f8a0cec92d85d081eb003407a887d061e003407a813f00ce20541da413192de0db44c940f5810604c40f9881707f60f94029920d0d3a1694033867304ba254c5cd8799098e04ac07a81ff03f205447fe87f881eb14fc225805324223fec07a425d80ce14fc04181f3102e0fec029920d0b4a003412e8b9b0f8a1e6212ec083102e0fec029920d0b4a097411f4131801a04c41ad87c6881b169481680530ce641c48d3823f170610a438784f90b8d04c61f281f30b4a40b40298131173621d402981f301060ffc906802b081a14043e2440d8106014c0f983ff241a1a7401585a50ce6420420641318b4a40b40299071234e04c23e3c7c72325097634e825d1706200417183508f8f0dcc0d585f313690c3e1b987d280cf0034033830f0f8d21f64bc85db12f91ebe43e88910bb61ebc50148919166281243ec5f50bc634142888cd48fa71f4c4da481f817e0c4e05b83128fa7176c4d847c7801a019c26285db0f8d1316197897c867b0cf413143b591a2176c4b2430f8bea22da09fc13f0d4240bc4e485e3192d04fe2fc85f30bc2284a033c00d03e60c3c09f840700ce14e4228413f801a0c3c212822b06c6112c09f422b997617d40a2c87d128d04fe0f9800d061e0d8c205808307f648341da822b0ce61a742d285d10e1e171c21290f520a2496c4c7835124da13141ad813f028a08ec46c8e1b103d08ae339869d0b4a174438785c7084a020c85d925b0456131c4c743b583e60c3c34e85a50ce60d8c205808307f6483412e83b487cb3b240f940678b4a16f434e808300ce01cc2e8842324b648341444363902e07ca187c1f30b4a40b41ea84290d9a07cc2d285bb047a40b45cd800d0ce6020c1878501084e00ac90681d106c61f12187c6cd03e616942dd823d205a2e6c34e800d0ce6020c1878427005648340e8840d06c70cec92d91d2861f07cc11bc5a5210240b20d5c9a70bea308209ac5a508262622098c23f0fa64074214400da14e07cc0d5800d0106206c31f82c50fe204d421281e1126900360f98131035618fc8a5864701060b14006830f2072038490790f5102e3b2420583fb19fa08fc1f287d31222295c21284490b92166a006c1f3026206ac853830d0c7e191c04182c50ce6205c76488b107f60e64919800d24da10944ae86b6835704c40f9808306c6158c60c889103562e6c7f8810d206106ae09881f30c7e18248a5864701060d8c60c8563112248340d5830f2072) (q (ReplayFast.packedGroup 6 0x166a2a5c505127914d690a87f28a67338c15945318a6233441f483ed195914c61f583ed1945147e1938fcc8a2b1ac42ad4513909a227c4558503114913d635986b100da499427a438b838607141c588390a95130666284c10055106e013841a8a230a04918450b818e427a27ac48f1961139e06681ee89c7275422a89fc89af0b5c31643e587c20f92189c3cb078e245416a831289ab34cc906864c822f104c08b88e6899f2a4c7bc9144830f061c01544c98a8a3eaa263c0771c6112f617782b88723149425b8390895f03546cd443f82ea0bf2206c55d115d074640d81d0861f0c3c576850b15dd0fd62b6910103a10a5e46d88f5052d0f963148fdc87c7160406043b581aa462a1d7c5351b5d0e162d289a086fb035c4394353804e23aa1a1c6b31e7107e62d381f886770d243a2431d89761c9a14cc29921f50ade15c86ef056d0a6600c82990d661ac4020804323e1061602a90b28263124440e40f580aa367a056c0d31411025654092190a26145453b408f812a01442474067815a019c1da836d203e176c4904067815a00340478067068610948e480830b4a1e6418e833b045643d440b83fb11d60f9c09880f5030a2bd41b68bd68263023c1a18067084a020c2d28799063a0cec87a881707f623ac1f391c90bea04c41be836d133e26644c8899506a6265a1bec971068e25d44b6897306a711543a94067815a254c2fa8066830b1b6c0c2434d8e1a20921a1c0ad10090cfe19f9123158d0cfe1b5885e867b1d0c5d2836d15810cee29f856703fe30c469b4317855e0c5a19acccf0bde277a18ec335015a0d0c1b8831d0bea259a19ac37b06da0c742fa88c4863b02b43a5413f827e23541b788e8861f14442838afa8597230c1b8896684bb0dec1b6891a830b337426740f58cfa19fc5bb40ad811e02b412e83d9030a0b2c07a425d815a023c1a9830e840714846ab418581ea21c4056808f239245e433a800d0d420d840c2856b04ba0e9c74d86b6830b03d443880ad011e472448641838a72138c29c8533021902b60c2808f01ea020c056881b10e2080c3f8864722960cd40c1917d173616ec3c781b5067502b607a80ad059721c41654203a14e02b607a8871030a023c04180ad10363b243238303066a34ba056c185011e020c31f8623063a140410180ac863b03d431f860922f221c418e433b8cd219ac0ef8100866b237c8fe431d84ba2582137d1151585097e1b68373174d061607a8185016e1fc2056c4250159061607a825f051209bc2bc8185011d09be07a825f10e245e42ea425fa14e023c07a830f10e2020c40d8027173619cc006826f0d4243d440b836108ce191c31f8d2f0eae07540ef825f16fe113a187c90d10e203d2137c0f5011e020c13791790aea0ac414482cb030b45f40c2857f0add0a260418d2f0fd909be0478425214d06462c08d2b1721061614684050766191c5ef85a704dd04d68a0897a81eb04d44a985e301e904d609a808f23920cd209ac135011e05d40c2800d0322188437e81e1097a0e920c8c185011e0644212892683230614047800d084a19e435187df19ca064418784f516e246548b38a26830b0a2409a808f001a020c8bc831d066a205c45883e7030a109431f860906761edc1b78379153e252c5538aa5068e1f8c559433b8cf21a8c3f0916f0dbe2be4406902719c10cd64a985ef025f04bc554836f14650c7605c80b704020ebc81a430f94462cd41b78a3e8543064427a8a59144d0a268bc808f21ea1ce404790f50c7e182421280ad0dbd099606b826484bb003421f82890bde250412e838113150a2600689830bde10fa12ec9a50bde2ff209fc37d06e2289209ac08f070a47248bc881707ce109409a813f147a28ac8258a2c827f0fd41bd88e52096237209ac37906fa23c4480904b11dd023e09a813f026a1f2c12e81350d42023c2b58334811f0a2409a87cb026a04fc12e830f0d42023c67582fc84bb04d409f831d026a0a8419d87cb04ba322a19dc1350d42159c19ac1d10cf5097609a86a1011e07442b0832f1912178c09a825d138e26fc2d18d3e865f0db45de4289826a0a22182c30505650a8618e813505410c7609a813f026a1a84197831d0ace0744047432f826a0cbc64581350d42023c33982fd0d5e45f47fc85610bc217e44378a1113a61e444fb432f826a0c763e5830f826a17e42f0834c83a345f417e40f581ea0742150c7cb05130dec3eb425d801a261c2f18b62847f036c15a41f38ab235c2033c06714720dbc557414d8cea1d1a093c10d024d04d609a9193029a0cec1b68bc0829b17e42f9832e826b04d404786a122f20bf40a685f906390536487896906f6231a09ac8710d9903ee4508930811f03ec350845f026a21c404787b8826b17b43c4412f86da0de4526412b9ef2174207dc0fb025617bc43c412b84ba25aa07dc5f90bda256c1bc8976811f218c499400d811e07cc1a980fb011e07cc1a98083001a023c09a81f3183245e411f86990d5e19cc0978b9b047a2d3c4698ff1021a48344dc866f025616dc19f810111ce0e8c84d4135861e158c2bc8535029904be0f9800d0d32023c11f8cfd234e0a241879179026a04bc1cd81910f9504be34c83e5025e1612144c55d09ae16dc273423f811e003434c81f3010616fc209840708023b24906813f0b7618fc26a85a9240e) (ReplayFast.packedGroup 6 0x3e247008fa105523b941c58337115108be2488fa6833b02d405c81291f1238047d082a91dca0e2c7d4846f08e611dc7d38fa507ae08bc7c082a7033a1e9a1a8ce5b1cba1ada094c2a91dca00bc0718fab07163ea42c78b270dc61b9c375910f0e321cdc27d8f8106a23e941d3846f08e604a21d3c38b1f52030c05b8f17010e12947a08491074d0d461548ee501c63eac017838b164e1bac39b86e3221e3ea42c780b708ee22543eb8f1707790b0e17a8f408553038c7d5838b1f52030c05b80d901be3c647c4858f05523e9423b82c30326067c0cb8f411f020bd412982e79f4e151c24885371f050b0e06c8f191f520aa47d2847701c63eac06f8f890b1e0e2c06188950de61bd438c8737094a02bc44442a981c23e841c58fa91cb639741ea844b085610a427c85c70c7a1914175423987161c7c371910f054e1e820d1cf810253494c7d3411d83462ce2071c38b1f5242042788fa501c63c6406c80dd1dca3ba47d08be50c7a1ba4094872d1f4e48f42e080e580ce17f2071ce5d1cb642047d284f107163ea4061847701ca3e8407180e11f123b9422081e71f5a047491e91ab1f4e1b0c42286350c61079e24981e6823b3e947d4847700fe0e2c06180b71cb639742e385cb05523e9c2448491094a16343b185ef1d621b142a3855500ce0d447c08ca524962db411c811d1eb50aa62a982c3200a17ba072d0811f4a3ea423b807f1cba396c278838b05ce18f4154844d1dca039477483f50b32402409484931f4e3eb491e85530b8d0aa621782a905d6172c32243f587163ea406183f50c7a379a232c46f08e644b47d3445381720cda220c78307ff0e2c877871e87eb09f438d43db8716235c7d44337853a0a9415183371f310e2e7d4838b08823eaa1decf41074f0bd47d3438b9f5210dc8408fa48713067c51091688687052c7ad43379a223e7a17ac193032e3e040788f3685bb22a4044829d05463e64166c2dd1f3d0b266058fa283af155c0eb42978efe1c84067858f03de0bd47e44225844a135c3fe4249929e2cba11dc443117907c63f081bd8cc6436c04985bb205a10140de8bdf05de191c31586cb0c7a0bac22090810d9d06f60de806b0bba02e43a082b4837b1ac4655818780da0924843818c812719cc04b80931ff2198c1a1902c815315b442c83f4812702a404b856d03e2024c4238e83059206f414b823b030d0a5e30f829685933ae41ff856d1d06042c3dc41878e220f6c0c340a9815201f463d40a983fa02a20bfc2050ace13dc0bf8336846b27fc323422f8aae1192080c6690cd6040210bcff30591079e31b84a6820b1c8c858872521ba03b4142817d09d602ae2a3858280b3041451d4029846a00a41179165147500a6506822f1509004e00e8023005213d402c8757002601b4767902b12be1902009c4530025016600e84f5031a1c3c3f8801d09ea0164055801280b3007427a87f10c2a1b4c16680590d5e00a4315911b00da1a941d38469077a125430c81e70b72446410b860120e20e2c14e83888fe31ac40148dcd22e51d5e3ab8cdf04c113d635782ef00d62a3427a47618ce61d823f6cad106da2ed21e0c92306d624b210ec21d07811fae8ee897e8fcf033403247e584e6287a3f1c053009a0ada2b9c57308511f863398ff68fbf13f427c90128faf124423887b28fa700d402f88cb019a3e2a3e5c54318dd106e00c841a8f8f18fc5d786468f8b113c816477388160fec3b986ac815307e405487b9973600ac11e89a88ee704dc37d877304c508fe11f83048f6f411c82047918842043237dc69f0df51e26085820e8ec31abc7fc475ba132162a1d9c56320fd0da687a8405051a0ecc67e83691a65092e12591d1205916462c88dbf21a51d4e81685bb00a61392208c3ff08224832082ca79020a238a380ceb918f60f9c2298700846323b44ac8231145d1bee1918e8c87330e6437d474b87da2b821b7c84b15620dec4914345868a28ec1b78ab0868b0de41a24747894619ea343c99b0d75193e25886870c9d1d1624e919c8e872c5c85b8af68e7f089c29947398b0e419c1cd905b233e313a337c66f02d118ce2c081f684df02fc319425f84be09ba0afc15f02b21dba393c56d1e9e06ec08592348e23449c834470d8aa200a45ce45378eca1f9214dc29b056d029652580a48977009c21543fd89760ff2083c1070a6d11663588cab16ba01b435788cf0d66078422c42ed8cea0bb214ad155052904c61e781308cf71a0c73e4239838608e223fcc0308fd097612e90b885970b2c1bd867a878b0db45e342df95560dc447c426784ce0b7c1e246ef80d2212236fd22521411b6e3588e6b0972451214dc0490535135625b85251191104e209840109a90eee03683bb03191b368f5885c8d8f35d403646a387361b1a350c36d14911a763398dba8cff28bc1b78aa4814b0294518467d8afe34aa33dc36d118919e62bc9032827f209c09f466f8a9a037c0b3429b8a66093405c829a8bf32f3422a8be88be7402c36884628bdf02dc2c245ed8a4a355a2f1d01316dd17865f88bd90a062f8218bd16f062d176e68385df1a1117564f08cd10bd6336a18bc7b520e9012e0258316873b0e7489045a38606190a2b7c9a3181a17ac5fd456ba26633420a2c145140e27bc28189e08ab730d41bb893c8ab31a0c3408ce88a6314c447d41cf839e))))) (q (q (q (ReplayFast.packedGroup 6 0x6071838b1f52030c000806f1f1204a401c8fa5011a3b943e980350dc21b8c3738081221e1c640578f81011622540f481eb1e32163406e85ef1f42151c1db817d1f4603b407b408b80723e941c5806f011a3b943e986eb0e6e1b9c38c80e300023e240948fa90186039478c80dd1f42022c2f7858d06fa07bc7d683b701fe3e8a045c0e51e3201bc7c480af1f0206547a080e301e600e47d2808d07163b943e986e10eca022c7d485471f063e9c1ee88970e7a3602057c0391f4a0e2c037808d1dca1f4c37087650116038c7d480b701fa062c84680ae81cb00e47d2838b00de023477287d30dc21d940458f8901c63ea405b819701ca3e047d380fd0316036e2a38f82811b022c01c806f1f12038c05b80d91e3202340cb819f1f023d0407e818b008604640ab8d80811b00e47d28fa901b23c6423b80e11f42022c071800100de3e24094838b112a1bb437a80810e6e08347d6808d0676076407f8f5b11c23e02046c0e1011601bc1c5806901b5022e01c8fa501c600040378f8902520e2c7d480c30326022c07080d91f423c6423b889520a61bcc37a87190e6e08347d682171f460f0c1db81ed1826163c2268faa8117022c7c0819300723e94071800100de3e24094838b1f52030c77287d3006a2ce437086e703d23c64040871901ba07ac7d0858d076e17bc7d18547067605f40768f5a8117064c01c8fa501c600040378f8902521984336838b1f52030c05c8e5b02723b9402a87d3167243bc78c80dd011602347d082950e923e7c7d38491085904e60c980391f4a038c000806f1f1204a41c58fa90186038406c8fa11e3211dc44a86f30dea1c6439b820d1f5a085c1644039807242047d540db9f423e247d183c323ad00e606d8ee501b23c64071806f1f1202dc01c8193032e06247c0403981b63b9409c83d5007104e67d4806f1f12038c00081290b1e036c77280d91e3203847d08453123d04a60e381c51f4603de19d8f5a8073036478c80e30cc219b405a8e5b1cba00e401b8f991e8203cc89840db80de016c06d908102d503960cf82c281b7016c03780db210205b206dc0e3000202dc07c813906420cec7d1806f1f120e2c7d480b500a205043ce920d1f563e9c03a849101b6064c44d83f9080207cc28840db838e3ea44538889015a1c947d083ff01ba3c62037c06f1f4a02d405c8e011f4202dc3688f1901be3b947d4823908de11cc8c38fa680df02d405c8e011f4202dc3688f1901be3b9407186610cda0e2c7d480c31cb6397423b806f1f022ce4454819b053a0a947a08f9901e6013c2a88247079a16c4756406f816e02e43688f191f5211dc05a8e011f42037c772838b00de22a2057c54701c901be07186610cda02e472d829d054603da000c0e31f5213ac0008fa500de3b9446586e10dce1bac86187650e321cdc27884ff1f563d6c06d82851f463e043a681cd01fa3d040578f89024b069c2a3855701cb3e0c7d340af8b1e424c3eb8193211a3e9a037c0011f4a13ac1c58fa90186036406f8f191f1213c427f8fab1eb6163c0e283891e82010c03786f10de643743bd8719050a145c1688f810996064c862406f9f5222540c981971b1a3e02000c4eb1f52000405880af09223e9c84084ff1f563d6c037834f01ca3e8c1ea838b1f52038406f844b1f420f0c7c4842b076e18f413486fd1841039607186610cda0e2c7d480c3016e02e405a8e5b1dca03947c486d11c023c647d08ee9005e18f4420923701da0a741518f8101ef0a547cf40e59dca3ea42c780e50dc21b9c86187190f460a1484980e7117e3e02072cee507161c7c3f38f1901ba3ba2037cfa9000213fc7ad90811f56124c7d684eb0716030c0928ee500de036c7c4871521ba163c39d87250a363b4c00680f6800304a400080e5024b038c1c58fa9016a038406f80471f423e242c783d5089648342158a8d0b821ae436282651f5903960008ee5024a3ea40378f890b1e030c0e28b6901b701bc7c481c509d6038c1c58fa9018622d43d182850656000c7c08dc707620392037c4eb01c60e2c05b80b90da23c6438f86e1218601bc7ad82851f0207646d982010af6352a037c0e30692082410381fb03a5000605c80b51f46000478c80db1f12037c7008fa1058201bc0e6812589fe3d6a037cee5005e3e84037838b018609f40b940db9f46078c06d8ee501c20f0c092812989e23eaa092c0db1dca03847d083b70582071c0008f1907163ea42c7806f0a162214377887e81b7071c0008f1900de13ac1c58fa90186015401784f11f56163c0728b270dc21b9c86187710e320e1c27d9093024a3e040c98b951eb500061c58fa90186036406e80db1dca3e847c483b7038e13c47d582f101ca000405640e58b1e444a071cfa902523c640ce8fa501ca038c72d8e5d09223e9c27c84fd0902208a071c1291e32038c7d582a91dca036c7c48fa90b1e03747d082970c7a20f214bc00301ca13ac0948f1901b63e2406e82a91dca0e2c06184ff1eb63ba40e28840815b01540e380ad052d03960ce8fa505523b940948f191f5203747d0838b07aa10c42e08ee90c7a1ccc374872d01c906760718fab05523b940948f1901b63e247d4858f01ba3e841c583e70fa61b9c37587190e6e0df43eb8fad1f4e0f6c05784e707620edc7d186c5075a407422886d68253067405a80b90252) (ReplayFast.packedGroup 6 0x3ea404481571dca021c248926b1f4d0256001800100de09342b28350811314fc001408780de000c2c680fb119638d43d9406f8006396c72e8dba80b711bc240822f094900be0e4802f088a005438f846f08e61b847d3808124aa151c44740158e3e03145454007861e1d0a001cfa9002a3eac001858f1f1204ec0418f5b012a3ea402d8fa5000600547d5858f1f1201bc0ea80510002001c06084eb23c6202c34a808680df10cc05880a70926125c24d808b1f5a3e842258ee91dca1ccc37186e9221e1b6416e82fb03423c62001c05b1f4a00547d48095000604ec7ad806f09223e9c225807d01163ba48018067140d01be00181d500b63e94028800100de13ac1ea843123c61a5404180c1010f189c1ce8789025501be001800783aa016c7d28fa9012a00042258ee50106034406082bb0271000e02d8fa5012a112c7d48f8901aa016c7d280151f5602542198ee50006001c78c871f010e05ac37581df0e6e0bd47d3849100dd001e06a800100ee45ac126846f09023e9c03a8491094a1e0c3c090ef24062c9c032925d000e3e6422e8bdf055a0d9c7d0895f015a3e8a001cee51f523e2402d8fa5002a02542198193010e3c64001816a810f0354017871f0dc61b9c8878719010e37d427d846f0345000e0c98ee5002a3eac7d48095086606b47c081c311121c9439190ef21622c9c001817d0a8e406202dc05b1f12053c00080e3002a016c7c4813b1eb63eac7d48ee5019e232c37090c30eca04947c082850e1213ac19581732002144c3df80fd0861016e1f38015012a016c7ad813d08a1016e7d480151f56163c06a80950866022407d805b1f0203c40ed908d05ce062a02dcfa9011203ec04a80151f56163c06a843301c6016c27582850e2a1cdc39d8425095a146c31a87ae80b703b47d480151f56163c27d8f1901aa3b4c04480fb012a016c772811b0866038c04f8783094a12b424984910c6a3eb47d38ff3247a08ac1a7810522da2e1204fc001011203b47d480151f56163c27d8f1922d601dc06a8ed301c64374384810512be078404f8fad05124004449410587ce3e8c1c083b71f422f7c7cc85bf0b662fb2076cfa9011203ec04a805b1dca00547d5858f01aa10cc0718e5b1cba1c94391872921ba443c39b84a5095a124c24886351f5a3e9c31e8fa105ee076c40f8f81053a0a145c084eb1e322dfc44b4089838a3ea400a8fab0b1e038c0c988890e4a1c8c86e90b1221e225478c81ad1f0203b408282850e1205ec92a900109d6151c2c281e11f4622041c08c3880b7046c00a81e30093016c0b540159f52025421980010a0214b40a9815702823e247728f5b00aa11247d288cb01061b8437490ef0eca1b6406d8f8100e200547d08ee90c7a02243d88f191f4601240f2895f1f59036e0bc81db1f4e036c2c2401591961b8c38b86e12186020c01a81c500aa03540008e5b1cba01c407682850e121a2c0898771092612447d68fa712be2dfc1ee8fa3065a047400a82110056013c0888f9901f63df208ec3d107a61f6a089c8cb0dc2430c384803500020aec08984991f45044e0008387058e49440c981971e320aac8b540fb800211bc23b824d1e310396774847f1031033e0c981af0335025604a8113012a038c0c181411eb60714067852f0002055c77280fb1f4a00d402a8501020639747d480e511961fb437086e321861c5c08e8049049a225c862846f01ce3e0408f80710d1606747d3848310b106763b283cf0e563e0c1f983f10d9216842599041063e216a08ecfa51f52047478c4183812a055c77280cf01f63e940c98fa90306066e59c8f18830739740da8858819f025407184f10a89025607d8fa51f56066c772843d012a060c3ec40959f56038c0c18c7f01c603ec0c1819b1f4a3eac772843d006a0dcc1bc837b012a1e9c78c85bf055e46147d08f9f019e0af402f86e90db23ba417c418380024004729871302e7478c90a8588824f3ac443490a68227054c7c440ff91123ea207dc05101c6396c72e87d101f6226c07990730b4a33148f5868f0a1a132207dc0e300a20f5420b8e5b1cba3fe2071cfa901c63eac07f8189024e044c07d412782e60f5426f8fa9033a3b9406880e31f5603fc0c18f5b0312396c72e858f1f1210a42758b8d1f020a1480a86e70e3e497478c8f9900ee1f7c0934173833a3b947d480e31f5603fc0c18f5b0312132c7d28d8111961b8486180f70b1e04a47c484eb02e503de46586eb0e6e1b9c38e85170fae13ac07b419d81fe066e00087128313000421a84431f4a3b94028806a8307038c07f8b8b1b0240620b9c285034e3e0209cce11171a3e02094c58f20123e2207fc43301c63eac7d484cb0002044c07f89511ca6093478c81390e3a1b9c38f8ee50896053c6c08f890b1e04a209cc4eb00ce146207fc0e32006044c0718fab1f5203fc2288d81029e3e242c781290ad232ac2434129979232c42e18067194d03fe08980e309b2137c1fc844b0862020c0c180011cb639742d680fd8a6a07548f180c1073a083a071c5390a4a038a07bc6d71f4d039621c81571dc9038e26e8fa51f52132c0ab86d71dca3e9c21c80350187232c23883cf1d221b8a057c2851f01023667d870c811311dc37887830f420224106829d05463e641668fac8117124c8668fac807711dc01d406f88e6129201cd13b1701)) (q (ReplayFast.packedGroup 6 0xa7403788351f42003c70682871f3d00d602a843d019a41f401a403b802a3eac0088fa700063d040008fa9006e03542c78f1900ee257c7d6803b1dca00c401f8443164e20f47d286e10dd618ec026911d0e6e3e8402d809d1c1a012c14e8f9f1f320854143403b802a3eac7d480371e32078c04080d50b1e000403b895f1f5a07840088fa7007603046ec82bb05aa3e7c7d0837d0c761e1c09887311f4a18741ea844b129102067d58003086610d47d280519716059a01dc01100023fcc0f08dd906cd00be38b920308e23e0c1f985470b620a042c1401d8106000431e8050802b078c0088fa700ea000c7a0908109e23e9401e83cf1f5203542488471002a10cc2268ee5007e232c756858d0dc21bac2d980810eca1cdc7cc80db108a1cbc7c085eb1f4245c407581c30666061407a82831f3d005600184f1210210a41ef801503ba00ba00ac91310d20054278842907be007400080032102151447392630b0a026c0ed8f1909de00ea00ac4f10852000c840801109120c740178545090e157c80c87ca8023000c7a080891f12004400a8f188023021c00884f101123e2400880031e820a3c65886d70e92151c2268f810e6a3b92044c001033201f40088fa9013e051c7ad80891f4a3b9446586e90db243bc06880550576022c7d08ee90c7a0bfc1ba882e811702fc000808b05aa47ec7d18b371f3d027e0ae801081130224008c09f0022021c78c409f813e0074233409fa30e3e940018f41013e3e0407580111e323eac000809b032620d43818081015a3e24658854702fa028c0e487051eb6050c77240ad80063d047d5809f1f0203ac0e182591f51027e2ab81db013e064c84d409f9f523eac0088f190aae22e47d280031e82133401e81d71eb620440d48f890b1e0ed2043c48306a100460018f41034a004201bc0031e8200560cf801180063d0401b8011013e021c0568ee510760052056c0a70021027e01d801100063d0401b8fa91f563e9c239809f1dca029e0008898813f110c00a403ba10200467d48fa5086e3ea47d288950dda1d9459c8ee508ee000c7a0807f013e3eac00884cb089a13c401786d70912057449780db036d004644a86f10e0e032c01b803b0022042204fc8950de21c1c06584cd106a004401d409582ba3e22044c44924d5021e2198001013e10cc93584471f5501be0698c0a809346a4323402f800200bc44c802f07aa10a47d48ee501a2000c7a080310b1a0004219844900be400c37386eb01061c6439b804900de124c40580c11f5a188c03382d71f423ba4038c63d143d01be04180010956235c028c6371f4240347d640498b1a010e0018f4103be07540ed8f5b1f123e040ca82d0805f16347d480031e823e9401780430382012477288cb01a21b9c38c859903b63e247c0819503d501260e08fa50b1a3ea40018f41089a1b5c7d38075092211c40ae8f890296035449c8f5b1e32015c355819305a221442bc87230e52480c39b872b0952184431a8fb51f59010e0178599005e3e942c68fa91f12010c772803f1f4e14fc36b4043889a1b5c1a18fa51f523e9c238849100ea03542c680031e82000402b81c512723c6403b86ab0326214415d80c0807f232c71a87d6805f000c7a08fa51f5200047d5802f1eb603a401f8f89038a09640cf81951e323e040ed8bcb0b3500fe10581ff1f4a3eac0018f41099a400c033855a805f00bc0a18fa51f523eac21a80031e8213342c68ee508a203da017cda91f123e947d580031e8213340b6802f2006019c49e402f83be000c7a08001033e065478c8f810082026c5e591ff090d000e001806f011200bc7d2803f1eb603bc7d480fb008604f4772807100a1010e2b1813b0b3500fe7d4803f1dca010c0788f81005e3e9472d8e5d010e232c24986e11f5a430c5bf84eb050900fe021804901e23e04044802f004e00947d28fab00de396c72e814f1f123ea407d80d5012a2dfc2188fad0b82227431b81e71f321e0c01f85b321ba1dac3be83f7050a141c2fd40958086000c044814f1f123ea406a80f11f0207247d5858d09d62da41424049805e3e94044843b1f55010e08d806f000602540248ee500860ecc08c40498112012204ac0031cb639742cb86b680a3225c78c4035806a2c9a017c0891f5601bc001858d07aa00bc0288ee50896226c09e84cb1eb6471c7d481890a2e1fb43cf85770ae2430c12980ae80a33ea40288f19005e1194038c0891f56110c38f86eb0e6e1b9c38c86e3221e031403780030b1a129424984911f5a3e9c846807d05ba3e047d084fb01163e22028c0891f5601bc7d480511dca034422180950f0643bc92e80651f322f7c774405180a200041c9402f87aa01bc001858d0002039c07780f11eb63e040e4802f1e3209347d48071238e048438a8737012a027e2a68ee4812b01bc7d48001049a02247d580030b1a0344221805a80e33974219844b1dca034402d878321de0394032402f81de3d6c0788f81039201c402b801f07aa000472d8e5d012a10cc2258ee51f52031438f802f0dc2065c8618f89050a13ac0ea8b7f01823eb415d89f8812b03bc7ad80f11f02072407380891f56000c2c691c70242437480a87250dce13ec7c4814f1dca111c38f408980de000c72d8e5d012a022404f8fa500a213741ea889b0fa2445c07985650dee423c2d28cc4813f) (q (ReplayFast.packedGroup 6 0x48c44af806d1d9219cc69b880919fa41c42e485c6809345e4041867900910156918900e80a31d6c323404980760f24021c2d90c8500562ba80311962020c02190a70d36205c2d28ec90aee00c4807864701ba0054212906f1d12306443b40438aee07da020c6731d0e165480b40319e7600ec0188527231200fe0fc8428806310fc2b28673007e3b2428a86b70cc606f42de81cb006100fe339851518be2f7c323403d837a34da01dc6730b2e0e54323807d16ba1ada01bc5f9181100d633983568063122c5448812805f0ff44824021849e000200ec5a5195e40b200ac8171d9216940c3844b00910046099801101061a7c162835480231094007894d14e202f410c8773205a003c4a68a730cd61dda007c00f1d92429c00785bb0b52197433585bf08163b24469914b0c7e00442c080831a66030409b88bb06b100460088009001e3b242dd85a911a62064174830d01660ac2008c06705ca00444b1800f10e2442a008c06705ca4822007c06705ca0d14172828d00ce020c0048b9b0b7e16ec1f3840b0d5a167433585a5126e06ac007807f00220acc29980dd06a6005440c82250c120f843de831506c20b5467340159436287c4ea84e30c16107c301401180fe09fc15587fd1436287c4ea86050f921d7c23d847d09c612842b88a06801f2e6c15b40098012112c2df400981060044007842500120c34158826f201d0026007800901c2191a004c00f001201146998799046a004631f800f8896003c0228073004201ec72f84c724861fa4335901d0165003e022800909d1002e03389368013112c21282e50b6210cc008852d025a01a40058067126e003c00a816701e2042c31a80730df6039c00f84eb001217140178031003a3f6c3ee8191064e3f2a018c01f1fba1f740c8851e805f007c7c987dd03220c9c7c8401d81aa163c28d87a50f3e1dec39690c30f0617fc256824f08de2424091913900b9005600f8394801f01cc00886fb001601a40968027004a007c26a852d084a0b9427580150af615d467e8001195616041f182bb0d5e019c49b800f0b8a0074171883305ae34dc15a81b3005e0e0c45185df0fd500be2ed8a06803b039c7ec8fd51ed63f747ed8075092213347a2814f01e23e4c41f84ae802b0b94212801100ce24dc0968027004a007c26a852d01ce13ac219862907c20f947ea8f6b001e3f6c2668f45029e03c47c9883f0b1e1e4c090400b80d2004421282e500ce33f4438801f004a490c32e910307c218a4039800900163f6c1578fbd04e601c2005c93719fa002c438912d0b8627542ef8cb2802314b40ad84c301ce009c00f802500e6109402282e509d6005434f8137241a0d640f082d909aa01a40aa83650182060467e82bb07420b5414e8645001a004200ac12d02b6007c17280150b020d8467e830700d20e7c1e44015884a429c0ad80e7004e007c0128073084a011417284eb19fa0a741b0924309aa01a40aa8101000603040c083070576019c008c629126e0f8400a8011069a3ec43f28fc6802b3d0c7978f4b1e7e3d240698075038a3782008c00f099a3dcc7d78fc11fc63f847ca8057038a034c13984910c7a01d4886400f99b6177c4f040038176076c080802a800300047c4801d08de00547d2800f1f5200447d384731e321b5472e83d5009a0024772843300063d0401880d100be1b8c1d481930d523e04075810909961f3c20e401d80123b94007843300063d040188fa901a2017c375873700223e9c24880011f12129c0ea801c802b00547d5800f0866000c7a080091dca00c40088fa7099a030c7d44015801e002477280011f1200447d384491f523e9446586e10eca3e0c2a386f8801f003c004800309fe13c40b4400f9f5200447d3800f1f4a0f3c0018f4100123b940188439119600fc371858d005d003e0078b8b1eb5003e0048003023642040b44009814e00247d58fa900223e9c0018f411f4a00f41e7843508e213341f887750eda151c38e80670a3a14642c684eb0251002604a800180223e9c00084911f51000600a81e300b6003c7d6803b1f46071c00a8fab00223e9c03a80031e8200040048ee50062033459380510dce0b1c38c883300de010a004c00f1f5a00ec7d1801503c6000c0008041001200dc16380551065002600a8fab03c600447d380031e82015c0048f5b1f5200d47d284cd08e2021a02ac1df02cd00de0078fad00763e8c0e380151f5600447d3807500063d0400087710e4200dc78c807700aa06547c081db01820b5c7d083b703de01be2c78fa880ab071c0088fa700ea1dc439080fe80a30154028400f802a078c007805b81023ea2007c03b1f460b3c0e380111f4e01d40018f41001e3b9402a8031019a014683e8b26801f003c7d2801503c6000c01ac44b00a1003e01d8fa3059e071c00a8fab00223e9c03a80031e82133401a8ee5001e015c0048f5b00de3c6402d808708e23ea2043c0111f4e0f3c0018f41007a0fc43b3876d0eca11b422d81090a8e064c0ca90f31f0101be23a8906801f00447d38075002a3eac01d8fa3038e0b3c01a8ee500063d04007805b1e32031c23a893b2305016e21982ee801f00547d5803b1f46003c020c0d51f51003e0088fa700ea071c16780351dca0f3c0018f41099a00f487c918319fe1c1c3b591050e420fc423784751e3201045e48c690326) (ReplayFast.packedGroup 6 0x2ec2c4409f929a0d840338001126e027c0548b468077487c01d40db8a8a1f02067c69901b902a612789b6813f2a64127897e80831ac42b080a906a6074201bc2a12332038c07480e10c7e036c1868ccd00ce2f6c0728501013e039c1f386b90cfa021c25a880d0f161ea402080cf06da00da070c0e901ca45e4070854e81d3039c03387ac81cf45e4072843304950396418830d0561038e0718581054216fc7318b1e81c745e412185be81c3038c816865d01c1038e323844b0bb9038635786730b7e40b4334917481bb0e8c1b140db8c3604fa065c0cb0541035e33986cc81ab409466583248167253405940d3897e00d2068c75d18cd031e0de86c681730a4c1f5874a812b1ae404a9179010e17c42eb89f6812b17a4043c087012902665cd82291a16168a04ac095011621c4046867e812b2c241b68be681172e84883402196fa33dc01089f4810f019c110808717d20db4045408d86f21a82045c087161617d44b94087a346298203bc2050ace06ec0ed882c808f025c4c2402f80e60002015d18d05710096415802110c1006e1b089370b8627540108b6c8033019c1b74017802e022c01785250032006c21380250d5e1ac491988cf179e07843a785f30ea2118a012c4270d3e12dc33a901319f641743b484d4803719d4407842b0d6638f200cc525002e022c017869f096e19d44a884250842178c35786630d621acc22c923300ee197a00bc08b06821a7c25b8675208600640158017084a006c2358e670f22174c4388533044e1abc012402b80321494821802f0d3e12dc33a8d5709c204543598e670a662d34113810c802f00642928133011600bc25b8867248e005c1ea810d005610ac176804d008e339c15c8e0302c9006629284b712a20e44446840f00310096358829b0a66223c14890af00d9006e2908951011600bc34f84b70cea46dc0438203043e470c3598409004a399c0a6801a8033399c045802f09ba0f54215841900321abc358845924662f3c15982db119e07842f94019896e19d432684cf021e0062045c02f011619341c2802f011619342d484b704a2101c42980c7081a161c05d8790811714943598663037a1ac4357802f096e087c270888f00da116403bc8cf039e42b2035c18d14da01aa00dc5af0bc6006c39f402f8cd600bc8169043005e0c8c19086670d3e12dc33a83910bda023414d402f86460c8404a802f00ee022a017c66716d6025419083230116034405c83210646026401780171cd602f405d80b50d3e161c212886b0d460c52068c0b90646199c20980bb1cd61ffc3f4873881730c8c33380b90826032405d8e6b0b0d02e6190878f012a0912017c4b70ad200bc6aa8cfb056d026633a866709b5025619087e2810f0fe41014027878a2b8a012d0a1084a009c1cb802504c60d6c37d40278646428a00cc027003e00940868087204a106c06a8019003e009406881bd19f9021e26183230032007c012852d0132021c37d8ce720ba2fcc0a885b7012a192c34b8ffb119d021e01284250646021c91490a2810f026422580b90ce616dc8fc8087031902e60128019048a0266111802500321094069835b0132003c1918ce70ba6078475b83aa8133098c71480b905a6026415c82a081ab009c00c816f0975034e19180270032009400f810d245610940b740d18ce610442db84e4819f1e2c3d4854916a9032606485810c66191c81982a0819b0dcc60e40c9818e008c31f86210855031e06481b1018d032606380bd20ce109431688031cc6003a063c0c70b7e03241d080c70a5a0f8c0348450819303242d283be81930324022804f019a0d6c83040cd847a0a82065c0932141032621086af0ce647e4906802b0432339a063c52b018a102c1fd920d21460e6c29580c580ce4422061cda31b4a1ada060c21910a902ce91f9063056502661598098815f185414c84f4815b14243a340a786f60db448e40a592be0f22051c36d06e62e7a04fd27706d1027618186250c81021628480848137312406b80c91dad0256816867323f2022e1ea802a8113140c34340878d621b048b9408589461642040c56d03723d3c17792270f9614bc48c407b87d21d1203ac0f3208901c60338b2e80df19d436d405f8c0e25aa01fc03f102e10a420088cc807b444401e8b1510e2029201ec34712ea00f42fa8b16807b017c587803d00de25d4038868f102e2334224903680df017c587897500de205c038c5df162101be02f8b0f12ea10142fb8ad4807b029402f8b0f00de00f4572406f80be2c3c0838ad5093e01c41f3852300dd01c602f8b0f102e2c442ef897480df3acc582817115f5017e2f5897480bb07e43dc405b80ce2fc402b805a807b15a401e405b954e0dcc5d1405786be015620186a680a3418c1334049818a021441b404196162c0c5758857068d00563398515002900ee234830480630bf4850401da12e16ea00ac041010607dc00e8041002a020c0188cb1007619cc05b81db03c2077c2bc8d2700da36ec323863f214e3b2440b804b00a21adc5b5859500920b1449a405180ce0d84193886d078101261a5875502c900760208083003a15e40fb401d802a020c02a801d04de18fa00ec01d0dc9010600a8049008245e402840418092020c00a805700821d6c535805480af01240338a5e809318fc00a80490b1609bc0188cb10106)))) (q (q (ReplayFast.packedGroup 6 0x19c006844b005a07d4275802f071e00ca017c01b0c8e19c433a84cd005e336c0208e3a806707d4275801b0c8e001403386710cea39847458ebb04e618f40a28175049100be33986710cea13342d98cd0805b006c32386730ce23a4c7278ecb1d7a18f42d98d0e805300140338017001a006c339867102aa365c6d08279141a16cc2258daa800b003400d8029097a0012014c9ed0019001600682ef001a005c0aa8161005a002403386b50ce219d40df802f000a00a47078d691c9e067c2a581f48053019c33986710051001600d8d971b420a94002402f8012003433986710cea2a1453c805907da22b46d5402d802e056c006401d801a01a400b814902c2006c33887cd19ae029200bc00d002e0074226802380363a1400686710cea3aa40168145004609cc0178e3e805b006c3398671084a191c2e9401d8012007474e84371d49007600686730cea22b200bc00d0ce619d47528017001210dc4568e9c802f0034226801b1d0a3a9431e8083002e003435a859b01be1bfc170800104e61312006c00d002f006c32340118d6a1e32006c00d003619cc33880110b82005c00e84c5005a34f47378e57190e00e4783402d8ce20074262801700221704006801b0ce6010c1208925042200b464380331cca24fc01cd0b50dc2401c03240338c7a1312016c01d0096131200ec00d003a09f4016401d8036003401d8e56802f006c33980170482086c8c2829d17e6014c00e8e8f1a7a35cc01c8e8a803b007400b821b17e6014c3398241053a4614006803304e239946b68e61007311dc21c88a880670074006802d807634d200ec017230a086c5f98053009e00b43398241053a003400d84c5003a026c02586b5091e19cc33a863d1cca360c75d82bf051610cc03080490dd21b6478f401d80363a3c69e8d731d1600e412d401780221704006801b0ce619c433a803f098a010c7478d3d1c76395c0198213003a0a7415c845f002e401c230817708461b842f385b3216a17544f78e8b04aa013422480b1083a3a4c23785030475010e006803f098a010c025c63d1a9d010e006803f098a010c31e8e6480870044338800d007e131402080330b8219cc4a190b50dc2401c44140418c7a393201fc03f008234c41388e32808309dc135403f803634f471d826d1cad007600885c1001a006c33986710ffa1314803801d0c7a353c7328e4d190e08b44a1401d8ce219cc00d80151c75003633986710ba6006c35a8673003a3a3c0208219007e03041208e8b091e35cc00689248083010400d801d1a7a38ec13d84c48083006c00e8e8f0c6e173474a401d803a18e431e85cd1d9900fe02983b8803b007413e84c4803b353c31e801b0d6a19cc26282791a6208641dc80c10482014c2478d1f124a3524006d23f08ee003400e403b803609d41398d3c806f27841f789d48063019c2984025826a15aa011c6730ce219d400381450cae08cc09a8cec8037019c338801b00c60d1200dc6710ce6006c2c9401f982230343068c08803b19cc338879a80370db42b740178ce619c4212845e802b019c01440118ce619c42e94009801200446ea909c8013004400490e92139002600b801b002a0a7c00480108037004484480150c5d005e00a80170c5e006c81d801080370a0401f801515b2033400bc015002e006c1978ad8803700fc1404017a112004200ac017002a0baa00bc01100be000c2ec890a802b177c02f401180ce47d2007c1f1244a1a748af804b018d000e0018037001e004434787c68023003c0018037206e08dc3e3400f86be049a004cc9b0b05000e5cd88710ce60024001800f017602fc0f080110afa43ac036903d002a019c193836104c2000400b85a5003a130200bc26f126e17147e740158ce61d4c67385a504c500460018871002a160c0088c9b2141004600a80030b06003c05d804110e24282007c015000616240018009002a003c2c386b101a5003e00885bb0b4e003c2154011800621c40048b9b00221a4473b86a711a613cc174801706b100465cd88d3002221c4001800919ce005e7ff8042802321c404f4003973621c404e8099000603242c0806705d209841d28eb10dfa24dc0128d2f013e0aca001d1790132000c0088e671a5e0aca008d20501320ad4185828900072e6c469917d001221c42bf81df019e43ac0338011047a481400b85a70b6e000c244801b1d0e05647584017901640b2008c1df016e2e6c2dd85bf056e169c3f18485036a000a004c009002218cc335902d001245e4405401190e200245cd8015003e02ec19280c90dbe1612004c66b003a40b42dd866d173621c400a803100f2007c011807d016a02ec05e80a9064a161c0c780171992158420b825700ea004400483390fdd00c601880dd002a160c3b1866b0b7640b4330866710e200ec02e854d01aa08746c880412141035600a816b02c6137406b8c9b0a890176335881b01e603e43e2403b8cc221c401d90e3058a0d8201dc66b205a198433386730a9a00ec1ae90370a7640fc06a403b8cd60074438801500820d8419c920d1832036a018c871207a00ec1b082c5006100ee81e866b003a40b42dd8667173621c407082fd01c60c9402e8413023204cc38580e5069e07847ff803a81cb01cc0b1848d047d038e09680f309e219ba070c52d1036002409680f302d1037600a91e28153) (q (ReplayFast.packedGroup 6 0xdc02d80470082017c02c81fd0ede011401790750b221ed4005916f204e44bc1f3881700d1005601b806b009a177c03f400f80d600dc31a80c500c600341b6806700b6011c0078059003e1342007c063006e18d41b68067002a0184062800d00b6003c01b8093008a00bc01a85df001500d6212804f00261edc26980350f2a0c64194401580c600dc062800d06da016c0338015012601142ef800b084a013c009831709a500be02d84a100890006000805d005e010c02984eb00de163403b86af007601440388049216e1eac03e4053806e0004029800106da01bc024807700861634038805100ea12cc017807b10ca01fe212800a80a70db4029406f8c3601740004043818a018c01d806f007900ee1b6800180c603140378001001601dc02185df00750006022801900b6020403c804100ee010c04186af1a6e1094000804f062e01fa040c02f008a006403b804300b61284357808100d217ac01d408380ee0182040c05900b634dc5a7800100be1eaa03fc013009e203201fc61b003100d601f803480f7115403d4079a086148c00c4071807a01e4038407d8002007203dc0131682348c23c407380c601be0068018802b01a41198007002900262f2800880cb17c4004404f8a1e0022026c5f7001100062b0800080971574000403f897e000201cc6b1000100de0398064800f001c0398070800f18d42c9804f007e00e40398019018a01c400380370015001e038800d007a01342d28007009212e4821811700a641dc03d8401071a01bc025400780e20144006803d0942132c03e877922de001c212800918fe0fa423e84d300fe040c0fe8a96800f132c029800724e901f6265803d0f6a01f4212800720e901f63da84cb007a31fc83a40378bbe00da03dc0ad07b2002201cc073000200fc01c8070809f013c038803f007200040de8d3a809f21c4027836b009901e62508050807300bc32480510cee024c01c407780e61a34871807322f240f421740758af60002039c0c510e2018a036c49d001100e601c8371009901ae1b6803a80cf019c5ed406980ce3e1200fc067003d019603382f280c7019c1a2406180ce15ba02fc0670bc10176033884a80b3019c5f0405380ce2c0a028c06715d5013e0338ac8809b019c558404b80ce2a62024c06715ed011e0338c10808b019c5e6404380ce3032020c06717b100fe0338b328077019c4d1403980ce23fa01bc06712fd00c62eb8008805f019c4e88c08805b029c16f402980520002009c3e90011003e00686af0d62003c0fe802c801f004c0fe8031012e003c0fe86b3005e06e43578155078e36dc0fe86b3005e06e40aa800d0d621abc1cc8586805f004c0fe8031012e0c043318665229220e400782ef232e45642dd803706b63904227802f1d3d00de35886af22ae32c403640318d660adc05081ba80271acc0fe801303fa1ac4357800d005b233c1e44013855e46040dd400f8d6232c41dd400d92060ebc40a800f001a00c40078815075e003420a8903005a117a007c815040a159c69b922500ee003c048803700263fec2948428806f0d6c035402f80ce3e1465e8233006d00b6011817f05de194a015c505001100160028572805300145af4027800a3fe2011c0051b7500860029016803b001435b401b8abe0002008ceb3000100360028567040a011c7fc80970f86023c0508245056d00060458027003600748bf85010046003400480011ba242248d89221196a0dfc008849d0cf6025411040018042000400e908913ca009c00d8023001201ec4f94021804e006c00e8029004600245bd908900f62dd2000c01b004600241f484cb08de0074006802903fa0d7c1e58001082a00ac18488690482014401082311f3900ae013801b004600247e9849d093e33d2000c01d0052008c004800310d20144000824f0bee33e2013c01d1206003200dc023003a0034014802b004e006c3b0802c8037006c00e800d0052008c04a802d83fa0d7c8d880810e4e0c4c0d687c28057008c00e800322fe003401481fd06be46c4753886908ae090401082310056020487f81570c1d00ae0468ae280470074172801d232e007401581070866021c0118c3715421a0c0168c3f0a0600bc019c6bb0fee1e14276402f803a000c0118c470866021c3068c44805b007400691430cb647b2015c01d232e00ac011801d0a861b944d685d9188500ae011801d232e3102014d1af003900968dc91b280470dac1b98aa4803b019c5aa401b97c60db4583401787da0022008d19700123744910908906be374465f8cb5000621a46618cc123320214110400d801a0db43dd400d922e0dec5524005801a00440ad86b5002e14042cd80050036190c00e86730ce219d42e98425108605142f580248023001400d86430052007400b8501001a1ad433986710cea008c7558e851d3a3a9400881750c76053c03880c3129e133419a4029803a112c006401d800a006c33986710c86117a00bc0050036190400b86710ce6174c0028ed100363a4c31c800d0caa19442e880731c9e09e42624017801a113448984f102c2055c002800d0ca216ac03982ef00360ae400686b50ce63aa471f80c31aee057470e81bf118100160068017005219cc120804517e6055400d802b0292036467d815b00e60014328865912be0d6400e4029802e00340b08029000a) (ReplayFast.packedGroup 5 0x254c00480030596001c004896f001a00f4027800112ee005c0148701233601b44b6400d80120054001807711ee00e44bc8021001a0ddc0ba88c2801b001c004800300ee23dc00e89710d0625bc01e8503006500260188009001a012c01c8b18801b000c004803100022c6403e806f0032024c89a800d007900260298008801b001c018800300ee2c84578801500862bf41ba90b9011228cc00d800c80a7001c2e080530062012c578800300ee00745908afd0ab200840194053800e1404018800300ea0004038865b15e22bf4281803d00460972018c07900c90056002804b00aa015c02c80530006001c037807d0102140400a803080af01542ec805680970004001c08d011e00dc2ef8095009601cc001806a80e700dc04785eb012101ae003823d102e0f5401c84168097023c01b85eb006e024476485df012900d647b91e100ad0036003800c800b00d400f80190d5e01ac002403180c2004400b91b9204d003e1b9800e804344d401840078042001c5488074806300640188613109e00c4309804b00e601e4018801f00021a0403080110056006402680170f2d012e00c804a80e7008401885c100ea01cc042407980fe0202018c0310c2e0d1a018c031049e00da018c3730061010600b859f0056193a018c041006201042cf831b0d02022c19887590dba1f543fd8079002212c400e806080f301e48ae80608117184c35c86090c7e025a020c61306e60244000836d0081006e0af801a8087022c00d403b8076010a022c07711ed004e008801700260172007c36d0089000e00780ca8003000c0004097801e034204ac00f04bd024e2a080008123003c19e408f801e0cfa046c00f0541022e00782e8810f149c0004085801e2d4a041d1cb00010206871800080ff100c000407d8dca000203dc53d000101d681b800080e71a4c00040718d220002037c68f000101ae346800080d3003c6154067801e3132031c00f12510186007882080bf003c614405d801e309a02dc00f189501660078ac280af003c4b44055801e2b02029c00f15950146007892a809b003c5a8404b801e2d5a024c00f18c5011e0078c5c808b003c59a4043801e2632020c00f175500fe0078ba68077003c1b68968807349c40004037801e476a01ad1a3000100be00780a2804314ec000401fa07a000200ec2e50001006e02a8000803346bc00040158a5e0002008caa1001f015c000400d8172173a005c03900360072003c00100f2012c2b18e87015500060628001007e01cc0008011000201e4055400180c6002c0038001004215b400c400b8032002c35780270001002e1b68015001e040c0628063001a))) (q (ReplayFast.packedGroup 3 0x3e048806500750036011800100120dec03140018032003c00f8001002a0034025804d049e1704001801300ee00a40ba801d0155004e0038011005202cc0578023004e016c02e8013009e01b48cd401f8096003412e401586e60022000c00d0012000c0008310801f0034025812e801b001c0088009001a0064007400d802a17640064015803e167c004801d002a12c40174015803a0084344831b0faa00543fa86bb00c1007e004802b003e00ba015c0090636010200ac0210d0a1af2006c045000500260018009002a021c4b88007001225bc006800112ee005c01590270f16339403b88f70d0600d435f40158012) (q (ReplayFast.packedGroup 2 0x1bc001801b00e90006000800906da00fa001c003000a003c01c800100590016003800f003a0184048800d000a004400080290026005402f8067004a011a00ac007003a0184008807d0a02409c3c5916f0f52453c7f6806908aa0122009c007001e0244008800107de00e402f400d810601ec03a865b0019) (ReplayFast.packedGroup 1 0x12c0048373000e00240088091000600dc119800100de01d428080050072005c1bd80510b6a002a002c08d0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36085 : (runProg 6 (evenMask 217) (s36085,get4 s36085 0) p36085).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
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
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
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
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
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
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h52 h64 h76 h84 h90 h93 h99 h104 h111 h116 h117 h118 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u94 := (R u30 Z1500 30)
  have u35 := (R u99 Z1765 99)
  have u103 := (R u111 (R u99 (R u71 Z2021 71) 99) 111)
  have u47 := (R u111 Z2401 111)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s36085 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4060 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z798,(R Z5172 u84 84),Z798,Z798⟩,⟨Z1746,(R Z5578 u93 93),Z1746,Z1746⟩,⟨Z2735,Z6264,Z2735,Z2735⟩⟩,⟨⟨Z259,Z4432,Z259,Z259⟩,⟨Z1032,Z5296,Z1032,Z1032⟩,⟨Z1957,Z5681,Z1957,Z1957⟩,⟨(R u57 Z3029 57),Z6480,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z436,(R Z4951 u90 90),Z436,Z436⟩,⟨Z1210,(R Z5387 u90 90),Z1210,Z1210⟩,⟨Z2242,Z5838,Z2242,Z2242⟩,⟨Z3390,(R Z6896 u104 104),Z3390,Z3390⟩⟩,⟨⟨Z625,(R (R Z5087 u84 84) u90 90),Z625,Z625⟩,⟨Z1554,(R Z5484 u117 117),Z1554,Z1554⟩,⟨(R u111 Z2446 111),Z6080,(R u111 Z2446 111),(R u111 Z2446 111)⟩,⟨Z3690,(R Z7322 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4172 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z849 65),(R Z5191 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u99 Z1793 99),Z5595,(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨Z2856,Z6314,Z2856,Z2856⟩⟩,⟨⟨Z298,Z4596,Z298,Z298⟩,⟨(R u30 Z1078 30),(R (R Z5330 u90 90) u93 93),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2044,Z5706,Z2044,Z2044⟩,⟨Z3071,(R Z6546 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R Z515 u12 12),(R Z4976 u93 93),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u121 Z1276 121),(R Z5407 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2270,Z5956,Z2270,Z2270⟩,⟨Z3469,(R Z6993 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u30 Z664 30),(R (R Z5112 u84 84) u93 93),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1597,(R Z5513 u93 93),Z1597,Z1597⟩,⟨(R u57 Z2512 57),Z6126,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3727,(R Z7578 u28 28),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4272 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z5210,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u52 Z1835 52),Z5626,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z6364 u28 28),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u103 103),(R Z4904 u84 84),(R (R u71 (R Z333 u67 67) 71) u103 103),(R (R u71 (R Z333 u67 67) 71) u103 103)⟩,⟨(R u7 Z1137 7),(R Z5346 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2123 121),Z5763,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z6654 u104 104),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z576 76),Z5042,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1375,(R Z5426 u93 93),Z1375,Z1375⟩,⟨(R u76 Z2287 76),(R Z5990 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3519,(R Z7097 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z705,(R Z5131 u84 84),Z705,Z705⟩,⟨Z1649,(R Z5529 u93 93),Z1649,Z1649⟩,⟨Z2613,Z6178,Z2613,Z2613⟩,⟨Z3801,Z7711,Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z164,Z4364,Z164,Z164⟩,⟨(R (R Z964 u67 67) u84 84),Z5246,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1897,(R Z5648 u117 117),Z1897,Z1897⟩,⟨(R u121 Z2957 121),Z6418,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4931,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1174 71),(R Z5363 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2183,Z5795,Z2183,Z2183⟩,⟨Z3351,Z6805,Z3351,Z3351⟩⟩,⟨⟨(R u76 Z592 76),(R Z5070 u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5448,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2384 126),Z6038,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3611,Z7242,Z3611,Z3611⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R Z5155 u84 84),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5557 u93 93),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u52 Z2674 52),Z6220,(R u52 Z2674 52),(R u52 Z2674 52)⟩,⟨Z3859,Z7807,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4112,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u76 Z802 76),(R Z5178 u84 84),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1753,(R (R Z5582 u93 93) u117 117),Z1753,Z1753⟩,⟨Z2825,Z6278,Z2825,Z2825⟩⟩,⟨⟨Z270,(R Z4453 u117 117),Z270,Z270⟩,⟨Z1044,Z5305,Z1044,Z1044⟩,⟨(R (R Z1973 u104 104) u118 118),Z5688,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u57 Z3033 57),Z6500,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z462 u12 12),Z4964,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1223,(R Z5394 u90 90),Z1223,Z1223⟩,⟨Z2247,Z5850,Z2247,Z2247⟩,⟨Z3417,(R Z6907 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R Z646 u93 93),(R Z5095 u84 84),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1560,Z5498,Z1560,Z1560⟩,⟨(R u111 (R Z2452 u103 103) 111),Z6100,(R u111 (R Z2452 u103 103) 111),(R u111 (R Z2452 u103 103) 111)⟩,⟨Z3696,(R Z7413 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4180 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z856 65),(R Z5196 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u103 103),Z5603,(R (R u99 (R Z1813 u67 67) 99) u103 103),(R (R u99 (R Z1813 u67 67) 99) u103 103)⟩,⟨(R (R Z2872 u103 103) u117 117),Z6328,(R (R Z2872 u103 103) u117 117),(R (R Z2872 u103 103) u117 117)⟩⟩,⟨⟨(R u7 Z308 7),Z4640,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1103,(R (R Z5334 u90 90) u93 93),Z1103,Z1103⟩,⟨Z2054,Z5738,Z2054,Z2054⟩,⟨(R Z3120 u128 128),(R Z6554 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u76 Z520 76),Z4986,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5412 u90 90) u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u76 Z2275 76),Z5966,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3475,Z7038,Z3475,Z3475⟩⟩,⟨⟨Z680,(R Z5117 u84 84),Z680,Z680⟩,⟨(R Z1602 u93 93),(R (R Z5517 u93 93) u117 117),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u121 Z2542 121),Z6136,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3733,(R (R Z7592 u28 28) u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4295 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5227 u93 93),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u99 Z1846 99),Z5631,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u57 Z2939 57),Z6378,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4909 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1145 7),(R Z5350 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2131,Z5771,Z2131,Z2131⟩,⟨Z3317,Z6672,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z580 76),Z5050,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1379,(R Z5430 u93 93),Z1379,Z1379⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z5998,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3525,Z7162,Z3525,Z3525⟩⟩,⟨⟨(R u7 Z716 7),(R Z5135 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5537 u93 93),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u99 Z2655 99),Z6186,(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3808,(R Z7735 u28 28),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4384 u93 93),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z969 u67 67),Z5252,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R (R Z1921 u103 103) u117 117),Z5652,(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,⟨(R u121 Z2961 121),Z6434,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4938 u90 90) u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1187,(R (R Z5369 u90 90) u117 117),Z1187,Z1187⟩,⟨Z2188,Z5802,Z2188,Z2188⟩,⟨Z3357,(R Z6829 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z5075 u84 84) u90 90),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1461,Z5457,Z1461,Z1461⟩,⟨(R u126 Z2391 126),Z6046,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3633,(R Z7251 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R Z779 u12 12),(R Z5159 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1723,(R Z5564 u93 93),Z1723,Z1723⟩,⟨(R u52 Z2678 52),Z6238,(R u52 Z2678 52),(R u52 Z2678 52)⟩,⟨Z3864,Z7839,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4128 u84 84) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z811,(R (R Z5183 u84 84) u117 117),Z811,Z811⟩,⟨Z1757,(R Z5586 u93 93),Z1757,Z1757⟩,⟨Z2829,Z6296,Z2829,Z2829⟩⟩,⟨⟨Z290,Z4504,Z290,Z290⟩,⟨Z1050,(R (R Z5313 u90 90) u93 93),Z1050,Z1050⟩,⟨(R u7 Z1981 7),Z5695,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3047 121),(R Z6516 u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4968 u93 93),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1230 u84 84),(R Z5398 u90 90),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2254,(R Z5863 u117 117),Z2254,Z2254⟩,⟨Z3427,Z6923,Z3427,Z3427⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z5104 u84 84) u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1574,(R Z5505 u117 117),Z1574,Z1574⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6108,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3712,(R Z7444 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4200 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z877,(R Z5201 u90 90),Z877,Z877⟩,⟨(R (R u99 (R Z1817 u67 67) 99) u103 103),(R Z5613 u117 117),(R (R u99 (R Z1817 u67 67) 99) u103 103),(R (R u99 (R Z1817 u67 67) 99) u103 103)⟩,⟨(R Z2876 u103 103),Z6348,(R Z2876 u103 103),(R Z2876 u103 103)⟩⟩,⟨⟨(R u7 Z316 7),Z4688,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1123 u94 94),(R (R Z5338 u90 90) u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2086 57),Z5745,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6580,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u76 Z526 76),Z4995,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R Z1363 u28 28),(R Z5416 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2279,Z5974,Z2279,Z2279⟩,⟨Z3495,Z7055,Z3495,Z3495⟩⟩,⟨⟨Z691,(R Z5122 u84 84),Z691,Z691⟩,⟨Z1606,(R Z5521 u93 93),Z1606,Z1606⟩,⟨Z2560,(R Z6150 u104 104),Z2560,Z2560⟩,⟨Z3739,Z7629,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4313 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z935,(R (R Z5231 u93 93) u117 117),Z935,Z935⟩,⟨(R (R Z1870 u104 104) u116 116),Z5638,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u121 Z2949 121),Z6398,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4918 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1158 71),(R Z5354 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5777,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3321,Z6698,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z584 76),Z5055,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1389,Z5437,Z1389,Z1389⟩,⟨Z2330,(R Z6012 u104 104),Z2330,Z2330⟩,⟨Z3548,(R Z7178 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R u71 Z736 71),(R Z5142 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1668 1),(R Z5542 u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2661 u116 116),(R Z6196 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3825,(R Z7742 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4403 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z976,Z5265,Z976,Z976⟩,⟨Z1925,Z5665,Z1925,Z1925⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6452,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4943 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1197,(R Z5376 u90 90),Z1197,Z1197⟩,⟨(R u111 (R u99 Z2220 99) 111),Z5814,(R u111 (R u99 Z2220 99) 111),(R u111 (R u99 Z2220 99) 111)⟩,⟨Z3375,Z6887,Z3375,Z3375⟩⟩,⟨⟨Z602,(R (R Z5079 u84 84) u90 90),Z602,Z602⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5466,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u111 Z2428 111),Z6056,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3661,Z7264,Z3661,Z3661⟩⟩,⟨⟨(R u76 Z785 76),(R Z5164 u84 84),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1734,(R Z5570 u93 93),Z1734,Z1734⟩,⟨(R u52 Z2682 52),Z6246,(R u52 Z2682 52),(R u52 Z2682 52)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4144 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z840 65),(R (R Z5187 u84 84) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1761,Z5591,Z1761,Z1761⟩,⟨Z2837,Z6304,Z2837,Z2837⟩⟩,⟨⟨Z294,Z4552,Z294,Z294⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5325 u90 90),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2036,Z5700,Z2036,Z2036⟩,⟨(R u121 Z3057 121),(R Z6534 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4972 u93 93),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1235,(R Z5403 u90 90),Z1235,Z1235⟩,⟨(R Z2266 u12 12),(R Z5869 u117 117),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3443,(R Z6961 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u30 Z655 30),(R (R Z5108 u84 84) u93 93),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1585,(R Z5509 u93 93),Z1585,Z1585⟩,⟨(R u111 Z2487 111),Z6118,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3718,(R Z7491 u28 28),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4248,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z887,(R Z5205 u90 90),Z887,Z887⟩,⟨Z1831,Z5618,Z1831,Z1831⟩,⟨(R u52 Z2885 52),Z6356,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4716 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5342 u90 90),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u121 Z2115 121),Z5755,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3211,Z6600,Z3211,Z3211⟩⟩,⟨⟨(R Z545 u67 67),(R Z5008 u117 117),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1370,(R Z5420 u93 93),Z1370,Z1370⟩,⟨(R u76 Z2283 76),Z5982,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3503,Z7070,Z3503,Z3503⟩⟩,⟨⟨(R Z701 u94 94),(R Z5126 u84 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u30 Z1620 30),(R Z5525 u93 93),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R (R Z2607 u116 116) u118 118),Z6170,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3763,Z7661,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4340,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z942,Z5236,Z942,Z942⟩,⟨Z1888,Z5644,Z1888,Z1888⟩,⟨(R u121 Z2953 121),Z6408,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4924,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1167 71),(R Z5358 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2171,(R Z5783 u117 117),Z2171,Z2171⟩,⟨Z3326,Z6789,Z3326,Z3326⟩⟩,⟨⟨(R u76 Z588 76),(R Z5065 u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1393,Z5441,Z1393,Z1393⟩,⟨Z2346,Z6030,Z2346,Z2346⟩,⟨Z3574,Z7201,Z3574,Z3574⟩⟩,⟨⟨(R u71 Z745 71),(R Z5150 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1694 65),(R Z5549 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u52 Z2670 52),Z6212,(R u52 Z2670 52),(R u52 Z2670 52)⟩,⟨Z3839,(R Z7758 u28 28),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4412 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u52 Z983 52),Z5275,(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5670,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z3019 57),Z6462,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4947 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1203,(R Z5381 u90 90),Z1203,Z1203⟩,⟨(R u111 (R u99 Z2226 99) 111),Z5829,(R u111 (R u99 Z2226 99) 111),(R u111 (R u99 Z2226 99) 111)⟩,⟨Z3384,(R Z6891 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z618,(R (R Z5083 u84 84) u90 90),Z618,Z618⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5480,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u111 Z2437 111),(R Z6064 u28 28),(R u111 Z2437 111),(R u111 Z2437 111)⟩,⟨Z3672,Z7295,Z3672,Z3672⟩⟩,⟨⟨(R u76 Z791 76),(R (R Z5168 u84 84) u117 117),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1740,(R Z5574 u93 93),Z1740,Z1740⟩,⟨(R u52 Z2686 52),(R Z6256 u28 28),(R u52 Z2686 52),(R u52 Z2686 52)⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4068 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z799,(R Z5173 u84 84),Z799,Z799⟩,⟨Z1749,(R Z5579 u93 93),Z1749,Z1749⟩,⟨(R (R Z2740 u54 54) u61 61),Z6272,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z267,Z4440,Z267,Z267⟩,⟨Z1034,Z5298,Z1034,Z1034⟩,⟨Z1959,Z5682,Z1959,Z1959⟩,⟨(R u57 Z3030 57),Z6492,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z440,(R Z4952 u93 93),Z440,Z440⟩,⟨Z1212,(R Z5388 u90 90),Z1212,Z1212⟩,⟨Z2243,Z5841,Z2243,Z2243⟩,⟨Z3412,Z6897,Z3412,Z3412⟩⟩,⟨⟨Z626,(R (R Z5088 u84 84) u93 93),Z626,Z626⟩,⟨Z1555,Z5487,Z1555,Z1555⟩,⟨(R u111 (R Z2448 u103 103) 111),(R Z6082 u104 104),(R u111 (R Z2448 u103 103) 111),(R u111 (R Z2448 u103 103) 111)⟩,⟨Z3691,(R Z7353 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4176 u84 84) u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z851 65),(R Z5193 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u99 Z1794 99),Z5596,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2858,Z6316,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z304 7),Z4600,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1079,(R (R Z5331 u90 90) u93 93),Z1079,Z1079⟩,⟨Z2047,Z5715,Z2047,Z2047⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6548 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4977 u93 93),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u121 Z1277 121),(R (R Z5408 u90 90) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2271,Z5960,Z2271,Z2271⟩,⟨Z3470,(R Z6995 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u30 Z666 30),(R (R Z5113 u84 84) u93 93),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1598,(R Z5514 u93 93),Z1598,Z1598⟩,⟨(R u57 Z2518 57),(R Z6130 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3729,(R Z7588 u28 28),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4276 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z913 u84 84),(R Z5222 u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1836,Z5627,Z1836,Z1836⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),Z6366,(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩⟩,⟨⟨Z334,(R (R Z4905 u84 84) u90 90),Z334,Z334⟩,⟨(R u7 Z1139 7),(R Z5347 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2125 121),Z5765,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u111 Z3254 111),(R Z6656 u104 104),(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨(R u76 Z577 76),Z5045,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1376,(R (R Z5427 u93 93) u117 117),Z1376,Z1376⟩,⟨(R u76 Z2288 76),(R Z5992 u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3521,Z7127,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z707 7),(R Z5132 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1653 u94 94),(R Z5530 u93 93),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u52 Z2618 52),Z6180,(R u52 Z2618 52),(R u52 Z2618 52)⟩,⟨Z3803,Z7722,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4372 u93 93),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R (R Z966 u67 67) u84 84),Z5248,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1902,(R Z5649 u117 117),Z1902,Z1902⟩,⟨(R u121 Z2958 121),Z6428,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4935,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1175 71),(R Z5365 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2185,Z5796,Z2185,Z2185⟩,⟨Z3352,Z6807,Z3352,Z3352⟩⟩,⟨⟨(R u76 Z593 76),(R Z5071 u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u30 Z1449 30),Z5449,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u126 Z2386 126),Z6040,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3613,(R Z7243 u104 104),Z3613,Z3613⟩⟩,⟨⟨Z758,(R Z5156 u84 84),Z758,Z758⟩,⟨(R u65 Z1703 65),(R Z5560 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u52 Z2675 52),Z6232,(R u52 Z2675 52),(R u52 Z2675 52)⟩,⟨Z3860,(R Z7811 u104 104),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4121 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u76 Z803 76),(R Z5180 u84 84),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1754,(R (R Z5583 u93 93) u117 117),Z1754,Z1754⟩,⟨Z2826,Z6280,Z2826,Z2826⟩⟩,⟨⟨Z287,Z4464,Z287,Z287⟩,⟨Z1046,(R Z5307 u117 117),Z1046,Z1046⟩,⟨(R (R Z1974 u104 104) u118 118),Z5691,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u57 Z3034 57),Z6502,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z467 76),Z4965,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1224,(R Z5395 u90 90),Z1224,Z1224⟩,⟨Z2248,Z5854,Z2248,Z2248⟩,⟨Z3422,Z6919,Z3422,Z3422⟩⟩,⟨⟨Z647,(R Z5101 u84 84),Z647,Z647⟩,⟨Z1564,(R Z5499 u117 117),Z1564,Z1564⟩,⟨(R u111 (R Z2453 u103 103) 111),Z6102,(R u111 (R Z2453 u103 103) 111),(R u111 (R Z2453 u103 103) 111)⟩,⟨Z3707,(R Z7418 u104 104),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4184 u84 84),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z859,(R Z5198 u90 90),Z859,Z859⟩,⟨(R (R u99 (R Z1814 u67 67) 99) u103 103),Z5607,(R (R u99 (R Z1814 u67 67) 99) u103 103),(R (R u99 (R Z1814 u67 67) 99) u103 103)⟩,⟨(R Z2873 u117 117),(R Z6330 u104 104),(R Z2873 u117 117),(R Z2873 u117 117)⟩⟩,⟨⟨(R u7 Z311 7),Z4668,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1105,(R (R Z5335 u90 90) u93 93),Z1105,Z1105⟩,⟨Z2055,Z5740,Z2055,Z2055⟩,⟨(R Z3121 u116 116),(R Z6566 u28 28),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4987 u117 117),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1341,(R (R Z5413 u90 90) u117 117),Z1341,Z1341⟩,⟨Z2276,Z5968,Z2276,Z2276⟩,⟨Z3488,Z7042,Z3488,Z3488⟩⟩,⟨⟨Z682,(R Z5118 u84 84),Z682,Z682⟩,⟨(R Z1603 u93 93),(R Z5518 u93 93),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u121 Z2547 121),Z6138,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3735,(R Z7593 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4300 u90 90) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z917,(R Z5228 u93 93),Z917,Z917⟩,⟨(R u99 Z1848 99),Z5632,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u57 Z2940 57),Z6380,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4912 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1146 7),(R Z5351 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2136,Z5772,Z2136,Z2136⟩,⟨Z3318,(R Z6674 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z581 76),(R Z5051 u117 117),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1384,Z5431,Z1384,Z1384⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6000,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3545,(R Z7166 u104 104),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z719 7),(R Z5136 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5538 u93 93) u117 117),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u99 Z2656 99),Z6188,(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3821,(R (R Z7736 u28 28) u104 104),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z4388 u93 93),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z971,Z5253,Z971,Z971⟩,⟨(R Z1922 u117 117),Z5660,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2962 121),Z6436,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4939 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1193,(R Z5371 u90 90),Z1193,Z1193⟩,⟨Z2189,Z5804,Z2189,Z2189⟩,⟨Z3359,Z6884,Z3359,Z3359⟩⟩,⟨⟨(R u76 Z597 76),(R (R Z5076 u84 84) u90 90),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5459,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u126 Z2393 126),Z6048,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3635,(R Z7256 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R Z780 u12 12),(R Z5160 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1724,(R Z5565 u93 93),Z1724,Z1724⟩,⟨(R u52 Z2679 52),Z6240,(R u52 Z2679 52),(R u52 Z2679 52)⟩,⟨Z3866,(R Z7845 u104 104),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4131 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z814 1),(R Z5184 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1758,Z5587,Z1758,Z1758⟩,⟨Z2830,Z6298,Z2830,Z2830⟩⟩,⟨⟨Z291,Z4508,Z291,Z291⟩,⟨(R Z1070 u93 93),(R Z5314 u90 90),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1987 7),Z5696,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3048 121),Z6518,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4969 u93 93),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1231 u84 84),(R (R Z5399 u90 90) u117 117),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2256,(R Z5864 u117 117),Z2256,Z2256⟩,⟨Z3428,Z6934,Z3428,Z3428⟩⟩,⟨⟨Z652,(R (R Z5105 u84 84) u93 93),Z652,Z652⟩,⟨Z1578,Z5506,Z1578,Z1578⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6110,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3713,(R Z7452 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4224,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z879,(R Z5202 u90 90),Z879,Z879⟩,⟨Z1818,Z5614,Z1818,Z1818⟩,⟨(R (R Z2877 u103 103) u117 117),Z6350,(R (R Z2877 u103 103) u117 117),(R (R Z2877 u103 103) u117 117)⟩⟩,⟨⟨(R u7 Z317 7),Z4700,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5339 u90 90) u93 93),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u57 Z2089 57),Z5750,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3198 126),(R Z6584 u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 Z529 76),Z4996,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R Z1365 u28 28),(R Z5417 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2280,Z5976,Z2280,Z2280⟩,⟨Z3498,Z7056,Z3498,Z3498⟩⟩,⟨⟨Z693,(R (R Z5123 u84 84) u117 117),Z693,Z693⟩,⟨(R u30 Z1608 30),(R Z5522 u93 93),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u52 Z2576 52),(R Z6152 u104 104),(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3756,Z7642,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4316 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z938,(R Z5232 u93 93),Z938,Z938⟩,⟨Z1871,Z5641,Z1871,Z1871⟩,⟨(R u121 Z2950 121),Z6400,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4919 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1161 71),(R Z5355 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5778,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3322,Z6700,Z3322,Z3322⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z5057 u84 84) u90 90),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1390,Z5438,Z1390,Z1390⟩,⟨(R u111 Z2332 111),Z6014,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3550,Z7187,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z739 71),(R Z5143 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1669 1),(R Z5544 u93 93),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u52 Z2667 52),Z6198,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3830,(R (R Z7743 u28 28) u104 104),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4404 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u52 Z977 52),Z5266,(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z1928,Z5666,Z1928,Z1928⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6454 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4944 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1198,(R (R Z5378 u90 90) u117 117),Z1198,Z1198⟩,⟨(R u111 Z2222 111),Z5815,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z3376,Z6888,Z3376,Z3376⟩⟩,⟨⟨Z606,(R (R Z5080 u84 84) u90 90),Z606,Z606⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5471,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u111 Z2430 111),Z6058,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3663,Z7271,Z3663,Z3663⟩⟩,⟨⟨Z787,(R Z5165 u84 84),Z787,Z787⟩,⟨Z1735,(R Z5571 u93 93),Z1735,Z1735⟩,⟨(R u52 Z2683 52),Z6248,(R u52 Z2683 52),(R u52 Z2683 52)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4156 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z843 65),(R (R Z5188 u84 84) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1762,Z5592,Z1762,Z1762⟩,⟨Z2839,Z6308,Z2839,Z2839⟩⟩,⟨⟨Z295,Z4556,Z295,Z295⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5327 u90 90) u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2038,Z5701,Z2038,Z2038⟩,⟨(R u121 Z3058 121),(R Z6536 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z493,(R Z4973 u93 93),Z493,Z493⟩,⟨(R u57 Z1239 57),(R (R Z5404 u90 90) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2267 u12 12),(R Z5871 u117 117),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3445,Z6976,Z3445,Z3445⟩⟩,⟨⟨Z657,(R (R Z5109 u84 84) u93 93),Z657,Z657⟩,⟨Z1586,(R Z5510 u93 93),Z1586,Z1586⟩,⟨(R (R Z2506 u104 104) u128 128),Z6120,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3719,Z7500,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4256 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z897,(R Z5206 u90 90),Z897,Z897⟩,⟨(R u52 Z1832 52),Z5619,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨Z2888,Z6358,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z324 71),Z4724,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1129,(R Z5343 u90 90),Z1129,Z1129⟩,⟨(R u121 Z2117 121),Z5758,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z6610 u104 104),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z573 76),Z5015,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1372,(R Z5423 u93 93),Z1372,Z1372⟩,⟨(R u76 Z2284 76),Z5984,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3505,(R Z7072 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R Z702 u94 94),(R Z5127 u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1637,(R Z5526 u93 93),Z1637,Z1637⟩,⟨(R (R Z2608 u116 116) u118 118),Z6172,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3782,Z7674,Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z141,Z4344,Z141,Z141⟩,⟨Z943,Z5237,Z943,Z943⟩,⟨Z1893,Z5645,Z1893,Z1893⟩,⟨(R u121 Z2954 121),(R Z6410 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4927,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1169 71),(R (R Z5359 u90 90) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2173,Z5786,Z2173,Z2173⟩,⟨Z3337,Z6793,Z3337,Z3337⟩⟩,⟨⟨(R u76 Z589 76),(R Z5067 u84 84),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u76 Z1426 76),Z5442,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u126 Z2377 126),Z6032,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3579,(R Z7217 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R Z5151 u84 84),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨(R u65 Z1695 65),(R Z5550 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u52 Z2671 52),(R Z6214 u104 104),(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3840,(R (R Z7762 u28 28) u104 104),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4416 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u52 Z986 52),Z5278,(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5673,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z3020 57),Z6472,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4948 u90 90) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1205,(R Z5383 u90 90),Z1205,Z1205⟩,⟨(R u99 Z2230 99),(R Z5832 u117 117),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3385,Z6892,Z3385,Z3385⟩⟩,⟨⟨Z620,(R (R (R Z5084 u84 84) u90 90) u117 117),Z620,Z620⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5481,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u111 Z2439 111),Z6068,(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨Z3675,(R Z7297 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R u76 Z795 76),(R Z5169 u84 84),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1741,(R Z5575 u93 93),Z1741,Z1741⟩,⟨(R u52 Z2687 52),Z6258,(R u52 Z2687 52),(R u52 Z2687 52)⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4072,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z800,(R Z5175 u84 84),Z800,Z800⟩,⟨Z1750,(R Z5580 u93 93),Z1750,Z1750⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6274 u104 104),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z268,Z4441,Z268,Z268⟩,⟨Z1038,Z5301,Z1038,Z1038⟩,⟨Z1968,Z5685,Z1968,Z1968⟩,⟨(R u57 Z3031 57),(R Z6494 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z459,Z4953,Z459,Z459⟩,⟨Z1217,(R Z5390 u90 90),Z1217,Z1217⟩,⟨Z2244,Z5844,Z2244,Z2244⟩,⟨Z3413,Z6900,Z3413,Z3413⟩⟩,⟨⟨Z629,(R Z5089 u84 84),Z629,Z629⟩,⟨Z1557,Z5492,Z1557,Z1557⟩,⟨(R u111 (R Z2449 u103 103) 111),(R Z6084 u104 104),(R u111 (R Z2449 u103 103) 111),(R u111 (R Z2449 u103 103) 111)⟩,⟨Z3692,(R Z7358 u28 28),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4177 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z853 65),(R (R Z5194 u90 90) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u99 Z1799 99),Z5597,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2860,Z6318,Z2860,Z2860⟩⟩,⟨⟨(R u7 Z305 7),Z4616,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1088,(R (R Z5332 u90 90) u93 93),Z1088,Z1088⟩,⟨Z2052,Z5723,Z2052,Z2052⟩,⟨(R (R Z3118 u116 116) u128 128),(R (R Z6550 u28 28) u104 104),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4978 u93 93),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5409 u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u76 Z2272 76),Z5962,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3471,(R (R Z6996 u28 28) u104 104),Z3471,Z3471⟩⟩,⟨⟨(R u30 Z669 30),(R (R Z5114 u84 84) u93 93),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R Z1600 u93 93),(R Z5515 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u121 Z2535 121),(R Z6132 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3730,(R Z7589 u28 28),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4284 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5223 u93 93),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u52 Z1837 52),(R Z5628 u117 117),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z6368,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4907 u84 84) u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1141 7),(R (R Z5348 u90 90) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2126 121),Z5766,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u111 Z3257 111),Z6658,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R u76 Z578 76),Z5048,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1377,(R Z5428 u93 93),Z1377,Z1377⟩,⟨Z2289,Z5994,Z2289,Z2289⟩,⟨Z3522,(R Z7136 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z710 7),(R Z5133 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5531 u93 93),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u52 Z2620 52),Z6182,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3805,(R Z7723 u104 104),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4376 u93 93),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R (R Z967 u67 67) u84 84),Z5250,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R Z1919 u103 103),Z5650,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u121 Z2959 121),(R Z6430 u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z386 u104 104),Z4936,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1177,(R Z5366 u90 90),Z1177,Z1177⟩,⟨Z2186,Z5799,Z2186,Z2186⟩,⟨Z3353,(R Z6808 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u76 Z594 76),(R Z5072 u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u30 Z1450 30),Z5452,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u126 Z2388 126),Z6042,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3620,Z7244,Z3620,Z3620⟩⟩,⟨⟨Z768,(R Z5157 u84 84),Z768,Z768⟩,⟨(R u65 Z1704 65),(R (R Z5562 u93 93) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u52 Z2676 52),Z6234,(R u52 Z2676 52),(R u52 Z2676 52)⟩,⟨Z3861,Z7814,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4123 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z804,(R Z5181 u84 84),Z804,Z804⟩,⟨Z1755,(R Z5584 u93 93),Z1755,Z1755⟩,⟨Z2827,Z6292,Z2827,Z2827⟩⟩,⟨⟨Z288,Z4472,Z288,Z288⟩,⟨Z1047,(R Z5308 u117 117),Z1047,Z1047⟩,⟨(R Z1975 u118 118),Z5693,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z3045 121),Z6512,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4966 u93 93),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1228,(R Z5396 u90 90),Z1228,Z1228⟩,⟨Z2250,Z5855,Z2250,Z2250⟩,⟨Z3424,Z6920,Z3424,Z3424⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z5102 u84 84) u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1566,Z5500,Z1566,Z1566⟩,⟨Z2454,Z6104,Z2454,Z2454⟩,⟨Z3708,Z7440,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z35,(R Z4188 u84 84),Z35,Z35⟩,⟨Z864,(R Z5199 u90 90),Z864,Z864⟩,⟨(R u99 (R Z1815 u67 67) 99),Z5610,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R (R Z2874 u103 103) u117 117),(R Z6332 u104 104),(R (R Z2874 u103 103) u117 117),(R (R Z2874 u103 103) u117 117)⟩⟩,⟨⟨(R u7 Z314 7),Z4676,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1108,(R (R (R Z5336 u90 90) u93 93) u117 117),Z1108,Z1108⟩,⟨Z2056,Z5741,Z2056,Z2056⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6568 u28 28),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z523 76),Z4989,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1353,(R (R Z5414 u90 90) u117 117),Z1353,Z1353⟩,⟨(R u76 Z2277 76),Z5970,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3489,Z7044,Z3489,Z3489⟩⟩,⟨⟨Z683,(R Z5119 u84 84),Z683,Z683⟩,⟨Z1604,(R Z5519 u93 93),Z1604,Z1604⟩,⟨(R u121 Z2548 121),Z6146,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3737,(R Z7596 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4304 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z919,(R Z5229 u93 93),Z919,Z919⟩,⟨(R u99 Z1853 99),Z5633,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u57 Z2945 57),(R Z6382 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4915 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1148 7),(R Z5352 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2151,Z5774,Z2151,Z2151⟩,⟨Z3319,(R Z6686 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z582 76),(R Z5053 u117 117),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1386,Z5432,Z1386,Z1386⟩,⟨(R u111 Z2323 111),Z6008,(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨Z3546,Z7169,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z722 7),(R Z5137 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1659,(R Z5540 u93 93),Z1659,Z1659⟩,⟨(R u99 Z2658 99),Z6192,(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3823,(R Z7737 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z194,(R Z4392 u93 93),Z194,Z194⟩,⟨Z973,Z5255,Z973,Z973⟩,⟨(R (R Z1923 u103 103) u117 117),Z5661,(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨(R u121 Z2963 121),Z6448,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4940 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1194,(R Z5373 u90 90),Z1194,Z1194⟩,⟨(R (R Z2210 u35 35) u47 47),Z5805,(R (R Z2210 u35 35) u47 47),(R (R Z2210 u35 35) u47 47)⟩,⟨Z3372,Z6885,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z598 76),(R (R Z5077 u84 84) u90 90),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5462,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u126 Z2394 126),Z6050,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3637,Z7257,Z3637,Z3637⟩⟩,⟨⟨Z782,(R Z5162 u84 84),Z782,Z782⟩,⟨Z1726,(R Z5566 u93 93),Z1726,Z1726⟩,⟨(R u52 Z2680 52),Z6242,(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4132 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z817 1),(R Z5185 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1759,Z5588,Z1759,Z1759⟩,⟨Z2833,Z6300,Z2833,Z2833⟩⟩,⟨⟨Z292,Z4524,Z292,Z292⟩,⟨(R Z1072 u117 117),(R (R Z5323 u90 90) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1993 7),Z5697,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3055 121),Z6530,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4970 u93 93),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1233 u84 84),(R Z5400 u90 90),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2259,Z5866,Z2259,Z2259⟩,⟨Z3430,(R Z6936 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z653,(R (R Z5106 u84 84) u93 93),Z653,Z653⟩,⟨Z1579,Z5507,Z1579,Z1579⟩,⟨(R u111 Z2481 111),Z6112,(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3715,Z7467,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4240 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z882,(R Z5203 u90 90),Z882,Z882⟩,⟨Z1829,Z5615,Z1829,Z1829⟩,⟨Z2878,Z6352,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z318 71),Z4704,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5340 u90 90),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u57 Z2095 57),Z5753,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3205 126),Z6586,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z531,Z4997,Z531,Z531⟩,⟨Z1368,(R Z5418 u93 93),Z1368,Z1368⟩,⟨(R u76 Z2281 76),Z5978,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3500,(R Z7058 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z696,(R Z5124 u84 84),Z696,Z696⟩,⟨(R u30 Z1609 30),(R Z5523 u93 93),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6154,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3759,(R Z7643 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4328,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z940,(R Z5233 u93 93),Z940,Z940⟩,⟨Z1879,Z5642,Z1879,Z1879⟩,⟨(R u121 Z2951 121),Z6404,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4921 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1163 71),(R Z5356 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2164,Z5780,Z2164,Z2164⟩,⟨Z3323,Z6713,Z3323,Z3323⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z5059 u84 84) u93 93),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1391,(R Z5439 u117 117),Z1391,Z1391⟩,⟨(R u111 Z2334 111),Z6016,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3570,Z7194,Z3570,Z3570⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R Z5146 u84 84),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R Z5547 u93 93) u117 117),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u52 Z2668 52),Z6200,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3835,(R Z7747 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4405 u93 93) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u52 Z980 52),Z5268,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z1931,Z5667,Z1931,Z1931⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6456 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4945 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1200,(R Z5379 u90 90),Z1200,Z1200⟩,⟨(R u99 Z2223 99),Z5820,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3380,Z6889,Z3380,Z3380⟩⟩,⟨⟨Z609,(R (R Z5081 u84 84) u90 90),Z609,Z609⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5473,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u111 Z2433 111),Z6060,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3665,Z7289,Z3665,Z3665⟩⟩,⟨⟨Z788,(R Z5166 u84 84),Z788,Z788⟩,⟨Z1736,(R Z5572 u93 93),Z1736,Z1736⟩,⟨(R u52 Z2684 52),Z6252,(R u52 Z2684 52),(R u52 Z2684 52)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4160 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z845 65),(R (R Z5189 u84 84) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1763,Z5593,Z1763,Z1763⟩,⟨Z2848,(R Z6310 u28 28),Z2848,Z2848⟩⟩,⟨⟨Z296,Z4564,Z296,Z296⟩,⟨Z1076,(R (R Z5328 u90 90) u93 93),Z1076,Z1076⟩,⟨Z2041,(R Z5703 u117 117),Z2041,Z2041⟩,⟨(R u121 Z3059 121),(R Z6538 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z509,(R Z4974 u93 93),Z509,Z509⟩,⟨(R u57 Z1248 57),(R Z5405 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2268 u12 12),Z5872,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3446,(R Z6987 u104 104),Z3446,Z3446⟩⟩,⟨⟨(R u30 Z660 30),(R (R Z5110 u84 84) u93 93),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1588,(R Z5511 u93 93),Z1588,Z1588⟩,⟨Z2507,Z6122,Z2507,Z2507⟩,⟨Z3722,(R Z7523 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4260 u90 90) u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z909,(R Z5207 u90 90),Z909,Z909⟩,⟨Z1833,Z5622,Z1833,Z1833⟩,⟨(R u52 Z2897 52),Z6360,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u71 Z325 71),Z4728,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1132 7),(R Z5344 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2119 121),Z5759,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6614,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z574 76),Z5019,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1373,(R Z5424 u93 93),Z1373,Z1373⟩,⟨Z2285,Z5986,Z2285,Z2285⟩,⟨Z3506,Z7073,Z3506,Z3506⟩⟩,⟨⟨(R Z703 u94 94),(R Z5128 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1638,(R Z5527 u93 93),Z1638,Z1638⟩,⟨(R Z2611 u118 118),Z6174,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3795,(R Z7696 u28 28),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4356 u117 117),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z958,(R Z5243 u117 117),Z958,Z958⟩,⟨Z1894,Z5646,Z1894,Z1894⟩,⟨(R u121 Z2955 121),(R Z6412 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4928,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1171 71),(R Z5360 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2177,Z5793,Z2177,Z2177⟩,⟨Z3339,Z6795,Z3339,Z3339⟩⟩,⟨⟨(R u76 Z590 76),(R Z5068 u84 84),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u76 Z1430 76),Z5444,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 Z2380 126),Z6034,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3609,Z7227,Z3609,Z3609⟩⟩,⟨⟨(R u71 Z748 71),(R Z5152 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5553 u93 93),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u52 Z2672 52),(R Z6216 u104 104),(R u52 Z2672 52),(R u52 Z2672 52)⟩,⟨Z3854,(R Z7765 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4420 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u52 Z989 52),Z5289,(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5677,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z3021 57),(R Z6476 u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4949 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1206,(R Z5384 u90 90),Z1206,Z1206⟩,⟨(R u111 (R u99 Z2232 99) 111),(R Z5834 u117 117),(R u111 (R u99 Z2232 99) 111),(R u111 (R u99 Z2232 99) 111)⟩,⟨Z3386,Z6893,Z3386,Z3386⟩⟩,⟨⟨Z621,(R (R Z5085 u84 84) u90 90),Z621,Z621⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5482,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u111 Z2440 111),Z6070,(R u111 Z2440 111),(R u111 Z2440 111)⟩,⟨Z3677,Z7298,Z3677,Z3677⟩⟩,⟨⟨(R u76 Z796 76),(R Z5170 u84 84),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1743,(R Z5576 u93 93),Z1743,Z1743⟩,⟨(R u52 Z2691 52),Z6260,(R u52 Z2691 52),(R u52 Z2691 52)⟩,(R Z4052 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4092,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u76 Z801 76),(R Z5176 u84 84),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1752,(R (R Z5581 u93 93) u117 117),Z1752,Z1752⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6276 u104 104),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z269,Z4444,Z269,Z269⟩,⟨Z1041,Z5302,Z1041,Z1041⟩,⟨(R (R Z1971 u104 104) u118 118),Z5687,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u57 Z3032 57),(R Z6496 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z461 u12 12),Z4955,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1222,(R Z5391 u90 90),Z1222,Z1222⟩,⟨Z2245,Z5845,Z2245,Z2245⟩,⟨Z3415,Z6901,Z3415,Z3415⟩⟩,⟨⟨Z632,(R Z5090 u84 84),Z632,Z632⟩,⟨Z1558,Z5493,Z1558,Z1558⟩,⟨(R u111 (R Z2451 u103 103) 111),Z6086,(R u111 (R Z2451 u103 103) 111),(R u111 (R Z2451 u103 103) 111)⟩,⟨Z3694,Z7384,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4179 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z854 65),(R Z5195 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u99 Z1805 99),Z5602,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2869,Z6326,Z2869,Z2869⟩⟩,⟨⟨(R u7 Z306 7),(R Z4636 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u30 Z1090 30),(R (R Z5333 u90 90) u93 93),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2053,Z5736,Z2053,Z2053⟩,⟨(R (R Z3119 u116 116) u128 128),(R (R Z6552 u28 28) u104 104),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z519,Z4979,Z519,Z519⟩,⟨(R u30 Z1305 30),(R Z5410 u90 90),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2274,Z5964,Z2274,Z2274⟩,⟨Z3472,Z7037,Z3472,Z3472⟩⟩,⟨⟨Z679,(R Z5115 u84 84),Z679,Z679⟩,⟨(R Z1601 u93 93),(R Z5516 u93 93),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u121 Z2541 121),Z6134,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3732,(R Z7591 u28 28),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4288 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z915 u90 90),(R Z5224 u93 93),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u52 Z1838 52),Z5629,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),Z6370,(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4908 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1143 7),(R Z5349 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2128 121),Z5768,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3259 u128 128),Z6660,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u76 Z579 76),Z5049,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1378,(R Z5429 u93 93),Z1378,Z1378⟩,⟨Z2295,Z5996,Z2295,Z2295⟩,⟨Z3524,(R Z7158 u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5134 u84 84) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5534 u93 93),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u99 Z2651 99),Z6184,(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3806,Z7729,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4380 u93 93),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R (R Z968 u67 67) u84 84),Z5251,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R (R Z1920 u103 103) u117 117),Z5651,(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨(R u121 Z2960 121),(R Z6432 u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z387,(R Z4937 u90 90),Z387,Z387⟩,⟨Z1182,(R Z5367 u90 90),Z1182,Z1182⟩,⟨Z2187,Z5800,Z2187,Z2187⟩,⟨Z3355,Z6817,Z3355,Z3355⟩⟩,⟨⟨(R u76 Z595 76),(R (R (R Z5074 u84 84) u90 90) u93 93),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u30 Z1455 30),Z5453,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u126 Z2390 126),Z6044,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3632,Z7247,Z3632,Z3632⟩⟩,⟨⟨Z774,(R Z5158 u84 84),Z774,Z774⟩,⟨Z1712,(R Z5563 u93 93),Z1712,Z1712⟩,⟨(R u52 Z2677 52),Z6236,(R u52 Z2677 52),(R u52 Z2677 52)⟩,⟨Z3863,(R Z7836 u104 104),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4124 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z808,(R Z5182 u84 84),Z808,Z808⟩,⟨Z1756,(R Z5585 u93 93),Z1756,Z1756⟩,⟨Z2828,Z6294,Z2828,Z2828⟩⟩,⟨⟨Z289,Z4496,Z289,Z289⟩,⟨Z1049,(R Z5309 u117 117),Z1049,Z1049⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z5694 u117 117),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u121 Z3046 121),(R Z6514 u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z473,(R Z4967 u93 93),Z473,Z473⟩,⟨(R Z1229 u84 84),(R Z5397 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2253,Z5860,Z2253,Z2253⟩,⟨Z3425,(R Z6922 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z5103 u84 84) u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1569,(R Z5503 u117 117),Z1569,Z1569⟩,⟨Z2472,Z6106,Z2472,Z2472⟩,⟨Z3710,Z7443,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4192 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z875,(R Z5200 u90 90),Z875,Z875⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u103 103),Z5612,(R (R u99 (R Z1816 u67 67) 99) u103 103),(R (R u99 (R Z1816 u67 67) 99) u103 103)⟩,⟨(R (R Z2875 u103 103) u117 117),Z6334,(R (R Z2875 u103 103) u117 117),(R (R Z2875 u103 103) u117 117)⟩⟩,⟨⟨(R u7 Z315 7),Z4684,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1114,(R (R Z5337 u90 90) u93 93),Z1114,Z1114⟩,⟨Z2083,Z5744,Z2083,Z2083⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6572,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u76 Z525 76),Z4991,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1358,(R Z5415 u90 90),Z1358,Z1358⟩,⟨(R u76 Z2278 76),Z5972,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3493,Z7052,Z3493,Z3493⟩⟩,⟨⟨Z689,(R Z5121 u84 84),Z689,Z689⟩,⟨(R Z1605 u93 93),(R Z5520 u93 93),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R Z2556 u117 117),Z6148,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3738,Z7611,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4308 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z926,(R Z5230 u93 93),Z926,Z926⟩,⟨Z1859,Z5636,Z1859,Z1859⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6386,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4916 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1149 7),(R Z5353 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5776,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3320,(R Z6688 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u76 Z583 76),Z5054,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1388,Z5435,Z1388,Z1388⟩,⟨(R u111 Z2325 111),(R Z6010 u104 104),(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨Z3547,Z7173,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z733 71),(R Z5138 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1666 1),(R Z5541 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u99 Z2659 99),(R Z6194 u28 28),(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3824,(R Z7740 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4396 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u52 Z974 52),Z5256,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1924,Z5663,Z1924,Z1924⟩,⟨(R u121 Z2964 121),Z6450,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4942 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1195,(R Z5375 u90 90),Z1195,Z1195⟩,⟨(R u99 Z2217 99),Z5806,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3373,Z6886,Z3373,Z3373⟩⟩,⟨⟨Z599,(R (R Z5078 u84 84) u90 90),Z599,Z599⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5463,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2396,Z6052,Z2396,Z2396⟩,⟨Z3641,Z7261,Z3641,Z3641⟩⟩,⟨⟨(R Z783 u12 12),(R Z5163 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1729,(R (R Z5568 u93 93) u117 117),Z1729,Z1729⟩,⟨(R u52 Z2681 52),Z6244,(R u52 Z2681 52),(R u52 Z2681 52)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4136 u84 84) u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z823 1),(R Z5186 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1760,Z5590,Z1760,Z1760⟩,⟨Z2836,Z6302,Z2836,Z2836⟩⟩,⟨⟨Z293,Z4544,Z293,Z293⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5324 u90 90),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2032,Z5699,Z2032,Z2032⟩,⟨(R u121 Z3056 121),Z6532,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z484,(R Z4971 u93 93),Z484,Z484⟩,⟨(R Z1234 u84 84),(R Z5401 u90 90),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R Z2264 u12 12),Z5868,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3441,Z6937,Z3441,Z3441⟩⟩,⟨⟨Z654,(R (R Z5107 u84 84) u93 93),Z654,Z654⟩,⟨Z1584,Z5508,Z1584,Z1584⟩,⟨(R u111 Z2484 111),Z6114,(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3716,Z7490,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4244,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z885,(R (R Z5204 u90 90) u117 117),Z885,Z885⟩,⟨(R u52 Z1830 52),Z5617,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u52 Z2884 52),Z6354,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4712 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5341 u90 90),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u121 Z2112 121),Z5754,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),Z6588,(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128)⟩⟩,⟨⟨Z535,Z5000,Z535,Z535⟩,⟨Z1369,(R Z5419 u93 93),Z1369,Z1369⟩,⟨Z2282,Z5980,Z2282,Z2282⟩,⟨Z3501,Z7059,Z3501,Z3501⟩⟩,⟨⟨(R Z699 u94 94),(R Z5125 u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1614,(R Z5524 u93 93),Z1614,Z1614⟩,⟨Z2596,Z6168,Z2596,Z2596⟩,⟨Z3762,(R Z7648 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4332,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z941,(R Z5234 u93 93),Z941,Z941⟩,⟨Z1885,(R Z5643 u117 117),Z1885,Z1885⟩,⟨(R u121 Z2952 121),Z6406,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4923 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1165 71),(R Z5357 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2167,Z5781,Z2167,Z2167⟩,⟨Z3324,(R Z6726 u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u76 Z587 76),(R Z5061 u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1392,Z5440,Z1392,Z1392⟩,⟨(R u111 Z2336 111),Z6028,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3572,Z7198,Z3572,Z3572⟩⟩,⟨⟨(R u71 Z742 71),(R Z5148 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1692 65),(R Z5548 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u52 Z2669 52),Z6202,(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3837,(R (R Z7754 u28 28) u104 104),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4408 u93 93) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z982,Z5270,Z982,Z982⟩,⟨Z1937,Z5669,Z1937,Z1937⟩,⟨Z3018,Z6460,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z424 65),(R Z4946 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1201,(R Z5380 u90 90),Z1201,Z1201⟩,⟨(R u99 Z2224 99),Z5823,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z3382,Z6890,Z3382,Z3382⟩⟩,⟨⟨Z615,(R (R Z5082 u84 84) u90 90),Z615,Z615⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5478,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u111 Z2434 111),(R Z6062 u28 28),(R u111 Z2434 111),(R u111 Z2434 111)⟩,⟨Z3671,Z7294,Z3671,Z3671⟩⟩,⟨⟨(R u76 Z790 76),(R Z5167 u84 84),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1738,(R (R Z5573 u93 93) u117 117),Z1738,Z1738⟩,⟨(R u52 Z2685 52),(R Z6254 u28 28),(R u52 Z2685 52),(R u52 Z2685 52)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4168 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z847 65),(R Z5190 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1764,(R Z5594 u117 117),Z1764,Z1764⟩,⟨Z2850,(R Z6312 u28 28),Z2850,Z2850⟩⟩,⟨⟨Z297,Z4584,Z297,Z297⟩,⟨Z1077,(R (R Z5329 u90 90) u93 93),Z1077,Z1077⟩,⟨Z2042,Z5705,Z2042,Z2042⟩,⟨(R u121 Z3060 121),(R Z6540 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4975 u93 93) u117 117),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u57 Z1250 57),(R Z5406 u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2269,Z5954,Z2269,Z2269⟩,⟨Z3447,(R Z6992 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z663,(R (R (R Z5111 u84 84) u93 93) u117 117),Z663,Z663⟩,⟨Z1589,(R Z5512 u93 93),Z1589,Z1589⟩,⟨(R u57 Z2509 57),Z6124,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3725,(R Z7568 u28 28),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4264 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z5209,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u52 Z1834 52),Z5625,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R Z6362 u28 28),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z330 71),Z4732,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1135 7),(R Z5345 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2121 121),Z5762,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),Z6628,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z575 76),Z5036,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1374,(R Z5425 u93 93),Z1374,Z1374⟩,⟨(R u76 Z2286 76),Z5988,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3517,Z7081,Z3517,Z3517⟩⟩,⟨⟨(R Z704 u94 94),(R Z5130 u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1640,(R (R Z5528 u93 93) u117 117),Z1640,Z1640⟩,⟨(R (R Z2612 u116 116) u118 118),Z6176,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3799,Z7704,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4360,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z961,Z5245,Z961,Z961⟩,⟨Z1895,(R Z5647 u117 117),Z1895,Z1895⟩,⟨(R u121 Z2956 121),Z6416,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4929,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1172 71),(R Z5361 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2180,Z5794,Z2180,Z2180⟩,⟨Z3341,(R Z6796 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z5069 u84 84) u117 117),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u76 Z1439 76),Z5447,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 Z2382 126),Z6036,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3610,Z7240,Z3610,Z3610⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R Z5154 u84 84),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R (R Z5555 u93 93) u117 117),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u52 Z2673 52),Z6218,(R u52 Z2673 52),(R u52 Z2673 52)⟩,⟨Z3858,Z7793,Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z247,Z4421,Z247,Z247⟩,⟨Z1023,Z5290,Z1023,Z1023⟩,⟨Z1955,Z5678,Z1955,Z1955⟩,⟨(R u57 Z3022 57),Z6478,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4950 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1207,(R (R Z5386 u90 90) u117 117),Z1207,Z1207⟩,⟨(R u111 (R u99 Z2233 99) 111),Z5836,(R u111 (R u99 Z2233 99) 111),(R u111 (R u99 Z2233 99) 111)⟩,⟨Z3388,Z6895,Z3388,Z3388⟩⟩,⟨⟨Z623,(R (R Z5086 u84 84) u90 90),Z623,Z623⟩,⟨Z1553,Z5483,Z1553,Z1553⟩,⟨(R u111 Z2443 111),Z6078,(R u111 Z2443 111),(R u111 Z2443 111)⟩,⟨Z3689,Z7306,Z3689,Z3689⟩⟩,⟨⟨(R u76 Z797 76),(R Z5171 u84 84),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1744,(R (R Z5577 u93 93) u117 117),Z1744,Z1744⟩,⟨(R u52 Z2692 52),Z6262,(R u52 Z2692 52),(R u52 Z2692 52)⟩,Z4056⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36085 ok36085)
