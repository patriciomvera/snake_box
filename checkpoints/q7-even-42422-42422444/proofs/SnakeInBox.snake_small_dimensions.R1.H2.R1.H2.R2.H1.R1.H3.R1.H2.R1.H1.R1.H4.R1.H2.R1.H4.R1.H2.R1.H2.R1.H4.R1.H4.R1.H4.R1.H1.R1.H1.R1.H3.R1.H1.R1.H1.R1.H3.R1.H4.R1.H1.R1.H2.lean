import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s32065 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3440961) (lf 999917876880851032) (lf 155653)) (node (lf 12819095703) (lf 8486367059599694495788) (lf 12819095703) (lf 12819095703)) (node (lf 106115691421873) (lf 1117019159478976598) (lf 106115691421873) (lf 106115691421873)) (node (lf 14832853205) (lf 5903588682303826657288) (lf 14832853205) (lf 14832853205))) (node (node (lf 1138699) (lf 819740903148535836) (lf 1138699) (lf 1138699)) (node (lf 10846928735012479320070) (lf 8855446060660679245876) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 113812943986883) (lf 1103500665089097736) (lf 113812943986883) (lf 113812943986883)) (node (lf 134155788124324) (lf 7305703361494888349704) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 10805715081) (lf 16107044875) (lf 10805715081) (lf 10805715081)) (node (lf 7449468967) (lf 131956428636256) (lf 7449468967) (lf 7449468967)) (node (lf 114912724082885) (lf 1103486372645683226) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584210993) (lf 882806691430170636) (lf 7584210993) (lf 7584210993))) (node (node (lf 14564139157) (lf 1117019160485757030) (lf 14564139157) (lf 14564139157)) (node (lf 105015777091735) (lf 954875276960628812) (lf 105015777091735) (lf 105015777091735)) (node (lf 8855446076609772716176) (lf 1103512761998884906) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3178761) (lf 7010528444612839030810) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1204363) (lf 3391821) (lf 1204363) (lf 1204363)) (node (lf 12953329823) (lf 9150620983040286703660) (lf 12953329823) (lf 12953329823)) (node (lf 5033746499) (lf 9150612004428334268512) (lf 5033746499) (lf 5033746499)) (node (lf 140202833862863) (lf 7231790284410349322248) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 112710479126669) (lf 864785690750451723) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879637129) (lf 8855301946572114755638) (lf 11879637129) (lf 11879637129)) (node (lf 44535120453641) (lf 1103490769752735756) (lf 44535120453641) (lf 44535120453641)) (node (lf 1108012517094375590) (lf 7305793433487435923464) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 12013723795) (lf 109960491614280) (lf 12013723795) (lf 12013723795)) (node (lf 11216124826914795126800) (lf 9150539929242110165056) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6376005711) (lf 108862389141536) (lf 6376005711) (lf 6376005711)) (node (lf 2023603) (lf 828759098391920660) (lf 2023603) (lf 2023603))) (node (node (lf 120407060603027) (lf 109961632350236) (lf 120407060603027) (lf 120407060603027)) (node (lf 12416639157) (lf 9150593979034708475980) (lf 12416639157) (lf 12416639157)) (node (lf 121510599237829) (lf 130853695766576) (lf 121510599237829) (lf 121510599237829)) (node (lf 3195157) (lf 909828290536620064) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9463472261) (lf 3342687) (lf 9463472261) (lf 9463472261)) (node (lf 2886000675) (lf 8412580087702768582708) (lf 2886000675) (lf 2886000675)) (node (lf 55531042086981) (lf 16442785800) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401457250336) (lf 7453178234893030866952) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 647215) (lf 1026919680147488820) (lf 647215) (lf 647215)) (node (lf 11745452195) (lf 14631370824) (lf 11745452195) (lf 11745452195)) (node (lf 119310502125765) (lf 1103486372243030036) (lf 119310502125765) (lf 119310502125765)) (node (lf 1621361844068057160) (lf 828743704692031500) (lf 1621361844068057160) (lf 1621361844068057160))) (node (node (lf 12147990677) (lf 1008922873824018516) (lf 12147990677) (lf 12147990677)) (node (lf 16174686353) (lf 1144040762075037760) (lf 16174686353) (lf 16174686353)) (node (lf 16040714439) (lf 118758262374436) (lf 16040714439) (lf 16040714439)) (node (lf 2039929) (lf 7305604289999667413014) (lf 2039929) (lf 2039929))) (node (node (lf 88521223397517) (lf 8265096193911231774748) (lf 88521223397517) (lf 88521223397517)) (node (lf 16711688377) (lf 1117009263874195540) (lf 16711688377) (lf 16711688377)) (node (lf 53332287348821) (lf 111063425695806) (lf 53332287348821) (lf 53332287348821)) (node (lf 3178785) (lf 936849888703545382) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1122439) (lf 3252619) (lf 1122439) (lf 1122439)) (node (lf 12148056227) (lf 8265096207105371308084) (lf 12148056227) (lf 12148056227)) (node (lf 125907840311429) (lf 82472499068936) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504023779) (lf 7453223270889304653832) (lf 15504023779) (lf 15504023779))) (node (node (lf 7600842271574581133446) (lf 13422911560) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 97318390243469) (lf 126458065109076) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893214411) (lf 96767089967126) (lf 13893214411) (lf 13893214411)) (node (lf 16175194287) (lf 7010456379322219577356) (lf 16175194287) (lf 16175194287))) (node (node (lf 100615985488019) (lf 125358956404836) (lf 100615985488019) (lf 100615985488019)) (node (lf 99517816152213) (lf 1035937872303800392) (lf 99517816152213) (lf 99517816152213)) (node (lf 132506252353743) (lf 118758396592166) (lf 132506252353743) (lf 132506252353743)) (node (lf 140204243271870) (lf 8781541974282720559126) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 2214846491) (lf 8855473069064303984668) (lf 2214846491) (lf 2214846491)) (node (lf 140200686117039) (lf 9150666041026793046100) (lf 140200686117039) (lf 140200686117039)) (node (lf 16711950553) (lf 118760544075846) (lf 16711950553) (lf 16711950553)) (node (lf 3244337) (lf 972878686393663536) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 286739) (lf 3195205) (lf 7674737355146901635140) (lf 286739)) (node (lf 1318945) (lf 8855392013067104190508) (lf 1318945) (lf 1318945)) (node (lf 106115557171377) (lf 1026943874973335648) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101305037) (lf 828739306377019400) (lf 15101305037) (lf 15101305037))) (node (node (lf 614411) (lf 954848891969896476) (lf 614411) (lf 614411)) (node (lf 11745419427) (lf 8855464075059188760628) (lf 11745419427) (lf 11745419427)) (node (lf 927851487757353094) (lf 81373255860236) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 6912794663) (lf 855785093397463048) (lf 6912794663) (lf 6912794663))) (node (node (lf 14027071633) (lf 16644137080) (lf 14027071633) (lf 14027071633)) (node (lf 12819243183) (lf 131956697071716) (lf 12819243183) (lf 12819243183)) (node (lf 112713566560397) (lf 1103500666297057306) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507191877809) (lf 972878683977744396) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14564139145) (lf 139654083960944) (lf 14564139145) (lf 14564139145)) (node (lf 105015642841239) (lf 9150539935839179931724) (lf 105015642841239) (lf 105015642841239)) (node (lf 14698569923) (lf 1103486374122078256) (lf 14698569923) (lf 14698569923)) (node (lf 3293449) (lf 8191120065332397817882) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597587) (lf 3211601) (lf 1597587) (lf 1597587)) (node (lf 15100813469) (lf 1144050656337657900) (lf 15100813469) (lf 15100813469)) (node (lf 15235326147) (lf 9150666047623862812768) (lf 15235326147) (lf 15235326147)) (node (lf 1144037465621479630) (lf 7969660047360073564168) (lf 1144037465621479630) (lf 1144037465621479630))) (node (node (lf 112711552835717) (lf 1116987274648551468) (lf 112711552835717) (lf 112711552835717)) (node (lf 12416491657) (lf 9150611981338590085174) (lf 12416491657) (lf 12416491657)) (node (lf 48933703852101) (lf 114358605185036) (lf 48933703852101) (lf 48933703852101)) (node (lf 8121016421) (lf 8191237149027105013768) (lf 8121016421) (lf 8121016421))) (node (node (lf 7748434236364146507923) (lf 1080973870792310856) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030849709) (lf 1116998268757917760) (lf 132503030849709) (lf 132503030849709)) (node (lf 7449731147) (lf 130852622024736) (lf 7449731147) (lf 7449731147)) (node (lf 1108019663920054450) (lf 972878684514615316) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 981871590655615114) (lf 131951865233436) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 136902151184567) (lf 9150611993433217990732) (lf 136902151184567) (lf 136902151184567)) (node (lf 9003002018649834406036) (lf 134703463465030) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3227927) (lf 7674737335355692335136) (lf 3227927) (lf 3227927)))) (node (node (node (lf 10000375941) (lf 3514795) (lf 10000375941) (lf 10000375941)) (node (lf 15235063971) (lf 1144019870548492340) (lf 15235063971) (lf 15235063971)) (node (lf 125907571876035) (lf 16443015204) (lf 125907571876035) (lf 125907571876035)) (node (lf 123710025212113) (lf 6493974564656153624584) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 1302673) (lf 139650056749063) (lf 1302673) (lf 1302673)) (node (lf 26941055131661) (lf 131954818023496) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311039013061) (lf 1103492969312894996) (lf 119311039013061) (lf 119311039013061)) (node (lf 15235375275) (lf 7453151215494289850380) (lf 15235375275) (lf 15235375275))) (node (node (lf 14295670933) (lf 1117009264881107028) (lf 14295670933) (lf 14295670933)) (node (lf 12148170915) (lf 8486421118188385828936) (lf 12148170915) (lf 12148170915)) (node (lf 53331750395977) (lf 1103475378334548006) (lf 53331750395977) (lf 53331750395977)) (node (lf 136905708437688) (lf 7305658333195195957270) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 103914386186381) (lf 1026906483659030556) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953559197) (lf 1117012568583372884) (lf 12953559197) (lf 12953559197)) (node (lf 66526963769431) (lf 130854635290686) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195173) (lf 7674737338654227218470) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (node (lf 11611185285) (lf 9150539922645040398388) (lf 11611185285) (lf 11611185285)) (node (lf 8412634141899923931268) (lf 1103472077786349576) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892579) (lf 828753600028393480) (lf 1892579) (lf 1892579))) (node (node (lf 3288473613) (lf 14228217940) (lf 3288473613) (lf 3288473613)) (node (lf 792728653582860428) (lf 15033172054) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13893198019) (lf 1103489670912180246) (lf 13893198019) (lf 13893198019)) (node (lf 140203907735759) (lf 7969687071156861091852) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12416376981) (lf 1035951068658057312) (lf 12416376981) (lf 12416376981)) (node (lf 9002857885867424759972) (lf 139652608098376) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 132506252353741) (lf 1103478677137915946) (lf 132506252353741) (lf 132506252353741)) (node (lf 3162371) (lf 7231844337501482516506) (lf 3162371) (lf 3162371))) (node (node (lf 2080595991) (lf 1144046257217339420) (lf 2080595991) (lf 2080595991)) (node (lf 864796144030826654) (lf 125358956118102) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 122610379350171) (lf 1103500669518282826) (lf 122610379350171) (lf 122610379350171)) (node (lf 3391797) (lf 909831590682116158) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1106053) (lf 3260743) (lf 7969930297422576746566) (lf 1106053)) (node (lf 10625612834976808796176) (lf 1080983768879988780) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 869299194305118384) (lf 1117018066544164964) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 14832738461) (lf 7674476113383164837896) (lf 14832738461) (lf 14832738461))) (node (node (lf 1663115) (lf 1035913685262712860) (lf 1663115) (lf 1663115)) (node (lf 15503581351) (lf 9150620987438333214772) (lf 15503581351) (lf 15503581351)) (node (lf 1035941177349128326) (lf 1103472078054785036) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 127008828350631) (lf 936849886690279432) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1543675923) (lf 105562176667712) (lf 1543675923) (lf 1543675923)) (node (lf 16040452267) (lf 136354877866086) (lf 16040452267) (lf 16040452267)) (node (lf 121509793800333) (lf 1103473178908606496) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507124760752) (lf 828747003763834900) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 972878684649324680) (lf 8855211860285916020764) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 7010591510958326464662) (lf 1080976068271849548) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48933972254741) (lf 108863462883376) (lf 48933972254741) (lf 48933972254741)) (node (lf 3244301) (lf 909828290133966874) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409359877) (lf 3473749) (lf 1409359877) (lf 1409359877)) (node (lf 12953329809) (lf 14631206964) (lf 12953329809) (lf 12953329809)) (node (lf 14161633475) (lf 1144040764490956900) (lf 14161633475) (lf 14161633475)) (node (lf 1144037465621381278) (lf 7305586267904576503816) (lf 1144037465621381278) (lf 1144037465621381278))) (node (node (lf 7527046280383705464964) (lf 12080734260) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 96768164659336) (lf 109964048269376) (lf 96768164659336) (lf 96768164659336)) (node (lf 48933166948361) (lf 1103464382010146836) (lf 48933166948361) (lf 48933166948361)) (node (lf 8121016393) (lf 8191246156226359771144) (lf 8121016393) (lf 8121016393))) (node (node (lf 10182981046450943836164) (lf 954875280248963148) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12953460909) (lf 8855446067257749012544) (lf 12953460909) (lf 12953460909)) (node (lf 14027448523) (lf 12349374500) (lf 14027448523) (lf 14027448523)) (node (lf 2007221) (lf 7969876226739257507860) (lf 2007221) (lf 2007221))) (node (node (lf 18143888236565) (lf 9150449837458353291292) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953526453) (lf 1144040762880344140) (lf 12953526453) (lf 12953526453)) (node (lf 52232775721031) (lf 13960151120) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162395) (lf 8781587015776552484896) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13221666949) (lf 3178857) (lf 13221666949) (lf 13221666949)) (node (lf 12013887651) (lf 8486403092794760036404) (lf 12013887651) (lf 12013887651)) (node (lf 117111747322053) (lf 16443228222) (lf 117111747322053) (lf 117111747322053)) (node (lf 123709890961617) (lf 7305631303900850290696) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1433739) (lf 918834388602028086) (lf 1433739) (lf 1433739)) (node (lf 1351104630041640972) (lf 125358016593996) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7969930299079227113608) (lf 1103469879702585366) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15168258218) (lf 5903633720499123699724) (lf 15168258218) (lf 15168258218))) (node (node (lf 117110136283269) (lf 123154631229526) (lf 117110136283269) (lf 117110136283269)) (node (lf 819754100241744018) (lf 8265096218100487585864) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 101553901283135817486237712) (lf 1103486373450989606) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007229) (lf 972878684648833046) (lf 2007229) (lf 2007229))) (node (node (lf 121506840682637) (lf 1026940572277702684) (lf 121506840682637) (lf 121506840682637)) (node (lf 864795044384964764) (lf 1144037464882282580) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 66526426865737) (lf 1103496271069052996) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260711) (lf 8191327237512327004198) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1188989884648439812) (lf 3219847) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 15369281669) (lf 1035926877187522612) (lf 15369281669) (lf 15369281669)) (node (lf 1630279) (lf 134702523547656) (lf 1630279) (lf 1630279)) (node (lf 1859747) (lf 7674593206973476683784) (lf 1859747) (lf 1859747))) (node (node (lf 5435957257) (lf 1785995) (lf 5435957257) (lf 5435957257)) (node (lf 3288719403) (lf 16643981398) (lf 3288719403) (lf 3288719403)) (node (lf 1679437) (lf 1103500666028621846) (lf 1679437) (lf 1679437)) (node (lf 16040911023) (lf 7305631306099873546252) (lf 16040911023) (lf 16040911023))) (node (node (lf 14563942551) (lf 1035953267949748324) (lf 14563942551) (lf 14563942551)) (node (lf 9002857885867424645268) (lf 8855464086054305038408) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709085524113) (lf 1103486373719425066) (lf 123709085524113) (lf 123709085524113)) (node (lf 3260675) (lf 7969714100451206758426) (lf 3260675) (lf 3260675))) (node (node (lf 6375858207) (lf 9150395803058917769260) (lf 6375858207) (lf 6375858207)) (node (lf 9371810785588483047582) (lf 1080987063388209238) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 122610245001371) (lf 122059750096976) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522869) (lf 909835988728627270) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1597573) (lf 3162443) (lf 8781650087062056714310) (lf 1597573)) (node (lf 10625756967207516225552) (lf 8855464070661142249516) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 869298094524989600) (lf 1117024663613931632) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1576312102153994270) (lf 5534689829625983565832) (lf 1576312102153994270) (lf 1576312102153994270))) (node (node (lf 81000833945388945089052676) (lf 139648446816284) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879637157) (lf 1144050656874528820) (lf 11879637157) (lf 11879637157)) (node (lf 4899528773) (lf 1103478675124649996) (lf 4899528773) (lf 4899528773)) (node (lf 135805189808295) (lf 7231979435594699227144) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10403094675) (lf 1116998269764829248) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 17047683192) (lf 1450033) (lf 1450033)) (node (lf 990906280989720716) (lf 12349341728) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2007251) (lf 828750302298767380) (lf 2007251) (lf 2007251))) (node (node (lf 10404098780955983101962) (lf 8855247889082935050268) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 9076653869361651826838) (lf 1080983771027472460) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 186922681532436) (lf 114361021104176) (lf 186922681532436) (lf 186922681532436)) (node (lf 3260687) (lf 7674737332057157451802) (lf 3260687) (lf 3260687)))) (node (node (node (lf 2483134469) (lf 3424599) (lf 2483134469) (lf 2483134469)) (node (lf 8265006124671624773776) (lf 131953475846196) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 46734412128323) (lf 9150666050922397696102) (lf 46734412128323) (lf 46734412128323)) (node (lf 53332689952801) (lf 5903651732698609958920) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 385041) (lf 954862086109429812) (lf 385041) (lf 385041)) (node (lf 10994466657705893576714) (lf 17047224384) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5436416009) (lf 1103475377126588436) (lf 5436416009) (lf 5436416009)) (node (lf 8121098313) (lf 7969930263337716285448) (lf 8121098313) (lf 8121098313))) (node (node (lf 99516339626131) (lf 116557292945492) (lf 99516339626131) (lf 99516339626131)) (node (lf 132504104607917) (lf 9150611986836148224064) (lf 132504104607917) (lf 132504104607917)) (node (lf 13893198023) (lf 1103492970386636836) (lf 13893198023) (lf 13893198023)) (node (lf 17114783975) (lf 7674755343157132083220) (lf 17114783975) (lf 17114783975))) (node (node (lf 1279039888305635340) (lf 8486421093999130017820) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 16711622837) (lf 1008922871206690900) (lf 16711622837) (lf 16711622837)) (node (lf 1540282755513507910) (lf 134706147819630) (lf 1540282755513507910) (lf 1540282755513507910)) (node (lf 3391773) (lf 7969885242734605287460) (lf 3391773) (lf 3391773)))) (node (node (node (lf 73735) (lf 3285391) (lf 73735) (lf 73735)) (node (lf 29140078338083) (lf 8486421107193269551156) (lf 29140078338083) (lf 29140078338083)) (node (lf 117111478853765) (lf 16443490398) (lf 117111478853765) (lf 117111478853765)) (node (lf 1013431976714764448) (lf 8191075019440519381000) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 1695879) (lf 12885426187) (lf 1695879) (lf 1695879)) (node (lf 103915460059301) (lf 17047322700) (lf 103915460059301) (lf 103915460059301)) (node (lf 972891882211803272) (lf 91269531746326) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 13503521126143398363182) (lf 5903651734897633214476) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 10256777044239291965446) (lf 136348502523990) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 169328347742228) (lf 9150539933640156676168) (lf 169328347742228) (lf 169328347742228)) (node (lf 123709085573325) (lf 1103492970520854566) (lf 123709085573325) (lf 123709085573325)) (node (lf 140204310388927) (lf 7969876227838769135638) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 8117414157133615939724) (lf 8486529180390187106332) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1432179319744348190) (lf 1144039663905570900) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 15101272277) (lf 1103492972668338246) (lf 15101272277) (lf 15101272277)) (node (lf 3260715) (lf 972878685991010346) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13490004101) (lf 116557292929035) (lf 13490004101) (lf 13490004101)) (node (lf 8412526040113556504708) (lf 1026940573888315444) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56630687883331) (lf 1103490769484300296) (lf 56630687883331) (lf 56630687883331)) (node (lf 125909316706469) (lf 7453250292487068925960) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 9731940489) (lf 15301640203) (lf 9731940489) (lf 9731940489)) (node (lf 3154468903) (lf 16644784248) (lf 3154468903) (lf 3154468903)) (node (lf 44535388872717) (lf 1103478676064174106) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773452463) (lf 8781370831999322030092) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12416458901) (lf 139653278654564) (lf 12416458901) (lf 12416458901)) (node (lf 170428463505430) (lf 9150620998433449492552) (lf 170428463505430) (lf 170428463505430)) (node (lf 8265082710607389065360) (lf 114360618450986) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3449251) (lf 7305658335394219212826) (lf 3449251) (lf 3449251))) (node (node (lf 14966595743) (lf 125355869110316) (lf 14966595743) (lf 14966595743)) (node (lf 175926223028272) (lf 1080989262411497558) (lf 175926223028272) (lf 175926223028272)) (node (lf 999920078253801626) (lf 1103512765085892696) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3162431) (lf 1071965575314260038) (lf 3162431) (lf 3162431)))))) (node (node (node (node (node (lf 286725) (lf 3506497) (lf 1071978769453793374) (lf 286725)) (node (lf 14966579351) (lf 1144019870011621420) (lf 14966579351) (lf 14966579351)) (node (lf 106115691421857) (lf 1117024657037197398) (lf 106115691421857) (lf 106115691421857)) (node (lf 14832853197) (lf 6124949611188743929864) (lf 14832853197) (lf 14832853197))) (node (node (lf 106507) (lf 10469212171) (lf 106507) (lf 106507)) (node (lf 10847144907794593103878) (lf 9150593965840568942644) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127007083520195) (lf 118756383326216) (lf 127007083520195) (lf 127007083520195)) (node (lf 1892455) (lf 7453277314084833198088) (lf 1892455) (lf 1892455))) (node (node (lf 11879456905) (lf 16107266160) (lf 11879456905) (lf 11879456905)) (node (lf 7449600047) (lf 136354475212896) (lf 7449600047) (lf 7449600047)) (node (lf 121510062301387) (lf 1103489671180615706) (lf 121510062301387) (lf 121510062301387)) (node (lf 62129856716849) (lf 891813890684928012) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12416458889) (lf 139653412872294) (lf 12416458889) (lf 12416458889)) (node (lf 135802505339063) (lf 8265096220299510841420) (lf 135802505339063) (lf 135802505339063)) (node (lf 14698586323) (lf 130853293113386) (lf 14698586323) (lf 14698586323)) (node (lf 3211529) (lf 7305676349792728727578) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335435) (lf 3440973) (lf 1335435) (lf 1335435)) (node (lf 15100813471) (lf 1144040760732860460) (lf 15100813471) (lf 15100813471)) (node (lf 13356277955) (lf 1144039664710877280) (lf 13356277955) (lf 13356277955)) (node (lf 140202833862815) (lf 7305577260705321746440) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 112711552868493) (lf 94567060389932) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416508041) (lf 9150449851752004452406) (lf 12416508041) (lf 12416508041)) (node (lf 5973286983) (lf 108861046964236) (lf 5973286983) (lf 5973286983)) (node (lf 1108016365720617126) (lf 7453367386077380771848) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 14161207443) (lf 1008916276754251848) (lf 14161207443) (lf 14161207443)) (node (lf 11216124835161333678096) (lf 1144030866470240320) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 7449747535) (lf 1103492970118201376) (lf 7449747535) (lf 7449747535)) (node (lf 1859795) (lf 882806691967041556) (lf 1859795) (lf 1859795))) (node (node (lf 120407194820755) (lf 14631010332) (lf 120407194820755) (lf 120407194820755)) (node (lf 136901614297269) (lf 1144037464345411660) (lf 136901614297269) (lf 136901614297269)) (node (lf 119311307415701) (lf 134702926594110) (lf 119311307415701) (lf 119311307415701)) (node (lf 3227925) (lf 936849888300892192) (lf 3227925) (lf 3227925)))) (node (node (node (lf 10000343173) (lf 3408225) (lf 10000343173) (lf 10000343173)) (node (lf 11208532131) (lf 8486367063997741006900) (lf 11208532131) (lf 11208532131)) (node (lf 97926681079912863791333380) (lf 16442818572) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12986944728738332016672) (lf 7674539163777948139528) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 81605370723245044590002182) (lf 1035926879402246196) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 783720904639398026) (lf 123158724870216) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 119311039013063) (lf 1103489670777962516) (lf 119311039013063) (lf 119311039013063)) (node (lf 16040878283) (lf 7010429357724455305228) (lf 16040878283) (lf 16040878283))) (node (node (lf 14295474325) (lf 1026937272333533268) (lf 14295474325) (lf 14295474325)) (node (lf 132504104607889) (lf 9150666030031676768320) (lf 132504104607889) (lf 132504104607889)) (node (lf 16040845519) (lf 1103503965503078436) (lf 16040845519) (lf 16040845519)) (node (lf 25233924184) (lf 7305631311597431685142) (lf 25233924184) (lf 25233924184))) (node (node (lf 103914654638235) (lf 8855392004271011168284) (lf 103914654638235) (lf 103914654638235)) (node (lf 2039993) (lf 139652204511316) (lf 2039993) (lf 2039993)) (node (lf 48934106603593) (lf 114361960628286) (lf 48934106603593) (lf 48934106603593)) (node (lf 3211553) (lf 972878685722574886) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1237127) (lf 3375481) (lf 1237127) (lf 1237127)) (node (lf 15369281699) (lf 8412670159695316156468) (lf 15369281699) (lf 15369281699)) (node (lf 125908377182341) (lf 1103466580228128776) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876195) (lf 7674584199774221926408) (lf 1876195) (lf 1876195))) (node (node (lf 1187857) (lf 13690830859) (lf 1187857) (lf 1187857)) (node (lf 103915728511117) (lf 131955623329876) (lf 103915728511117) (lf 103915728511117)) (node (lf 120410282221763) (lf 134702523662358) (lf 120410282221763) (lf 120410282221763)) (node (lf 140203907735783) (lf 7231817308207136849932) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 819742003734659206) (lf 136354072682616) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 103916265447589) (lf 1080973869248593992) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709085556937) (lf 1103503965637296166) (lf 123709085556937) (lf 123709085556937)) (node (lf 140204243140798) (lf 6272613645666841002010) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 2214846487) (lf 9150620974244193681436) (lf 2214846487) (lf 2214846487)) (node (lf 140200686117023) (lf 1144046260975435860) (lf 140200686117023) (lf 140200686117023)) (node (lf 16711885001) (lf 1103503967784779846) (lf 16711885001) (lf 16711885001)) (node (lf 3260721) (lf 7305766433879904206896) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 548883) (lf 3162439) (lf 7969885260326791331908) (lf 548883)) (node (lf 53330676293663) (lf 9150539918246993887276) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115557171361) (lf 1080987070501879904) (lf 106115557171361) (lf 106115557171361)) (node (lf 15101304989) (lf 7231754255613330292744) (lf 15101304989) (lf 15101304989))) (node (node (lf 1155211) (lf 85770967367708) (lf 1155211) (lf 1155211)) (node (lf 12282290339) (lf 9150611980239078457396) (lf 12282290339) (lf 12282290339)) (node (lf 8486430125394151096454) (lf 1103464381473275916) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61029808136231) (lf 882806691161735176) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 14027202705) (lf 2080903) (lf 14027202705) (lf 14027202705)) (node (lf 16040468655) (lf 136354743648356) (lf 16040468655) (lf 16040468655)) (node (lf 121510062301381) (lf 1103503964831989786) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175186128) (lf 7674737324360576057356) (lf 16175186128) (lf 16175186128))) (node (node (lf 828750302433935496) (lf 139654083993712) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 105015642742935) (lf 1144030867275546700) (lf 105015642742935) (lf 105015642742935)) (node (lf 14698569875) (lf 104465416306736) (lf 14698569875) (lf 14698569875)) (node (lf 3326217) (lf 8781415875692177211418) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597603) (lf 3342673) (lf 1597603) (lf 1597603)) (node (lf 106113677893777) (lf 9150404814656219037748) (lf 106113677893777) (lf 106113677893777)) (node (lf 13624729795) (lf 1144046261780742240) (lf 13624729795) (lf 13624729795)) (node (lf 1008928926708908190) (lf 8191020976244990836744) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 112711552966797) (lf 819754097288069172) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416589961) (lf 1144040761403949110) (lf 12416589961) (lf 12416589961)) (node (lf 5436416069) (lf 1103500665357533196) (lf 5436416069) (lf 5436416069)) (node (lf 6913040457) (lf 7453376393276635529224) (lf 6913040457) (lf 6913040457))) (node (node (lf 1220629) (lf 1117002667811340360) (lf 1220629) (lf 1220629)) (node (lf 12953460911) (lf 1080983770222166080) (lf 12953460911) (lf 12953460911)) (node (lf 6375989319) (lf 1103475378200330276) (lf 6375989319) (lf 6375989319)) (node (lf 2040053) (lf 7305793440084505690132) (lf 2040053) (lf 2040053))) (node (node (lf 981870491076804746) (lf 136349911810076) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1515703) (lf 1144039663368699980) (lf 1515703) (lf 1515703)) (node (lf 9002984002601856041108) (lf 13289062470) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3277079) (lf 7969885240535582031904) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074117765) (lf 3539297) (lf 11074117765) (lf 11074117765)) (node (lf 11476983971) (lf 7527172400960118521908) (lf 11476983971) (lf 11476983971)) (node (lf 117111747289283) (lf 16443031590) (lf 117111747289283) (lf 117111747289283)) (node (lf 123710025179345) (lf 828750301493461000) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1433745) (lf 139650057429044) (lf 1433745) (lf 1433745)) (node (lf 24741897609229) (lf 136352864600136) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455598217) (lf 1103500665894404116) (lf 114912455598217) (lf 114912455598217)) (node (lf 15973761226) (lf 7674512144379207122956) (lf 15973761226) (lf 15973761226))) (node (node (lf 99516339626117) (lf 139652204912724) (lf 99516339626117) (lf 99516339626117)) (node (lf 12148170899) (lf 9150503904843137646664) (lf 12148170899) (lf 12148170899)) (node (lf 62127843418185) (lf 1103478676869480486) (lf 62127843418185) (lf 62127843418185)) (node (lf 1121531563521802424) (lf 891813891356016662) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 121506572230797) (lf 1080949679992782876) (lf 121506572230797) (lf 121506572230797)) (node (lf 12685058221) (lf 8412724220483030745172) (lf 12685058221) (lf 12685058221)) (node (lf 66526426882121) (lf 1103490773510832196) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162407) (lf 7969885243834116915238) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1188959098322862084) (lf 3506553) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15369347237) (lf 1144030865664933940) (lf 15369347237) (lf 15369347237)) (node (lf 8412670170696942895236) (lf 1103473177297993736) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504007363) (lf 7231871349203642138632) (lf 15504007363) (lf 15504007363))) (node (node (lf 5435957261) (lf 1106006) (lf 5435957261) (lf 5435957261)) (node (lf 846773498580123788) (lf 15301640278) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14698537163) (lf 1103490770423824406) (lf 14698537163) (lf 14698537163)) (node (lf 140203907735727) (lf 828750301761896460) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14563860629) (lf 1080987063388209163) (lf 14563860629) (lf 14563860629)) (node (lf 9002857885867424759956) (lf 9150593976835685220424) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709085556881) (lf 96768432144426) (lf 123709085556881) (lf 123709085556881)) (node (lf 3187075) (lf 7305631313796454940698) (lf 3187075) (lf 3187075))) (node (node (lf 4228112411) (lf 1144050655263916060) (lf 4228112411) (lf 4228112411)) (node (lf 1144019871287656622) (lf 131956025983062) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 121510733373595) (lf 1103512764146368586) (lf 121510733373595) (lf 121510733373595)) (node (lf 3424565) (lf 891820490707484740) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138821) (lf 3293511) (lf 8781587036667273412678) (lf 1138821)) (node (lf 10625756950164884652048) (lf 8486511174787770613804) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 869299194305118368) (lf 139653279334500) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1826911) (lf 7969624018563054534664) (lf 1826911) (lf 1826911))) (node (node (lf 1155085) (lf 1080949681536499740) (lf 1155085) (lf 1155085)) (node (lf 15503646887) (lf 1144040761269731380) (lf 15503646887) (lf 15503646887)) (node (lf 1646665) (lf 90169349013516) (lf 1646665) (lf 1646665)) (node (lf 135805726941383) (lf 972878683709308936) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1812111379) (lf 1008911876090232843) (lf 1812111379) (lf 1812111379)) (node (lf 12819226791) (lf 17047535718) (lf 12819226791) (lf 12819226791)) (node (lf 990906280989769924) (lf 1103475377931894816) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16174940336) (lf 7010456383720266088468) (lf 16174940336) (lf 16174940336))) (node (node (lf 972878685320429704) (lf 9150359765465805717532) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 9076653869361651925158) (lf 1117004865827684428) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 186922882998340) (lf 1103492971191943216) (lf 186922882998340) (lf 186922882998340)) (node (lf 3162383) (lf 7453340374375221149722) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483101701) (lf 3490133) (lf 2483101701) (lf 2483101701)) (node (lf 15100813457) (lf 123157382692916) (lf 15100813457) (lf 15100813457)) (node (lf 15235375299) (lf 9150666049822886068324) (lf 15235375299) (lf 15235375299)) (node (lf 1144036915530023070) (lf 7674521149379438624776) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 7527046286980976582794) (lf 864790088797028363) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 101166211170440) (lf 116561118134336) (lf 101166211170440) (lf 101166211170440)) (node (lf 4899512329) (lf 1103469879568367636) (lf 4899512329) (lf 4899512329)) (node (lf 8121098341) (lf 8781541966586139164680) (lf 8121098341) (lf 8121098341))) (node (node (lf 10537312403) (lf 1026932874287022156) (lf 10537312403) (lf 10537312403)) (node (lf 11879686289) (lf 1144037463540105280) (lf 11879686289) (lf 11879686289)) (node (lf 14027448519) (lf 1103486373316771876) (lf 14027448519) (lf 14027448519)) (node (lf 17114800375) (lf 7674737328758622568468) (lf 17114800375) (lf 17114800375))) (node (node (lf 18143888236557) (lf 1144019868937879580) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953526453) (lf 9150666036628746534988) (lf 12953526453) (lf 12953526453)) (node (lf 52232775720983) (lf 134704671424600) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195163) (lf 828755800930730020) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13221798021) (lf 3309929) (lf 13221798021) (lf 13221798021)) (node (lf 15235113123) (lf 8855337974269622157364) (lf 15235113123) (lf 15235113123)) (node (lf 125907840344261) (lf 16443293766) (lf 125907840344261) (lf 125907840344261)) (node (lf 123709890896033) (lf 7453205256490795139080) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1695883) (lf 954863185621057590) (lf 1695883) (lf 1695883)) (node (lf 97318390292645) (lf 126457528238156) (lf 97318390292645) (lf 97318390292645)) (node (lf 936859236700815496) (lf 1103472078725873686) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 130857051963562) (lf 828744804203675660) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 7822230220957683957892) (lf 125353386082390) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1482805) (lf 8412670170690432434248) (lf 1482805) (lf 1482805)) (node (lf 101553901350691461298487312) (lf 1103489671985922086) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1810621) (lf 999900282413105174) (lf 1810621) (lf 1810621))) (node (node (lf 6936696433977169445004) (lf 1035947771532460060) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1564735) (lf 8486529211176512684116) (lf 1564735) (lf 1564735)) (node (lf 66526963769417) (lf 1103500669115629636) (lf 66526963769417) (lf 66526963769417)) (node (lf 3309863) (lf 8781650069469870669862) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1188989885118226438) (lf 3416479) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 99517413499013) (lf 1080962874132316212) (lf 99517413499013) (lf 99517413499013)) (node (lf 47833655337027) (lf 12349145096) (lf 47833655337027) (lf 47833655337027)) (node (lf 1876069) (lf 7969741112153366380552) (lf 1876069) (lf 1876069))) (node (node (lf 3288604689) (lf 15033491552) (lf 3288604689) (lf 3288604689)) (node (lf 3288719399) (lf 2080854) (lf 3288719399) (lf 3288719399)) (node (lf 44535388921925) (lf 1103503964563554326) (lf 44535388921925) (lf 44535388921925)) (node (lf 17114718415) (lf 7674566187574735667212) (lf 17114718415) (lf 17114718415))) (node (node (lf 14563860617) (lf 1080989263955099748) (lf 14563860617) (lf 14563860617)) (node (lf 1499191) (lf 9150611991234194735176) (lf 1499191) (lf 1499191)) (node (lf 132505178546321) (lf 1103489672254357546) (lf 132505178546321) (lf 132505178546321)) (node (lf 3293443) (lf 7305649328194964455450) (lf 3293443) (lf 3293443))) (node (node (lf 10805829787) (lf 109962706092076) (lf 10805829787) (lf 10805829787)) (node (lf 1144019320927797406) (lf 1117015860944044118) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 120410684874907) (lf 1103512764549021776) (lf 120410684874907) (lf 120410684874907)) (node (lf 3359031) (lf 936857586492899398) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204359) (lf 3195211) (lf 1204359) (lf 1204359)) (node (lf 10625756967207516209168) (lf 9150611975841031946284) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1597507) (lf 139654084640880) (lf 1597507) (lf 1597507)) (node (lf 123710025195727) (lf 5903624711100845686792) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 81000834017446539126980612) (lf 810742499986800684) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416508069) (lf 109963377180726) (lf 12416508069) (lf 12416508069)) (node (lf 40136939708425) (lf 134702523580428) (lf 40136939708425) (lf 40136939708425)) (node (lf 1108016365720846534) (lf 7305766411889671651336) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 12013707411) (lf 918844284206678088) (lf 12013707411) (lf 12013707411)) (node (lf 35737416622125) (lf 1144024269400375360) (lf 35737416622125) (lf 35737416622125)) (node (lf 1695823) (lf 1103486373048336416) (lf 1695823) (lf 1695823)) (node (lf 2007219) (lf 7010483405318030360596) (lf 2007219) (lf 2007219))) (node (node (lf 1270031589472165898) (lf 9150395794262824747036) (lf 1270031589472165898) (lf 1270031589472165898)) (node (lf 9076653868811560468630) (lf 139652608131148) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1531272257522401300) (lf 1103500667773452336) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3293455) (lf 7969885237237047148570) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2483200005) (lf 3490135) (lf 2483200005) (lf 2483200005)) (node (lf 1335331) (lf 136351522422836) (lf 1335331) (lf 1335331)) (node (lf 46734412161093) (lf 1144046262183395430) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332287299617) (lf 6272586614173472079880) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 647185) (lf 98965106901044) (lf 647185) (lf 647185)) (node (lf 1342097980609806346) (lf 112163608428616) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 5973286921) (lf 1103478675661520916) (lf 5973286921) (lf 5973286921)) (node (lf 1621357445350457416) (lf 8191291192222633558024) (lf 1621357445350457416) (lf 1621357445350457416))) (node (node (lf 117108525670547) (lf 116557561380948) (lf 117108525670547) (lf 117108525670547)) (node (lf 132503030833297) (lf 1144039662563393600) (lf 132503030833297) (lf 132503030833297)) (node (lf 14966972619) (lf 1103496268921569316) (lf 14966972619) (lf 14966972619)) (node (lf 17114783927) (lf 7969930269934786052116) (lf 17114783927) (lf 17114783927))) (node (node (lf 1279038238836817932) (lf 8855355975473992138780) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 16711622837) (lf 1026937269984608340) (lf 16711622837) (lf 16711622837)) (node (lf 1540282755513507862) (lf 15973417070) (lf 1540282755513507862) (lf 1540282755513507862)) (node (lf 3440925) (lf 855785095410728998) (lf 3440925) (lf 3440925)))) (node (node (node (lf 188423) (lf 3309935) (lf 188423) (lf 188423)) (node (lf 55528894341157) (lf 8855355988668131672116) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907571875973) (lf 1103458883646619656) (lf 125907571875973) (lf 125907571875973)) (node (lf 1013431976714698912) (lf 8781370829800298774536) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 1433759) (lf 13422362631) (lf 1433759) (lf 1433759)) (node (lf 95119232770189) (lf 14227783764) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663051) (lf 1103475377260806166) (lf 1663051) (lf 1663051)) (node (lf 16175194343) (lf 6125012663782550487052) (lf 16175194343) (lf 16175194343))) (node (node (lf 10671546515) (lf 136348770959446) (lf 10671546515) (lf 10671546515)) (node (lf 101716973740181) (lf 1144030867007111240) (lf 101716973740181) (lf 101716973740181)) (node (lf 132505178595533) (lf 1103496269055787046) (lf 132505178595533) (lf 132505178595533)) (node (lf 140204310257855) (lf 7674737329858134196246) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 8117414155484147122316) (lf 8855464061865049227292) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115691372719) (lf 8855473099850629562452) (lf 106115691372719) (lf 106115691372719)) (node (lf 14564368585) (lf 1103496271203270726) (lf 14564368585) (lf 14564368585)) (node (lf 3391789) (lf 7674737340853250474026) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1187977) (lf 9060401163) (lf 1187977) (lf 1187977)) (node (lf 1368103) (lf 139652607934516) (lf 1368103) (lf 1368103)) (node (lf 98530627489893313900199942) (lf 108860778528776) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 134155788370116) (lf 7674611221371986198536) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 10805715085) (lf 15301959780) (lf 10805715085) (lf 10805715085)) (node (lf 4228243499) (lf 2080986) (lf 4228243499) (lf 4228243499)) (node (lf 1495239061920104516) (lf 96767358402586) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 9372026984762097385646) (lf 828755799320117260) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14563942549) (lf 139653278687332) (lf 14563942549) (lf 14563942549)) (node (lf 170427993604118) (lf 1144040762611908680) (lf 170427993604118) (lf 170427993604118)) (node (lf 8855378520966094717072) (lf 1103500667370799146) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3482023) (lf 7453232287984164061210) (lf 3482023) (lf 3482023))) (node (node (lf 10671579287) (lf 126455380754476) (lf 10671579287) (lf 10671579287)) (node (lf 175926223028256) (lf 1117018059967332438) (lf 175926223028256) (lf 175926223028256)) (node (lf 990912328639266970) (lf 130856380121176) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3350935) (lf 1071967774337515594) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 548869) (lf 3522881) (lf 7674737351848366751806) (lf 548869)) (node (lf 14966841503) (lf 9150485875051465343020) (lf 14966841503) (lf 14966841503)) (node (lf 106115691389089) (lf 139654083772502) (lf 106115691389089) (lf 106115691389089)) (node (lf 14832853149) (lf 6272523563778688778248) (lf 14832853149) (lf 14832853149))) (node (node (lf 221195) (lf 10470121500) (lf 221195) (lf 221195)) (node (lf 10847144912192639614982) (lf 1144037462734798900) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 127007486189767) (lf 1103503963624030216) (lf 127007486189767) (lf 127007486189767)) (node (lf 7449927751) (lf 7674638242969750470664) (lf 7449927751) (lf 7449927751))) (node (node (lf 14026940553) (lf 16644104312) (lf 14026940553) (lf 14026940553)) (node (lf 11879702699) (lf 17047486560) (lf 11879702699) (lf 11879702699)) (node (lf 114912724082829) (lf 1103490770692259866) (lf 114912724082829) (lf 114912724082829)) (node (lf 7583965233) (lf 909828289194442764) (lf 7583965233) (lf 7583965233))) (node (node (lf 14563942537) (lf 139653412905062) (lf 14563942537) (lf 14563942537)) (node (lf 101717107859607) (lf 8486457149184428113996) (lf 101717107859607) (lf 101717107859607)) (node (lf 14295916739) (lf 134702523875376) (lf 14295916739) (lf 14295916739)) (node (lf 3227913) (lf 7453250302382673575962) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597579) (lf 3457357) (lf 1597579) (lf 1597579)) (node (lf 10805813393) (lf 9150666019036560490540) (lf 10805813393) (lf 10805813393)) (node (lf 13624713411) (lf 8855473106447699329120) (lf 13624713411) (lf 13624713411)) (node (lf 140202699612367) (lf 7453151213295266594824) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 95118293049477) (lf 1008900880973791243) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416589989) (lf 9150539923744552026166) (lf 12416589989) (lf 12416589989)) (node (lf 48933166964745) (lf 1103492968776024076) (lf 48933166964745) (lf 48933166964745)) (node (lf 9076870067985174806694) (lf 7674728314962298044424) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 12013756563) (lf 1026930675263766600) (lf 12013756563) (lf 12013756563)) (node (lf 11879702701) (lf 1035933474257289280) (lf 11879702701) (lf 11879702701)) (node (lf 5302214727) (lf 1103500666699710496) (lf 5302214727) (lf 5302214727)) (node (lf 1859763) (lf 891813891221798932) (lf 1859763) (lf 1859763))) (node (node (lf 711654513434574986) (lf 123155772080156) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12953526455) (lf 8486529206778466173004) (lf 12953526455) (lf 12953526455)) (node (lf 121510330671253) (lf 12752191550) (lf 121510330671253) (lf 121510330671253)) (node (lf 3162391) (lf 972878685319921696) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11074084997) (lf 3440993) (lf 11074084997) (lf 11074084997)) (node (lf 11476967587) (lf 8855301945472603127860) (lf 11476967587) (lf 11476967587)) (node (lf 112713432342723) (lf 16442884116) (lf 112713432342723) (lf 112713432342723)) (node (lf 1585320401054597152) (lf 7969687068957837836296) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 1187979) (lf 1080962875676033076) (lf 1187979) (lf 1187979)) (node (lf 1417261) (lf 125357748158536) (lf 1417261) (lf 1417261)) (node (lf 114912455614601) (lf 1103490770289606676) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040878251) (lf 7231790286609372577804) (lf 16040878251) (lf 16040878251))) (node (node (lf 12147925125) (lf 1035944471588290644) (lf 12147925125) (lf 12147925125)) (node (lf 8855301943827497320592) (lf 1144046259633258560) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1712209) (lf 1103512761596231716) (lf 1712209) (lf 1712209)) (node (lf 136905775325369) (lf 7453205264187376533526) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 86322065875085) (lf 9150539909450900865052) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953559221) (lf 1026940576035799124) (lf 12953559221) (lf 12953559221)) (node (lf 66526426882133) (lf 1103500668712976446) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244321) (lf 999900283486847014) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1368199) (lf 3408249) (lf 1368199) (lf 1368199)) (node (lf 125905692565667) (lf 8486457135990288580660) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412670172896167502018) (lf 1103469878763061256) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369789635) (lf 7969732104954111623176) (lf 15369789635) (lf 15369789635))) (node (node (lf 1140957193) (lf 14228185172) (lf 1140957193) (lf 1140957193)) (node (lf 103915460010125) (lf 136353669906516) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758980291) (lf 12349259798) (lf 13758980291) (lf 13758980291)) (node (lf 132507192058063) (lf 7305604284502109274124) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10805764245) (lf 17047437447) (lf 10805764245) (lf 10805764245)) (node (lf 103916265447573) (lf 1117002666804428872) (lf 103916265447573) (lf 103916265447573)) (node (lf 132505178579145) (lf 1103512761730449446) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203706269886) (lf 828750302701420570) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 4228128799) (lf 1144040759659118620) (lf 4228128799) (lf 4228128799)) (node (lf 140200551833775) (lf 1144050659022012500) (lf 140200551833775) (lf 140200551833775)) (node (lf 1117015867454554312) (lf 1103512763877933126) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3309873) (lf 7969885249331675054128) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548899) (lf 3211591) (lf 7969930296323065118788) (lf 548899)) (node (lf 53330676293661) (lf 1035922479141011500) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115557105825) (lf 1035953273251348580) (lf 106115557105825) (lf 106115557105825)) (node (lf 14832804045) (lf 7305541231908302716936) (lf 14832804045) (lf 14832804045))) (node (node (lf 1269899) (lf 119857236639755) (lf 1269899) (lf 1269899)) (node (lf 15503515811) (lf 1144039661758087220) (lf 15503515811) (lf 15503515811)) (node (lf 1035937878814244998) (lf 1103466580496564236) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131407143526599) (lf 891813890416492552) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7674638256168252833928) (lf 2080779) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11745452199) (lf 17047519332) (lf 11745452199) (lf 11745452199)) (node (lf 114912724033677) (lf 130852219371546) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175186096) (lf 7969885229540465754124) (lf 16175186096) (lf 16175186096))) (node (node (lf 972865490509791368) (lf 139654620831864) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 135802505322663) (lf 1008918473160179788) (lf 135802505322663) (lf 135802505322663)) (node (lf 981901281160872082) (lf 1103489672657010736) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3178765) (lf 7453277323980437848090) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7158066364012550996100) (lf 3391829) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 123705863938193) (lf 109963242962996) (lf 123705863938193) (lf 123705863938193)) (node (lf 14161600707) (lf 8855473108646722584676) (lf 14161600707) (lf 14161600707)) (node (lf 1144037465621479582) (lf 8781316786604770230280) (lf 1144037465621479582) (lf 1144037465621479582))) (node (node (lf 6346382602072256233604) (lf 12080701492) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 828759099600830600) (lf 9150666024534118629430) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535120437257) (lf 118756651761676) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121098343) (lf 7674737322161552801800) (lf 8121098343) (lf 8121098343))) (node (node (lf 46732801187861) (lf 139651399606344) (lf 46732801187861) (lf 46732801187861)) (node (lf 16174686383) (lf 139652608032832) (lf 16174686383) (lf 16174686383)) (node (lf 7449731143) (lf 1103478676735262756) (lf 7449731143) (lf 7449731143)) (node (lf 2007269) (lf 7453367392674450538516) (lf 2007269) (lf 2007269))) (node (node (lf 981871590588432522) (lf 17046929436) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 16711622839) (lf 8855473095452583051340) (lf 16711622839) (lf 16711622839)) (node (lf 9003002017000365523092) (lf 13557497930) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293463) (lf 7674755349754201849888) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13221601413) (lf 3457381) (lf 13221601413) (lf 13221601413)) (node (lf 12013854883) (lf 7822320306140008218676) (lf 12013854883) (lf 12013854883)) (node (lf 125907840311491) (lf 16443113520) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025179297) (lf 7010483398720960593928) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1695889) (lf 139650056749067) (lf 1695889) (lf 1695889)) (node (lf 26941055082509) (lf 17047289928) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311039013001) (lf 1103503964429336596) (lf 119311039013001) (lf 119311039013001)) (node (lf 15973761194) (lf 7969660049559096819724) (lf 15973761194) (lf 15973761194))) (node (node (lf 117108525670533) (lf 14630838358) (lf 117108525670533) (lf 117108525670533)) (node (lf 12282388643) (lf 1144026468960534600) (lf 12282388643) (lf 12282388643)) (node (lf 62128917192781) (lf 96768163708966) (lf 62128917192781) (lf 62128917192781)) (node (lf 136905573990584) (lf 909828289865531414) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 88521223348365) (lf 1116978477548617756) (lf 88521223348365) (lf 88521223348365)) (node (lf 12685058205) (lf 8855446078252865290324) (lf 12685058205) (lf 12685058205)) (node (lf 53332287332425) (lf 108864805060676) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211559) (lf 8191246172719034187814) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9740205138888510980100) (lf 3539321) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12148056197) (lf 1008905279020646452) (lf 12148056197) (lf 12148056197)) (node (lf 8412670172895966150788) (lf 1103475376321282056) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504007331) (lf 7305658325498614562824) (lf 15504007331) (lf 15504007331))) (node (node (lf 2214731785) (lf 1785991) (lf 2214731785) (lf 2214731785)) (node (lf 846771849111306380) (lf 15435874390) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14698504387) (lf 1103496267982045206) (lf 14698504387) (lf 14698504387)) (node (lf 17114718439) (lf 7010483400919983849484) (lf 17114718439) (lf 17114718439))) (node (node (lf 10805764233) (lf 1117015861950873696) (lf 10805764233) (lf 10805764233)) (node (lf 9002839869819446395028) (lf 1144037464076976200) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 132505178579089) (lf 134702523826218) (lf 132505178579089) (lf 132505178579089)) (node (lf 3195139) (lf 7453205266386399789082) (lf 3195139) (lf 3195139))) (node (node (lf 4228112407) (lf 7822230229749414133804) (lf 4228112407) (lf 4228112407)) (node (lf 1144019871287656606) (lf 1026943867054456918) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 122610245066955) (lf 1103500669920936016) (lf 122610245066955) (lf 122610245066955)) (node (lf 3473717) (lf 936856486981271620) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1204357) (lf 3342663) (lf 8191327255104513048646) (lf 1204357)) (node (lf 10625756967207516225564) (lf 9150593961442522431532) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 869299194305052832) (lf 1080990369036763238) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 53332690001999) (lf 8190984947447971807240) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 42334217805837) (lf 1116978478555529244) (lf 42334217805837) (lf 42334217805837)) (node (lf 127005875298467) (lf 9150666023434607001652) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535120453701) (lf 1103473177566429196) (lf 44535120453701) (lf 44535120453701)) (node (lf 135805726941351) (lf 999900281473581064) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1812127763) (lf 1026926274868150283) (lf 1812127763) (lf 1812127763)) (node (lf 16040452263) (lf 136355548954736) (lf 16040452263) (lf 16040452263)) (node (lf 990906280989769868) (lf 1103478676466827296) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2023669) (lf 7305604288900155785236) (lf 2023669) (lf 2023669))) (node (node (lf 972878685320413320) (lf 8412526031313100505116) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 9076653869361651925142) (lf 139651667640396) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 186922882998292) (lf 111062486171696) (lf 186922882998292) (lf 186922882998292)) (node (lf 3211535) (lf 7305793443383040573466) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630585349) (lf 3539285) (lf 4630585349) (lf 4630585349)) (node (lf 15101075617) (lf 125356405981236) (lf 15101075617) (lf 15101075617)) (node (lf 8338874188302428700867) (lf 1144046262049177700) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1843297) (lf 7969669054559328321544) (lf 1843297) (lf 1843297))) (node (node (lf 7527046286980775231620) (lf 900818890580885556) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 101166882275464) (lf 125357211287616) (lf 101166882275464) (lf 101166882275464)) (node (lf 5973352521) (lf 1103472078591655956) (lf 5973352521) (lf 5973352521)) (node (lf 7584129097) (lf 7674755336560062316552) (lf 7584129097) (lf 7584129097))) (node (node (lf 12147925139) (lf 1026932874555457612) (lf 12147925139) (lf 12147925139)) (node (lf 16174686381) (lf 8486529200181396406336) (lf 16174686381) (lf 16174686381)) (node (lf 14966989007) (lf 1103489671851704356) (lf 14966989007) (lf 14966989007)) (node (lf 16712130791) (lf 7969885233938512265236) (lf 16712130791) (lf 16712130791))) (node (node (lf 15944730714125) (lf 8855337961075482624028) (lf 15944730714125) (lf 15944730714125)) (node (lf 136902151184565) (lf 1144046260438564940) (lf 136902151184565) (lf 136902151184565)) (node (lf 48934106488855) (lf 14497022040) (lf 48934106488855) (lf 48934106488855)) (node (lf 3244315) (lf 936849888569327652) (lf 3244315) (lf 3244315)))) (node (node (node (lf 7231862348606289805445) (lf 3342697) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8338730055520019054755) (lf 9150485879449511854132) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 112713432342661) (lf 16443375696) (lf 112713432342661) (lf 112713432342661)) (node (lf 123709622460577) (lf 7674566185375712411656) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1302663) (lf 1080963975187660854) (lf 1302663) (lf 1302663)) (node (lf 103915728511147) (lf 131955086458956) (lf 103915728511147) (lf 103915728511147)) (node (lf 972888033719779464) (lf 90170020102166) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1957999) (lf 7305586270103599759372) (lf 1957999) (lf 1957999))) (node (node (lf 10256632915856606773254) (lf 126452897726550) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 20669964324) (lf 8486457146985404858440) (lf 20669964324) (lf 20669964324)) (node (lf 101553901350691461298454544) (lf 107763280150566) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16376365244) (lf 1071957876451164182) (lf 16376365244) (lf 16376365244))) (node (node (lf 8117288054694580748428) (lf 9150593952646429409308) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 35738356211759) (lf 8855464092651374805076) (lf 35738356211759) (lf 35738356211759)) (node (lf 123709622493385) (lf 1103503967650562116) (lf 123709622493385) (lf 123709622493385)) (node (lf 3162411) (lf 828759099868315690) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1122437) (lf 3383707) (lf 1122437) (lf 1122437)) (node (lf 125906229502117) (lf 1116991671688151092) (lf 125906229502117) (lf 125906229502117)) (node (lf 47834058006599) (lf 1103486371437723656) (lf 47834058006599) (lf 47834058006599)) (node (lf 6778560549) (lf 8781397851398063046664) (lf 6778560549) (lf 6778560549))) (node (node (lf 5436088337) (lf 15033524320) (lf 5436088337) (lf 5436088337)) (node (lf 4228259887) (lf 15302606948) (lf 4228259887) (lf 4228259887)) (node (lf 44535388921869) (lf 130851950936086) (lf 44535388921869) (lf 44535388921869)) (node (lf 17114718383) (lf 7969714092754625363980) (lf 17114718383) (lf 17114718383))) (node (node (lf 14564139159) (lf 1080989264223535204) (lf 14564139159) (lf 14564139159)) (node (lf 34638307581975) (lf 1144039663100264520) (lf 34638307581975) (lf 34638307581975)) (node (lf 132506252353681) (lf 1103490771766001706) (lf 132506252353681) (lf 132506252353681)) (node (lf 3318163) (lf 7453223280784909303834) (lf 3318163) (lf 3318163))) (node (node (lf 10805829783) (lf 14631141420) (lf 10805829783) (lf 10805829783)) (node (lf 1581121) (lf 139653009899606) (lf 1581121) (lf 1581121)) (node (lf 999920078253867210) (lf 130855843250256) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3424567) (lf 972886383511928902) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335431) (lf 3260747) (lf 1335431) (lf 1335431)) (node (lf 10805829789) (lf 1144039661221216300) (lf 10805829789) (lf 10805829789)) (node (lf 4765294659) (lf 139654621511800) (lf 4765294659) (lf 4765294659)) (node (lf 140202833862875) (lf 6124985639985762959368) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 95117487743109) (lf 11543085067) (lf 95117487743109) (lf 95117487743109)) (node (lf 11208532105) (lf 125356540198966) (lf 11208532105) (lf 11208532105)) (node (lf 48933703852103) (lf 12349177868) (lf 48933703852103) (lf 48933703852103)) (node (lf 1108016365720846502) (lf 7674701293364533772296) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 14161191059) (lf 954873081225707592) (lf 14161191059) (lf 14161191059)) (node (lf 62126769446957) (lf 8486421113790339317824) (lf 62126769446957) (lf 62126769446957)) (node (lf 5436465227) (lf 1103489671583268896) (lf 5436465227) (lf 5436465227)) (node (lf 2023651) (lf 7305631310497920057364) (lf 2023651) (lf 2023651))) (node (node (lf 87421711769747) (lf 1144013271868014620) (lf 87421711769747) (lf 87421711769747)) (node (lf 106115288719541) (lf 8486511192379956658252) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311307530437) (lf 118759067680816) (lf 119311307530437) (lf 119311307530437)) (node (lf 3326223) (lf 7305703374689027883040) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630683653) (lf 3162463) (lf 4630683653) (lf 4630683653)) (node (lf 2617548835) (lf 17047126068) (lf 2617548835) (lf 2617548835)) (node (lf 55530505183301) (lf 1144050660229972070) (lf 55530505183301) (lf 55530505183301)) (node (lf 1585320401457315920) (lf 828747002958528520) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 385055) (lf 119858848129076) (lf 385055) (lf 385055)) (node (lf 11745468587) (lf 116561655005256) (lf 11745468587) (lf 11745468587)) (node (lf 99135164195684672269221896) (lf 134702523645972) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1621361843396968520) (lf 8191327221019652587528) (lf 1621361843396968520) (lf 1621361843396968520))) (node (node (lf 117110136283283) (lf 119860995612756) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953460881) (lf 8855473088855513284672) (lf 12953460881) (lf 12953460881)) (node (lf 16040714443) (lf 114360215797796) (lf 16040714443) (lf 16040714443)) (node (lf 16577781943) (lf 6272586621870053474326) (lf 16577781943) (lf 16577781943))) (node (node (lf 1279039888305586188) (lf 1144026466007744540) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1581241) (lf 1035944469373567060) (lf 1581241) (lf 1581241)) (node (lf 1540279456911376406) (lf 1103489673596534846) (lf 1540279456911376406) (lf 1540279456911376406)) (node (lf 3490077) (lf 891813892429758502) (lf 3490077) (lf 3490077)))) (node (node (node (lf 319495) (lf 3457393) (lf 319495) (lf 319495)) (node (lf 10773348923200854310916) (lf 9150503893848021368884) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125908377247941) (lf 1103463281693196296) (lf 125908377247941) (lf 125908377247941)) (node (lf 1013431976446263456) (lf 7231862342004387381256) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1695903) (lf 13422878792) (lf 1695903) (lf 1695903)) (node (lf 103915460059277) (lf 123159530176596) (lf 103915460059277) (lf 103915460059277)) (node (lf 12175202411205714526218) (lf 93468555034646) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 17114734831) (lf 6272586616372495335436) (lf 17114734831) (lf 17114734831))) (node (node (lf 12282159251) (lf 17046757462) (lf 12282159251) (lf 12282159251)) (node (lf 103915996995749) (lf 1008916274136924232) (lf 103915996995749) (lf 103915996995749)) (node (lf 123709085573321) (lf 114360350015526) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203773386943) (lf 7969885235038023893014) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 8117414157133615890572) (lf 9150611967044938924060) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115691372703) (lf 9150621005030519259220) (lf 106115691372703) (lf 106115691372703)) (node (lf 16711885013) (lf 114362497499206) (lf 16711885013) (lf 16711885013)) (node (lf 3178801) (lf 7969885246033140170794) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13490069641) (lf 123154362793995) (lf 13490069641) (lf 13490069641)) (node (lf 30239724199971) (lf 8412724202890844700724) (lf 30239724199971) (lf 30239724199971)) (node (lf 98531217785703672605851654) (lf 1103492968507588616) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 134155788370084) (lf 7969759126551875895304) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 11879456909) (lf 15436144742) (lf 11879456909) (lf 11879456909)) (node (lf 7449468971) (lf 125359358771296) (lf 7449468971) (lf 7449468971)) (node (lf 1495237412451287052) (lf 134702523695130) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1974385) (lf 7453250294686092181516) (lf 1974385) (lf 1974385))) (node (node (lf 12416360585) (lf 1080990363466727526) (lf 12416360585) (lf 12416360585)) (node (lf 105015777091763) (lf 9150666034429723279432) (lf 105015777091763) (lf 105015777091763)) (node (lf 8855446076609906966672) (lf 118758665027626) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3514795) (lf 6494019610548032061466) (lf 3514795) (lf 3514795))) (node (node (lf 12819095707) (lf 136350985551916) (lf 12819095707) (lf 12819095707)) (node (lf 175926222913568) (lf 139653278367830) (lf 175926222913568) (lf 175926222913568)) (node (lf 999919527894007962) (lf 5460866824533992112136) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3375425) (lf 972891881070067792) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 286731) (lf 3547567) (lf 7969885257028256448574) (lf 286731)) (node (lf 8191210140627843104918) (lf 8412670155297269645356) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691323553) (lf 139654620708950) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101305045) (lf 6493884492663606050824) (lf 15101305045) (lf 15101305045))) (node (node (lf 352267) (lf 918820094950866972) (lf 352267) (lf 352267)) (node (lf 10847144912193109417990) (lf 8486529193584326639668) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 127007486173379) (lf 1103512759717183496) (lf 127007486173379) (lf 127007486173379)) (node (lf 7449927719) (lf 7969786148149640167432) (lf 7449927719) (lf 7449927719))) (node (node (lf 11879587985) (lf 16643981323) (lf 11879587985) (lf 11879587985)) (node (lf 11879702695) (lf 126459138850916) (lf 11879702695) (lf 11879702695)) (node (lf 121509793849541) (lf 114359544709146) (lf 121509793849541) (lf 121509793849541)) (node (lf 1657386792661942320) (lf 936849886958714892) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 14564139169) (lf 1117024658043895920) (lf 14564139169) (lf 14564139169)) (node (lf 105015642841255) (lf 8855392030659290234956) (lf 105015642841255) (lf 105015642841255)) (node (lf 14295916691) (lf 12349472816) (lf 14295916691) (lf 14295916691)) (node (lf 3260681) (lf 7674611231267590848538) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335443) (lf 3178833) (lf 1335443) (lf 1335443)) (node (lf 12953329821) (lf 1144046258291081260) (lf 12953329821) (lf 12953329821)) (node (lf 14161584323) (lf 1144040764222521440) (lf 14161584323) (lf 14161584323)) (node (lf 140202699612319) (lf 7674512142180183867400) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 112710479093893) (lf 1035922481355735084) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879620745) (lf 1080983769551077430) (lf 11879620745) (lf 11879620745)) (node (lf 4899528713) (lf 1103496267310956556) (lf 4899528713) (lf 4899528713)) (node (lf 7584145509) (lf 7969876220142187741192) (lf 7584145509) (lf 7584145509))) (node (node (lf 14161240211) (lf 1035937874518523976) (lf 14161240211) (lf 14161240211)) (node (lf 106114751783085) (lf 1080969471202082880) (lf 106114751783085) (lf 106114751783085)) (node (lf 6375989323) (lf 1103503965234642976) (lf 6375989323) (lf 6375989323)) (node (lf 1728691) (lf 936849887495585812) (lf 1728691) (lf 1728691))) (node (node (lf 8043492070650799079562) (lf 125354795368476) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953526455) (lf 8855464088253328293964) (lf 12953526455) (lf 12953526455)) (node (lf 9003002018649834406084) (lf 134703329247300) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3211543) (lf 1071957877122252832) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13221568645) (lf 3490145) (lf 13221568645) (lf 13221568645)) (node (lf 12013838499) (lf 9150449850652492824628) (lf 12013838499) (lf 12013838499)) (node (lf 117111478853827) (lf 16442982432) (lf 117111478853827) (lf 117111478853827)) (node (lf 123710025212121) (lf 6125039683181291503624) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 1187975) (lf 1116991672695062580) (lf 1187975) (lf 1187975)) (node (lf 26941055131685) (lf 126457259802696) (lf 26941055131685) (lf 26941055131685)) (node (lf 119310502125705) (lf 108861583835156) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040681643) (lf 7305577262904345001996) (lf 16040681643) (lf 16040681643))) (node (node (lf 14295408773) (lf 1080980467862077524) (lf 14295408773) (lf 14295408773)) (node (lf 12282405043) (lf 1144050657679835200) (lf 12282405043) (lf 12282405043)) (node (lf 62127843434573) (lf 130852890460196) (lf 62127843434573) (lf 62127843434573)) (node (lf 136905708437720) (lf 7674566193072293806102) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 103914386186389) (lf 1008892084881113116) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953559213) (lf 1080983771564343380) (lf 12953559213) (lf 12953559213)) (node (lf 53332287348809) (lf 1103503967247908926) (lf 53332287348809) (lf 53332287348809)) (node (lf 3277089) (lf 1071957877524906022) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1630343) (lf 3424633) (lf 1630343) (lf 1630343)) (node (lf 12148121765) (lf 8855392017465150701620) (lf 12148121765) (lf 12148121765)) (node (lf 7822338331541218279556) (lf 87970057289736) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369789603) (lf 6494001586253917896712) (lf 15369789603) (lf 15369789603))) (node (node (lf 2214731789) (lf 14227767307) (lf 2214731789) (lf 2214731789)) (node (lf 846773498580123812) (lf 17047388244) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14698520779) (lf 1103486372377247766) (lf 14698520779) (lf 14698520779)) (node (lf 132507192058031) (lf 7453178237092054122508) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10134659209) (lf 1026943869403299936) (lf 10134659209) (lf 10134659209)) (node (lf 103915996881045) (lf 139651399204936) (lf 103915996881045) (lf 103915996881045)) (node (lf 114912724066449) (lf 130853024677926) (lf 114912724066449) (lf 114912724066449)) (node (lf 1148553160883421374) (lf 7010483408616565243930) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 6375612447) (lf 9150666010240467468316) (lf 6375612447) (lf 6375612447)) (node (lf 140200551833759) (lf 123159932829782) (lf 140200551833759) (lf 140200551833759)) (node (lf 122610379350219) (lf 1103496271471706186) (lf 122610379350219) (lf 122610379350219)) (node (lf 3375413) (lf 891817192172601406) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227975) (lf 7969903275824812474438) (lf 77978150488493595035746308)) (node (lf 53330676293649) (lf 1116987273641639980) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115288670369) (lf 1080989269525135460) (lf 106115288670369) (lf 106115288670369)) (node (lf 14832803997) (lf 7453115184498247565320) (lf 14832803997) (lf 14832803997))) (node (node (lf 1400971) (lf 1026906486007955484) (lf 1400971) (lf 1400971)) (node (lf 12282355879) (lf 8855473082258443518004) (lf 12282355879) (lf 12282355879)) (node (lf 1035941177416278150) (lf 1103469879031496716) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 131407143526567) (lf 909828288926007304) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1204243) (lf 2080907) (lf 1204243) (lf 1204243)) (node (lf 12819226795) (lf 131956831289446) (lf 12819226795) (lf 12819226795)) (node (lf 121510062301325) (lf 1103472079396962336) (lf 121510062301325) (lf 121510062301325)) (node (lf 132507124760752) (lf 7305586274501646270484) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 972878685320429716) (lf 8486276978811053899804) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 135802505322647) (lf 1035940071327055948) (lf 135802505322647) (lf 135802505322647)) (node (lf 1744981) (lf 1103490772168654896) (lf 1744981) (lf 1744981)) (node (lf 3195149) (lf 891813891624452122) (lf 3195149) (lf 3195149)))) (node (node (node (lf 872488965) (lf 3424597) (lf 872488965) (lf 872488965)) (node (lf 123708011454621) (lf 112162266251316) (lf 123708011454621) (lf 123708011454621)) (node (lf 15235342531) (lf 9150621013826612281444) (lf 15235342531) (lf 15235342531)) (node (lf 9371954918371161129118) (lf 828744803935240200) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 7526974222789667537028) (lf 12080021515) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 101166882275492) (lf 1144046258962169910) (lf 101166882275492) (lf 101166882275492)) (node (lf 5973286981) (lf 1103503963892465676) (lf 5973286981) (lf 5973286981)) (node (lf 7584145481) (lf 7969885227341442498568) (lf 7584145481) (lf 7584145481))) (node (node (lf 10182836931262867980292) (lf 139651399639112) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 132504104607919) (lf 8486511185782886891584) (lf 132504104607919) (lf 132504104607919)) (node (lf 7449862223) (lf 134702523777060) (lf 7449862223) (lf 7449862223)) (node (lf 2007253) (lf 7674728321559367811092) (lf 2007253) (lf 2007253))) (node (node (lf 1286173) (lf 8486367050803601473564) (lf 1286173) (lf 1286173)) (node (lf 16711622839) (lf 9150621000632472748108) (lf 16711622839) (lf 16711622839)) (node (lf 9003002018649834291348) (lf 134704134553680) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3326231) (lf 8781559994178788212768) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11074183301) (lf 3539301) (lf 11074183301) (lf 11074183301)) (node (lf 15235080355) (lf 8265042163909842763828) (lf 15235080355) (lf 15235080355)) (node (lf 125908377182403) (lf 2007224) (lf 125908377182403) (lf 125908377182403)) (node (lf 123710025113761) (lf 7231844327605877866504) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1302667) (lf 12214919222) (lf 1302667) (lf 1302667)) (node (lf 1351106279510458404) (lf 123158993305676) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 972891882211819716) (lf 1103512760522489876) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 15973564586) (lf 5682272791614206427148) (lf 15973564586) (lf 15973564586))) (node (node (lf 117110136348821) (lf 123154362794070) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282388627) (lf 954873077937373256) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192777) (lf 12349390886) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007261) (lf 936849887629803542) (lf 2007261) (lf 2007261))) (node (node (lf 103914654638221) (lf 139648446414876) (lf 103914654638221) (lf 103914654638221)) (node (lf 12684992669) (lf 9150593983432754987092) (lf 12684992669) (lf 12684992669)) (node (lf 66526963769429) (lf 1103492972534120516) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227943) (lf 8781587019075087368230) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9740205138888510980100) (lf 3187075) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15369412773) (lf 1026919677798563892) (lf 15369412773) (lf 15369412773)) (node (lf 8412670172896167501956) (lf 1103478674856214536) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1859779) (lf 7453232278088559411208) (lf 1859779) (lf 1859779))) (node (node (lf 3288473609) (lf 1785867) (lf 3288473609) (lf 3288473609)) (node (lf 846773498580074636) (lf 16107044950) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8043708269824413548682) (lf 114359276273686) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040911055) (lf 7231844329804901122060) (lf 16040911055) (lf 16040911055))) (node (node (lf 12416458903) (lf 1035953267681312868) (lf 12416458903) (lf 12416458903)) (node (lf 9002857884217955877012) (lf 8486529204579442917448) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 132506252353737) (lf 12349423658) (lf 132506252353737) (lf 132506252353737)) (node (lf 3227907) (lf 7674566195271317061658) (lf 3227907) (lf 3227907))) (node (node (lf 6375596055) (lf 8855247897879028072492) (lf 6375596055) (lf 6375596055)) (node (lf 1144019871287591070) (lf 1035951066443415638) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 122610245066907) (lf 118761215164496) (lf 122610245066907) (lf 122610245066907)) (node (lf 3506485) (lf 972885284000301124) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1335429) (lf 3457353) (lf 8781623065464292442182) (lf 1335429)) (node (lf 87046201075363972919820304) (lf 8486529189186280128556) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 869299194036617376) (lf 139653413552230) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 12913153249393488019486) (lf 8781280757807751200776) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 80999653353768227677749252) (lf 1116978478823964700) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8486322024707295297670) (lf 1144046258827952180) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964805) (lf 1103475376589717516) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407143297191) (lf 1071957875511640072) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10134659219) (lf 1035933476472012864) (lf 10134659219) (lf 10134659219)) (node (lf 16040583343) (lf 17047617648) (lf 16040583343) (lf 16040583343)) (node (lf 990904631520952460) (lf 134702523744288) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007267) (lf 7969687075554907602964) (lf 2007267) (lf 2007267))) (node (node (lf 10404098780955983101962) (lf 8486313007608072929308) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 9076626847213796245654) (lf 1026940575498928204) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1531272257522401300) (lf 1103496269726875696) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3244303) (lf 7453376403172240179226) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1409392645) (lf 3359063) (lf 1409392645) (lf 1409392645)) (node (lf 123708011454609) (lf 126455917625396) (lf 123708011454609) (lf 123708011454609)) (node (lf 1613893) (lf 1144050660095754340) (lf 1613893) (lf 1613893)) (node (lf 53332690018337) (lf 8191029983444245594120) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 253969) (lf 918833289358835764) (lf 253969) (lf 253969)) (node (lf 101166882259080) (lf 136352327729216) (lf 101166882259080) (lf 101166882259080)) (node (lf 48933703852041) (lf 1103473178103300116) (lf 48933703852041) (lf 48933703852041)) (node (lf 8121000009) (lf 7969903241739952013320) (lf 8121000009) (lf 8121000009))) (node (node (lf 14295408787) (lf 1117004866834595916) (lf 14295408787) (lf 14295408787)) (node (lf 106114751766673) (lf 8855464081656258527296) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040730831) (lf 1103490771363348516) (lf 16040730831) (lf 16040730831)) (node (lf 16712130743) (lf 8191246162823429537812) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143888187405) (lf 1144024266984456220) (lf 18143888187405) (lf 18143888187405)) (node (lf 1515701) (lf 1144050658485141580) (lf 1515701) (lf 1515701)) (node (lf 52232641372183) (lf 134705074077790) (lf 52232641372183) (lf 52232641372183)) (node (lf 3277083) (lf 7674737337554715590692) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1105927) (lf 3211631) (lf 1105927) (lf 1105927)) (node (lf 1351717) (lf 1144024268595068980) (lf 1351717) (lf 1351717)) (node (lf 125908377215173) (lf 16443441240) (lf 125908377215173) (lf 125908377215173)) (node (lf 1013431976714764496) (lf 7969714090555602108424) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1433735) (lf 12886007872) (lf 1433735) (lf 1433735)) (node (lf 97318390292621) (lf 136353133035596) (lf 97318390292621) (lf 97318390292621)) (node (lf 972891882211819656) (lf 1103473178237517846) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 13503521126143398363182) (lf 8781325796003048243212) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 10256777031044682629126) (lf 131950455947350) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 20669964308) (lf 8855392028460266979400) (lf 20669964308) (lf 20669964308)) (node (lf 114912858317001) (lf 1103490771497566246) (lf 114912858317001) (lf 114912858317001)) (node (lf 140204310388959) (lf 7305793441184017317910) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 8117414157133615939732) (lf 1144037461124186140) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35738356211743) (lf 9150611997831264501844) (lf 35738356211743) (lf 35738356211743)) (node (lf 136904298930389) (lf 1103512763743715396) (lf 136904298930389) (lf 136904298930389)) (node (lf 3244331) (lf 891813892698193962) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13490004101) (lf 112159246352395) (lf 13490004101) (lf 13490004101)) (node (lf 125906229436549) (lf 139650057027636) (lf 125906229436549) (lf 125906229436549)) (node (lf 56630687899719) (lf 1103489669972656136) (lf 56630687899719) (lf 56630687899719)) (node (lf 195719848296484) (lf 7305676339897124077576) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 5436219409) (lf 15301927012) (lf 5436219409) (lf 5436219409)) (node (lf 7449485359) (lf 16107913328) (lf 7449485359) (lf 7449485359)) (node (lf 42336231399437) (lf 1103469879971020826) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203773452495) (lf 8191075021639542636556) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10805747849) (lf 1117018060974129252) (lf 10805747849) (lf 10805747849)) (node (lf 170428463505446) (lf 8855473093253559795784) (lf 170428463505446) (lf 170428463505446)) (node (lf 8855446076609906966728) (lf 1103496269324222506) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3350935) (lf 6272640667264605274138) (lf 3350935) (lf 3350935))) (node (node (lf 12819112095) (lf 123156845821996) (lf 12819112095) (lf 12819112095)) (node (lf 35738356162593) (lf 1035953265466703958) (lf 35738356162593) (lf 35738356162593)) (node (lf 999920078253867162) (lf 1103503968992739416) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3522871) (lf 999907981276201030) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1597575) (lf 3293515) (lf 1597575) (lf 1597575)) (node (lf 123705863954589) (lf 8855473077860397006892) (lf 123705863954589) (lf 123705863954589)) (node (lf 5033730115) (lf 8855464099248444571744) (lf 5033730115) (lf 5033730115)) (node (lf 123710025195679) (lf 828743704423596040) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 95118293082253) (lf 11543863340) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416589991) (lf 136351656640566) (lf 12416589991) (lf 12416589991)) (node (lf 5436416071) (lf 1103489670241091596) (lf 5436416071) (lf 5436416071)) (node (lf 1071983720075411622) (lf 7969849198544423469064) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 10403111059) (lf 109960223178824) (lf 10403111059) (lf 10403111059)) (node (lf 11215908654132681342992) (lf 1144026468423663680) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5436465223) (lf 1103490771094913056) (lf 5436465223) (lf 5436465223)) (node (lf 2023635) (lf 7969714097152671875092) (lf 2023635) (lf 2023635))) (node (node (lf 120407194837147) (lf 9150404801462079504412) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416639157) (lf 8855446073854818779212) (lf 12416639157) (lf 12416639157)) (node (lf 117112149942421) (lf 1103503966308384816) (lf 117112149942421) (lf 117112149942421)) (node (lf 3178773) (lf 891813892027105312) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630814725) (lf 3318163) (lf 4630814725) (lf 4630814725)) (node (lf 2885984291) (lf 7379562419573154644020) (lf 2885984291) (lf 2885984291)) (node (lf 55531042054213) (lf 1144050660901060720) (lf 55531042054213) (lf 55531042054213)) (node (lf 1585320401457315872) (lf 7305604282303086018568) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 647199) (lf 119858847449099) (lf 647199) (lf 647199)) (node (lf 11611234467) (lf 13422477384) (lf 11611234467) (lf 11611234467)) (node (lf 114912455614661) (lf 12349243412) (lf 114912455614661) (lf 114912455614661)) (node (lf 1621361844068073544) (lf 8781623031379431981064) (lf 1621361844068073544) (lf 1621361844068073544))) (node (node (lf 10537312389) (lf 119860995194891) (lf 10537312389) (lf 10537312389)) (node (lf 16174817457) (lf 9150620994035402981440) (lf 16174817457) (lf 16174817457)) (node (lf 14966972615) (lf 1103500666968145956) (lf 14966972615) (lf 14966972615)) (node (lf 1144050661371723958) (lf 828747003898052630) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 88521223397525) (lf 954848888681562140) (lf 88521223397525) (lf 88521223397525)) (node (lf 16711688377) (lf 1080980466318360660) (lf 16711688377) (lf 16711688377)) (node (lf 1777753) (lf 1103490773108179006) (lf 1777753) (lf 1777753)) (node (lf 3522845) (lf 909828290939273254) (lf 3522845) (lf 3522845)))) (node (node (node (lf 581639) (lf 3482023) (lf 581639) (lf 581639)) (node (lf 11611185315) (lf 1144026467618357300) (lf 11611185315) (lf 11611185315)) (node (lf 117111747289221) (lf 1103464381204840456) (lf 117111747289221) (lf 117111747289221)) (node (lf 1013430876934635680) (lf 7305649318299359805448) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 1695919) (lf 13422362635) (lf 1695919) (lf 1695919)) (node (lf 103915728511141) (lf 125358553464916) (lf 103915728511141) (lf 103915728511141)) (node (lf 1486230763019452426) (lf 1103478675795738646) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 16175194319) (lf 828747003226963980) (lf 16175194319) (lf 16175194319))) (node (node (lf 12282224791) (lf 123159933149280) (lf 12282224791) (lf 12282224791)) (node (lf 103915996995733) (lf 1026930672914841672) (lf 103915996995733) (lf 103915996995733)) (node (lf 132505178595529) (lf 1103500667102363686) (lf 132505178595529) (lf 132505178595529)) (node (lf 140204243271902) (lf 8191246163922941165590) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1302559) (lf 1144039660147474460) (lf 1302559) (lf 1302559)) (node (lf 140200686117047) (lf 1144040763417215060) (lf 140200686117047) (lf 140200686117047)) (node (lf 15101272265) (lf 1103500669249847366) (lf 15101272265) (lf 15101272265)) (node (lf 3211569) (lf 891813893100847152) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1646729) (lf 810733703893778460) (lf 1646729) (lf 1646729)) (node (lf 56628540203047) (lf 8486511179185817124916) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217821735768159698950) (lf 1103496267042521096) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1099004218327990436) (lf 7231916385199915925512) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 14026940557) (lf 15435874315) (lf 14026940557) (lf 14026940557)) (node (lf 4228243495) (lf 126458870415456) (lf 4228243495) (lf 4228243495)) (node (lf 1495239061920055308) (lf 12349292570) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 7584211025) (lf 828759097855049740) (lf 7584211025) (lf 7584211025))) (node (node (lf 14563844233) (lf 1080990363735162982) (lf 14563844233) (lf 14563844233)) (node (lf 105015777091751) (lf 1144046260170129480) (lf 105015777091751) (lf 105015777091751)) (node (lf 8855446076609906933904) (lf 1103503965905731626) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3547567) (lf 828755800259641370) (lf 3547567) (lf 3547567))) (node (node (lf 14966579355) (lf 17047060524) (lf 14966579355) (lf 14966579355)) (node (lf 106115691421881) (lf 1080990361923141718) (lf 106115691421881) (lf 106115691421881)) (node (lf 15101305051) (lf 5682227753418909384712) (lf 15101305051) (lf 15101305051)) (node (lf 3408193) (lf 1071971072872398928) (lf 3408193) (lf 3408193)))))))
set_option maxRecDepth 524288 in
private def p32065 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dbe3b7800e8edb1db400747698ed2003a035c0ed00b201aa849c05d2125429608a805b2149065e0f08196a0db023c8365067811e419a262c067098913be04884ee816b022c05a40b1811602c233ec72d0cf90db6398836c86df1cc41b7429780ca0a5a161c08f0585409e04790268b531cbc2d4448b80ce122a0b1c06302c502be04580ae815b022c05640b3811602ca340c72d0d0119fe396867e8b5f1cbc2d745ab8e5e16aa2d3c72f0b4d16b639785ac86d71cc41b543718e620dc21b4c73106d11d2e395874a834f02340d341a5811a06920d5c08d03551236033848c891f019c24751298e6a1d1a82bc42b20ad406e032901aa1bf0c5c863406ba1be01aa0cbc085022606c40cb50bd8cde00b20eac0ef2179074e0ea875303a50c7e17a80f307ee0c7a3dbc08703d61edc0cb504d8c9e4132893c05900d5449632a857e8923019c24847b78f6e0aea3ecc6dd0ec91ede3ec87b6a2471d4c20851218e3e1d8a3d8c86f0f611f4e04180e9059a00e404b4773801e1dcc3e9511f8222055288ec02908d9446e08c802ca23307d40705117805611b23ccc15d02510a0e02e828281871e6406150d980ba436288ac5df0cbd444e085853301c14446085910f8a6a0382886c32b01c1442e19680e0a2130fdc108510790161e02882c3ab0725440e21084dea1270be48495101901a206e438881aa1ff023c18280e086770cec07050ad818642b40ab50fd80ca0c1c07050fb8a6a18ca000c375000143e6017809aa1ef1e143eb482787160ad23c9c8270aa101be061879310de1e0403750f58f26030a84ad095050543be02c90eea1e71e143f050f181da01ce02c8072a1df00cc03550ed81da0bcc00050eb80b2423a850c3f706451eb631c855480030164000883f0fa60a0400480032141000602c87890f5a000286cc11503d2021c1ba819721b243a63d487b4a1cf08041c950e581be15fa40ac7fb10291e563ca80c2a1c70c2c38550e1a19e0ff286fd0c10421437602c80e5012e01b486dc7850f21436608a8154a1af07f486ac30907dd0ae604382b8a1a716fc0c647d990b21f6285dc08b01fa0b8485d50d1846a197a867c86710011dae3b5882a8ee720fc3b9477d8efa20ca866c5810c7d219e43488668f371e6c061482d90e620b2865c5690e1d43260fe83f2a11b03ec84647a18f4221c43c150c78a6e0382862c3190569430e2a1862e8eef03e43bb47d590de1f523e7c8610f9d43063e2878590c21e1285ec05d217942fe06e83f2a17b00c4035478f90e21e3a848d091064142ee02580aca17308bc20c50b580ba42d23e5c1e10366030c04c879310de1e323cec0e9059a0c823bbc08b008202b23bac98f132e096c4ec476b81861ddc3ce40058f961f4c3b587750f02204c00247978f2e030a002c00500dd203e430880ea16f1f4c41f8812a16b0904141447f884216dc23f400180d600040aa50b3812e0c7c3efc78f10e21f7a858c091215f14c407050aba156030a3d4c8610f5142b63d488610f2d42ae3cc905d02a91f963ba87e4800b001423e508d8116073484647a590de1e92854c05b006603b4847c06b0186423c3c050a790b21eda84ed09d0f9542960f48154a14721bc3e547b390e21eca405c86f1015207620383ee8fa31edc42c881c835302340d447ab8f5621643e850a182aa01ac84fc7a5213b21bc3c0509b90e21e8284cc7750fa5425e07a8210a12b1f4c06187750f35424e1208280a123030c3ee908f90de1e4a846c04901592176064877b81960fca1f6c77b10b906b604681ac87d70fb406d83ea9ec31b8c3b047f78e5e114430685a68eff1dfc3fb424d849a093c39440a1879218440504f499ec21a1c7a4508b8e661d2639583bf0e911df63be886aa11301ec0c95087825606323f4c8730fd1420e3989082a10b0c641fc5083868e0daa840c0df0c6141fe395874890eb416401647fd8ffa1fce43a87f28fd720b443988428ef31fac1fd8779100141f603f84d6a0f7180c3aa50798e560efc3a550778ada1c3a417c869105d41d63998760a0e7042420c47478e561d1a41bc875106d41c63dd906f90d21faa115c343065e0382050c22b01420762815c717205541b618782c2908b18f42c0c86710d221122bbc577019a160233dc72d0cf541ae2e18592a0d300540148466a0cf091416c82c2a06f10ac81b50658e620ec41e28368974f2e9c5d7d0650d4e1acc5d7506597661aa45d64ba797522e9c3568ba4a0c72b4456b86b315a941868308eb9093e3aba830c4b509463ab23fcc86f0ff1417e1e387548913019c244505d90b21eaa82dc0d301b200b282cc24704921ca282bc0670a72122282ac7330c51414e3858713061641462a180e0a09f182428a504d8a6a412e0fc862aa09314742a9483d90de20f2823c6090a31411606380d504711d36395874ca0871cac399874aa08314d42bf503f81b608e281ec40d2077041c1a2503986161bea81bc0910a7213ba329c6530ea940d63248754a0671cc413786808c5b024421290328c5318b406e8628a067140429884ee898b14cc2628488a0631844817c3cf0ea940b638c902b879240a63088754a04f092c16150258c121d52811c7270e3e0eac1498396a04315742b880e0a03f407c5e685c517e1407e2e485cf177d40762c285870059406e125830d052d152e2a5854f1741) (ReplayFast.packedGroup 6 0x49de0fc80e0a4eb15042475273860a0b4c938c2450585103e7d590071fca103c0fb9268881f103c2028fe296ef1adc3598b7696e31ab435886a916e124ce80d82b0923749c448d843f126549c6220843b12493b1627a84f31d8949be017926d89ea0262935c697052d45de0f49176a4d30c241f45267a1da1e4204bd0db012d45d6072802f22e2193c2bc81af22e94996047830f01c11e86258859100da1e8409850ad80b642b2874c1e921d1498e029802c857319ac39e8728847f0bc411f82c705714986296868508f90c8e3818322a4bf07ec08f8162a44b14e4912525d868e0f341b5525b83fa0c3c1f45259a3d218f292bc0fd016149568378800a4a7184405581dca4a3196432d85df0af5493e927841888df08d4303846ea49f45b432f524d89da17f2925c5c10b2949261988418a48f0ee41b55245877e1d32921c14106d549061338368a47f05241d9836aa47b181c3aa523b8c0e169a91cc73720fd48de08c81a4a46b114c33d5233886e164a918c7230cf548be2c187f6a45b160c2d3522b8622419a914c5430df5489e07f857ca44b10ac245446f8cbe196420c916d08251196232801908dd488e07f80b0a4430134284921f884a119a90ec7470e3a19f290dc83524331fc41aa52178c02160c2d444fd886e13f290ac44109f9484e2c185aca4230ecc1b8520f88ba16b2906c26f06d9482e19f870ca413115c2d7520780fe0652902c56f0cbd480e1e28754a4030d1c1b651ff8b8a47f68f98594a3f7198c36551f9845e104a8e8c60323a1160632285810e8547de333802ca3eb01fc26c51f3906647c64358742a3df0cfc20c51ed90ca1d0a8f5c72d0ea947a6421882d0b29479e3338665005947962e48742a3c7173c2ca8593025610dc0ee851923c308242a28644a3bf160c2fa433b8e3e17d2194c3290675477637586e901c2087c8edc5750cb5476637580e0a19f1b743af422d8e86433c1fd421f845a087c07051d78b7e1d0a8eac1430b51474e09681baa3a3139c2fa51cf8e2e1b2a8e6c6630cf9472e36e870aa3930cc420841b9810a020c10681b8a38f14d42ba80e0800f0174409880f21321e5c0038282a38b022c07d80e08143184405083c901c2022c0ec51c38c0617ea8e0c423098212228dfc04d015d45c60849170a37b108425391b2a21f07e4084910ea37706dc04b51b9806a03bc259806ca36f19a436551b58c1607728d9c47d2363441c03651af808202ba8d6c1fb023e06928d5c5df0cb9457604b915d042546a609281a4a34f0fdc0f2806aa34b0eac0b151a383da0dd40aa41bf823207cc0df81a4a34306940d481270be9467e3c0806c8ee71dcc141519d806601b28a8d1510df542f633890bca33714d4318468d8d1a1a4c39447d784820be415d87d70f9e0dd4849519986120d128cbc73b0ebd4656217842d0e51464e1e68368a3230dd408890930f560552206c40d0ea9073e0e881cf0ea9463e261848ea31b1ba43af518b847a43bc84e8280a3131c7483f5187868e0da28c2c06304020382895c2f92255460e2048754a30300bc25684f900da436c04c517f905615528bec6f30ebd45ee331867aa2f31b743675177822a066288cc063223145d62788098a28b03948a242fd85fa1e5a8b9c0df0af145c63278238a2df08141f441eb85f61ec43ea81eb00120aea0f5c1eb033145b61848205222145ae1029050a2d31bec8b3c6690da1459620e847aa2c71b7c0705161822e058a86fc20100c6437a8afc213013245763c787c2a2b742a423551498a8645228acc53f0921414618b9050a2af14fc24751558cc61b428a9c7a30f21454633486a0a29f4304109514d8846452e29f8488a2931d7489c51478a6644fa8a2c02f224d450e2998488a2830d543f487ff07f144fe2118488a27b108c233513b805611a23c9c8190f2544e618b86faa1d3055c8748198a26f0814315511fa23e0fa289ac6d10cc619c413c513388461242895c241225543de87b82b8a263429c0cc512fa0b209e2896c5410846122a895c7d50575447e18b875ea22714cc24851038ade1c4a87cc04b01f60b940e780aca1eb1d7418b83f0a057114c815867aa1db1e1489350dd81fe143405850b7884611aa859c609047142a621484270e5142860748039059a21ca1ccc1090af10e461c887210731425614390b708f921ce04190b290e3017484a47cb81ce1f2a002c05f000921be0f190a88f6f0bec3db47ad8a421eb2434c2f521412186044910288ff149c23f485f8106437242dc1e3223d2166033911290ab078c8764853810643e2038c05900e101b602c806c85030174140409b8106026a0ccc085033111f602f847c812f020c04b447b80be11ea0cdc08503350a1602e8284850f0174143415780b6055a0acc05b02b1055602d815489bb022426e409981060262424c54d09f50aee04382ba89bf022426f483990d220e23fac8690fe9208643988208fb721cc3ed47b990e61ee23b7c8610edd1e8e43087a2903321bc87a476990de1da2403c86f1031201640388048fe3201c3f847bf900e1efa423c849108d20ee424883a9067212441947bd90921ef2412c85f1049205e42f8816909b217c42647fb8ff62152420c7fb108120ae3fd882a907f20fc42d4809907e214a3e3c8590f8d1db6438876c8f9321c4404477190e21f22007c771001d)) (q (ReplayFast.packedGroup 6 0x36406a8fc510fa253c318862b0bca11dc2c1860112d216b42948dfd8f92389a294c06300c238640f180651c3a036406380570afe15e437e86e30a0214347168e251bfa0c040738528922f124c06c80d5018e018431a934b122e3f149ae934d1c4e38ac714857f0af21794315860d0b0616b422e806100ca38740338e2326ca4dd6344937113014d369ae8635122e019c030934d1d1a0604757535d8c6a4d729a6cfc5269a4dd29bbc4991d494dd69ba89172696124c7e280d9018e019403081811d723af4739857f0af212643448ea726ca260492c937108ba25129bac49300c2245c7498fc509324d4474553738cc219f23e5c0390f954dc635886b712dd4dbe3089366a6db0184158536b912a083448c535983023a42437c08910dd331e17f8000922f331c9ac934b122e124c25d84a703024da606c80d5018e019c80a90110d4615fa48bccc726b24d2c03384a70976245c0c081791f55245e0c080ed096612ec2498fc501b2031c033900b202215e4278850d1e1a00bc89387830f1e026442981af041a006c008891726cf0edc0a94917858a019c008801d08ba052413c8fb926761ac41de8916998f129c663536581b203543514cc780ce331a351d3290c611a7e351871d0d3d4d8e017908ea6b3019c9ac9361894e3c929acd35902f64d7e033935aa6bb3f149a6535b89764d6a9acc06300c24d640c9535b894e3fd29acc4931f8a019c9abc5e50b464d5625984a71fd54d4e06a9308a6a3168c2f252678262163c2f25153805e499c04c4f6b836e454a772cee51ed606d47784ee5836e06c4772534b89724d2a907c60d241d4d3e27386caa69b174c2e38958a697127c63dc06100ce31ea28cc0ab0a314d262c1862aa68f124c9a2cfc50bc94ca639c9328a203440426e5343892617929a0c42109b91b6634586d8a67f035400d81aca67b07240d2533b9152231c12d8976a673219499bc7e906a94cd61ba90aaa47348e470081b51c7148e60db81b11bfd454e04c9153026121ee43d90aca367019c030849f1d191f260338061093e388a006c3ad2471000e00680032365110e22187c90f054cce1e3833908310ea639b83a920fd4cc61e1874c9247248c2e085cd123d248e49185c3129d4cbe03380611d7e1a2c75750f3a1e60c8280cc0d901aa40627e2c3c31f8938de033806300c23af471b85b51d613f16997933100c6019c03290011fee3d4c7e285b50e961cd43448954a663036406a874b20331ccc3184fd381b2031c83d85789f9b40647e686851fa54066344868720314cbe1e193252592035406c86310bc64cb4496898308ee2572996c0671fed494e1e79252a6570c64158532980ce019437186a2a64f18143aa53258e664c8e1e1907ea6431984350531f8e6641fa364c6c70d921a6a003c2f3000d00160028282a63b08f41808282a637150424553198cd21b4a98bc6ef0cd21a6a98ac50926271094277483f822606d40cc481f8e761d822f7c5ef03591b5e26e86d7107e207a988c4330e514c3e028846908da168c26b530d8246058a985c463009e19fa984c1c7246d4c1e11b856b0cb54c161e781d9236a4c0e08c81aca603087c97a52ff80c6018411a818c8e8f1ccc3a352fd8dc64bee39c875ea227135488984d8a5f3165c97bc8350fe20d6297ac60b0cb549761d0925ca5e71cec1ef8762a5e3160c32786550bee06fc90b52ef83ee4992915c66322aa48ac36552ed89ce145a975c6610cf5487e33e867b00a6487a974c663057a1b32973c3cf01560baa224c44908b600b2972c3b700fe064288ec01522394b8e2ec9216a433013405a51678122023c8b34f139e26227a427d219109d4b863f48358a5bf227c045808f0662099c17452d584ce0dc2481c5dd0e9523ee045808d044e074a44fd2d51212227c48186b311f64b76048808f22a94b6e39c86ed0ec14b6622b84d4921f3c6c487489f867e0ef444f808b011e32746c382c91add4b5e03f82b6a5ab0ef4969d07f25a30244047871d0da13d8639c8f60a59f0f141b452cd859a3bea965c091011a18142fc52c98e6a41fa963c0d3019e0244046871f0e6618c42fe52b18c124ac2962c235031d4b0e11a8418a573024404791550116009400992b8a583184428a52bf8882164a95ec33f0e254aee31587649e231b6c3864ec19e323c440d98ec0a55f17fc95752b98a2e14542b1846aa56f04b495ac35725671fc4956c86d0e853b862ea85a69db70f24045808d255914a6294879b8db220fc3cd4ecf9d9e3b6c1ba8ee0a563024404585690a294abe048808d0c3a17e2956c60b045e0762954c091011a180495452ab86ae1fc441a52a98b0617ea776c3cb1dd93c4e1e3808b011e3c4a953c54509ad46f63a9912302de10527b3c52523793c6e048808f22f13c4e19882ea9ddb099c1764ec39e263b0c78d81b51dd93c4e7898f66a54b0de43a1877f10d94a8e1538418a4071cc490152a18afe145294fc021019e058a94ec3c724914a6e3a98418a5331b743874f139e2606dc7704ec3836206cc7614ef5836a3bd294bc04d01614a5612882530e514a4e91183cf015d4a4631880c90af94a3e085857ca51b017411e8768a51702242938818a5130bfc0f88796a50f03a40798e00a50b18dc31d8ebaa50705141b8528181fa0b5c058527f83fa069293ec10724f707dc0705279820e) (ReplayFast.packedGroup 6 0x222c48891e912470834322487d8926248c72b893890df019c0308eaf1f563c347cd82d981da37f216ac00704b2184c2498067003e006c00882d910fa21bc0bc896705aa399480884ad201616949b784669ccb124c0338063124612c425b90091eb616942d9893890df05e432e400784ba001c253886e9c5b12ec7ae496989763f92437c00704b221bc4b48e2d0c2612ec0338e651e6938b625384bb09260364063857900ce019403180571fca3d747e5877101de07bc17985010a1a403c786928b005e1e048934969a6be001e033806112d238b443782591e76001c0bc84a300ce018c0308ebe800f124c06c80c70af2019c032806300c2015c7438eaf1c6a39cc29581ef09321a2475385010a1a3adc709847f01d2001a79dc2590c2638b4732c1790cb138b603380611cc921be033806110de38b4732ce23094638a2716c86f094e019c25d8f3490fb019c43e8e2d1e6a12dc7994e2d894a128479d487d80ce018443e8e2290df096412e80671c5a4d6c309849301b2031c15281790cb215fc2bc8709094e019c03280630ee2140425d8fb91f563d747e59017201e14bc180886e9c5b184c24980d9018e019c03180611c5a05e432c857f0e1239947578ebf9c6239442d98637129d399603280670d3e018c03084a31c6a39cc99785b712a938b6033806112d33a342518e9285b3019c16c8969094a12847fe49699fea12dc7f9496780ce018425390609263436c8774771896612ec8054649894e377c2588dca85ab184c033806300c2394475792851c6216cc4a7425d84ba129c498425d80ce0184830425984b2129c4b4825900ce1a8c4b3896904b238b406a806700ca018c324864f1cca3fd47ae8fcb1f56377c07681e30eaa09747f282f310aa00041b9900707fe43d4386869f202e1a1c380897c84bb019c20482a51f7200cc03380651f96035c06391270f021e0c851877104ba0d1438490170d0e4c7212ec23d058a0b5412e8fdd0d563a0617c90b49ccb12ec12c4e578b96170c4a44919930e0c7448c4e2d80ce12ec80a493180ce1a8a48bc1ed000109664b4806700c2096483045298c12119a16cc06700c23a34749849d1d2109664b389691c5a018c030864f0326259c29489691c5a192448b806700c20b6412c84a318f2454c706806100ce31e481a864f1ca2035400d89311c7e071c0d2493181ce018403380631c62078c0d982130f86229e3d9917686cb01949b6425980ce0184757932b00c21924063849301b215ec64091531c26007c00884690c924d241b2864f00c2395c07380631c6a078c06a8259058a4c2472281b322ba00e41358e6484b301940308e7300ce3abc344864f1cae039c04180631c6a078c4988e810e121a7c75f82a5114e230c180852d1cca0964438493180ca018473980671d5e039c04180631c6a078c06b801d05e624c416482c31cf924c637e8057126242429a4c06119021d528a9c0c700224a4c3aa42d992d2019c03082d922a64d1e757932b89323a9a8a9c2d900ce018486cc4a3095e3a823e5cc81094631e216cc9670a5225a4716864f0926035400d8011003a1434758903506ca0ef43e5915302a6117413c82d9261243628a9c0d7003a0f3c0e382c321b3018406b80d500ca018c1d583e922a6128c71a8e731cae384c7228e7d21b23a7a3e5c52912ce25a471684f10a0214342498eb1077a40d42b4864f01ae03540638f3726123a041a282d501ae0354032806100ae0eac1f49153094639cc72b8eb71c26399472287cb1d3d454e033806500c601847188e6d1ca2383471f8e771d3643660d990d88f970bfc3e54e8180ce01847404f3780ca018499547cb811214943e54e819d02128c74348a392ae244418e88a29d63007c008872f0e5a11aa716c06700c23af42518eb09c57007c008850b0b4a119a4b4c9670a5201844b48e2b0c96060474a4e2b8a5225a47168e2a926311d4451491b923624c421e89429c5b018424f93589c5725a4715852892d3259c294806712d2192c0c084b91c37129c7f9496980ce129c0c08ff692cf14a44b389691c363f140308e2d030238de24c8e8a9c5b124c9a84e1b9f8a124c033818126ad25a64b384a7122e3f144b689690926036406a80c700ce01844a78e370c624ca42bf906092cf245c7e2896d00ce01844b38e1b128217449a38eaf0966402a70dce2d0a52386c4b3806703024d52716c5291c3638ae033806103023a3270dc06700c238ac70d8eae9c57259c24980d901aa031c0338e1b202a402c25690110af218349a485a692cf245c7e2896d0a5238b479b89670a8a3f144b6806700c225042e893431c553cde48b8fc512da124c79b89410ba217942498fc512da4da44b4c6b112d13cde48b85291f8a25b4716896788ba1adc4b34e1b922e3f1470d896c9c5b124c06c80c700ce018400f80110af2119c2d18e2d096a1a8c7564e2d892603640638579003e004423385a300ce0184715ceaf0d4712e425d90108a53019c03085291c461a8c25c8f328d4714a448b86a29c37172c4a746a380c2019c7118f370926036406a80c709763cd43258fc512da15fc35886a312d114a625385289bfb06cc8a9487d9c521274713452980c238ac0318e191c3e245c2948e1b030e38a424e85b51c4e193c4a7452980c238ac0318209031a14a43258dfc8a53018471589170926))) (q (q (ReplayFast.packedGroup 6 0x160c8e1891b1fa51dbe01b80830222078c4a680e70f221e343d4876f103209f40aa41d583aa001c095806300c225a263dc0070256124c06c80c700c601842bc81d512d319540c8452981b2031c008850d0af24a4c29487548ca7129c0004511803e00442888e2688ff14949a041d5800e04ac0318061031507460f785b702ad00060338c7b03a24d540ea8c7b000e019c0e880010062124c06c80d5018e006c25c8ff30caa15e4278850d1e06039489387830f1e02640d781b5034a3e3a0eacc7b00ce4d6c0e8c00118f6019c0e88e6512d239942498e351d6200040038c7b03aa019c24980d9018e004423f86a30af24a4c32941d59c5a04ac24980670d463adc75f84bb01de036406a80c700ce019402b8fcb1c42403c17981d5080a1e043c1878f22ea3a1c80a4ebf803e0044280862d242e119a75bc4bb1e193a1e0f7928a9c5b019c0318e2c9ccb061c0004e5783de055248bc2f301de245a71ac00118f6019c0c387709c570c741fe4e2181de019c03280631eba3f2c80382f3122d0b6625982d8881f0a9433e41d183a20c641048187075612ec033806500c63d74786840f1f96039412e41d180ce07440c3847e8f5f03540638611216511fe351850d0ee10b962598dca83a3124c0638067002202bc05881d1079e1d54397872d1d6221046e5425d83da331a000c00100ce3482000ce2b00020b9463d800700ce3fcc03180671eb6078c08880ed0062124c12e912708fe1e0c31a909b0262163c3d7400185ca31ec00380ed018e019c0328063002206bc0db81b11c563f247ad8f0b1f32078c05682c5000242ec16b8fb71fb643bc11e82f921ed000600d806300ce3d6c0328fc91c42000493f90049c5712e463d4e29803e00443018e278b42119a712c6030a293886033801b05e60bfc93f8fe2907716e441d91f09c3b1ec48bb4dfd81ae03541f44dcd83c603b423f4ca381aa006c99e42e585ca078c031806703ce3d7c63d800700c204ac651864b0319328e031806701da00c424980d9018e15e427884b31eae449c28687831daa1e3c4a642e59b9a124c06c80c705ca15e42788c7b000e03b40188067224e1e0c3c7894d1945373606c80c709260b942bc8c7b00ce14342598dcc85cb31ec00380ed006237f41724e198ca21d526fed0ed0f890b9631a8c7b000e03b406a80670036084c0d782e5034a3b92172c1b1035e019c06a80c70036004405786090a1a14141728dfd034e38646e587549c33031c00880af0a0a182403384b11c321c646ef864b0be938660638011204a02ba6fec0671a0a1d52172c0c7035e004405681b101da00c406a806700ca018c02b801b05ba0b940d28f971ee63e0c7ca8f791e82107c877811112c21e0a4a6c1b71299258604382410ed9257e01b894d81ce026249ec94d0b7e485c49c47a382621e8c3da491b81aa006c0e181a48a53007c00886070a5124460db915e917b039c7b547c98c1a117491885ac85ab019c030825990fa3a842558eac800f0b5412c806700c2001c71b8e8c800f0b54003806700c21f240c08e228f93001c12c82d50f9121f624f93769083124c48d47c980c212640c08e208ed7006c00885d902a511fe8a7912685ab12cc16a409b859a026a16cc4b920110b560338259094e3fac00381811e55096600382d904b2129c0308493003e004423385a301b2031c3e48e270bb215e212cc2d5000e06043b5825905b2129c03084f10a56019403180571c4e386470e85011c4a108423f476b893e0b622a9c76b0aa50b66033806105b2210479984b91c45210616a8181000d0b6616a800704b2124c42081810ca2019c32a801f00223c7416c886f8bb2119a16cc06100ce388c0318f0f01da07bc31a861301aa13c4280850d1d8e00bc16c8f15234206bc8af4841800e124c12c861305aa036406385790a021ebc285859d0bea177422e89610d6e258a3d7c3c30bc90b562498eb1086e001c2df825900ce007c00882d50f5e2104233846b0a0221bc792887d26a61d5243ec0610c2601942fc893d0566095c137859b25ee22f2437c7af0926210412c84a700c2007c00884670a023a3c278842100c2018c71780651cd214ac02b847f8d12440423f481b90361372420c061000e019c2d193611c3d1ebe030886f0f5e129c74847af90de12848d946178f5e210430b486f80c2019c74684b91fe50b56249800704b2019c00f80110b42119c304850b0c0621bc16a8f251fe605ec4af86391f3d21be030801f0022168423386030a1618247488e1f02f6257c31c8e4a85ab124c00f8011000e168423386030a16096403184a11e9e16dc4a6400789260364063801f0022001c16a886f10fa244428584670c0e15e2488c06700c2244474684b11fd5244625284971d1521f643782d5000e124c03380611e523a4c7fa8e2b09363fba437c0070926007c00d801110de1824305860708ce21f49b389108efb1df42c9487d8036004443e81530776395c49c85d112b121f6033806110fa388c2588f2a90fb129424b8e2090df0b54003849301b2031c03180610af2142c306861110de244443e818d07824112488c06700c238a479a849b1e6121be003849305aa036406385790e9e1d4c7e9933f0a1e1844306850b09e2151412c806300c2006c008817902a60eec1d9887d10de24442db8e3509363d62488c94f1272) (ReplayFast.packedGroup 6 0x1bf413e86d71c924a1c23a81ef03d207b472c8e391c9a18c4288875d10ae1b6472d46d780ce0194384869f26e909f617983011c921c2472d4219830e0444249806500c2015c00f80110432020c01b86d71d6a39c472a85250842078c0db80e708e613c4233858f0bb2177409887c50f3e1e943b4827d10b51b5e10c84931d62061c0308057107e13c422e86d711021c243b6847318cd1db603280670d3e018473a868511f91b5e01b806500c21b5c723878d1cdd1b5e049849300c2015c2398e491ca64a1c179852508ea07bc72c864b2689144600d878f013206bc93f447580ae11cc01b809301060444030801b215611d41ba878f1c9a02640d7927f247111ce01b80830222078c0738473129908660c38111092601940308057043214a441f8e0f1c02380c27883838112149421081e30706381c079840b85e624f21c1c4210a4a124c41f84f100c201942948e031d62220437e87090d121b5c70b42198926061c0308e551c2208647428511030e018472a81e300ca39c475880d701aa00743aa918305c60eac16183e91cf6464474e42198926078c0308eb50a4a02240328e710222015c07982f31c261f0485585b706e60dd475d8e9d070618d410c83f51bf90e0e2888eb101b203543158fc50bca16742fd8ca30ea90df605d8653001e07540c3800702220004095849301b2031c0328061003e00441be838308ce13bc2c785a1269639c472a81e30eda3a1420582f301e6384405880af079e075c2f88ebb0a5616dc43d476d8706004424980bb003e11a4331840f03a9194636d869e881700dc0888e5503c606dc098879f0f4a1ec40e881991d7617c472143838926003c05d837d0ca607540c3800702220004032806100ae13c4284840b07064d2c7388e5503c606dc073895f08e71e443c787a908ea055c06084730edd0e0e329800100c20e0a205c06101060e0e24f8e1086fb140441f40bb8ca6003c0ea8187000e0444000849301b2031c032806100ae259c70487950ca221bc0f180bb0af213c428284991cd639fc70582f301e606dc4af878f08e902ee0c3879510de102c08886350c9617641c1841d007a02ec420837d0be71cb470c40bb83c6018427885050be602ec29589111c2917ce032806100ae17cc733876f1c0d17ce0f1811100ca018407989111c0637fc70a437d818e0044949837c8707078c03280611cd639fc75482f301e616dc29590ac86fb036400f84ef07fe1d4442088790cc637f42f9838306fa1ca2205c4990222124c06c80c700ca018402b8e6b1c9e39fc74c82f303c603cc1fb87c10432084431a81b7081615e2328c001001e194c704879512ce07540c380070222019403080570ca21db429284991cd6393c73f8e9905e6078c07993348edb018443b46518002003c3298e090f2a259c0ea8187000e0444032806100ae00743288e531cde3a8c74181e3083a00f407982f308ea1e3c3b68961047a39e4730906d058a0b6c8dd8e0e8ca3075470286509c27078c07990ac9c0b0ffc1d58dfc90f304ac030923903a6222421d88868ca300040ea800f0ca638243ca8967030e001c24980d9018e018443c86510af2145c30886030c1a4cfc91c8e051f8a16dc4454e05a686003a328c6510bb21d54030872d18ee145c42048798a4a0444032806110f2192c70c8c8518ca31ac6378dff83de16dc07982f3215921e624980d9018e15e42878878927b206c23a487980c224f43aa47a78e5e1cac2f247958f4e022403087950a0a21de24c8ea28f2b1e5424980d9018e01842bc88770bb2386443c843b18ed1e9e04180610932382a3cac0850106021c06b80d500c2006c00e87951bfe381416183cf03491e560428089018e01840088ca32526141472044758f4e11d43ca4e098ca60b5263dc061003606bc0d8927f1c851f1608888190f3e499a3e0c7c50f821ea440c847588ea055a4b3c653001e0754000800705aa018449e88810e120194033869f07860cd415283b70d02018424c937126763972440c493030e0364063857f0ca21784440493d893231da469c0d7018e0ef41a2488181ae035406380610036460c3aa8345079e0b8c0d29239112a1ae4449486f80c21264727483f81b2031c00f801110de15e236bc3010dad14a675885288f1b2534292842109bb1e3440384dc8f5f22ec23b88c28c9f06dc0d88ee8801f00042538007001e00042da81d502560f0c4ac85d11279185e1e1895888171414705400f800e04ac0318061031a00044b380611902019473981d50002001c24980d9018e185c2bc800f080a102c74f875506ea0e9c1d982270c1a234c440812d1155003e030800101aa031c00386170472124c06c85790f5e193c7098083006e32040328e730222035c02b801d0eaa070c1e78e45058607a441f8e7d0f6a429c12087a9001e11cc0ab496987fa191442388028c9f018464084930a524caa30bc11100c218d43278ebd03de14ac2db861703a1246e38f872707350756030865303aa46cc74841d580c2194c0008e37000e018403186531c5e01947348c710002124c02b85291c1231ec27885010a163a3c29284210ede392c40d87a703aa07a471e891b0ea90756329806100ae001c0328e6900c638bc2498c710a52382463d84f100021404747852508421dbc72581d50222055c2da85b71d263a547e2904d0bca)) (q (ReplayFast.packedGroup 6 0x75c0ed80fb01612a0e00b802b08cd298602382b0949f09c43404a4d949a295454185cd14d129365278e110ba62932527ca4f0ba229825aec08b0122031406992a096a32d4471a8b4f24f92d465a88b5d16d52d465dc8bcf0b962d425b5cb6b0b862fca93ecbc10b8e2d62525c54d0a9e292a935c53b0a7a3f8a933c53b0c6149760308067018e036492ac57d09a5490e2a1904aa47f023404581daa473037c31551f7853641fa8f8c5c90ba62d9a8f4c60f0286176c2d74fe58e7a3f928f1c6a10d3a46ee2a084888ef31de41aa51b3825a0d5a649c095192546be09585bf2569465e106863ea323177492251838256177490b518188ba19ea8bac32d055945c60a185aca2bf1cf43368728a2bb199c33d5153896a12bc2519008a19b43343a1514f8c02160c2d39217084a0144234511b8cce098c33e510ba0ae1a7a880c5db0b5143de0959216a1eb18042c1805321df013c2d650e9877e0cfc15750e380a611aa870c5c517e942d6281870aa16716fc26b50ad8e2a1c5c34d50ab8e421c9434d50a78bc61d32848c5e3248942162e78a7ea0e31a0433e846123ed419e1e990849dcb3b945e55061867e1042828c20d07f941368718712a06b1cf41cb502f84ae19f25aec5c50ba22d72813c25b202f4ce43a1501586820382807c3412215401e2b2870a9fcb0a4c8824fe38e661d7a427c25b109e19da7eec04b01693f2e12d83549f7310c49884faba6e61a7c14c87109f3715bc3854f5786323d5a7cac53d01c13de602580ae937f17244df4f738b9e47f27b8c5310cad3dae12b83549ebf0adc3b482ee9ebb08347744e7f8a6239fa3bec77d0e853d662208f3a9eaf15143894f4180fe0ac279dc12d1d3f0d5c74f87ee9dc33b846104f358b8a271a798c091203a169c2d48425027600b2795c6b30d6e294a1acd2b306b126d635986b713693c7604885a70b52109488d4f15878e39ea787c00112593c365bf8c3b0d5630d2781c1fd07dd3bd62e285cf17d9159e2b380e09dd343843a14ee58b922eea770c5c117f53b1e19a82ee9d7f08740704ebd85261a7a75dc61110ca21ac416884723c53a8e194870e886710cc7514e6f84a639ba75bc5c50ba22d8a75ac45325d53ac612b84370cfd3aa63bc83569d47109433d41bd841a06f274fc8330b313a6697b8594969f17242e98b4e9d2b4b844324e87825a3a161ab925507f91e4e07b87929d071c543aa4e7f8a7a1c3a73ec5cf0b35215e42b81929cf71cac3aa40bb8b8204b410680bb249539e6229867e9ce715a43894e6f848a19f2735d2ab2495399e2e292b69ccb173c95b4e63841a08b2730c56508a6134a72ec9e7025a2f8272dc1f301c1396636a870c9cab0e9c1c84e53800222d2727c26b0d0139362e685cf16e539262e785c112b1391e135867c9c8b04b497c4e4380fe0632720c4c30d3d384e19883c71c2538f639987629c7304640a94e37841a2d0a71ac5cd0b9e17045b24e2d825a4aac2cd4e278b822bc2710c1f30471386619a87129c2f0ccc1774e1598d60dd462f4e13877a1042708c5cd0b9e2952707c60b260921ce07488728173039c05c432381ee0c8a705c05d2511382607682128edb14d4948409b81161db201cc0390135258602e896090fb129c43e4771894e1dc2703c60325d9381630392f096ef1aa45bb4e03861249f2700c11521d103ae07591808f5b03d43d6486981e621a242fc02f10bd37fe3038ee08a2307fc2884dfd879a490a4a6c0371299146630885189947182495c49038782240a63dc3c5247d319e18a926a98c3081487a4c2f81fe4a4a5bcc1f922e1216e02d885a90a70394429412783fe049a5b8c30f20cd2dbe0a0925c92cf0c34813495f809609e24a7c68b000525062a1893d86220382488d07106ad22f62a6863c905f096c1684823904620bc2c94881845e4bd243dc2350cb121e639a874890ef0f7c40f48718e4a1a82437c727072d215e8b08194908303fc0594005858e0c7a001c003000920fe2a182050eba18ba3e6c04f02a51f1619282788f831acc3568b068c9f193c77a8f708f2b181c2d4478d8d6a1abc35c8c2e8ee703f417083448d47418425386a28edf1a9c35a86b316f117be5b98b7116dd025e0178096824f049c2f7476d80c203e482841598f5605623b4c0f9235d1b662c185f68daf07fc91b46538cda00b204bc0e5012e449a294c3ef232e0fa2288c53b0be218ba23ac3bb20fd11ce33784e50d95102e305902e8707090c14b437d844e0f24209427d809a02b210cc2191282172449c42198b9e17144a740078c220772000c001094e0184003806318c1075630685ac817720b44218644817300dc488400f8f9a0a0a003c001000e0754007865301760df424f8493030e04440308057003e004410c846b08d2163c2ec85dd09e209f423983831d6a39540448421081602e40798e85054a398c344803b047a1dca205c1e308421494044811100c2102c74282a51cc61a2401d823d251a21c43cf82ff026231ec74e440b83c61084292808900ae102a1c1c493030e086400f801108d617642ee827d08e611a4278811100c2015c2948e0f07063802239c06500c239c42948e0284fb0044249801f08d213c4235858f02220194030803704fa22f4723427d806e024c0088493003e11a427880d901aa031c030805708e63954729857f0a4a) (q (ReplayFast.packedGroup 6 0x23cc3d788cb05aa17243a188630fe622d46d5873b06f622aa6d5c8370b923f4c2de48b580ce16dc1de8daa8f5f0b5447988bb0b9220ec16a88f31176172446587390f5e22d43a1886b108e2194416806300c23d2445c924b0c7e04ac10489649e9322ec16a88f30b92232c39c88c31e92036406a80650bb63f44315943b24593d267a48fd38e721a244614f498e7622ac39c88c300ce01940318fd30eae1d6c7a4806706ea0ef47f34fd3877a4cb216ac2d5120925961de818a85ab1ccc80c92450bc6259438a871f125a0b54714d43d0bed0b5638a806700c21d4c7148fd305aa21f416c54438afa135aa20c06500c20cfc15a52a780ce0184953543f88ae19eaa1ec0d500361d541e481a4a877115c35488c0a873173c8665437877a064a2cdc12d0b3550d603280630e4a1c741cb519f80664a348cf4ce580c63392a19c06700ca1a7a9c8c5e70d9525b610c89490b8225b2191c2f706454e260559388a6230f349c851ef878a47ba074c60f2621026e102809a807303a401c53d98c0a4f62916c6012459506e39b83af283550c60f193c6a85f12b401a806ca85b011443a4327866e0c9c07052218bfe4882a15c7330ebe0c5c71e542984d64dca920c3cb2481509e39c86f90ec15096148869ca8474cec7b054218cf6446c224541f87961d52a0ec733283717843a5541980a2119aa0bc16306960daaa0ac6230cb5504e08490c6a82308dc966540f8bb21e528ecc6e923b150361859278a59b0f8c1f080e090f7176443d52218c3a196a352c6cd12ce1a92763d2cd24420f3c055826b1d8d502e04580910a2d502604680910bf54d1e3b89346a00340042db8ff4a80f05741cb540585561a8aa01c32d0dce1c42a00c71f0e4204a2910d2cd0cc6460491053e388c2293a910d2cd2236198c33d867d08c24ee4910850109c241347878091279a06740708ebf06824f8a966d38525994ffe39e829323c54fee07c80b0a7b71994227867aa78706140ee539587924e4a966d17b279e113c9fe93db259a1c4c9dd85750ac21c3488d8663273a1b849ca93c2a7b74f3c9fe860f259a446c9fd870d0e264e7c331939d185e4f6c084867b0c5a3cc49e685a30342074a9fec463149d4fee9e7860f23d54fe61c882990cfa4fde392871d07294fd61458254a59b0cb41a093cf0cc619ec33e844f08c64a5c13192cd277213ac9cacf0f2552183c9ca93cd01c2168c9ec81a103f2074a3d9c7b30f054fce0e9925f03154fc634a8728a7df0f2411791b4a7db06040bf82b4a7d74dcc330829327ca09c489e53e9840a0fba9f3c5310af14f9639e86a0a7c701ec08653e18b06161c0d653df8c1e050c91f53dd83ee074a9edc0c701b215e29e4c3470571295e54986b114ad4f1636d86cca59b4ee49e293c3048a4f227eac9672215015609f80549f673f549668fb29fb33f647f082c91e114f3604893cca7b306849c153d78c6217e29eac30506161b329e9d2730d994f3e9e791cca7a30c1416152b981924ae29e7c663243e4ee274ac1fd035929ee3a18e9514f54f36212802ca797109473f84ee969f2d3c56185d115b92d3e2e78b4ea793037c16153c78222055a9e2c6630d9a1b4436f93c3886613ba9e0c43109dd4efe100930ca6b303249ac53bd872605d41cd53bb8ad2488a9dcc66323f61b44122939ca76f067c2fb539f8e264e7c38653b58e7a285439453b3860e1a729d8ca9925f22f929d7c03100d94eb621190dca7574e748fd53a982461ca29d3c0cb01920fba9d2c49f09723a329d1c67d0e4a0da29cec6d10dc20b0a09cc139005943761a4834b005928561a6939c940b013486e45cd940a28542e68a0aa743080c0c9539f8a6e15e29cec34f00594e6e18a8296a73315243225397929617044ae419d833a04cc10e81d2a72b183c80e802d027616a29c9c60b0ea9076e0ee81db043a06b2960c0ab25814e460a08370a71f1c9c1c9538d8c0a067c2fd411b823604743944ebf844a3afa9c5c1d902f6076a9c4c6110a2d4e1e30285f4a70b198c72353818a924e02707c21f01c2027c70753838b1617da529ca5b0a92294a9c0c43b0b9a40329bfc011003e0184033846d09a94cbe399932ea6fb497c0eb537b8d521acc54753798e3e169a9bbc25705594dd61458396a6e3195c32f8621043d154e28e8552a6df108c2464a55952a1ad452a4c398d5630e29b6c56f09ad47be1d891eea6d32a5c9b2d027144d4d869a58368969711045a5535f8bbe48129aeca2504b62a521d1c737074641fa9adc5df09b14d660668632a0f3178483c4b4b887e2d2a9abc60b23ba1d7a9aac56322294d4e2b5855901c119ae21b84d48ca719ac329535180fe0aca8afd15f00594d3622585aca6970984136802ca6931cf4149866b268b120c35053438b922f0a99fc3bd23dd4cf603f84d4a6771b8c97e870d22da1c2a99ac3410ae61c42053c0a7000d4cbe1dc874aa65710dc33b5311828617742d4530982d205bc0eb530588a247a297bc53b0c55159e2ab8566a5e30ee498f52eda32a1242970c5e30e8d499e93385faa57303742bc52b381be0c4495d52ab8e721d82950c0dd0af94a4e0008928a52309bc33f5289877e47ba943c04d03b54a16224867aa4fb0a6c350506b8e4241fa71ac43b20d538463098762971b17145c64bcf877a06525c0c5c917012116422874296d7) (ReplayFast.packedGroup 6 0x4b44e6891f00fe2ef410e893b18061a9c60089511d7e121426b94130d35254638b871505221bc434e493b8e5601fc5de895912b624ec75f832d0e1a1bac603493b8abe1c2c2a084d692430cb414782b4923f1cac4ac872d17f6256c2df874f0e2e1c543978b5116ca08a435586b50cb2197c7b48c01180607fc8e382910dce1a72474c72d12761744474891f12422d7c35986a916c62d84a118b6691d304ac49d85cf0b2216fc3a7872d0ea21cbc4a8807f178606540c683ab24be075c4e38659291e4d541018163002a447405788e913961acc4e44bc38e5a24ec2e7873117861acc77a8a6f045204b44e44bc397e229cc114812d1395254649d85cf0b7e2f0c3a7872d0e5e01fc4a8856f045208cc111935b0cae135ca4590530846004c958846c92a31cb438b871517da254447989c70d5208741128bef2926157ca4a942501c12f0e2e785bf02561d3c90289c700fe2ef67b48195031a0eac92f493b8e5a1cbc5dd893b12721acc3548bbf177a508c5e1549b8e9e500aa4cc05f0e15525e3a787511d7e038407e81dca92b1b9ca095493a09a1c2c3728ebea92303fc07c84d6a91f1d3ca46c571281308cc32f4bb98e9e1c640698a6da81218aa4e3c72f0e62271c536812d1771522e39787311272222c09688baa91316d42d98de2a90f19a436653fb8dba1c2c9fd870ca90b19a437686cca907046c01654818bda18aaa3fc29328fb1bb433487390d3951ee1e383df23911b5e8e186d70be951e6376869aa277005c89d5477809202d2a06c60d08ba169a02fc5432819016e02c805b00be38c2850c3f705ea42824ecc6b313b151d639786010ea94fee7f1916d20e9069e2ff860b034d4f1602093fa9ecb01442d34edf8cd24f123f1cf650fc63b7aa39c119023a17da9c7c60f0b59461e1cf91869f771b6c8db4f698ea21d3c0eb4f65836e3b7a78fcfe70d123eea78bc2ff050d253e38f938e888714b44a7441f806a107c27b84431ddf03940364ee38a66123a67bd2cd0ec5323e30685ae991b195c0848658836b06d467b81b7191906d60da81b1191d23a647481b503623bba474cee3036e3da2458c8e9025a22c2766cecd1e2e06cc78f4edf9dd606c476f47e3836a3d9210bc2170f8e1f8aa38c11502ad51be33193d5222151b61e481d8a52b4a54161546b83fa4682a34c3f500d5519e29d9312a8cb10a42345463a52a41b2a30c10b0af5000e3448002a8bf0bfc40c545d897e451a23ec4210a4a11f2a2dc0c901ba15eaa29c01528a551660ff81a4a8af1f94434545587160e1420b4edd810e021476e42f98cf25112007c2f9001d514e0148468a8a300ac01483512151258629c842b0921003e4b0800ea89f17fc30e85f698472f642ec8c229ee3186c7b885f4a89b0e941c98397056a0f6c19e9184a89703bc879806ca893095c80b5447844e0f2499f540380fe15bc902935b0cae135c11182330a7e0384a019132a88b014c13c543d877209bc8c4d1890cf94dae1db936aa87717143be5433a1ba00b409a836aa79309bc9b9439d87421cec1a383c5073a0f7c1ca816508254d6e2b7935aa72f05242ed85aaa6d709bc88d90330cfa0db42148051026a00b27abc835105a201442183fd1eae1912996c53b09dd4a9e39893c8a44f19ec9ce8501279d4756334869ca20315fc27085169cff39fc36f86caa15f1b7c36650878442419e1ee84169fa30f147e84f3589da17d24e0cf351381406634b84d49fa70e9c1138416873b0e748414fd1873a461a7e1c05327993d2628292269047170441188489e8707cc0468109215d3b3e0f981a4903b07dc40e406f80b201ba714c031022606c407681990f6601b2708c1ef0b664f1a6d5c08f061a03824c1c525084211ea129c2c304a61b2a496c63703ce38223d0c0310f41100e2018754925703fc2988505015e006427748fd8dda50ca47bc6630d9923b6833870e91ab1b7438648b58dba1b32455c6010db1190e10484071c2218fa320c3d31c21171e077806c85ab095c15940e98e3e171c16a80e90b8e1ccc47993970c850b5616a90450b8e190c2df806300c20f0c0c945c791e6190c2e385c9116a25722e3c64305aa1c7c47985c711564daa2e3c8c705aa23cc32185bf00ce018c03088d5208a25642e3892b031a04ac1ab92a70fde211c32085b30b623d0a46ac6430e3e22ae4ac85bf06f625b2321c8ab0c862412455c06700ca1ccc39a8983000224b42f183c31fea1a247e14643915a0b543a188650fd20d5412b882d00021c7438f88dd121622ac39c88e511fa164c21b867f0d5223da107c86d100a21ac423820f0c8603dc1fe48cb822216ea455c06300c2176c1bd9045210e4ad21bdc60f23a90b5648588ab06f60b5438a88f301b2035445a88ed0c561d5c3ad8dab11aa1cec38f88cb11a3139c8e148cb8e8621ac42380c7002202bc31e863f0a8a234495a88cb110e1534385889291ab17a4a1e48d18a8a23442a6870b11a936ae38a896587924c9a476c2d511e622d445587150e3e23b44b286051c512596476874310d6211c38f80d5003606942fb86010c7e082400d801102a6018c03089649197019403181b1036e3b3a45ac73911e617244658954915722ac45a88ea99cb183c0a191009197000448f806700c216fc10c84d50002247c22b86a912a522ae1de8ce48f5f176c90b437b9176))))) (q (q (q (ReplayFast.packedGroup 6 0x3a6e74d8ea70942403274dc49509363ae203cc07909b139de19a92049ce31f8c7604e318d2e25847184e5f87060ada5a3cb231666173c5a34e5181da0842590cc6f07ee31d24d8cb21136204b45234e3f87a21d52719c605276d38c634b8541092210bc3684e238c22144a706cec31c1a1f8c78c4e0d87ee1f8c79044f99d8a3cba279c4f31e7213dc76544f389f213cc7644cd38056093c33e846c998f34fc6698d37198e32d220ec41d24c13796310918c998f16d44744c0180a611b2555c04d0e5a1cbc5554b6580a2054a555c425180124c6396872f002e445a43eceff05d91f5e0f491308fa31cac397855f0ac22d423dbc5b50b6233ca3dac1fd02511e8e6758ddf198a522447446478c8e1a1c3448de48c8f35943428d568c5f060463845e9809a2d922ebc49f097231e223dc6db23a9002e005847a8aa7088c32c419b8c5e4f5c070405ba646016c7e2819b0c964cc2171d3d503d71b84386419b8e3e14d482a8631257207fc468405b80b63f145664199a6960db202dc70b0db6455c3898f0f1f8a07ac2a9819b00b6040c82981ff05c6066202dc70b0e261b6c8ab81eb0bba1c2c36d915700b63f142f482050bae129c24f8e9d0e2641342a994b11ce21a241ba800d155517a638586db22ae1c4c0f5855303361b7c8268f0f2029175e2eb870b0db6455c02d84a7093e38ca2ebc7130e161b6c8ab81eb0aa6066c36f904d1e1e3f1410180e126b217a431845538e161b6c8ab805b10fa1c4c38586db22ae016c1558499093e3fb20f5d4050e99066e009802525ba527c235405b8e161b7c82687131e1e3f144b8805b020603840ff81eb03360b8e15391cd055641fc3a6871f0bba2344232419b85c606240cd42e3a2a6402c16cc4ab202107ae0cc933083373fac2558ff283331784314405b9e1e1c2c36f904d0e2625c493c86db1f8a1bf435181eb1d5a394425580f51d42066c73d81990c5218d42eb93590c6652c48b581df040607fc7368e9b00b638c471f82ff010a0b6474682a50fae473473b84650d8e145216cc2e3262a01340588eab09e2154a0cccfc50e261c2c82686df0db63c3c93c8e510bd20b6473682992962397c2c785a30c62388c0ef820303fe00ec7188e3f022a06c43d181988bd31c4c787861f0bd10b667e287130e16413436f8ead1e1e49e4728819b05b207fc2f4c34120a50b6671f82d909ce1b0c3638e77048210a42d186311c46081408981b10f6e3a6a214d21f08c90b662fd871f2645066e2d0864705ba3aac28e86290c0a180c2f484651c7e47340f080532176119c706841b0366137c3e8819a83d73c3c38586df209a1c4c4b892790db63f1439582d909723ea407681eb0eaa168432394b11f9210a4317883f03be080c8028cc71eb510a607686050c0617a42328f99239a078485d8f0b005e06cc0cd90ed0f690b7628385e728cd07ae787870b0dbe4134389897124f212e47d482d91f8a1d4c2f082dd0b1e168c2ce86310c523ccc101820503fe00c47ad90050bf63e6408886c703623f6c09881eb0f3d0b763a98f0f0e161b7c826871312e249e47d494b708ca13c4a5d8fb7126211ac21484250a2a00ac36882dd297124c60768051009a3ccc7858931129952e6a5c846aa977014c16f846b005652e62148425273952de38991cd054a3fcaa58c299239a003414b94ad802e4fee015846a9e1f3c3c7e2c7471e361b749fd8fe30e16184c3258fc4a6bf182c114935ea5a7034406282b3295a0ad28d2c195234a0632776c2930569262e305935e8b0315342c0497f8a9a19124b8d2dd12e2023c76f8091011e45e4a5849758b8a16524b8d2dd12e24c64376898a92e34b4c4bf89750d5a25c24bfc97f25a53b36045808f1dd9193e3278ecca96b022c046860f28d952c696989850d5225ea904c60d08ba502a7d9c6070baa482277fc013004652c2698cfb31a620b1c1658efea96717543ca497f8d521acc4bf498ba5a6262c359897aa9630cd413c54af8e461b429ebc0d3019e024404693d6a95b099c1a254ab866a1c32a54c02509114c66048808f26311b0601786c11dde1fec3c552d3a5a62422a53c09509fd52961e3889ea9470ef41e4822729221062a50c4a705b1527e06980cf2552175c3154eb38d123acaa4ed36d0471525633087350d4247dc9b95493855219f2a48c331113d522e06880cf113e0fa2438c72110e14b1e048808d0e3e4b1c2ff85faa8f3024404786d0a3930f1c8e454598e7219a4a3c52d387864b4aa17c02b00520d42a12c2672621508e0148589238651642fa535b85da03f405752058796099c1734853a1b6214a8dfc4a11a6d441e27086caa18308d42f24a87a6f62a1c3568a88850b03c40778d96847b08f41424f698a76150c3654e4d80da430410d4c21845e1962141c2f30505301e286846480e3441c0384c018a1211b25f7c4d509ae524428691be97db1cb43958731151604b44ee4bc3852e0ab25dec0f1285d2d9e11a933e949b1cac3978b508b9b1cc4395872f149a1cb42e6825b17ae39346104b658e5a1cbc85b4b618e5a1cac3978bd717c21ad45ac4a758e5a1cac39789e397ae2f843538bdc93931bac38649518e5a1cbc4a889c78d5a1acc5e949518e5a1cbc49dcbd50d522f6a48fc9e30d4e279a474c5bf02561cb438b87150e561cbc39888e914ea2f044ad8bfb12b2) (ReplayFast.packedGroup 6 0x17145354c3d987a30fc3538c369443288451286a71435017e3b0805f0ec53a560e981dd0c0a3a523cbc03101da449a038c52b093601c2178c08705e21e5aa84c10b0afd01c68b2803500e1541e07680e51de1541630485690e26145407e827d8a2a09f428954038ea6177ca0155038a7a4c4aa80c73b0c3a1d8aa7fc07b055953f61f29426a9d317548fa522f857e19c412a47fd8bb648ba3efc7fd07f51e7601c87df0f39523e229917aa8f718b436554718a7a13ba834c1f7223d3dde014801902a538ee008801b00c238ea79ec6f1236d38ee0a981909717097c134802c94ab41a45b2424d849a1a44149835083db03b412e415983da0562520cf2b14a921567be8f631eee3cf442a8e3a937b2e8c4de8e651715265653e8995041a290271bc9a9025a28e24f3cc291c6e279aa16d01b052e0c5447b47eb8cc619f490f922a8b3719143f5859aa84b276c5448bd5256e30ca4dac9b513b504860908f2ea847530c2fd5355826e051c016534d821253a2714c1e11c5130e61de8c389dff081477f533b89c6508a728c1e31ca146ae07780729ee317fc7b85009a0123d827d5c0db1f5516ae2ed85aa9f33042c7cc51638ae246aa1d7c3af22c51dbe085876ea60f18349a64a75876e509217cc3a528f5092612482f892a3254453a4bb9819e2ee2777c02f1ddd4bde2ef948e903b0c2440e4f498a623d226d5c0651b55421e1d39086a567182498351df8c02477a057c1cd015d3b760418edca3bb0184a1651a38c164772237c5d908dd4026994933a9f570f849594f318c1e3cc2757c0ef1ecd3ab630493549d37415c8a385149cbf259c15a493d8d961b442a0893c90eb397c15a486f8be24bda3e7c04f10e907a60f494708f53088420b42818f521f3c14091a2880310043aa468b86021a2a20ec49908391e6e38f886e896f07c43cd44a98abe1b942428faa893b12a474d84a5093a125c75244a99d5e12dc25884a91d5912de80484b71d413abe757900a92d308344b454fb874a5312a7cc625231953de39a937305364c82a7ac4d92266135aa79c58319c953c62f193308b57051c22c85aaa9df4c348b085a8a49f182c1e4924f23f153b622385a6a9d70a4c72a51f78e6a19849b991f723c530863058c20a5eb08a497a54e98a6e3c5a9f5d3eb25d5539e18a82b490f7181c43d523d8e5e48f2757ceaf20213236646857b0cad4fee02993fb04f14d8e232846b009a413a84ac08300b203949b14f998a6e3e62345c52d0d1642521d0c3a12866051484154e5964604b44d954e3a34217e2a70d4df01c2189c67b54df8c4a45f2a6ec6ed236d536e0908350a9b3198c91a8ec6a9af1b4436583110df55266a4c8712a9ab18342d354d3855a53461898296801f0904007474b86d21c843a554cf85321c32a66d3c503155316a6287628ffb1ff41bb54cb84624a12a1ad1170e4623429f0d0550d39430e9f081d2907f20fc86194cb07921d74102831707e60e94942c33d083120fe18b82050eba20fc94294cb0eba08142a1863300ce019400e83c90eba081418b85f107e60e9c20c943527ca452419c939ca9970c5c102875d07dd4a16a3683ee907f1814305883ea1871d74102831722d602341f7946d1db61814861434d8e4a0d3c1a692848daf160c27386d70b59532639c86210dee1d7aa63c4530d015316209841100be1d829d6c0672759530e0d281ab03fe17d2a60d195091141c6189916e9507009c0158a8320e211aaa5fc05122b552f60b68390a9771ce43b1511fa23e1d8a98ad03709a246c629884ee8f43044c3d0515f83b201240eb4983a362260a847c05905e6423a844c0c5019e08e261cc231211106661db8607029216a439385850b0e066207dc347254e457a057c0fb009202ba616c73121ba1ca23c6c6d105da14f498a45ef8bde1e3461c86b70d6230b261cc78d187230caa5cc61f1c6530e6339878d187152de01582c3062211caa58c4e722f1527e2c293fe93930cb44e45421a842446c8f38449149d458e2f187370e95117e370916286df0f2c86e836e83ab117c0ea5211878a4842a32c6db200d507e1a383a1028a0db2a02c3cb04ce461a9f8c3ab05694f76303865ea35708cc8d54f958122019418a8f94a4ef024429d9276a76f158c82352f783fe4bda8fcc3c923f13abe74d84ad1d5d4ea68fd94650d954df60859040a517180c93dc731283d323e2288c8ea463115c91885aaa4c7171495f51718c1e45c2930d37d031547560558e06a2630814318511789ce1b42876c0ff01594156392871d07253c5e18b927a90b703cc82a47ab86ea216c3d58f1696fb0f2420a4b7783fa4f723b7c30b0e120d122f7c5ef16ee1dbc5be50c78df614f436850a98a0a02ca84fc6871d014276019806d0f021f5411f505585ee1e5a829c3ab082d40562539260a00b079c9454fb782163eda7adc64b0c55055e7ad81568d231a4434c87288d1f1a3c9f84fdb8ebe1c743654fb78616431a0acc37502b23c5a7ccc7090afd3d6e84f80729e731a5c799c54109213cbe10081629e430e2c0b1812127513c660f282f510313c3e04382fb0f2d3c2e84e82869dff14dc3ae864b0c613b2e8549262850300241404ec982be0e5210bc31f07ee079410b4ec5879e027c0ee4ec38b520dec91b4ec181c247648c685350e1d3aae1a08713020a0ada74ec6dd0ec1)) (q (ReplayFast.packedGroup 6 0x26044c380d9018e019c03084d709aa15f4229866b8d4e25da2cbc0eb0786018c03085df04520634095859703830704463459780ce01842e2874310ca20b4335859683830d5c3f7883300ce01840e04617910e185c075488792ae1ab44aa88fd12b9015e443889900ae222c46b858f01d6224444783b71d0e22ea447c5bf0b1e03ac031806100360044104888e9123235c075806300c2006c0088ee90412083447985df111f4d9c0c640579132235c44380570b8a1d0c4368805119e23cc82885c50e8621944168593086e224c92e86b30d5a223c75a8890919f221c2e2874310ca20b403380610bbe48cc26a489981d60edc18c888700ae019403088990b7e0ac412b9017118a22ec359943b118222b621b917a9133163c008801b02a60c6406a80c700c601840c68239112a018403384d5086e50ec451489580ce019403084d70562158c135937e910f03ac1e189048c8302dc03640578ef2221c4568793119e221c32086fd0b1e006c00881530f72015c44c47b981aa031c033806300c21ee2443c6410dfa163c46780d5018e019c031806100360044443889500ae1e4c0a987b9a93a06323c9c3b701d5015e46b800100ae16fc2ef874311e62194435886d041a50e43dc8847100a0fec1fe81b90c8a0f5c1ea85210f25225644387790c8203ac49b8565076e1de40338061118e04b478984d6910f1de444a806700c219044438e610d52223a44cc89126522262456c98126522632320c58f10fe411447980eb00c6018400d8011076e0f0c0a98641031a2254463812d1e2521fe2ef88ac8c832b5446b874310ca20b431a80e912161904106887f202e164c95f8257086e1a044474641a872190411648eb87a61f62456c06700c24db23bcc3c301d516662ed81490b550b5613782b281d703ac16a88e511ba0354063806300c2176c2d58193028608e216ac5990ef222b4030806311ba177c0c985ab02560b52456c8dd0bbe16ac0a488ba8ef3166407589388b3323742ef85ab0b321de40a488ac8ef303ac472459980c2018c46e85df032608a42d5812b00ce1de44758599200123ae03380631e963d442d88f528ef3019c0308b7909ad166646b82091d52019403380610b6a16cc7468fbd1fee2de47f980f104b90b5646b82091d090706335859881d72dac48280eb11e623742ef85ab025647fc47540eb91d6173c03180610e8621944168595025632b42e7874310ca20b42ca8593007a04ac43588470c6a0b5406a80c700c60184a1c86451c762ef43c1909b031608e40d780eb025e04440898ed303823cfa16ac8d711ba2564780806100c604ac479818b032216fc10490c50c260d4c48580e900ca1d8c1e982d50ef1431603280610c7e210c42587e9100a0ff418c937706a93c0609585df0b5538ee033806300c238bc2db8e8c92b30d4c2c788dd16d643144ac8f7311e6018c0308f0092b32dac46e90c506a6163c031806112b2064c71d822912da36d2780cf01032543162df91fd1e2725642ef8e6b11e53a1603280611d09053e0a783cd271e1c9c1b54f01845238ea742d0c51d09237600088dc995b08240c54c7b81b2031c8924b6ba63e242a56ac06700c216fc2e784d70ade23ca567c45722f527e62e48844934b01449434903a59a5312372c3bd299516ae0308063032111be36586d106224a520eac3c502920ecc78981d508de176497f41d598f61c844818727029207542d6860115f20524908826f18f61c9c0ea85ad0c024e5c56086b715e916862d08abb0a9a2b222d0c5490a9e2b520eac3b302924b540a4921100a607541d98f1318f61c841a587272a7216ac2d0802d00022b3a2d0c1492422014c63d872112060d2c3938447260e10942278ad1134a27e45628b0b134e48642e98095195a2bd42d094228b57052490883b3078a3c4c63d872112060d2c39395390dca24142d58fc315961aaca9b8fbb16211b960a4921100a60ecc7898c7b06961c8439395390d6e1b94567c72f005a477403188dd0bb60642372c3b302920f149088c7b1e261adc02993ad003e111c3598ac90d524cfc8308ac7046242ac3728f16934b0f140a483b32106183c5b5822703ba09de92f94cc83ab54e40ea42738d6e2bf20eac3b311e605249088c7b0e4e0f14390890316063c4c2d58ac303aa0d2c01686b727b62bf20eac1d504ee09cc029804b159e2bf44fb938f087a269404a8f008b5716aca1984472a5954e61a48c7aa463176c9185537962a1ad45654e5b811a396aa9ac751083154ce9868690aa631d7c1f942d989320b6207ac0f701e93b9e04180891dcd3e762f6853b278103d607a8f9caa5f033c1f752a7a03a16b21d0c091254e0e82a96d01d272d54ae39495298b16162401652a788624a9aa93c7610c6554960fb8238aa470ecc20b45558a461c0c2aa411d823a1f32a90c65f03f2195aa8fc6631e7a535aa8ec7630cb24d3432b551b8f9a2d9433f551980f608cc08647e18aea1c3a3d9d01f1852300c2e08be0863f0dd418f82f505021f820cbc1970f661e5aa8bc671057e1b32a8ad01b0d99544e3258576a5ab0f2c96a51a98b1604a24a0c08f128107a62d981e8974b07f48d44b8596922e1421f8ba4a1e703bc87991b8aa23032406e857eaa1f1d4c891841904623c5aa41c0610086520aa86c13303a5542e38e86cca24f187497d4c3f94ee) (ReplayFast.packedGroup 6 0x95c4328821105a018c2c9871f086e1d7c34086ed0dba17ba031cac10bea474426d8abb09f6498c21b8681158901868ff8abe80772b045668abd0c02160c01d92b50b7e2afc2e48ac30c3a513c2a98ec280772b0455e85830c02236c46f812b25c6485c2d68abf158616fc21b91e5255a405c432886310d620143bf803b104220dc42380610c2618f48cb863f0b7216ec465820f0416147c098879f0f4a20640aa83d507f20bcc1bb40619582160c56691df23a2136c55d84fb0a8a168436e88ed0fb1015e37692fa803f112ca6a401d8002052c09c401b821643f2008c3c520d60da2000c05700020efc5b58001920a185c02b806700c6018400f8011018e000400d8731076607542cb819311e600743c9846b268e17ca00ec05700ce018426b84d526fe142c206401b8002185c02b806500c2004400e8331077a09e41594001818e185c06c805700ce019403180610036004419f83bd286e16ac2cb822702a603a41b2932100024a4c356892681b3015c032806107660b52063c617018e0364321427584ea4e8a06cc66b11e6015c1d9859900ca018419f82b304de036409591d710ca20b4383924b06f51c1e4ab86b312a5036602b83b300ca018415983c500ce0dac438826f00ae0cfc383896f0d5a0362383c6a90d6625f2321c057018e0ecc00085f38c2e015c0328061067e0acc494826f0d66249210dc3b3078a085611a841281b3015c19f826f12e5031e06387950b7e01940308e5328920aca063c0c70b7e185c02b806700c2134c2ef85db121610dc383886510d620b442383bd11e6015c031806101b2089c0c5812b1cfa239206cc05701d223cc3218214818f16fc30b805700c601842a280d90ed6031c2ef890b11e603a43ca88450436062a063c61700ae031c19f8c7a81b3185c02b806500c2004400e83c90f721e5406c8331056617cc13c40d980ae185c06c833f2a111ee602b861701b201940308011003a177c3ca833f06620acc947902b04f11dae00d801102f6054c2ed80c68c2f015c0328061077a0ad2063c79501b2031c031806103161dac30b857e8f2b0ef402b47938ba6173c48e466b80ae0ecc33547798c12480a383c06700c242cc3a146d5879242e210dc613080e1d8a10ac06300c2006c0088153031502de10d80b7042919ae2ef85968c2f510402b459780ae018c030823503250fb6393879487771804909437b928e1acc4a1421984de4732075cd290d0a348202bc0eb0756015c46e41c184ae473206ac5c92199015e10c805701aa070407583c306f626344c486b312f10dee10c80d501d60f0c02b81c111fa19ac4c3861712ed086607580d5054a165a0e0c0eb076e0f0c12b8365129222e40e0901710fe08621b2c06700c20fb20e0c06700ca251c4a486ad1296251439c932081ab015c075806500c6018400d801103820d9406a83bb076e0ac418c88d31c9e115c444837b02a6434c44843ed8bb64b621ddc0d506ca015c07583c30776251c4a186b312910eee07583b70786018c03085db031a04ac033806500c20ac426b83190a8a0eec4b989870d5225f447e89888777019c03283bb06ae1fb41f687070daa1a7c3bc89770d5a25ba3bcc6b30c2f1a9c4c043bb918e1acc460437b80c6018400d80111292178c1dd8153031903561b281c101d60354063818702f208e41bd9217281e3ecc07583c30c2e258c335c66b12fa1acc4b7466b8d5a1aa44b946178e461c7c03380650d410dee1b2805701d6019403089470786252435986ad0562250c4a2942911a50d960e080570ef20dec4a488d7111221fc479820d11ae03ac00d8011076e0d940a983190f7216fc774437b8cd603ac1db85db0ef2070446b806700c20d9426b87b9063215142b7876f025623cc074890b0ec21d7c1e9861307f21ffc40187e9108e0d5c31e88c70b9222ea0e0c0d901aa019c03081c126be185c2ed94f306f618ac38f890b06ca19ac26b876f0ebd19ae19a83648c2f07043bc80571292242c9948945239a1aa44a141c180ae0364063806700c601840e088e487fb176c861837a8383176c0a19305031a08a4a2140d7879e19aa02bc0571e6e0ff202bc05703824d7c06b41c181d60edc12b81c111ae0ff4462890b063a226c13588c10d4e23f446141c183820ff418c858f202e16fc2e785c511e6225445141c187fa0c6402b80eb00ce01843c981c10412061c11488f312161d1c463836504ae0d5426b87ef0a8a185a0e0c793038119ae05582ee838303ac03180610cd6063409583c3038119ae33583fd0632015c2c780eb00ca007c00885e30bbe060448c88a91e82494c135846d24b9035e3c980d68cd70ff418c859791aa242a1fec05701d6235c03380610ef2165c10481870452135c479854507fa200c30bc8471c9219122cbc0eb076e165c02b898b01af03a448580d701aa0fa474e459781d60edc30b805701d6036406383c30b2e23cc4858833130e23f44c0866b0afa24dc2a686a712ee47341528d988cd7523c335483381d6185c02b8597106623cc1e1858f12da019c03091e510ca20b42c9843709a603ac47991e510ca1fa40c3818101b2031c0328011003a15f492988d31e82095c13c83551d6a231435688c2906723cc48580eb0786163c4b6806700c6018441991e510ca21ac41688472496164c0958437031a4784268483391fa))) (q (q (ReplayFast.packedGroup 6 0x18fe31f8b529a5315a4690c6090cbd346627686ca96fb08bc5be498b845e3b6c4c58c2099ff119421a4cf78dde1bc40704cbf8dde4c5c29c91b6995b177499747078dba1c1c74e4c8d868641da63dc6230aa50ca63108328833317640cc47078e0e0182639c3df10ee0e9c4ac8416985b22ec1744bbda8120382516ca2d0ebd2e2e192833301c12dde32d945b223d2dce065903e96d740ec43a4b5f880e017a5a5c2d50da52b561ef948b126d2b2e31187628f270f243c94ac98ec6490c3b04ac7835a51b246dc6210c460f8446d477f879e1dfa562d11f16ee1d8a560c30b29cd2af6391949e92e725cc10f80e101fe46d24a3c33d128d22263058888957703f4059400180024a9a4a0c00112812ac60008e5a920700044814a9b800254aa541c0012a5128b6000951c874300041d04a158002543a3e7c0010f9d017e000805e93f300045c549f380024d524d0c001280524f6000893c931b00049a6498b8002493a4c4c00129c1261e00094c493030004a4c497d8002403a0ccc00103310d36000834c86df00041b74979800249da4bbc001150525ce00093008ca70004329496f800230b207dc00101f5117e000845e92db0004858496380023b2a4aec0011f8525660008fb692af000478b495580023b024a9c0012769252e00091e6833700040cd49498002525a4a3c001221925160008cf692870004a3749398002526a193c001064d24de00092cc92530004a0849278002504a492c0011e852476000936a92330004a19490b80024762482c001284123f60008ebe91e700049e648ed80024d5a472c00121b92386000935291bb000450a48db8002383a2b3c0010acd235e000934a91a7000478e48cf80023cc2224c0010891232e00092ee918f000487f48c5800249e2461c00124c923060008e02917700048e2421f8002087a050c001014122e600091a2915300048e348a38002443a44dc00122d52266000916c912b000488840e180020382449c001204100b6000802c9123000480e488f8e3a1d7a31ec63d0da1222e30e91d0911300049b848878dba139ca58934f04a61c7443fc30f1d39219e36e87d90ebe1c7c38e873b0bee496c45a433b8676083a431c6dd0c3a083c1bd87d90e3e1cec45a925b289d1e4e39d8792906f17fc30e822b191a1c7c7b8483380021ce4a648cf68fc31cc41a394c08653000495885690c460ca494c47b98e421c941a4879f9d3a41b445a4795a4f61b7485a866a8d4b19a4352479380020f7ca7d477f81560bb23b5c0011bca471c7514707861e094c2dd946280c345e403088b48c872354321870a89f7151427d466b80021b7438588d51e363f6c365916d0e3a3a72322c33511a9190e000873b103e45b43af463f8b8a2d7a31ec5bb0e51185ea2c85f3a06e53722ddc71f27823e748be45b98cd21bb436945ab88c64c2c2d645a19952166605a921900961a022cbd3d501fa0d122cac82d115a164a2c7c60309ce51ac2fc451f96b22d2c5b9444b800254a479a802c86f717fc30e87230e3a17d4361820e86cb1ca416ac001217908ae000861d255e5474107c61d0ebd0556000936081d31bb4a2c9057236d0186337932c80772b3401d8ab100c22b0c0748acb0e6641e2074cac1159a0184561803b1562187402b8ac70d5a03a45644061959a00ec558806101d31b749054061959a00ec558908b159a00ec55880611582139c5648acb01d20f8c075875d236e47ec2f740e9959a2b0407481398ec21c749a740e982722b3206cc3bd082d018631a85770b4200ec55880610c2603641e08db081b32afc4fc8aca80c32b342d086350aee2b240748ac11be218dc6f780611596036409c8fdb157e179445591ad19de415c2db8ddc82731bb43568ac681d7180c27391d10bf240b42c581a481d32b3401d8ab101d2422c56540e980022b3401d8ab11582238407486dd02aa1c7439c934f0d962b1c275905702721f6496683430e1e1f841cc80ea827300045608acd01d21b740aa871d0d9613ac01d8ab111c2189c09c415580022b3401d8ab1158203a44708e9d29f20f8c09cc22b11a903a6564813901d21acc56241398e822b042ff86030c022b0c2bb85a1169e17946f740e98e5a2b343aa86ad239a2b1c915905728b1036601d8ab115820f2430286b323d62b12031c3df06f900ee56080630c0a00ec51680c7879a019e398875480cb187432c406380c62b2c01d8a2d15822b344d08065158618742ff80670e86219441680c7041219642ec8abd0b2a04ac0d881b7076e4b5467f8c9d235a1ddc0c540c780c62b2c5668ac100ca2b0c03392ad100a17fc30e803b145a3ba418c83fb07a61d8c3ec87650e3e2b242fa831d0d8e48144f940678bfe18742df86590cae381455f85c5157901964d0820d0c6a018c565803b145a2b0446d88df00ca2a6c03387431dd208b443583d507ae211c1db863f0c8a34646da852101ee05ec0c28819197e31cc3c093ae80cf16fc5a78149242d0196566873b134208340318acb00ca0fec1e987630c26035455f406580c62b2c400886723ca2afa031c03b145a4bc4566403b80762b2c030d325159900ee01d8ac10b1e01845618b4f1cca405c3a189a104ae21944168593086e1a045628441204e2aec8ea89f280c31d045608acd0c3a17fc030812d134208a497a86590a8a16fc55f90170e86) (ReplayFast.packedGroup 6 0x9bc819867d06da199409e9418823b04dc88d811d052a3b1c4b883ab070e11849ed93fd112227cc46e802d02ba04a40c785bf16361d0c435884700761ac44f28c2717621fae1069398831f063c0c8807b1c41118609b859d0e820eac2308b511b6916764b88347123911862df8137052a3b1c52b84610d6226da230cbdf256e27921c3c3ab0e5a209c19f920b0e264e7c49381050dca0ad4331917b0fd60e1c1c6859d0e5104763a081371d8e25c47db85e51296113423088dd22360eac016815d1f86209c08e8191031e01ec14e8e210f3604a208ecfc314f60a9c08e871294f71d0409b8ec7129611847db8971089a1794413911b005a05741d58193023a1c4c527ca4f27f1047609b8fc30e823edc4a58461089a25c476388dd123a38e408e812b04ae2d4428091c314f5209e19f920b0e26209c4934fc3a39a04da527c3412a49252e3a081371f6e17944b886810cf61c9438e8a4f0756252c751815d051e0a6414e8193072a07dc7b887129f6f25c49ed845d0f9219ec333c66713e53dc62b6855b01c12c6e5a086b116350a5609b89710e7a4bac9b9866100a60a5409b8f7127d50a569ed829523c53dc67b8813696b7033406e8238936f26dc95b8b5a9f6726340c64f71a5d6198422693fe95971cec1f38aca9ecb48649e280b3016a134c99a80191e653d7690c93c509b13d4e2b785df20fa47d489985410e151dce358803a826f04dc3b9864392e21b743214f518a6a1c2a75fc5db242e3afc91647738ee62c327a1c96112791dce354877316253cde2ff87549e6b17247744a41867e25c4389920b0a6e2902798c01501613c7619f80d8940f02545034b7b8bb641f2413c3db210e0e9c4b8853701c230e40828826924f0cfc84383a7082e249c49083152979249e4b88713124e105a5bacb7b16ea1ac46184b7b8d521adc5bd4f1782ca0e4275ed15f016251b275ac02b05853aa62d484c90b593a6612986ce9d0f15e41cc810b082d393e2ec823527b938ee2c18601284604642fd4bab93be287404a8baa9be301340ee4b638db61c2a14ac29516c52fc61ee83db15792f3639785830e512d8e397889112a5010e22c84d9008616ba55ec55f0ae603824dac5f50e9e1ca2469d30f09a505464da88d2827b054409e4a618c6207fc2fd41a781c2069c8ed4a418aea03824dacf650b5126a60298a60903b160c7434773826e169639e829308f5092610280e0826f1dcc40e85a5035e09246f886b70e8226a41d582930e7a3a8c4b8813714821cc41a38e0f0ca6393a0d5c1190355207640e82491be21adc4d4ceb5007520762d281af049237c435986b7103a04dc5b1481d9be21acc35b82490b4a06bc149873d12e20eac75181371cce2d5c2ec8abd281e48ec0a3865327fe108c9f245a58b4a37c43598249135237c435b89711d31169640e82491be21acc4da8137826e53f42d2481d849220746f888898d6e00ea40ec971103a53f444447739be219b635986a9161d167e979854310ed09266f886a90d66092458743fd92c2134a124cdf10d6e00ec1fe873d12e20a4c9a483ab00fe3a8c77682b31d52235c4fc824920760d14064810b0cda1cbc2ed91a523ea167c3e7466d9be21acc3368bf11502399c5e64249a69225c439e83ab05263a8c03f82b313f2235c7768e3b0e4a4154124944d07ba121475e895909a519b60d7873d07560a4c75182b30f9a3bb485d8ea9063240ec0c58df10d661d043d9866d1eba2912336cdf10d661d043d983ab035e46b43f192b480c70e9c03143fd9be21acc1fe947f13d10ff639e829307563a8c4b8934900fe0acc4fc8eed1d5219b43b983452076032478b814307f919b639e829307563a8c4b8934900fe0acc46b866c9e2f1d046f886b30f661cf414983ab1d4625c49a4807f056627e446b947f26d13c4e11989569e0301fc1d589711d460acc4b1802d1da7465426a413d827a00b2765c2371d870e9419e8416977b177c63d8893177908ae2ff822a8b4b177c39e897105264d241d5807f1d463bb415989f9068a40ec46b8571032a47d432f85a50f993b062ff865f0cb2187c4494eb58e7a0a4c1d28ea3046a25c49a48e3b0bbe01fc391871705661f3c0ca4137826e3ad207dc73d05260eac75187311c1e03ea75fc44713e53ad69a482930e7a25c41d5807f1d463bb415989f91d520d149ac91629d531cf47544137a6920a4c39e89710756177c03f8eed056604dc75188d713f21f340ca903b1d530c2418593e09d470d3ca0341378e5e160c97181370f9d222630585df111231ec4494e9980760f2411783a508260f741ed8419067a224c07084851102226c75e461b8c3613ac2fa481d875608a4149873d12e24d242ef807f032a04fc46e881d22093a5637c86f701c13a1e39790f5225d19b6149873d0792089c1d3807f1dda0acc1988e3b0e461c9438b866d20aa0e5c897895f02ba04fc74a4e3b874e01fc71d4e8580fe00ea73ec13b0001396e99c91e4903b0a4c4b8934900fe3bb415993a70612207486b83450ee654344fc4e538b922fe2727d3e5232a4ffa71dc9710e7a0a4c776869d06560cf43778e3b07ba0382724c12d1d3138ee4b882b507220cf40af80e09c1f09b4a0f4e058d7200ea701c8d71fa137c65868b0928fe1f024c5c3bd131537761de92c28fe71fcc1bb4b538db6482a06cc23501b1)) (q (ReplayFast.packedGroup 6 0x477655e87129ecb21047b2455588ba1a0207bc0f70aa925de011897699a7090c669500f8e42403a75fd2a91d7d411e2b49046a3b7180c99d4b8d8cca2e32773c0851dcd04861c481208f1b1e34366508f81de423a3ebc1150fad3c861008f208007129c00151d98066469a4bbc01712ed1b5e30186d69e3303cc78c4cd3802e334a10bc0f3042d110e180844292874b744a149c1851a0aca4dfc9c10b9e26fa8ebc141222138d671a8be89c2f0a4419282ac8147028c70b51d5886a1c7c350500f8e4e403ca2751c780a211b28e1c21f03ad418637b89028dcf4b7c19f91ef076e0f1483091c30dcd471639385870b0a235c1b651c38dc64bf41f088a30e21456603f9158a21f238432d50cd81a254ba834d2d300592dee83487628d230edc472910e80f3176c03f8191224a07d4398903b2112041c0848eed056a01e48668b7b261a4eb434851c188b2111c09e88912965468e117860b27de0464a36407d851a0abc1598255060a01f41a2516d961e1aa45845111a2b21844888516b8e721d7c4c384190dee0cf456a515987920ef41139260a25f23f483b5125876e481a888c22707924fcc37280b0a21f24640138154889309bc22483b706da04d4482510d986a1aa461d50ff846a086c1d9807f21b9112639283490696112494850e185c2495a59bcb370d522cf25ffcbf90d522ffa7a1c73929923d0a86ec19321763cba86bc3b7046a086c42b8201286d434e1368145242143161db833104ce4b5a4ecd0c50d5a2762499c2351d591da63b48932a19b176c8fa50c593c21aa44ed4e538b92272a5e7c235179d15762ae8571126e20cc3119427112537761e383311bb9390629a85372a6137fe30385d512e21ce4516862311261be4a1383131c821a7c391945d1bfd309661286a91ca6307a861cbd50b8a2fe285ec7f70b0a444a612cbff0b92309285dc195022e064a85cd01f0d663b9285ac8990ebd01e622c85db00f1390634f8e410d3a51749bc50b388b2013c2d750b1912216a62ed85a90bb653b44f950878d522c4a842ca7d0b9e298a1c3c3870b9e438277ac29b032509d61e582749dcb3bd477250798346056c1035077876e01fc0a093f2a0770edc81d507397be173c613506ba10a299282ac07f077a414619f82b7056a0e0c18a870ca08b08142094ba5974a07f491b836aa07f116422388e48297187c4be401d829609b4130801c82970f348c983710296239200ec3cd003a23941b544b78a5e12da81dc07f0292176c0ca819103ea08e23d7c1490f5d40b638691230e26263420c502b890a18aa810c5db245940761de92d69ebb21047ae4b8588762e125aacb550d5a2d5a13bc3bd04ed38ee71d9216a01f18745d2876284ef183c1e48143044e077413b81d684b3528412c4e1ba74a386c74850018e5a40927f9d3d912953f6e2e8803a9f8717fca114f43930e240c49492849777172c2e88bba9e3b25c48044f0182122ac2730c6b70d7230d2373c3eb23de08841f986e72415109e329869c826f05ec0c08412823b25c409b872d023a1cec213866322f64f6c23188dd0e52446c4484e3981b648e2213c11d026e1d044b88663239a45ec723911b04e2198c396873b084e0d3c54d811b00520eac0ae8ea3072a0a748368191031623dc8aa86f31e2613bc22985e4884f198c39684269c0b1c4c451841697e303341a24bd19e6645643af4b8d889a19ea5bfc07b056d2c6e1f38ec895b723dc8aa86f309dd29ee47e81dc949f2ef43108a2c903f1984990842323c5115e1f286eb103d047608e8137159e381409b917b023a115c3b98a7a9483161c4a5411d948204743568137239a09bc5278a92823b04dc8e6826f023a2a5c527ca4f0d5a29045894a4f823a2f8c08e8a4f0b8a3012527ca4f023a29ec3588b7f0756177c6da4a7b9482047461d4a4f826e473412b811d203e405a520c13722f64734138911b0cc61cb44b8873d052632fc99091c10846237478093fe936f2a0c2fa442792962574213846e929709c4131802c8efb22443be492187b60e42254c0cb01be15f21ffc3ff0ea904a694790730af9047609b811d025215bc826910312e20d347a98341120a1cf49b984a905260a944a580e0825304dc9c281288efb27cca074129936e04dc763811d0efa04a430389210e5a38fa206c40d0cb526de09b9385026e3b1c08e877d279d252e0b083969243482c78e831707ba29023bec72d1ce6182419f91cd0eaa09bc1e8418f8aea15848c2411d831e047456781368b3b01fc1d582b6831f063c09b811d12e2241403f83ab02ba04cc490818b043a089455e835988be1c2a0c7c11d026e01fc1d5818f066a09ac15b418f823a01fc2d281370cc6063c1ac85bf29ea037453d4359826e45ec21b8fc304ae16743a18865105a164c4db418f826e25c408e8905223645ec7e1859d15b60eac03f892102ba063c2af894b099204ac0c98a4f0efa0d624f6c5cf17191df61c38f7323fe2fd21acd17b086e005405a825705863f641ac877d13d92b6e4b88927867e482c3898bf1124d29ee4b894f509ae03347a14a578dbe4c4a4dbd01714d5252e2b984cb099206540c88b73223124761d383dd02be0e42413cadb08c3172456e4387a6862f4214ad43b14ed063e4b88905246a199438e8565298e01fc1d58e611d460a6479c87108253446c4b8839f068e) (q (ReplayFast.packedGroup 6 0x5ee1e283b10252420c09a918704c20d1c869817b02d60fcc016856d053210622b6d2d1072d0fce1e283b10252420c0bd8419002204a401283c5230e434c3294129a1a6004403f83b107e604a453a91d687e7004403f83b10dce4142094c56d0252004496f83b1078a0dac1b892d521a61a4403f8e5f1fda10ac33786cd07e6539c86343f38e4219bc1f98e6c8adb04a400892df07620f141b890d30ca61a42094d0d3078a4b7c348866f0056004403f83b10ada099c37286530822106483690bf02f63fe4094892f08561094268465380fe19bc19e829924e61bbc3688483084a194c26946ef805200ac1959273250d15b600890c521a60f1496f86910056004403f83b10dca42ac19593d1174a499411080e121a60f1496f869100220ec403f84e90da61bbc2b64ba587620f1486992df0d2241943938137241a2e949268afaa1a30b0c94850c18bfe2bea7e1c4ed1f8542be0708893090a135a855c3b1056d0fce85f8725090642ac43886f11ff20a741f98b4b0192109492a4ffd854e53d2736c6a1262e0a6414e89671cda105c7fc8425240e134a78bcf17082d3b4e3378ea720b61bea701c26100221cc470189631da53fe627286d09feb047460e46d38cde1b4a7f6c66f0d961b441888b4a9fa3499c2fb4fc788822f82796c629040d3ae660d8c170d4e304a759c6ad0d6630c2329c0290ca61a7c8ea853709ca15f2752c961084a13a42be84ce9ceb13b457d4e6d92ce2d2c18a86d28f6b286c35a8a248adb4b3c1598349052d12d6389870d0ada156c18b90df0f6a03821dac3b5097612bc25a8ea48ee34d1c3b890d889f3489498d91fa89e713cc27c8f2c99ff00a42354c37844e1062614cfd107e50ed61da84ab09663ae25b3c5410ebd07563868419131a1042008c1d500212d2e93886d08fc3415c93a91fa8d0342bc277438d871a0ad224ad4d524122242081c60d0a2d011634085ee802300441d883c5008a0dc439892cf0e4a1c84923817702064cfc96f834929061f8421284e909da1a04481849500751f863f083b1008a1cc496787250e421c9c23747e187620f140228371002205dc924449598361ad435c8c36808b0044022803a876702442728690808b491c1d9826f0bde0f1415383b12586491c5a885e5076601ec133826104de0a7402292df0d221f842bb84651696415c24a4b4b8cd24754243892f0f5224f2497d06d0da6255c20c47e18cd213943bccf3d05861b4224ec49d0d0e1a247fc449d9f7a1a147e344759d6639b43428e7480230ec41e284751fa241941a48011067e1b9c919401188ea0ec415b90d308ea3f4496f906511ca0d241a5872507620cf4198832b27a21f8432e82b300220a5c01d877921ae30a424e90570d2e1b4a3bcc5e50ef2086c67f945b04b2415c34b91b68fc31a0447991548cbb23cc368447587620f1439882610cba1d548f7833f16ce1b94110928508ea482c9cf88d50e261f840bd927508be142c5a89347125d197613090d307620f1432e82b50fc22d2c93092df0462088434880291fda21d480d83151d4d3fb667b8291236e13a40704cff8cde0c4ca6880e119ee121c274869b08e61c7c67f4b4b878a0ec413087e104de3bb42f747e1875221e491c465d84de434c1e28fed1fea197411a822125be1a4401d833d24ba17ba32ec3b11fea49dc85d943706560cf4133826121a60f14209820120da1f843bc8b4b21a219742ff8ea7250e1bbc3194b4b8af614dc4b680d316951f861d88ff5032a0d84398826f286e0f1420990dd071e52fc13090d321761f847f68b51268e00ea7fac26f1fda0cac14c833d04c2434c39885e521821de49258465026a0d8496f803b0bde0b5492b871f1fea096482b868d24e61b4a7fac57b28b6216429b869e9fdb4c947f68acc9fdf03c40394feda4220f1486992df0d2230a41d888791fda4dbc70d4c298aee3e6423944959ffa3fd424a8fee8a97152c5d98be1270230a2942c6db1f764a143875291a18e1b32947c311058549de1e29276a50f3a9c81c90c70cde416a753c6cd0d9e024416a43b5a01a12e47534011876a0042901c05108d50ece1d983c5054e480c20c841100f6420c11092df250e1c4418b890b07e54a1e4c6920a88eb0ecc1e2836b0e4211d49258221046a179493d524b87660f149258412a50b140c9f34eb38d0e3aca93dd08324f1491e1d983c50e9a41fc0bf8721248d49e6a0b8190a4ef0e74932d0dd08251dee85f95110ef615fa930c3b3078a4b0ca9185e521b9040e1e28102a4bb0cac14c80e1090e1a7c7cc86a2a4af493c350410382061062927d19520b653023f0c3470e621f848ca905aa4970dac090818aa48700c40178c88a4730ad4a688410a467534c20852198536478a7f6cfed097212ac74552138b6e3fe28ffd1ff1fdd48461e283b32586506c2f0874b054e435a85fc0df217d4836102913101be0fca903c1090af9480e0bb92a2a3ff3a4c24d8ff49fdb3a442598feca11b1cd423a49538e76083a15cc2b90ca6254a762d08d015a15ac32f4bbf862a1d82032c5ff00c90bb6047808b05d908961128ec490fb023c045887d05d52e0e1db920c97032e045c14b57977e172c5ab4bbb8226003a31fcbbb0c7d11264be870e84eb09bc1db807f08920adc13a91f5818a03441a251e78e72403c39451e1889e23928efc307052d) (ReplayFast.packedGroup 6 0x1a341e5835f06ce014409a81291786019ca6b8e7104aa118a068c011003a0f341e580a3214e01e43a9807f06e20d74136826106ce03421b8c011003a0f2c03c80a300fe1a341578051026a2f0c2b6407d8292176c0ca819103ea53ba03cc0a300fe004413a868d003a0f2c1e6875300f2177c03e81410ca60d9c13681950322088c8d6929f215e037c14882b524e621c434f8423097e11b432b94350c6505062ef8753291901e600e83cd014601e41e581411696004413a826d0d1a10941b8846c80f300440a48078827b25745e18bf080fb028c346801d0796111c8b38669207e4704130801106da01f409e468d8d1a429c051456d8ef21b344b3856d05651a3681986d3014601fc00e80a30d1e39d41e580110e6229d41ae85df224a064434684d503ea54cc15a4e75879600441b3807f14eb19a48b382b3056e0a444b3813711261b3434b84d281a303440c58b73207a21d2068c73f0e6239d439180d114ea2bea73ad0d10e52036c98642af855e0db2347c68f20661b4a094c0d102512f0e33880d08d1f19a400e91671786028c00883cb0e620504130826d06ba01fc34682b512ce1a3c366468d8cd249cc09b93d51ce21b3481e810b0316134c986868c828300745e180a300220f2c1e6836d069601fc0a082b7026e058c0c54e71a7aa0d125e1c01d07960d9c00880a306be19a403e807f0cd2459c39882b705664f4436686d1026a051434a8fb9005904a686893d502510f168ad83c508c92ea69d08856825304a4231d51505590a2623191e084ab1b1c863828904a90abe00e83cb00221c941a490d101964f547529515055d2d2e3348f3d169529d60ad91ad1fa10f16235871d1ce1028e051826f078a09bc8468bc286e3139c57d414196e640f415b40a3987a028a068c2d51752023c75340a3a39a2f0a033c0df019a4a441a2824b055900760518dfd01a2019c051872528f2007400c8a7502824c441148371236a438405893c51ce93a96438939b055d04a65e9887102520c54156468f8d1e2a0c57d40d180ce028c3058a75028208a48da81d724be062c7ea93c480cf028c068801d011e004c01080671d4d120626984a9090221d273ac0cb10e910b623b8af281a3019c3378e750d95019e0518067029e10b400e808f01a215048b48fbb1e6510b60518a750e62019c0a7842f085a37f4390846e829f0244215801c80cf028c0a7861100cd39de3378e71a96e3fe2701c5fb15f52fc6a6b80df21a12f4e06580cd0df52ea616a86c501a23b4a0a7c14f014637f439287210e4e29d4398846e959b4f149e14ac18cde0e72438c30b06891de656086fb17e221d20a7c0a31bfa1c8483f80a30282024400e84250a7a053c3a5933d043b15e41cc807b0329053e0518dfd14ea024400e8425029e006429e80110bca01fc3bc887109a6488c3b7857320ee0ad410e8f9490e3109429e86fb0952134a3bcc07f14ea21c42698291244644ba3a5c4cf05b200ea348c6b10d6e2f4a16cd15305b2403424f900a8903042c1a24435895600ea051c77924821c94723877904ce028c3a5877904ce4b5492080a3211a39c21f9d24106924b54133817f1cbd0f161e28acc876710ac24094d681471de492080a31d9a3a941a48fc315f506ae9ad82e681471de496a924106923a9470183f3035610d473b8267066a3a947668691014649041a492d500220fac1d98473057a3eec22f8297055a05dc0b38f2c886b3a943bc8e031d9a1a449208bc3088a1c9439383b3086a120424194d6887b10f45d48bd69c071de41338e03066a3d7a701cb0d121e2c625e1c03b17862c621f6c6db1f350dc61f68ea50766328c1b8869104c219bc7014fd59d4a0ecc334837104c2380a7e1c691150600a47e14eb392762f821f6c5d907d9194e03f92d70ca60aca614c7270e4230a21f6c14907d93a9613692829ce305fc736c3491cbf0adc8ef82b28ef31de472f4ba58e3a0e721b8c37106d2051439387210e4a2e923bcd0a70ef1397e3bc8c3da87a2b3484683c48ef330f4137826d04c225c4369869115f619a4276877887e70fcc8ed80211231380e368928f0d952ea621d843f175110f621e843f171130f61b48371028a1c94390872715f630a6398846f012213b43484bc38d6e2c325d2c731076611ba497c07b273d05ee0bd8c3c921f1acc58b46ef9ce226b2373c0db019204a2369cb0d210e2c62329c30706890fb61f6836a8adb49cc15a44d181be2fc21e2cb130d562c321d8cedf1f761b6c7ea439da73a1b2a1b0c0290c0207562769422826f036c064834482530d145e1401182520e7400884d125be04a41e280110762075486986e50d2219bc2b68721248241941b58361082204dc9398ff886c300ac1b041378dca15b439c813708261044110832b24e6038475286f30da515b633789030de613a436543618eb241b449b84e90da5086e236911282530ec41e281290022177c10d856d00fe08d40c9838f25860cac1008c29179e0d8485d89711c0515b6094801109a3177c87f43f3a3b6180c9eb802c83ab0cfc0ea871282f73acc8864129878a0ec43988129067e1d54487902c82530f141d88129210604d48c3826121a605ec4b8802c82f70f14094918707625014008807f07e6397c094801102f64d2403f866f1ff21b44948842b084a12a426843f38cde4d2419592732521)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23140c5407988ca00ec5a885e50aee01e20d4c21900fa0edca0e8779035208ac2ef85ee83530edc03e941d0ef2086496a82890bde01fc89292e50466088c94f927902c61d4c0138029223a4c54267871d035228b436786210dea2ef2267c93d0d961bd42674779a5aa1ee4369836c85130edca0e821900fa4b542ef85ef0da62fc203ec3b703320a2403e8b830b060d849548778970732b43ca463da5aa1cc41b6836b04c209b43a98b83029e18f45c2c7230cde11a42d64b838e3e1c742d6945311e62dee36886cb0dea49c25b5c18516e62daa144d03325ba0a245c1442b8bfe18742154b7795b610948aa442b88562dda495c26d223a11b401281d488e70edc98f879482ab1a440aa847291cb282c5c4809513891e560248af88ed30a5ca688bbe88e71c7445a442b8c9a2dea1b7cfdd15761ddc05980b50562032c00b829686b7188c1f4433383ee1d8a137c6dd0e1e24ac365414f858641b406d80df0dea053a0d4c2c320da1b1406d80df029f549c3b3409d8d9a1b3c33784ee80cf06a40fe81ff0ec50126033940504ce0f2c0948ecd0ed21bb4024836925aa0274239814511c9027603383cb04ce0124a0281290ed2537439c86ed1d9a51f4a2c8cbf0c2e053c7af83330f2a43f2024c067280a04a43b486ed2a2e19a439c8ecd0796099c398804908e651f414f82ef01520dbc08d802c8093019ca0281290ed2537439c8ecd04ce51f4a2c8cbf0c2e10ac024829f04dd012637695170cd21ce4398809d06b6012454d409d8dda521c1b7809d1b561e5631392fa8ed3019ca0283cb04ce1d0410c87690f2a0edc1b483491cbe01fc2f7479580ce50143ca81288ed3019c13383b72622019c3b4833504321f025bcc6271c6529d68b7875e8ed3019ca0283cb04ce0bbc3b492048b4b099c8e6406784320edc53a80670db64c6480485a500392b0629e94e292331b1c3884067823a019a46bc45f0d991e660d18798872f0d1c1cb90e717091e7e78193e90bed1636753808f05aa346401645298dba3c6c1e2ce9d0ebe1c2c44c88d484a7461c3a992010e763a7478d86dd08ae0d1c00887311c1e052409a8ea712c6259ca318253005638c42c64155939249c2033ca7502523c6c36e83b700ce05248e287b91bfa0dac1b6875304c209b438585ad1d5205543cf862d275105561368f1b110e514c0ea406794ea04a40088f1b0dba0edc3a0873111ae4c445f88e6d00ce246400b802700560d243388ea702aa0db436582c10ea614a48038b51078a38ea48cc3b714ea235c669406782520044431888716a2019c46a48d794ea0edc3a086d382521b74385826100221cc4752821d0f3e1a445d2871d15821b4c45a479f8dba15a42ad879f116a1c7474e91370ebd1e7e938906d01b618ac3ec421d84c21e7c6fe8887043a13b4560421d8022218c36e870b04da098478d88d7123204d43a988670c4a2de4892821c9d4b1b74385888f1d4a1a445d2871d158222d4274927101b63d6c83687649d4b401c73ac5690bc92e9634891b11749223e36e870b10c6179499a88d50cd627244b692730c4e223c45a4e6d94ea04a41db8bf11b6938ee76290468a534cb4277876501ba14a2718cf1b10ce13ac313897d29fe0382669c1290dba1e7c1b68145026a3a9c61ed3d111a92fc636e8bf1002e009c1a48ea706da259c0bf82b297e31b743cf836d028a05fc09a8ea712ce45d4161479f8e421c943cf4b85868e0e4c008920121aa2e125abceb716ad133e44984ce97870d1c09a8bc306d90f9639d83e5051e0e4a0eac2611506075446b4bc382ba3a8c14e8190970b0e5c0b382ac92c70b540168fb90d961b4437a82c280031cec448800112c605743cc839507ce06a259bd0ed0a2529d608e8a74966b1cec1a38731159618744a992af06f617fca718a9b0d8e09849fa422b8252163c1154199833205240478091295e503a53ac0110252270641387c0845704a430e85ff045620dc2a9871f289e497c91b92e4904f1ce437686690d3a1bb439c805720e21d822e7c8270b8a173c574488b966e1acc3568b3480fb176c0a4801100fe40ec03e80c90ea649ea3e0c7c122d91de61dd913b28a611a402388d71cbd1c1e36e86910e3a22d436586d38dba235438593d1005646c234fc6b322d906fe91b81bf28b64882348c6dd0e0e1d7a346c6b70d19163e30e888b0b1e44822a5c7390dda152a347c29b28f91a367cd803a8ca7453c71d413d827a00ea2b6d4b901c1152e33486cd12ce1a72231c669269e2bea223d225225a1b2a217c0df052d0d7e299946084df0f2c177413d8d6e304a094c3b7003901e62a5843d2019007609e807f003a09bc9b9835e80cf01fc00881291cbe0acc09a81452036334c753876f1c62134a00ec01d027a429c03f80670da60f2c03c826113810dc693a8ee30e150abe2e189c4827b30f400e83cb00ce0abc09e8b19161a1aa41d88b1286bf446c72f42af803a0f2c03383670762473436942558bba1d320a0d29f2112062a09ec26f0cfa1c941b641299cda0db2091c0171cbd03464b08f33005610bc1ce40a3887a1a443588b8480f31b6c76f93d10e19019e00e83cd014603442ef807f00ce06448d6819504461d4c03e8079002209d434683cb055e098413690f9027a44740918563209e234432b84e10c65019e00e80a301a2050403f80790022) (ReplayFast.packedGroup 6 0x454645f3877a0cc496b457b82460ef419f92d70f724e7a091c11d0f1a048c1de87b91c9e21ec29a83cb0af5048e3c691cd0e82048c41b83cb1cc200ea1e5c235077a01fc2ef83ca846f516411b85f282470ef409185ee8f5f01fc3d74837877a3774a6492db07c62b543d48b7e9067232c6164123800208d403f85df02451ee603d833d056d1ebe082857a82472f3c85d812302a51ea619e832b292203823c6d1cd067e2354881878d24151e5619f87130ac2482c37089710aea03842df83bd01b2285444d85528f1b1b6c5ba43618b060d8224ac45d09290a061ba828084ab0f0c12a401f8b0a007a3bcc3bd22210936000824c834f02340d3476b8e7241823b3c60b23851d2e91f8a7a896f0c0c25b444b8dc6112a393c0df2a3d0a0617f82808e0f03bc84e4343877a1ea219cc71f270d0cbe33588d50dba0ce419783430e1625b41f187610fb21c5431387068adb3b6c305861b0ad91c964ed8e6517a91bce082939e8dcf50bc7dc46e3811a02442fc46d391e626da02ac0a500a90e161c282b68d9f04fc6f84681971e17245ce463d93e60eea2fdcae90ba62afa2dcc6630da2295c47b45a5a9ca29222c6cf7716ca444a2b3d1491f3a1b2a2aec6cb1f3a1d9a1d3c3c9074e30da224c3a708910fce8f883f316d9147e3078015029a076a21ecf310879133e117860b07923af2240c11b2a3511ce0bf8acc889305b4156443d845e182c8d18ac688630e9c961442b874a0ab4a2a818a884f08d4829416d874e105c0b68e5487e7172c5fa43ef87be1cec4c343e58e5a417a1e6d4c90dda1ce4a6e820f26250ee61de82350bbe0ee21e5d26517521d4c32c43b980fe215c932875318f50ede1db803a86cf08841188366876f320c2538de08747214c8a243a183fe03821cfc5ff0bed0e7647b91fb0586037c989439781924a8212cc25909a600ea1b6c2bf0f190dae2b384d686d31bb447b4367a5ba0d221aec5370a6a1d921adc75b0eba1daa1a5cb031c4e2b921a4c6f50de603821a3c04b21c10b5639c92fb0ec21a6c102902a85730f84a13428b8b060dec8f34237a55e157430e9221046e20ca144c8930cbd04a60948ba084df1b7474e87d90e3a4e42133cee117ad098650780951725094e55d88410e1d06a68cb820d0c2623ac1fd41678dba45e4365871d043104a62e08b9281f717fc30e9221030e195a063c9d5138a17044e6407987c60692024cfab24e100462b191b0800300048468001002206a40248129068e1cf414990350726080486683ef062e383c7518426809306a400080490e72094c1498e0f1d4601e43718909084d01e61298347018e1e5407d81a9000250141f2807902ce09849388367074216e20b3c34700020a4c0b3903480f3000414987391d46383c9e48011210648043a9826100f24d2403f906880f30124133807881f700042c192a901f5099e1308e0f16de0d1ca0280010e721cc42f2803b22b6493c5ae82d901f600b487684310a2d094e0008011104d031e0d4800100221cc406383470e7a0a4c1c987951c1e3a8c1298397219a098454182b884a71bb44a9421d8dda521c02b92ab057a0d6a063c011018e00020d4c01100020e7c063c8270251000606383a30001031e00083b9263e04a2000c0010352184406341a9843a00041db81a904a6099c1e59241066a4a2c392826f05dd09d636e8f1b1ee21122136c73b1635094e0d48001110e1e52115c62703464e0a10cc87f029105568cc8764803b386c01d4001876e0124000801d001a2c62000c001079a0edc3988219264e19143dc81552325086610c804925e207520b3c167056500061db8001003a0034000821d80922c620d5cbc117ba11dc5ac4145887a147a0a0c681073904d6145828f21a100060008145076e004409a940504ce0f2c920872103560af40a4814107e6410a0a4c6dd14ea3a720a0c049002208742f785a5026b4bc40008149076e00443ca81350352050412941a9843201240ea41358f2a000409a8149028a0edc00881a90dba3c6c3dc86d31d4e163416a836920360b0436587531c6106a602480110352087613a81d596222c2c0dfc6a7162906a63ca80010292012400881a9043201e20d4c61d0bfe20dc0df85f70e3e10aa0cccfc7176502d62ef8a4e80fb1cec5658de512fa03842ba951880030edc96a801100fa0864900800108e602d49788141911e087205ac3b7263e01f47078473166a0edc90092d5043200048418753125602d439d8049002201e41448141224a2f0c84481d4828301fc7078b3521061d4c90082610e760d1c96a804900221cc40a082990332062c8d6815d071607547068896833342240b88b5b12c64bb48d484d3021238820a0c2611c1e1cec1a38ea3277a07542c683e722920244a714001a1061d4c707873b068e00043d78b85179900060cc90830ea648041308e0f068e004439880010c7a031481d407d876e4c7c0d4821900fa0edc96a804900221de403c807f02821e54115826d06960dac1a48753224a4b9449581d516e62d6c0149119092204243a5434b84da1c941ae8c2886930044024807d043206a41db877900f201fc0a08795045609b41308a8325aa0dac3a9892b16d6062c92f85fb12c21202144cb4316721a9c59f422ba5aa0044398836d0e4e1c84392834906961da423786e7055a13ac0b1911f27aa)) (q (ReplayFast.packedGroup 6 0xfcc1c38ebf206e01fc83e862d09a906a605982570d66405c61280b304ae1aa480b85bf0d6e00ec1aa87ed109a19dc21b81a911aa19ac4b082a709a906a62df9073245a305a06ac0b300861adc06a825703521adc01d86b3202e1ee42df83550fda213433b8437245a306c6ff94e883531adc01d86b30d5227841aa8f590fda24ec426932b0c2d0356059813d0166095c80b85bf0076440c7cd86df0ade3ff2021c0d507ea010c14a8252808703541fa86b70d6602cc35481a926f63cac3dc8a970c0e37fc2ea947d043a010c1218278835302cc09e857a81ab1adc35486b30166095c0d480d5045a00ec13d82d51662405c2e48b2685ab25c48048b2f1cb62c9213dc4191542222c1aa947d04f64b6a116c6b70d521acc1168b4504ae1d0480b8b411dbe091401d8b471d7e2cb2116c6a916821acc09e8b4481ab06a435b86b301aa00ec11682d484f71f9c13d83d30fe50b5619780b304ae405c2df8c250dda19a4a3e82d5048616042e7422d8d6e035401d832f0d521acc11b8b0e81ab06a435486b30166095c06a822d202e30ac2e48c04845b2d4c58940d58d661adc58b80d5007506a635b86a90d6606a45228a43147e0fb414a41a98d6606a41978a3883531aa43598852827b3c441f68fbb0db60a648854123a276511206ac33f220502ce06a91cd01662b4206ac0010166473409e86530626048c60489d1182608342e491e51cc6035443583d30c26211c3ec897f181d048e0918313239a02cc329813d0d1a399c0d4822d106e4ad43a1812b10ca21ac90b83bb1042211c21b84b70bb600ec35c87eb183d08b605991cd161906a67728bd917964ab43a1820d100a21ac42381a912fe1c92091c313239a048c0598653027a08b453e899509f6172406a886b151a29e430988470c02219c4bf8a88862747340598aea827b02cc8e6813d161a2bd44b887410bfe187402b85ef0bbe458c63d86570692224c3b2831306123d0209ec68d0d3e048c8e680b30fbe399c4b8813d10c61b748048f9b00761ac4606413d92e218d46118bd9247a26845ba8fbb229e04f23efd1cd0166048c5fe87df17f21ab45fb80570c3a2fa23efc86317d11a7e8e680b314691a3605991cd134d194e09191cd01662ad22c0cebf0ca513ee53791e514f908b653e8995210a08b42c08a88845b29f45318995210a50e4116861307a61f64546428b88ee402a059c11d051600043a080b309f61acc35b8baf173e296c4dd803b1cca2e1c5da947d051a3afc5cc44fb82460a2c0598001239a1acc35486b70076094c2f9868d09f61f7c57b869f162e3afc37695168fbf287c513947d051a3afc50844fb8d66409c27d8e528d1b048c35982530be61a347ac8ae28d1b270c71b8f728be71acc58044fba04e16fc1628f5d111d094e359937b15022664522820d152e29cc2e480d5045a184c1e994ba8167048c14580b3000225c435486b704a60dbc27d900911aa2e744dc8319041a1a0477444fb937a2e8c5a68b950bb6172495a90f717350dbe52c900914bd094e58f9009163902ce35b86a912e2048c14582950076094c1b786db20124cd405989ff2a2e2bec4d68b051cca3afc57340b3858a3f2c05987f1111e21b44eb91e5139d0dbe354836f16261b7446a870b06320cd42a2898f142625a42e48a0c86df1adc01d86a9058a3f2c813836f0fda16fc43f888f104a19ac25b89d300fe10dc2769112896f1b74335870b09b613ea129c12304a6402455c4253968226bc25b86dd058a094c44744b79682191450042958d6e1aa44b88001007617cc14a84b7201223544cb8a7f0632083479a8a70896f1bf40008a85119a26744648a93041a1b6c53b807f0bb603542e48c831bf608b477480ef096d0a56354897100020a5436e900911aa1c2c835899714fe0c642a28968852b29ac22082948be70004524900914850a2e2f980010d1a1f7c3598a5b0d6626ec4198b870e5e2ed41458b989067399c5c847df8d1a000435b803b0d66048c3dc872f0c0e17544198b171bfe4b6c145947d0cbe0f4c595827b04121f7a419c72f0d662abc1458aa68f731acc3dc883317c61bb439c820f178d20ce7ac89e90dda4beca2c8613139611c42e2883a8f73299c220943b14e51a368e6869e8c2f17549168c148bf72ec420c8b488be71adc2f983ed007517ce354868d0dba2c4a2bdc0011526294420cc6dd1f35048e2f98123077a47342fd82b90af60f1c1988e130dca10641f188330dee4bec3128af48af717cc091889f0e720ef415c87b91312185a091c11d239a17ec091857b106f2bf42e48aea8af71d048e688370bf60ef4000857b150e2e9c4ec85ef06de4ad46da8c9d025a176c50345fb8be6048c8e68741118a16fc47585fb074a0a4c1ef92f30b3e3954101935116a2194c31545fb918a048c4958331203a00ec2e585fa925717cc47588c50b7e227c44483bd0e7201fc96b8b5f21ba2ea4a5d48eb906e17cc000811d0d661aa41b7832f143e2a3c5d6888f13c123164628837877a20da462c5f300024734359832f112e015ca2c861308e220ec57748978d521acc5439027143d17ce8e685f3077a1ee441b80b31756327243fc6a913ca223c51145f38be621fc2e48af2911f096c649487f82462c122f9c6b30d521adc429857b007617cc9b2485380022a5c5a98a92906f0f1c1988f5e8f1b) (ReplayFast.packedGroup 6 0x4c4c214858305ba22ac09284890ca215e408581050c021cf4112873f04c621d43a28150800714ac00141258e524164092895c85bb024433182dd044a466c17188a885bb14c48bd93130be2473402982dd086e198c7ce822501221cb40fc82030c3e4ae426584c907621b6c8f58c2f06c64cc41c8445995ce4be451e43918e7e41644ae811b03190d8e8f5943f0e5a0d3439487371c8e249c77a825707220d8c1e881d30256116408e93b088b30e1c1a543b181b6473433186cd1c8e49c2112c7d90dba14ec8bd870b0e1a4c4c313894281af19a4a3c86db1f76183c22c83b1066a1c44298822509ca035c28085d4844b1cbc20582250af1116636d8fbb1dbe47a423d84590496259c467833509921c4223dc47b0e3e33923dccc1d045a304a392c55f06b116be0b885af16a21c920f5c245058649cc0f5466b8dba3c6c33588d52396042c29887b90fbe22d438e90b51d391f7e18288c70c4e219c302927101651ee633591cb0a62235436e91b1013a00ac9e8479b82561d2a0e8d0571dc64dbc28940c9819603241f4400381de0bcc001400b8f4a202c2db852b00160742281c5030ea91e568ca8bd08efb005467f473d819645ca392d1ff16d11bee29b86fa8def009c00a82788ccf14dca6b463d8a76196a03ec45700f916ae30385d90efa224422785a6852b181c14a44318bbe08d421884270ea60f6c144459fa87e48c49ed8666871b1cb439d917b239a198c22d845304c60d3454d814f16ed051e09a892121a1040e2cf81028283446c9f18b8d0059040e88d833f24161c4c2d58ec702064f6c905911b071a3edc33181408207040c0a3461b8aee40422d5c663244d0e3636286c72755051e19f920b0e264e7c29b85ab1d0e04141c641038b0611748ae83bb22e218f40a381028b3f115c19f83df1c0a4bca271c59f25e60f7c271861a8d6b04d43cd44e3a096080c9fc90668207138c08146a58e7a0a4c40f917a8d3f14e449e45ab8b0618043318bcd06c216ac46e468d84f25114877468193be2a340968bd88cef23cc28a466d941604b44c946538dda1a92315d1010aed185e43b83df0c2e3b0c1a4461b8b3e18ac97946178c4e4bca13ec0cd09c2156413e4611952a1a9c54843fd80fe0a4c776891d067a0ff2306d0571d36145a2fdc6b50075155e5db844117c90ff633483fc8207183459b81028a3f1cec3484463852640d222ac9ed1701112e1ef859f159611164a380d887fb1cf41498cf70d390db61188ec284a7138474c42378c0e42c20a1c60f02860f3c8f494f319ca116439185871122118c1b640a5814a147a054c0a908aa4eda112c60f0286089210cc013004a11aca0540d18c1608a488a401b80360864068801b04f60cd497389192581034600d80d104331594444419d8e3e1c8c10c4107820e2ac2068c27b01a21adc982803a81a31adc01d801b033a16fc03f80d109ad06760ce888881a31c2ca3280d0833b09ec03f801b28ca0534129874310ca20b421b859315cd05361fe8e2281572d2c15b40a784f2091489a401f8ac6348200dc889003609ec1148eac80370534339827b0d6e00ec4b8801b0b7e007c85c401b84f6053405582c50d6e00ec0d7807f0036139c70392c10992067200dc27b00021adc01d807f260a053405583cf058a1acc4b881af046e1d0c43287e9014e3dac00d844b033b133c81840a794ce3aec540401b80fe02ac3bf80d71c2e4d4415f80a725824e242ab801b088a11540ce40a781560f3c27084e511fa2e2c053819d833a00b20a6c67304f61adc01d9305217219cc11680010d6e00ec44b8669029a139c9a791171696259c7a085970ede38920a6c0010ce6225c2a58afa803f007c30884510fee323c2ea814d0efe0afc44845d584be09a473e89f88af7436c777444b830e0604929422d800208b21f9c60527b2112a116c27b0d6e08b44c585df007508b613d83f304f6511c11686b304f609dc80f86b304f625c42ea9369077a089c1e4837d0dca15ec49b45d58ce6225a116c6b7045a09eca23827b0d6e1acc01d9305203e09ec359874310ca20b435b803b260a18448ac812b256a299c4ba8a728b031c7c30d457b8cd245ac3ad875d0af50ece24183b28af714fc34d44fb8c4a1bdc97d44cf9902217c65540a7827e029a25bc61109ce067c2fc446383b60b6c36886cd0a7a4f0221ec331045e3b6c6108b7d00ca236a1f9c33107db0f241de8c3686df133c21e81ac86270f8c1f0893712aa1c7473f4219843222d216ac349220d0a562ec865e84f71acc021827b052a19b4a6e84e715ed0a56487827b8d6e00ec021825304f61b6c231427b80861adc01d908704a71b7480342378d521acc60a422d926600ea0d4d2b3128904f682f83bd189d03562739504808719cc00080b304ae010c06a813d0d66405c11681a9173d08b6059804301aa04f4354822d0166095c3409016835317245c8413d81aa010c05982570e821acc35b81a9027a2ebc4dd803b202e20cc2df8b870c0e42cc11b8279043a2ed211bc245290a2ed209ec6b70d5204f42fd41a98d6e1acc06a804301661d040d48baf007608dc5da41a984ae1e5480b40d5808622dc35986a906de296a021c04301aa06a405982570d6e1acc3a09017045a00ec1aa87ed109a19dc21b87b320422fac2e48c0a845b095c80b85bf12e23b7c7dd9009048a))) (q (q (ReplayFast.packedGroup 6 0x12720f0c6851d2d02f6102833d077a02640b6842100c606bc19883f508fa204440987c7213202f40c7909703c63a141218e2e831f3a447ff82a1054e3f0498e8fb4817b0dcc05e90971d223ffc150868b1f8102f61b980bd03c60a1c7428e2f071639a20b6c22706fa226c045883e817f45241be40b7844e0ef41e4853f208a251a04cc06302ba0ef47428e8e80c7057411383bd035e0cc419e832b07ea01a40b68099042a01cc3c387c7031e08440f281e100c63e447f4808d230a226c29f8ffb1fe2110c121838b1f7d018e1de822702da085403987870f8e0fd40d7818f016e084405f81e103ca1e0440390a301320cc4430863500d20ef4121837300c618c429f8fe71f1e36a41c5838f024e518c7de90931fad063e1de822702ba3e841de822702da085403987830f1e06bc0c7926f04ca0b742a1894701163baa16ec227077a3e9a132c1af077a089c0b6821500e61e0c3c7818f24de09947cf8eeb0a7e022c4a3426580e61e0440582de8487058c8b080150ef1063e1de82271f4502660b6806902ba089c1de81af0316026407680e501e2063c7d68ef3011607144a38f6f0a7e150c7d48fb108424054453880c8133089c1de8069031605b40ae81af067a01cc3c0878310161e3c16e809904ca02340e289471136090c29f8fa1068e49bc7d1434785be3bc2132c09900e61e0c3c7878102ba089c0d78347069e0d6470e826486b33dbc9378ed8869f089c1de8fa0868f026403987810f62089c0b6815d035e022c4a3851b0a7e0d1c7b691771e890d1e19883bd00d2089c0c5813f067a02c40398781100e3e7c2789340813301cc3c387c7077a06bc1fa82111ca2078479f80730f0e1f1c0d783f51ca20b743c1878f0f02202c11383bd00d2062c0b6815d067a02340e28947113614fc7a680991dae3b5416fc42120290266017809909ea3d3a16ec3bd06f909967a3926f1da1090e7d78ef9005e49b47d842258dfe15420b6c227077a05b210ac0ed01e23e8a0c7c0ed01e23d1a0b6c3c92089057611383c9012214ec4a383bd2089051e04680d3014215f2081d3850cc64b741d28103239a24141c6892704c60d3c0ae8463028d040e0b6911b020505b696e80ab074a21dc27183670c2d040e1d292dd01560ea408186a50fc2198c0a3813521a205740af83db0e4e4f547e991bd0892253c20b8f1702da06944ae8fd10b5d035601688dd26e902ae10a83db07be0004a0d8ddd01564b74011801304f23b6c0698091011e3a648b492b101662422055c2351bba08541ee83db07be0e940c78225074e4a6c74c80ab0cb6150c319889b00f6043412180d51fba51dc2154243a2d249c415b40ab9d3214dc070807b0aea02ac5e94225842a0f744a3818f046a37741ed83df1d324304121418f846a08541ee83db07be0e94112929b2a6a09941c4838f071605740c7865f0cb605cc29d86330bda0ab40708365009604320c7c265042a0e3c1ee838907160f6c0c7853111c21ebca264265842a0f741128431046a0e9494d83a71bba0f6c1ef800104ca14c4470896d00f630e42ba818b0bb2544c91b8f7709de17dc39190230d69099632d853b0c660384273807b021a51dc0c54225842a0f741ef894709d62bea10ac3a51d96472410a8235084e1d4c19f832b12e2112c112815f128e090c74c896d0c79090e4ac85430cb508961d28e5527ee53ac09a41eb8cda27c20d1c35d0c4210320b0c3c902a31cb4814414b8cc21cd490c412583d6473208fd4670c5a195a08bc091023e10cc08b84ef019a03741ac4117823e1c4c19f8125022e041c1128511086602447f98335022e17ac39680011c7d04ee0888e56824b047c33e86c30e15045e331867d0cc610cc04881170ea6049409d40c7937e031a08bc11f257a047c0a584330a7a2d8ca3a921f0e5a4c9c08381250cf610dc1a38257044a0244000894b054e25f41528117040e08245828ae729ea16fc2c984591eae169208bc1f5022e1bba0a5c11f0e1504ee2fb858b1295049619f85f10bce473408f91eb0e161b0c16f86c70122089433d8425000204941018edf086e26041a382570e5a0f444a582a503a64fe4095811b02761cfc3a685bf08b1049629d809112f9041e08f80910e261c2c826853d0d8619ec33e931300a604942ff85f1020e196a092c14b073e098c541411f812214c4331917b239a0b749898425023e15bc2ba842905c622ac4b681a31295047e8bd91cd0a624c4c16e866301221bf4339811f287e15cc132812504861cdc88d895d02a2045c08c82e3157a081c0bc8161069b173c1a5412982522e220b0c4c90996124c7498f09023a1b020a8c71f0cc60d343cc8abd27aa15cc0a8940102c2117c38641518cc60542121d17b239a014c39680910cc60d342b987291536090c122891b02be235a123c24729b5049608f917b024a473416e85312626198ca1f805304ae1094112809122362a0c1f9896f15ce2bcc4d68b050b82392451e4363a4e61c32132c053252e3de413283f2824b047c331917b239a0b74112812504c612fc32884c90a624c4c048895d02a20b8c55e815b040e500439f81790e9905460d182e31579049614c82431e2250b208fd17b239a14c498982dd0cc610a41cc857911560414092824312ba046408f829b031504962988579021604149f8917b084a14c43968663239a) (ReplayFast.packedGroup 6 0x47dc227838c827f0d8c8e640fb8e6a41fc0a59372816b160c1dd8e070dae0714468407992f25372032c079000228cc03280b515fa0854117406580f2019405a8acf15f902d605a820e80cb173c58185bf00c902d62f980b5027e2bf407d8b0304f608cc13086a915fd098606b85ce846703ec581813f15fa0004519902713ee0cd446a8b04827f01e409f822fa9e22c0a09fc07911ea167c0008a33239a3dac3f8886d0b9e1d0a05ac11d16060ebc03cc079027e02d45818b4f0002405c51941f389164dbc332867a827f095c8e6813e80f301e458181f3000228cc10a813e83e707cc107c0b5160507ce56185cb15d104fe582813f264a2c0a09fc273158503ee7e28b0481ab1cd483f912925d653dc260842323ed02d69928b0480f31774032c74716090116022861d00ad011602280b50bc20192022c0b52442019430e85df008a03eca2d84b70b1d01160f980b524424abc1d892af03e602d491085ff00ca177c02292e30c3a0dec03c871f0bea17bc2ef83490ad6487a03cc0b524424abc06a836501c203fc30e837b041e403c0f989590bfe538c36384ed00f20bac17487510e52162c4fc4079816a01942ef800100f20f4409f8f36841f0dec0f9861d255e011405a92210bfe0194971820f0ec61c7c2fa88b90bbe0d242b5921f0bdd083e0f9861d255e011405a922112b2019406a80790eb20c5c0708973020a03fc3a883db056a3c840c541f38c3a1d944a9822e838f1abc01d41a784c2273206ac61d0bfe14c429b833a808b02d403285e10002035405a858f0bfe187403c886728e601942ec85df14aa1f3402240d58bfe035438f944f038e3a0a06ac0b5244217fc30e9473255e0d94107853701aa513ca5c81c7034e224c9c98e7b027f1cb42f740d5816a18743b180650bfe51cc03c92af0b1204fc0fe80d5223d04fe2c480b50c3a1d8c2ff947300ca01e495781f3019203560c0813f02d603520f9c5ff0c3a17e410780b5244214dc07d84e724a102d605a950112a6187456592af0bfe08a45608f1281f701e443140b5a55e187405a87630eca1c7ca2781f304660d2205ac233255e18742ff822f12ae0c5c4c687590a82195c05a80fb030a0072117c079041e1c7ca27925b2a16083a0aac87102a901e611a822f00f218749799221064e449c3b28ad507c2042c082835c864f187402b861d066e032c9108105064e4bcc1aec3bd10e90cde193822f00f22b5406c4327864e4884117861d0bfe1c24085858f24a10c9e910861d064e2df43b187650616042c1cf432787924884032822f00f2187495783e315aa0f844b9810b08b108be03c861d25e617fc06f80cd01ba08bc91085310ab20d7429b836f29c508be27d80dd01be187497985ff045e538c298853d0cae1d942028407030a21d203cc61d0bfe112419380790bea13ac2ff861d08920c9c03c85f5255e0f1c3aa87150ec60d94107898912521b1c19b922101fe0baa193c449078e187497992af087a22040cf843107c2112c4b9832708b3060436a444b8bfe160472040798e3e162c03c8762889317fca27871920bd10c65be835d064d10ae29f8b66884f12a42be80dd1c820d721ced28f0739052e5c6814a870700341c1440daa0e03b40728ef70b6e3b42090c76302421ca21edc18107562b121e6c8b111090ec62ba890a852b188c22b88a8817b02f451541258cca19fa083c1070e5a18243aa8569024a000419a833f239653641e841259ce6041e08386630cf617fc2dc91cd04d60492083d1cd0e5a1d5491582950e1a4b74389857508be198c171867b2206041c21493cb016e07f436c42958cc64b741d882951f3619ec2b781170dbe540c46085ff0cb60d0444d42958762198c96e91cd0cf6041c214923d16e223dc36f870911820a521d8cfbb23f6198c8e682a70e12103c7a986df0cc619ec899801c86c70d8c47b43a7955a1a9c554436faa620dbc1cfc71f0ad90da615c8368808704740214399879a45ea1b4c66106d249c433e439181221b421c7c02b003209e204dca8701350e3639a92eb26e641fca7b805322790e0e1c18315299d0e26304860b01650d9630e820f062e1d8a1accfcf0d12404a1a7c03d22ca204440a905d0f1619049e3434789ee02e217ec8691e321f7216fca610c510b76a81839c81e703cc88442d9893e00ea143c713054e19f2132c54301c10926253803a84870b341d14227897200ea112c523044908560e0901683c30a64882418f91862504a93416d9cba2a520a8c3cf02a105760e08354828f400c9098f5481a703b472640cf862a406c94840bf854a1d3205ec99f025a2a9205bc535049102861bf901a813718445454099810e0bf203acc6700563ce2031c33f06560cf41de822700c6124c04c815d079202dc03a82a1017a02840678543017e026c3b59151128e47e438f938d0c51033e195833102ba3a62050c493044e023401280cf01a652d447d80a108ce05fc16c40b780c6124c0a3853f295202da0a3c3bd067e0cac19e822700c6124c70d80998a6a02648fc950880c7089c1de83c9067a0cac19f80630826026610288991db6051a031c09900c6089c1de8e851c95026603183bd01323a1474680bda94602da04dc09b107d026604c8063077a06bc19e83f502da078423e80bd1022204c3e39099031e425c0f28e851d11078623881e10542)) (q (ReplayFast.packedGroup 6 0x8ec1208d9118ce049a087c2c50ede35e416582a51a7901763ea82c51b763684686805d1b060b2c17d8d4705760a641208d6680bb02040468df502160c1414f8d6700ba097428d81b903f60382060c081013206dc3cb87870f8e24b40f380e704261e043d28097058a00dc035805901820b34164831b21d6401430a9431021e04c409d812f048a41b46e4413b9afa05d466e41319a8205d466a412f848a1b1c8368dc0821f36ec6b786c71b59030604c81e7036e039c3cb87870f8e084c31c8097006e01ac1fa82c5018236c46c3876f1b7503060f381b701ce1e5c3c387c70426025c01b806b07f2200441c87f50ffe20b43ed8197013218e43c1878f129a24b484d8781107a428c3d283f5058a04fc09d810f0182370c3b78dc8821f02040db8037022204c409791410b2610e494640c181020b141bc9093059e08f48c580c10c3216f423b8479233e043c0dc83811e5d06e667a876f19dd04ee3d28d8b19f644ac6b5925b06e60e0409d8ce0827f0b141bb813b024e0a7c6ce817519c1049e6a68d5d0ede359a04cc08103ce06dc07387970f0e1f1c49687810f4a025c01b806b0f0a0b1402c852f01320d7484a830106060fe440087f506ee04ec09f81271ac205d466c41278372049c14f8d6a83730a7c6c5413f9a9e36946b78127849641b206bcfe11f4a3ca478482f3006e06dc43940b5a02e28d2052c6891fed022629a83a0810f1b7409f408594ba266c04a89f081073b1c4ce4081810a04740428127010224343ff808307f20f4c04389010dba3d8409f88ff0d5223e2043c085024e24341fa86ad104e23fa041c127010a0c6446a8901063a1acc44e938511f102060dd808101ae4cdc12b80830aaa23e2041c0d70102021404184510d6e237a041c0b511dd02063f4835501ae238c043889d010a208404080890106095c05980a509fa183c04285a7235e4e3a043c7db0106021c41781b9038223e206bc1cb039e238c04280d711f1072e0e5882104a2239a093c08511b2049c11688f904aa24349c2890111b20214356836911fd095604288d904aa00ec3588b5311fd0956042811d11b22d4c82a42518112020c90a41cf8fd200040ae88ae8397000447c88af0fd205720dcc083010e0b42093c11d010b241c12a80850f7641bc00081b9024e223445f91b3127d021600081b9024e0214041888d117e474c49f41b9837206ee00088ae83730afc46c81cb0376241c48681b9041a1eec3df87bd20de212c401835723660fec09583d31c7a184c8cb85bf242e239a0ddc907121a01140e580850106073c3f787bd23a62b748c181ba839f01141ab91b323062b720e5c883024f241c15f8463024e24320e4c5052445049e2348081010a021c0e4926b024e072c71e8fe328561b0c3638f89039e03244ab8f631dba021404386dd1e92165c7c38f7d0c72244c452831d12d5073e1f3808101c20dcc04280871dba3dfc45d80f901fa0e041bf88548397049c0e484690e661cac0e5825120ea021c0428f811dba3a7436181cf0b2e3d8c7be83f711b109460e48469024e072c3ae8087010a3e2c3668085010e19a447f89610d0a3e0a0e5d26b0e661cac3639075040a5204a31412783921ccc234872b03961b1c7f19075024e518a0e5c1c9039621bc04180871c7a50ac0fe83e9075a3bea0e4c4690e5611bc0e4847b08d2021404480871f0a0c3c74c8089010a021c7c2846908f641b412889671ef61bb447f87330e56021404487950d123e5a23dc46908de1ccc000872b010a0224043907508f63e147c9928f0d8a3a7412281cf0b2e3dd47b68f8d07ee2284459825b1cde245223dc46908de072e39581c98392072c3aa446f8e661cac0448083010e3bf4773847b1c7a41d409386c508dd11ee0418089010e3bf4773925b075a3c12234c3cf0e564c9c4774467840a066a231c8ef008a2432225c5e124890afe486908b120d02962c385830b0a0afc052802c870f1adc01d814384f60e1c00d80430d52050c11689fb104e27fa0a1c3cf27be050a1c3c38700361aa4339874115b2418c78e8ad2870f1acc354897108960e1c5738ae11e3a2b8a225caf315da40245774387a4c617148f940438086035e08e801a8087010c22586a9162601941c3844b01ae118c8f280d70d663012231c001089621943f486b31f962a5a129c0df04a50e1e000844b070e409c51e844b858a1d04225846304b60474359801b0cd6405c3d9806508c6096c80b85c908960b1408e801b0cd61adc01d827b0d6653cc5f5446388960004162811d0d66006c3358a3888b31534517444b823a08b2224c11d04f510f642e8416857f00ac33882bf085d10c61aa8a38885f1b34a3886d0880b3f7c7f383f71f3d099665e875483f307e413243db8b0643ea1d9c0cb21c9017602e945e8763300488943af891a123c015842e873f27940968bde80bf230402f438d8d5600ea1bdc91f13b90dbe75989c713c50d963598b108667188c199941486c7242c070876106121c3a1aec1e70a5e216a1add21b0b250b7e27382df23a10cee39a87450fc2386a079c1e501e502961e780a484fb182413e4337a8f2235a193c0ff21510bb61e782ec85d3008425a42738efa1972126c69904990986391856684671c7c2ae422f8c460d6a051c4930145083e37186d2838b19bc1d9414ba1ea11a207dc0fb25d6) (q (ReplayFast.packedGroup 6 0x138496e81610a1202343118444811b019c3a08ac90576179404640b581160084048872d0cc6000439483510236483c91a824716f6138496e8741128a4acc2f28c38815745ec010409181160084396801300024734048866316f616ec3739059029e2b6a048c0ab002600848e6804901161cb4000866316f62b6c08186e68117022c39d83b900261c7c04580910042473438e8b7b243e181c2ec811f24750246045823500421c7433d802101164004a52809101b2008404580b52002529404886090e5a068c1538409089a252c3d48623020902d68e68020812318241f083e30eb6443a045c02101160f843ac88f724e24732046c64f1345022e010871d0026022c010917b0e82008438e923508ba2d442f2808d01221ce43f083b68123008496e801302020d9c11082d52575023638e8021012202348e682a9054e105a048c0210026022e04591cc811b008439c871d0e3e1d0491a87e122f6023422e85e4811b50343a08b51076d022e5bd804908662b6a012c1d926060772011c493024d0086009811d045a2bd2009c08d065e048c000801300424aa41e6402181d618940108013025603ac07d8023004a18943138947077a01ec1188141031500961ef836c804703ac313862501c204e40008123002604ac07d80450166095c1c78023004a1bd443b4025845a02d2011d2170bb6052c1dd4013824603ac313862501f60114000808d0166095c0098947077a00847ee838f0dee084c011893701c20d2489188770ec208b438f871d0d9a0b0434680b480470ef4372807b04621d44086841718e61d6c79782610f9e062a010c3bd078e384c372875b1205004e091808d016603ac31280fb008a00040118013004200940458091018a4aa413c81530afa11b417c84f3045a24d2046c15b011a023ca1a415b81d604e61de86250c4e251c273815b046224dc1a4813882b74a7420b83e10eba3a620a0c00102c61bdc15b412381d6018e03183ec81d703ac09183c90dc9048e09192cb126e25143b2871f16f20d22091c4eb0672537a075d2f3045a03ec022800102461d8c1f180eb0166095c0a0881d01690506091876307c603ac059825701f60114979822d00020f1c0a0412382b6384c0ad876501f61c7c8e880b3065e095c02292f3045a000402b838f1e660ef409188ab0169048e00086f7071e06947678397082e0a9c12c8c010246105c15385db09ad056e3ac950b000203ec38f91d10166095c02292f3045a2dc40a0d475016b3b9405a40fba70a0da48e6826301f601143a081410bca01fc1de811d270a227c482866316f650b427582b50f52189c1f1822120f1050607d872d22f6473433c815b0c06417c0a0911682b747348bd867912e203ec9c2814116f61b34276921f06ce0ef44a5807f217505061b48663239a01145bd84e7024347343318e6f010e0b0c5bd84a912c241f490f40fb81f645ec1b091cd2552098c09089f3242d048630091cd0b4619e422783e525520ef4131894b04560da40818b7b285a04842758947056a061420b40fb8e5a259206ac72d07a241ea05fc0bf29e2016a05fd4f101f60cfc00093850e5a02fc06a82a520fe4b1c0ad907b02824f641e8415b81f60354992800d067e0afa06ac0fb02b6446c196800d01aa0a5c1e182b282b70a9c1559188817f03ec991871d0cfa0a9c992938501f60cfc5b480bf26461c7433d833b0ede51ea05fc0bf243904160ad82070232062a07dc1070e26151499885bf03e601a4266810502fe4e7c3e483c3264a4c8c0c28b8d01f6131496e871f0e421c740a0867b05d210dc280850b0bea0b2420b840504aa164c4188817097a2da2164cb69085a305a0f9d33105921c4c261870d0a6e517497581f2859352541e182b507060ada15fd385022f0fac08b93b884a30d6434386851f9109061208a6d04a10aee2df849516a10a1e594820d17e509569928b2284a30904070890b0e1a0c243b040c383ca0bd407987c70185092e1d5839484831ba47a8918c847b19f408382a70de60a1a054c0db01be0f8437592ba80ef174c56e4055871201dc02a80a90165015636780548243198c131872d20da0f8c47b834906ce1d743ac807b03164efc090421385721bb4938948683f71cb4240408181020bf20e7c081211d01be040806e8397020470540c38102030a0e0c081103106ee2a1875d226106e60d887d6827f292c529413b87864c7c57d412795f6049c097813b18324b8401d413b95f6049c0978fc515f104be57b803b025e04c60438af4825f047420c8142824f049c9c2812f0d662bd2097cafb264a2be2093cafb264a00ec0938afb239a098c8bd866316f6114c16e412795ea1acc57c410f800228c2060c67b0cfa10dc12b835a8133098c2d54097812e0b2c1668d68812f34ac1648d2c80d71a5414b404b8096072202ec4b3007500de04c81e7036e039c3cb87870f8e084c31c8781100e1fe43ea803700d60fd43c28097058a01640cb80c1234e0174087812f027633ec09881270d8e365429384df0836108479c8d9082631fe417f825d07b204c4670413b8ff21dbc683829f1aba0bfc12e83d9037204c61b9925e825f079c07381b7012e1e5c3c0803700d60fd43c387c7042618e404c81970182469c02e82c51b621dbc6c3410f858a04bc3b7810f1b6104be6b582fb1e1e0f6415d852b06e6) (ReplayFast.packedGroup 6 0x2762558da6812304dc8fa87170e2a042c4ac93b3068902364b686ca811712e46e8407d80a242da03bc307054201dc1a280cd021653d203bc29f2176065403e82990e5a1cbc03b901b0efe022a03bc38b00ed01f639787310b1901de19a8077060e1d3c39687150e361cac397829f05260a641ca82ed02d604742f78db316220a243d986a704cd01de38a871b053e3b22012c13f00c9008e011807700fa009400f8001023a14a40328741011a2764732836e811b09ec51a407781220004043807d239a095c04686ad00ed01f608e8013104d008e08e8023002601f44e040238046198c9c2809d09ce02d204ec02500464e1496e866300fa47345bd84ed12964f643098091239a095c000901700ca28e422c8844812300942e7402380464e140484023804a04741c38af5004a027408e86630e5a00040118741003e45ec8e6945124e22b6c91a8b50813b0474331872d0002008c00f91cd22f6152c12b927128a22b6c91a8773011b405c51b4023803e000437a8023011a024447b82c1029d024608e8025070e2bd2046c0df2a2e0af4974809d25ce14643bf80530f89008e06f80cb00fa0094011857e80fb007c2944077a02e28e2030c5d100ed0096012811d008a049c24980130d721dcc4138c14804b018400f808d004a115c565801f1bca041c00083cf10fa038404f807c811b379402280130dba3a7478d80bb0ebe027431180c9031d009602288f108ae2b2c00f8de500c2182c02288ed043e038414a808d2532147c07e87510049023622b8acb04e9018608e80450046024413d801f0e820234651806104fa02ec000863f0182509205dc6090dba15a4865833306820d8a048c0010122198c0838045018228e45ab874310ca02ec5e34091a91e02360228091023a023400081071472030602280ab8d72049a046c27b0119024608e80450122035c062409184f601145e28045020e0e640484061823a011400f80ab1d3a379478d86dd0ebe188c117832900c2032c46140ab808a4e140098741043a008c2f7401f80f2007c022810e811b000453c401f811a01e438e87150156030481280d9042a16fc7ed801f08a639e487c93b681b31cec03c80450156030400d8af4818302ac0468079008a030406bc5d1024d0316a2480b281830304055808d00f2011480b874310ca20b40628b971c6a049a062c74310ca20b433a8592818302ac03c808d008a008c8e682571fb6405a05acb7b239902ae03c8733008a2be2046c079008a1ccc5e48079011a041c02287390123008c5aa87730d722f6a046c079008a1ccc5e4808d111201e40228022811b01e40228bc480f30234048873b070e2b7c04680ab00f20852055c08d01221cec1c387390002298c53280870d5a28e2048c08d0156024437e87390f81024639d808d070e02440008a39010e28d2048c079011a1cec1c380910e8621943f4882d015602d406280c106a903165cb8e35025d030612b80b300261c5499383cf0cd502d6046873b070e2c22048c73b011a0e1c03c80b50e3a00040488087147247b405dc7e9105a164c75883548123024457a40b58e76023404883870e7202ac3568c0c815701e404687430b2a2192046c0ab01220234399873b153d0236032873315ca023403c871d018202ec39980b5018a02ac39c8b110e761c7438f86dd116a1b2c80d896109da13ac06b849300fe4cd446a8475066a231c02c81df0c4e2de43ec8fcd1eca08040fb8615081a4f4403980170f0211b40e08ad704fe11046aa40d78e661ce41c68b1081771ccc05a808d018a02ac39c8b1100f21c7436e86cb12c202ec2f284650076051414540bb8e3a1b7436584eb116a1cec39c87330e3e415499a88d523962ce4463854501762de44ee40c5818a1ccc39c81d4818b45ec39c873b0e6601e40628b8917c2153406b91cd04c650b438e8e4701562c4422d80d909821324128875707e623942d040d9a39a098ca1680d9097e35843448de081b315346f740d78bca06ac3f0861a818b22b403c8593106a1fc40ae808c816b0234055873300f22f0405a873312b61c7438f80c518061b7436584eb11aa25f47168b79139903162c987331726153439c8b110e3e20c4416882510861a9c42484ff117a25fc5fd84db0c2647ec9c38759139a069c7098286816b2e4c21b844122f62fea055c7330e722c4405586ab024d02ae39987391622304409386af010e3062048c71d0e3e4d3c3ab91d0811b1ccc0008a3a8117397c00b802b043501e6399834b0e6601e43d987390d5a2bb42e2846080f31cec03c8387010e3b9203cc7330695015e1c783b0809311540944015802a08c402b82b900f100561de801480432c2c12d8a3a802b0054081911b285a0d9c11891fb00420ad4195840712f21d92010c01506ce23dc11a91cd0cc6391c0c281770242485c0244015865e4c7c0098b0b263e004c0df8b10802700849c28021020600848e6802104c6024473b802125ba005452080910042198c5bd84e125ba022c00981a9004209c404586630122058400081fb018a2dea009c01301220084396808b0cc609c491a814f06d2058400081fb0ed22dec3a083f50576179405585070a120234201840107fe353c7ec80d6802b0084048808b0e5a198c000872906a2046c907801516f602d4062c67b0042004c045814f11ee1d743318091246a))))) (q (q (q (ReplayFast.packedGroup 6 0x6439881530836074434180f11ae6330c68186970226003c6a940ad812200dc82b874f00d218342f485132286024c3968731071e02b2078c09101d700dc062d057239d01a6396872f006e11940488069007603141af84b901b302f46e840c5806e024482b8fbb06e1024601b803b00ee1cb4397803708ca13c4023803b0972129c6ed850d0746328203bc06901ad011e01b803b0e5a1c5c38a872f0e620b14023838f054e438c14c91e3091a035a023c2c5006e01dc02380c501b2450ca2e8ee3003202b462d8c77006e00ec395872f095e32042f293bb01220ef463840ad806e03648a180191dc6517401d80df09661cbc01b872b007612ec07185e50caa192c0858c9f1a3a375405693bb03ce06bca34809081c712cc6e940df806a00cc69a40d9818a00dc01d80cd140a035e06b82e518f1035e24c84a718ed033665084a718b5031615082ab011e031464d80410391031638a87170d4200dc396872b0bde1c24365408f85560a8402f80370e2e1c543a8914320ae14cc771802b0d3a0c2c384876f1f323d0c9e89168808f023c023808d855636ba023c08f00ee011c16280370076023463f80a3894e376a047c077008e0b1401b803b0116175c046c0fd006e1d3c82b85e90a2602c455d8019229600dc01d872b0e5e4bd42f283b4811700dc3a793c50116415c2f4851281170aac6d4803705b1011e01b803b0e9e1cb43978ca70116327c232860d0a2a328421284a108d6011c62d408b806e10d203bc07701260b1401b803b0e9e1cb4397808f011a027c3068465014602f40458c76817b12cc05dc4ab18fd028e396872f006e1d3c04982c500ee023c046809f0c1a1194182803b0e2e1c543a8872b05420aac6d384af0956028c0a28ded23c602cc0bf84870e95027e01d874f0e5a1cbc6ed84ab0972372c04f8c78811b00dc01d872d0e2e1c54395872f017602346e584b3095e31e46ef82a10bca1a842f79047014502ee182805f006e1d3c306905710b23b8c7dd945a811f00dc01d84a7012600dc01d874f0e5a1cbc24c849f011e374463f809f88ca1df44bb80470ced023e01b803b0946126423880930e9e1cb438b87150ea21cac3978731011a31dc69a8dd3054217940bf86550d42354c66181dd1a3a1a240db8774811b00dc397897727a101de049803700761d3c39687170e5e01dc232860d011a129c4bb808f008e09ca047cc6d059631a203bc093006e00ec3a78077011e183424c808c811f00dc38b808f011a415c368408f806e00ec24b849b058a1d3c39687510e561cbc0a280b3011e0b2c69f847318d1023e3a787511af611cc636408d9a6e0b2c6ba40779a6a0b2c6b94037806e017e0478717072101567728266806f1c5c01b80cd01ba1a7c39780bb0046015401b80dd019a037c04f807f0e9e1cb438b87150ea232fc04680bd25220d1403b82d705a6017c26980c50a2a447405981ad2715031626980bd00ee1d3c39687510e5e13a427088d3223a076c059405f81ba033406f871700bd02ee01b80bb017b1c5c7b440bb8e2a1cac03b917d1839023606e80cd0e4901de38b87150e361c6427589b480ab00dc06e80cd01be1c5c02a907d00bf2564046405581ba033438b869e806f027c38b803725ee177c49c8e710e5e017c01180370bbe24e403f874f0e2e1c5438d8751064a2e2c11185531d5a080c0ff8193031a0a7c15280b300aa0764099922f250200b49a2929080bf00dc2ef893925ee027c3a7805f064a2e2c5de82231d822bea02fc7150e5646644388761163100de04f807f0e2a03144be8b8b00ee184c01b80bb00be05540858065188e18e462a4037806e1cbc2e740378e5e008c18c872d0e2e04741c38b3b17b2165c8fe8ee9188200dc6214077818a1cbc03b80230c62316203bc09f018a02ec03b92690756313a03bc71500be03145c5897d013e1d3c396871b0ea21cac3988761061602f41d58393072a3f940f0807702d6026c4a88a211a5e09944a480cb84b62fb205ec0c50e2a1d844ac807f189e0a7c05e8175019502f603f80c517161cac04f897d0e621c5402f876112b221c40718c4f053e03f4185872f0926035c0958949136202f40b68c511c2a01cc3c1878f0256490c1eb83d500de03ac12e8cd119da036464540eb9a22356c64a80d98a8e253206bc07f018a2e2c04f897d0e2a1d8443880e3189e0a7c06b8cb1196e317412e8cc081af01fc06287150ec22564627829f0302032ea3e94f4818b027c3a787150e361cac38c80db018a0eac0af826d072a04743cf8c1c818b124c3a78719018a08140fe85f7024d031639780c500460e1c3968b0c818b1c5439580bb0ec6189c57c40c18e5a1cac58540bb8e562c6205ac72d0e5630741c38c12813f1d441de809f128e088420983dd079602d204fc3bd06620cfc03f87170ea21cac04f83ef07fa04740628b111b521a2409a8d4e813f037419e833106560cfc3a7872d0e2a1c6404f80c5017625644b688950ebe0302062c74f0e5a1c5438c8961085614fc060c5f51d7102ee63884931b5e3fbc3c5882b0f0203c406e8da909a602ec013893102c613c46718225001636e42a18db681771cb439894451cbd027e06e874f0e2e1c5438c84850d4242b42a18e951f2a17d404f40b5877a0cf43a787150ea21c644a389030442104c89881fd0bee027e396872b0f71) (ReplayFast.packedGroup 6 0x1c543a8804709aa14cc01e869d0de2013c58681430ece09ea027d25f1e02063201ec72f004600f2023c72b0e5a1c5c38a87310b7e130c35090170135003e62783ab005a003c004800709261cb438b87150e561cc402384c302ea061c350809b12a22c44096808b011a3852023c72b0e5e2b9400384d50a66313c016800f001204ac4b8872b008e013c034c0691621022e396872b074d01a63958b150d4e0302027c3d30e2e1c54395869d16321d3c38a87510df21d8c3a588fd01fe02240eb4047808e1cb4395837b0d1e27aa023c72b0e6206bc0968bed0c221a3c54c402d8536313a007cc4f053600244b88007189e003c0ba802d008e25441d5804f222600a4797404f9b7a16446e2404782de05d401b874f0e2e1c543a8869d0756497c98480471b1236f46e28d1b1a0203bc0d887a0808f497c249874f0e5a1cac397873104023cbc18b90df0dee0a2407f82c5011606d4063402d82de05d44b8874f0e5a1c5c38a87510e561cbc63b8c6518ea32041c082010b220dbc34e925f062e4c2463182890362031a007c009000e003c0958971092600dc6a58d5318d6335c6a891ab0f02202c01689510b22357c2618d57001610746b191491ac900b638b871500d1003e004812b12e2001c38b8715005a339c034803719be317c0188ce919ce124c3958951001e16442618ceb0d122c449528046805b00244b880070926313c2a280370e5a1cac398804f1b1231d46de91ab00621e043d290a3011e026c4a8812d0b22371426181871b7e346c01680031b9a2114588408f82561c5c38a86830d421a7474084c31ae237140c683111c2204240fc8dc6809f00240958971000e1c5c38a804f00d31a8434e84c31f65013e00480070e5a1cac397800f098600b4588802302f500b63448c52801f04ac4b8871709aa0634299810912ae232c366400992e2001c2498c4f006e0a6c0048109030e05e40b784d518ba32ec65b8cb10a6603bc8d5825d0f02330485189571196333c84f8cb88013313c004829b000e003c016804f0e5a0a6c3988493006e1cbc8898029071e0b1403481691eee06bc628808d18de31ac632831f18bd023601b808d19be34540f68d4a811b03bc8d587870f8e03cc668825d1a2101a672182032349013e01b818102ea317465d8cb71982245c658402d801e313c004829b000e1c543b1803d030200b462e403d89aa0714889400f8012313c01e8c5d0302003c627803d18ba060400480072292013a01ecc4f00120a6c0038493006e00f48a4804f098606046628cbb196e333c0778442809f1c5c26a89610d9500f662780090536001c007802d806e130c0c08cc5197632dc0018ccc801f313c39683ab077a001c3a7872f0e62135488986590a662584014838f1e5e06347bb9389019215f2004c971000e313c01b874f0e5a1c5c38a872b0e5e003c261829b0d3a31140b48179001231bc6cd8cdf1a2a352c076825d1b1200b432c804f1b3d00266278007001e130c14d8c4502f205a438b87150d3a1a0c4b8874f0e5a1cac39780091902317c632803d005a1964642804f8f66015431b85b30d662fca01ecc6518d6317c01b87150e361d44395872f073631d420a8b2106ea056455985c5154500b63a78317040a0a240dd4009989e001c249800f0986120c14d8c4502f205a402787170e2a1a7434189710e9e1c648d58781214600f40348009048a00b408c86c70dda380a045cd25099e32ac0d98d08801303bc01b875105d635ec6a48cdb1a2603fc141825d03c600246b88157113616cc6bf40699d02312a01ec04f0e5a1cc413c823b0506312a007c7170e2a49f2003c03b01ae01a42998c4f007600dc39687510e561cbc25985ef095e022c14d8683190231ac0ba8c5f07564fb40c383bd18ba319408887ab03c631d418b800f2a2215fc2bb83f101fe008c0038b61087e2fb2007c03d0e5a1cc431a91bb20ae106c1c78c7d001e0d1c63682db18b501a66278c7701160ef4034408b8e5a1c5c38a872b0bde0a6c34e4069807612ec6e9829b02ea33a401b8d8d1aa60bcc01d84bb1ba6016407783ab27da061c12e8cc31a3a36f43cb8c610f02375482b90051b9d019e396872f084a1404236405f8e5a1cbc25f90b6808f0bcc78585c6806f1d3c3968731006e00ec02f8069008e0c2c056808b0a8246ec89f806718ee02f442c870928b6183404682b305c20e3a046c03700d2019c01d808b008e150489f8c77095e32043a780bd0e120c2c02f885928b6183408580ad18d646ec20d92750d060a940c083bd02ea31a462e887118be00fc16b8111001e31b2033c047006e022c8dd841b003200a42a0913f24ea1a0c82b80ad06161d3c38a87510e5e1cc415382ab011a023c3848f990f5e4e24306815305ae45a402280671b4e353c6b68d2f19fa099401f8bba811b0aac6d78037008e022c1558541227e027401d408b815a011c03480370e5a1c5c38a872b0d4217bc19a8709011a31e46ed82a70116027a046c047006e1cb439585ef0e1201a401d849f011a31fa056c0690159011e0348047015b0a8414f8c70808f02b401b872d0e56011c1b885ee808f02b4023803700761cb439585ef0c8e0cd458886b7142d02b607590ac8123415c3654069806e00ec2598091006e415c3a780690c1a17a4289914300521c64056938905ae530c17080df0e5e)) (q (ReplayFast.packedGroup 6 0xb9c512935d012e34d40cc85050da1019e38b872f004604740679514807b001c395805f007a312202fc6a706c9013601b803e807b001c01b80910926001400480ef00da1e043ea823f007a00fe2ce901a807b1cb4395872f1b020c5437d80231615005e0088c56800b0244249801112e2001c01b84bf007a02b401f8d3f1902366c6ef80330b8e1e04405804d1bd210847578017202a1a0c4518df922920012026c0371b3634fc39687510e5e1094555850100ce471c1778cab008f02cc06640178122124c008803f190200dc6cd80071a7e00cc2e38781101612fc6ef803d08423abc80a8683002e37e201fc091097e00f40568971006e027c023804d126200fc02f80ed1a2a228c0458d9e807f1d44003803f012212fc0088bef035e03fc0268931008e027c01e80ad092625c405c80330b8e02143c387c7016e02246f187a3125a347c01b816f056d022629a80890ece15f205bc1af01fe073468f91d9125a36fc05b8de2817303bc0d780ff00b212fc056849312e234dc2928085006232d40e68d0f2356030c3c38d330f8e02dc4968d42807f01344988047013e001c04884bf007a02b401f805f017234dc648802f010902e601b875105de1cb4397911d126202b4249872b0e6200cc2e387830f1e021465082cd0fa606bc5b280b303d63312042c037018e3aba02fc007007a02b40488493006e363c696803313063d9c2da868319be0e1414b404d808e027c0038091097e00f40568493002225c401b872d0e561cbc27885630a1a0dac01f81df009a363c69680331ece1ecc3538054809b00fc0268d3719221494017806f1d5e260c17b82f50d0616c46a28d332292350a026c0330b8e1e043c188070f1e00e423f8ca0808f027c0488493000e00dc02384f10a02143469c8d9300be3292023c09f000e024425f803d015a124c0088971006e1cb4397804701fe2fbc555804d035e376469c8d9308da00cc2e3841b0f021e1c40587c7202a37ac29b857d01c218d410f81df1c12348a023c72d0e5e447404f8007012212fc01e80ad092600dc3a8872b0e620bbc05c8b65016603240238d2d193232ec4728085019607aa023d243000e00dc3a882ef007a0244249871501a63244023859d0d92406a069c007016602442498011006e1cac397873111ca021415b80cd198e32d40b788e903d605b40968d0f0b820c7406940cd8e5a1c54395872f0e621c1c16681eb14421b2465c40c9806e1d44177872b0e5e1cc469c8d93194a332416681ea817300fc01b81af00ce34e46c98ca5233a436c3e940678e9e1cb43a8872f084a019c8e380c8813f001c01e80ad0e9e1cb43a8872f013e31f42128aab0a02019c8e380b90193269449281dc815b0c54064409f813e00dc6378091002212fc05689710e9e033407f8bef140a15f407081af058a18d410f8c650cb2085c1028c74819b027c4988091097e31e40038c69006e31bc01e849318b602e40d787d30f22203c23e80c78d06167414b40b998d200dc6378c5b059a1d44177872d0e5e4474395873116ca02cc0f58c5c813f024425f8c79084214940038c69006e31bc278850d18b6137401c40918022001c01b872d0e2e1cac01d85ef0562024427880c5013e140428686cb0d2e033405c87ca818b12bc2598c80813f31dc25d8dd28123001c01b872b0e5a0ac42f7803b00221c5c39784650ee21a5c0484011800e00dc008803b0562027c06b872d0e5617bc34b80c4817300dc25383a31b1e0b3469b409f8e5a1cbc00884650a1a13c404f8007006e1cac15b82b10bde0a4401d89710302451c06685e50c6a23840ef80c7017231942538d1e818f33142538c5c8023001c01b87170e2a1c6c3a887190926130c01e80c701be005c00882e728b21b1c4da85df01c902d6634867518ed004624984c3007a031c06f80170e2e1c5438d871900221b24a2c89b50bbe0a4c05a40e58e563fd405a4011807a037c18a853712e2001c3a7875101ca45a4075809701fe0c9c7a481c901c2195400c915f033e0042075c72d01d628743598a2681d71cac51440e581be031c24984c3007a516400b4097806e025c64c8c91058e325a00bc315000e00dc39687170e2a1d44395872f0df60adc011876306fe406c14b82e70da2005c51081c9012e32640238c9081bf031c261872d0e2e1c54395869b0ebe05ea064c71701bd031e01e80070c96031c06440df861a1b32064c7170192259c36640c9806e1c5c3a882ef1e921b2a063c64b098600f403494590a6a1d3c38c876d05be18a2034c3150e561cbc37d802300d100f6003803c8183042446540ad8e2e14c429b86ca814f192c2f2409f8e561cbc32a85e4813b00dc6c78dbf1a3e4284650408f80761cbc03085cc811b12ec01d408b806e03bc01f8d8f015e16c44748cba80bf15ec01c404798b61c1c64b403f806e03bc0728c98807b00dc158400f84b6291a002cd3f190237146ef8d2501de0bd40f2806d00de1e2429685250fca37e46f480050d8e35ea004c0df18ee00fc63440078e5a1c5c38a872b0e62313c003805300be019c14d86a100122c4432380a70da20af416d8537086e2544398872d0e56026c3a787511e763a7c3cd837a8013313c003829b0e2a1c5c029805f0d42019c39780230e2e199c3654007801e1cbc0118c4f075600b4004812b12e2001c12b872d0e2e) (q (ReplayFast.packedGroup 6 0xd40028007097e00f40f887150ec61c6401b870d0aca124c37e874f0e5a1cbc39880ef05ea43cc03782c50a4e1b6c02b89611a7217d433a8c12807b1c543b1872f0ade159437e80370e5a1cac6cf8df71baa371c17a805521e6010c2ab4031800a00dc003870d097e15cc01780190dfa00f40188d9f1baa371c8dc87890fca21a40b78d26807b0e0494f90de8063001437e8007003200bc2b9856f006e1c34018803d02de346a01ec0050dfa001c00c802f0ae615bc01b870d006200f400c8005006e1c34249802f007e05bc68a403f806a07c407782f500de149c36d816f12c2348a01ec4bf02de3472018c4bf092600dc07680311b1a25c486f80731b7a515c3c44031806e011c6cd89712372437c3c494571b8900be00c8007000a00c46db803d1a2e00bc2b7803f1b66011e31b8064807f15cc01b8d8500b21bf4261870d1b5225c429590df0102368a017c019000e0014396872f007600fc3d3856908ca00ba01fc03b007a0064396872f1b6612c42528da71b5201f40ca403d800a001c00c8031007a05c46d9808d03ea04243a787170ea215bc2af823902ca48fc1719118807b00dc38b8751082254d41008109007a157c0608336807b00dca9a8751258605c45268db28073170c47440338486350a018cdb719c6006400380330b6616dc6d98da90986517401840338032001c00287170e561cbc01980390b7e1f445a881930322124c2b98565015e326c77787810f4a07a467e82e3156100e60028007003200cc395872f1b66179426184c91b5201c46d340338e5a1cbc2b7856908ca00c601d802f8966369a00cc0070e9e1cac3978c850032317c0178c810b6623a462e803116a200e432c403191d23174002872d0e561cbc2b7805518e205e4632863717e60eac1c3402f990a006462f81ef000e00bc24984c3099231e463b85b70a564594408905d278e18bc62e402f8e561cbc2f2802f0e5e001439585e50ac2463c82b8fba805f0014396872f0ade15a401d801b88ca035a00ccc71190a001c3a7872b0e5e05d40b781691902319432c8c5d0c6e23a456e85b10b222d4463c84bf18ed005e6e58dd1094231da003c005006e1c4a002c005000e006c3828c54800f00dc00382b5077a006462380051882006c019801907561cac01d872d0e5e00c40178c33086e066475689e7002e1a0c0a6402f806e001462082850036001c0198019005e0bcc03987890fca0c84395873114721cb4018884f186500c60028c41003600cc1d5803b0e5e008c3968c350d52005a017c037050a356c68883bd007a00c401a802f196e354c64a8181155601cc6af8d590f1618ec28e917e807b01b43c4878b0fca20ac43487ad1aa2358c1d58c611aca0bdc29180f70646082c0374019806e001c158872d0e560014019803b007a006461987311472095c1aa87ed030e213499584d880331cb43978023023a006461a403d806e001c15a403982f231c2019c007006e0ac4249872d0e5e00cc01c8c77000a31fc8718423093e31e201cc005017600ce00284b901b2001425c849301461cb43978007006e26a485b40118e5e1cb4232874f002100b6396872b0e5e2fb45eb401b806e3132008c5e90c19001e0038005006e1cb43958731005a365c04d80670066004400d825b058e30cc6bb831d20360e9459c4033800a36bc016c007005a006c624803700ce1cac39687310136096c61987051899006e00d800700660eac80d4033805a00dc003875105ce1cb439580671441006e0168037056d003e396872b0e62003c59c4009a37e34ea003c037189a1a0c002800700121c043828df30d2e36bc0028ddb094e00ec2698037050a1cb43a8829b002200cc8ce8f670f06379c3c784251556329c17780390fa613c40d7930f008d00263418007000a002414980178926005c35f86bb003309ec0688386802f1fec3c591aa802334ec14d8dae80131cb4397803b017a129c25c8ddb1ba242dc34b84650bd2014c6f984f1194e002469d4007800a1cb43978c7f0e0a001c01d80bd093e31dc63c84650bd242dc34b84f118b6014c6438c6900130bdc3ce40078526001463f87050d061cb43978007190200240118c350bbe0e1a004cc810926001463f8705006e1cb43a8872b0e621afc6198851101631c414d8c69016a4d7426082ef18f22aac23e8c7c800f25c4002874f0e561cbc2df84d7090a1ecca9092f705220382002c0370e5a1cac397800700220244002800918de320405a82b1002e40646438701218630ca00bc007006e00140048c6f016a0ac4396872b00ce30cc3808069190d00260088091000a135400380370012366c6968d8d0cea0ac400b80371a5a19d429984930e5a1d44395872f12c2124402a8d930032158c2b8841f1932013417380b0802f13544b8874f0e5a1c5c395872f2032120c14880551126158c2a986cb0c3e4cb2004c007006e0ac400b80910926001c002800901de01b43c48809002213544b8872d0e2e1cac397803d0d06406400d87011a8a375c33a86bd00aa158c36686cb016640dc18682291d81006e341849312e21c5c39787190d7e1aec80f82910526006c13d88930d9652e481b403d8122124c003800500121cb439587310136019c01e870105ee30cca25825b189100f60338091000a001c01b803d007e1cac3968c33006e1c5c3a8872f0e62) (ReplayFast.packedGroup 6 0x1a0c13d800b13b21ab4358809b174e28641aa9017012a1fbc2df87bd024e011490b8c1f025606f2005c66b000900261b9827b161a0dcc413837304f62c1a003c4510bb601fc85e400586e609ec5864003800a002c004800700061cb438b87150e5617bc151869c801300ec004800f094636a2007c03b001200442578da68013001c001872d0e2e1c543958009000a002c2f7869d054636ca005c007003100260048005000e42b401b870d0e5a1cac2f740098006131c82b91cf000f00146278003007606240be80071996128c2578cc50022330a003cc4f0006003c01b875100160bbc17380f90312005c004874f0e561cbc00d8007149a19644a08c7b17c9001e397872b0e5a2f5c01b8d3f16c219d438980071ba5006e6278003031200ec01c8c56801f0aa4001400b8006313c0be8189002e00ec00480370e5a1cac397801b0016286c505843f001e00e46e987b5000e1c4a007c74f196a332c661808f000e197a005c0170006313c0be874f0ea2006c3bb81d7077a0eac0048037001632d465d8cb3001e0b1c1fb8cb924b63302005c0170006313c0be874f0ea2006c3bb81d7077a0eac02080f90162062401d8009005e003c005802d011d002e01b8d9b00160b1c92d8d7a805f00ec69f802f005b23a469485c316c1006e0018c4f02fa062400b803b00121d3c3a8872b0e5e077400d8097006200b46878c911a7e06dc15788e8805b1d440018c4f02fa005c3a781dd001200b40c4801b00761cac397873104b60eac1de8a691336291c0da925b0072002a018c037196a32ec1668c88803700ec395872f0e62282c0f58ccb0b86283a00bcc4f0306000a004c0050011002e01b8dc51b360fdc69240098e5e008c396803b0d721adc5ba86db1869001e396872f180d001603f800380621c6c00d80050012001c2b7800300161c548cd82030736005a018c01b000a1c5474e401b8006001400480070ade00dc0dd870c803300dc386400b800a0024003856f00061c5c00580191772402480d88b48033002c0038017801200142b7872d0e562c640a18b0c8017001400480070ade15cc0018535006e1d3c38a871b051e1c340058019002e066a00cc74f000614d400280090ade15cc01b870d00161c5438d87190482005e101824a80171d7418b84668013002404680090b7e00ec00580c518ed002e0038009000a1cb4395872f08ca15a45a840098012002c64040098006002402e800b229a374a005c003000a00dc3d3864b0e25002601d872d0e5e006c01d80030e561cbc0048649001612b424d80a71bb5002e01d86490e5e000c39580a7002d002627880370e5a1cbc39882491bbe363c004850d19420e8c16282cd27f634da004c72f0e56179400280370e1e1cbc396874f043200ec001864d1a3e002c6ec84251556480c871810d19423314004889b036e0272005c6351bb6001401b8d8f01de1cb439784f10dfa136c28e904926c620a420d881a80070014396872b0e5e001c00c80030076002c018864908ca15a45a884a71bbd00c600580030076006401884bb01c500c6a2e8006805f293469f400b80061cbc396800b0e56001c0028e7508c9002e003802f0006002c01d8019000a12cc395872f0bca00c4019852f0a4e375c6e786db244900ce0c38d1d0ac215d401b8d8d00b21bf40198dd712e202046de831701c207f468181970302330a019c0371cb100c603b803a8017000c00c80371b3e00ec396872f094e12cc6f18dd50bd2108c2328caf21c613c40194003805e006400380050dfa00dc249803109921c340018d9f1baa46e44b887890fca06040c38ccd1a4e21a46e38317157a07f47148d0a800700dc38684c90986124c37e81750302061c01a91ab12e21e1c3c487e50db6000c6758cc51a3e21a46df8317157a07f40dc8d04800746ac3c487e50f0a1e0407780590a56000c0058cd719a2079c43482f119ce028466d4035806e36346c78cdf197614ac2db834e806300140038715007a15bc397872b0e5a015401a8763005e0eac1c38c1d005e00140038719006213541d5856512621cb4397911d0abe1d3c38b85f7041e0144171804e807b00d401884930032016401b8df71b3637146ef80ef05ea07c429581c10f0246aa01ac031000e00142af85730926006401b89710e1a437c4ab8317157a07f401e8cf11bee34946ef803521e100f601884d5000a001c2b2874f0e3217dc396872f223a15bc24980190e6206345b281af007a33cc6688ceb0c6e1edc5f3403d806e52247008cf91a1634148d5803580161e02018c493005e00640038005006e12fc3868031007a0c5c01a8ce91baa36346e981ef12e216cc0778abd02ae07f408a8d02806b00dc38683170e32157c2b785730e9e25c44ab8abd03be07f42fb80351b3e337c6cd8d150b6618dc5f340358aca1d3c38c85f7206e00d401b870d23721e043d2803f19e237dc6f48d090a4e42940e7837300ea357a01fc72f0ade1594396872b00aa012422083ab070e2f2201ec031000e12fc00285650ade00bc00c872d0e561cbc01e803f19ce36f46e285b300aa012422083ab070e2f0201fc031000a00dc003870d097e00bc00c803f19d23634077825d075601d46a9403f800a001c00c84bf006200f42b2856f006e1cb4395872f007e337c6cd85b300aa01242208bc1008f04741c3403f8032)))) (q (q (ReplayFast.packedGroup 6 0x4644002400fa59200160079385002a003c002845d0025003e0318003000a003c01285ef000a003c01280e8802b003c031400981b64202002c02b005a001402b806300c2003a002c01b000a011c0248009069a3922004c06306a6008412b801b00ca005402480050076003c00f94c700122d4403e937324b201c4309875f263600ba00dc01b00c5005600a8052805b01a40318005008e00ac024812d1e76244421b812d001e006c02280350a2e024c0de8064800b00540298063005a152c0078e7700e21a9c002948f09f200be00d806d069a1794040402d801e0544002804529ba017a015c00100cd00560018062802701148fd86630da20c44938867e801f00b400180010036014c033805700ca00540348031001e0834023400f802a01a400d80650002019c0018053005a015c02c854d0062082418e8013001e0014331802b1b32103c6d8402b8cc6006c0018577239a24145bd804b00e65432007c00300a6003c02f4015805a004c00a879300a10056001805300b2006c032854d005a015c0008015108216647ee80211a7900560168047005e0054001805300b2006c032854d002632a425483970aee0ef4639807f0066042c42b84c3005621d2019c003072e00546398577084e215c2ed801e806338ac3ff87e906aa095c12d8032805b4e14002805900360194001805300de017c39c866929ba5164a3e828d09b6021421b8441009200fc01685ad006200f2042c06d0026208c024803f0109018601a813c8077011c096804880674734002402f80ae025402c4019886a00ec7938ee31e49005e225801b002e00cc0008019025a00ba00bc0170036018200bc87b0256006c727940f002e0f6a042c02d0b51020e1df9050810301e46f0403b893200ea03ec54f007501e623b803a801717dc00540778bf2002a03ac5fd001501ae275800a809f067c00540418b16002a01bc31500d500ae39c86528007190c03a8645000600ac38e8528805722d461e86dd0d9613ac45a88871e36021c00d8245058200ac74e87d904de08cc03c862712fa477489d8076805722d416080270dba1b2c443802b0eb63e7401b402b8036433c03c86011156219c027927e8007191436e800300821c7445a86cb00fa020401591b1265a13bc38787d901ba49a2040c01b058641b471c87d880fb006c38580a91d6a46c2001cf1b0dba006c001833f0e1602a4646855b04ea0c4c1a14003a39619140b380010c5a000c1e8819d003645c400f81491c72433a03bc5a70b5a05fc0c082ac80eb3c7480d89c9052e093c45a40738342002a002c00516150086002802080e30014588406f800a54da036c00515e101a60028ab680cf001451d4063800a2c62030c00517c901660028ad680af00144fe4053800a2c52024c00515c9011e00289aa805f00144f5402d8c02002a00cc0051531004e0028908801311340924005805e004c00c802d023a00245678005153900be00c802f023a0022017c02f005a2bd4a798018805f2b3c00c4013823a00640048acf0026014a011c049001500660178019008e008c8e68257202e17145794053805a2c3200cc02d0031011e0298023000229ac3a18865005a16543c6403f8b06002a016c11d04f600b401f8386808b139c00540438bea002a016c045008600b4359801b162d01164ff8047008a27d2016c4490ce60474016935f070d0156302800a80a7008c0008c3e80a30f2413b83bd06fa018c372801f07c60f841a49530809f0f2401c404d93de04b450440038006140a024c00312c901060018690807f000c205403d8006093201cc0030ea900de00192948063000c08d40258ffa002a004c03d005a4b7401b93db13e609ac8bd8fb7004a16fc90b8008804b00040168037007e00c47db85770cc600e4a498257202e00946d840098cc6002201cc02d1f6e00e42df8743006200dc12b8001007621943f486b9086100e60168031007e15dc01b8039089e19e401d86a3088e010465f913e80831224349853923f500fe0168037007e4b7404c403f806e09c4016403da23600b201bd1cd005900d6301800a806300b43318e47005a00c401a80231d8e000401b92bd01aa002a01bd17b239a14049dc4031805a198c01a91cd0072014c89e842923f63eec01e83bd005a198c8e680350072014c2148fbb23f609ac89e803d081e1c4c01d802d020e00d4030874310d6211c43288210a8a00d4011802d020e3b1c01d8061006200dc4918064807b1b843318107007608f470d8f9910e900e68bd802c806f00d4011802d020e473412b803b00c2000480b8082806b00b49c2802d010e00d433191cd2302045a01ac02d1f6e00b404383bd020e482c95e833f0a6e4e7c42e8e868067000c9ca4031963e2acc50189b3166610ec2a494a6805b2224016402f80462b9a016cb0d007600b478e86b1160d00b601d86b91611006e022800a8033008c586401790f6080c2ec83bd258900460019030801704ec57c81270d6e2bec098800b15ed003ea3f8826801702ac57c4009885e0e741609270800f10fc01d400586e609ec55a8009000a002c01186830d62001c01d400b800a02cc00586dd1e360f1446a871d27a5002e0028023001602cc1b98001001209ec12b86830e8225c4356877301362ffc134825f202e172411b8c1e801702cc12b874106e6001401180010012) (ReplayFast.packedGroup 5 0xe7c41a8c3b0fe23f2c1aa8a2304ae3864a5580111d564ae422f401f801e00b401d801f004200c41c6402582160092025cfeb04923a2a024c02f0059008e613807d1875004e011807d002500260049228808b019403e8a8e807f415c8ab80428067098c0194005817e001201bc05b000900c62f18004805f1784002402d8e9a0012009c013165d00ae00983ea804b004c1a2402380262cf2010c0131675007e0098b408037177400240198026134200bc3c3000900360068004802700141df80052122004c00b8019038e00b401d85fb1861006600b8031005a00ec7864017800a00c401d8023003649142df87490e3a00ac21b8017003227a200bc02d005610dc017803b004a001400b8209003649142df807d0b36007a00bc0170026001c21b803b00562c32009c03b00262b9a00bc031002600ec00b8be3002e004c01d802d038e2f7a00bc0310076008c00b89e9003f00b401d8023038e279200bc005006e095c010802d002e0acc00f83af003900de00d92450b7e3912018c01f257900960e38c26803340bc72240178062006400b807d006e105c19f8024806f00c42a28019002e01f4011929d0eee00840168001002600dc80d82a1053a34c4389804d132100de010802d0076008c85f848f006e0cfc1959039219212743f189e0806f1c4c0124019800a00c4922817f005a006416c8f2326de3c92018c01f000a008c94e8777248a05cc0bf802d00760fd47938fa31e9e3c1c0f181b701ce08443e1878f129a13c44f28031038e009601d80230036004c5f1812d13d1005e00b803b0046006c0098add025a275a00fc005006e04249228655003e15fc29b8577004a094a01ece1f04923c9200fc005248a061400f4025800a491401b8655004a15da01bc03d003e001401b803d2666008c3bb928900621d4c0228516806f001401e9333017e000400994ad288a0cfc3a4800d21d200dc386403d805e00ec01185772a2200fc285850100421dec20b937d007900fe002803f0076012402387370c56042c21e4049806a15da023d07f000900fea8885770046143c7a480ff208200f68d0807680774c7c002403392ee4572018c00508960cfc497801e8037006c8488004805b21e4002401b800a21e400d4025806a3c5200dc01b004900ae00287490e3a19ea012c025005600b2017c44b000900b60008a97038e2a4a015c005000202fc5464025800a4914012800307821d2400f800d067e1c7c0c292bd2416105c94d8eff062e43240054025800a42442fd800507820014000931f152d007e002800d003d00861d48004803f001443c80828037422c0024015844e10d416c8ea08027)) (q (ReplayFast.packedGroup 4 0x441d7801302c6009c14b83b30039004e016802f003600c400880db2a220a5c6d88033295a0052008c00902e600b2005c48d091e00a406e816280130084007800b004a00440028049005a0064153829d030a1f8400f83b31b62004c6a780090a42008a00fc01900f600b4005802504e2061414e82a704c600440248d4f003e36c400485210026008e01180791e3e3d2c07a82810395008e024800b000a00ec01140138012184c0128019053a095c00880490016001401d800107a642fc89c849d028e004c0228c3b0e064502004c00b004a006414e803b000a01240158009093a008a015c02500320a746a7800b0076001402480a50045007e002803b0aee54448cd857f12da2e3482d80350082010a00cc019003a002c012826b000a01241d9801e8033002c012826b000a0ebc247801905690096005867d0e3a011a00fc02510e900460078aed001600ec002802d180a00c40e3400b80760084008800b071a2ff2005c02d00362b9c0108011001e002c0e38f0c8017013400f804900420194735812d002201e400780470e3e0e344bd89df00aa00fc01b80390016010c0e1804f00d600ac4be8404809b00840088001071a2a32010c0310059004601680310076003c024802d0b7e000461880651526261400d8bdf15da001c73585930bf6) (q (ReplayFast.packedGroup 2 0x2c01e801b000a000c0008bfd18621a0403c80131d1a01740254013801200b40b5817124be074c00881730036003c0028001295a119472f925312bd0046004802d006200bc00a9511261a00ec8cd83b30026497c00882b5021625b403a4015801200b4018800f0016004400e4013801e00b4004802f0062) (ReplayFast.packedGroup 1 0xb800d005a00c4002838d000a0044004802d02e605ac007800b007a006c001800115262f7c1cf80070026012a002c011001200b40b9816b001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32065 : (runProg 6 (evenMask 217) (s32065,get4 s32065 0) p32065).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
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
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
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
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [57, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5895 := (m.poolC false [15] [57, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [57, 60] 1 0 (by decide))
  have Z5911 := (m.poolC false [23] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [30] [57, 60] 1 0 (by decide))
  have Z5927 := (m.poolC false [34] [57, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [39] [57, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5943 := (m.poolC false [46] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6179 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6187 := (m.poolC false [10, 20] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6251 := (m.poolC false [12, 23] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6275 := (m.poolC false [12, 39] [60] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6291 := (m.poolC false [12, 54] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 23] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6475 := (m.poolC false [20, 39] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6479 := (m.poolC false [20, 43] [60] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 54] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6499 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6531 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6583 := (m.poolC false [30, 39] [60] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6599 := (m.poolC false [30, 54] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6687 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h54 h61 h64 h76 h84 h93 h107 h116 h117 h118 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s32065 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3616,(R Z7763 u28 28),(R u1 Z5 1)⟩,⟨(R u71 Z748 71),Z5242,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1634,(R Z5809 u107 107),Z1634,Z1634⟩,⟨(R u126 Z2380 126),Z6716,(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨Z194,Z4062,Z194,Z194⟩,⟨(R Z938 u20 20),Z5400,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1792,Z6014,Z1792,Z1792⟩,⟨(R (R Z2612 u116 116) u118 118),Z6832,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4411 u29 29) u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1148 7),(R (R Z5569 u29 29) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1951,Z6258,Z1951,Z1951⟩,⟨(R u52 Z2885 52),(R Z6993 u28 28),(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u76 Z588 76),Z4702,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1373,(R Z5708 u107 107),Z1373,Z1373⟩,⟨Z2082,Z6490,Z2082,Z2082⟩,⟨Z3351,Z7334,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3672,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u76 Z790 76),Z5305,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u1 Z1672 1),Z5841,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2435,Z6740,Z2435,Z2435⟩⟩,⟨⟨Z288,Z4203,Z288,Z288⟩,⟨(R u84 Z1002 84),Z5440,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1825,Z6074,Z1825,Z1825⟩,⟨(R Z2663 u116 116),Z6856,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4480 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1205 u20 20),Z5615,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1986 7),(R u61 Z6323 61),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2957 121),(R Z7118 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z632,(R (R Z4967 u29 29) u93 93),Z632,Z632⟩,⟨(R u76 Z1423 76),Z5736,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2173,(R u61 Z6531 61),Z2173,Z2173⟩,⟨Z3413,(R Z7447 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3757,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u1 Z823 1),Z5346,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1729,(R u61 Z5875 61),Z1729,Z1729⟩,⟨(R (R Z2478 u46 46) u64 64),Z6773,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),Z4290,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u117 Z1062 117),(R (R (R Z5524 u29 29) u45 45) u93 93),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1846,Z6134,Z1846,Z1846⟩,⟨(R u52 (R Z2692 u20 20) 52),(R Z6891 u28 28),(R u52 (R Z2692 u20 20) 52),(R u52 (R Z2692 u20 20) 52)⟩⟩,⟨⟨(R u76 Z478 76),Z4562,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u84 Z1227 84),(R Z5646 u63 63),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u71 Z2022 71),(R u61 Z6387 61),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3071,Z7181,Z3071,Z3071⟩⟩,⟨⟨Z680,Z5014,Z680,Z680⟩,⟨(R u76 Z1439 76),(R Z5759 u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2243,(R u61 Z6579 61),Z2243,Z2243⟩,⟨Z3469,(R Z7592 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3854,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z892 84),Z5375,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1757,(R u61 Z5963 61),Z1757,Z1757⟩,⟨(R u121 Z2535 121),Z6800,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4376 u29 29) u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1114,(R (R Z5546 u29 29) u93 93),Z1114,Z1114⟩,⟨(R u117 Z1900 117),(R u61 Z6191 61),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2855 117),Z6923,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨Z531,(R Z4626 u45 45),Z531,Z531⟩,⟨Z1322,(R Z5675 u107 107),Z1322,Z1322⟩,⟨Z2064,(R u61 Z6435 61),Z2064,Z2064⟩,⟨(R (R Z3259 u125 125) u128 128),Z7277,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z707 7),Z5048,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1588,Z5786,Z1588,Z1588⟩,⟨(R u76 Z2287 76),(R u61 Z6639 61),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3547,(R Z7693 u28 28),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3633,Z7798,(R u1 Z15 1)⟩,⟨Z758,Z5274,Z758,Z758⟩,⟨Z1643,(R Z5817 u45 45),Z1643,Z1643⟩,⟨(R u126 Z2388 126),(R Z6721 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4082,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z944 84),Z5405,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1813 u107 107),(R u61 Z6031 61),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u52 Z2623 52),(R Z6839 u28 28),(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4416 u29 29) u93 93),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1163 71),(R (R Z5574 u29 29) u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1957,Z6278,Z1957,Z1957⟩,⟨Z2914,(R Z6997 u28 28),Z2914,Z2914⟩⟩,⟨⟨(R u76 Z592 76),(R Z4726 u63 63),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1379,Z5715,Z1379,Z1379⟩,⟨(R u121 Z2126 121),Z6498,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3357,Z7340,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3690,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u76 Z797 76),(R Z5312 u63 63),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u65 Z1695 65),Z5850,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2448 u107 107),Z6744,(R Z2448 u107 107),(R Z2448 u107 107)⟩⟩,⟨⟨Z292,Z4246,Z292,Z292⟩,⟨(R u84 Z1010 84),Z5497,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1829,(R u61 Z6083 61),Z1829,Z1829⟩,⟨(R u52 Z2668 52),Z6860,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨Z436,Z4502,Z436,Z436⟩,⟨Z1212,(R Z5623 u107 107),Z1212,Z1212⟩,⟨(R u7 Z1993 7),(R u61 Z6347 61),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7133 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z4976 u29 29) u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1427,Z5741,Z1427,Z1427⟩,⟨Z2185,(R Z6542 u28 28),Z2185,Z2185⟩,⟨Z3425,Z7469,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3763,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z847 65),(R Z5351 u63 63),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1741,(R u61 Z5899 61),Z1741,Z1741⟩,⟨Z2482,Z6782,Z2482,Z2482⟩⟩,⟨⟨(R u71 Z320 71),(R Z4309 u63 63),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1079,(R (R Z5529 u29 29) u93 93),Z1079,Z1079⟩,⟨Z1855,Z6146,Z1855,Z1855⟩,⟨(R u117 Z2764 117),Z6895,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u76 Z482 76),Z4582,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u121 Z1270 121),Z5658,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2041,Z6402,Z2041,Z2041⟩,⟨(R (R Z3119 u116 116) u128 128),Z7220,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z686,(R Z5023 u107 107),Z686,Z686⟩,⟨(R u126 Z1542 126),(R Z5766 u45 45),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2248,(R u61 Z6599 61),Z2248,Z2248⟩,⟨Z3489,Z7613,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z141,Z3861,Z141,Z141⟩,⟨(R u84 Z902 84),Z5380,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1761,Z5974,Z1761,Z1761⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6808 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4384 u29 29) u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1125 u118 118),(R (R (R Z5552 u29 29) u93 93) u107 107),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u117 Z1909 117),Z6202,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2859,Z6928,Z2859,Z2859⟩⟩,⟨⟨(R u76 Z575 76),Z4654,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1336,(R (R Z5686 u45 45) u63 63),Z1336,Z1336⟩,⟨Z2070,Z6450,Z2070,Z2070⟩,⟨Z3317,Z7299,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z716 7),(R Z5055 u63 63),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1600 u93 93),(R (R Z5790 u45 45) u107 107),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2325,Z6658,Z2325,Z2325⟩,⟨Z3564,(R Z7735 u28 28),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3647,Z7823,(R u65 Z19 65)⟩,⟨(R Z779 u12 12),(R Z5289 u45 45),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1654 u128 128),(R Z5826 u45 45),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u126 Z2394 126),Z6726,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4102,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z950 84),Z5410,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1817 u107 107),Z6046,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2655,(R Z6843 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u1 Z389 1),(R Z4434 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1171 71),(R (R Z5579 u29 29) u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1968,Z6298,Z1968,Z1968⟩,⟨(R (R Z2929 u116 116) u128 128),(R Z7058 u28 28),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z596 76),Z4934,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1388,(R Z5722 u107 107),Z1388,Z1388⟩,⟨Z2151,(R u61 Z6507 61),Z2151,Z2151⟩,⟨Z3375,(R Z7356 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3712,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u76 Z801 76),(R (R (R Z5332 u29 29) u45 45) u93 93),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u65 Z1703 65),(R Z5856 u63 63),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2452 u107 107),Z6757,(R Z2452 u107 107),(R Z2452 u107 107)⟩⟩,⟨⟨Z296,(R (R Z4260 u29 29) u93 93),Z296,Z296⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5509 u29 29) u93 93),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1833,Z6102,Z1833,Z1833⟩,⟨(R u52 Z2674 52),Z6866,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R Z462 u12 12),Z4514,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u84 Z1219 84),Z5635,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2007 71),(R u61 (R Z6363 u28 28) 61),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7148,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z653,Z4989,Z653,Z653⟩,⟨(R u84 Z1431 84),(R Z5746 u63 63),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2194,(R u61 (R Z6551 u28 28) 61),Z2194,Z2194⟩,⟨Z3441,Z7482,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3793,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z854 65),Z5358,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1749,(R u61 Z5919 61),Z1749,Z1749⟩,⟨Z2491,Z6786,Z2491,Z2491⟩⟩,⟨⟨(R u71 Z325 71),Z4326,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5536 u29 29) u93 93),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1866,Z6174,Z1866,Z1866⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6902,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨Z486,(R Z4596 u107 107),Z486,Z486⟩,⟨(R Z1282 u93 93),Z5665,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2053,Z6414,Z2053,Z2053⟩,⟨(R u126 Z3206 126),(R Z7253 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z693,(R Z5030 u45 45),Z693,Z693⟩,⟨(R Z1547 u93 93),(R Z5773 u63 63),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2256,Z6610,Z2256,Z2256⟩,⟨Z3503,Z7627,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3868,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 Z906 84),(R Z5385 u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1765,(R Z5990 u28 28),Z1765,Z1765⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6813,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4392 u29 29) u45 45) u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z5557 u29 29) u93 93) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1924,Z6218,Z1924,Z1924⟩,⟨(R u117 Z2864 117),Z6939,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u76 Z579 76),Z4676,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1340,Z5695,Z1340,Z1340⟩,⟨Z2074,Z6458,Z2074,Z2074⟩,⟨Z3323,Z7303,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z725 7),Z5206,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1604,(R Z5799 u107 107),Z1604,Z1604⟩,⟨Z2336,(R u61 Z6679 61),Z2336,Z2336⟩,⟨Z3570,(R Z7748 u28 28),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3661,Z7831,(R u65 Z23 65)⟩,⟨(R Z783 u12 12),Z5300,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1658 u128 128),(R Z5835 u45 45),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R (R Z2427 u45 45) u63 63),Z6731,(R (R Z2427 u45 45) u63 63),(R (R Z2427 u45 45) u63 63)⟩⟩,⟨⟨Z269,(R Z4118 u63 63),Z269,Z269⟩,⟨(R u84 Z997 84),(R Z5417 u63 63),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u52 Z1821 52),Z6058,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2659,Z6848,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z418 65),Z4462,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1182,(R (R (R Z5586 u29 29) u63 63) u93 93),Z1182,Z1182⟩,⟨(R Z1976 u118 118),(R u61 (R Z6311 u28 28) 61),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2952 121),(R Z7072 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z621 u45 45),Z4949,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1392,(R Z5729 u45 45),Z1392,Z1392⟩,⟨(R (R (R Z2161 u41 41) u46 46) u58 58),(R u61 Z6515 61),(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R (R Z2161 u41 41) u46 46) u58 58)⟩,⟨Z3386,Z7378,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3719,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z808,(R (R Z5337 u29 29) u93 93),Z808,Z808⟩,⟨Z1717,Z5866,Z1717,Z1717⟩,⟨Z2463,Z6764,Z2463,Z2463⟩⟩,⟨⟨(R u7 Z305 7),Z4274,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1044 u29 29),(R (R (R Z5520 u29 29) u63 63) u93 93),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u52 Z1837 52),Z6122,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u52 Z2683 52),Z6874,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨Z472,(R Z4554 u107 107),Z472,Z472⟩,⟨Z1223,Z5641,Z1223,Z1223⟩,⟨(R u71 Z2016 71),Z6378,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3055 121),Z7158,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5007,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u84 Z1435 84),(R Z5754 u107 107),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2210 u41 41) u59 59),(R Z6566 u28 28),(R (R Z2210 u41 41) u59 59),(R (R Z2210 u41 41) u59 59)⟩,⟨Z3452,Z7548,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3823,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z869,Z5368,Z869,Z869⟩,⟨Z1753,(R u61 Z5943 61),Z1753,Z1753⟩,⟨(R Z2503 u128 128),Z6790,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4371 u29 29) u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1107,(R (R (R Z5541 u29 29) u63 63) u93 93),Z1107,Z1107⟩,⟨(R Z1870 u116 116),(R u61 Z6183 61),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R Z2850 u63 63),Z6917,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4614 u107 107),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),Z5670,(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨Z2058,Z6426,Z2058,Z2058⟩,⟨Z3255,Z7268,Z3255,Z3255⟩⟩,⟨⟨Z702,Z5042,Z702,Z702⟩,⟨(R (R Z1579 u29 29) u63 63),(R Z5778 u63 63),(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨(R u76 Z2281 76),Z6630,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3522,(R Z7648 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3935,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z915,(R Z5391 u45 45),Z915,Z915⟩,⟨Z1779,Z6002,Z1779,Z1779⟩,⟨Z2596,Z6823,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4399 u29 29) u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5564 u29 29) u45 45) u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1937,Z6250,Z1937,Z1937⟩,⟨Z2869,Z6945,Z2869,Z2869⟩⟩,⟨⟨(R u76 Z584 76),(R Z4690 u63 63),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z5700,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨Z2078,(R u61 Z6475 61),Z2078,Z2078⟩,⟨Z3333,Z7325,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5229 u29 29) u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5804 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2345 u125 125),Z6698,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3606,(R Z7753 u28 28),Z3606,Z3606⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3618,(R Z7767 u28 28),(R u1 Z6 1)⟩,⟨(R u71 Z749 71),(R Z5246 u63 63),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1635,(R Z5814 u107 107),Z1635,Z1635⟩,⟨(R u126 Z2382 126),Z6718,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4067 u29 29) u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z940 u20 20),Z5401,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1794,(R u61 Z6015 61),Z1794,Z1794⟩,⟨Z2613,Z6833,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4412 u29 29) u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1149 7),(R (R Z5570 u29 29) u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1952,Z6262,Z1952,Z1952⟩,⟨Z2888,(R Z6994 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u76 Z589 76),(R Z4706 u63 63),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1374,Z5710,Z1374,Z1374⟩,⟨(R u121 Z2115 121),(R u61 Z6491 61),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3352,Z7336,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3674,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u76 Z791 76),(R Z5306 u63 63),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u65 Z1689 65),(R Z5842 u63 63),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2437,Z6741,Z2437,Z2437⟩⟩,⟨⟨Z289,(R Z4218 u107 107),Z289,Z289⟩,⟨(R u84 Z1004 84),Z5441,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u52 Z1826 52),(R u61 Z6075 61),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R Z2664 u116 116),Z6857,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u65 Z428 65),Z4486,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1207 u20 20),(R Z5616 u63 63),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u7 Z1987 7),Z6326,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2961 121),(R Z7129 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z638,(R (R (R Z4971 u29 29) u45 45) u93 93),Z638,Z638⟩,⟨Z1424,(R Z5737 u63 63),Z1424,Z1424⟩,⟨Z2177,(R Z6534 u28 28),Z2177,Z2177⟩,⟨Z3415,(R Z7448 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3759,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z840 65),Z5347,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1735,(R u61 Z5879 61),Z1735,Z1735⟩,⟨(R Z2479 u64 64),Z6774,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4294,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1070 u93 93),(R (R Z5525 u29 29) u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1849,Z6138,Z1849,Z1849⟩,⟨(R u117 Z2757 117),Z6892,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u76 Z479 76),Z4566,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1228,Z5650,Z1228,Z1228⟩,⟨(R u71 Z2023 71),Z6390,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),Z7195,(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z681,Z5018,Z681,Z681⟩,⟨(R u84 (R u76 Z1440 76) 84),(R (R Z5760 u63 63) u107 107),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2244,(R u61 Z6583 61),Z2244,Z2244⟩,⟨Z3470,(R Z7593 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3858,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z894 84),Z5376,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1758,Z5966,Z1758,Z1758⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6801,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z334,(R (R Z4379 u29 29) u93 93),Z334,Z334⟩,⟨Z1116,(R (R Z5548 u29 29) u93 93),Z1116,Z1116⟩,⟨Z1902,(R Z6194 u28 28),Z1902,Z1902⟩,⟨Z2856,Z6924,Z2856,Z2856⟩⟩,⟨⟨(R Z545 u107 107),(R Z4642 u45 45),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1325,(R Z5677 u107 107),Z1325,Z1325⟩,⟨Z2067,Z6438,Z2067,Z2067⟩,⟨(R (R Z3260 u125 125) u128 128),Z7295,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z710 7),Z5049,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1589,(R Z5787 u63 63),Z1589,Z1589⟩,⟨(R u76 Z2288 76),Z6642,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3548,Z7698,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3642,Z7799,(R u1 Z16 1)⟩,⟨Z768,Z5275,Z768,Z768⟩,⟨Z1644,(R Z5820 u45 45),Z1644,Z1644⟩,⟨(R u126 Z2390 126),Z6723,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4086 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z945 84),Z5406,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1814,Z6034,Z1814,Z1814⟩,⟨Z2632,(R Z6840 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4418 u29 29) u63 63) u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1165 71),(R (R Z5575 u29 29) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1961,Z6282,Z1961,Z1961⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z7017,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4728 u63 63),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1384,(R Z5716 u63 63),Z1384,Z1384⟩,⟨(R u121 Z2128 121),(R u61 Z6499 61),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3359,Z7342,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3696,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z798,Z5325,Z798,Z798⟩,⟨(R u65 Z1698 65),(R Z5851 u63 63),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2449 u107 107),Z6745,(R Z2449 u107 107),(R Z2449 u107 107)⟩⟩,⟨⟨Z293,Z4254,Z293,Z293⟩,⟨(R u84 Z1013 84),(R Z5502 u63 63),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u52 Z1830 52),Z6086,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u52 Z2669 52),Z6863,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨Z440,Z4506,Z440,Z440⟩,⟨(R u84 Z1213 84),(R Z5629 u45 45),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u7 Z1995 7),Z6354,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7145,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4977 u29 29) u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z5742 u63 63),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2186,(R u61 (R Z6543 u28 28) 61),Z2186,Z2186⟩,⟨Z3427,Z7470,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3764,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z849 65),Z5352,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1743,(R u61 Z5903 61),Z1743,Z1743⟩,⟨Z2485,(R Z6783 u28 28),Z2485,Z2485⟩⟩,⟨⟨(R u71 Z321 71),(R Z4310 u63 63),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1082,(R (R Z5530 u29 29) u93 93),Z1082,Z1082⟩,⟨Z1857,Z6154,Z1857,Z1857⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6896,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨Z483,(R Z4586 u63 63),Z483,Z483⟩,⟨(R u121 Z1271 121),Z5661,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2042,Z6406,Z2042,Z2042⟩,⟨(R Z3120 u128 128),(R Z7250 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z687,(R Z5026 u107 107),Z687,Z687⟩,⟨(R u126 Z1544 126),Z5768,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2250,Z6602,Z2250,Z2250⟩,⟨Z3498,Z7614,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3863,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z903 84),(R Z5381 u63 63),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1762,Z5978,Z1762,Z1762⟩,⟨(R u121 Z2547 121),Z6810,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4386 u29 29) u93 93) u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1126 u118 118),(R (R (R Z5553 u29 29) u93 93) u107 107),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u117 Z1911 117),Z6206,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2860,(R Z6936 u28 28),Z2860,Z2860⟩⟩,⟨⟨(R u76 Z576 76),Z4663,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1337,Z5691,Z1337,Z1337⟩,⟨Z2071,(R u61 Z6451 61),Z2071,Z2071⟩,⟨Z3318,Z7300,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z719 7),(R Z5056 u63 63),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1601 u93 93),(R (R Z5793 u45 45) u107 107),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2330,Z6670,Z2330,Z2330⟩,⟨Z3566,(R Z7741 u28 28),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3649,Z7826,(R u65 Z20 65)⟩,⟨(R Z780 u12 12),Z5293,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1655 u128 128),(R (R Z5827 u45 45) u63 63),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2401,Z6727,Z2401,Z2401⟩⟩,⟨⟨Z247,Z4110,Z247,Z247⟩,⟨(R u84 Z952 84),(R Z5411 u63 63),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1818,(R u61 Z6047 61),Z1818,Z1818⟩,⟨Z2656,(R Z6844 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u1 Z392 1),Z4443,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1172 71),(R (R (R Z5580 u29 29) u63 63) u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z1971 u118 118),Z6302,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z7059,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u76 Z597 76),Z4935,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1389,(R Z5723 u107 107),Z1389,Z1389⟩,⟨(R (R (R Z2157 u41 41) u46 46) u58 58),Z6510,(R (R (R Z2157 u41 41) u46 46) u58 58),(R (R (R Z2157 u41 41) u46 46) u58 58)⟩,⟨Z3382,Z7364,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3713,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u76 Z802 76),(R (R Z5333 u29 29) u93 93),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u65 Z1704 65),Z5860,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2453 u107 107),Z6759,(R Z2453 u107 107),(R Z2453 u107 107)⟩⟩,⟨⟨Z297,Z4263,Z297,Z297⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5511 u29 29) u93 93),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u52 Z1834 52),Z6110,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u52 Z2677 52),Z6868,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u76 Z467 76),Z4530,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u84 Z1220 84),(R Z5637 u63 63),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2010 71),Z6366,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3045 121),Z7153,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z654,(R Z4990 u63 63),Z654,Z654⟩,⟨(R u76 Z1432 76),Z5750,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2196,(R Z6554 u28 28),Z2196,Z2196⟩,⟨Z3443,(R Z7502 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3799,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z856 65),Z5360,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1750,(R u61 Z5927 61),Z1750,Z1750⟩,⟨Z2495,Z6787,Z2495,Z2495⟩⟩,⟨⟨(R u71 Z326 71),Z4330,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1103,(R (R Z5537 u29 29) u93 93),Z1103,Z1103⟩,⟨(R Z1867 u116 116),Z6178,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6907 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z491,(R Z4598 u107 107),Z491,Z491⟩,⟨Z1288,Z5666,Z1288,Z1288⟩,⟨Z2054,Z6418,Z2054,Z2054⟩,⟨(R u126 Z3209 126),(R Z7254 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z699,(R Z5031 u45 45),Z699,Z699⟩,⟨Z1553,Z5774,Z1553,Z1553⟩,⟨Z2259,Z6614,Z2259,Z2259⟩,⟨Z3505,Z7631,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3875,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z907,(R Z5387 u107 107),Z907,Z907⟩,⟨Z1767,(R u61 (R Z5991 u28 28) 61),Z1767,Z1767⟩,⟨Z2560,Z6814,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4394 u29 29) u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1135 7),(R (R (R (R Z5558 u29 29) u63 63) u93 93) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1925,Z6222,Z1925,Z1925⟩,⟨(R u117 Z2865 117),Z6941,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u76 Z581 76),Z4682,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1341,Z5696,Z1341,Z1341⟩,⟨Z2075,Z6462,Z2075,Z2075⟩,⟨Z3325,Z7313,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5223 u29 29) u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1605 u93 93),(R Z5800 u107 107),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2339,Z6686,Z2339,Z2339⟩,⟨Z3572,(R Z7749 u28 28),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3663,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z784 u12 12),Z5301,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1659,(R (R Z5836 u45 45) u63 63),Z1659,Z1659⟩,⟨Z2429,Z6733,Z2429,Z2429⟩⟩,⟨⟨Z270,Z4190,Z270,Z270⟩,⟨(R u84 Z998 84),(R (R Z5419 u29 29) u93 93),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1822,(R Z6062 u28 28),Z1822,Z1822⟩,⟨(R Z2660 u116 116),Z6849,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u65 Z421 65),Z4470,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1184,(R Z5597 u63 63),Z1184,Z1184⟩,⟨Z1977,Z6314,Z1977,Z1977⟩,⟨(R u121 Z2953 121),Z7073,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z623 u29 29) u45 45),Z4950,(R (R Z623 u29 29) u45 45),(R (R Z623 u29 29) u45 45)⟩,⟨Z1393,(R (R Z5731 u45 45) u63 63),Z1393,Z1393⟩,⟨(R (R Z2162 u46 46) u58 58),Z6518,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3388,Z7379,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3722,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z811,(R (R Z5338 u29 29) u93 93),Z811,Z811⟩,⟨Z1723,(R Z5867 u63 63),Z1723,Z1723⟩,⟨Z2472,Z6767,Z2472,Z2472⟩⟩,⟨⟨(R u7 Z306 7),(R Z4278 u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1049 u29 29) u53 53),(R (R Z5521 u29 29) u93 93),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨(R u52 Z1838 52),Z6126,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u52 (R Z2689 u20 20) 52),Z6875,(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩⟩,⟨⟨Z473,(R Z4556 u107 107),Z473,Z473⟩,⟨Z1224,(R Z5642 u63 63),Z1224,Z1224⟩,⟨(R u71 Z2018 71),Z6382,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3057 121),Z7163,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5009,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u76 Z1436 76),(R Z5755 u107 107),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R (R Z2212 u41 41) u59 59),(R u61 (R Z6567 u28 28) 61),(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,⟨Z3454,(R Z7588 u28 28),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3824,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z882,Z5370,Z882,Z882⟩,⟨Z1754,Z5954,Z1754,Z1754⟩,⟨(R Z2504 u128 128),Z6792,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4373 u29 29) u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1108,(R (R (R Z5542 u29 29) u93 93) u107 107),Z1108,Z1108⟩,⟨Z1871,Z6186,Z1871,Z1871⟩,⟨(R u117 Z2852 117),Z6919,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u76 Z520 76),(R Z4616 u107 107),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1317,(R Z5671 u63 63),Z1317,Z1317⟩,⟨Z2059,Z6430,Z2059,Z2059⟩,⟨Z3256,Z7273,Z3256,Z3256⟩⟩,⟨⟨Z703,Z5044,Z703,Z703⟩,⟨Z1584,Z5780,Z1584,Z1584⟩,⟨(R u76 Z2283 76),Z6634,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3528,Z7668,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R Z3939 u107 107),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z917,(R (R Z5396 u45 45) u63 63),Z917,Z917⟩,⟨Z1787,(R u61 Z6003 61),Z1787,Z1787⟩,⟨(R (R Z2607 u116 116) u118 118),Z6824,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4400 u29 29) u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1143 7),(R (R (R (R Z5565 u29 29) u45 45) u63 63) u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z1945 u46 46) u54 54),(R u61 Z6251 61),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2876,(R Z6972 u28 28),Z2876,Z2876⟩⟩,⟨⟨(R u76 Z585 76),(R Z4692 u63 63),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R Z5701 u63 63),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨Z2079,Z6478,Z2079,Z2079⟩,⟨Z3335,Z7326,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5230 u29 29) u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5805 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2346 u125 125),(R u61 Z6699 61),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3613,(R Z7758 u28 28),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3619,Z7777,(R u1 Z7 1)⟩,⟨(R u71 Z751 71),Z5256,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1638,(R (R Z5815 u63 63) u107 107),Z1638,Z1638⟩,⟨(R u126 Z2384 126),Z6719,(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4068 u29 29) u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z941 u20 20),(R Z5402 u63 63),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1797,Z6018,Z1797,Z1797⟩,⟨(R u52 Z2619 52),Z6834,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4414 u29 29) u93 93),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5571 u29 29) u63 63) u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1954,Z6266,Z1954,Z1954⟩,⟨(R u52 Z2897 52),(R Z6995 u28 28),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u76 Z590 76),(R Z4708 u63 63),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1375,Z5712,Z1375,Z1375⟩,⟨(R u121 Z2117 121),(R Z6494 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3353,Z7337,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3675,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u76 Z795 76),Z5310,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u65 Z1692 65),Z5844,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2441,Z6742,Z2441,Z2441⟩⟩,⟨⟨Z290,Z4227,Z290,Z290⟩,⟨(R u84 Z1007 84),Z5471,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1827,Z6078,Z1827,Z1827⟩,⟨Z2665,Z6858,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z430 65),Z4490,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1209 84),(R Z5620 u107 107),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u7 Z1990 7),Z6334,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2962 121),(R Z7130 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4972 u29 29) u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u84 Z1425 84),Z5738,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2180,(R u61 (R Z6535 u28 28) 61),Z2180,Z2180⟩,⟨Z3422,(R Z7449 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3760,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z843 65),Z5349,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1739,(R u61 Z5883 61),Z1739,Z1739⟩,⟨(R (R Z2480 u46 46) u64 64),Z6775,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z4302,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1076,(R (R Z5526 u29 29) u93 93),Z1076,Z1076⟩,⟨Z1851,Z6142,Z1851,Z1851⟩,⟨(R u117 Z2758 117),Z6893,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u76 Z480 76),Z4570,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1232,(R Z5651 u63 63),Z1232,Z1232⟩,⟨Z2030,Z6398,Z2030,Z2030⟩,⟨Z3107,Z7196,Z3107,Z3107⟩⟩,⟨⟨Z683,Z5019,Z683,Z683⟩,⟨(R u126 Z1539 126),(R Z5762 u45 45),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2245,Z6586,Z2245,Z2245⟩,⟨Z3471,(R Z7594 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3859,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z897,Z5377,Z897,Z897⟩,⟨Z1759,Z5970,Z1759,Z1759⟩,⟨(R u121 Z2541 121),Z6802,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4382 u29 29) u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1119,(R (R Z5549 u29 29) u93 93),Z1119,Z1119⟩,⟨(R u117 Z1903 117),(R u61 (R Z6195 u28 28) 61),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2857,Z6925,Z2857,Z2857⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4646 u45 45) u63 63),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1326,(R Z5678 u107 107),Z1326,Z1326⟩,⟨Z2068,Z6446,Z2068,Z2068⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7297 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z713 7),(R Z5050 u63 63),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1597,(R Z5788 u63 63),Z1597,Z1597⟩,⟨(R Z2289 u107 107),Z6650,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3550,Z7714,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3644,Z7808,(R u1 Z17 1)⟩,⟨Z774,(R Z5280 u107 107),Z774,Z774⟩,⟨Z1646,(R Z5823 u45 45),Z1646,Z1646⟩,⟨(R u126 Z2391 126),Z6724,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4091 u45 45),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z947 84),(R Z5407 u63 63),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1815 u107 107),Z6038,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2651,(R Z6841 u28 28),Z2651,Z2651⟩⟩,⟨⟨Z386,(R (R (R Z4419 u29 29) u63 63) u93 93),Z386,Z386⟩,⟨(R u71 Z1167 71),(R (R (R Z5576 u29 29) u63 63) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1963,(R u61 Z6291 61),Z1963,Z1963⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z7018,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4730 u63 63),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1385,(R Z5718 u107 107),Z1385,Z1385⟩,⟨(R Z2131 u107 107),Z6502,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3372,Z7347,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3708,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z799,(R (R Z5328 u29 29) u93 93),Z799,Z799⟩,⟨(R u65 Z1700 65),Z5854,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2450 u107 107),Z6747,(R Z2450 u107 107),(R Z2450 u107 107)⟩⟩,⟨⟨Z294,(R (R Z4258 u29 29) u93 93),Z294,Z294⟩,⟨(R u84 Z1017 84),Z5506,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1831,(R u61 Z6087 61),Z1831,Z1831⟩,⟨(R u52 Z2671 52),Z6864,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨Z459,(R Z4510 u63 63),Z459,Z459⟩,⟨(R u84 Z1215 84),(R (R Z5631 u45 45) u63 63),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u7 Z1996 7),Z6358,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7146,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z651 u93 93),(R (R (R Z4978 u29 29) u63 63) u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u84 Z1429 84),Z5744,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2187,(R u61 (R Z6547 u28 28) 61),Z2187,Z2187⟩,⟨Z3428,Z7474,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3780,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z851 65),Z5353,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1744,(R u61 Z5911 61),Z1744,Z1744⟩,⟨Z2487,Z6784,Z2487,Z2487⟩⟩,⟨⟨(R u71 Z322 71),(R Z4311 u63 63),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1088,(R (R (R Z5531 u29 29) u63 63) u93 93),Z1088,Z1088⟩,⟨Z1862,Z6158,Z1862,Z1862⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6897,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨Z484,(R (R Z4590 u45 45) u107 107),Z484,Z484⟩,⟨(R u121 Z1276 121),(R Z5662 u63 63),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2044,(R u61 Z6407 61),Z2044,Z2044⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7251 u28 28),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z689,(R Z5027 u107 107),Z689,Z689⟩,⟨(R u126 Z1545 126),Z5771,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2253,(R u61 Z6603 61),Z2253,Z2253⟩,⟨Z3500,Z7615,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3864,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u84 Z904 84),(R Z5383 u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1763,Z5982,Z1763,Z1763⟩,⟨(R u121 Z2548 121),Z6811,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4390 u29 29) u45 45) u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1127 u118 118),(R (R (R Z5554 u29 29) u93 93) u107 107),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u117 Z1914 117),Z6214,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2862 117),Z6937,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u76 Z577 76),Z4666,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1338,(R Z5692 u63 63),Z1338,Z1338⟩,⟨Z2072,(R Z6454 u28 28),Z2072,Z2072⟩,⟨Z3319,Z7301,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z722 7),Z5198,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1602 u93 93),(R Z5796 u107 107),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2332,Z6674,Z2332,Z2332⟩,⟨Z3568,(R Z7743 u28 28),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3651,Z7827,(R u65 Z21 65)⟩,⟨(R Z781 u12 12),Z5296,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R Z1656 u128 128),(R Z5829 u45 45),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2406,Z6728,Z2406,Z2406⟩⟩,⟨⟨Z267,Z4114,Z267,Z267⟩,⟨Z958,Z5415,Z958,Z958⟩,⟨Z1819,Z6050,Z1819,Z1819⟩,⟨Z2657,(R Z6845 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u1 Z398 1),Z4447,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1174 71),(R (R Z5584 u29 29) u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z1974 u118 118),Z6306,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z2949 121),Z7061,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z598 76),Z4946,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1390,(R (R Z5724 u63 63) u107 107),Z1390,Z1390⟩,⟨(R (R (R Z2159 u41 41) u46 46) u58 58),(R u61 Z6511 61),(R (R (R Z2159 u41 41) u46 46) u58 58),(R (R (R Z2159 u41 41) u46 46) u58 58)⟩,⟨Z3384,Z7370,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3715,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u76 Z803 76),(R (R Z5334 u29 29) u93 93),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1706,(R Z5861 u63 63),Z1706,Z1706⟩,⟨Z2454,Z6760,Z2454,Z2454⟩⟩,⟨⟨Z298,Z4266,Z298,Z298⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5515 u29 29) u93 93),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u52 Z1835 52),Z6114,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u52 Z2678 52),Z6869,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u76 Z469 76),Z4532,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u84 Z1221 84),Z5638,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u71 Z2012 71),Z6370,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3046 121),Z7154,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z657,Z4999,Z657,Z657⟩,⟨Z1433,(R Z5751 u63 63),Z1433,Z1433⟩,⟨Z2198,(R u61 (R Z6555 u28 28) 61),Z2198,Z2198⟩,⟨Z3445,(R Z7526 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z87,Z3800,Z87,Z87⟩,⟨Z859,Z5361,Z859,Z859⟩,⟨Z1751,(R u61 Z5935 61),Z1751,Z1751⟩,⟨Z2498,Z6788,Z2498,Z2498⟩⟩,⟨⟨(R u71 Z327 71),Z4358,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1104,(R (R Z5539 u29 29) u93 93),Z1104,Z1104⟩,⟨(R Z1868 u116 116),(R u61 Z6179 61),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2825,Z6910,Z2825,Z2825⟩⟩,⟨⟨(R Z514 u12 12),(R Z4602 u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),Z5667,(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2055,(R u61 Z6419 61),Z2055,Z2055⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R Z7256 u28 28),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨Z700,Z5040,Z700,Z700⟩,⟨Z1558,Z5776,Z1558,Z1558⟩,⟨Z2279,Z6618,Z2279,Z2279⟩,⟨Z3517,(R Z7633 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z3881,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z908,(R Z5388 u107 107),Z908,Z908⟩,⟨Z1770,Z5994,Z1770,Z1770⟩,⟨(R u52 Z2576 52),Z6817,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4396 u29 29) u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z5560 u29 29) u45 45) u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1928,(R u61 Z6231 61),Z1928,Z1928⟩,⟨(R u117 Z2866 117),Z6942,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u76 Z582 76),Z4684,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1358,(R Z5697 u63 63),Z1358,Z1358⟩,⟨Z2076,Z6466,Z2076,Z2076⟩,⟨Z3326,Z7314,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5227 u29 29) u45 45) u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1606,(R (R Z5801 u63 63) u107 107),Z1606,Z1606⟩,⟨(R Z2342 u125 125),(R u61 Z6687 61),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3575,(R Z7750 u28 28),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3666,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u76 Z785 76),(R Z5302 u63 63),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u1 Z1663 1),(R (R Z5837 u45 45) u63 63),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2430,Z6735,Z2430,Z2430⟩⟩,⟨⟨Z285,(R (R Z4199 u29 29) u93 93),Z285,Z285⟩,⟨(R u84 Z999 84),(R (R Z5425 u29 29) u93 93),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1823,(R u61 (R Z6063 u28 28) 61),Z1823,Z1823⟩,⟨(R Z2661 u116 116),Z6851,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u65 Z422 65),Z4474,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1197,Z5603,Z1197,Z1197⟩,⟨(R u7 Z1981 7),Z6318,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2955 121),Z7075,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z626,(R Z4951 u63 63),Z626,Z626⟩,⟨Z1421,Z5733,Z1421,Z1421⟩,⟨Z2164,(R u61 Z6519 61),Z2164,Z2164⟩,⟨Z3390,Z7437,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3750,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u1 Z814 1),(R (R (R Z5339 u29 29) u63 63) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1724,(R Z5868 u63 63),Z1724,Z1724⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6769 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4282 u45 45),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u117 Z1053 117),(R (R Z5522 u29 29) u93 93),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1840,(R Z6130 u28 28),Z1840,Z1840⟩,⟨(R u52 (R Z2690 u20 20) 52),Z6878,(R u52 (R Z2690 u20 20) 52),(R u52 (R Z2690 u20 20) 52)⟩⟩,⟨⟨Z476,(R Z4558 u45 45),Z476,Z476⟩,⟨(R u84 Z1225 84),Z5644,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u71 Z2019 71),(R u61 Z6383 61),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3059 121),Z7176,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5011 u63 63),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z5756 u107 107),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R (R Z2213 u41 41) u59 59),Z6570,(R (R Z2213 u41 41) u59 59),(R (R Z2213 u41 41) u59 59)⟩,⟨Z3456,(R Z7590 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3829,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z887 u20 20),Z5371,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1755,Z5958,Z1755,Z1755⟩,⟨(R Z2505 u128 128),Z6798,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4374 u29 29) u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1110,(R (R Z5544 u29 29) u93 93),Z1110,Z1110⟩,⟨(R Z1893 u45 45),(R u61 Z6187 61),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u117 Z2853 117),Z6920,(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4618 u63 63) u107 107),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1319,(R Z5673 u107 107),Z1319,Z1319⟩,⟨Z2061,(R u61 Z6431 61),Z2061,Z2061⟩,⟨Z3257,Z7274,Z3257,Z3257⟩⟩,⟨⟨Z704,Z5045,Z704,Z704⟩,⟨Z1585,Z5781,Z1585,Z1585⟩,⟨(R u76 Z2284 76),(R u61 Z6635 61),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3545,Z7669,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3947,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z928,Z5397,Z928,Z928⟩,⟨Z1788,Z6006,Z1788,Z1788⟩,⟨(R (R Z2608 u116 116) u118 118),Z6825,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4402 u29 29) u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1145 7),(R (R Z5566 u29 29) u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6254 u28 28),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2878,Z6976,Z2878,Z2878⟩⟩,⟨⟨(R u76 Z586 76),Z4698,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1368,Z5705,Z1368,Z1368⟩,⟨Z2080,(R u61 Z6479 61),Z2080,Z2080⟩,⟨Z3337,Z7332,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5233 u29 29) u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5806 u63 63) u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2347 u125 125),Z6713,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3614,(R Z7759 u28 28),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3620,Z7778,(R u1 Z13 1)⟩,⟨Z754,Z5271,Z754,Z754⟩,⟨Z1640,(R (R Z5816 u63 63) u107 107),Z1640,Z1640⟩,⟨(R u126 Z2386 126),Z6720,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4078,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z942 u20 20),Z5403,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1803,Z6026,Z1803,Z1803⟩,⟨(R u52 Z2620 52),Z6835,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4415 u29 29) u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1161 71),(R (R Z5572 u29 29) u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1955,(R u61 Z6275 61),Z1955,Z1955⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6996 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u76 Z591 76),Z4722,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1378,Z5714,Z1378,Z1378⟩,⟨(R u121 Z2119 121),(R u61 (R Z6495 u28 28) 61),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3355,Z7338,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3689,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u76 Z796 76),(R Z5311 u63 63),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u65 Z1694 65),(R Z5846 u63 63),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2443,Z6743,Z2443,Z2443⟩⟩,⟨⟨Z291,Z4234,Z291,Z291⟩,⟨(R u84 Z1008 84),(R Z5485 u45 45),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u52 Z1828 52),Z6082,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u52 Z2667 52),Z6859,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u65 Z431 65),Z4494,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1210,(R Z5622 u107 107),Z1210,Z1210⟩,⟨(R u7 Z1992 7),Z6338,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2963 121),(R Z7132 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z647,(R (R Z4973 u29 29) u93 93),Z647,Z647⟩,⟨(R u76 Z1426 76),Z5740,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2183,(R Z6538 u28 28),Z2183,Z2183⟩,⟨Z3424,(R Z7452 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3762,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z845 65),Z5350,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1740,(R u61 Z5895 61),Z1740,Z1740⟩,⟨Z2481,Z6780,Z2481,Z2481⟩⟩,⟨⟨(R u71 Z319 71),Z4306,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1077,(R (R Z5527 u29 29) u93 93),Z1077,Z1077⟩,⟨Z1853,(R u61 Z6143 61),Z1853,Z1853⟩,⟨(R u117 Z2761 117),Z6894,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u76 Z481 76),Z4578,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 Z1265 121),(R Z5652 u63 63),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2033,(R u61 Z6399 61),Z2033,Z2033⟩,⟨(R (R Z3118 u116 116) u128 128),Z7197,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z684,(R Z5022 u107 107),Z684,Z684⟩,⟨(R u126 Z1541 126),(R Z5765 u45 45),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2247,Z6590,Z2247,Z2247⟩,⟨Z3472,(R Z7596 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3860,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z901 84),Z5379,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1760,(R u61 Z5971 61),Z1760,Z1760⟩,⟨(R u121 Z2542 121),Z6807,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4383 u29 29) u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1124 u118 118),(R (R (R Z5550 u29 29) u63 63) u93 93),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u117 Z1905 117),Z6198,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2858,Z6926,Z2858,Z2858⟩⟩,⟨⟨(R u76 Z574 76),Z4650,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1331,(R (R Z5679 u63 63) u107 107),Z1331,Z1331⟩,⟨Z2069,(R u61 Z6447 61),Z2069,Z2069⟩,⟨(R Z3263 u125 125),Z7298,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u7 Z714 7),Z5054,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1598,(R (R Z5789 u45 45) u107 107),Z1598,Z1598⟩,⟨Z2323,Z6654,Z2323,Z2323⟩,⟨Z3563,(R Z7734 u28 28),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3645,Z7819,(R u1 Z18 1)⟩,⟨Z778,(R Z5283 u107 107),Z778,Z778⟩,⟨Z1649,(R Z5825 u45 45),Z1649,Z1649⟩,⟨(R u126 Z2393 126),Z6725,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4098,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z948 84),Z5409,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1816 u107 107),Z6042,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2652,(R Z6842 u28 28),Z2652,Z2652⟩⟩,⟨⟨Z387,(R (R (R Z4420 u29 29) u63 63) u93 93),Z387,Z387⟩,⟨(R u71 Z1169 71),(R (R Z5578 u29 29) u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1965,Z6294,Z1965,Z1965⟩,⟨(R (R Z2928 u118 118) u128 128),Z7046,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u76 Z595 76),Z4932,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1386,(R Z5720 u107 107),Z1386,Z1386⟩,⟨Z2136,Z6506,Z2136,Z2136⟩,⟨Z3373,(R Z7355 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3710,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z800,(R (R Z5329 u29 29) u93 93),Z800,Z800⟩,⟨(R u65 Z1701 65),Z5855,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2451,(R Z6754 u28 28),Z2451,Z2451⟩⟩,⟨⟨Z295,(R (R Z4259 u29 29) u93 93),Z295,Z295⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5507 u63 63),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u52 Z1832 52),Z6090,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u52 Z2672 52),Z6865,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4512 u63 63),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1217,Z5633,Z1217,Z1217⟩,⟨(R u7 Z1997 7),(R Z6362 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7147,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z652,Z4986,Z652,Z652⟩,⟨(R u76 Z1430 76),Z5745,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2188,(R Z6550 u28 28),Z2188,Z2188⟩,⟨Z3430,Z7478,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3783,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z853 65),Z5356,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1746,(R u61 (R Z5915 u28 28) 61),Z1746,Z1746⟩,⟨Z2489,Z6785,Z2489,Z2489⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4314 u29 29) u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5535 u29 29) u93 93),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1865 u116 116),Z6166,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6901,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨Z485,(R Z4594 u107 107),Z485,Z485⟩,⟨(R u121 Z1277 121),(R Z5663 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2047,(R u61 (R Z6411 u28 28) 61),Z2047,Z2047⟩,⟨(R u126 Z3205 126),(R Z7252 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z692,(R (R Z5028 u63 63) u107 107),Z692,Z692⟩,⟨(R u126 Z1546 126),Z5772,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2254,Z6606,Z2254,Z2254⟩,⟨Z3501,Z7626,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3866,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z905 84),(R Z5384 u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1764,Z5986,Z1764,Z1764⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6812,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4391 u29 29) u45 45) u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1128 u118 118),(R (R (R Z5556 u29 29) u93 93) u107 107),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1919,(R u61 Z6215 61),Z1919,Z1919⟩,⟨(R u117 Z2863 117),Z6938,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u76 Z578 76),Z4674,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1339,Z5693,Z1339,Z1339⟩,⟨Z2073,(R u61 (R Z6455 u28 28) 61),Z2073,Z2073⟩,⟨Z3321,Z7302,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z723 7),Z5205,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1603 u93 93),(R Z5797 u107 107),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2334,(R u61 Z6675 61),Z2334,Z2334⟩,⟨Z3569,(R Z7744 u28 28),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3656,Z7829,(R u65 Z22 65)⟩,⟨Z782,Z5298,Z782,Z782⟩,⟨(R Z1657 u128 128),(R (R Z5831 u45 45) u63 63),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2426 u63 63),Z6730,(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨Z268,Z4116,Z268,Z268⟩,⟨Z969,(R Z5416 u63 63),Z969,Z969⟩,⟨Z1820,Z6054,Z1820,Z1820⟩,⟨Z2658,(R Z6847 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z415 65),Z4450,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1175 71),(R (R (R Z5585 u29 29) u63 63) u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z1975 u118 118),(R Z6310 u28 28),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2951 121),Z7064,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z620 u29 29),Z4947,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1391,(R Z5726 u45 45),Z1391,Z1391⟩,⟨(R (R Z2160 u41 41) u58 58),Z6514,(R (R Z2160 u41 41) u58 58),(R (R Z2160 u41 41) u58 58)⟩,⟨Z3385,Z7377,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3716,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z804,(R (R Z5335 u29 29) u93 93),Z804,Z804⟩,⟨Z1712,(R Z5862 u63 63),Z1712,Z1712⟩,⟨Z2461,Z6761,Z2461,Z2461⟩⟩,⟨⟨(R u7 Z304 7),Z4272,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5519 u29 29) u93 93),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1836,Z6118,Z1836,Z1836⟩,⟨(R u52 Z2680 52),Z6870,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u76 Z470 76),Z4546,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1222,Z5640,Z1222,Z1222⟩,⟨(R u71 Z2013 71),Z6374,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3048 121),Z7155,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z663,(R Z5001 u63 63),Z663,Z663⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z5752 u63 63),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2207,(R Z6558 u28 28),Z2207,Z2207⟩,⟨Z3446,Z7547,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z88,Z3820,Z88,Z88⟩,⟨Z864,(R Z5362 u63 63),Z864,Z864⟩,⟨Z1752,(R u61 Z5939 61),Z1752,Z1752⟩,⟨(R Z2501 u128 128),Z6789,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4370 u29 29) u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1105,(R (R Z5540 u29 29) u93 93),Z1105,Z1105⟩,⟨(R Z1869 u116 116),Z6182,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R Z2848 u53 53),Z6916,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4610 u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),Z5669,(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2057,Z6422,Z2057,Z2057⟩,⟨Z3254,Z7265,Z3254,Z3254⟩⟩,⟨⟨Z701,(R Z5041 u63 63),Z701,Z701⟩,⟨Z1559,Z5777,Z1559,Z1559⟩,⟨Z2280,Z6626,Z2280,Z2280⟩,⟨Z3521,(R Z7645 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3931,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z910,(R (R Z5389 u63 63) u107 107),Z910,Z910⟩,⟨Z1773,Z5998,Z1773,Z1773⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),Z6822,(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4398 u29 29) u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z5563 u29 29) u45 45) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1931,Z6234,Z1931,Z1931⟩,⟨Z2868,Z6943,Z2868,Z2868⟩⟩,⟨⟨(R u76 Z583 76),Z4686,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),Z5699,(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨Z2077,Z6474,Z2077,Z2077⟩,⟨Z3328,Z7320,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5228 u29 29) u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1614,(R Z5802 u107 107),Z1614,Z1614⟩,⟨(R Z2344 u125 125),Z6690,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3579,(R Z7751 u28 28),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3668,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z788,Z5304,Z788,Z788⟩,⟨(R u1 Z1666 1),Z5840,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2431,(R Z6738 u28 28),Z2431,Z2431⟩⟩,⟨⟨Z287,(R (R Z4200 u29 29) u93 93),Z287,Z287⟩,⟨(R u84 Z1001 84),(R (R Z5429 u29 29) u93 93),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u52 Z1824 52),Z6070,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R Z2662 u116 116),Z6852,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4478 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1203 u20 20),(R Z5607 u63 63),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1984 7),Z6322,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2956 121),Z7078,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z629,Z4964,Z629,Z629⟩,⟨(R u84 Z1422 84),Z5735,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2171,Z6522,Z2171,Z2171⟩,⟨Z3412,(R Z7446 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u1 Z817 1),Z5340,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1726,(R Z5872 u63 63),Z1726,Z1726⟩,⟨(R (R Z2477 u46 46) u64 64),Z6772,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4283 u45 45),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u117 Z1056 117),(R (R (R Z5523 u29 29) u93 93) u107 107),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1845,(R u61 (R Z6131 u28 28) 61),Z1845,Z1845⟩,⟨(R u52 (R Z2691 u20 20) 52),Z6880,(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4559 u45 45),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u84 Z1226 84),Z5645,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u71 Z2021 71),Z6386,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z3069 u107 107),(R Z7178 u28 28),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z679,(R Z5012 u107 107),Z679,Z679⟩,⟨(R u84 Z1438 84),(R Z5758 u107 107),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2242,Z6574,Z2242,Z2242⟩,⟨Z3458,(R Z7591 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3830,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z891 84),(R Z5372 u63 63),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1756,Z5962,Z1756,Z1756⟩,⟨(R Z2506 u128 128),Z6799,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4375 u29 29) u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1113,(R (R Z5545 u29 29) u93 93),Z1113,Z1113⟩,⟨(R (R Z1897 u45 45) u53 53),Z6190,(R (R Z1897 u45 45) u53 53),(R (R Z1897 u45 45) u53 53)⟩,⟨(R u117 Z2854 117),(R Z6922 u28 28),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4622 u45 45),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1320,(R Z5674 u107 107),Z1320,Z1320⟩,⟨Z2062,Z6434,Z2062,Z2062⟩,⟨(R (R Z3258 u125 125) u128 128),Z7275,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z705,(R Z5046 u63 63),Z705,Z705⟩,⟨Z1586,(R Z5782 u63 63),Z1586,Z1586⟩,⟨(R u76 Z2286 76),Z6638,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3546,(R Z7690 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z4058,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z935,Z5398,Z935,Z935⟩,⟨Z1791,Z6010,Z1791,Z1791⟩,⟨(R Z2611 u118 118),Z6831,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4403 u29 29) u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1146 7),(R (R Z5567 u29 29) u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z1950 u46 46) u54 54),(R u61 (R Z6255 u28 28) 61),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u52 Z2884 52),(R Z6982 u28 28),(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u76 Z587 76),Z4700,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1372,(R Z5706 u63 63),Z1372,Z1372⟩,⟨Z2081,Z6482,Z2081,Z2081⟩,⟨Z3339,(R Z7333 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5234 u29 29) u63 63) u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1633,(R Z5808 u107 107),Z1633,Z1633⟩,⟨(R u126 Z2377 126),Z6715,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3615,(R Z7762 u28 28),Z3615,Z3615⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32065 ok32065)
