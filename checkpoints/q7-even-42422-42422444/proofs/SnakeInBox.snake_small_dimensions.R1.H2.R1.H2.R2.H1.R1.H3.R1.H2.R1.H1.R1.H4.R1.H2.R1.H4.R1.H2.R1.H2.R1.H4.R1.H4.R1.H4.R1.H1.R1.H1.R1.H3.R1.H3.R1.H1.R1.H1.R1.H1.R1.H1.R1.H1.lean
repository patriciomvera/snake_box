import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s32256 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375481) (lf 13556711498) (lf 57349)) (node (lf 11476983971) (lf 8412724187497681911832) (lf 11476983971) (lf 11476983971)) (node (lf 58829979639883) (lf 1026922978078392378) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407411994831) (lf 137999044902938) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 7379382255801213173892) (lf 94567328809004) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1351106279510458404) (lf 123158724870172) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14430134467) (lf 1080989268317175908) (lf 14430134467) (lf 14430134467)) (node (lf 1693419988264484952) (lf 16443326538) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 10403111059) (lf 9328820300) (lf 10403111059) (lf 10403111059)) (node (lf 1482805) (lf 1008900880974118956) (lf 1482805) (lf 1482805)) (node (lf 1826911) (lf 128651317035092) (lf 1826911) (lf 1826911)) (node (lf 3293455) (lf 738667311682322444) (lf 3293455) (lf 3293455))) (node (node (lf 32437673631771) (lf 774702704428941336) (lf 32437673631771) (lf 32437673631771)) (node (lf 106115691405495) (lf 9150449851752004452406) (lf 106115691405495) (lf 106115691405495)) (node (lf 61029942616135) (lf 1130500272620437512) (lf 61029942616135) (lf 61029942616135)) (node (lf 3195205) (lf 8781505947684724785178) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597575) (lf 3539327) (lf 1597575) (lf 1597575)) (node (lf 11611185285) (lf 109962705862684) (lf 11611185285) (lf 11611185285)) (node (lf 44535388921869) (lf 1035933474257207360) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507057660081) (lf 1130500274499485732) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 79174300680324) (lf 864791193341919286) (lf 79174300680324) (lf 79174300680324)) (node (lf 3288719403) (lf 117653516222492) (lf 3288719403) (lf 3288719403)) (node (lf 103367511432038939215151126) (lf 1008923970718318668) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2105581) (lf 138001460691006) (lf 2105581) (lf 2105581))) (node (node (lf 83418980840614172431630340) (lf 1008923973604081750) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 34638307581975) (lf 1080958477025542188) (lf 34638307581975) (lf 34638307581975)) (node (lf 123160269373654) (lf 8855464093750886432854) (lf 123160269373654) (lf 123160269373654)) (node (lf 3326235) (lf 82473304375316) (lf 3326235) (lf 3326235))) (node (node (lf 18143888236557) (lf 810731504266543128) (lf 18143888236557) (lf 18143888236557)) (node (lf 1153027620231151792) (lf 8043744286519220420662) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 66527500755045) (lf 1130493675819008012) (lf 66527500755045) (lf 66527500755045)) (node (lf 3260753) (lf 792723700276658212) (lf 3260753) (lf 3260753)))) (node (node (node (lf 2483200005) (lf 1116976279532273688) (lf 2483200005) (lf 2483200005)) (node (lf 15503646887) (lf 98964502642716) (lf 15503646887) (lf 15503646887)) (node (lf 7449862223) (lf 1035933475868033088) (lf 7449862223) (lf 7449862223)) (node (lf 2007251) (lf 1130514568285077542) (lf 2007251) (lf 2007251))) (node (node (lf 113259362467974) (lf 102263910203450) (lf 113259362467974) (lf 113259362467974)) (node (lf 62125695672337) (lf 1080987063388209180) (lf 62125695672337) (lf 62125695672337)) (node (lf 53332287332377) (lf 1117018059967332428) (lf 53332287332377) (lf 53332287332377)) (node (lf 17248821441) (lf 1103503968053215306) (lf 17248821441) (lf 17248821441))) (node (node (lf 100615582834835) (lf 1080987065200279648) (lf 100615582834835) (lf 100615582834835)) (node (lf 1414164371814629402) (lf 98964502839348) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123709957996704) (lf 8634112174264247173210) (lf 123709957996704) (lf 123709957996704)) (node (lf 3391789) (lf 114359142055956) (lf 3391789) (lf 3391789))) (node (node (lf 4228112407) (lf 837753102030815256) (lf 4228112407) (lf 4228112407)) (node (lf 55531042021443) (lf 8265006138411358617658) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407411765419) (lf 16442884116) (lf 131407411765419) (lf 131407411765419)) (node (lf 3318163) (lf 114360350015526) (lf 3318163) (lf 3318163)))) (node (node (node (lf 581639) (lf 117657073008668) (lf 581639) (lf 581639)) (node (lf 90068884478223274941366282) (lf 1053944574500093980) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 132506252353737) (lf 128656283091028) (lf 132506252353737) (lf 132506252353737)) (node (lf 8523817079) (lf 1130534359763107882) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805715081) (lf 981890281211904064) (lf 10805715081) (lf 10805715081)) (node (lf 1080969475564863632) (lf 8855256905078282829868) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 120410684874907) (lf 1080983764853276756) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178761) (lf 82472499068936) (lf 3178761) (lf 3178761))) (node (node (lf 48930482233365) (lf 774702701744455704) (lf 48930482233365) (lf 48930482233365)) (node (lf 12953559221) (lf 9150666023434607001652) (lf 12953559221) (lf 12953559221)) (node (lf 15772442787) (lf 1117018060370149476) (lf 15772442787) (lf 15772442787)) (node (lf 3424567) (lf 10067181590) (lf 3424567) (lf 3424567))) (node (node (lf 123708011454617) (lf 981868287690965016) (lf 123708011454617) (lf 123708011454617)) (node (lf 12027736546106338197510) (lf 963872580610719802) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 69826572574827) (lf 137998776188950) (lf 69826572574827) (lf 69826572574827)) (node (lf 3539307) (lf 122057602613296) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 155655) (lf 3473785) (lf 14898937944) (lf 155655)) (node (lf 1351717) (lf 8486529178191163850776) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385788735498) (lf 8855491099955487916090) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131957436268750) (lf 1130500274231050272) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 614411) (lf 1080958476085460999) (lf 614411) (lf 614411)) (node (lf 97318390292621) (lf 136352864600092) (lf 97318390292621) (lf 97318390292621)) (node (lf 5704933445) (lf 1117019164847833190) (lf 5704933445) (lf 5704933445)) (node (lf 140754200477940) (lf 2007128) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 14161240211) (lf 131950724382796) (lf 14161240211) (lf 14161240211)) (node (lf 1387137825643986964) (lf 1116987273641623596) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 69825364451415) (lf 8412697199984778100822) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277077) (lf 96766418878476) (lf 3277077) (lf 3277077))) (node (node (lf 50031738740763) (lf 8855211858086892765208) (lf 50031738740763) (lf 50031738740763)) (node (lf 12886466742) (lf 1035927976699068470) (lf 12886466742) (lf 12886466742)) (node (lf 61029808136231) (lf 137997836664840) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211591) (lf 91270202834976) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335443) (lf 810731504870522904) (lf 1335443) (lf 1335443)) (node (lf 15369281669) (lf 1026915279751708700) (lf 15369281669) (lf 15369281669)) (node (lf 5436448781) (lf 1008911876090396736) (lf 5436448781) (lf 5436448781)) (node (lf 1085498367919390896) (lf 137999715713060) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 139271) (lf 981884783653765174) (lf 139271) (lf 139271)) (node (lf 3154468903) (lf 126450682986524) (lf 3154468903) (lf 3154468903)) (node (lf 135254830145746) (lf 1008926169741606988) (lf 135254830145746) (lf 135254830145746)) (node (lf 1941693) (lf 138001863196740) (lf 1941693) (lf 1941693))) (node (node (lf 83572884127876) (lf 1117010364392734806) (lf 83572884127876) (lf 83572884127876)) (node (lf 105015642841239) (lf 837768492375031860) (lf 105015642841239) (lf 105015642841239)) (node (lf 1843297) (lf 9150621006130030886998) (lf 1843297) (lf 1843297)) (node (lf 3277089) (lf 87970862596116) (lf 3277089) (lf 3277089))) (node (node (lf 1946378253) (lf 7896026202248525037592) (lf 1946378253) (lf 1946378253)) (node (lf 1153027620096835744) (lf 8486529194683838267446) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 1621361844068098150) (lf 16442818572) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3391829) (lf 122056797306916) (lf 3391829) (lf 3391829)))) (node (node (node (lf 10000343173) (lf 98965375057948) (lf 10000343173) (lf 10000343173)) (node (lf 11879637129) (lf 100060658843676) (lf 11879637129) (lf 11879637129)) (node (lf 14966972619) (lf 117661166649420) (lf 14966972619) (lf 14966972619)) (node (lf 2023635) (lf 137999850209318) (lf 2023635) (lf 2023635))) (node (node (lf 3288473613) (lf 1008908580441292858) (lf 3288473613) (lf 3288473613)) (node (lf 91882494649641645491191824) (lf 1080989262411497500) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 12691900403601495457816) (lf 1117024657037197388) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 3227907) (lf 138002668650576) (lf 3227907) (lf 3227907))) (node (node (lf 963853893275631750) (lf 1117018060974129252) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105015911276715) (lf 1035926877187506228) (lf 105015911276715) (lf 105015911276715)) (node (lf 1859683) (lf 8855491117547673960538) (lf 1859683) (lf 1859683)) (node (lf 3211569) (lf 130851816718356) (lf 3211569) (lf 3211569))) (node (node (lf 35736342749209) (lf 9150449835259330035736) (lf 35736342749209) (lf 35736342749209)) (node (lf 11953940565910645915652) (lf 8855301948771138011194) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9224444023324234301610) (lf 134700107366420) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3391845) (lf 130853024677926) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1122313) (lf 125351036682251) (lf 1122313) (lf 1122313)) (node (lf 129205167038635) (lf 105558753935388) (lf 129205167038635) (lf 129205167038635)) (node (lf 1080987069898670280) (lf 1008923977697722454) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 8523800679) (lf 138000521019440) (lf 8523800679) (lf 8523800679))) (node (node (lf 14027071633) (lf 1053947875249963072) (lf 14027071633) (lf 14027071633)) (node (lf 3557187619) (lf 8043618180232095678508) (lf 3557187619) (lf 3557187619)) (node (lf 1126020317460381850) (lf 1080987063388209236) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3293449) (lf 9127526408) (lf 3293449) (lf 3293449))) (node (node (lf 10330573015638421438472) (lf 109961363554328) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1564735) (lf 8043618185729653817398) (lf 1564735) (lf 1564735)) (node (lf 57731139018789) (lf 9150666050922397696102) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440955) (lf 7010483408616565243930) (lf 3440955) (lf 3440955))) (node (node (lf 123158188531864) (lf 1053925882802634776) (lf 123158188531864) (lf 123158188531864)) (node (lf 114912455598217) (lf 1080966172667183162) (lf 114912455598217) (lf 114912455598217)) (node (lf 69826572574767) (lf 137998776467478) (lf 69826572574767) (lf 69826572574767)) (node (lf 3309935) (lf 12751257662) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 130856782774366) (lf 77978150488493595035746308)) (node (lf 10773132750418740527108) (lf 9150620972045170425880) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1053962173398212802) (lf 109964048367680) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 62129856913489) (lf 137999447277600) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1663115) (lf 98965375254580) (lf 1663115) (lf 1663115)) (node (lf 103915728511117) (lf 119852807847964) (lf 103915728511117) (lf 103915728511117)) (node (lf 48933972254741) (lf 123151745450060) (lf 48933972254741) (lf 48933972254741)) (node (lf 17181909236) (lf 2007144) (lf 17181909236) (lf 17181909236))) (node (node (lf 46732801122323) (lf 117657073008724) (lf 46732801122323) (lf 46732801122323)) (node (lf 99517816152213) (lf 8486484153190006341676) (lf 99517816152213) (lf 99517816152213)) (node (lf 105785658228184424664121374) (lf 9150566962934502342742) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3277079) (lf 107761535320076) (lf 3277079) (lf 3277079))) (node (node (lf 85232590957989897477251082) (lf 900818891721572376) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 175926223028272) (lf 963870381587464246) (lf 175926223028272) (lf 175926223028272)) (node (lf 135805726941351) (lf 1103503963624030216) (lf 135805726941351) (lf 135805726941351)) (node (lf 3342663) (lf 122056528871456) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1089541) (lf 83571944030232) (lf 1089541) (lf 1089541)) (node (lf 56628540203047) (lf 98961684070428) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436465223) (lf 105561572671552) (lf 5436465223) (lf 5436465223)) (node (lf 974947) (lf 1130525563267301412) (lf 974947) (lf 974947))) (node (node (lf 647199) (lf 1053942377691824182) (lf 647199) (lf 647199)) (node (lf 7449468967) (lf 8456405020) (lf 7449468967) (lf 7449468967)) (node (lf 1108007568553951382) (lf 119855223881804) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1720444884563640382) (lf 138002265882694) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 98966248267908) (lf 1035947770123173978) (lf 98966248267908) (lf 98966248267908)) (node (lf 1107989974220161190) (lf 1080973873812209716) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 53332690018385) (lf 1117010363788755030) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162407) (lf 738671709728833556) (lf 3162407) (lf 3162407))) (node (node (lf 1946329101) (lf 8855256894083166552088) (lf 1946329101) (lf 1946329101)) (node (lf 5570601027) (lf 8855473083357955145782) (lf 5570601027) (lf 5570601027)) (node (lf 1630363545429098570) (lf 1130514566540247052) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3227993) (lf 90166933520420) (lf 3227993) (lf 3227993)))) (node (node (node (lf 11074117765) (lf 105562444922908) (lf 11074117765) (lf 11074117765)) (node (lf 96768164659336) (lf 1080963973643681820) (lf 96768164659336) (lf 96768164659336)) (node (lf 1712209) (lf 126457259802700) (lf 1712209) (lf 1712209)) (node (lf 2056371) (lf 16845717546) (lf 2056371) (lf 2056371))) (node (node (lf 5435957257) (lf 1080966174479351866) (lf 5435957257) (lf 5435957257)) (node (lf 11879686289) (lf 1080990361923141660) (lf 11879686289) (lf 11879686289)) (node (lf 6376087627) (lf 1026938369496236116) (lf 6376087627) (lf 6376087627)) (node (lf 3318163) (lf 1130534362313244752) (lf 3318163) (lf 3318163))) (node (node (lf 1253401) (lf 1117019160485757030) (lf 1253401) (lf 1253401)) (node (lf 9224227824150620029098) (lf 98964502904884) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15504023779) (lf 9150612004428334268512) (lf 15504023779) (lf 15504023779)) (node (lf 3326257) (lf 999880487445659668) (lf 3326257) (lf 3326257))) (node (node (lf 53330676293657) (lf 1008916277895102488) (lf 53330676293657) (lf 53330676293657)) (node (lf 125357748953282) (lf 109963645714490) (lf 125357748953282) (lf 125357748953282)) (node (lf 15906726117) (lf 1130488178931875862) (lf 15906726117) (lf 15906726117)) (node (lf 3359079) (lf 792726999885283370) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1188963496369373188) (lf 131950724382748) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1053944578930204810) (lf 1026926274868150300) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1080987069898621072) (lf 1117010368754810966) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 16712130791) (lf 1130525564072607792) (lf 16712130791) (lf 16712130791))) (node (node (lf 1543675923) (lf 13422878796) (lf 1543675923) (lf 1543675923)) (node (lf 12550840499) (lf 8855301941074556616748) (lf 12550840499) (lf 12550840499)) (node (lf 745501) (lf 1080989262411497556) (lf 745501) (lf 745501)) (node (lf 3244301) (lf 8781505937789120135176) (lf 3244301) (lf 3244301))) (node (node (lf 88520954912905) (lf 981868287690506264) (lf 88520954912905) (lf 88520954912905)) (node (lf 69823350956087) (lf 8633913996089433210934) (lf 69823350956087) (lf 69823350956087)) (node (lf 125909316706469) (lf 1117021358905032810) (lf 125909316706469) (lf 125909316706469)) (node (lf 3309887) (lf 7010528444612839030810) (lf 3309887) (lf 3309887))) (node (node (lf 2617548835) (lf 8043744270026546003992) (lf 2617548835) (lf 2617548835)) (node (lf 13490487432) (lf 8855401027962940342330) (lf 13490487432) (lf 13490487432)) (node (lf 69826438324271) (lf 1130496975293464602) (lf 69826438324271) (lf 69826438324271)) (node (lf 3441009) (lf 12751536190) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1335429) (lf 3408255) (lf 1335429) (lf 1335429)) (node (lf 15369281699) (lf 1080947481909264408) (lf 15369281699) (lf 15369281699)) (node (lf 1053962173196812426) (lf 109964048711744) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1657386792662138960) (lf 137999447556128) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 81000833945388945089052676) (lf 1116991672695062580) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707655931444491223180) (lf 128649974611996) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232775721031) (lf 131948912214092) (lf 52232775721031) (lf 52232775721031)) (node (lf 2105595) (lf 1130511271360757822) (lf 2105595) (lf 2105595))) (node (node (lf 46732801155093) (lf 126450682986507) (lf 46732801155093) (lf 46732801155093)) (node (lf 1098977826827436180) (lf 9150620983040286703660) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123710025195727) (lf 8855446079352376918102) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195163) (lf 122055186694156) (lf 3195163) (lf 3195163))) (node (node (lf 119857170497674) (lf 8412526029114077249560) (lf 119857170497674) (lf 119857170497674)) (node (lf 106115691323553) (lf 1053942375477051446) (lf 106115691323553) (lf 106115691323553)) (node (lf 135255434215590) (lf 1130484879725854732) (lf 135255434215590) (lf 135255434215590)) (node (lf 3342667) (lf 8781505950983259668512) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630585349) (lf 981868290710913048) (lf 4630585349) (lf 4630585349)) (node (lf 10847144912193109417990) (lf 1026919677798285340) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 6375989323) (lf 8855419045659984740416) (lf 6375989323) (lf 6375989323)) (node (lf 1666396739890462770) (lf 16443031590) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1187975) (lf 864793387331960839) (lf 1187975) (lf 1187975)) (node (lf 62125695688749) (lf 1080981565829988380) (lf 62125695688749) (lf 62125695688749)) (node (lf 66526963769431) (lf 1117015860944044108) (lf 66526963769431) (lf 66526963769431)) (node (lf 17249018081) (lf 138003608223814) (lf 17249018081) (lf 17249018081))) (node (node (lf 84023517438318590189256710) (lf 1117012563684425818) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653868811560468630) (lf 1008905279020564532) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287299617) (lf 8855446081551400173658) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162411) (lf 96766955749396) (lf 3162411) (lf 3162411))) (node (node (lf 6375612447) (lf 837753099212242968) (lf 6375612447) (lf 6375612447)) (node (lf 15235326147) (lf 1116992771602710582) (lf 15235326147) (lf 15235326147)) (node (lf 130307900334283) (lf 1130488178797658132) (lf 130307900334283) (lf 130307900334283)) (node (lf 3162463) (lf 104464745218086) (lf 3162463) (lf 3162463)))) (node (node (node (lf 13221798021) (lf 5637373959) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 102260219002908) (lf 1400875) (lf 1400875)) (node (lf 12396716473473078771728) (lf 117661166649428) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 9224480056518695862450) (lf 1130517867088445482) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 9731940489) (lf 105562176585792) (lf 9731940489) (lf 9731940489)) (node (lf 12953460881) (lf 131949851967516) (lf 12953460881) (lf 12953460881)) (node (lf 6107521051) (lf 1117010363385823316) (lf 6107521051) (lf 6107521051)) (node (lf 3482023) (lf 138003608305758) (lf 3482023) (lf 3482023))) (node (node (lf 18143619768329) (lf 1117024658043895920) (lf 18143619768329) (lf 18143619768329)) (node (lf 9224227823600260169882) (lf 8855464075059188760628) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15772475619) (lf 1080987064327864416) (lf 15772475619) (lf 15772475619)) (node (lf 3473717) (lf 87970996813846) (lf 3473717) (lf 3473717))) (node (node (lf 87046201075363972919787536) (lf 963853888912982040) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 125357748953220) (lf 1035930175722324026) (lf 125357748953220) (lf 125357748953220)) (node (lf 15906676909) (lf 1130500273559961622) (lf 15906676909) (lf 15906676909)) (node (lf 3359083) (lf 93465468403754) (lf 3359083) (lf 3359083)))) (node (node (node (lf 10268844169) (lf 9329164316) (lf 10268844169) (lf 10268844169)) (node (lf 26941055131685) (lf 13422395420) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839151171) (lf 119860190232666) (lf 5839151171) (lf 5839151171)) (node (lf 16577781943) (lf 16845881406) (lf 16577781943) (lf 16577781943))) (node (node (lf 10134659219) (lf 131954818244720) (lf 10134659219) (lf 10134659219)) (node (lf 12282388643) (lf 981879282807177260) (lf 12282388643) (lf 12282388643)) (node (lf 696397) (lf 1080990361923141716) (lf 696397) (lf 696397)) (node (lf 3162383) (lf 7010456379322219577356) (lf 3162383) (lf 3162383))) (node (node (lf 84122707067016) (lf 1080947480969052184) (lf 84122707067016) (lf 84122707067016)) (node (lf 69823216705583) (lf 8043645207327418089526) (lf 69823216705583) (lf 69823216705583)) (node (lf 1099004218327990436) (lf 1130491476527284232) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3408193) (lf 10335617050) (lf 3408193) (lf 3408193))) (node (node (lf 11208532131) (lf 8634040080386325397528) (lf 11208532131) (lf 11208532131)) (node (lf 50033081294923) (lf 8634058113476532584506) (lf 50033081294923) (lf 50033081294923)) (node (lf 110621361578709332299202606) (lf 137999044624410) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3391859) (lf 720966) (lf 3391859) (lf 3391859)))))) (node (node (node (node (node (lf 155653) (lf 3408249) (lf 13959364688) (lf 155653)) (node (lf 12013887651) (lf 8486511163792654336024) (lf 12013887651) (lf 12013887651)) (node (lf 58829979607107) (lf 8634112156672061128762) (lf 58829979607107) (lf 58829979607107)) (node (lf 1080995317913796814) (lf 1130534358689366042) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 106507) (lf 981879286095626284) (lf 106507) (lf 106507)) (node (lf 1351104630041640972) (lf 125357748158492) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14430134419) (lf 1117018065336205412) (lf 14430134419) (lf 14430134419)) (node (lf 206716307161192) (lf 16845979722) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 12013723795) (lf 119856096297036) (lf 12013723795) (lf 12013723795)) (node (lf 29140480991253) (lf 1035922479140995116) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332690034775) (lf 1117024657037197396) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326223) (lf 91268860657676) (lf 3326223) (lf 3326223))) (node (node (lf 50029859676187) (lf 7895981166252251250712) (lf 50029859676187) (lf 50029859676187)) (node (lf 105565935583414) (lf 100061195894838) (lf 105565935583414) (lf 105565935583414)) (node (lf 61029942616103) (lf 16442785800) (lf 61029942616103) (lf 61029942616103)) (node (lf 3227973) (lf 909811793030365210) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1204363) (lf 83571943637016) (lf 1204363) (lf 1204363)) (node (lf 15369347237) (lf 94563100622876) (lf 15369347237) (lf 15369347237)) (node (lf 42336231399437) (lf 105561572606016) (lf 42336231399437) (lf 42336231399437)) (node (lf 141303419117745) (lf 16443015204) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 774698310208405636) (lf 100064618446902) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288719399) (lf 119852807913500) (lf 3288719399) (lf 3288719399)) (node (lf 103367511405016791359471638) (lf 1080981565829988428) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2105533) (lf 1130525565012131902) (lf 2105533) (lf 2105533))) (node (node (lf 99516071190675) (lf 1035945571099918422) (lf 99516071190675) (lf 99516071190675)) (node (lf 11437512784544503578662) (lf 1116987274044571692) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123160269373646) (lf 9150611998930776129622) (lf 123160269373646) (lf 123160269373646)) (node (lf 3178785) (lf 84672327663636) (lf 3178785) (lf 3178785))) (node (node (lf 2214830107) (lf 6863008534118911098904) (lf 2214830107) (lf 2214830107)) (node (lf 1153027620231151776) (lf 9150548930943806783542) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 66528037642343) (lf 1130494775330652172) (lf 66528037642343) (lf 66528037642343)) (node (lf 3293521) (lf 792723701350400036) (lf 3293521) (lf 3293521)))) (node (node (node (lf 4630683653) (lf 83571944439832) (lf 4630683653) (lf 4630683653)) (node (lf 1035927981061849222) (lf 837769590141796380) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027448523) (lf 1053947874377547840) (lf 14027448523) (lf 14027448523)) (node (lf 2007219) (lf 1130517866820010022) (lf 2007219) (lf 2007219))) (node (node (lf 1187857) (lf 981886979388424199) (lf 1187857) (lf 1187857)) (node (lf 62126769446929) (lf 1117015860944044060) (lf 62126769446929) (lf 62126769446929)) (node (lf 66526426865689) (lf 1080990361923141708) (lf 66526426865689) (lf 66526426865689)) (node (lf 3187075) (lf 1130525565817438282) (lf 3187075) (lf 3187075))) (node (node (lf 118209782161559) (lf 123154631475296) (lf 118209782161559) (lf 118209782161559)) (node (lf 105016045559979) (lf 963869282075836468) (lf 105016045559979) (lf 105016045559979)) (node (lf 140752589668512) (lf 8855473103149164445786) (lf 140752589668512) (lf 140752589668512)) (node (lf 3440941) (lf 9932832788) (lf 3440941) (lf 3440941))) (node (node (lf 6375596055) (lf 864774696976515096) (lf 6375596055) (lf 6375596055)) (node (lf 55531042086981) (lf 8412580091001303466042) (lf 55531042086981) (lf 55531042086981)) (node (lf 129207851638955) (lf 16845537300) (lf 129207851638955) (lf 129207851638955)) (node (lf 3342687) (lf 11140792358) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1122439) (lf 119856096296988) (lf 1122439) (lf 1122439)) (node (lf 90068884532267570048622602) (lf 102263037575196) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 123709085524113) (lf 131954818023508) (lf 123709085524113) (lf 123709085524113)) (node (lf 8121147495) (lf 16443113520) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879456905) (lf 1008911876090232839) (lf 11879456905) (lf 11879456905)) (node (lf 1466419) (lf 7084387488397454164012) (lf 1466419) (lf 1466419)) (node (lf 1126021967331868874) (lf 119855223881812) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3211529) (lf 87970057289736) (lf 3211529) (lf 3211529))) (node (node (lf 48929945329673) (lf 819738698689249304) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953559213) (lf 837769591349788726) (lf 12953559213) (lf 12953559213)) (node (lf 8634112179769926238370) (lf 8855491124144743727206) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3522871) (lf 855766397270605846) (lf 3522871) (lf 3522871))) (node (node (lf 123708011454609) (lf 1008889885857841176) (lf 123708011454609) (lf 123708011454609)) (node (lf 12027736550504384708614) (lf 981886979388637242) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 69826572574823) (lf 1130514567211335702) (lf 69826572574823) (lf 69826572574823)) (node (lf 3162479) (lf 11812012080) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 286739) (lf 3506553) (lf 852056) (lf 286739)) (node (lf 55528894275619) (lf 8855464059666025971736) (lf 55528894275619) (lf 55528894275619)) (node (lf 120410416439491) (lf 1053944575842664506) (lf 120410416439491) (lf 120410416439491)) (node (lf 131957436235982) (lf 16442982432) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1155211) (lf 1116987274648551468) (lf 1155211) (lf 1155211)) (node (lf 103915460059301) (lf 13422805020) (lf 103915460059301) (lf 103915460059301)) (node (lf 5704933397) (lf 1117024662405972080) (lf 5704933397) (lf 5704933397)) (node (lf 140754200477940) (lf 2056280) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1220629) (lf 136348502523980) (lf 1220629) (lf 1220629)) (node (lf 169328347742228) (lf 94566456393772) (lf 169328347742228) (lf 169328347742228)) (node (lf 69825364418639) (lf 8486484176279750525014) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162391) (lf 792710506137124876) (lf 3162391) (lf 3162391))) (node (node (lf 50031738707987) (lf 9150359763266782461976) (lf 50031738707987) (lf 50031738707987)) (node (lf 12819316918) (lf 1053942375476985910) (lf 12819316918) (lf 12819316918)) (node (lf 108203214782563847118798918) (lf 1130514566271811592) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227975) (lf 7674593220167616217120) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597587) (lf 810731505138958360) (lf 1597587) (lf 1597587)) (node (lf 125906229436549) (lf 1116987273641295900) (lf 125906229436549) (lf 125906229436549)) (node (lf 5167947789) (lf 1026926274868314176) (lf 5167947789) (lf 5167947789)) (node (lf 9445818464107209818288) (lf 1130514568150859812) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 253969) (lf 1008906381418037302) (lf 253969) (lf 253969)) (node (lf 4228243499) (lf 128649974677532) (lf 4228243499) (lf 4228243499)) (node (lf 122060220809366) (lf 1026940568519524428) (lf 122060220809366) (lf 122060220809366)) (node (lf 1153058959936815292) (lf 138001863344196) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 98966248267922) (lf 117656804900950) (lf 98966248267922) (lf 98966248267922)) (node (lf 105015642742935) (lf 900825490670485556) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510338137) (lf 1035945570495938646) (lf 6510338137) (lf 6510338137)) (node (lf 3326241) (lf 7010483405318030360596) (lf 3326241) (lf 3326241))) (node (node (lf 18143888187405) (lf 8264961083723387158552) (lf 18143888187405) (lf 18143888187405)) (node (lf 1597507) (lf 8855464076158700388406) (lf 1597507) (lf 1597507)) (node (lf 1621361844068098148) (lf 16845471756) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3359063) (lf 11006705700) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11074084997) (lf 100064886702108) (lf 11074084997) (lf 11074084997)) (node (lf 11879620745) (lf 100061195714588) (lf 11879620745) (lf 11879620745)) (node (lf 16040714443) (lf 119860189937740) (lf 16040714443) (lf 16040714443)) (node (lf 2023603) (lf 1130534359494672422) (lf 2023603) (lf 2023603))) (node (node (lf 5435957261) (lf 1035930178205564986) (lf 5435957261) (lf 5435957261)) (node (lf 11216124835161333678096) (lf 1117018059967332380) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 12691900407449987498008) (lf 136347898544204) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3252619) (lf 1103503968455868496) (lf 3252619) (lf 3252619))) (node (node (lf 7896026202252887867526) (lf 1117018059967332363) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015911276699) (lf 1053941275965423668) (lf 105015911276699) (lf 105015911276699)) (node (lf 6913040483) (lf 1053962168028708954) (lf 6913040483) (lf 6913040483)) (node (lf 3244337) (lf 855765298966937620) (lf 3244337) (lf 3244337))) (node (node (lf 35736342732825) (lf 864774699795087384) (lf 35736342732825) (lf 35736342732825)) (node (lf 11953940565911115702276) (lf 9150449853951027707962) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 9224435015574619766954) (lf 137998642249748) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3424613) (lf 8781505954281794551846) (lf 3424613) (lf 3424613)))) (node (node (node (lf 9739988966106397196292) (lf 126453166161948) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 129205167022243) (lf 963875879145439260) (lf 129205167022243) (lf 129205167022243)) (node (lf 1008921229322158224) (lf 1026938376207237206) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8523800663) (lf 1130514568956166192) (lf 8523800663) (lf 8523800663))) (node (node (lf 14027202705) (lf 1080969471201902599) (lf 14027202705) (lf 14027202705)) (node (lf 3557187603) (lf 8486340038001930223660) (lf 3557187603) (lf 3557187603)) (node (lf 794715) (lf 1117015860944044116) (lf 794715) (lf 794715)) (node (lf 3326217) (lf 122054918258696) (lf 3326217) (lf 3326217))) (node (node (lf 88520954929301) (lf 83567984214040) (lf 88520954929301) (lf 88520954929301)) (node (lf 35738356244535) (lf 8264979114614571089974) (lf 35738356244535) (lf 35738356244535)) (node (lf 1603338648727339076) (lf 1080990362862747750) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3162431) (lf 720660609754202138) (lf 3162431) (lf 3162431))) (node (node (lf 123158188531856) (lf 1080947480969510936) (lf 123158188531856) (lf 123158188531856)) (node (lf 13960290500) (lf 102263037788218) (lf 13960290500) (lf 13960290500)) (node (lf 69826438324327) (lf 1130534358420930582) (lf 69826438324327) (lf 69826438324327)) (node (lf 3342703) (lf 111063425695806) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 15972810856) (lf 1106053)) (node (lf 10773348923200854310916) (lf 1035911485635477528) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 981897982089117834) (lf 963880284305670208) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129856913457) (lf 1130514567882424352) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1155085) (lf 98965106884660) (lf 1155085) (lf 1155085)) (node (lf 130304007577741) (lf 123151745384476) (lf 130304007577741) (lf 130304007577741)) (node (lf 5704818709) (lf 125351037141068) (lf 5704818709) (lf 5704818709)) (node (lf 2056427) (lf 2056296) (lf 2056427) (lf 2056427))) (node (node (lf 29139004497941) (lf 119856096297044) (lf 29139004497941) (lf 29139004497941)) (node (lf 103915996881045) (lf 9150593961442522431532) (lf 103915996881045) (lf 103915996881045)) (node (lf 105785658228184424395685918) (lf 981902374967394390) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3326231) (lf 111060070252556) (lf 3326231) (lf 3326231))) (node (node (lf 85232590957989897410068490) (lf 810731501447970840) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 175926223028256) (lf 981884780365381686) (lf 175926223028256) (lf 175926223028256)) (node (lf 135255904018658) (lf 1130525561388253192) (lf 135255904018658) (lf 135255904018658)) (node (lf 3162443) (lf 10738270240) (lf 3162443) (lf 3162443)))) (node (node (node (lf 872488965) (lf 83571944095768) (lf 872488965) (lf 872488965)) (node (lf 10846928735012479320070) (lf 963869282075574300) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 6376005711) (lf 8265105220901695832128) (lf 6376005711) (lf 6376005711)) (node (lf 974899) (lf 1130534359360454692) (lf 974899) (lf 974899))) (node (node (lf 647215) (lf 1080963975456096310) (lf 647215) (lf 647215)) (node (lf 7449600047) (lf 981902372551442460) (lf 7449600047) (lf 7449600047)) (node (lf 53332287348821) (lf 1026943867054456908) (lf 53332287348821) (lf 53332287348821)) (node (lf 1720444884563509310) (lf 138002668585030) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1237015) (lf 1035947770391609434) (lf 1237015) (lf 1237015)) (node (lf 1107989974220161174) (lf 1117002670831239220) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332690018337) (lf 8412724223781565628506) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211559) (lf 91269397528596) (lf 3211559) (lf 3211559))) (node (node (lf 2214846491) (lf 9150404799263056248856) (lf 2214846491) (lf 2214846491)) (node (lf 5033746499) (lf 1035927978309894198) (lf 5033746499) (lf 5033746499)) (node (lf 1630363545429098538) (lf 1130517865075179532) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3277145) (lf 93469628776486) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13221601413) (lf 5100503047) (lf 13221601413) (lf 13221601413)) (node (lf 11141415048) (lf 100064014286876) (lf 11141415048) (lf 11141415048)) (node (lf 62128917192781) (lf 131954818023500) (lf 62128917192781) (lf 62128917192781)) (node (lf 1859795) (lf 1130507971483648042) (lf 1859795) (lf 1859795))) (node (node (lf 3288604689) (lf 1116994971498381370) (lf 3288604689) (lf 3288604689)) (node (lf 16174686381) (lf 1117019159478976540) (lf 16174686381) (lf 16174686381)) (node (lf 6376087579) (lf 1035945568885194836) (lf 6376087579) (lf 6376087579)) (node (lf 3326211) (lf 16442523736) (lf 3326211) (lf 3326211))) (node (node (lf 18143619768341) (lf 1117019160754192486) (lf 18143619768341) (lf 18143619768341)) (node (lf 9224227824150620029082) (lf 8412679166894570913844) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15772459235) (lf 1026943868799320160) (lf 15772459235) (lf 15772459235)) (node (lf 3375413) (lf 81370840498196) (lf 3375413) (lf 3375413))) (node (node (lf 87045020344130017658339344) (lf 1117002668952191000) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 109964384813188) (lf 981894682412531770) (lf 109964384813188) (lf 109964384813188)) (node (lf 15906726061) (lf 1130491477466808342) (lf 15906726061) (lf 15906726061)) (node (lf 3457383) (lf 11409227818) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1188963496839159814) (lf 136348502523932) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 8633913990596238000266) (lf 1035933474257109020) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5839167571) (lf 117661166977110) (lf 5839167571) (lf 5839167571)) (node (lf 16712130775) (lf 138000521297968) (lf 16712130775) (lf 16712130775))) (node (node (lf 1812111379) (lf 13422878804) (lf 1812111379) (lf 1812111379)) (node (lf 12148170915) (lf 109962706190380) (lf 12148170915) (lf 12148170915)) (node (lf 794709) (lf 1117018059967332436) (lf 794709) (lf 794709)) (node (lf 3260685) (lf 81373255860236) (lf 3260685) (lf 3260685))) (node (node (lf 720660063086346376) (lf 1026904284635299864) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 69823350956079) (lf 9150422830154240180278) (lf 69823350956079) (lf 69823350956079)) (node (lf 130307497435301) (lf 1117024657439916144) (lf 130307497435301) (lf 130307497435301)) (node (lf 3326271) (lf 765696604954247194) (lf 3326271) (lf 3326271))) (node (node (lf 2885984291) (lf 8265105198911463276568) (lf 2885984291) (lf 2885984291)) (node (lf 13960290440) (lf 8265123232001670463546) (lf 13960290440) (lf 13960290440)) (node (lf 69826438291503) (lf 1130500273828397082) (lf 69826438291503) (lf 69826438291503)) (node (lf 3457393) (lf 130854635290686) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1597573) (lf 3441023) (lf 1597573) (lf 1597573)) (node (lf 125905692565667) (lf 1116976278928293912) (lf 125905692565667) (lf 125905692565667)) (node (lf 8634058124478159274122) (lf 105558754033728) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1657386792662138928) (lf 1130534359092019232) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 81000834017446539126980612) (lf 1116991672963498036) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709976289488486540) (lf 131948912148508) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232775720983) (lf 136347495596108) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056429) (lf 138001460543550) (lf 2056429) (lf 2056429))) (node (node (lf 46732801187861) (lf 126453166162004) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857884217955877012) (lf 1035922480751755308) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123710025162959) (lf 9150593984532266614870) (lf 123710025162959) (lf 123710025162959)) (node (lf 3244315) (lf 9396092940) (lf 3244315) (lf 3244315))) (node (node (lf 119859250946186) (lf 8486313005409049673752) (lf 119859250946186) (lf 119859250946186)) (node (lf 106115557105825) (lf 1080963973643927606) (lf 106115557105825) (lf 106115557105825)) (node (lf 135255904018598) (lf 1130485979237498892) (lf 135255904018598) (lf 135255904018598)) (node (lf 3178833) (lf 91270471270436) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1409392645) (lf 1026904286984699928) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 1035926877187244060) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731147) (lf 981890280339488832) (lf 7449731147) (lf 7449731147)) (node (lf 2023669) (lf 16845684774) (lf 2023669) (lf 2023669))) (node (node (lf 1695889) (lf 864793392365174842) (lf 1695889) (lf 1695889)) (node (lf 62126769446959) (lf 119855223881756) (lf 62126769446959) (lf 62126769446959)) (node (lf 53332287348761) (lf 123153758814284) (lf 53332287348761) (lf 53332287348761)) (node (lf 17249018049) (lf 16845176902) (lf 17249018049) (lf 17249018049))) (node (node (lf 84023517546404981246148614) (lf 119855828156506) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1531963) (lf 1026919677798481972) (lf 1531963) (lf 1531963)) (node (lf 123710025113761) (lf 9150593986731289870426) (lf 123710025113761) (lf 123710025113761)) (node (lf 3195179) (lf 792714905257377812) (lf 3195179) (lf 3195179))) (node (node (lf 2080595991) (lf 7896044216647034552344) (lf 2080595991) (lf 2080595991)) (node (lf 14161633475) (lf 864793388137316410) (lf 14161633475) (lf 14161633475)) (node (lf 130307900137643) (lf 1130491477332590612) (lf 130307900137643) (lf 130307900137643)) (node (lf 3211615) (lf 107763280150566) (lf 3211615) (lf 3211615)))) (node (node (node (lf 73735) (lf 9060384796) (lf 73735) (lf 73735)) (node (lf 58827831877675) (lf 981886979388424220) (lf 58827831877675) (lf 58827831877675)) (node (lf 123709085573321) (lf 119860189937748) (lf 123709085573321) (lf 123709085573321)) (node (lf 2040053) (lf 138000118513706) (lf 2040053) (lf 2040053))) (node (node (lf 10805715085) (lf 105562176651328) (lf 10805715085) (lf 10805715085)) (node (lf 16174817457) (lf 136347898544156) (lf 16174817457) (lf 16174817457)) (node (lf 52232909840411) (lf 117656200593492) (lf 52232909840411) (lf 52232909840411)) (node (lf 3514795) (lf 1130534363252768862) (lf 3514795) (lf 3514795))) (node (node (lf 48930482233367) (lf 1117024657037197323) (lf 48930482233367) (lf 48930482233367)) (node (lf 12953559227) (lf 9150611980239078457396) (lf 12953559227) (lf 12953559227)) (node (lf 15504007363) (lf 1117015861346893920) (lf 15504007363) (lf 15504007363)) (node (lf 3522869) (lf 91269531746326) (lf 3522869) (lf 3522869))) (node (node (lf 87046201075363972785569808) (lf 1035911484024651800) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 56630687883331) (lf 1053944574500241466) (lf 56630687883331) (lf 56630687883331)) (node (lf 1080994218402152620) (lf 16442900502) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3391851) (lf 104465416306736) (lf 3391851) (lf 3391851)))) (node (node (node (lf 110511187435657) (lf 837764098019508268) (lf 110511187435657) (lf 110511187435657)) (node (lf 26941055131661) (lf 13422460956) (lf 26941055131661) (lf 26941055131661)) (node (lf 5839151123) (lf 1117015866312949856) (lf 5839151123) (lf 5839151123)) (node (lf 16577650871) (lf 16443277380) (lf 16577650871) (lf 16577650871))) (node (node (lf 10403094675) (lf 5637767175) (lf 10403094675) (lf 10403094675)) (node (lf 12282388627) (lf 1116987273641558060) (lf 12282388627) (lf 12282388627)) (node (lf 696349) (lf 1117019159478976596) (lf 696349) (lf 696349)) (node (lf 3211535) (lf 87970325725196) (lf 3211535) (lf 3211535))) (node (node (lf 87971199107208) (lf 1116976278524887064) (lf 87971199107208) (lf 87971199107208)) (node (lf 96111964126363120197550110) (lf 8412580088802280210486) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9003074083391570215076) (lf 1130493675550572552) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440961) (lf 7453340374375221149722) (lf 3440961) (lf 3440961))) (node (node (lf 11476967587) (lf 8855401009271242670104) (lf 11476967587) (lf 11476967587)) (node (lf 58829174317131) (lf 8855419042361449857082) (lf 58829174317131) (lf 58829174317131)) (node (lf 132507192090855) (lf 1130514567479771162) (lf 132507192090855) (lf 132507192090855)) (node (lf 3424627) (lf 852038) (lf 3424627) (lf 3424627)))))) (node (node (node (node (node (lf 286725) (lf 3424633) (lf 122059750096976) (lf 286725)) (node (lf 15235113123) (lf 9150593950447406153752) (lf 15235113123) (lf 15235113123)) (node (lf 99739700883462732043010058) (lf 8855473085556978401338) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131957436268774) (lf 1130494776672829472) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 221195) (lf 1035922481624170540) (lf 221195) (lf 221195)) (node (lf 1351106279510409228) (lf 126457259802652) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14698569923) (lf 1053968770064531558) (lf 14698569923) (lf 14698569923)) (node (lf 206716307161176) (lf 16443375696) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14161207443) (lf 123154362794060) (lf 14161207443) (lf 14161207443)) (node (lf 169328347856932) (lf 1053936877918912556) (lf 169328347856932) (lf 169328347856932)) (node (lf 69825498701915) (lf 131949851967572) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195157) (lf 765688908372852748) (lf 3195157) (lf 3195157))) (node (node (lf 50029725442067) (lf 8412490000317058220056) (lf 50029725442067) (lf 50029725442067)) (node (lf 105565935583414) (lf 963870381587398710) (lf 105565935583414) (lf 105565935583414)) (node (lf 57731273252903) (lf 16845438984) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342661) (lf 84669375381530) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1335435) (lf 83572212072472) (lf 1335435) (lf 1335435)) (node (lf 12148056197) (lf 94563637493788) (lf 12148056197) (lf 12148056197)) (node (lf 5436448837) (lf 963875879145603136) (lf 5436448837) (lf 5436448837)) (node (lf 1153054011731837136) (lf 16845668388) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 94567664820362) (lf 100064618512438) (lf 94567664820362) (lf 94567664820362)) (node (lf 4228259887) (lf 123151745450012) (lf 4228259887) (lf 4228259887)) (node (lf 122609976631447) (lf 1117010363385823308) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007277) (lf 138001460822078) (lf 2007277) (lf 2007277))) (node (node (lf 99516071190661) (lf 1035945571368353878) (lf 99516071190661) (lf 99516071190661)) (node (lf 11437512784544503578646) (lf 6863008549512073887796) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123160269340878) (lf 1026938371241181270) (lf 123160269340878) (lf 123160269340878)) (node (lf 3211553) (lf 7010456383720266088468) (lf 3211553) (lf 3211553))) (node (node (lf 15944730714125) (lf 7084369463003828371480) (lf 15944730714125) (lf 15944730714125)) (node (lf 9445602264933595480224) (lf 8486484158687564480566) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 66528037642341) (lf 1130496974353940492) (lf 66528037642341) (lf 66528037642341)) (node (lf 3342673) (lf 104464611000356) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4630814725) (lf 94567328481308) (lf 4630814725) (lf 4630814725)) (node (lf 11879637157) (lf 864791188308672540) (lf 11879637157) (lf 11879637157)) (node (lf 14966989007) (lf 1116998269160849472) (lf 14966989007) (lf 14966989007)) (node (lf 2056439) (lf 137999850078246) (lf 2056439) (lf 2056439))) (node (node (lf 1140957193) (lf 981886982408585274) (lf 1140957193) (lf 1140957193)) (node (lf 11215908654132681342992) (lf 123153758814236) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526963769369) (lf 1117019159478976588) (lf 66526963769369) (lf 66526963769369)) (node (lf 3195139) (lf 138002266128458) (lf 3195139) (lf 3195139))) (node (node (lf 118209782145171) (lf 1035953267681312868) (lf 118209782145171) (lf 118209782145171)) (node (lf 103916399648923) (lf 981883680853753908) (lf 103916399648923) (lf 103916399648923)) (node (lf 1153045214564843680) (lf 9150621008329054142554) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3522861) (lf 122055723565076) (lf 3522861) (lf 3522861))) (node (node (lf 6375858207) (lf 7896071238244798824472) (lf 6375858207) (lf 6375858207)) (node (lf 11953868503918561476612) (lf 8486367067296275890234) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 9224444023324234498250) (lf 134700107087892) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3514795) (lf 122056931524646) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1237127) (lf 123154631229468) (lf 1237127) (lf 1237127)) (node (lf 90068884532267569981440010) (lf 109964048203804) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 132505178546321) (lf 136352864600148) (lf 132505178546321) (lf 132505178546321)) (node (lf 8121147479) (lf 16845766704) (lf 8121147479) (lf 8121147479))) (node (node (lf 14026940553) (lf 1008911876090232843) (lf 14026940553) (lf 14026940553)) (node (lf 3691421747) (lf 837764093791649836) (lf 3691421747) (lf 3691421747)) (node (lf 1126021967331868826) (lf 1026943867054456916) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3227913) (lf 91268592222216) (lf 3227913) (lf 3227913))) (node (node (lf 48930482233353) (lf 837753097467166744) (lf 48930482233353) (lf 48930482233353)) (node (lf 12685058221) (lf 837769591886659638) (lf 12685058221) (lf 12685058221)) (node (lf 1876069) (lf 9150639029324633423974) (lf 1876069) (lf 1876069)) (node (lf 3359035) (lf 855766399552307222) (lf 3359035) (lf 3359035))) (node (node (lf 105563922038928) (lf 1026904284635758616) (lf 105563922038928) (lf 105563922038928)) (node (lf 12027736550504854511622) (lf 1026922976333430842) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 62129856897071) (lf 1130517865746268182) (lf 62129856897071) (lf 62129856897071)) (node (lf 3244399) (lf 96764003287088) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 548883) (lf 3539321) (lf 15972810840) (lf 548883)) (node (lf 55528894341157) (lf 9150611964845915668504) (lf 55528894341157) (lf 55528894341157)) (node (lf 129207314800843) (lf 1080966173606936634) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407344877774) (lf 16845635616) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1269899) (lf 1116987274916986924) (lf 1269899) (lf 1269899)) (node (lf 95119232770189) (lf 5637767196) (lf 95119232770189) (lf 95119232770189)) (node (lf 5973385285) (lf 117653516222540) (lf 5973385285) (lf 5973385285)) (node (lf 140754200477940) (lf 16443490398) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 29138736029715) (lf 136348770959436) (lf 29138736029715) (lf 29138736029715)) (node (lf 103915996995749) (lf 8265105209906579554348) (lf 103915996995749) (lf 103915996995749)) (node (lf 69825364418591) (lf 8634058128869695373398) (lf 69825364418591) (lf 69825364418591)) (node (lf 3211543) (lf 792710507210866700) (lf 3211543) (lf 3211543))) (node (node (lf 85231410240267290920763402) (lf 774702707247513624) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1581121) (lf 1080963973643862070) (lf 1581121) (lf 1581121)) (node (lf 108203214782563847118798886) (lf 1130517864806744072) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260743) (lf 104464342564896) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597603) (lf 819738704125280280) (lf 1597603) (lf 1597603)) (node (lf 8412526040113556504708) (lf 109963242799132) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1695823) (lf 1080969471202066496) (lf 1695823) (lf 1695823)) (node (lf 1153054011731607728) (lf 1130517866685792292) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 647185) (lf 1026920779659116598) (lf 647185) (lf 647185)) (node (lf 7449468971) (lf 131948912214044) (lf 7449468971) (lf 7449468971)) (node (lf 135254360342678) (lf 1080983764853276748) (lf 135254360342678) (lf 135254360342678)) (node (lf 69826438225983) (lf 138001863475268) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 810731505810817156) (lf 117657073336406) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 135802505322647) (lf 109963243061300) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510338129) (lf 9150666042126304673878) (lf 6510338129) (lf 6510338129)) (node (lf 3195173) (lf 720657311219318804) (lf 3195173) (lf 3195173))) (node (node (lf 2214830101) (lf 8486322012608304431128) (lf 2214830101) (lf 2214830101)) (node (lf 4765294659) (lf 1026920779055136822) (lf 4765294659) (lf 4765294659)) (node (lf 1925227) (lf 1130507969470382092) (lf 1925227) (lf 1925227)) (node (lf 3490135) (lf 130852890460196) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13221568645) (lf 102258473926663) (lf 13221568645) (lf 13221568645)) (node (lf 96768164659336) (lf 1008906378532012060) (lf 96768164659336) (lf 96768164659336)) (node (lf 16040845519) (lf 123158724870220) (lf 16040845519) (lf 16040845519)) (node (lf 2056419) (lf 1130500274902138922) (lf 2056419) (lf 2056419))) (node (node (lf 2214731785) (lf 1053944574500093959) (lf 2214731785) (lf 2214731785)) (node (lf 11216124835161333661712) (lf 125352782102556) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 12691900407449987481624) (lf 981902372551442516) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3260675) (lf 1130525566220091472) (lf 3260675) (lf 3260675))) (node (node (lf 963870386017198214) (lf 1117018061242564708) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 105015911211163) (lf 1080962874132299828) (lf 105015911211163) (lf 105015911211163)) (node (lf 7181475939) (lf 1080983765792981082) (lf 7181475939) (lf 7181475939)) (node (lf 3260721) (lf 855765300040679444) (lf 3260721) (lf 3260721))) (node (node (lf 53328528777241) (lf 109961364013080) (lf 53328528777241) (lf 53328528777241)) (node (lf 125907571876035) (lf 864793391492759610) (lf 125907571876035) (lf 125907571876035)) (node (lf 9224444022773874507946) (lf 1103512760522489876) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3457381) (lf 91266445148198) (lf 3457381) (lf 3457381)))) (node (node (node (lf 9739988966106397196292) (lf 128652189450268) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 837764100167843978) (lf 981890277923356700) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1080978823360086160) (lf 1053959973971509334) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 8523800631) (lf 1130517867491098672) (lf 8523800631) (lf 8523800631))) (node (node (lf 7674638256168252833928) (lf 1080969473014235200) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3959873587) (lf 864785691555921964) (lf 3959873587) (lf 3959873587)) (node (lf 745557) (lf 123153758814292) (lf 745557) (lf 745557)) (node (lf 3178765) (lf 9127657480) (lf 3178765) (lf 3178765))) (node (node (lf 84122774184073) (lf 83568521084952) (lf 84122774184073) (lf 84122774184073)) (node (lf 69823350956091) (lf 8412553067204515938358) (lf 69823350956091) (lf 69823350956091)) (node (lf 1603338648727339044) (lf 1117019159881777254) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3244351) (lf 91269800181786) (lf 3244351) (lf 3244351))) (node (node (lf 1008911880453030032) (lf 1116976278525345816) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 114362699776136) (lf 8043744288718243676218) (lf 114362699776136) (lf 114362699776136)) (node (lf 61030076833871) (lf 1130491477735243802) (lf 61030076833871) (lf 61030076833871)) (node (lf 3375473) (lf 12751405118) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1138821) (lf 3359103) (lf 104460584681534) (lf 1138821)) (node (lf 11611185315) (lf 1053925884144992280) (lf 11611185315) (lf 11611185315)) (node (lf 1053955576127045770) (lf 981894682815184960) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 62129856716849) (lf 1130517866417356832) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 42334217805837) (lf 98965375320116) (lf 42334217805837) (lf 42334217805837)) (node (lf 6936768500368374268044) (lf 125351037075484) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12544182333624451366932) (lf 126450682986572) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2056411) (lf 16443621486) (lf 2056411) (lf 2056411))) (node (node (lf 46731190542357) (lf 123154362794068) (lf 46731190542357) (lf 46731190542357)) (node (lf 1098981675319574692) (lf 8634112148975479734316) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 105785658223678075989245982) (lf 8412724221582542372950) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3490073) (lf 114358605185036) (lf 3490073) (lf 3490073))) (node (node (lf 120409073868947) (lf 7896017195049270280216) (lf 120409073868947) (lf 120409073868947)) (node (lf 175926222913568) (lf 1008906378532257846) (lf 175926222913568) (lf 175926222913568)) (node (lf 1108016365720846502) (lf 137997836943368) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3195211) (lf 130852622024736) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1409359877) (lf 83572212531224) (lf 1409359877) (lf 1409359877)) (node (lf 10847144907794593103878) (lf 981883680853491740) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7449747535) (lf 9150548936441364922432) (lf 7449747535) (lf 7449747535)) (node (lf 811059) (lf 1130496976098770982) (lf 811059) (lf 811059))) (node (node (lf 81605370723245044590002182) (lf 1116992772206690358) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1450033) (lf 1008923970718318620) (lf 1450033) (lf 1450033)) (node (lf 66526426882133) (lf 1035951066443415628) (lf 66526426882133) (lf 66526426882133)) (node (lf 1720444884026638398) (lf 16845045830) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 47832447000599) (lf 1053962168901124186) (lf 47832447000599) (lf 47832447000599)) (node (lf 1107986125593821334) (lf 109963243405364) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332689952801) (lf 8486511200076538052698) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227943) (lf 93468420816916) (lf 3227943) (lf 3227943))) (node (node (lf 2214846487) (lf 819738703521300504) (lf 2214846487) (lf 2214846487)) (node (lf 13624713411) (lf 1053942376819408950) (lf 13624713411) (lf 13624713411)) (node (lf 1630361895557480490) (lf 1130525561656688652) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3342681) (lf 96768163708966) (lf 3342681) (lf 3342681)))) (node (node (node (lf 11074183301) (lf 5100503051) (lf 11074183301) (lf 11074183301)) (node (lf 11812520072) (lf 864793387331960860) (lf 11812520072) (lf 11812520072)) (node (lf 12396644407632502292496) (lf 136352864600140) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1859763) (lf 138000118366250) (lf 1859763) (lf 1859763))) (node (node (lf 5436088337) (lf 102263910547514) (lf 5436088337) (lf 5436088337)) (node (lf 132504104607917) (lf 126452293746716) (lf 132504104607917) (lf 132504104607917)) (node (lf 6107586635) (lf 1053959967663112276) (lf 6107586635) (lf 6107586635)) (node (lf 3350935) (lf 16845176920) (lf 3350935) (lf 3350935))) (node (node (lf 13745439023113) (lf 1117021359777448042) (lf 13745439023113) (lf 13745439023113)) (node (lf 9224227824150619963546) (lf 8855401024664405458996) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15369789635) (lf 9150621011627589025888) (lf 15369789635) (lf 15369789635)) (node (lf 3391797) (lf 1071938082557329428) (lf 3391797) (lf 3391797))) (node (node (lf 87046200935750735069642768) (lf 109961364357144) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1026930679425286276) (lf 102260219150394) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16175177957) (lf 1130494776001740822) (lf 16175177957) (lf 16175177957)) (node (lf 3211625) (lf 11409358890) (lf 3211625) (lf 3211625)))) (node (node (node (lf 10268778629) (lf 136348770959388) (lf 10268778629) (lf 10268778629)) (node (lf 1053944578863022218) (lf 1080969471201902620) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 6107603027) (lf 1035947774485250138) (lf 6107603027) (lf 6107603027)) (node (lf 16712130743) (lf 1130534360165761072) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570207763) (lf 13422911572) (lf 5570207763) (lf 5570207763)) (node (lf 12148170899) (lf 1035937877001551916) (lf 12148170899) (lf 12148170899)) (node (lf 794701) (lf 125352782102612) (lf 794701) (lf 794701)) (node (lf 3293453) (lf 7010429357724455305228) (lf 3293453) (lf 3293453))) (node (node (lf 720660063086346376) (lf 1035911484024258584) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 69823350956063) (lf 864791189114060854) (lf 69823350956063) (lf 69823350956063)) (node (lf 1099008066820260036) (lf 1130480481410842632) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3350935) (lf 104463939911706) (lf 3350935) (lf 3350935))) (node (node (lf 2886000675) (lf 8412679151501408124952) (lf 2886000675) (lf 2886000675)) (node (lf 114362699776136) (lf 8412697184591615311930) (lf 114362699776136) (lf 114362699776136)) (node (lf 110620845065368920025317422) (lf 16845586458) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3482023) (lf 111063828348996) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204359) (lf 3473791) (lf 1204359) (lf 1204359)) (node (lf 125906229436579) (lf 810742494416699420) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535388921925) (lf 981890277923455040) (lf 44535388921925) (lf 44535388921925)) (node (lf 1657386792661942320) (lf 1130494776941264932) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 81000834017453136398098442) (lf 837769595309211702) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 8707709974640019669132) (lf 136347495530524) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48934106488855) (lf 8456405068) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056381) (lf 1130514569895690302) (lf 2056381) (lf 2056381))) (node (node (lf 83417800140907063963435012) (lf 9060728916) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1098981675319459988) (lf 8855491092258906521644) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 122610245099727) (lf 1008923972731666518) (lf 122610245099727) (lf 122610245099727)) (node (lf 3277083) (lf 855760900920426508) (lf 3277083) (lf 3277083))) (node (node (lf 981886983751221386) (lf 8855247886883911794712) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 141300197630113) (lf 1116992771199762486) (lf 141300197630113) (lf 141300197630113)) (node (lf 1108016365720846502) (lf 1130488178260787212) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3211601) (lf 765702102512386084) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2483134469) (lf 1035911486239457304) (lf 2483134469) (lf 2483134469)) (node (lf 12282290339) (lf 1080962874132037660) (lf 12282290339) (lf 12282290339)) (node (lf 6375989319) (lf 1008911878103760960) (lf 6375989319) (lf 6375989319)) (node (lf 2056437) (lf 1130507971215212582) (lf 2056437) (lf 2056437))) (node (node (lf 1695883) (lf 109963646165050) (lf 1695883) (lf 1695883)) (node (lf 35737416605713) (lf 1026943867054456860) (lf 35737416605713) (lf 35737416605713)) (node (lf 66526426882073) (lf 1035953265466703948) (lf 66526426882073) (lf 66526426882073)) (node (lf 17248952545) (lf 138004682096710) (lf 17248952545) (lf 17248952545))) (node (node (lf 84023517546408279848181766) (lf 119856096591962) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 34638576050203) (lf 1035926877187440692) (lf 34638576050203) (lf 34638576050203)) (node (lf 141302345375905) (lf 1008926171754922074) (lf 141302345375905) (lf 141302345375905)) (node (lf 3244331) (lf 104463537258516) (lf 3244331) (lf 3244331))) (node (node (lf 4228112411) (lf 8043618169236979400728) (lf 4228112411) (lf 4228112411)) (node (lf 15235375299) (lf 864793388674187322) (lf 15235375299) (lf 15235375299)) (node (lf 131407411962059) (lf 1130494775867523092) (lf 131407411962059) (lf 131407411962059)) (node (lf 3244383) (lf 11140644902) (lf 3244383) (lf 3244383)))) (node (node (node (lf 188423) (lf 5637373963) (lf 188423) (lf 188423)) (node (lf 58827831894059) (lf 1008908577555300380) (lf 58827831894059) (lf 58827831894059)) (node (lf 132505178595529) (lf 123158724870228) (lf 132505178595529) (lf 132505178595529)) (node (lf 2007269) (lf 1130525563669954602) (lf 2007269) (lf 2007269))) (node (node (lf 11879456909) (lf 105562445086784) (lf 11879456909) (lf 11879456909)) (node (lf 16174686353) (lf 810742496564248620) (lf 16174686353) (lf 16174686353)) (node (lf 122610245066955) (lf 1008926169741606996) (lf 122610245066955) (lf 122610245066955)) (node (lf 3547567) (lf 138004682096744) (lf 3547567) (lf 3547567))) (node (node (lf 48929945346057) (lf 1117024658312331376) (lf 48929945346057) (lf 48929945346057)) (node (lf 12685107381) (lf 8855473082258443518004) (lf 12685107381) (lf 12685107381)) (node (lf 15504007331) (lf 1035953267077333092) (lf 15504007331) (lf 15504007331)) (node (lf 3359031) (lf 104463671476246) (lf 3359031) (lf 3359031))) (node (node (lf 106113677861009) (lf 1080947480969445400) (lf 106113677861009) (lf 106113677861009)) (node (lf 56630687948871) (lf 1080966172667117626) (lf 56630687948871) (lf 56630687948871)) (node (lf 1957999) (lf 16845553686) (lf 1957999) (lf 1957999)) (node (lf 3441003) (lf 114361021104176) (lf 3441003) (lf 3441003)))) (node (node (node (lf 13490069641) (lf 94567328743468) (lf 13490069641) (lf 13490069641)) (node (lf 24741897609229) (lf 117661166649372) (lf 24741897609229) (lf 24741897609229)) (node (lf 102157552558725185994768402) (lf 123158725116000) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2039929) (lf 2007110) (lf 2039929) (lf 2039929))) (node (node (lf 12013707411) (lf 9060384844) (lf 12013707411) (lf 12013707411)) (node (lf 12550824099) (lf 94566456328236) (lf 12550824099) (lf 12550824099)) (node (lf 630813) (lf 126452293746772) (lf 630813) (lf 630813)) (node (lf 3244303) (lf 7010483400919983849484) (lf 3244303) (lf 3244303))) (node (node (lf 87971199090824) (lf 83571339657240) (lf 87971199090824) (lf 87971199090824)) (node (lf 96114251527134608588390430) (lf 8486367065097252634678) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1099008066820014244) (lf 1130494775062216712) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3522881) (lf 855768597501820954) (lf 3522881) (lf 3522881))) (node (node (lf 12013838499) (lf 9150548914451132366872) (lf 12013838499) (lf 12013838499)) (node (lf 50032947060803) (lf 9150566947541339553850) (lf 50032947060803) (lf 50032947060803)) (node (lf 132507192090831) (lf 1130517866014703642) (lf 132507192090831) (lf 132507192090831)) (node (lf 3539315) (lf 15972810822) (lf 3539315) (lf 3539315)))))) (node (node (node (node (node (lf 548869) (lf 3449251) (lf 13959495760) (lf 548869)) (node (lf 8338730055520019054755) (lf 1008889887871205400) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291179273090748661770) (lf 1035930177333149754) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1080995317913796814) (lf 1130496975696117792) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 352267) (lf 1053936880133685292) (lf 352267) (lf 352267)) (node (lf 97318390292645) (lf 131954818023452) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569875) (lf 1080990367828803686) (lf 14698569875) (lf 14698569875)) (node (lf 206716307046488) (lf 16846028880) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 12013756563) (lf 126450682920971) (lf 12013756563) (lf 12013756563)) (node (lf 169328347856916) (lf 1080958476085788716) (lf 169328347856916) (lf 169328347856916)) (node (lf 69825498701911) (lf 8265123247394833252438) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227925) (lf 765688909446594572) (lf 3227925) (lf 3227925))) (node (node (lf 50031738724379) (lf 8486276976612030644248) (lf 50031738724379) (lf 50031738724379)) (node (lf 12886466746) (lf 981884780365316150) (lf 12886466746) (lf 12886466746)) (node (lf 56631493189671) (lf 1130507969201946632) (lf 56631493189671) (lf 56631493189671)) (node (lf 3162439) (lf 1071941381092212762) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597579) (lf 774702707851493400) (lf 1597579) (lf 1597579)) (node (lf 15369412773) (lf 981879282806915100) (lf 15369412773) (lf 15369412773)) (node (lf 44535388872717) (lf 981890277923520576) (lf 44535388872717) (lf 44535388872717)) (node (lf 1153054011731837104) (lf 1130507971080994852) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 94567463469188) (lf 963870384875814966) (lf 94567463469188) (lf 94567463469188)) (node (lf 7449485359) (lf 125351037141020) (lf 7449485359) (lf 7449485359)) (node (lf 135804653068439) (lf 117656200593484) (lf 135804653068439) (lf 135804653068439)) (node (lf 2007229) (lf 1130534361105285182) (lf 2007229) (lf 2007229))) (node (node (lf 810731505810817156) (lf 1080981567373705302) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11437512780695877238806) (lf 900822192135553076) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610177982670) (lf 8855473100950141190230) (lf 122610177982670) (lf 122610177982670)) (node (lf 3244321) (lf 693635713455046676) (lf 3244321) (lf 3244321))) (node (node (lf 1946378261) (lf 819738700702728216) (lf 1946378261) (lf 1946378261)) (node (lf 1153027620231053472) (lf 981884782781349942) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1621357445551800420) (lf 1130500272888872972) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3277139) (lf 11006574628) (lf 3277139) (lf 3277139)))) (node (node (node (lf 9463472261) (lf 98965106622492) (lf 9463472261) (lf 9463472261)) (node (lf 11208532105) (lf 109963377033244) (lf 11208532105) (lf 11208532105)) (node (lf 16040730831) (lf 13422461004) (lf 16040730831) (lf 16040730831)) (node (lf 2023651) (lf 1130525563401519142) (lf 2023651) (lf 2023651))) (node (node (lf 2214731789) (lf 981886982677020730) (lf 2214731789) (lf 2214731789)) (node (lf 11216124826914795126800) (lf 1035953265466703900) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12691792317210438565912) (lf 126452293746764) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3219847) (lf 1130534361910591562) (lf 3219847) (lf 3219847))) (node (node (lf 819738705199775878) (lf 1080989263955099748) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 103916399583387) (lf 1026919677798547508) (lf 103916399583387) (lf 103916399583387)) (node (lf 140752589553824) (lf 1035947769519194202) (lf 140752589553824) (lf 140752589553824)) (node (lf 3178801) (lf 9932963860) (lf 3178801) (lf 3178801))) (node (node (lf 1318945) (lf 8855301930079440338968) (lf 1318945) (lf 1318945)) (node (lf 11953940561512599404548) (lf 8633941019886220738618) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9224444023324234498218) (lf 1130517865612050452) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3375461) (lf 11140923430) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1368199) (lf 125351036682247) (lf 1368199) (lf 1368199)) (node (lf 129204227498147) (lf 105558217064476) (lf 129204227498147) (lf 129204227498147)) (node (lf 132506252353681) (lf 13422805076) (lf 132506252353681) (lf 132506252353681)) (node (lf 8121147447) (lf 1130507971886301232) (lf 8121147447) (lf 8121147447))) (node (node (lf 11879587985) (lf 1008911878976176192) (lf 11879587985) (lf 11879587985)) (node (lf 3959857203) (lf 837764094328520748) (lf 3959857203) (lf 3959857203)) (node (lf 1126021967331803290) (lf 1035951066443415636) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3260681) (lf 104462731952136) (lf 3260681) (lf 3260681))) (node (node (lf 10330573015638421454868) (lf 864774695634042904) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 864795044787683500) (lf 7896044233139708969014) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 57731139264549) (lf 1053968765098475622) (lf 57731139264549) (lf 57731139264549)) (node (lf 3391803) (lf 87971265249306) (lf 3391803) (lf 3391803))) (node (node (lf 123156108083344) (lf 1035911484024717336) (lf 123156108083344) (lf 123156108083344)) (node (lf 98531217821735768159698950) (lf 1035930175722389562) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 69826572574799) (lf 1130525562327777302) (lf 69826572574799) (lf 69826572574799)) (node (lf 3285391) (lf 107764890763326) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548899) (lf 3187075) (lf 14899019870) (lf 548899)) (node (lf 55528894275589) (lf 8855473066865280729112) (lf 55528894275589) (lf 55528894275589)) (node (lf 129207314768067) (lf 1116994970625966138) (lf 129207314768067) (lf 129207314768067)) (node (lf 1974385) (lf 1130507970812559392) (lf 1974385) (lf 1974385))) (node (node (lf 1400971) (lf 94567329153068) (lf 1400971) (lf 1400971)) (node (lf 97318390243469) (lf 117653516156956) (lf 97318390243469) (lf 97318390243469)) (node (lf 5973385237) (lf 119852807913548) (lf 5973385237) (lf 5973385237)) (node (lf 16712122612) (lf 16846143582) (lf 16712122612) (lf 16712122612))) (node (node (lf 29139004465171) (lf 117656804573268) (lf 29139004465171) (lf 29139004465171)) (node (lf 103915996995733) (lf 9150548925446248644652) (lf 103915996995733) (lf 103915996995733)) (node (lf 105784551419033653416149022) (lf 8855419057754612645974) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227927) (lf 104463000387596) (lf 3227927) (lf 3227927))) (node (node (lf 85232590831888008332066826) (lf 6862999526919656341528) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356162593) (lf 100064014467126) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407143526567) (lf 137997836812296) (lf 131407143526567) (lf 131407143526567)) (node (lf 3293511) (lf 10738139168) (lf 3293511) (lf 3293511)))) (node (node (node (lf 7158066364012550996100) (lf 864774695634010119) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 98961147199516) (lf 1368103) (lf 1368103)) (node (lf 5436465227) (lf 1116998268757901376) (lf 5436465227) (lf 5436465227)) (node (lf 1153054011597390000) (lf 1103503965503078436) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 385055) (lf 1035927978913873974) (lf 385055) (lf 385055)) (node (lf 4228243495) (lf 136347495596060) (lf 4228243495) (lf 4228243495)) (node (lf 135254830145686) (lf 1117012562409111628) (lf 135254830145686) (lf 135254830145686)) (node (lf 1720444884563640414) (lf 1130534361507938372) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 98966046916740) (lf 1008926172627337306) (lf 98966046916740) (lf 98966046916740)) (node (lf 855784546461073558) (lf 963880283500363828) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510338081) (lf 1080981566769725526) (lf 6510338081) (lf 6510338081)) (node (lf 3227941) (lf 90169885884436) (lf 3227941) (lf 3227941))) (node (node (lf 2214830093) (lf 8633895965198249279512) (lf 2214830093) (lf 2214830093)) (node (lf 5033730115) (lf 8634112154473037873206) (lf 5033730115) (lf 5033730115)) (node (lf 61030076604459) (lf 137998105100300) (lf 61030076604459) (lf 61030076604459)) (node (lf 3178841) (lf 8781505953182282924068) (lf 3178841) (lf 3178841)))) (node (node (node (lf 10000375941) (lf 102263909990428) (lf 10000375941) (lf 10000375941)) (node (lf 11812520100) (lf 1035927976698888220) (lf 11812520100) (lf 11812520100)) (node (lf 1071978771065200842) (lf 125357748158540) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 2056403) (lf 16443064362) (lf 2056403) (lf 2056403))) (node (node (lf 3288473609) (lf 1053944576715079738) (lf 3288473609) (lf 3288473609)) (node (lf 12953460909) (lf 1053968763756265500) (lf 12953460909) (lf 12953460909)) (node (lf 1794139) (lf 1008923970718318676) (lf 1794139) (lf 1794139)) (node (lf 3293443) (lf 138002668781648) (lf 3293443) (lf 3293443))) (node (node (lf 963870385950048390) (lf 1080990363466727526) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 102816351084699) (lf 1116991671688134708) (lf 102816351084699) (lf 102816351084699)) (node (lf 7181492323) (lf 1117012562812010586) (lf 7181492323) (lf 7181492323)) (node (lf 3309873) (lf 936830093333495828) (lf 3309873) (lf 3309873))) (node (node (lf 53330676293661) (lf 963880281621315608) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907571875973) (lf 109963645648954) (lf 125907571875973) (lf 125907571875973)) (node (lf 16175177963) (lf 1130534358286712852) (lf 16175177963) (lf 16175177963)) (node (lf 3539301) (lf 792726998811541546) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1188959098322862084) (lf 131948911755271) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1053936882281627786) (lf 1008911876090232860) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1080987069898670224) (lf 1080981571735781462) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7986798679) (lf 138000521166896) (lf 7986798679) (lf 7986798679))) (node (node (lf 1204243) (lf 105562445430848) (lf 1204243) (lf 1204243)) (node (lf 12282405043) (lf 864785692092792876) (lf 12282405043) (lf 12282405043)) (node (lf 745549) (lf 1035953265466703956) (lf 745549) (lf 745549)) (node (lf 3195149) (lf 130851011411976) (lf 3195149) (lf 3195149))) (node (node (lf 88520954929289) (lf 963853888912588824) (lf 88520954929289) (lf 88520954929289)) (node (lf 35738356211759) (lf 8486340043499488362550) (lf 35738356211759) (lf 35738356211759)) (node (lf 1603336999258325028) (lf 9150666053121420951658) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3277119) (lf 93468823470106) (lf 3277119) (lf 3277119))) (node (node (lf 1335331) (lf 83571340115992) (lf 1335331) (lf 1335331)) (node (lf 114362699776136) (lf 8412679170193105797178) (lf 114362699776136) (lf 114362699776136)) (node (lf 61030076833839) (lf 1130494776270176282) (lf 61030076833839) (lf 61030076833839)) (node (lf 3408241) (lf 122058542137406) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 8781650082664010203198) (lf 1204357)) (node (lf 12148056227) (lf 9150666008041444212760) (lf 12148056227) (lf 12148056227)) (node (lf 1053962173398212746) (lf 1008916280579457088) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 62129454063665) (lf 1130525562998865952) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 80999653353768227677749252) (lf 981883684142137396) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707709976289488486564) (lf 126450682920988) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1761367) (lf 128649974677580) (lf 1761367) (lf 1761367)) (node (lf 2056379) (lf 16846274670) (lf 2056379) (lf 2056379))) (node (node (lf 29138736029701) (lf 123154631229524) (lf 29138736029701) (lf 29138736029701)) (node (lf 1098981675319574676) (lf 8855473077860397006892) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 123710025195735) (lf 8486511197877514797142) (lf 123710025195735) (lf 123710025195735)) (node (lf 3162395) (lf 9395961868) (lf 3162395) (lf 3162395))) (node (node (lf 102264984453258) (lf 8043591147639215128600) (lf 102264984453258) (lf 102264984453258)) (node (lf 106115691421873) (lf 1035927976699134006) (lf 106115691421873) (lf 106115691421873)) (node (lf 130857387704486) (lf 1130534357481406472) (lf 130857387704486) (lf 130857387704486)) (node (lf 3244363) (lf 855771896036704288) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2483101701) (lf 963853892201398296) (lf 2483101701) (lf 2483101701)) (node (lf 10847144912192639614982) (lf 1008905279020367900) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5302214727) (lf 8486484164185122619456) (lf 5302214727) (lf 5302214727)) (node (lf 679987) (lf 1130500274633703462) (lf 679987) (lf 679987))) (node (node (lf 1187979) (lf 100064887291958) (lf 1187979) (lf 1187979)) (node (lf 35737416622125) (lf 1026938369496236060) (lf 35737416622125) (lf 35737416622125)) (node (lf 48934106603545) (lf 1080987063388209228) (lf 48934106603545) (lf 48934106603545)) (node (lf 17249018097) (lf 134705073340486) (lf 17249018097) (lf 17249018097))) (node (node (lf 84022336846697872777953286) (lf 1080983766665396314) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1107989974220062870) (lf 98961684267060) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6510288929) (lf 8634085152666482901082) (lf 6510288929) (lf 6510288929)) (node (lf 3309863) (lf 765693307493105684) (lf 3309863) (lf 3309863))) (node (node (lf 4228128799) (lf 7084387477402337886232) (lf 4228128799) (lf 4228128799)) (node (lf 14161584323) (lf 1080963974583681078) (lf 14161584323) (lf 14161584323)) (node (lf 131407546245347) (lf 1130534357749841932) (lf 131407546245347) (lf 131407546245347)) (node (lf 3178845) (lf 8781442903887011250214) (lf 3178845) (lf 3178845)))) (node (node (node (lf 13221666949) (lf 9328754716) (lf 13221666949) (lf 13221666949)) (node (lf 11812503688) (lf 102259682131996) (lf 11812503688) (lf 11812503688)) (node (lf 12396716465226540220432) (lf 13422805068) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1728691) (lf 1130514568553513002) (lf 1728691) (lf 1728691))) (node (node (lf 5436219409) (lf 109964048203783) (lf 5436219409) (lf 5436219409)) (node (lf 132503030833297) (lf 1117024657037197340) (lf 132503030833297) (lf 132503030833297)) (node (lf 6107586587) (lf 1080981565829988436) (lf 6107586587) (lf 6107586587)) (node (lf 3449251) (lf 138004682096728) (lf 3449251) (lf 3449251))) (node (node (lf 48929945346069) (lf 128652189614186) (lf 48929945346069) (lf 48929945346069)) (node (lf 9224218816401005428890) (lf 8486529193584326639668) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15369789603) (lf 1035951068054077536) (lf 15369789603) (lf 15369789603)) (node (lf 3424565) (lf 1071938082557460500) (lf 3424565) (lf 3424565))) (node (node (lf 87046201075363972919820304) (lf 83568521478168) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125357547602052) (lf 981886979388571706) (lf 125357547602052) (lf 125357547602052)) (node (lf 16175177901) (lf 1130496975025029142) (lf 16175177901) (lf 16175177901)) (node (lf 3309929) (lf 8781505956480817807402) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13490004101) (lf 9060728860) (lf 13490004101) (lf 13490004101)) (node (lf 1417261) (lf 105561572507676) (lf 1417261) (lf 1417261)) (node (lf 6107619411) (lf 1080983770759037018) (lf 6107619411) (lf 6107619411)) (node (lf 16577781975) (lf 16443228222) (lf 16577781975) (lf 16577781975))) (node (node (lf 1812127763) (lf 117661167083606) (lf 1812127763) (lf 1812127763)) (node (lf 12550856883) (lf 94563637755948) (lf 12550856883) (lf 12550856883)) (node (lf 794653) (lf 1053968763756265556) (lf 794653) (lf 794653)) (node (lf 3326221) (lf 84671790792716) (lf 3326221) (lf 3326221))) (node (node (lf 87971199107220) (lf 1053925882802176024) (lf 87971199107220) (lf 87971199107220)) (node (lf 69823216705591) (lf 864791189650931766) (lf 69823216705591) (lf 69823216705591)) (node (lf 1099008066820260004) (lf 1130488177992351752) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3375425) (lf 10335485978) (lf 3375425) (lf 3375425))) (node (node (lf 3422871587) (lf 8486466127796380549144) (lf 3422871587) (lf 3422871587)) (node (lf 1663051) (lf 8486484160886587736122) (lf 1663051) (lf 1663051)) (node (lf 110621361578709332567638062) (lf 1130507970409906202) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3359091) (lf 114362363281476) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1335431) (lf 3506559) (lf 1335431) (lf 1335431)) (node (lf 12148121765) (lf 819749693805658140) (lf 12148121765) (lf 12148121765)) (node (lf 5436448843) (lf 1008911876090331200) (lf 5436448843) (lf 5436448843)) (node (lf 132507191877809) (lf 1130496975964553252) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 774698310208405636) (lf 837769595577647158) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707709976289488437388) (lf 8456339484) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232641372183) (lf 981902372551442508) (lf 52232641372183) (lf 52232641372183)) (node (lf 2105589) (lf 1130517868430622782) (lf 2105589) (lf 2105589))) (node (node (lf 83418980732527781374738436) (lf 9329164372) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1499191) (lf 9150666019036560490540) (lf 1499191) (lf 1499191)) (node (lf 1008928926708973774) (lf 8486529212276024311894) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3293467) (lf 76972793987084) (lf 3293467) (lf 3293467))) (node (node (lf 18143888236565) (lf 9150395792063801491480) (lf 18143888236565) (lf 18143888236565)) (node (lf 869299194305052832) (lf 100064014532662) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 62129454243941) (lf 1130491476795719692) (lf 62129454243941) (lf 62129454243941)) (node (lf 3244369) (lf 765702103586127908) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630618117) (lf 1080947482513244184) (lf 4630618117) (lf 4630618117)) (node (lf 15503515811) (lf 1116991671687872540) (lf 15503515811) (lf 15503515811)) (node (lf 7449731143) (lf 1026926276613275712) (lf 7449731143) (lf 7449731143)) (node (lf 2007267) (lf 137999849930790) (lf 2007267) (lf 2007267))) (node (node (lf 1695879) (lf 102259682131975) (lf 1695879) (lf 1695879)) (node (lf 62126769446957) (lf 1035951066443415580) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526963769429) (lf 1080989262411497548) (lf 66526963769429) (lf 66526963769429)) (node (lf 17248952513) (lf 1130517869235929162) (lf 17248952513) (lf 17248952513))) (node (node (lf 84023517546408279781031942) (lf 1053965467436007520) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1414164371814629418) (lf 1053941275965358132) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 140752589668560) (lf 1026940570264436826) (lf 140752589668560) (lf 140752589668560)) (node (lf 3309867) (lf 9932685332) (lf 3309867) (lf 3309867))) (node (node (lf 6375596059) (lf 9150422813661565763608) (lf 6375596059) (lf 6375596059)) (node (lf 1613893) (lf 8043645209526441345082) (lf 1613893) (lf 1613893)) (node (lf 131407411962027) (lf 1130496974890811412) (lf 131407411962027) (lf 131407411962027)) (node (lf 3277151) (lf 111061815083046) (lf 3277151) (lf 3277151)))) (node (node (node (lf 319495) (lf 9328820252) (lf 319495) (lf 319495)) (node (lf 90067113590792198824411146) (lf 1026922976333217820) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 132506252353743) (lf 125357748158548) (lf 132506252353743) (lf 132506252353743)) (node (lf 2007221) (lf 138000118644778) (lf 2007221) (lf 2007221))) (node (node (lf 14026940557) (lf 963875882433953856) (lf 14026940557) (lf 14026940557)) (node (lf 132504104607889) (lf 819749695819005996) (lf 132504104607889) (lf 132504104607889)) (node (lf 122610245001371) (lf 1026940568519524436) (lf 122610245001371) (lf 122610245001371)) (node (lf 3383707) (lf 81372987424776) (lf 3383707) (lf 3383707))) (node (node (lf 18143619751945) (lf 136348771008632) (lf 18143619751945) (lf 18143619751945)) (node (lf 12685107373) (lf 9150620987438333214772) (lf 12685107373) (lf 12685107373)) (node (lf 15772442819) (lf 1080989263351119972) (lf 15772442819) (lf 15772442819)) (node (lf 3408183) (lf 10067050518) (lf 3408183) (lf 3408183))) (node (node (lf 123705863905425) (lf 963853888913047576) (lf 123705863905425) (lf 123705863905425)) (node (lf 12027664488512300269574) (lf 102263037722682) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 62129856929895) (lf 1130507970141470742) (lf 62129856929895) (lf 62129856929895)) (node (lf 3457387) (lf 11811881008) (lf 3457387) (lf 3457387)))) (node (node (node (lf 13490135177) (lf 94563637493767) (lf 13490135177) (lf 13490135177)) (node (lf 26941055082509) (lf 119860189937692) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698602707) (lf 1035953272043389028) (lf 14698602707) (lf 14698602707)) (node (lf 66528440295513) (lf 2056262) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14161191059) (lf 5637767179) (lf 14161191059) (lf 14161191059)) (node (lf 12550824083) (lf 963864884029325356) (lf 12550824083) (lf 12550824083)) (node (lf 12839366270349736509468) (lf 1080992560946430036) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3260687) (lf 738667310608580620) (lf 3260687) (lf 3260687))) (node (node (lf 1269787) (lf 6641602569237720039448) (lf 1269787) (lf 1269787)) (node (lf 96114251522628260181950494) (lf 8633941017687197483062) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1892455) (lf 1130496974085505032) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 8191210137324945391642) (lf 3547567) (lf 3547567))) (node (node (lf 15235063971) (lf 963853891597418520) (lf 15235063971) (lf 15235063971)) (node (lf 58829979623499) (lf 981886981804605498) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507192058063) (lf 1130525562596212762) (lf 132507192058063) (lf 132507192058063)) (node (lf 3252619) (lf 114362765934666) (lf 3252619) (lf 3252619)))))))
set_option maxRecDepth 524288 in
private def p32256 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d47648b21831237ba056c6951c863acc764843f224d02a606c808b0fc63a5c73282a7015202b406b8eab1641449e39b86d10f1e0f841f283b3092e3afc22485269d5701947559123888a0302755c0650d2e390c759838b01820c7c22482391d7e1cdc1d986d10f1e0f82590c0d70152022c15386970d2644845908eab224639647218235224b07bc13a512380fe011c032869d0d361944327864d0c8a18f41f48575095205340a4831f005203e411c824f062e38d4146822c9643022c34b869316423972890ce8f01520a9c7558e3b1d9307d411a4eab81ae02b405487370da21e3c73f83e107ca0eb424c8ec907d23aaa737c4991cdd447e1d983e0a23b022c34a8693082d444e12d8c04a21b0a5c05150b38766127c1f34b2184e20a341274b1d80be1a5c3498233218607bc13a8e4c910b160c739419d811a06723f1ce970d2e1f8c876911d110a0e1c1c5832b0482399434c869d07521a546d5827b163a40e48639112963b1a6c34c862b110e223e30a86131d9d221e3498b1716422c72442ce97223a1f8c87680670d2e42cc1c3838b065609047328dab071a1a5413d910d085a10d42208885018203a40f185231d992216349888f110e17ac4424b218bd62c82859c69d0d321a5c859510d810e09ec064910ca23b1f8c87690d51ca1446e07780f7215a37c2164c2c90169446604b82c5222f1bbc3a4c8110e914456048910788860302882c7ff0e1d43f624f8ddca19f1a6c34c86269be71c3c6cac7ff0df91f8e87e90cf011643ec0338e970d3a1a6434b8387071603041c683a90656431c88382770fc50b2638082c90e9f1b443a747e3885a1a6c34c86970d2a1a4c6ca80ab015e44146f982c50e8e1b0c3f19113207211243159115037637946f186150b5e30240c48d48a22b37f46fd8df90c2a16bc2fa85811c01444e8888dff03863742888c1bb037e379a6cacd951cc9443e00383e09b2b442c216910d019e1a6c34c8695048e09046bb8d892212189c6ca8443209a184c2c08d42a21b0a9c860805d00c23782885c085010e37c2884c0d7019e3632883c0512207022c05150cf811643ec0338e970d3a1a6c34b8297070e0e2c1c6832b21fa030486391031ca237747328df5055a06ec042842d0116017486080cf219e36126f9cdf303763762882cdf10376375a881ce652206389285bc08b216d440e13c8e508e17203c38550bb80d602d485d86e0a203127c09f50ff8c26397a38ec7e70e3943f634e86990d2e036c85950fb8d2e1a4c1008274a1f341b416250f78952052287ac08b014143ce162906d046543c64078730a1df204438c50ed8d3a1a6c34b869305360a7c875c08f03f609d2874c80f0f0d439e38c88110df5439634b90e387320e1a870c72303a9437e85d8722a17342e40d0808b1b6d2076328864500ca019c19a881ca1bb014404f50db81f2051a86cc72521af204438250d58d2e1a4c869c08f04e1434604590cf808e028a866c6d10e6d432e40c87db90261f6a864c737016a1b44380419d8d2e1a540ce50c78d2e1a540cdc08d03354316046819ca18707d4119419d82020672860c2c5217f02d485ec7472177203c37c50b9833e06846e78db7216f013c04f50b5887a3af240ec69707151fce40e861b0db31b643f950b387520e1a858c6610d6240a434050af844e3302856c6970d2a42ae046819ca05b198481647638d2e0e1a36ec6dd0ec542168428764a153423484cd0991029429e03c817aa14b050c19a50a38cc21aca83fd07f0ec94286173909f8d0a4276183909b90061d564098754a12f197c84b46d7900a1b5c3bd8390a1331b7c4008684a12f0bbc18b46bb8cea1a3632d86bb0d19425632d86b70d11424e3308684a1234174017508f8dbe1dda846c66d0d65422e1c983250eee1d7640b875ca113073c1c947578eae0e4c36b877aa10f2054842c8170ea5420e1728306a10301fc1f947fb826a0c9238ac7fb0c711b6e36d8714a0ff205c400507d88ce151a83dc65b0d111eae40b87aaa0f31a5c1a9835505fa09ba83bc8070ead0b7e16f80c0a0eb00a40158562a0e71abc30c8471902a205c3f6446988d202ec23850718cda0dc4191506f802e00ac1e94cc9a0d2330e04781fb04dd0a2e0fd828b04d90c4618880fd024d330632f8361062932f665e8cbf997e167c2d28cc4997f33242d08cc2997b330465f85a319791a4635c8690a0db1cc4835c80f0e8d0d5e34b835f06ad41a634b83568ed7203c3b5506786c61aaa832c0bb03cd05c603180e102e20202831c78d0e231f9c388506186ba0bc418a505f817a02fc017505d83fa07fc32c505b81c205bc0f250598c4a415e22680c0a0ab111428f50538d761a42828c6710d1d413e070816f03cd4136267903920791ee640787b8a09703e409450498cb61a42823c6930d2e302a822c0e705c1410e22a90418f0e40fe407879a895f12bc32484aa8a7b14f4355503d9b16136c6c9503b8cbe089c2be422b81220ed411550398a761114291503780c603941f480808457110c209421d845608740175035840209b2819c6830ada40c640187c990261f22817c45b08c60302816c68320571ac4814c801204f205c40a50258cca12f43425023a04633a425a8d18a04712e425f8cd6a043199c342501f8d0a18cc182501d85da0dac19f501b8402090a80cc2bf0501) (ReplayFast.packedGroup 6 0x431c6fa515b8cd6141c359515985ce0c128abd0cf1d39455674e843b1d4d42b604686930d2e09cc01490ac9733130c5cc51538b4240ca8a8c2ed06ee0d0285bc0db216d205640b881521451c1638288110dc540f681e8d76a29f1a5434c869b0d2640e4226914d8c5e18228a5c0f71be5452632686450d26451e2cc860ca28b111c060514385420a8c71a511b856a0952880c05d1cba395488d81c3220143de1d98010a1a3433c7584dbb887a38fa6dcc0d921a136666dd8db91b32067c6ce4db9835606846dc4dbb9b7637b40d28d9e85931a4c302860d0c1e10b41644ebb85ce43da6e9cebb1ba206cc6e9513d9c0e06cc0da8df1033a375a70fc80f0e71365670f8d951b491cce02f90c30e6608e289dc6c7218544de3ff87349c3f09fc13d8e1ea2531c9c884c7ff0dc943fe2d78e409be7017405a8df3027d43de1829085068143b640b8764a19f1a543498886a17f0c1484ed09b0d053aee0da81bb1bd9380639d8749058d02a63f180a91629365613c8da082e301240b84d67a13a1a0a58ac6970ca2191419a838a95d739042c48eb0815302a45758b14964320443774b1ba17e0b1a58ac7e31d2e2c4671f85811c912bae0548e97111f16242c18eba8dbf1b7c40a86b28fcb409c3e347338b123952368c08700be07d476482610e661b2e408873a8d8f365439a46c380a202b606f809e8153067474b8e65054e1f8c34d86990c9a19142ce86d10152022c056827704f21b1c361862b01be413436585af21ba38aa365d13f1d561a543498d410bea1f9436587351d9237bc26c8e408d8f09e413b80871d560a9c34a86930c2a184c75682c104b6359c6a086c70bce037c44780b503123802447c08b1d561bf436587351d92437470e46c7810e3aac7218eb31bfa3b2421f913d0e691b0e34b86932226358a056c0a90da2021c3f18eab0c8a19342ce819d1d2e3994153869b0d3202b46f781f51d921cc439986c30d8e1d1c39d82610b5e37ec826862b1bfa035c30a9128815b1a6c3f186450c9a167474b8e650d322bac315888f01592bd62f08d4695d71b4405487e30c8a19342ce8e971cca41348678aeb015a184c7624aeb8d2a1a4c2d784d91a8102a636880870fc63aac322864d0b3a067474b8e65054e43b40548af5162209ec0648aea9623021c6d18d9d1b3e3b2406981b321912bd634a8693085a44fc443c091082d02a60548e651d2e1a5457a8887086a110421f8eb320723ae257ac0650d2a193c32280c301ae033c0648db31aea40e40b78081002e43da443d0ed0da202a43f186450c9a16740ce8e651d2e1a6c34c8af50c56221c13d8d9d1b66185405648878d262c5458d85e1110d2bd6755819d054e1a5481c8b1104f62bd2588c0871b4636746da913b1d912bae15386970d2a1a4c5888aeb162a2c6c2f08b208da31f8c7558e971cca0a9c87f91091c6a39546bf843f019e44dc3688da4a2831be440786eca26f43fc89b513580a6028a884c6970d26023c138913521d943fe05480650d3a1a6434b869321fe023c1388275070e43b400c80d9010205bc1d450ff8fc61914326859d033a3a5c732869b0d3237c487f862701593ab634b8693180e178460140ad8d2e1a546a18c05030e2b42054c7e31d561914326859d1d2e399415380a921da43540568da51c6a3954064843f0da235fc03f869b0d32191431e86271cbe1a2472d861319f2283c2618d688da300cc887806f046a1b8400786c30f0e0f82056c19d015243b486a910b0fc61914326859d1d2e399434a8693015a442475686d1224302442218416a23b178458b4ead80fe3ab2884c69501a6033c0648d9f1aea40e489040ad815a035c0648db281531f8c322864d0b3a06747328e97015244d48859137223a4424056511d8da24136221911c8da30a9c34a8693227e1b4406980cf1af235dc6c5904d0b5e350289fc43b087e3ac2368ceab0d2e1a5434986d11c7e37e47588ec90b5e1cd46018d41227b1b2c0c491388da344f47648737221e1b446c5878f223d44f634b86950d2637bc72085af0766300c6a083e103121b563c880b50daa1c0a887c7310e6e1b0c36886e10f1e443a89bc7e3226a022c75586450c9a16740ce8e971cca0a9c71a8e551afe10fc067913701be06746f8910b00ca1a5c1c580c1063e111411c8e5d22771cd40df86cb22731bf405a51378d361a643159132a26b022c34b869304e20a341265133a2120a9c34b8695221637c472a8e591afe10fc30a8d43180a0624896c0b50df21bf436186cb0dc21e2c887d10f00dd02a63f1819d1d2e399403f80a91d5a44b2898c0b507c21bf4897c7ff0f152c860ce8697070e0e2c1c6831f05961d1c36186f90e6202d411c8b20a25b022c34b8693049e3944895c28d04e13ab675586450c9a1674153869b0d3218f405683e90c4e1a247568613141e44a467c8d690e8e130c3618e450e623b22756ceab1d763ab4724843f075a3b241f091278e6e1f043c740ad810e3aac322864d0b3a0a9c34d86990c5602b48938ec90e621cd436186cb0e8e1bf489486151d6637f4766843f037e02d2894c6970d26358c602825b058d449e04382a70d2e1a4c7218def1c8e10d430a81bf1ac6301405a825b0e021d3c1634eab80be018471f40ad810e0a9c34b86950d2602b421a86151ac6350c602825b058e1d1c36186f90e62)) (q (ReplayFast.packedGroup 6 0x16c34a8693089a148c29492412302182472a91470c1e466c3c3878b101e1ffc3cd86fd08b202d415291eaa28f491c7588e55085e451c7595247886e10c472b91471d7d491615282af1c6d490e34c869b0d2618248fd862ea3371a542268527092e016c34991f50766466c1f351f59cae451c8fa5241889a4522269c4d31d1d48fe0fa922b8b1243228f7d1ef010a06f491551ef818a03448f7523d8d321a6c349869708a218543158c0d0bd63022915cedb1d7210fc156805b016a1bf43ff878b245648542c08ed8a457024434a8693245548ee7238edb0c9a191434986971d7248e62ce92378b12300a1fed227012e0ff40c2c185002148d691890e51c2948ce18f838aa463024434a8693088603ac8fcd1f9083548be2c28edca45b0f7c915c3ab083148a60c38acea397016c8e58eaea44f00cc04d52258b1244b285ac7010f821fa476382ad216a0cf43568eb11d8e489430785f91d8b160476252258d261a5c605864d0c8a30342ef8593180d488e763864d0c8a1a5c2ce8aeb180d488602d90c2a43f112c867521d819e10dc896521b89a613647615219859641b4861511f885e016c88f52178d2618342bf842f01a2021402d82ab016a1bec37e88110ffe1c6439d878b04ca3ae490ac05b07c1484e8618731221e4846407857f0e8e47f4302513584ee44d2907c05b0d261a5c87d82751c8e07ec15791db1c61483606780c51b4d482e067843d0b0a44b2904c6990d3618ba903c81d05bd21ee22386930c12187c8fd920710f60304033914890f739ac34e869b0d2e21ea8fdc6930d2e023c13a801f23f521ee0458db1053609ec43d52079cd6395c1b4869d0d321a6c34b80e901be384c1d292059b620a6c901c27b237947ee34e869b0d261a5c047827104ea03040fd91faa403125c0a88148a3fb183c16551f98042030287bc0850d3a1a6c3498697067a397404790fb04e247e413a8e471d8607bc0fd82af1c6200dc87b8ecd088e47f287bc05b01a210bc05a86fb10221b1487b8eb8a3ff111c32686450d261a5c1c5860d065616628fec6090182187c8fdc0df053d47e634b808f0d2609d401686950896106a8fbc57f219147d602d86930d2e395c75f808f21f603448fa5147888e19343228693011e43ec8a351f584ea39040fd82af1c56476e05a803723b547ce34986091cd2187c75951f19db6127c6f551ef9b6a413476651ed9cba369472c84db209a395a8d8c61f1b4e39c482691b0a3d7393430f8e589d4f37ac75380f723d30cf40c943fb87f62f5a8f3d1811ca142e670d8ea721720cf413b81930016097a8f2c7030169478e6f384db1bc547868f082ab1d3547868c08e54a3bf1ffc3645193a326394c1568ea6a39b106c8e683b51d31423e88586950d2e477c5ff819301ee423a8efce03067a375c72e86ad093e14521bfc6ad06fd477605a91db8df2203c370806e9b7f381c0cf8dbea3b3016c0ac8138a39f016c8e751d780b600c403751d5893e378a8e9cdb11b6e136c8e8c5af08112aee34a86ad09b62aea8c9c2ab2325473e05a91cd8df2203c370805b239700e403751c98d2a1a4c3cf87a50ffe1dd43c5870307c202d41d583b30556106c72b503f8a6a40fa201d1090f3d0996155833d001a003c0c9840304c944b602d912ca38f13645fc51c5893e37ca8e1c15922d947060ac9174a27f44fc75e84371d8d46fe37c80b4a37b0e3c19e8ae2a377465c1528e52a31f02d458d86f9101e1d1c8c78e5304f2389a85ed0bd016946e605a838f217b42f416551b7867a2fca8dac2d304e146ce8d982b1056638f28d9ce4b055e3a9a8d8c4db1cd546be34a8e531cae1ab426d8d46a35b162476450c9a19208d28d5c64d0c8a1a4c34b859d180546a62d78e528ff3204c3fc8638987707d419e827704bd2e9e34a8697174e0dac1b88bfe96f31a5434b8b7918760ddc5df519d80b646728d3c33d06f54696884874aa34703348d0c05b00e5467e24b85290a41467601b806aa33715fc30651999cc245f4719519785560a8473351958b5e3b0a8c9c2b31cc146468c0860f1caa39a47088e9b0556033c8c7c38f0595463629a8458a16b110485a46c78d8e08e25d3c6950d2e2e9c1b68b6886fb1ab41be476f8fce1dba86fc0b521be07625bfcb7f178d1cfe3e0873ea1d71a4c34b8e2121d63932701d18d1c0545f60fd917ca31b0cf47305187837a02148c347838ffe1e0a8c5c7750f21462604586930d2e0a24138518786f606343b887c10e3d45068a080b4a30b1bec05a50e7867a02d4873818ca07f02d422c903f0df1460e726833d1ccd460604790faa2ff45941ca517d8d261a5c047828704e545ee32686450b3145e602d80c5012e01b48bbd1090de145d607b8136a2e70cf412f5171810e097a8b7c36d07211d9e4098766a2db016c06681b503a604dc8828726a2d71e948b4c7750ded1bd639f87c10de9437604580dd051e43728b3c1e10a8d4596402877aa11f379c3568deaa0d7187c304481f8cc21a0a402c80710091f1638080b48f5b1eb43e2881e8f53204c3d4504785ce0c1a621c0df0c5d2dfe1c686930d2e2dfc8b290468e731ce483582c4976b017c3498697218608cc8928df096ff1a4c5bf836b06ee310a5bfc693176a0db45bf47658722423c3b2516586e22dc28b1d09b06094586165860f0c05457e3078604a2bb) (ReplayFast.packedGroup 6 0x149c24b85230a52060c8cd8e970862114404286990d261a5c1d983df0f0e1e2c40787ff0f361bf422c845508420ffc91a80b50312233c6d0926ea46b460434982ad0bd236944ab80dd24dd466e21886930c12183430790418afe41020c1c18504c6134c042805b22923a5c21f919b24b248cc3c587ff0dfa02d40d9818324d6384c91a8e0ea4d71a5481c90e51d3d060e0c291491d2e10fc042919b24b2016c26992330f161ffc37e80b5030606240d98787101e1bb4349869707ee49ac933803301320ffc5305233887e1a54293849700b648cc1d583b324b62bac1f2525b8d2a1a4c20dc0910835496615682b1236638d4721808f01d6493e40e80c0a46710fc92d519b84c606148a48e97087e1a542698527092e021402d92330822466c2c4924f1c7a0ab487280b5036638128cdc05b030a134c34a8527092e148c29491491d2e48cc208843f0c8a19342ce808523363ab2927c6950d261a5c57585890122106c71a802d04e93ab621f8ead20830f948208458882310fc34a86930dfa1ffc3c583df07ca0eac2088aeaa46706148a48e97087e1914326859d0d2a134c29185290a4e125c042805b07660f7c3c3878b101e1ffc3cd86fd08b211541ff8c0b2337062405a82b11c75302e30786930d2e302c2f18c04830b39fc26984451d0e098c269844d089206148cd87e309b23a728e1cc051816178c604418b8dfa1ffc3c586f9101e1e6c02d86950766447c1ef8589092e38dc290861524b1061626984491d06062c269844d1d2e061422286990d361a4c34b85af1816470c60185e30c4a30228e1c64d0c8a164a0c5d19b09a611241318697030e062c26c8e9d07160e1c872831f06560e3470991c31bc5466e26981850892466c74184d3089a1914326859d1d2e1a4c34b85af1806162471d519b84c6134c2268e97030a0ab4224842d010a016c34b8189016a1bf43ff878b0e6a38ec0fa8589223e08ec9198e9c830b134c2268263030a466c8c087e31ca5466e269844d088a1a6434d81850c563a5c216817f0c9a19142ce86d507fa0624602913d8b1248f471b4c058d2e3ab460243fd87fa44ce15382b11c6d1b5602d80691c9a38d42c49132830b479c13184d3089a3a5c224842d017a021402d864d0c8a16748cd927524e606148c48e531c6a4394158924f227a1b520c2c2631b5a061487281b31b3d49ce2109272a4eb1a4c34b8e5715d63a741388ead070e0b5460252738d261a5c5ed8bdf0bd62f628cdc4d3085a02140c4818723361bbc0c291891ca10616269844d1d2e11242168da5030a368a8cdc4d3089a3a5c224842d1cae39040c2c2b103091bbe01983b30842026437886ef0ffe20443c5879d24bd098e269869504c60334068919b1d6640e47085271888a3aca8cdc4d304c6033406280d124da022c067926924ce0cf406186950d26466c937841724d549be03380c0a337134c224919aa4db1a546d990391b3d49ae34a864d0c8a1a4c34b91490b3a0fe481c8e131c3638142d7923687f33afc76885af07f149a634a8e09207239b2933c69524a640e470391891b3d494e6d991891cb148e673091891b6d466e13180d109a6111426c8ebe87f3193432286930d2e48e4721426389a61a5434992532336098c9338eb12336098c19e86930d2e0fe42008bda9cd30da434e86950d321a4c34b8eb31cd240e470883a5071e2f1a933c33d086e10c489f887b1d7d49960399255a2520762131c26324a9464634a85230a521a4c30491f7229e46428fbc2b50d2647cc304860f08b13b1602d91f684c7466c155826309b202140de805b016a1bf43ff878b0df2203c37092631d8a4852931c05b000e01ba131d19b055602140de805b016a1be4407879b067a134c34a869304c63b1c226860910f6148c3078ebf24b314a422c4263a3360aac04281bd00b602d437e87ff0f161bec408873b0e321be4407879b0dc20cf426986950d261a5c132925924be0f7c1ff8421092e475c46782630a4e09dc05d844d014636da92cc05b0d2a4964930c445089a3b4292fc05b0d2a0f7c8cf8454a337134c34a86932336494e0489252a4bb024434a869324a7112420b524b871e29928cdc4d3233644fc92582b3037a134c042805b016a1bf43ff878b24a6460472b8e5524af0ecc92b925b80b61a5492cc527092e0f7a92bd181088a396488f85811cbd494e92584d324a2494c92ac4d91d61494e15981bd07fb021402d80b507fa48ae04786f9101e1b8402d86930d2e09d40fd8e1d006e01ba1fec08f00b61a4c34b858904ea07bc8644185811e021402d80b50d261a5c8be918904e209d413b81ef030a0ff47584da181ce151a1fec6fb10221b1437c880f0dda021402d8e291b5e00dc1fe4185810a016c05a86fb10221b1437c880f0dda368401b8e2b1c82368c1d981849c57016c9154da18df6204436286f9101e1bb4042805b1c5636841d98033030b061404b5251856602140de805b016a1bf43ff878b1cae38d472a924f80b61a541d9858907ce447c24b8e59249b1114293524b89a6466c89f8e61011e43ec1b491b3037a021402d80b50df2203c370912b811e016c349869700de00cc01b8db7225638ca924c6fd0ffe1cd437c880f0dc2398404790fb1c960da48d9805b0d261a5c8cc81f1233a09d41198151003e00a418f8321028e37aa8cdc1bd010a))) (q (q (ReplayFast.packedGroup 6 0x351c6a0880f0bc21e6c22c520f8306021422684491d363a5c74e85890766447c71592018f1247fe408879489a7134c847c42d086210d48a48ebc89a70f6c26991492366423a8fcc08f0181423e34a8527092e452404281bd00b602d437e87ff0f1630ec37d88110f2a1be4407879b0dc2148c29486931d7a115484788871d61423e0c1808524c610848e88daf2312395261dc05b17a5134e0de83db0306021402d844d089246cc05a86f90df61bf440788110ffe1e6c3ca878b09a638fc7208e4b0766423c92f44d3810a06f402d80b50df620443ca873b0df2203c3708645089a19342ce8449017e060c61d8eb109a6498c2024c3b810a06f402d80b50dfa1ffc3c586fb10221c6437c880f0dc2060c34a869718760cf40c98bf701de003400180f70b120f7c03692011bd530ee04281bd00b602d4912924887b70f6c61d8e9aa3eb10cc75c4c3b98760f6c0c19149236946de07380c0a36b1a5432686450d261a5c75c8ebd0b3a1ab46a38bff1a9624ec2ef833d1a9a43dc72a516980b602d437c880f0dc201bc00290c8a1ef1a4c34b808f04e20b5c0604ea981ce079a61dc3db18763a6a715d1d1080a394c21091891b5930ee1ed818300b630ec6de45158d5a14526dec0bd03061a5432686450d261a5c75c8ebd0b3a1ab45ff8d4b1a8e0cf42ef8e55236a353261dc1bd085a02f404286930d2e112c7588e3f055e02d437c86fb101e204437687190e761e542698405000e099472a918904e236bc13b809a89a70abc05d80bd010a10742108ea91b5e46240298e551876028a1edc183010a016c34a864d0c8a1a4c21884d3229246cc2ce83db1d4638f474b81bf0b1202d46a38d410df21bf42f0880f0ffe1e6c3c584590a0e2f4a1edc4d3229246cc218808500b61a5434981bd016a1bf43ff878b17a636f407383db012247e21edc6fd0ffe1e2c37d88110f2a1914326859d0862060c04283db242a38ac5758589080a423e8e884211daf38d48c48da29c573b6c24c8ed687b71a541d983db1d863b1c3568d469b7b016c21891490dfa1ffc3c58bd30df620443ca87190df2203c3cd86e1037a1914326859d0d2a1a4c6ea888708a21a642a28431030602146de921515d616242048e471c0a177c8c64dd588a21a642a281830d2a1a5c76d8e1b249214d48db4dbd8306021402d8695000e00341d983db00da063c70981cd1a692f4e1ef83e507560ecc92d8aeb1d8d134e2188183010a016c34a864d0c8a1a4c2698ea31c7a06fc5e98e97236616742c480b51a8e350437c86fd0bc2203c3ff879b0f16116428383e497a710c40c1808500b6112c74e83b317a6447c6d0c5851d492f4e3c4878b10221ffc3ca86fd080a02d421082a90f2336b48c48e5289a710c4228808500b606f43c891b3089e02d437c86fb0dfa203c40887ff0dc21c643c58bd3092e36842698dd502a205ac0368007006a48546e785891b79375605f80bd0d2a1a4c0a4802b0831134e05f81830ca219142694da1810a06f402d80b50dfe1f9c3df86fb10221c6405e818302fe1a4c34b908f23e2483c13a849f03de38ac6ea4bd38dfa1ffc3c580bd0862016c34a869324591e460de8431010a016c3c88bd3016a0abc7238c79893239125e9c791092e112c0de80bf086211440c1805b00d21a5434986970df21bec37e880f10221ffc370879b0e321e2c13192150afe181430784591b4245a40a8806d07e6000c5e98c790a0e43da8b4c0bf1bd31944322833102991e4622581bd017a10c4042805b0d261a5c6df80b505560abc8fa8e350766462413883df1b4609dc3c8842122d2489a6dfc05b0df61bf440887ff0e321e2c13183de89a7134c198814e9b4336842c28e47093e37526d0ced9093e37a2269c1bd017a02143498697005203bc07c82750326063c19e8dbe84c706f40c18085001a0ecc0c9833d23e9060e26982630306030c06680cf018a0344381926924da43940458e15088a493a208c697070e1a5434e869920720ea20c1c1831cfd061634a85230d3243942a3418389a61a540c28527092e098c042805b030610446d091ff1d2e1f8c21f8e671d421c0c15381b302ca02d437c86fd101e1ffc370878b00da001c1ef51ff8d2a134c2938263010a191434c869b0d26193c304860d24b215fc317914f243e374c25691ff1cce465c90e8e9c9b4310440c1818504c6134c042805b1b423a5c21f923322661e2c3ff86fd016a06cc05487038d2a1c0a89ec4171d393ab61d583b324b63afa6d0c18522911c0e74f90391c1d10460c1869509a6061429185290a4e125c131808500b610c4208918123363a5c3f18e531cce0ab430a84590f3e1e943ff87750f161c0c1f280b5031248f2208c43103061a5426981850a4614a42938497010a016c6d08e9722663ab40c480b503161042756c6450c9a167489e8eac9b43016c8cd41838d2a134c0c2852704c6021402d86450d2e193c0c190cf1b4249ac8a58e97227e49641568dd3016a49d491a8e9c9ba705fc34b81b31ba6383c93bc32b071549d61d9849700b61bf43ff878b07bd49668c086950a4e191434b864f1ca648d61c5832b0959452e34986090c3e3a1a6d0c1830d2a134c0c28523219e46042948527092e098c042805b0d2e10c48cd8e971b423a7472b90e507160ab4709831f065606cc8a58de29b43016c0c284d30d2a) (ReplayFast.packedGroup 6 0x98c81f42b1830a0994349860d0afe1824307918100ce060c042805b0d2a1a5c15880e701820244463893d03520de405a42b18a0211440c1808500b61a5434c86930d2e151469b82b11c0e02d419e81a9082f231c20b4d378d2a14d48c6892f239109961328e7e9a0f37848e08e108833021402d8e51055a02d437e87ff0e1e37748ba81591c19099613281850d2e0e2c195831f070e0e341b490e51ba646040c1808500b61a546838e9708323a3c2248933055a02d437c86fb0dfa203c40887ff0e461e543c5870f027e125c29085290a5a384c6f1815903b114b61d991d0827f0f7c00683b3027e378a20cc183010a016c322864f0a02106425882ad016a1bf43ff878b21fa1a54349852c9a0f1134747864f04ca061434b838b0656191422684b108a2439434c854506d2374c8c08183010a016c34a86930832341c05a8e2b04ba352c69b85071a1938ae34a869717fe2fcc2838bec9a0f112c13281850d2e0e2c195836921ca374c02d86fd0ffe1c3c6838e131bc6056407b849f0271341e37e87ff0f161bec40887950df2203c3708265030a1a5c1c5832b070e02ec05e8183010a016c34983b3223e0f7c202857f093e108430291d71b360b5405144198c9e191425884510d32151434a8e071bae14d424f8d0684cb106474d81852302099420c845103061a5434c869b0d261a5c75e8e55067a2fe45ff85e10c4a2fea20cc419037a39e220cc185230209948c98183010a016c05a84190df620443ca91251d463a5c2248e9d076638aa892c185230209948c9808500b602d437d88110e321be440786e10832060c75a833d20d7064c001806e9d6b460472e8449103b1bf43ff878b2302492492b8e568833099420c8e788a5b34341f285eb1a251066042805b016a1144280844f017a060c34a86930d2e14b419e8bff239e1ab475783b5083114b637f87e70f7e060c92486ad0a5a1442132c1852302060c042805b089a112c6d5881d1d363954758833d055602d437d88110e321cec3ca82649b5706f40df8ea2903b021402d881d016a24cc1558e789267479c0c2426388a21a640e385350a8a098a40ec44b089a06148c086930df206a4407857f0f36181430784591d1e112c7288e7907b7060c34a86971b7e0cf42838bfe8563383c1558e0684c71a54349869717e634f469b825d06f2394a0d4c6fd0ffe1e2c37d88110e32447c90a82631d3906160d482b1085a06148a48e97087e3acc918913e830b10b42288431030a47d2158c1a9103a060c34a869307b60ac44998e4301d648c45e980c11c823a5c04789350b5e38d2499ce7f05620f6c0d4881d03061a54326864522923a5c2ce85891d0e24cc07580c085630f6c34b81a9070e43940c186950d321a4c22881850a8a0ac47028e470a6a34f469b892f240e182469c85e11d2d0ac68728dab0d2e0e1c34982b11d2e0b6c30443db87b639fa158ce1908a21a5c1c5831f21ca1a642a282b11d1d38668728e0c8563021402d82b103061a5434985351a7a34dc2f586c687b706a487283db036638321edc3db1d2e38ec0d4869707160c7c042805b0562162436343db888e0f6c74346c78d8e02d21edc1a921ca11346d583db1cfd36ae0df81b31c2d0f6e71d844d07b63a3a443c2a921850f6e0d4844b017a1a5c1c3808507b60aa46d58e830766221c88f4dab8d261a5c2bf85850c0a0b541388e5e910f060c042878910221e5420284211ca246246d543db8d2e0e2c18f805b016a1be437e880f0ffe1e6c3c5873507b64854007823a87b74394349857f0b0a181470c860f231906a60c183db03523a7c0758887085a3ad2443c3db03523a7c0758183110e3a8c2228eb4910f0f6c0d48e9f01d6060c0df88871d6b2f4c61b8e9a9c531a54349808f235224d261bce971c7a1a5432686450b121674498893301812f4e349906a910f0f6c0d48e9f1c7a021402d8443088e3a7474d91b31d2e0ecc2c49130835306a421691490a2b1a542168693110e44fa0d4c1a907b614540de808500b645248d980b50dfa1ffc3c5893b24661be440787230dc21a5429185291d6640e47088eb502ca07548ce81a11c5243746d7493b8d2a149c24b805b17a63af228ac1830d2a193432286930d2e02f4222844d089249849388e431d7e16742c48d4117ee351c2d7836d0bc2494461b8d4305aa09c20d4c3db03061a5428a91490352391c7218e4b0d5a03ac49d8ecf927a03020d4c1bd010a016c28a9149236606a405a4c799d9a397407591f89577068455d41a9a3660f6c0c186950c9a191434986970b3a46d40d48589126235045fb8d47067a1ab42f08e5d21ee350a0d4c6fb10221cec38c81bd03060214768924901d60cf40fa81910326097c85c80f304ee373c0d490b71b6d14561ed8ecf236636f40de808500b602d437f87e70f7e060c32686450b3a44947238e4b18f21452892c1bd010a016c05a86fd0ffe1cd405e81830d2a1a4c34b922d0b122fdc6a3833d06ee1ab472e9125047548b60de808500b602d437d88110f2a1cec38c81831db63b449248443216a489619e826584ca483e0c8908f89fa1012767c1bd07b6021402d844b088e3afc7218eb307660abc05a86fd0ffe1e2c1f084d38b0a3b3a1edd08f09a638f41ed81830d2a483c29385232292125c2948e971d361a5432686450d2630ec2c4859d0f0e)) (q (ReplayFast.packedGroup 6 0x19342ce84510d321a6c31586e50daa391c71e8e4b08920cf40c58aeb18091b960c083fd03061b5471e84191c951b5604291690b123a5a204ce67083239d21fed1331d2d05fe0c0817f08a202bc204808500b602d437c880f0dc20ff489544098c8a19342ce86990d3618ac36a8e60815f060402d86930d2e113420480af037e36ac7238e71070e0e2c1c6831f0dca484c72e46e5817a1a4c34b827504e207bc13b90f2881311340c0808500b61a5c441838b063e10247238e71054602d489d8d128813060437282590812450c1548e3688131b9434b888307160c7c1c3838d08960604042805b016a1bf43ff87351cca0b249108e408593021402d80b50dfa1ffc3c586fb10221e5437c880f0f36060c34983b3223e10241ef857f092e1814164860f04b611642948e2a8dcb1a5c4418387071a112c05e8181010a016c349893304ea09c40fd82771a2636fc1518e411c3a00dc03786e10dca203c3ff87870e96447c166857f22bd36fe0c0805b1cd643ac1d9803700de1b8440787871cde0f7a689c693017a1a5c1c3838d126609c413b805b016a1bf43ff873521822c7634b838b063e02f458e8e369267016c3498e4d1c6a0a8c05a916924221be2441c44d010a220c7238ea3055e45a42c28ed89107112c05e8181010a016c34986971266220c13a81fb1a2638f47338e270546476a689c4510302021402d86990d361a4c92280b5035215fc683c62f0c0924ce22580bb017a0604042805b0d26465c05a86f90352203c2bf879b0c0a183c22c845707b63a747338421083a2c6c6d691351d31220e2258181010a016c7268e53103b0a9405a8dbf06f3126472d4181856a0604216818506f247cc28a4379830a10b421b826324622f4c89f4263a19e3afa0c2c42d086210bc8684181830a060413181bd1ba643949358daa84c706040c2918100ce0ad40c1808500b61a54349869704c62074872838707160e3418f832b06f247cc74b8933055a02d437e87ff0e1e220c07592310182022c49a85af10c6384c0d08db0926739647038dd701d6056407b80c122da022c0d08da486f3021402d8e5506f20ab405a86fd0ffe1c3c683488380b638548e08de4903b098c0c081852302019c15a81830be247cc6ea8e9f1d2e03ac9188e0301811bbe34a8e611ca6396435680eb1d9d17c69388e5506f23a6c75c84198d2a1a5c19e86ad17fd0de675e8265888e3aca131c181030a060c04286950d2e098c1b4838b063e0cac132914b1d2e17c407b83791d1e149c92c8497055a37ca132c263030a1a5c1c5832b063e43940c091810306021402d82651d2e17c41bc8e8f088a112472c8ebf055a10621bcc6450c9e140425883788be3098c0c2869707160cac0c091810306021402d8de51bae48c41568de3083302d429691ff0df50de604286950d2603dc24f8d0d1a2617c46f94265810a1a5432286990d26193c2268447056215142588e591bca38ac07b849f1a1a09746f94263830206148c08183010a016c1318419232602d437d88110f2a0de440e808500b606148c0818104c610648c980b500ce060c34a869704ca0cf45ff88c70d5a03040758ed088330ad402d86930c1218345e991eb0afe3a7c75682ab2261098e0c081852302021402d82630562464c05a84191d3e111475144198df620443ca8181056206148c08183010a3ad420b8445089249842968ebe856311342238ecc84c706040c291810306021402d8263232602d437d88110f2a0ac41bcce531d3e3a5c918852d1d390ac6042805b016a1bec40887950e3206040c186950d2e099419e8bff239e064c0c886ad1d5e0034768822b211e42d2132c6ff0fce1efc37d88110f2a06040c29181030602149248e590d5a48c42888e57076613d42024263810a112c2238ebf1d3e39641d982ab067a02d437d88110e321e549074181830a019c0c180850d2a1a5c1328263037a374c87280e71b5603040458091118e3a6c6d68e9d03021bba131c263030a1a5c1c5832b04ca1a54322864f05623a3c25685268563098c49981850d2e0e2c195831f070e439413284512302060c34a86450d321a4c3278501083215142588e971c56182490382d5126a096c441426384ca0614042805b04c6478405a86f9101e1d1c3cd82b106f2375474d4e039c523a726ead18103061a5434986971d7a433c72a833d17f234de2d78eb086f3464475c42b1810a016c0c2826323c202d437c880f0f360de41588e9a86f309940c2918100ce060c34a869723ee3a6c72a8535067a384446391b684c709940c291810306021402d826306f2464c05a86fb10221e5440e8e531d2e14b48ab481d8dfa1ffc3c586fb10221e5438c81852302060c042805b0d2a105c2938497219e0f7c40e800d23d1105e0c180851db639748f7852d1d850de60c29181082e0de4751441780b61a542938523092e14a48cd437983061a5434986971cba485c19e84171d85098e13281852302060c042805b0d2a1a4c1319193016a1bec40887950562394c74b852d1d3a02448e642b184ca06148c08067030605fc34a86970562039c06088c7127a1ab470142b18dfe1f9c3df8501030a46040c186950d2e37543568bff0a220cf429a8e0684c709940c2918100ce060c042805b0d2a1a4c304860f0562098c70780e70182022c0488dad1d3a108448142638a02) (ReplayFast.packedGroup 6 0x38cc02a80ac813f1a5c34a8183067a231c5ff808501761114221841723a61ab404f8dcf00aa38ca0bfc6970d2a2ffc3498bf90d321a6c315817f1da106a68f3806a815f01cc372808500b606140c0806b230246ec05a86fb10221cec38c8693015e06a474f84470c1a15fc8968e9a8353019c03981810306021434a86930d2e0cf44638193001603cc12f827704f609e40d48447243e1834060887b0afe037c90e8dae8353371c6d98e2d027e015405d809e815f46043498e59088e18342bf912d1ca901ae03986e5030a021402d83db236602d437c86fb0dfa203c40887ff0dc21d1c38c8735015e06a474d818300e609642f891b30d2a1a4c34b833d17f2433c03590ff1c9501ae03986e5010a060c19e8193000603bc34b8695118a2ffc02d90c31d9201ac18f82c902a2051c75341a9815e06a474d44d38c9a19142ca41a9815e38fc05780730dca021402d83db236602d437c880f0e8e06140c081830d2a1a6434d869309a606a475e82c91a96177c3138d4c85931a5434986970bd6178c1648bf889a702bc72a41a9811e02d437c880f0e8e1a4c34b86c721920c7c0f78ba704e609dc16240af80e61b94042805b07b646cc05a86fd0ffe1cd437d88110e761c6437c880f0dc206140c0818309a602bc0d4833d1c7a46b474b41a98c8a19342ce8183010a1a54349869717f22ffc463819317ee002c07985eb04be373c8e5827704f6015c0568db6815f19141ed864d0b3a46cc03986e5030a060c042805b0d2a1a4c34b80af1c7a394c74b808f0b1235048648d4703de17841398277163502be03983db0dca021402d91b3016a02bc9158e34815f060c03983db0c8a19342ce86e5010a016c8d980b50dfa1ffc39a86f9101e1d1c0c286930d2e06a4301808f015e183c58d82cb04ee2e9c139831f03de08ca057c6450c9a16740c186950d261b0c2c480af0da91b0e042805b016a1bf43ff878b030a24ec76d920b1db9180e34a86971cc21ccc2c48bf706ee351a0d4c183030201cc1ed84d30c8a19342ce86e5010a016c8d980b50df620443ca81850d261a5c05e84450886180c13a81a904e1180e73084170b1246ba269c6450c9a167434a86990d361a4c721862b1da216240578d4287b701cc372818109a60f6c8cb86031d36021402d80b50df6204439d871900e609940c281830d2a1a5c19e8bff118e064c005825f04ee09ec13c86c300b602d437e87ff0e6a1be440787470d26430c762837122c1180e03986e5010a016c0c083db232e02d437e87ff0e6a1be4407874709a609940c281830d26390c74f81f521863b1418f8603174e47f2372c1bd03661c0c6d544d387b6134c0c09197030a060c042805b0d2a1a5c05a86fb10221c6439d86e51c7a0cf446381930016097c13b827b04f21b0e6d186c31c391b9637e87ff0e6a1be44078747088e016c34990c31d920c7c2bf85850c06183c1658ba71d49134e0c0919700e6021402d8e431d3e07d40de84d321910f6e1ed83fd888e45221edc18500e61a4c34b8e431cb23a7c157808f04ea09c40de81a983de09dc0d4418583023992039c18500e50b261b682ca8353021402d80b50dfa1ffc39a8183218208cc18f8ba680e739fc228818103061a5432686450d321a6c34983db0c5601cc3f18e970b3a1b9436a8e370b1202be57a8d4080e711440c086990d360f6c31580af0306016c34a8073230206a41648dab1d2e149c29186150dca125c294904085930f6c03991812326060c0c084510d321a6c31581a9015e021402d86950d2602d437d88110f2a0b2474b8e530c2a14b449b913c85930f6c03991812326021402d80b50df6204438c86f9101e1e6c37081830302114434c869b0c5606a405783fd067a0b221fec6951cc218546a684590d5a14a42918e5c80e711440c086990d360f6c31580af0306021402d864d0c8a46cc2ce8073016a06f474b86e51ccd01ce322864d0b3a46cc22886990d3618ac34a86f90dfa203c3ff86e10f161cd461d84970a4e0ff437291f100ca01ca372c6150da901ce24b805b1c9647c40378073000a0544119831f02990ff6322864d0b3a1a547338e371cea39c435685891a8d0f6e0c08451015e04fe34c869b0d264532057c4510302060c34a86990d361a4c0579181027e1f8c31581a907b606f46d58e971ca6112430a8e9d0b5e35221edc183030202bc8c0813f0fc6114434c869b0c5606a48c9808500b602d437c880f0f363a5c30a845909ea115a164c183010a016c83541a98d2a1a4c34b91831cea2fe45ff817f8bc22fea09fc0af0d2e113409f8dab24ee444209fc44b089a02bc8c081810306016c34a86450d261a5c327817f070e0e2c1c6831f065612c40c5813f054206a4686825d17d904fe0c0808500b602d437e87ff0f161c3c09f81a91d1e0b248ea41a99ce2127c6ec418b9cba395c6eb83b32202127c389918b07bd05fe225844d017602f40c0808500b61a4c0bf9197016a1be40d4880f0afe1b843cd860523ae183c22c845703163b0c21080a11b69062e29883db1d4105fe225844d015e46040c0808500b6394c72e881d1c9902be22881810306193432286990d3602bc315859d07fa05fc0de8e970daa18540c58e668dab1a543498d4d1a9217ac6a1418b80b638dc58e8589221d05fe0c080af0152060405783fd02fe021402d80b50c8a)))) (q (q (q (ReplayFast.packedGroup 6 0x48fc76341918c8a028c326910b1ca202bc2ce844501661a4c34b81911c7a3a6c74b85890b5e06041fcd22918050646755842d01761a543498697067a0fe426c8bf90b5e386c06a80b50df6204438c873b217206421fcc3f91d6502be2278451015e3a747618ec7067a1ab491140af815e3a8c76d833d0b5e48ea057c6450c9a167426d85f1015e06042d78e96815f1a5434b833d083202bc5fb437980d6193432286930d2e35f46c38d8b1b2e0cf42d7859d246e3622051d14906f201ac322864f089a028c2698d76814711341bc806b0c8a193c20480a309a6364a204c06b0c8a193c2698d8a814711341bc8e512216191432780a310221e2420484d38952105e0b780651bd1102626d8eab089a10b404f806b0d2a1a6434b8d871b120cf41d98bff081214fc5f944098a0e0f7a051c4db089a10b405e80e7013e1a643ca841702de102474f8e9b076610142108dad008e028c167853f03d910262168408882f1e5439d871909b601ac9128d8686f3027c05984171bfa37b406a83792291105e8a4809f1ca202cc2268379082e14542698e1701aa0ac228acebf01aa384a269c33d0d321514322864f09b612a471544179d3e035470744098f2a1cec38c84db24490ff60358d7901aa3632059c0b305560aa471e40b38166394a1bcceab089a10b404f910b016a0de41fe84091bea10b475580b50dfa1ffc39a844d082e38f474d8da11d91105e18f921b0309104626d8e8e881310b475580b50dfa1ffc39a80bd08122ed46f74409885a3aac05a86fd0ffe1cd422686510c8a0cc48618e3d1c82391c26d818487fb1a4c16d83fba2f618121bcc6ff0fce1efc2168e571be2395472c8e5d1c0e136c29a83790a1d0f6e3f387088593185422b419d833a37aa132ce6b1c9a16bc73a426388c218ba12fd197237639320cec5af1bad062e73085891c69060e3568321176502ce1578e34815b0c848e240a9a1d21b8204fc44717a501ae035915c80e707040e28de7033a37fa035c06b0186033c0688073013e4834736808b0152111c927409f80e601ac0668e1880e701ac06880cf019a060c03980ad013e49a42048e70813f02b40c1806b019e03140688073013e1a5432686450d2648c40598e971d3a3a6c2d78ea50b2616046a040b3830601ac06780c501a201cc04f80b3246202b406186950d261a5c19e8bf9118e49bc222818b083246520c5c18300e602cc34b86950c7a193432286990d3609142bb8edd0b261a2c5fa8bf70b422ff2059c0ad030601ac06780c501a201cc04f80b31b5a3a5c8268e9d0b5e060671e8e970d2a193432286930b3a3a6c2c48d4082ff1dfc3be839481671a5c34a8183015a0cf40398bff0d262fe432686450b3a2fdc2f58e4b245e3af2057d22f1c9502b60c1806b019e034403980cd0d2a02b490692691cce39d4726808b1ce243ec3568e37015e22146a340af80d6033c0568073241a022c72690fb09a502b60c1806b019e03140688073013e033432686452472499c3c880ad00ce460472e92310dde17c472f85930b0246ba056c06b018a3b5c06680d124ce01cc91c8183015a46d434a864d0c8a16242ce89311a8e1ab463c40ad830601ac06780c501a201cc04f864d0c8a16746de85890d2a1a4c6a08d4718ea178422e86d4813f1a5434986971cda3a7c7689253067a10645fc8ecd0b5e3afc224826280e701cc2238bd300d6034406780ad1cce0cf434b81830d2a030c906808b118a0302039c06b01a23a1a035c18102fe02a40bf806b085a01cc0c086930d2e0e1c1c5860d0c120e3418f860f013e02bc90f8241016610440c5825f1b76391a12fc05b2431062e73584391ce102be0c0806b0d2610b49048608813f10b405680af013e487c72b8439082239720bfc06b0a2a05fc035818b243e097c74d84371d39097e349921f03061a5434b833d10f60fec5fc41a98d3a1a640d483a1030906a632886450661064e0f28542831701cc759806b00e610dc21e8ebf24ba3b320c2cba716f105fe0bf851500d505fe0358181015e395421e924724ba3972057c42d248502b673691fb1c9901ae0c0806b015201ac0c2807303021a4c34b838b015a0a84057817f088e1834120869300d6060403986970716061405682a1015e05fc22386090c1e0e1c1c6808500b6104472381bf217905fe18f80851c860cac09f8de504ca0ac407b81bb238902be0c280ad054201ac34b838b063e0e1c1c68073010a016c34990c30e6e1cc43e0880f0e021d1c05a82cb037e183c1588608815b01ac34b838b063e0da40c280730302016c04f8447243e47ec056832b24b2062c72a40ad830a01cc03583fd013f1a5c1c5831f070e0e3402d86931cb2023c87d90d504ea390c13b81ef054643ca035c18500e606040c1808500b61b940359181237602d437d88110e321cec05781a9013e3a6c2f891bb0dca021434a86930d2e0cf45fc88c7032605fc00580f304be09dc13d8279219e34dc056409f835202bc03986e5010a016c0c2818100d646048dd80b50df620443ca81830d2a1a4c04f8e9f1d2e14b48908e9c813f06a405780730dca021402d8185030201ac8c091bb016a1bf43ff878b0df620443ca873b0e32060c34a86930d2e0cf45fc8bff118e064c006800b01e6097c13b827b04f205fc04f80ad083217ac20b83e7092e149a056cdcf1b6e) (ReplayFast.packedGroup 6 0x28c226860d0afe1824307809f2302442c34a81bd07fa395c75f85151d620aac0308431016a1be437e880f0ffe1e6c3c58459233e0f921fec1bd003e1a4c051844d0c1a15fc04f9181221609240358d7f07fa36346c482ab085e01841d991308147007c03580a3083309246c340a3803e01ac05180ad8492362a051c01f0146092405640a3803e460404f824900d635fc19e80a2803f007c8ae41a9809a40da00fce791d06007c26c81a8815f1a4c34b833d015d105e13f80c921811046349869704ca460c5bf423580be08d2204c6171db90fe634a8697177e2f3434c8ec30a0a150c5e042b19cae39ac34e869b0d2e48120cec33d071e2f1c0ce8bbe84e30e3c5e3819d87fe2eea0c4c6ff0169060e34e869b0d2e0a6c0c1833d0312067426d8e17240636d20cec6950d2e2efc574838f04f6367a0c4c6950d2e38246d38e710342136c52d41838d2a39346d28e071cba06841c784db14d9060606c910281671a6434d86251da236dc76e8421197902be2d78b7e815b01ac6cb903d1b2635e420c8d7f23122aec6ba40a38d32151403586950d2e40f46c98d8d1af214d45f940738822061200fcdf501460964056879122fa389c01e8e3d00be01cc8aa8e971d3a02148d986970d26023c13a81ef1d360ecc2c4801f1bbe03dc0dd80110d8a204437d8789016a42cc06580c70e063a8a00fce3d00e63a5c74d85890c8a19342ce806b1b0e028c12c87911d3a1a5c349808f04ea00a400f91890ca202cc1988191028e3a7c0b6816f0842366454b40ad837a0214039869701461a4c0478275003e1a54328864d0c8a16740578339015a06440c08e411bc63b1c5758321174a13bc5c44181a312023c349869704e209dc13a86450c9a167475581ef04b206040c18e3b064237946cd8de1084249cc2c48377198d060e8c482590d26060c0ce8ed70312390a0c1c6950d26060c5d2419d8d2616247598daf031310845c585eb171d060e5d783ff171106060428deb1da248e48cc8ebd01ee0622056c6510c8a02140de80af067201cc326859d015a39046f18ec715d6060c76140ad8d2e028c349808f04e201cc04281bd0c8a02bc3288339030202b40ce41818c8a19342ce86950302392c71f8e471c92136c2c08ba48303193c32284b10d2a13645d28ba1111e47c475e40af8c8a01cc326859d227e3aac34b80a30d26023c13a8029003e09c413b918922fa09643288181032202bc07180c10662051c0a7816d02de146c6cc8e9705623b5c7228e431c0a14e454984211d050ac673f8e0d1d0e3a2c2c48539157d0646075912283031a5c0518693011e02cc13a40738d2e028c349808f04ea462432886450c9e027c0c0844d00e637fc6fc8df71bf637bc6fe8d9d0166108419c8dd109620c8424f8b8480e7028c0c0844d013e1a5c349808f04ea096434a86450c9e01cc74e8e9f0f223a8c74d80b30842136c6ef84b1093e327a0c0c6970d26023c13a801f21ee1822039c08500e6027c34980a3011e1a5c13a918904b249048a380b3030239046f18eb11d7e36c476182af064203dc24f80cb1be5060692086450ca20ce475580852312027c34b8693011e09d40f7827104ee45f40c080f70322136c0cec2cf030906467668eb91c6236d40c4c3b3007a1084065809b0022477c37841818d2a1a5c8f18de51b3610845eb8cb106ee2e1a057c06b015e362a059c029003e1944322864f066212a40a740af80d635f46c68d7b1aea0abc01e84210196450404d40a38c9a19143498697014601cc8ae81bd1d3a38f47298e970b5e167474d81810b1206246014073815e37dc9208072815f49046d540ad89b6478c1908e46814739e432280ad0c9a1674057915d0ca2028c19c8697067a02cc7208de31d8e2bac1908b6e816702bc056915d0ca2191405183390165062e521837114a902ce19e86950d261a5c26c8bf916d216bc72583211bc237ac0ce8589235502be056915d0ca2191405183391ca6395c71a8dd706421a5432686451caa16740c584d9174902b6328864501460ce40568df71bf637bc6e883210d2a191432792411bf212c46ff849f09a22e82056c0a3015e194432283390166442c73c864f0c8a49042589149013e1a5c19e80ad0562478c0c88e411d623b0c190849f16cd0ac634a8697030a2da45f682b103c226f409a8ddc83231a4c34b91e309b6391c1908b7107fe2d8a056c64f0c8a12c42168eab0d32151415891e3032203dc7208eb11d86145405642b18d2a1a5c5b48e2b1c8e0c846f34191885a1a5c26d91e31c8e385c15880f7064203545b580b50df61bf440887ff0e321c3c0c681cd026d02be32886450672394c72b8e351bae0c846eb86950c8a193c9208e550962397424f84db1741028e72880a322ba02bc0c8437980560f5a0c8c6450c9a16741bc80e30d261a5c0c88e9d1c7a3a6c74b8c370b1216bc1fc41918c8a19342ce80e300ca1a5c19e81911c823ac47638589119603020c8c33d0c8a19342ce86930d2e06442d78c03111e2c420c8c6450c9a167434a86930d2e392c75e8edd0b0a2fdc60183ff17b102be0518e5103220de420b816f01761a5405790390a3607b416d8e830c8a19342ce8693081238f474f8e971d4a223c2d786111ac510263498697067a3a5c2d791c283233944051842d0166442c05784451d5606447208eb10a2a)) (q (ReplayFast.packedGroup 6 0x173c2be47e385ce0cfa3efc42701311f6618287550ef20e423ebc53903a91f4e09c87110c791f4629d81ea8f9b1c5c87047cb8922047a3e1c2f105fe049a3e0c11f07b70f6c31e47bf8afa154c2b0822c8f6f0cec0c647b5a0ba08b23d9d10900dd1e0606787808f630eb41f042998a9640ca14ac2990d520a523d3c2a11c0209823d2c79b08a91e660148103062e08b23cad10900d91e4e02780a68f23021c13c81f307fd1e2e38483928f0f0ee41db86588f0b06fc38b47818c2a10d422b477f8eba1d4a3bec7190e791d6e15180c9007a09fc3ad477581d211aa3b8c73d226e1732050c04f01411d860a483378cf60cc2197c32f0c960cda056c05f01590e9e02d83a687ff0a841ff475b8106446220bc083082d1d2602f90c88e8b01240964741810e45ca39dc0d108a91ce6219918c8e6f020c8bc409f836a027a39ac1b523b11cce04192268da30aa4368406f80b601ba038c05b00e101b602d806c831b02140c6423380be08ca04dc083013509860438260831f02140c743e380c20f8a1f0c06107c1025e0418096880f022420343df80c20f7a1f3c06107cd0f9603083e4846f017c11b423b80be08ea11cc05f047104e602e81388277017409d413d80ba04f2202c089080902660418098813b020c04e425f8cb6097a38ac8070e291cc640387608e5f201c3e5472d90261d02301c7ff0c051ca63ff87b08e331ffc39747078ffe1c1a38bc80f237d1c3e40787928e131dfc3be47038efe1d6a380c77f0e891bfe3fa87de8dfb1fd43e946fb8fea1f32344c8170d111be640b87d88ddf205c3e846e58eea1faa36ac7750f851b4e3ba87b48d9f1dd43d246cd8eea1e12364c7c10fd11b1e3e087d688fb1f9c23e46c58fce1efa361c7e70f651a463f387288be320442f8468f90221e02345c8110e5918e63fe86388d131fdc31c44ff8f6e13fa23ec7a708f9004636980108c8b1b3c008463d8d9a0042301c6c9002117c636280108b9b017c44345cb8cb61a422e4c65b20a10c4602a83108517023c14545c78cb6414a209c0910825029e04580a68aef19742bb43198cbe0c6218dc65f0635105604884148b8b1a4c2e3424380ce090a13ac08f04e909b6047826c84df023c137459d811e40d2139c08f04e50d4e34b835289cb1a54272457d8d26172a273c69509cd13a634a84e889c71a54271414d80ca05320a7c065029d02060318080814b022c052414b80ca052a0a4c065029115d632e85748af719742be45798cba15e2296c65d0af5145634985c889a71a4c2e6444f8d26171218bc65f062d0c7632f831c862b197c18a44198cb61a3a1acc69706b10d5634b835486a31a5c1a84199811a06620cbc08d032d104633890948813197c830440180ce406a035c06b1b1d0ffe39c826087fb05940ea43f980ca05ac86d43a78a7249921cfc55f005d0ac607c814780ca051a138c04f21e909961b1829684bf19cc344419d8e921cea0c2c53b20a9060e02380d921e9028604580db01410606291852508fe13a209fc7c10ee104de157805f037a469c86187350ffe1db205ac3a70d460e7a059c7750f3102be4078716815b430c12d90f8813f03c40a9813680e702340c8401fa18e37d473c8073038e007c8c0869d0d2a1a6434d80ad015e0cf404f8247052e3a0c05990390c5e453c05a86990d361a5481c862f0c8a19342c98e971d0e48f460240b58d261a5c73982651cea49a43088c0881670cf434a86971cca3a3c26d8ae904f23892057d1e7003d02b600f8249013d028e01683d6813f01ac6c240739cf21a6434e809f074a007c8c0806b0d361a4c34b80731b1639ac7098e5705620e3c19e8bcd178e0fe40518ec70bc2189c5e440a3808e460434e869b089a04fc2008247052d01ce00f809f0d321a741d280a300e602b4057833d033a03948c0825f0d3644fc059808b048e4432059c33d037a4604885864d0c8a091c2c9827103061a7434d829b0d2e39d470d8d95237902be0de86990d3a0e948c0825f22161a6c7268e611c0e10ec069838f048e189c72f861311d6463a056c073003e027c34c869d074a028c8c0869b015a0cf40ce8247052e02cc0c080ae816710bc21d8ed0815f007c8c0809f0d321a741d28073015a0cf434a86930d2e02bc46188cd07fe22fa057c69d003e460404f8699074a028c123863d0c8a1a2c03980ad067a06f412f910b016602d41208411015e102474340b38c9a18f434d85770166060e05a85af181502b634c869b0c561a547268e611c0e39641c7861509b230e2039c01f013e1a6434e83a5014606f48c0825f22161a6c349807308a2111c304860d0c1e02b40c1833d033a09041238185052e09c41fe8401016b02d420c8e090192367a20cc0d3018e369a200c0e522050ff621b84011cd109c60308e7e816b02d437c880f0dda09c47048e211b4e068401e827d012d09c66ca8b1a833b1a5434986970092011c6cc8a5b14c20ffc52b41839c9a381c8a38e5501a601848dc40ad8d26111c304860d08a21a6434e83a523021a5c0c180930482061426d91ed2362385c19e827080e7007c04f86990d3a0e9434d8693027e1134683824100e5028e8c0806b0d2a1a4c34b8d7f1b0206746bc409f803e01ac20c801f00d602b404f801f0492460403586950d261a5c6cb8d7f0b5e0cf48e3409f803e01ac20c801f0d26) (ReplayFast.packedGroup 6 0x24d42f081cf1f31212e34c88a1112e13c442548a98bae0a6a425c8b310952286011889f029d225e49e83771151213e21b8b688ebf022c0468df08303008c0a7889f0d32060445588630ebe0e2c42746dd8cce1b72427c023029e227c454814711a2022c427889703c2231c7a581a51e39225e45d8f2b034a3bf2427c08b011a3df47928ef9118e06ac0f08f688ebf1a6443188a90cce0bb4099808b070623841b5884f064a22ec1a087670ebd1b7619286850dba203226cc65f186d06061c580230216053c44f86990266060426c88a911420d8444b88d11191136645881810d3204cc278810b09b221441b08849119222ce1bb887889b30244046836b1eea13647f5418191661a840c048b387f20e8c011814f113e22ac45048b189e2212a455c4f109da217a450c3f9115222ac431418187f2008c0a7889f03022284454892f10c61b04455cdef11c122861fc8699017a024404788a11156219436086bd10a2204443c887106d614547f985e110d922ae05e8091011e02346f7818711561afc36089411022250c28a8377117a24fa455c0bd0122023c04688e70d7a23bc40888ed06ee14547c085e111d1228605e8091011e023442588ab030e1b0435e88a1102222dc459851506da22c445ec5e11f01060601183f9029e1a640c084f710950606294889f011602340c088c711a2218c7be8f9703423c7244fc091011a11fc27441818a5223540c0837710f2061c46e88bd113d237605e8091011e023435f891f102212fc28a8f871f063dcc2d7895691ab37bc46a41818302061c46ac85f097e227a0c0c5290122007c05e808d1efa3da4299818116e123461bb893c919f00cc03691770e65232633382ed060e1dfc19248c7922612fc49748bd91ba12fc473489f811e02347bb8fd3067a3fb2427c66705da0dac8454699909e227c45e80bd0122023c04686a10d321afc36088d111aa060440888c909ce145446388cf0a0a178480848bd871622f2460c3631afd187615a861c917b008c0a3889f002a23041d18361025e05f403f88bc9183008c0a78147113e1a34469808b011a07841fc88c91bda12fc460468d8ce61a3245dc19f03423bd244fc8bb113e0e0c6f788bb113e0e0c045808d07f223541b88df19eea3c3c0d28f3c9bdf022c6f88def1be73c3c0d08f8c9be302347ba8def86d60dc446a4ded9e863ddc0d28f169bd7080c10286589bd3021c15087c48113022421c87169bcf07c41084de5824a0c726f1c15d02790a2606e8289220537861a681969bbf19a43584ddd850e37660fd826c9baf1de43bd8755100a407a6eac04b0101321e2d28c869903168c2d08c80902b20544004dd3a0621a0a6e8c065095d15be2a6856e9b9f2ebc2d94dc78c3636fe36c88089b7b24648104dbb88622d9c1f24db7806636d621080989b67136c20246f584f6025c37a91709b63100c22b4dafa2ee025a3e5c0430f9536b624884c68e0b1244382806c9b570d2c1c247058e0a047a6d3c05121e9369608390aa9b4709ec0fa91709b4319cc6cfc6b920f536762ad8d9b8cf219626ccc0bb0c11067615082c5033a45c26cbc2a103e609e41304d95887e16041f04d93a22e0b1a6c7c61505953636080814e9b170d341364d8984b617847eb4d8787020bdc1a84d8586ee42a26bbc1e11aed36062a5856c8ddf163437787c69aff0b3c1d44d7d843e0c52098c47f09c904ae0988017025535ee2f086b09af3173c3554d778a8e150c0c883a89aeb15ac39787dc9ac71adc3554d4b8c6a15ba1ecc5d50c5d0f461e8801b07b135261da83d29a8741ec32385769a831c0c1824d3785e241a2689c67b0665343635f82db0c4d341e1b082270639327e360853e8fd7039c3f54c7980fe05f263ac6bd08c2151a61dc2e506e20c9261cc6530aee15d402c83b707a530de1b086aa98170bbc18c4c0986c20c5a602c67b02860cca5ffc26906ad2ff62a9844e97f71aa4351862497f301fc1fa4bf78d7e0b6c1d44bf58d1e1e725f6c8030d092f665ec83068aab155c2aa802e97b318cc3424bd786be1aaa5e9c6650d0a24668b28392920f241c27c8918979b09a42e24bc18aa615da5dfc26906a12ed604480870b692ebe40287dc974f0b3c1d04ba5900a1a125d0c44508ce03022dac54d0b692e2e1a6838a970b022c06d80c096ff037c5bcc05321e91f4607487d096e304247bf4b6b96421e225b4c3b307c22d9e054806e963b03a4891409f807601740638b11013e1c2c3764b118356025a57ac03907c202a4036451d8a3a11fc2714aeb8202065a574c0970fee075255fc10705e2065a55dc47f0a2e138a536c17d028d298607d8196937b032c01f842701351fd62e887f48213065c0cd810909c524ee029910285230e640f6428fa16e013c148828e873f15841cf428f851e204a499c39903c924c60a881e491d7039c0f248cd810e0aac87348cb8f0e0f4a1cdc39d07361aaa149c29322051fae82c853e846f1fac11b48c585de0c52461c4330e2d22fe29d81ec911f00cc213888780da22168bb80989107154c2ba487ba19a173240ec2cf1b71188e03280c08c43188c31086aa902f0ab489c477d83e609843be8212902704a409880fd062920463058609101f15642be48078a7211523ffc3ad07bd1ff62fe80c08fef2c8439247f58aa615f23f5d12707c91fa62ac85988fcf))) (q (q (ReplayFast.packedGroup 6 0x2e926dec36b1b793bd61b88dbc9dbb00ac00d812c9db712040174ed9a2fe1a1276bc6bd0a7d3b4633683710d613b3e12085969d9b1b0429f84510c311f8e84287e29d930db440f907f0fc53b1e823909b103d3b161de83b50ae93b0e10281fb0aed3afe2d18eaf1d2f3a5c40d49378b4624da75ec6530c8e12a275cc5e30b4642c275ac3331d6704040cc4eb18b4a186a73cc2cf1cf13abe33485e30d5d33de67b8cfe9d5b19cc2544eab84aa0a1c1294cf78bc633da753c5e10bd633e2752c11b023225f2751c4b918b1166e2cd88029d43120c32c4d178a12345a6b1c65b1ac53a7e35e85449d3b0db43584e9b8bbe33f274cc5e121613a5e402881e8e2b0b9438a87dc9d1f178c6ef4e8b85aa391a743c2230af53a0e5448a878b4a2a1a73fc2230aed39e6111829e9ceb03ec0974e73897e12cc6384e718972277a737c221053d1ece06887b2831b0a940c64d858cda3612574c0c715d123360de88cc874f03441d3479981f21e621ffc08707fd1bbe2cf86ee8ad716842b54cad875e32b26c7c0d71b1d0ff606683fc9cdb11142924dbb81a236ea71fc5d31c7d0a4607382909c5303cc7144e27807a389a6f3c0371bcd321e2d08c868fbf032c3ef4b1180762c42131c6bd04c5223e065888e8e73035439c4e45885e3912715c03b1c55380e35f8e02962b167c6c0473386e24232149c0df0525106e0628732817f1a4c03280210d2a02fc20d8067162a007a5fec5d117f939ae028822c9cd300641374e678c960d42732c2f70661398647383f89cbf036c8814e5d8caa166272dc5530ba215da72cc2f106ba0d4a1f1c3ad07c5395e06f80a49cab112c2e08606847707d411d4e5380aa04ba548c4ed09f613e45484e518cde19943358d6c9c9b2784278896c991315442c94c818b3e16946444c7f9906320463f473780661cda725c04901f205b40944a29944628a41e18a249c9315740174e478d7e18aa722c3af083a1012100c20104dd390e0228569078d148e22484df0a452dc600d8b7105de04b2720c1f9048538fe13482968ddf152c6c085e30ddd38f679c8edf04963cba5fac427007e032c21883ad17ea1ffc3c4912f0d1e1e7c1e284c108a92fd6213803f019612dc25d83c517ea1152675c4b7097612f4675456b8cc6152c2b586829c6f1bc438c82129c6b42643574e3389be06621a1c343051538c68b8873f1bd138b60e1849f027120e62788838906313e441847958f2a1c9a715c1ab018e0262714c03b034a047a713c27f013538963d48494846707c41194e2184b6407270ec5e306e2377a70dc6650d091d260fa8748902b205440f4e19a13a420a70bc4df0de9385634488009c2715442bb4e118ca6191c256459b8eaa0c2a2cbc59b0c8e165a707c6610d5d35fe0f88d7e9c1b0db48514e0987661012703c7550609381601c806d078e1a3c3714e0386c60b541d44df780ca018c6fb4e018dc243a41ef4b6b96d602626ffc5d90d551f6617287d895eb0eb457a42c7a34a0b1a6fec369067137ee774815b1dc137de6fa8df71dbe01940318df982a63b826fbc0651bea018c7714df59bea05640af8f209beb3ca40aa8f589be71c24410485b8eaa0c1a423c84710b537c6033806505de0cd26f7c0671b0f15442cc4d7f85461d226bac1bb037a422a6a4c27504de0bdc6a0c35f06a51ece22a87b30f3d338602380d9010132b6217841d080a0f143c18796986f156426947418c0215642c9471f8176183237ac3b50825063619e827b0e3e0634001800b0de91c7e38f871d0e7e1bcc3a08005012d0dfe0e282b306fd1bd615086f497bb01740e187c496e312041de86588c5b05ac0a4423b855208ea314c6290d4218b25b4c9190d0d26665f484f917b9255e29f8dd1205d16f622585bd077a10524a1c94309de13b464c494399c213e4656494186b6361a49fc93f128225cc08c8aa69283044c08d89e4927f266451c8115168d216e4118833023620a2423c93f108e046442d493f822a044c449456b90061f242b5493d8d2e0d6c35549378cc61a0249ac67b0cb124be3609066922719d483d49018a9a15aa258c47f096123be330868091db15442ba48e98aee15d402c8d4891cf19ec25448e18bc215346ba85b08df315343e386f90b6123762ef854f0b6123561e683cf005d234603f817886f3005c1bc48c986e20e4a463c053014d203e048808f101d22f61d088bb856a186a2d7cfb31f7e16bc7e448b78e5e1fc2459c54d0ada22c66a087ce9157087c14a48a9843e0c72450cfd51e3609ec7f1489f81220234273489783c20ea242bc857112e13f4480489789f6215a44ad0270d61215e42f84f910ad21e62ea86aa90db15f426985cf0c15218e2ee86b0909701fc1f848498bf6189a41acf291e460684779482b89fa13c448148258df61d623afc3630116023c16a88a88bf317e436487c48d330ddc816468d8a9a15b212fc25f0d1a20ac08d88348d1b0454089889484bf2094424811910bd060612f818110960e2c011814f0d1a21d4045808d0ebe3dd41fc8df284bf212c0c086990046053c1c1825f10ea13c444f893884bf02f405b8091011e097c35086b90d6e227c29181eb10221454450889710c6219443c887110da14142f09016912f061c44b48a18122023c0468f711ef63df47bf8f691f0214cc2d7893e912f24f4470892f126e) (ReplayFast.packedGroup 6 0x198433386631765433e0a4832ea19b155c10c852ca197112485550c98a9e177c2d950c78c12164a1aac35306aa023c17e50c3811a023c1aa451f889a147a85ec4c50972273a85cc9d1097a31a285bc0bb0a3d0bf617e82ff005d42d61148578a167047c86c81d4a1570ed420a50a98cc2427a851c5e11c1d41ce33085e30b4641ca84dc679048215442ca4d638baa358a84cc5091c1d42566e3881ea11f178c2d18618a1170ef42ba46ff92820e0437f5085841a1694703c661103e18d681988030c6a381a77ac63311612f5e2eb8bd69a1314146844d7f8492165a69ec5090a0a346a68ac26f20d132c668a84eb09ea32c268accbb09de34f265cc5091a2932ce81886809587155c10c8576953b19dc32c4825904a15ba29bc537153a13d4561453789fa13dc65c452f81a635fa295c3710a5e14dc29583931be64232297c37120423bd4400852f204e423255ecabd09ea13dc54a4a6f983e13f45374abd996613f455e4b3989ee2a7a51bd085167213f451b508589ea13dc5174b3b967613f451c50678bd639a48658dde9d1713bc5464b93970613bc5c94dd38bae3a2a36bc6d70d05306e2778c1a99530e241a8417f82fe419c654462b8bba0ad43154ce399c613bc64e4cdf99be13bc6494ca9995205fc65547d986e21f6266ecdd3120132ae65584ef09d63242655cc8f09ea33723c7c4ed09f232aa364c6c90f1d32a60bf8ca920cf448476b504d89da13e4658501f8bd619a43574bed85ca1fe45f64f8784823e1a654c17f166f13b427c84f31951268608a89a0861318ec31f859282ff05fc1848b37151a13d4552906714f53e5e49f9082966f0c240bf86a109fa2cda6a5c4610c512cde6238f971ccd244e27e8af68fbb2cdc27e8a308df713e454e4309861213ec208c4f915310c2627c908520d605fc27d85d507ee352c184841107ee17546a58309152a083454f85d5152a15342eb83f7203e1bec3ee8a490b621cbe2ee8ece8613175454a820d0a9a1a8454b904d0fba41dc39783090ada0b942d08a4912262a726a5ca95041a0fdc8458d4b0823104454e4d4b952a083454f8661091e352a845d04d0fba1cbc249856ea10b05fc27c85d720ff13ec511506b89f213ec51750678d423e5a526c4f3149941862a5866322a5415616d83a0904b2094185505385ee405e33c83349f0311fc4734f2b8aa23be633c8f7c8df71534172866d20721d643a986fb0d1212242b74ead823225a26a5c68510061f243aa830b060a124c6a54c439df2408238ac68510061f243aa856f09260c2a37fc2011cc91ade16d8e468ce30b74060442b8cee12a21abc4fd19250d1627c8a948507198c795417f86ae0d141418a8d09ea2a9435e867105060d5c1a28a8d09ea2a940bf8a7b05b6098a0bfc357068a0a0c5538a8d09ea2a9480b83f714d2153435e817f14f50a0e1ab83451cce1af4338835705060d1473384fd166e2bdc80b83f71926153435b901b1282414c3ac86ff08551ade2a686bd188e05fe23082630c4a3a7c15a85dd038e05fc2d8434589f213ec6218a2f0d7a0d14338cec51f0210521a2c4fb09f22a7c54c869707ee2a542a69055153a196c6b186b7082a0eec1de8ead09ca2a3c1a284730cd6196433a867114921c54826505589f613e454a84fb09f2153462186bd203e1f742d885dd0c4a118453c40a780a2029a829cc93207a2e0a828c2b50c51413654f8e69152d41060f08542a07b083481cc2e5060910ae21585b0a06f384c2cb82450c513e0e1048e129d8712d425f8d149cd3153c2f585b08fc31184312442b8bba34321a3c1c71d3d0a0e1ab83f704b23b0c73483471f0628c45558a25151a2a9c10685b50fba1f8439787010ade10ac1414f8389fa399c80b8af7166e324c2da820d0fc21c0414082b51f050d1e1a384f909f62a7454c83f704b20d5c7618e6909f213ec54a85b50fba13e427d8a2f203f201483b84fb09f2288c106901f091e0c2a81ac44b01813e661ad82f707020d4a7c3c6791cc90d1e34b86b7082a0eec6b1834709c91ade35b8f818886112c3124ec3805209ba734ce691d8a1054761905e9ee7310c7338a8d09ea2a92733c4f709fa3242621c4f909e613ec54943578d2e0d7c6b183f71f020d5c6218e67202e326c80d835f1f0e2a3455884f5154a3dcc321863b0c7e19741a88aa706d20e242a68f99103e16847be8aa89ccf1a5c1af8d6309f213cc27d8a9315322a7c54e8a671ee61984321865d06a22a541b4854d1f321a1425a8e67151d3e6635e8803101a1f6c38485b10722177415a862b052e0a6c2338da69f030fdc12c8f811f31326e55784fd1935406e60d84fd14d1405e64b84fd15553e667c38a8d09ea2a9435e8a7b1f2f118429f4f8789ee13f464882d31f07098c6234f818d2e0d7c6b184f909e613ec5498a99153e2a747b986610c8218ec32e8a950b6a1f744028685096a12a45474f7f888614fa7bec2410b31399e47384a90712399a621c6bf05aa0a5c14d8051188643d21abc65709c20d5a7bdc5eb1da13dd612b8183053d05fe0bf87e09ee71af45eb4f718886112c3154f69890e06542724f4b88861052795c5a10d053c9633b85928f171e2c4104f1d84460a5a77ecb9306e2338a55ac4b515693be6172916297af1a5c5eb4e619cc212ba2cdc59b0d092cc62d28b309a13141c6844ba58cc2)) (q (ReplayFast.packedGroup 6 0x6e41fe51f5820238ca382c0350e0947ce1d68491078947c62e08608a3df154c2e251ed818a213a1e3c783078d47ae27b8904913b0db444e48df91be0dc445351e98cf624aa8f3c5c10829478e08d9082a3c30b9c1a051df898a46ca8edc0cd0f2a074a47ec90509e613d447e51d980ce01948ebc6550c8e0cd28eac2e70d11474e2eb86bf05aa189a48ad0f5053d241648284f912294746879865506712efe1af8bbea39f19e46f851cd856a0e825e6c5d3179939e61b18e788ddf19a43774d8f854e363a8e5c36117ed399e27d8e669c7f0d7c71f4e278192389a588c0c71621086e2ec821aa3330d748cc462d81f218b26cfc6751b3d35d60d98d749aef1b046bb40ad84ba02b28e4c03900d908d603680050469471e2fd8414a38b012c84851c3809202026bec3651af947062ba8ac311a946fe072807f08d946f61b286aaa377015c1e951b981d2451248cc9190d0546d617391b38226427a85ac60d0c4937be17d82f90cf237bc2a8913511aa42d475151b19e863ba40aa8f5e8eb73f7c7d38f170eb63f0a8d7c08d012213a28d6c145095946ae0a28334a30f3a8c8c34c2782820cd260ec5ff1e49306e60d8c1d09f2309a481c4ed09f2240a0c6c0c9031946a632a86470665469e11e8206a1c30e1c1994d3d896a31ca2c8c5910cb1268e1b689a29a770e1c689451d8a3a0302626d0e109e613e4626421b8aae086c2bb4d1180ae04b2622cd3d1a2234ea5dccbb91889444617b90a49ca319ec8884ccd9ca233328d2cc11096a304a8cfc517026137e67d58f1b04fa3f5260dc4ed183537d66fa8ee31bf23b7a750c6771d4141a6046808f20d13f3e2ea85769f433f4c7ef827b1e2d3e7638f8628978302445e04f0b8d46189a782c695233d3bfe77f8fcf1e1609f47d04eff9dfe09e413f8f049dff3bfc13d8f9ca33f3a8c49a51918c92166249ac47f12691b968c886e497031c7c5c0519d86d240b28cdcfdb1e1e09fc7d247df807e1f7a8ccc2f1062d465e0808146a32317542a988e923212f061da802e8ee7140440a46e58baa2f022fbc5f70dca1dca8cac0f102710eee1dd8412a313052419a51478eae0c1261dc2ab067a451a591d1891645303e3368c3a9773303c1b58bb8a3270db41c951918aa6175485ec57d03f6460a815c2ef12691d863b0832e8eff40e43bf8c3a970318bc81586268fc7096c3f14b7396e62e0285cd0bd2171463e19a918d820a19628c4cd7104b6303a8c3c67b1d41460e136857ca3030bcc17a802e9d470be47514d2d80ce34b2815c44708d53a8e17d802e98bb111423549d193a227342628c5c93a3130c25f89d09c6b19848154bcb8cc238d25c0cbcb06ee2e026efc387066134462838d109aab3a8c63249c9984613d461e49c5938a27226a2c67b09060bec32c46b58d6a377c6a285051aa945fe0a1832ea2fb239c33d917b8cae0cc24e0c36b13812dce1b8836d16e545e607e80ff0cb145d617d83308fc745641b687e29cff154c2e98e7e9d2f0db47474d2d80ca0e1c1974ccd8cc634aa617ce971c1d27264e48c2e938b34b425a8d2d098627124f8cccd096a130c4f8517387ae0fc28b6c2c31c6145a60e3854693d327a425a84c313f1458e25e89ea9a5b309425e89c2999b278425e8ccc98db31944e984b718e130d66818a17096e34b24e4cc35096e272257fc5a515fd31862f08aff86e240b24c1caff096a130c4c14aff95fe12f44c049e999aa12f44f44b0f98c212d46364b0996122c3c25b898aa2c3051c256515f8cc219946974bb78cc2199c5db4b5d8b4216945ae493b81be24ea58ccb19041a2d7a8aec54d0b61456e12a8dd5049d37f63358dfc8bb711841f944d98d82176c26c4b8789da13e45c34e07841a381a8abd13b062945561b88390a2a70334037514f8bc2371c477504d878631525a5c4f91695338e58f820d16c11c068268ce2850b1c04142514d8176149a36fc5010dbd452e26289e4a29312e4668514781e6461a16fc6bf05be0ea277ac4f51705392677a856c8abb19dc32c855b8ab6392211fc55d047d450e1068714a27f01fc1294d1d896a34726fec7ab204e11dc28484a10d6604cc6fe47ad8f5a128289ec5a51d2e428a82ac6bf20a92e968ad8ba5103522c625c84bf15fd15be458856ea277085c112802ea26b19e412091338ab61662852c67b214936762408d9ca26345ac22a512d963a05f2718c2a11c612fb63338bec887710ec202512b896a310a38ac715091a123c412503185ba119431449f38d0240c43464895898612d44f947ed912a1fb2362c1890d8a143a893c2e502320c1a892c7e50d19343e28285071a1d447e3999087207144762a685b29ce717ac88e47cf9ce613a2380c7010f9d22ce172820d116544662ed86aaa05740ac3425117844e15e2888c4810cb1443e2f09094a21b0e241a9461b857e186a885c3cf0af144062248414a1ff13d46464dbfa11e36fc49b50fd90121bf42c650fb8aa23c9211fc23f0b3143e610490f78aa215e2879c6790b3143ae2ea8e12a1cf17542bd4f838baa3e0a872c5e10c3132ae00c802d07a52cde59b8caa9b3719742a88d9aa1c3311c27a8c5ca1b7140480f50d9845215ea751cea313a5373e6e786829c2b198c2a78e15126d435633686b09d47130463d4e7388921492634cc691ce63a8c6324c6998ba31ec25a8c68a1a3) (q (ReplayFast.packedGroup 6 0x23c04683590cae13a273cc5d91cf1490e9218732a54f0d6c83452a585a6189a61bc091011e30da951c64b0caa164a0aac1551e7946762ea919c9cbb192c72e486d817a0244047886ca54306840ea51e5a31647925d3c363174d473612085990caa0cc269bc08f011a0d7469b4cb38c8e192c8e64bf3832e13a25f1ccb31201296e52d84f109da296252dca5b09f62f8a52eca5d17e613dc52d4a5d89e213ac52e4195805e06541aa529f811e02443fa529d84d20d7c71f929b853a4a6606e90f4860f0d9410f8296821f0bac0878306a52f1a7c2a35295878624027bec0e11ba92d7631f863b1ef92d6634f86a50c5d2d5e5ae8b570b462d6209dc0f1027507de0f881f706094a4e224844d089d4276333909d20711ebe87487ae815302a48fe40df81be4a46221846ca51f09a44a0528d9002409c31d86411d5e1404254528b8d3e255c060528589fa275a941c3b507ad13d61e284f5098d4a062189279a08647f2935c3f124d62de25b5c0cb23fa10845b551c983824652481c0d12391123e24784c69057240c415885ea4eb10843d9512d80fe176a87fc1e117ed31366268e909233199c48c4c4da25a313494190ff225a4a0493c863b0c8212b4254814324ea2e849425283a25a197c9418491250f2734596811314f54a1693c869f0d4a14fc2a3862f0a3646da941d12d0cba0f4473d5281a502123c32d8c64a503123c32e926d98be1694631512da1fe49e432e865b0cbe44b4940928722964a0c944928524d94a2632e865b19f54a0e93c9281250e452c32d87eb0a6d255e28d8956a29719748a584c325121fac9418a091417168c5055289898612fc50185a11401452e32e927d0fd6339c2d0914b19c9339e67384c513cd4a169428b5b0b3e2d82557c99f041a2832501c4bf0986280a51fcaaf023228fa941d27d0b4a168494152878cbe097a67dccf31a06167c67d52858cba196c9368119142e167c50652838986283a940d2790cba18fc31d86410b26166425684a9048211340a39275002e00ac060807d22e544b689690fea4fb197493e927f8b461694677527d8cba49ee67885a119f144b603f9279021618ec32084ad09520fcc0a1912d24eb190c3539274a4f318ec3208065095949d68348180a1ff196c87f848f19b143fe247865d19a2169466b8c591222243c3f590ff199d1fae34f86a50fd549ce92986248fd7118413187eb18e949c626189f4a4db196c32f8a1102322d7a935c0df01b20fca934c69f24cf118c0ef8546a3e7010c8f952658cf20ce2892d1251af5498e2e985590b8949867e38f6106423fc26e7c54f0bbe168c6e7525f81f638ca92eca6109d1496e6f5826e9d77083431a49e3830e3aea44ac89513c5496611185d90aed495e07081e6a30f461c0175253889a46da928c47f07753ede15682a905423eda927c53503ad492602d80cf05420622859c6950d551eb62828e0e8d6719ac3d686b29ecf03c40da90b2867f0ddc176833e9def11343044d299a523d9c77b517b811e46e2694c1ab1ded31066948a11096e33ea5e2c64922f52df66208bc506ee2df2923c0c500dd47960db80d523c91d9680e836b0ec94916120824ea48737cc4644efb8a7e03a42a147e98c121fa43054ef79df6067c77b4f67834a3d9a7b5c1ab034a3daa3fbc94d111a083444d41db818e06ac71587f703b538de01e827f1c6e389a3a6c6910e9937ee6fd816502b23d7a503c445140d49060198096944f13bc513413981ee04e291fcdeb04d9385e2248e16a47b112437a523b899e066291cc27b05420b1291bc2a521bd1e563ca81d887c30ecc21b83e0a46b00cc03650ab888642aa919c3f709c50d061768340a46337dc411522f865602d2916c0e50a8d30f62b89218833b07cc13c819c958b0a841654a0785b611b24becfbd06423fa233ac6cd0ded15d62ec8574883319d420c47d781aa1f5a364c1010291074607081ec839f073c61e89cb039a29da0e7c1cf158a072c50341cf83a2073c4be4579877a13a427290cb0af117d636485f4a457175468651ef8ba247ba193c05d00be0c9a914c6191c8a4572132c5d704c9489e354862ea44b03e40a5485b8232216a7bfc5191efe138a724c14302f518d631a86311c9118d631a8682a4470cd412a82d90c4548860e38c74858f033c163806ea43f0164051822ca43b10bc22b521b88ca01f41f9521980b208b290bc5ff0b2919ce33984189a87089c90b83150d521a8c6a152178c96195483d86a10aed2e9625c8ba4a42b46040178123062d484e1ae831aa0ff41fc57b51cd862a1aa42bb4eb18baa089c561903b0aee0c641dc8057024600ba357c6630bd61aba1dec65309ca13a41de91009b0311242094b0993062c223ddc50f031e43bc3dd46998bc6168c34c48bd8bc636043f287c906d21fbc45e4b15a05a42541b491cc916f178c58a88b71d6148462ac8594a41f0d84462520d86c60e828cec2db0d7e43ac31786270aee111c2a9860c8fcb3a3c3f28b14874b17848ce83a5056a4252905c05917811dfe336877e8b1316242c18ffaa4132c742545107811a03a4883439b87360792164c0d70591477602d91dca40f070c24d9194a40b10f43ff5203886212743ff41218e1a435c090512381ca018c89151fd886e0ecc1ef51fb81e606cc0c748878846221a102d0d304da081422751f78a66) (ReplayFast.packedGroup 6 0x192c6f5c6510cae37aa83cc3772119353e6228d4e8cd3430c83c41bb836606ea1bec1c506f91636334858c9b470a8c6d152b3887a4ae2950c1b525694a2606a92b2a473032491c5249810e49228d0c0cf23410b2621a82c8a323194c8c8418d837a0632704c4371c1149f620e918ca0831b04820524788621ffa643c091258d30f60758c8683ff07fc61e5235a4fa4a2216ac0c52469099616a8264a48300cc92341d182de0742899c677226547c622591f0a40f055c9035205893248128fdc19f23f5333633e8ccc9107174444143fb8d260fea5b8c67b16e1471603191c4a31f0bec8c751838b9e460a8e3c5ff238d474e067884e874f05941d34799802e1e62815c65f205524d634a8934999b19846664c6d98b231b21aac35b06a926d64da8254a177036c5bc509180aa42420ddc0c7254104e60dd8138a06f09ec920493b87d224ec11183d086fb0acc1be50358b82330a6c9c0c91b26025a2fcc1c50d5a17e278ec45d0baa17fc81b4dffa3a64bac81a48798cba21e26e3c46507e5164e2a88ef70b2535c66e386829adf09041974d698cba37fa5a5d16523252cfe5a58b3e9acb17641b182cf1e391fce15f85a30bc61fcc7574d4d9a9a061c56c43e787ce35a42f58d6e87cf17842f18d64846335b46b985df1ae104f6062803300da1b8438590e90106016c0e1843d1c5a127c85d800d027a08c41f352ef8ec2051a976d215024a425a2c6c54f0bd6163228ec51d081a030214ac29f052a0d7c13a52eb888e0d8c5fb80e9018127fe66d84c313fd1fb63f6861898b34bac25e84c318b14bae4e684b5139d49ce939862ea5d308bc83852c59f123d6c0ac8ee4a0f70c54325907aa12b178c84a486383ba4b9a33ac5d1258918c601f83c50cea02622a4c5490c62218c2e252e785b20ea2972c1b503a919be089811914d118e62a5866f0c710e6e073839aa17f168433190bea5c70064014812892eb25d497181150236266a971c9e702262d228e0c0db014946c6360893c898f178488e433d887a14cc24c83df0f5e131a0cec33d0339429e22184128e0b03cc3824db3887236ca700cc07086238025b3cb6723f93b6e07f8edaa0db41b41974ac383ba429a0f4c6bd1585073e0e781e91f1d442e22586f4a1b331146ad50a580fe095a2b6c5a520590a16142856c9af3174c134835f05392b0e3498d788aab4704561855511aa4362843d039210e3b4281ac6bf0bae0b543174f9f86c20c727b7c55122153c861778125063130161778c049e1b3dbc0d38f349e0f1b6c4054f0185de4292770cff11faa0cf47bc4d358662483c697c409070d33ae1b2821f1189333e27c8c4a968b2d1408a811914792d16556811316992c7e58f8aa302262d1258fc115023228d257dcb1f1626114c57d44c199d6130426184c5199d339e04880672069280e5018ce69a37024422480c084f33e7c7868f0104f23c1a66cc6a10d520e82260cceb1a3633ac2608cd89a17140c69745079a16141c69a4d399a72343c6a64a0586b60e8a44ac895140a27b425989fc9ce346c47388f2102c63b82738c15d02ae3b7a44ac895097e39c2292d0650a494b863248657066537ee1ad81968e930aa43a44a1d9bf6287296fc2e5236546f632f91bca5bb17748f752db8e0e047a96cce5b0af14b5e0698b1aa5ab0c9424d908c8f9f1f3c27252d3a1260dc4828c80d1c6a1c242ee90510721498e1b48e349177174c93182970bba22ea968c5d304d215f2967c0fb03314b2632a864706613f462ec82231c253e8e21981c50e2d27060a8812b1be926de06992c89347268c4e0837106ee26da7cfcf9f1fa209f47d14f9f84fe09ec7cf4c878c3e0b82461c0d5118532061b0909698ff31fc6438c8119154b36302860b089615f2909c2f12425144e29a8512984b12e425f8c24a59700e460352c9854e44e2963c44b1aa91ec621887b0a58b154c29652c3837202228a2c0eb22894b0622484df082516462e082748b1f163c2c84ee383723b8a95fc435056644e295ec0cd02ca01b295dc5dd0b2d37ae6f58274a573127c1f252b781a247728c6c42f075e101a836c249016940fe30b921c9eb3040c8c64ee3886640fa6aac06301c60302694c087055644e261fc037180f03440374c0181ae185c22c4bc38b8218323a4c0870e912ee6836823897670b7431780e504ad2eb64e88d5496fb0c5484b8b7b80aa04a235ac6b10cc21ad25b9c4c3098a3392183c5d705a60c1a41acd2910692dbe5be8c0706d62eca5b6cbad187e0dac6004add95ba2dec1bb8bc295bb0dc41b68b6c93972df41b8836d16dd27064d189c1139526d672082569347268c4da4a1d9f1e3b8c0ae8f5893032dcc5dc497f934227ba4b0c96112fe289408c8a1c92ff044c08a8adc92c326044b0811b12fd4ad60ac813ca56710c429c8458a56301641eb48cf818a233a941c0530cba4a0a957c057025d487620e921c8147197400c80a2a55b034422c840300d94aae8b58456a42317ec90849a5801a0f7a4bac9751552046451d49a3934626924d0cea5134229028e1c107032d2bce07291c294432e7c5f5836b1861248657984fb144123ce47483d091e323cc27c88f0922f13ec27e8c9492230b6c12b4865848209523f3c091011e1f9a430c861096a12fc4904861922212e448b485f90be023425a84bf10c2467c43252a98122)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dc662d84ef188d045608d811513211b761788d7c89ff13b466743c3878629e2257c4fb095d042608484e6873f0e7c63141a385da0d041b586dd1aea0e4c07b81a3031e02bc27f46398e0618e2249c2e719ba124c6b3454b89fa13c462544af89f229e21f3cc3909c50e7e27c8c52853331948268c82852b1964142c013073d06be091813d8026455a05fc3e7052902e612c92dc812b1dc46d140678d7a1f82032c0eb24dd018e07c814880433d640a4401d8b3e22f2009d1e700c6004c41191eb00c6008400988231ba2145c41c401380c60074009812924c10086009801d00c602fc0939261012a018c05f80b923b212bc010806700ca0cbc1b4887705b6018c879883e817320dc332882d095e20a41728847213d0256009801d00c602fc09380b910ee008416791031082222c43988990226025477940bf90ee008416d806300ce01944198c811a0e302472e813d1082256449488b5129237dc09a80bf0732464c7b2413d90ee00841b08833063a019c6048e5d157e08246838c81114e04f40d783991fe2464c4568299115d06be43b8021059e018c15a8df72462209c41d883d0a960a147b581af1e59025604a890a9067018c00e80130251018e010806500c620cc47e413d844e008416d889d10f204f444ec5a10b4a253a449c6c103c20e8a43cc02105b6089c4a3487780ce018c12a48438232428241fc841107e210c75c883c906707840bd44afa57212bc41b48318d7a21e23c5c0f70f151f4621883de8643168c190478b899e063a258c5170961176e2808bca895f12d44194383844e396a190c6630bbe35c209ec5a3128902fe2d2859f12a102ae055806c804324c409e883311fa008409e890f222202fa010c32100c60194478817b027a224c48e865f12fa22940108d2c864301941808b64827b479c9008931106213cc48288d900ce0194031817b038e176c05f84b517a63d7c7e18321114502fe5868a1d00c601940bd80bf027a12bc1c1413d91b204f41c1c8df125504f62808369038e145c9678e5910ee490c44e40bf926223c4033806500c602fc7ae8fe91f723b9c93583f31e1e1f4409e8fee817f197c4788383004310241ae80bf00c6008400983f307e214f42b983d68bb7018c03288f109e624140bd81c7143a2364033832f222237c48e7836917a647a4491878b0bb6249a5e9c4b517a54b0e0dc81d4943b01945b2497d91b20c7c1b8838912f924c60328063126228728d3c6bd234d24c605c8930a573130c25e890e914713e4451526180ca018c7385227893a3f0a4bec06512fa3d7424e8feca40313ec439497d80ce01944be4f63841210224bec97d1ec5444603391111a59479e2e588fca34f175c8de519386d2464a87ec54b21f9464e033806524c1236e2ef861891b3236c27c88d8a30f19641a7923e914f199433388a6961b018c0328178960348fc2be45b18b621862458c8b1161a12d45804fdd8842106a784c08d0181137626e8f1501ae3c2226ec0c901963f721ddc4dd08920eea8b5c08d090e4b3a3d2c5350f49459669b83869c2310fc1f2464f8cf612b4708864f0cae22528b1c42f084211548b5809a9ca3175c13148959ca2461a260c4c111290cf6248833c8793124402183c8890f1a5432c8485890e12140174db5807606946da5105886a185422c50c981ce0e641704dcf8cc6373a5e6d2d108962f322bac5530ae942e60ef80ec82ab0554773503f80de490401a8ef291530d944545029896a458a747c44b23cd35ce06b903e94c7023c82b4785810a1e123d2c42f01aa4b0c3d249978696470a0c5c18b132e298a65cccb91aa516c620e85b0975f40848148ed0926f24dc5d790c89adb13f427c8a7a989f313c27e8a82993701341eb4ba389f2288a37dc6fb19350ffe13d83fe973b2d144bc811b133916e632985b909d12e4627e8c9c936713f464646fb89f61bea4d4cb91173a26cc25a89a8973b12dc2618ba29723269c5c884bd173935866b68d730b3e35824e9c035019a057c03644bb810e0a8489c43e7892e42e463d84bb13a508c61f3823098e3382490091fc8f171e2c7474295a17231c2133c2670ac2469a10dc2d30446396c35186a904463a1c1ec821b05293bee03f8e4893430db44d04e8b84460b4c873821b1cb60f6414acb7f052921de48e84fb10ed2d46351922693430e4c8b2881e92ff26844bf8ab102262d426adc187131d25ee4f684fb12f52ef6015801b025d2d96009801d00c6356a592c049025d294e529872694ab29545de4a43964a290c08d8b648317265c0c54d5b825e05e2594cc7f20152c7e04284db08721b12110c215044200ba0c6c1a503191d3606982c50e9a0762529d1050271265e529899714ed278683792ae932f0ddc522498f963e278408d8996855f2ca4157898e9653044c08a8b2883273bec0c94bd987261de43bd8755100a2f625a7ce8b15452a7e55884f9153d28fe6ad8a3f022a044c5a74d5b93da25ec08d899e9697467c5758517095d2b6e56d84f71ab50d061b5834096632cc45994a5386da0dac52949659696424a157c2af14b204644b242af8236044c4dc42ab855e0aac7d944ab88fe04c457584aa833f067c8c94a5589f629525b6c197233d2b3667a84fb15992b7656e8b6ca56b29848cf51e186da47826f5c64b0c8637aa543ca871591430e081814ea11b) (ReplayFast.packedGroup 6 0x42e0858c8306d227245378ba509ee29aa085c1c90cfa042c634864d9472320a085cc8306d2090403f886504a60ad416e820907221de43aa830b02161932560c02905f2462255cc12b1e852a1e060855b242d29e6338807910c9159e1208679184e215c2b34a39848219e4613885706d228e451ec0750ab63be251cc24110ca094c15a82091991271e120867912f345d4867464d83d605f20e4ca39039216842d28cf90b42169432641c999de07223f4c4fb12f1072633e81c9147216942d08cf909f232f23f0c6a906a5193627d8ad08a17208c49480c084b7208c1fa41c9839228e42d2825b0a16215c33c8241226a2a745f2425b8c9a072428582410cf228e42d28be50cbe0bbc6758c4b06620cd436487630292008401480f90ab209b412d84fb17d1096e78684fb160e096c67f464d8392090433c8ac1147219f461387e118a619343f48c4f0a951f861208679184e215c6b38b310acf2d9462341c994721694560915f06020724629856718de19343f045678392142c51c85a522be159c0898c53097a169408b90a117d1159e2b38a390b4a142c27d89ea8d6719e4359865521e5159e0e48c531582142c120867914721694613864d0fd2313c53c41c9947216940e48c6f1ace27ec54385a5138e27ea0e4ca390b4a142c2b390291472142c2d2856722be072427d8e1b13d6202c406811303961b6c384859b1db20e4c0b48991841e083415282c68acf359c4c8450b848219e451c85a510ae159c55c850b147a44d454e450b96a628e42d2850b097a25e2285cb5314721694285897896a7159c5608a390cfa19347414567947216942b38ab8950f130c66b49c7a2be335c4dbc11912cb1a142cd909f100615a431b8e248acf28e42d28a870ace35dc51e45678b4a25e425e850b822e2ab2086c4bd021a25920e4c9c7185a045e23981190cca386c40187a916a504360e48e1b101a1c24400902710061d5433290a122b238341b6916f0ace045c086820b0a161ac44db84790c052d4e5a9859a950f28e42d28d67150d159e8ac856723a92f9627d8b4c96ab0bdc1c08eb51f312b065608a390b4a13dc27d8ce88fc3335c5aa89fb0fc22fc2560ca390b4a2b042798aac96a715a424a4ac790ae2fba51ccbe5147219f45a985a3158e28e651c8cef9df23b3c2ac8ef71d79319628b8f80989f46445f947e98b2e112c3f44a3994722f9656484fb19e128e62d18a3917ca2b1a5f7c82321012f9633e8b5389fa32f25a3c1e305b202d251cc679157a215c6278a3918d634941208c53226a19343308bef153a27d46778b52940b0e045024b0d9046151a51ccc4f161a215c33c8241226a2a74629866514722f9427d8b4697cb297c629866509f627948da8be494bf12f425a89e494732a9c51c89730fc2297a586cc4f157a19345868a828c9b19e41208c2703c2215c89a8ef900fe194c326863f04a6243c0be4c4f989e319219cc2f71a820ce2632cab709f63342627cc65189d35063648d408d67142423b8331066a0da409986b299eb194c8794c65848219e46b38d771aea2d1c61589e5127e2a9c67a81cb097a40948548c6510160b8c1b486db067204cc0b34d7798960e1c6414d7589f60d126b3d135048219e442b807f10ca094c61388410442394c822817c984f0bec6134d2d8d920ce268dd0db09c533be3f08cd0999f04cc9324cc99bae0e42641c67923993196849880d0e1238d462dc6130721314e1c08f86989710241128ceb06ba0bdc42b867904820cd43cc8c478ab643ca5e9c2410cf20bbc6ef4a9d85de320454e8bc181f20cd25d0d18f23112e1611e821704a52d961128f20953b210490748d999de13ec563462b9da218ac8aa455d91b22a72240c4810ab92cce0f192e6963b0bc41ad8cc1044a33248cc80fb02512c3627d926c82a7054c7b34a7f8bf63432531c36120a9225e0f080b490871af42a147e18986210a2a4c2590a9112be3608896864712bc3f042ed86ee0bb43308baf204236f44018801101a36140dc87670eba1c24220833f064645bc06987488c031804060454b8a96298a53cc4f118ed298e53f84ef14f1287616880c0932313f4629497d81a2213a4acc0bb03c925464a889590842107478849599fea109c78949519e2a3ffc2118ff6929f2ccc4c884bd165d2526129824f009a038c0404947849e35541294945822a3ab2498d2e3063524ae16c80c09253078c2a3492781ba0292009c01314c5248e0098f088c9f004c327491d802645aa243c013090d12160098484912b004c44a490f80264242110c01304410d5600983548a3b004c28e490b80264bb2482c01324e523f60098dfe8ce3004c33848f180263ac246fc0131a3523660098eda8ab7004c2ad455d802615723fec0130ff923560099114917b004c90548b580264512457c013251506560098194915b004c8dc48a7802645ea3f5c0130fd52296009914a9147004c883489d8026482244cc0132429222e00992528aab004c2aa487980262f0243bc0131e0921ce0099180908f004c75142df80260b7a420c01322750bf600982fc907f004c46a483d802647e241dc013236d20e60098d76906f004c5c2483380262e82416c013163920a6009905680e7004c039419180260642413c01320b10876009821c8183004c0604823802640ba017c013005d1f8653d84fd188d)) (q (ReplayFast.packedGroup 6 0x303251ccd3f0a063492500c37122aa37cc6bd49b393662a824ffcef51729165e122859693f313ec52649f786b643fa4faca6313cf2c741c549df8d7a189a4eac38b14c5274627c907e85bf0d8406081dd05bd273e0a08c27048e05e24e4d1790251270e24187ac936f13f45424869870e46a2085c8690b46042c337c66f0cd1265641183f282173cac085459b8232130c2cd486990d22644434899389f213ec54d4991993213f455649778d5215524b9c48509c5259e11388c48fd31fa44f549658452086401749599cd21404919494f8a8606442a348fda16a11344ac854490d3042c2ea8f730646098c16e846100ce215c47e87fd0d7a21a485a48fd85ba3c740604869889a14fa433c8570181216e233845f0c45209632e86930aa63512405cb7f1015208625f84b51941202e5bc80dd1f391f8e67684b919b51f866128c33096a30a23eacab515491eb633d91ac83d705dc0bc807903d51eae7748f4302be3e3a3d4d07522f11dc613180670eaf0b743fe410b82161c52397ca5f24e2334238acd7506af0d5c55346db92e613ec4f246b3918e36e41fa467f8cfe334c25e89e68cff130c25a89f682171684085866902161684337c4fb09f22a5a334c9171551199659e84f9169119361698e3e8c6f280425f89e48be3015c1eb45a786b60e0482a456783c231d2250ccb91a65007e890801e840b081428a435990ae31d41ac8ed688cb194c27143958d7e215c64f85470a320e460f180c086b3078c1cc88290c510d1e22e846501810d168a48ce486731aa4785430385de052407c8316839f31ac25a8c5e8393117c060416989fa13bc551410d8d7a45a41c9410b8cf2072442b8241021644cc08682db153a23f41278865009608fc116416789861dc2086c10b021a059c0b485170a9505a608582410cf233d4254410d82d2059c0e4810b021a27420b4c2410b2e05a40e781c90216059c12091330cf248441818c1509da3042181c5ff082a2aea0e7c167183209042cb8167182e042c8498801204e17745e587ad0a023e0460a41699d9e07240b4810b02ce090489985dd0bfe073c8498e35179620341b4836d0a021c241818339179e13e45e84339a26619e490886bd082a2aec42b82f724ca0304233862f1d661f82181c2b505a630f41a38394839f471c55d870082d309042cb810b048217740b48bcb19ea1404473416982ce31f42798c6682cf07241208a6f0392215c90d80c0821b09040a1917f1472414c1c3410b839219f44e4810b021a059c6bb8b2b129e07244e4810d0216059c6bb8b3504823b3c0e486792422177471a836906da33d4593869705ee0ce493286c90cd20d64353925a82cf04340858567165e059c25a8b2c82cf3b3c086810b0ace2cd40e78c82821b042c0e489c9021a46940e489c90216043460c824102ce05a439790931002409c60986791c6a42641b48c1519ea139436491d082d3090428092bb1795059e0e489c9021604346098c19060209043598c150b2e17fc64186790482484442b919102ce29e4414416789c605fc1c3410d821619f40868c6d021619fc120867910ae309c64183690226059c410870907220ad451e886482cf4aec35841139a7a319a086c10b0482193408992bb2126202c36d86611c6a0da408689cf02ce29f2086c1c90cf248440b48e3506d2424c40586db0cc204320b4c661060613ec4db8344822727545458c730226072c5ec83690cca386c7838166826704cc4c984bd168504ce25a84c31329042e08581c9139235dc08bd06b0fb9042e0e489c9021644b433e8133138a04cc0e489c90216128c89681690cc2045c6158aef13860834337859a822f13ec5388a6b022e259a0b4cc3109f629da099c1c91392042c2518241225a19e490881330cfe260c250836902d20b8c4ef8cd11542083408981cb0eae0c2a0b4c4b502d112860e489c9021644b425181330cf2090423089830cfe48444c884a102d2277c6688cd51542083408987e3104a2f841df82f707ea31d482d926482d3130c4fc914313e904ce0e489c9021644b4230813306d205a4828909289470b4c72844a183922724085912d096a0b8e25e84948267264433081c904822724085912d2126202c36d813305c612540b38aa085c70b8c4db8167156d0b8e4fa896f02362592099c1c91392042c89682411322424c40586db0cc20b8c086c49502ce2a9c84988010f56198467a88030eaa19e442c885d021a296417b833924ca37f451281330d922a8c10684e5060a140431b84a0892b4a144b642e3a12620043d588030f5219840e48679048248442bf860f08e613ec181811710b6046443485a710ce0b8c17582e90b3612543ea9265008a17c409983ad09450c0e27d84732126200c330897712e615344b287f906061c524c8c1c91392042c896899113df27fc25a84bd13dd26460e489c9021644b40b4c60f150e386c40586db0cca2b3456089ef1562072c0898ed917b205a44c8859a95833a944b24a8799b613e46534a6f8bfe165a4e4c2410cf2215c16d88fd248a219402589c914722b047be91cb045928e616d8865248a012c120867910ae309c03c8a869393012c1208679226a01fc54e8ac10459042e0858d77146d073e2ee926282cf044c8d981cb02ce0b8c667410b821619f40e784c1138e0da43978e34839f042c33e84c1039e) (ReplayFast.packedGroup 6 0x164e42b88a48acf10c4403455d8372493a2adc10d201512f635e8bd688171f5425f84b915410c1e18384b5098626ea183c9b9097a2f8209ec13d0dba04f410f83650cbe0c1c40588a919820b3c350908d115602841d44307827a33ac6be82f3060e09421a8c4c120150c1e13a8306860726d41f9413d827a089c6598c891c261a848758f730b2626d429f42df80ae204a128c55d132104f609e82510cf20bbc120833505be0d849078c8123961e640b58b7c85bf09442ad830284a304f42b3835106c2215c30e82db2396094401689d505e2466416f8d150bfe4b3c3148485081620b4271435186a20e140868963126229bc334c3711fe1159e09e89f5027a043433e8f730cd2159c230873198da402a2b3c6bd021a1cc42b389628cd33dcc09e866906451cc633e89c513de26a429f83710ee519a6230866907d504f609e89908913153466e84890d11156e177867904820cc4697867904820bbc19891650e62425c10b82ef0cf209041988c2716ca197c2ad891d1a2a0e1a181c2ef0cf2090419883350ec62f4c69b835d08120c0c177867904820cd432f81451b3a210209ec13d064513665c38b92827b136433c8241226a04f441f807f16ca309c5c2802f1a6e43cc329809117e620aa41fc2ef0cf20904198833506060d84398413d85de19e41208331066a44d40a28ecf0c1202f454e813d0e630d741c3457986da3a622b7c447218d1366086855d1ee63a4c26c455d821a29bc171893118c2258a18dcadf09f6287a128c873113105d611182cf04ad04360858a6f021a272c128817485ff275c25e8c8c84a30c8c42b883f044e25dc32e82ff04a215443988e130d361aa418d856f0252157407f80fb0af227c4278899285ff215c191883f215e089c4bb89150b4619bc7e887311c261aa418d856f025224c407f80fb05fe15e452d82ed12c5226644c8029027927ee42b8977844e20fc18c8315024625da4fccd5f0b4235aa4d8c5eb175d20fe32a82f305ea20fc88b48d99a421684693480b86c2197c10f82cf0dba35f484682968d0b2e6c26189b0835f0d740d791988c3b08940928f9e82eb05d408b44ef89fa236430e417582ea094648a85a30cdd05d64fc83231ee605d4085891514de0b8c1288685140227ec4b68a8d097a13bc550880b154527ee26189fa940313ec27e84f113ae323c25e8c8d10170fcc87d880b157601f467346858cce0b8c62186850412200470990270d4214fc28090a312c527ee27c896a84a3042c537866700fe269c498825112c5269e36091668e6308a47b7425185ca17845008ed1210e0ad440d820904a21cc49744917896a2ada48ac10d132123b623f851708551d668148cd7098627ea334c37907e619dc48a8c9a8a0b141425f84c5134d187656885a11591176e548899309fa13c4647441182162eac2d08bb082eb27e408689910b460b8c08b817514c619ba171c2e308222aaa171c4fb09fa325a0bac10b021a26442d183231ee6116c4b189f908a2178448b89930c3a0f3c85583e902ea13e454b8a8f142612d42ed84e282eb258c4c885e11ee619a45508a1309c613a4280853b1b1a39d45e5817505c518762d1810b14de187427c8a9721f229c230ecf730cd22a8487b88ed04121aa46219039210e12f43ac8a690c3a25b24c9ca91169d245e0858a6f021a26442d183231ee6116c4b189f908a213ec27e84f1122e32346478993079e42ac1f48a1309c613a4280853b1b1a39d45e58175097a275a4c9cf7321ee23b410486a9188640e484384bd0eb224c44eb861d8db21874257499193262642531c9b521f529360f0817c945f0d8c16784ae91b3168c2d288d8944305f407c817a9427192432990c693ff3d740ae8ee693f304344e5c9cb06ae16944c849cb932616946ba49b5888e18224d5cd09094124561db916084373f4410d410d864604342518f728f1f006410a89148e3f272c5b745078f1e337a1a2cec3068914164d584c317290d6628385051a2d0436191810d1ee61af4230835907b2175403390b5225a1c7c22682db03ca15021acc35912c5206667e84c314250d661ac810d1ee60c8c3bb912d0fc7079463a456792624b4c53743599ee60c8c230856706b2298a2b3c323021a3dcc2b386bd08c20b6c31485dd0a7e140470788190eaa042c5378a2f0cd216847cb8b3a8eef1c7c81842ff85fe0d741138d1501f6484a31bcb730c6d1b7e16d89b489e71f8c2798d1c86d7288427c8b8f18460dac5ef43958cae0bd48b0410d872a0c8c0858a6f1ee6199c23086bd1262258c1b8810d0a7e1b7c3bb4963953e13ec5c84931a03613ec27c8a6690c7269c27d89628fbb27e44ff45f9888217e21a8c38905e20d742048cc306a10e561ca832302160d844fa82db0d7e215c4318347149a03022b7c2f312610e5619183950baa43ac7b9846104c6092c1f94395821629bc51787dd06463dcc230810b14de15bc5538a25151a40f42778755154631d41ca8779038e406c4648ab08adf042c53782e51ee60c8c23084f109fa323c83f8c93192e08342b783bf18ea0e541fa8bf900fa0792517c66709f613e483f8a951532450c5174a7189f613e4547912b145d29be5378a4b970613f45254a6f89f613e4524480b8cee361a359ce570d65086e2eb82d304363a1c111880b053d297e2eb8e8a949b17fc3144a3d9a9a))) (q (q (ReplayFast.packedGroup 6 0x24c41b5837114dd247e302801f101726041188ff28d73007c37d456f8d7241ea25fc91f096a24b217ac2f51ee62b1c19143eb8caa192c951856f07e50d8665b84bf19310d664fc85a30b4a35721abc35906ad0c5e136855a85eb0d841918f7308560bd416d84610c520c5c40580231052327a18bc36105ea415419182db1ee6118436087c11ca2279a17ac3611ee6197c1f58d0711520c5c32882f50d82446217ac3eb06c20c741129199062e215c43982f50cae176c4a2c40f17e513661d08245065d0fae7b984d910ae089411383230252208c1bc83ea923b1c544c8866f0fca258a26cc3230cbe330432a8f730c9619444e4807709b2215c12d491789860bfa489c86d112914de085853691e3157c27f905f0c1518de31b9061140523ae66284fd15a5140e6a884f7159512867768f9302b23d821acc4a106b2167c6848a3886b30d646a385031a551286475859f094123ae1ac8d569193311486c8d4f0a0634c2459c279021d05560aa8f5c9027203c24047ad8ca61eb414246218a8e150c0758621088a11b20c6cfe51f0a3f6480a8f53031a3c7a240c6930ab212023f6c8291c8d1f062e7862e89033a84240802e824303c4090919488a7322c62a845318f51be67cc83810dbb1b241974677994a332c2848cae8a0b09b4282415d9f8605747ad46458486094a315d2b723ba031478a45838c56160c2c28ffc8c573ef42c08fc88b6b31b4594458b8ba647c494d455ba59a1712282c4ff0c164b342af905e89ff171428a80910509136602b89c889af031c86f44d19f363c0c13e8fb2898b00ac00d81288957204c18e44838486093a23fc1e11ee508d606782a3058a1d2c8849137046906b60d68c6288fb448c2a14287850e330a23dc6f90d1911e601a80331de510ee06681d888571b0459943958bc21fb21abc35707290f6e8898b16872b34646ac85091a710d5e6878d0b1a710d06074846e85bf0c5418b805520950b5e33b8395095a0c5418b848316f50946118864483970b7c18e41ad896a13b463b8c6f0cf6050c25841a3896a13e427f8c651891067e4758c7482cf059c726417f922628920b4c54f0bd6407c24c858a821f043c27e8a26821f288c2788af8808b47840cf9046803f007c5374041841218d200fc2e304a23dcc02281cb0082007c35e810f126205a442b842a82d32a4416b410f8a2e12ac28b847f0a8639848cc404184a201140e58f730cce043408789310d06200481380411522045c0b48f83213905a60b48c9d1ef6325200fc251003e3dcc35e8a5e803f09440bf8f7313261af42eb865f0cce24c40868683101a1c2440090270e0246f425e862b070a007a0bfc9311ee6072c020c151021a1c5408b83db0081043e55d851702fe12aa022c1cb008a3dcc08784c504a1043e0d6810f008a199c498810d0d06200c16b87c909f6068a16bc667021a1a0c40187670e2a153466e90330412102416b84fd15ee38845ea42d79452388452c41ad835a09420d1c4b503462a3a0d6c04505ae072a0d1d295156d043e4a28045822e094408681cb008a043c8968322821f199c34188030eaa102c27e91e3192212e46464045822e0944498810d213a082402290eb123901160e5810d008a045c333868310061d540a883db06ae478c48b40459262072c23d8117008304340a885290e2a199c34188030eaa420c84e804110021d741728327101a1c243ed87670a9a2f8c5da80451166082c26b8bed09fa043c27881ad068211e40d18b690c060dbc39e879722e2447421d85b488f728dc498810d0396054455e8e67008b199c4f98be3008a1a0c40187db176a1534400875d0ece1d54172908304162fb426b832708fa11e423d87c0898b089c215912d21ce005401383d285af0d942eb88a90dba087c1698d7d024a0a7c16b90f4885723c411386551f9d072e2ad842b03962e644d7442b8396218c0e5855b021a19f426189a916ee141426c851708fe2e7c2158b97103e200481388030fb617ac734901f205a0fdc2688abb1df9072e0e58495918612520e5c55b021a24c40e583230cce0434341880d0e12258c12892211191072e3338683101a1c2426184c5154a072c4648cec92df0afc3ac496d92da12d44b749b181f644321edc6670d06200c3aa9083213a0104400875d05ca0c9c3ed854d176a337410583db09f61fe408784fd0762004436683c487b7010434188030fb615345da8cdd04161fe407a83b107b61f2a4c9c695234d25de2f0922885af175c16b8deb052d25ae1d68e008f531ea40944945827a24c448ec66f1362258a3bbcb9d168a27aa035c06b1ad11916302900c8c7b1ddc3f144d7a042200433382e509111356325839488fb40f41a0c045176a153433382e52106082c5f68327076203d4322863d0e7e11f426a84d722ba16d41a082ad22e1045608a89451459245627d84f9151d230e27c84fb12d517b61a3862e883f177c46e841f0c310f762a785ed07ba162a3ddc0c50f7506be17881ae917f032c6da48ab81ae4412452c0c5206d144e21985128acf03542b3455d81aa157244ec0e9117d22661a48dea910f0ca4861483f8cd64b52416c02b16e1202e1778b7c900f022c06047d5817a22723ddc03f110d1dce0df87ba8ec7199c96f470582c61c1233fc1b91185144e0dc8512832b4aa40ca461d8ba64a722ffc67f1881) (ReplayFast.packedGroup 6 0x13f44844207847a434c1c392c9040d11ae2428bf307ee24c438a810b12c60b8c337899111c239a4833848d0fb60db43f78470839719f44f7872f138a2c243ac81cb0bfd0a7614e840b88120824235434589e60d143f0840b204622c415f88b709fa208464a429d853a1944345429d85ea019408585c9053a0c643458209169618da345c2f500ca0a7446286a30d162cdc0c985011836043c4a187010d731fcc337468b80ca302c17a810b0b920a7418c92b51ee50c6633e89ef060e271458487590bfe3a5c2f183188ca30bd4176c2090b710a7614e820905da0bd42dcca5b18361c041b6891c853b01945b282f51816231409186a9053a0c5c11e8253049e01e417042ed80ca2d9432882170d160c4c09182ed011a023c04880bd10da16e440884fe85db2d94176890a8d17085c5b290970d521a2c14e886d042e12144a288408d17273c32383168ca3019417a8b6505de197c60588c502461aa414e886d090e19245f9840d081e00bc11e8946890f121c11e8dde8c5f246c25a89248b930194085900a8b1f198c4f9447188e229545f58be70adf178c30d447188e22b9a282c2f5070e301226ac653235d12ae5d585a31751120e238848194b213f45ea447189f613e452b446b8e2a4184337440188824b5a1e1c5fb070b1564792436b81ee1dca1b2d2cf1a2907a632f81e91ee50c66238861a861f40b4186c66f0bc62642179d0d10d062004813866f132224c470e8a6e83032fcc2ed40718eb230d2032c32300e201948968f72824b30f41f7407180ca0c8c03886a905ea04947b940ff9baa092c07f415594f60f0c5414125833e098a07fc4670c5d0196191806500fe0bd4038835d06ca3dcc07f871f062605e40c0899481ff1a8c933406585ea01c41ae83851ee6172c032891f00ca01c407f836506ba1aa41c18125042e08941bc8504824b0e0c03280ff024a1722032c2f500e21a8c19180ff1ee60bcc1b2835d00ca172c200899480cb3dcc17a80710d460c8c07f82f30b960d74354865f101e0e0c0328313042e0894186848102a90bce03e81a905e501961c1855900e21aa44078f7301fe0bd41ae83650d3a1a8c32f830f0632195c325874116020ed464d825304ae26ac0328546861f0e0c092c057098a0f5a07fc07101fe1a8c82440ff81fe049430282f500e20d742b7412585ea01c41ae86a9207603fc092820906d62472092c0ff0b9203fc17a832300e20d94092807f00fa4b8c24142f383ca151a092c07101fe3dcc19186a906ca0d741798123024a1414012825a85e74b8c32240ff85ea1ae47b9832300e21aa417a835d070a0d9432f80ff05be01dc03f807d05c20bcc10b830d10260dac7f68b09138a3cf47f38fdb09220afc3ac8d0285e701c41b283230d5240ec7b982df1b720bd403e82e100fe01dc40780ff06ba0c64179887309aa12ac1b58385061e466c584430f86d60e1480a846b0df50b7e1f8832282ab0dac0a6838502aa0b7a07fc5590d520d941ae869d05ea197c18783130d1601dc03f807d02520b8432880ff0b1e093a345c80f04b517262e483188ca30b842e2859d049d0a762b0829c8c13396c1e845c980e20d941ae86a90caa0bcc18b4401803e02f420045bf8ab242f22dbc5270a7d162e2c5837706e22eea2c5cb6306da2dd214ec285053a023c27f456f803e0e14405448385c2120a283ca110bc6286a235c9430b4a141a200c609011e0e144aa888d11a6257c4ae89811b11052e0a58ea719ed0fae01b897c863b26d41f742d38176182a14ec6050b7e16dc47842318abe460a10fc46b0eea01e40be414b9a0a3a6c6804071829601c47b9832300fe34dc4ca41cb857e22da038c1cb1afa195492c81cb043e01c42b78f7280e3072c10f807105a6175c7ba40718396087c13b82f5070a052c0a88301064601fc118801f130201c403f83eb1af908c67b982f504621d9438a423185ea052c0e58d7d043e0c8c36d836b00fe0e142bf90a525464a642c58f0f1dce3e947f48feb007a47b2038c2310c0a3ebc778803700e21b8c34582111bce07cc7e584011fad072e7b985cb053a3dcc17a865f03961bea18ac5fb00cd0a760a582f50db6197c2e48d43044e0c7418a81230cae1944325865505e60a7435c45c98e2a3dcc17a85c90ecb2644498836b12c629bc33785e3123a2bfc104856f0df519a693d8d028b930bd41c285c90df62644498896314de1694334471f85c2429236dc2251bc90bb6015802705d912ae01582ed881e12145f9429d8cea174443c8b0082970bd40a58409044a24b20a5c3231ee6172c17a814b1afa087c45484a30956013c36d86fb003e174c14e829f09aa096415a82ed138a26a43b2830685db268c431899112c6230c4988eb905da26e236dc3231ee6172c0a5821f115212ac03b8d7d05ea0e1426a922506d626ba0e5c1e9003d052e17a86b91ee6052c32f81e882970bd41c281cb044e052c4d182df92f61b6c3f485a51fe10b5e4c38989130a1f944c6414b83960bd41c282d706d6089c0a582f5135e092c37d8fed1fb62c244b789c482971e640a542d78396089c10482f505be0b5c38f891c86b30d646b049af93fe3fb238fcadd1302418438f41cb9ee60c8c0e584ab002a01dc12d49aba08a095a4c9c59f142d0b7e16f879909aa052a275c9ab1a7e13ac6a9492d85e246644d8812886d7)) (q (ReplayFast.packedGroup 6 0x9ae0f0814302ed06561ad8381128209ac0ca42ff85fe245c25a89d8862b0d8c14f90bb07510c4e65590cc85eb288495742ed9d323ae4567429583d6176a089c113233a0a5216fc04d07d20f4a14acf73052a264214ec12b0eee3bca14ace5b022607a44b182e30bc2207c61788090a021b64766428580ca045a118c447089a327a113cded0eb50896152838f0e99014e30e80531af1087e11284c3043d089640c8a151b9e286210fc8191a02373c682421793d20e944f742078d7a42ca0fac8ef1002409c2ed82e31a3619ba0f5c6c1216507a672d810c83bf173c18a41cf84da47ba0e5c693052906be2ea82628347065c1de4193a382395c2a3418183022a8423b8aa2830311d42398ab282d7220c08641098a0e285a032c0650832042209ec23d062d048e091807d0fc5049625b8cf28247371c3f141098df604246758064821304241138125081204f44b386a9024614b432382ef05ea176c1de838715d60cca094c6630cdd048e0848227024a102460589670d3a0bbc32f8129024627ec02b88cb1956192443c81808253042411381251816015c177840905ea04a407c8cb321c104f61c18108824b042411382f50227396c00f410982d6042409e80650cf20904908410980ca05ac084812505de0d742048217233234dc1b28f730226063623381c882271af429f85190c1a19c4314410980ca044c0928109041205ac17a85051ee6319431e810b1ee606340b3c1a302cd063617187150b1e19ba089cccd024a042410480650cfa044c0c68c6d02160b8c4f98714831b044c0b582f5024a0632089c2f500ca042c092810904123dcc666816b225a17240e791a502262c3c34687c70cde068c81385eb1d3a2f420c6c63d1ee504260928065118a1a8c354816b05ea04247b9854b00ce118489688fc82130c8c03288c50d461aa4092816b1ee6019c23090b50a32112c08441798dba0d4a092c065032605e40ef8125021619f43988065032605e40ef818d233204940b585cf021619f40d782170b9e092c0e585f106f222f42af844f0c3e0fca0efc225042e1a4c17782f50cbe19ec48983350662157c0a29165108106360b58193042e08940c68179024a16b4032810b0c1e19f40f481eb18da077c12a41eb842e173c2d6860f04c60fc426081df9b7209b40ef41e98e62072e12583f082f3064c1228065024a089410b816b0b9e1a4c08582ef0cfa197c0bc8d3703961eb448941cb8e6206be131835082f305ac0c98217044a063412382de824b019409282f5180a07ac8b2802b035e0e1a092c193024a0c4c0f4816a824b064c112821702d60bd48cc81cb02f20634092832283bf3f3478f8fd91fca03240fa827b0f4d049603f812504a906361bc83d7117a08c20bcd1990326085c0b581cb04da17f403290970d46029c08582f5048a091c3e0820702fa087c0bc81df12460e1c31188f511ee12d40c642078326091403290970d4605ac3e091990396177417a810b225a0a141038861068d0a160d683468397019484b86a3032608940b585cf03960a1427f85c50c8e309a142c16b00ca064c8cc90970d46173c6ee862683970914313419380ca064c0e588c50d460bbc2048c0b02d60bd497184c504da0a7417685cf070e344c0a28129002a0a12176c5cf0a2a429c5fd429d870e344c575919f1ee5081e666867d0d0220048138a5d1962306c1b686b48327072c03288c50812302c0b585cf05ea4b8c262826d0be20a7400b804904a6081c17685c5070e064a103c6a3040e0c8a14ec0651816072c09480f900461024971826d118a1a8c0b585cf05ea0a7443485c4853b173c142cbb30ff9081e1f782490f81072e0328c0b0246072c0f5cb650d260bbc17a865f180a3c048b2823d050a22520e5c4090cbe0bd40b5806505de302c4628b650246072c35185cf03d600b411e8561040e429c14e844e840f173c18c844f040e17f429343199b02081a0f5c4090cbe0bd40b5806505de302c4628b6502461a8c0f542ed987a095a0f5c5cf04da13fc0e581ea853b30f412742078a7e3dca0f5c5fd0f26042c0f58c3d116507ae2db8f72839706b414284870c924974207840d005e08f41c3832f1c9619c412641ad89aa1f9a0c9c149235105ae032816b05ea04f434982410cf2197c2ac918f05de0cc48b28193226a21020c9c2ef1a6905ae2e4806502160bd432f829d02d606b433d81930d2e10248cc82250f51064e17a8065021617240b581ad0326082431b8c650b71064e17a8065021617240b581ad0cf60a74177865f1816231497184c50d461a742b18659126a2cdc0c984a51a7506b618c8f63039505ae205806516ca0bd432f816b180a3c040a19165047a193a0b5c2f502d60bb417a806502160a740b58b37118a1a8c4a181ad08a214fc280896318361ae408741ad999a258c52d8c1b05c60db41ca416b80ca2d942e482f50a0a05ac10481ad0046009c0489165097e18bc5f98bc5045e091c8b981cf0dde23e20d6c29d02d6085c10480650a0a333417a8b650b9212140d6834517e60fdc45e884b161e044c0e7810b08f6068c75341ad84120bd40858123028223440bc81eb039e2c3c0898247065e0da489281ac82d70194282829d16ca0bd42e482ef1816231409186a3040e11ac046809122ca12fc42f91af10c218bc27392e10a0205ac2a3845120e6) (q (ReplayFast.packedGroup 6 0x1ff422f8dd2826303d4907811681eb04c408989cb01e9080603f8c7905ea212a07ac11301ea28bc142871502ff3aec094c9d102fd03d6089820102521c5403281170c6a082c1078a6f05c6199c172854d0d0638642ed8cdd1006202440084cf0fb61fe436c875d176a03d41d883270c061e5c91485e112c504a6089871504020a1475d8065025229bc33386831c32200c40489610ece1b641b182cf117638fc12c8483067e258a100c131132104a6161825b00ca044c100811702521a0c40188090fb61b642ed84cf0cde0b8c46d88dd0e2a18d4107856b091a32b2100c2c304b6080451782cf0d26174c71f90d10d0619bc5378963125e1a649468306858704c45db825b040228bc03287770d0a38645a684c31339096e1008a2f00ca04c4868868110061d54161825b02261c544c8856b12c6230c6df842513ad0b0e089871502620194868868110061d544c88963022e19bc5378dbf0ad6449c3b184251519096e4ba899b210626b2100c06504020784191807f149a288409792af002a096a156c9830e5e3aec09942178d820b6c10b41318bb61b0416d8131042f215c086818d831a1f02098c695042e175c2518a2f125e18ec7698c590962145c8cb8130842f0b6c10089f70716225a100c0650226258c38a86610402085a14fc69316010a7603287b4852f42b48c34279837e2c7a117c2b30bf1087e06a8ee284370374403421792c20c6c70c8116840f01fc36f42019c0e045a0fbcaab155a2aa413488ba83eb17842d841a39d762bf20cfc44106d5067627e8a40833713e45854179a3ca0f7a0b4c46300f642e2089c1131e56014a0b3c87912e501ae065916280a705e40f48ccd0d06202440086fd204e014c0358e5b13660b8c337816912c501ae0298179096a2452029c19d02f233340f4806b03361a0c400902710121b6437e88030fb61d540b3827700ca014c4d98931022e0b8c4c8866f12c60c5420f8d7b0af224dc2c683dd058623ec1ba81f71c61014e0358179199a07a40cd86831002409c0b3867500a6258c49889910cde3a5c240419d82f233340f4806b0336059c13b8065033a24544b184730d06202437e84fb09f224c408b82e3132219bc18a82ed10a615e470a893707ba0b0c1ba82e91c6106760bc81e900d6066c0b3867500a633343418801204e24c44b189910cde13e427d8e9714ad066e0b38e5b0435064e4c7897082cf01ac03281e91cb6059c0c9812b12620b8c4c8866f0bbe0c8415f860512c23d5a0c9cf7302f2059c035867d032631b40cf81ae832717540bc81671cb601ac032811303d21974171866f0bb61a1c1038803101220041b389630fb61bf481382f70bd6163473486af216208bc1fb850106d207d427386491a5905e60898f7318ca176a0b3cf730646396c0f4912d0c0a0b8c4c889630bc2404a035c06b1ee5051633d8178821f04bc0be406b82263cac08981450702396c087806b233a1b0403281e90aca19f40b38399072e064c16790d30336085c632882b1619066e359860500e231940cd8200832705140b38113021e0e6403f817b0656094a0b3ce5b021e01ac0898145233a0e041b481e902ce064c2ec8363052e0a7c12c808f04ea208c00c90f503c615042808815043d064e03281131cb6043c0a28167070207a486986b30325059e36081e1095e059c35489a70a862c3422d808d0a4e0ef42bb4145833a0b3c03281131cb6043c0ce814503d2249c0d190d3032508060958777053a3cdc7938f311eae09f401e82ad0efa39cc51e4193825637e40c9419d8d8248340328113112e04ac360810f1cb60e340f482570d66093c1d08cd904020d6c2bb857b04f246a41f4896115d63bcc79d8f371e9e3c9c7988f4d019606720f5c2db035d01ae03582b51cb607a48ce831483470bdc4a0826f040200a43b041458d8207844d3814507d20bd4526419392c23d1a035c6c1032617641b1829f030601aa0c9c10f1cb601940f481a31cb6044c0f5838121a6043c36081e103262c3477f888109f221f20f5c89703d2019472d810f0347093c35982010345059e0f08efa821f043c089867d03d6059c5d641eb9ee607ac7b9919d0226043c19981678cfa31b4632816686671b040f085470a86111423680e5158648bc126431585c626448a78962852b0bdc1ad8381128208040bc41eba082269c0758a06821f07ac16781eb1cb60194087831521a6249c0f481a382563f647d88f1f1ea609f44b0410f9ee607ac08786c103c205141cb81e90cba3b54310414587461aa42bd410f9ee6396c0d181e120de0c540cb81eb0732434c493811303d205146fc810e828b051496c814925c1068e83783151cb60a5435481a2852b07ac360865d052a1a6c31041a38346176a18ace5b02260bdc1c0894104de08040148cab0aae14b43508a0508fe1d820f5c113248a07aa139c38104e907ae7b986c11cb6044c03281eb0d5217542ec84af02560cd41d490d3238218141a241458cf62db40a284b083d715ec36081eb0bb20c520f5c06513c232ac72d811303d2231c0f586a9066a09cc13c84af06650cd61c08cd883d707ac2ed433392c23d4a0f5d19d1cb6231c03289e11956044c32e81eb0c0a0d6c1398333009a0cd41a2ceff12c23d541868962866b078418c4333a0de32ac1e98879076e2fca18cc24d245e05ca0d1c1a30aed) (ReplayFast.packedGroup 6 0xdf48008de9201a2f0c7e943218cf20904629812306423f4c755826c864309047e18ee9071a0c7c2e6913721e21d2c37083211f1e274c55c43219d52079c06d8fdf24723c5a18ec40d09c50c6e3bb897f0bc625d210dc67b043509ce2ec86c106c60b3c6b28e79174e10ac3c78b790aea09ca18ac4490a890c3e4ab80c085eb030422f87ed1d3d09762a9825d0ce90bce6d086fa842f197410b42eb9f320e041ad86c909b10b0e1a3825a852b175435f82db0bd909a64418e5b104a0f344b242178cf237bc120855121360fec5d041958cba1a4c4418e5b0aa617441e783cd043215540ca83170cf209048c7419589820654290821684cb3cac13242678aa6156a132c2db0b4e1afc91583d9088e1b94306405180a2397a10bca3f0256085a12eccab062d096e2e787fd0c4908fe2d382db0d822d1c10742218dfe19ec14a421b85f646aa10bc8c91ea1085616d86bf170234320e6cb1313160734515402d8c160814209802d0abe0c5a107c5cf01821ff47b88204841b1a8435483a883ef0be40fb420b8d921f3a103c6530cae2e8203ac06500e908065b0859f16bd05fe03f80650cf205fc432827505b60b640cd823f1d9e486418e419b8ab2066a0fbc21504cd07d65198a350a12426475785dd1d9e28ea0efc241202d068e02a822c833719e40c5c2410c0216520bfc6790482309c89a822104e905565dc82c482a70304457851b11ce3af432b889482630e04732412380520be411e9188808b159402240b384d232a2022c0650089019e3af8dd31c0617f41c8404580220824091811700ce01042d287dd18860d840088209024602cc08b8067008216843ee90390ea6310c172801f0262054c27b8c1f19760f0c1b880451941054e54984b907862a3a098c011041240e43aa8779184232d454b908906e2054a059c067022e048c00882090cfa02cc08685a50b4204c465f8cb7171a2a6c191866705ca477c62189dd097205546514131821a0b0c0bf90d1196a2a5c62882e523be081c4ed40678246004405985a50336062c2d0810d00ce04c4663419b8166085c4e5417f85862e22091cf730022082409181170c6a16948308991071a007c00881310cdd055603f838507e6111c23780e9040104c635e82f50bf6165a091c4fd024604c42d285a114ee043456a82c315b104c6098804180820042098c4f91461048e33080110412048c08690330a9a13e45554123816600441049061139635b433781df1ee502ce00882090c6a045a022d0270eba20fa008c13100ca3dcc4b1819b02fe048c08580f50226198440f880310021f6c813811712620b8c2ed8ebb0c6a04a4267820f0416011419d801109f623ec05989910bc244f48878d7b098e45740e2843922d902ce74884bc8023198466e819d103e202436c88030fb620044298a8d09120f040aa82eb0022128c05989771321011640f880d0e12200c3b387550cc2011452b84931519066e0bf8123021603d408b89311d7604a42e9819b0346258a0cdc2f70335068e40f880d0e12200c3b387550346011627d804517a9068e40f8801204e198452b8a8d05ce3b1c106848b0d11066e6bc861d17fe38fc10d801703322f3428c840d08c905fe032817f09f213f4091810b0226045c4b18f731d76207c094880310121f243ed86d903360b8c2a6890103ea055425189908337207c40486d906be16b43268e3f132207dc15a909482ff045c0bf812301ea042c4988ebb09fa13e4171896314b2216442e86611d920db44d0825d102a40b436b81b90bc210020bfc1170246042c0cd8635041605fc13b85ad09fa13e40d1420d9d920db42a441a392c6296442c885d0cc23b241b689a10dae0a841308815205a034c3658441037246120bfc17f0245066e07a893082a72ce465d41239ee6048c0cd81530b4a062e54d84fb1931054e07a819b050a054c2bf899114de24c4333868310022034813875d0e12062c0cec8ff09f621520cdc1131396054c03280f509fa13e42bf899114de24c408b885d0cce1a0c400880d204e1d74384818b92c642741728aff181e45541b8873320e2179c0e1852f1231054e03289630a5203d4089867d02a632f4179415381ea044c2778661103e200440684fd09f21d74384818b0cca29cc527863506e2246470c8c0f22aa083c06981528317207c40486d90ad610948478990824703d400f81230b42062c0338cc703be315a033c5a1003e173c0cd806518422cf45c48c510946019c83f85dd041a421a0c5c0f5003e062c0cdc1df0645062e42b80f5003e173c3b885a1136d048e07a801f03161934091819b00ca068c5a0419b80ca099408b4123824603d400f864d00ca067475d819a824703d400f864d00ca096c896812284b7096c70389208317062c4b142f58b9e21220c5c0f5003e173c35e818b0b1640b42ee92a5103e203438488030ece1d5403281171c0e2bb4511804515c9062e07a801f0b9e13f40c5902d0bba019c19142ed821612aa161c5cf14fd03d607a8f7284eb090489f426b83062de41f6417f821605fa07ac0f50263044c38a40f5826203d4085920f0d8205fc1678ba706d24914187896282ff05fc08b42659c0e04a203ac1e104d639244e18075025d096e27e8a2c8263044c38a80f504b6042c0bf813084b70b6c36085d70ebe09941b18ba708561e3c1c0883d04ea))))) (q (q (q (ReplayFast.packedGroup 6 0x1fd2082c42720861ec2064c0c9097503fe217841d0e7502fe01a884e815b0d2c6d240958e1643a424f843d134a38b2040c03900da240c0668f8a80fb31fc0298eed20263d1c7c9815f021101de76e8127108e2f02029c4470c15006600c80890df2025405f86c103d6085c1398081021602b403b807d00a6092c0959103024625fc3bb831b12c222841458b14815b3f1c18f825504a63bb46ee8fd50b9a43c437080ac817f0a5435d83510216130410b82511cfe0652056d24121ba3c6a04ac0890032197402f86f90d76025408580ad017e3cac6668c6d1f861a0409588010246409c4ba897f0eee3ae475f83690a020cbc7fc86c90b0e3ddc27281a7030207d48ea8a5a817f1b042ea919d05b603fc12a40ad812a042c35d80bf2015025635d8c6d025628fc7a1408980321aec1208089048e014c37d4089825600640ba808102163d1c35d810b06a21b04120896100a609141758dd9014e2282040c6bb0df500660958125003202240408105104601f406080950732092c16786f90d76207407a82b500fa0304216882300d20c7c51f8dc11e6638f47a08f471de6017c0f880cb015a15fc33c819b247e35fc79f8f35105208dc3a48b230a1a3d12056cf430a8217fc4148582812b10b41b486f90a521aec04a810b024625fc81685dd1a963b3c0744095871a28fc7998f391e820a8c06b809504ee0b143a886cf18023d1a04acf391e82035c799838d063e36e4779824f026637640f78f35012a02b41ff4125820a020437c80890d82006435d838d174e049416d81cd065e1b2409b826d00520522092c0770d822e9c1978149005208b4127410580320224040812502e224ac1cb839905b20b6c16782b510460da437c86bb020a042c7a3893f12fe1ddc4b080e9221e42140cd8b3e820b10b451f8dc11e663b7c7a08f2900be081c8eb89c121e60412103cdc10d920cb40a487991e4648fc797808503663cd401b82a9256d05c60408254824b1b0435d838d065e2e9c364812505b605c409b81cd947e24fc4bf877712c2421408b4137863e3ccc79e8f23026e3cd20b8c6c1174e1be4136802905f21d82092c6c1174e09f2040c089003204ac11e85290d760e34092807d0492091c41180c1085a02041c0813301ea28fa099cf391e823d1c06b861718021e8c3a782cd158a09dc1368f34824b090411e86bb01020da41c09277104639c4082810b024603a425183f524322442091cf43060e27bc7638132820b28fc50889ed137e28344cf89fd08e60b9c31c904681d324fc4bf8777063615b2040c6c1174e020408582ad201502063608ba704821aec51f8f430bfe03a416d8245186a3d1c797859f0102049469140e99e861b0435d8cd91e72208c28582631e8208c461a86151e91027e7f18fab0f223f52044c6bb098214dc8054081955e262a02fc649040d014618f8ff11faa3d1c61d8f788033006404486c100a211f42a34019803202243608051129e1b044608679024609041d4824d045a39ac00b8055029237ec6fa883512d1014600c824104760e0404486bb071a078c1cc805119c23df40b88081002e065c636822680a308ec04481e301820e6400c8679024609042bf86bb071a0934028827700be405c1888e7118da3ba47ef82351f85017e1c086c10d9218b40a481051efe31b47bb8f4301d2356c157405187020144116801700aa065c6368ded01d1006611d838101121b0435d831f0642230402f8ce1039a0b6c16c824b18fe02047c98f1b0032005c024826d02923d1c6fc809f1ec1073602f81cd0d8223041c0820d07520b5c91682f485af338463f915b1f8e093c7f182d301ca0d0c80990071faa22842c4861507b61b4202fc1cd07020c7c12a82db125631fc2168fc704a63bb47c9805f1bba03347ea80870b9a0aa489b9139036a06cc7b086c91ef1073636088c107020e3493b859d05ae33841248247041a07345d982f4839b31fc78d8f931faa07347f18f611f560a8402e81b5082d0b5e1c086c11182167493b823d06d214a4193820d05ae41f417a4327871a0b6c1228c7f1f263bb47b084a11f56033401b81b50f290b5e63f82570942082473588a105ad0c86044823b03c6030435d83990b6a117c11886288477271c04486bb04760b6c2da423b968e336411d427d865e09340a48029002e08b211dc0c1046216d422f86b684733ef421e8fc4842b3de409b8fd4839b10b43058ffb087e404a0aacc7f1fe23f8c8ad8257201e401c77682a5019e167402881c50866016c7ea88a1010e4302074cfc307020e3418f83991fbe0a8c11c91370e9603a46708f7d0eb503a67e18fdf05463ba412680cf058a09dc6ec8e6b1f41022635d80bf071a0c7c0748ce11e2e02241c092571f1e031c10a857f0cf209040918fc3039a09dc1678fdf054605520e6c38d063e09b47e9823b226e1d2c91c8fdf04963e9c805827d0216073210ac0bf24ae2ca435f82db17ee380c1068215041e03945a84089817e338478b89c71652183c16d8fdf016a0324827808900ba3d7a074c6bb017e0e34774805b06422ca430782db1fbe033c044836901d204ac3d58f43022a2732074c0bf1dd241940f3883701d23c5c8018033180e04ac3748f430e9e28fc4bf8d8f0597042c81640899fbe0e3418f8fed016a0a948328525059640243a3874f1ff207143b58089087a) (ReplayFast.packedGroup 6 0x3f0406185c1020a389c7cd81fb1986164413b834d02f60272082c4271d1e0ed47dd40a781d23f0421980c3014a1e7c2148454814b00cc8848172804f01840748fc10866030c7e480a71f6a039c0718f891dca02947df83b3084211543d2879f0f3a078c8ff8026814b3f240538fb501c63b940738f8900c203a47e081df020a1ce43cf879b2212078c3dc82d50be6144c0a892c502be125c0524105814e3ed40738f890372038c77280e91f8210cc06180bb0bca17a40828fbb03c61ef428884cf0de9078e89791091c224acc16a84971eb605440af80a483bf3b940198f89010603a47e0867f0dc205ca053c08300c203a47e08433018602ec71c8e3b054e1854455821f0f3e1e743cd8f8922122c8438b8fa30f0a03840d681c31f723db477281431eb600cc16a8fbf0202029c0a88427028e1b247dd832d24a2417445e41c981ba036412a41ad9dca30fc7cd418ba21249020bdc1a11ed905ce95e8fc2828b03a47e080c308aa108478180dd028a3ed20aac0e9028a3f020a9c49b1f8505166008fc682873b9401980e91f8210cc93a41279e6604567df80f5834203b692f8f6c81d303940758254819b05947e140a7813609ec6f08fb2814b018c799409f9f123b94962815f05623cca047cdcb1b921aaa044c20903d101f615f87d880f325643574075822a4a1a033c847066d014e1008b5a80a3198c87e8282805b021c40b40278bde101a012ce7f0ba2154c94f806500de1a4c01282691cb6155400c829504320bec0a081df062d009601285d1062500961328f2b0ba2154c0378316803b0b6428e8b3700370194037869300a20da400e88570032368400d82db05b2438c495851b005a04ac01280270112208c2a0402590ae0194349801d0032006c16c802d05b601bc2e882f304ce377407a401b80ca1a4c00e8857003201bc012801b0aa617441348f2b04e6156c6ec825c80370094032801d0d26215c00c812b1b4201441b486c1003607dc1b185d3118210ac01680271b82022429e815304d639ba016c67b00a5006e0328693003a215c00c867b003600b4029c559031500b6360805106d2007442b80650d260064012801b01823684095802712ae0222013c0e9147d006e0128065003a1a4c42b801902561b04037842b03c6151c05d867b1b42019441180e500360044126824100f9006e35386a90d260a2c00d87bf24a20a7200dc0170036065c8cf802d214e16fa012c857004a0d8c033842b0391009642b806f0d82083c2338928803b01441b486c100ca01bc6cf8a2f03c2014c0128015253e08b403a82db072e009c61b801112be1fdc4ae894d003a254a013d29f017a02dc048808b004e0054305827507aa11b40088951121901d694f8025002a08b405e8091011e08341028811035a004446987f710ea24e44f1889a80a7078451786c100de01d4029820d040a027c2a2882900f203b405387930631027e1028447018201e423382d30b7e095a03ac1e10d82151c03a8051065a0ca4195885b088646fc911407580a607843608a2f00ea2b0c46a40758a8a1124060807901da1e4c0b9405380a20e5c41c40518d8201bc5a38ba700a2014c44981e1112e1aa442b892b00ea081446a831480eb22d4226854480a701943498019004605248d48d6f10d90146360807500a601445a388df11aa14fa044cc7f1e8d01d60a181e120da05ea029c065004a1b045d3929f002a08b40118da104be049c79780110fed014603a8abb0cf636843608ba7168e0194037838d063e08fc09580530cae190c32a82f91b4a0a7c2e88cd904da134c187860100a231fc7e382151fe1014e032812b0d822e9c11f8abb0cf636845a3806f0b5a0e346898331218a09042ce80c10fea146c0288cd9016a081418780532382055463f84dd1baa027a028c2411b420194124899518fe3d1c77082af00a101be34982f706b60e04953806500de3dcc44980190cf62aec5aa406f98a6169c4a0928f1f320e0435d833b071a47c40a286c10a46085c044839d014a03340378e5b1f5a3eac7d286ad06b1033604482f7254e3e641c0820680df01941248e5b00222b6c1058f951dde404c01b80cd00de1ba4363822319c616aa111c5030b3e2c62105c4410d5a3e347f88ee7037200dc066806f0dd21b1c10591dd1296256c2cf8906841717a42f985a8814b0c7c7f790111f523e440db82b306f61db4884913704663f141248eeb006e454a044c2171f320bdc95381450d82148c2d38065251e0e0435d8693016a228c105832f1a2602240ee8923081a029407a88c91f5240147f08f1904fe2bea10bcf9905ee4a9c0a286c100ca0e043498217016a082c1978d1301120774491840d166d082e0a286c10d3e25042e182f71f323acc49a84e1081a082c0ee8922842f0bdc9538f9907020914103c32f1d661034495414592820d6c2d391f10b763e641c085ad07460e8445182d911be0e0419d831f127a3a547468e851cee3a4430882b308820dfc35685f682630e041ad82f7028a04c20fac10d205907c60e6909c83d7088c08941cd8412044a0d3c10d221d066e0b88f72832b11e40364181829221dc0a3417182e202442ea86bd07b21894225867082e317540b881759e9642ac84541719106154c09b85d511e504de2308f728267232402284ea824b117412d412383f6019411641099bb2)) (q (ReplayFast.packedGroup 6 0x3b9406c8f03000e000c0178f8902e603a47e087d70e561b3c0bc80fd076a3ef47df84210acd05e60748fc1028a00bc7c48007000605cc3eb8725164214e402a8ee501b23c0c0718fb501862ba404c81ad08420ed47df4173836e06d47dc814f910e3d6a07ec0d91e06001c3258657016e38e471d803d00763e6c79980fd238905160178f890006001c32a864b1c7238ec0a8815b00423d6a02ac02f1f1203a47e08069030201547ad81b51f8614e406486e70dd61a4436783fd028a3efc07a81731e0503d60d580f4828b03a47e0842f02890156034802f0006001c081814902fa001c0018103029e0bbc957402f8006001c32a864b1c7238ec0708ee502f601547dd80b7017620ec7da88371e06038477280070c96195c0748fc11c7238ec16a86e11c3e05e42108fbf076a4b048808f6d0b5a06b439b81a51e6603f402b802f121e080c7cd8d971f6506b600380b704ee09fc13d8f9b1f6607f402c82fd04d905e616a86e3164200cc00380c3016e233c713809904ee09ec08a8f9b1f663db40fe805904da069417e82f1177a3cca02ac0b7017620ec7da88371e06038477280070c96195c0748fc1018638e471d842702f23db40d6888f119e069413b827f1e663e6c07e8055121e0a741d585651c0906b607081819dca000c00386550c9638e471d817b82a200840ae4179817620dc78180e91f82109c05b883b1f6a03847728007022a05e44674169899e05a20bccfc30302057208ac0070caa192c32b8e3904ee09ec08a41699c8a3efa001c16900063ef20b6cfc302b63d6a001c0031f760364781803f01d23f042138497248e1e248ff8b2102f505a624b80031f7603a47e08ee51f7a00e44b5400381d23f04001816588623ef208ac2971f6503268d18ee480073f0c08a800701923b94001816502ba058c7c4832907f23cca064c0070c96195c25680e11f120364781804d092e001c325865701d23f0405b8329020645847de816d1e6606ac01d8b6b1f7e0ed417e838a800704540038ee502d2000c7ad8329020629b402b8065025d000e0b48f8900061c4437391a2800705a47c481b5092e001c0748fc101864a8439a8139063e000c7b68dab071a03220b4c497000e02ec41b8f0305aa1b8438581691eb604e44cb8f6c82d3001c1948103028e07741c44115892e001c0748fc1017602dc7dc81151e0605a47c480e110763b947da82a51f8605e40de81c11eda3d6c7de818105aa1b8487487d123fa0eac9608fbe830305440b191971e660bdc53041799dca00cc04180c323b905a67dc81c703023b94071804d016a3f0c0c08ee501c63ed41c782a5036e04547818083092e001c0748fc1016e14e40b4815102c2056c7998f5b05623ef44238061075605e20b4c08309ae238c46b8169105d06060db81151e06020c24b800701d23f04061805b00663f0c29c816501924af437086e70e161c5c34882ab06de06ec6f18f6d1eb60d3c575411581d23f0406c80dd01b63b947da8f89071e06dc1d38fc2819314e40b292552579001e00380a783923c0a003cfc301d23f040538fbb000e2fd47de4007814e3eec09380b7017604547c4883b1f6a001c77280e91f820b5446786e10dd609dc13f827b0e1e1b3c7cd8fb30f02330c7e485ad0b8249f47df40a7824e02dc05d81151f1220ec7da80071dca03a47e080a705aa233c375827704fe09ec3678f9b1f661e046618fc90b8203242178fbe814f049c05b80bb014e04547c4883b000e3b947e180e91f8238e471d815102ba058c799806301f2129c2528787121e06b2093c0e908523f0208ac0071dca00cc7e180a701d23f0429c92bd02ca1b8c37386eb16421a4436781bb1eda049c7dd81150842060208ac0e91f82030c715809908aa3ccc2178114824f001c7728fc300664af437586cf0dc62c840748fc10a72029c21387df01fe38ac09340f581ea3cca003cfbd01b23c0c04180e11f12038c7da8fc3014e03a47e080c3016e38e40f78fbb009a001c2108fbf076a0eec865923d2582133c7b681a10366075c8fd818f1e6603bc07b81cb1eb6129c0b6814883af10c403085390e421c7405786cf03121c8c94482bb03ad001e0748fc1086203847c480d91e063f0c05385670f3e1e7489791ff164238ac799817b000e0f7c24b849d1eb605b4031417b81b23c0c0708f891c563ccc061809902f608060d084cf03ef4b3c7b641ef81c23e2406c8f0301d23f0421385670f3e44bc3c1920323e63d6c7258f3283c713dc22a41ad9f6a3e6c0d691771c4d077e7b681819c2e3efa0bdc0c31c560264704812682e7037412a40a781d23f047e280a702ab14c47e140c981d23f040618fc72482185c6d840a79f8a3ef40e48f03014e3e24070802702863efa013c0e11dca00cc01380e91f8210cc3d980e71f6a0384772808300c203a47e08433018602ec05b8e39084e04142de8fbb1f660ed437a82a1082a16b4064873d0d961cfc884918517ba0b540d681bf1eb6054402c8f6d02020602064c27b054201841308d9703de3e6c45e818b019206fc0e18f6d02023d6a053c08300c203a47e08433018606e4053821f2272029477280e31f6a185c7e340a7804e03a47e08433014e3b940718fb5054a0a847dc8fb302aa1e7c3ce912f23fe2c840b98fbf076610848fe8db3080a127c7b684cf1eb60d34862417381d2) (ReplayFast.packedGroup 6 0x3c0108f8902a2000471d8857007e0edc1dc902b1a2100fe02b893300cd003e0a880651f86003c7ad8157009d003e0018fbb04aa00040a8915b1f6a3f1c30b80211f1201940078f33007e05440f381af168900fe0108f8900063eec12a800102a23ef42188fb51f8e185c127804d1e06032c0f381e50a520e3460087a30e9e2b141668fb304ee048a00ac0cb25560262007c04d01f204b2001cf03084e00fc00780490006012c0488fbf075e0f140328023002a0544448812d02323cca025cee5084e00fc0108f8900ee4b2c3d986e3164213dc3ef4003801e3b9478186cd000501260078ee51f6a3c0c0c584270de21e5c3cf841b1c4e0b2413b827b1f363f247d981fb206a09bc7df85ad2319003e7818427007e015400a804b00923e6c7998fc70ad201ec7da8e271c6e1bc400783c680f7109c01f80211f1201dc03d8783079612447e1407b884e032c0108f8902a21e7c22a852924ad01560108f891f8e215c02a80771e06092c7cd842700f61e0c72183ad1f7901ee21380cb0de21e7c0f187de80ef10d42198fc911163f1202acfc700ca3c0c213803f019611440108f8902a200047da824f0c2e01547b6816508ae1e74590809b04ee09ec0f381e51f661b040918e7507b21ddc79940558c2e109c0658151000201546b984571f7e10cc035c8df1f8901563ce8b210fbe0694027c12b1e650086010816c807b109c318402f9f92321c7df402180423ccc0b08fc280430334772815101f201943a2400780ca04aa002c08304da164413b8fc9012e0acc8a040038dd64902000c0b7000e192c0108f8900023c0c06c8ee5000605440af809f1e660bbc02780768007000478180d91dca016c06e8fb500063f140108f89037203a47e08535000a10cc00380c3007a3ecc01782772346089437086e70dd63ee434886cf015a076439c8f6d05761e1201ec05b037210cc25d9109234500be0008f0301b23b9402d80dd1f6a000c7e280211f1206e40748fc10a6a10cc00386550c96195c0618e39040609b414b83491eda3ee4042838f246d00060018fc500423e240748fc10a6a10cc0618083024e11543ce879b0f422c84348802f0aba0264000803d006619fc7cd8ee504963ed415b809c805f00bc79980211f1200140d081f6805f03a47e080031f8a00847c485350866030c01d81ab00d63eec0179131013100be00280e91f8202ec21080548043000c7e28007017620dc0738f031f6a0084799802f0e3601ec13b827b022a3ecc7b681bf040609b40d280f30f6d01ee01786f1017620dc78180e11dca00140748fc1137a3f747dd80558dea3efa017c0211e6602ec41b8f0301c23b9488482d5004f058c7e14021800a000c7e292cf1eda06fc003802103fa02ec41b8f0301060384772803301ce3ed40748fc100063f1421992410c561b8c15282a705422c847dc8fc91f6622641a4826d0b8209dc7ee8fbe804302ec41b8f0301060384772803301ce3ed40748fc100063f1421980c31f364904315827f0dc60a9c1508b211f923ecc7ee809b020a3efa002c003000e195c26784e501d23f040018fc50866001c0838997032e3ee41a782f7038a3ecc0028f0301b2037406d8ee51f6a3e249248535071e1a4421d8151013d001600389971f72041c0cb834f1f66000c7e281c501d23f0421980c3000a3ed407380e31f123b9402d80a51a5100160038005020e065c1a78fb3010e265c7dc82ab00063f140e280e91f82030c0108ee501c23e2429a802f071e06ac0ec8f3302a201243e1402181d23f040018fc5086600cc95b400581d23f040018fc502aa00847c480e1000a3c0c0018fc502863ef40138fbe804303a47e080031f8a10cc00380c30a6a06e402a8fb900423d6c03d850f0daa1cac0ea815b1f8501ee00181531f8901ae21391310fbd01560018fc501d23f040028f03005e15741c78fb501c63b948fb8fc2805f000c7e281b901d23f0429a80830866030c391872b0f721b3c288873908aa1ab430784211f9236647df85c105561c5c0308fbc800b03a47e080031f8a10cc00380c301b2037406d8ee51f6a3e2402d8535000a00847dc80b5071e0a942ae87231f4615044724021820606e44438329092e051c28781510daa1cac0ea400581d23f040018fc501b63e2429a80d901863d6c96292e50e4e44240644003800e03a47e080c3000600bc7c48173000a3eec0108ee50302020401c86e10dc61b9c0578b210d2201ac7b680550fbe476c0ea8f030a52037485b8fb5099e0e3c0c78fb901ee053a02ac055014d01ae0028fbb01d200bc01081811dca0204370870f000e3f0408381991c6605a202ac0051f7603a4017802103023b9404086e10e1e3e240038fc1034203d47b68fbf020e06642678e44804300bc7c4800701b23c0c01081a103563db47998107157e2c92010c0051f7603a47e080d91e06001c001802f1f1205cc3ef86ed015e00844438997229a3d6c3c58f6c804303a47e080d91e0600147dd87df0de61a440718fb5000e000c0178f8902e6195432580c31c7238ec7dc80b500aa0e3c03d8a6b03a600844bc8f5b026a2912002c0051f8501567da8f891f7202d4925400580aa3b9406c8f0301c63ed40038003005e3e240b980e91f82030c29c80fd034203d47b68fbf022a470c217806b06760d3c00080051c623eca07ec14500aa))) (q (q (ReplayFast.packedGroup 6 0xa043a1907720720dfc45a8fc8801703bc43c88b5089d00260068255001a019c13b8ee50032002c02c80071e6600f40798f6d011a03c47ad800901de00547e080cb0076000c000804f05aa10848848fbf076a21e496081fb1f8a3ecc219803f1f1201248648fc91f720714016400d8016001c799803d01e23d6c0798f6d01de00547e08fc70006092c7da8617073e01fc36481470ce6042c50b400b800e3ccc01e80f11eb603cc7b6808d01de006400a8fc1012600047cd8253001609dc268827f1f6a0b841c6800d00fe1b240a38131003a434a006cfc7000e3ccc001894902de3f0c7c48539073e076c3088421005d002e7e382531f36001c799803d01e63db40788f5b0016003400c80151f82032c01d8003012e1bc489787190e520844109811100d625247e1839f0b4a05bc01484cc80d701fc7de86c9092e1f42033cee500061cda01ecfc108523f047de84311f8600f406580071e6600ec00080990dee1b3c22a853100d500f67e080cb000e3ccc01d80031f7e108404c86f10e0e047c0038f3300763f047e18fbf0842032c04c86f70d9e10bc22a84b316d63ef200ccfc11f76000c0038f331f861f7c3788707019612443e5800d007900567e080cb000e3ccc01d80031f8600547dd84910fbe00f4378800d25b500567e1860f1f82032c0038f330076024c0018fbd086200542108fbf01220ed40338f8900ee0064960923d1eda133c03d8ee500b6065203dc3b50336326a00ccfc11f7a10c47e1860f000638ec7e28531255a1164772879b012a3d6c76b801880ef3f043078fbd0862001c799803b002a10847df80cb00ed019e21880071e6600ec00a84211f7e032c001853925121e8434881d5037606e403340779f823f0c7de8431092e0244307800300023f1c0118fc50a6211643cf912f0e520f9426585830ffa0432011c449004501d688581ce807f001c79981ab0a6a00fa033cf6d25823f1202dc0071e66069407986e10dc602bc590818f000e3ccc0d28001037e3f14224883d1076016a00cc16f0032074202ec00111a9015e1da82de80ab133c115404b9eda03cc26d818e8057240c20180fe800f3ef40038fbb000600041388f0300563efc211804b1eb6392c77287bb05aa001437084970e1e18b470482011f11012e0158fbf086e00041388f03000e3eec2118fc3000612743ff8c710f1a133c388813903ed00ae00082711e0600ac7e08fc31ee614a400180551eb6127402582390a763e240768a53037501560158fc11f86001c7dd8f730006392c77282d50dc243a49028fc50a7647d47c480f500a9012e7e180071f763dcc2948003093a1ffc3c687110d8604e42658f6d002203ec025402b9f86001c7dd8f730a5210c401580cb00ba1154772879f1c9644bc9018f5a800f3f0c7b98529000600047de80671f822dfc78180571f7e001c77282d5000a1b9c24c86911f8a111429d8f890376248c7b6405780ce3f0403a8ee5076a42ac0488b7f1e063ef402b8fc300060b54370870b07ae396c03b80f901f63d6c7b6849d027101de10e812e80eb0ed41f491ba80cf019c228800707e646ea003c067000e01fc8dd406780ca2ef202ecf730a52000c015890308061cea01fc0c500060b5401f86e71f8a1a44961405b9f6622947da40559eda3dcc2948003111e1eec16a8fc11f7e1b9c221869103763e2429d83f90c5a19ec92884a8809f0b54062888480970194729403f81aa000c16a86e30dce2c843488db70376077a015c001084e09c478140298a723e22013c02714162832013c5a11325008e42b80218002030200bc7af0991003e24e800581520b52001c32300063f04000800f08b6248c0118fb500423e2400b8ee502ba000c7e0800f08b6000441e8fb3054214ec7e285291f86058c799862d092e0fe40028f03018a016c0a88e391c763db48cf82791f7e20b4853402380423e240018fc102a20004011846103cd008e0108f8902a20004011893300063f040108f890a76005c772815d1f86058c799862d22fa0fe2011c0211f12005c772815d1f86058c799862d07f219ec0018fc102a20a445e287d50681006603280190299005e0018fc100423e2400b853b1f8a3f0c0a881a91f76008c23085cb1f8e3ef41d692050f121a3c032815102563ccc5a283c90b4a28fa011c0031f8205445798f3300ca01d200bc151002e001c799401780423e247e18157209e3d6a002c0211f12060c002400f80423e240a8800103cd000e0018183000600847c48005804e0284799400380063d6c0078f0300423e240028fc302ba3b947e38017007e3ee200bcfbd093a215c03b805d0196020c0e080171f8a222c7e48583257e44bc70840179f7a032c0418531002e321c7df842124f1005e7e485830c2208ba002c151000200847c48933065d000e001815100423e240a480231c760534000806500320792001cf0300423e240a8800305623ccc01d91971eda06940078147004601dc24b80cb1f7a01840028b6b1f7d00160108f8902a20ac4799803b232e3db40d2814701de00ac00b8029000200fc7dc81bd119a3ecc002835503c900fe1cc83888007003c7818003007d01262258622804f009c772403f9e66086c18f80211f1205440008e391c7607941c6839902623ee4977819705f23db40d28c3b1f66352413685d30735000e0018fbb0436) (ReplayFast.packedGroup 6 0x2412002c0050baa3b5c2308007001220ac45640098baa3b5c22f86bd0c4e215c41d400782ea0f9a002c0050d7a4a7c0c6400583364a7c3ab8bfc80072d5c0294001801e002c7de80091f12004c7df80071e66000c0008fc1000a413c772803501a20052002c0011f82003c7de80131f7e14a400281831e06032c2109280800b00047e080131f7e3ef421b80211dc90006007800b1f7a00247c480131f7e001c7998003003a14a429d8fc31f8a005c000816f1dca001478191fd16fe1e347dd86c31b5900060048f8900263efc0038f33000600040f2814d028e465c55d81031eda302426d8192802f002c71c8e3b002e00640048f89003a14ec000800b002e07940038c811b3e3ccc75e917d0cf6097c4bf8a3f06d2216c16585990635005e0048f89003a14ec7e28fc3001e002c7de80131f7e000c000816f1dca00147818da7002d007600780091f12002c0098fbf1f7a001c79980030002413c7728fc3000a3c0c8fe8b7f0f1a3eec36184910992369c008400f9f7a125c7e184991f8a008c0078e6d1f81003e7de8fc3001600247c48023209e3b940038f33006a12647e2849700263efc001800f01a23eec03686e3164200a46c68f6d117e0072014cfbd1f86002c0048f890046413c7728003000e3ccc01a80d100da1b843718b210e1e12647e28497001e3eec00081e7028200747de80131f7e001c79988bf08423db491d8e0880473ef47e184991f8a125c0048f890016004c7df84371c7238ec294853b1f820084772816f029a006602f8018804300247c480131f7e001c7998003006a0344015806d1f761bac36784550842007685d8f028033001c7e180091f12004c7998003000207940a686c91f321aec6408f6d09d228fc4b689f1030e0c1a005cfbd1eb6489c0058f5b00263efc7de91fd000e3ccc07880131f7e0ecc21b800300021e243c691ff0e22101c09d8e2d0272472418f8fc51eda3ee40468829171616ba007c0131f7e10dc001890301a21b843758af50e1e1b3c93e8e45243a177c267851f1f91002e0038f331eb603c40098fbf1f7a10dc0048f890006002c7e0800f1f76108c78181831dca00647e2853b003a125c736401d80861ffc3c6918b0e221bac0559194801f3d6c0058fc11f7a00247c48001003a3c0c0078ee507d2008c7e281c30041008e29d8c5c80433f0c24e80071e66004c7df8003232a1c4c8c591fc801f004c7df8003001e3f0a00ec0230017004c7df80091f12108420e8f0321763eea004c00100160024781802100160024781801d1f8214d40098fbf000600ac0c18ee48017004c7df800b1f760ebc00e80071e66000c7de833d1f85002e7e1802d003a06e40018533001607540638028801700b400e81b900263efc0038f330e4a43bc02587251642002c0038f33003a06e40168533005e3b941f4804d1276071c0d481770202022c0098fc7049e22d4149828909fe16bc6bf85831909002e0038f33003a06e40168533005e3b947818b1107d2002c540402f806a4af489483fc805b001c79981ab00532dfc781401d80263efc00e84371f79008e5bf8fc0803b3f14000801d088a20f47d980131f7e3ef41d98fc710ae20a40c88fc90b5e3edc2c18fb51b2a184c2fa401d9f863f040008fc500123c0c04588291f923ef40098fbf07663f1c3088d95225e1e7c9444009800e3ccc0d58008803338b424f871323161ffa009c0131e06006402380288033008c7e280131e063f0c1fb8ee5003200740678fc11f6a43747de80178932001c799800316fe00447dd8491002e4812014c00121e900865bc8fba803b3b9406880188027004c7c480071e6606ac02e800880273f0c04880071e66000c0098ee5018a0b5400e8f6d034a1c1402d800900aa3eea00ec0131dca000c7e18fbd05aa1b9c36186e30d1e1b8487483f7003a3f140038f3309be008411581851f76125c24883ad0ffe0f8c26483c9087e168402840139f7a3f0c0038f330006008402b8fbb1f8e12440098f5b02de00a47e28499240a1e243c690d70d8638a42648f6d0216465a014c16f113a171c4f6810b021a011444189e480273ef41d680071e661244030803b0106000c00080f1093a00a47e2802d0ffe0f8c0588583232a04843e980130e1a1c4c1748fb30d1e1b4c0f983c9217e1322016c49100761e243c6868f0d8613d2014d20720c64812010c0071e6606c4004401d9dca031400ccfc31f7e001c7998ee5006a000c02e8fc100da1b9c3618531000e3ccc0018fbd0932123a00ac0a900d9002e7e380150016094a00ac2770012024c1f4801509a232ac304826e802b00241f480150b9601940268fc704ee092c0ff8fb504f63ecc091857313be048c2b98fc90c260004948844f021a2b5a005c009000e3ccc01d8e3b00b2002c77283e904963ed400a8fc9054e184c6c9839f04ee09ec19c8fb3024648ac4188d6314ca2a045458a89021614ac523401590ae002422380208017215c00480071e6600ec001806905aa1cdc37086e304ee1dac87490d722363ed40058f6d01e6047418081ff243e22d42b98001002a0a1c006c8d5089d002e42b800b001a3f2400a8fbd1b2a0eac95840159f9247bc8558fbf1f7a0ecc6ca400d8002111c491400b9f6a09dc02c8209000e3ccc00182590246377414381fb1b1615cc2b8833b1f7201cc7e2800b023a)) (q (ReplayFast.packedGroup 6 0x207c40486d90dfa200c3ed838d003e0c7c330861b1ae2186443f8b03160a01342a7858d10f616ca001c00d000a000c525800d02260824330810b006213f409480131559000e02b82850cc2001401583710ed21dec40d83931da21ccc0e385dd0a0247bc5fe854104b24074089820904324274001816b17d20064115400d801a1c5201dc5ad0bc200ca004d03922b20022001c6612072000c84e40398412004a01bc1e100a500861c0835b11260082006c065001a045a01ac05109e2010a019c10d185d000600091b0806332640098af6805f0b941b89146804f044c0178883043201d200ec66d06ee41e402d91510d62067c192400d80820112005c0d30095001e5488c8f09fa2a8a001c7530eaa409c3bc8c5b0d61000632086a50cb61a7c353863b0006001c744832300fe0c2400583230006001c00086a50d3e189c03f8e890cb601c474a8e630c263a42005c497095a31347258dcd1b8a023c2c9858111d5001e7b9800710ae000c34f85470a7e03844144007800e215c4114007888e000c072805d08d9000e0018323026e000c0008b588007000c1f983228007000c00082568007000c000865d0d4e1a9432f8d831cf6016400381f91d22486473e800b0afe160491a8e95088e3904303810b001a4a0c72a829a801b3a246c180011cc6033c31f865b0d4a197c740857d051a36a40198b67096e25ec4538054801739ec73e80011cc6033c32e86a70d3e1a9432f92b1076a3a0405f83e1007a462c76e86eb02a24682003c00104a9000e00180010cba1a9c34f865b0d4a197c7318d831d2a0a9c01c82551d2207e430982c704ee068c01e8e89092200d46788d0310ca0112001c00104aa111c32e863f0d4a197c0fc80031cd60a34005857d000e181a005c3bf07e2037a001c1f900021974353869f0d4a197c001800d045a40d40d180311cc6360c6d48e4f007a09ec0d8800a801b000435386a523e20a6a001c0030486001e2bf80011cc6360c73e8e810072474a001c65d0cb609047488da91d02108c65e40018646215c32d801d1d22000c01b8007004e011c124800100760034475403b806e00740018e91000e009c023865d0d3e042c086814d1bb6355402f803a804f007432e869f0cb625ec013810d05ba0b0a003c0030cb60074748803700de011c4bd810b000d011e70586a70d3e1a946c1804702be018c01e40038c7e18ec07380c1000615fc73e85990612091412484470896388c6c18e8507d63a02001c0e7003a196c7488003021a030421688eb001a000412282491c46360c03382db068e07b47428529187e03442018068801b161473e40038d4a196c32f801d1d22039c01b865d0c761a9c34f80c100be1d04030800d0092000c0138e8d1d0a00f4147862d1dba36a46ed803b0cee17c42138e7a80d3116422a860f09f248d2006c0bb0c7e1a9445a800c80c318fc352929280bf02ec09240498c820c7200ec07f003a3dcc22d83f2803b3dcc3f59269003a2874170401d9256007441189a6803b3a4416782db00fe197431f863b0cb61a94024817f003a042c4758e7d0b02161474a8001027a1812024ce9105b20b3c16d80370cba1904024805f11aa064427183571d19017e1f780a30cba197c90c8644809300dc31f863b0c8215fc2cc8309048a22d42268ce709c601246c88eb71c5e3b2c1f58ec08093197432d8132808f017c6ed40378092011c03082d900d201ac1228e231b0600dc42b926f0afe125c31f863b0e8239f47928dbb136a3a12035c0470c7e18ec2cc406980de011a003c65d0d4e1a7c32d86a50cbe001a030c2db0093011c31f804905ba307443340498092411403480eb05c10126024806b07110126023806b1cee18fc32186a70cb601b44c080b300c201bc02483031e49012632e865b009101be31f863b04921662030c6a70c8641a4030832280db39dc32e8643003e2efc0228adc80d72d740234069a52e3dca033c65b0cba000c353869f0d4a197c095803c80bf360c0ac8e0a808f3dcc02f804680c30b444574047892e197c095804680bf196c02f865d1d222b1c63f405f90ae0c8c3f58f7280bb215c3f5832280b719ac1bb87fa8083042c02040578452044a02aca21021d014e4b2807f144100667b48018805b10cc0e2802c809b035c219804c805b0dec09f804c801f0824085802d0e861fc40078025126100b683b8805005a0c12021c0430f99014602186c4809f010c0c4404d80861f12025c0431635011e0238e88809311a41e8845305323fda023cc4d1b81010e0ce84f909fa217201fc1cd2071001e0958007007b37046e186aa807700f42d2803b082100f601e82ed026a347a01ec5a10b460bb401dc13511b1000e01380650006046401ac66924fe33ea013c027141e28242d288ea805f0424089402d8c66042c341402ba0ee201481c80890d0500a61bb90d4804716b40d3402180de088200ec06f0dfd006644f8166802b199c3ec83710412005200bc1cd22b100560f486d680271a0c40188090e5a1b64007d0190172186a005c0c51b5e40fa003ca3f008a24fa002c00518ea001c2ea8c3902e2138c28c91af0d7a19c441983d88013290c1854007800e001442140078012175435e8007017a149a004c5d50d7a002431383d908ce20ac41440098a3620ac3384007a29a493441340058baa1af4002853b10ae) (q (ReplayFast.packedGroup 4 0xd2003c00d12c60004142812903d2082408584fb09f2292403e8a668007043400682850006044c104909d14dd000e4b1810d00020034002831f000e008400184fb09f22f6c4cc838d103e200481388090db21984011803b1af643941528433038a0dec06b876f109a013a003c007063e258c000800d000a13e4001801115ca2664086881f10121b642b782bf0c36008c2ee909b18050046086881f1002409c40486d90cc22b8c45c8bc71792008c01d8d7b21ca0ae4160802c8007258c086881f10061d54001800c800f258c086881f1002409c40187db0eaa00040068005050a1a5c17b801104120864114830b023613b400380131b360b8c03c866e8027207c40486d9090a3cac4358851108a15bc438400983e20a12001c017050900064b1800d000624c400985d10002003400189310026006c089820900ca001414280090ea6409c2408019061a00a45374019801a004c08981090aa617444748285001a004c001893100ca006c0898209001219f4381880d09020b9c08485d11d8a424c3a990ed0eba409c94f8529006e009c26788ed05fe26a424a84fd0039004e00680131e5600340898209021a207c4018755050a40e45374013801a00140a58605021a404a001c00d000a000c1c6801f001a3cac0a5899103ea0dd41b98033021a) (ReplayFast.packedGroup 3 0x3dcc2e586fb001a07ac7b9800d000600140128a6f001a000c002811304124a7c4b1866100020a14003816b0b360c8c1e680371185001e004800c800b258c0068285000e207c4018755007e00144b18007000213ec0018661001a002c0898a1f00722912005c285000213ec00680030226003c5d14005801a00144c84007801a258c0028285021607a4104800700222bc45708889210e00543bf802f223e110415381c3001500460038001050a00340f4820912c619842cd810b000a14a427d8a7514a221bc84380150efe00bc621911f08820a9c15e81c30936)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32256 : (runProg 6 (evenMask 217) (s32256,get4 s32256 0) p32256).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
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
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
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
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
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
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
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
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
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
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h46 h64 h78 h79 h84 h87 h92 h99 h102 h106 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s32256 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3858,(R (R (R Z7755 u28 28) u92 92) u108 108),(R u1 Z3 1)⟩,⟨(R u65 Z849 65),Z4883,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1885,(R Z5576 u127 127),Z1885,Z1885⟩,⟨Z2863,(R Z6288 u116 116),Z2863,Z2863⟩⟩,⟨⟨Z189,(R Z4216 u106 106),Z189,Z189⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4995 u36 36) u78 78),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2123 121),(R Z5695 u36 36),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3092 u58 58) u64 64),(R (R Z6546 u28 28) u92 92),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4516 u102 102) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1288,(R Z5270 u106 106),Z1288,Z1288⟩,⟨Z2401,(R (R Z5785 u106 106) u127 127),Z2401,Z2401⟩,⟨Z3388,(R Z6957 u116 116),Z3388,Z3388⟩⟩,⟨⟨Z602,(R Z4774 u106 106),Z602,Z602⟩,⟨Z1580,Z5441,Z1580,Z1580⟩,⟨Z2619,Z5988,Z2619,Z2619⟩,⟨Z3633,Z7369,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3886,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z902 84),(R (R Z4925 u36 36) u78 78),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1928,(R Z5603 u102 102),Z1928,Z1928⟩,⟨Z2920,Z6360,Z2920,Z2920⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4320,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u7 Z1132 7),(R (R Z5012 u78 78) u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2212,(R Z5718 u102 102),Z2212,Z2212⟩,⟨(R u126 Z3201 126),(R Z6588 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z464,Z4596,Z464,Z464⟩,⟨Z1358,(R Z5311 u127 127),Z1358,Z1358⟩,⟨(R (R Z2450 u79 79) u127 127),Z5804,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3449,(R (R Z7043 u28 28) u92 92),Z3449,Z3449⟩⟩,⟨⟨Z654,(R Z4798 u127 127),Z654,Z654⟩,⟨(R Z1654 u92 92),Z5473,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨Z2668,Z6048,Z2668,Z2668⟩,⟨Z3692,(R Z7518 u108 108),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4042,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z952 84),(R (R Z4951 u78 78) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1997 7),(R Z5646 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2952 121),Z6428,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),(R Z4384 u106 106),(R (R (R u71 Z333 71) u79 79) u87 87),(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨Z1198,(R Z5039 u78 78),Z1198,Z1198⟩,⟨Z2255,(R Z5741 u102 102),Z2255,Z2255⟩,⟨(R u126 Z3306 126),Z6662,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z522,Z4664,Z522,Z522⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5372 u102 102) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2502 u108 108) u110 110),Z5828,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3528,(R (R Z7132 u28 28) u92 92),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z722 7),(R Z4825 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1720,Z5514,Z1720,Z1720⟩,⟨Z2761,(R (R Z6130 u28 28) u92 92),Z2761,Z2761⟩,⟨Z3756,(R (R Z7592 u28 28) u92 92),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4088 u78 78),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1046,(R Z4975 u78 78),Z1046,Z1046⟩,⟨Z2073,(R (R Z5668 u36 36) u106 106),Z2073,Z2073⟩,⟨(R u57 Z3019 57),Z6492,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4440,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1232 u87 87),Z5219,(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨Z2339,(R Z5765 u106 106),Z2339,Z2339⟩,⟨Z3351,(R (R Z6754 u28 28) u92 92),Z3351,Z3351⟩⟩,⟨⟨Z559,(R Z4734 u78 78),Z559,Z559⟩,⟨(R u126 Z1539 126),Z5415,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u121 Z2551 121),(R Z5862 u127 127),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3575,(R (R (R Z7255 u28 28) u92 92) u116 116),Z3575,Z3575⟩⟩,⟨⟨Z803,(R Z4860 u106 106),Z803,Z803⟩,⟨(R Z1788 u36 36),(R Z5542 u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2827,(R Z6208 u99 99),Z2827,Z2827⟩,⟨Z3809,(R (R Z7694 u28 28) u92 92),Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3862,(R (R (R Z7763 u28 28) u92 92) u108 108),(R u1 Z9 1)⟩,⟨Z864,Z4889,Z864,Z864⟩,⟨Z1897,Z5581,Z1897,Z1897⟩,⟨(R (R Z2875 u87 87) u127 127),Z6308,(R (R Z2875 u87 87) u127 127),(R (R Z2875 u87 87) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4241,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,(R (R Z5000 u36 36) u78 78),Z1105,Z1105⟩,⟨(R u46 Z2141 46),(R Z5700 u36 36),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R (R Z3118 u108 108) u116 116),(R (R (R Z6554 u28 28) u92 92) u108 108),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4544 u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5275 u106 106),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2413,Z5790,Z2413,Z2413⟩,⟨Z3417,(R (R Z6982 u28 28) u92 92),Z3417,Z3417⟩⟩,⟨⟨Z615,Z4781,Z615,Z615⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),(R Z5459 u102 102),(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,⟨Z2632,(R Z6004 u99 99),Z2632,Z2632⟩,⟨Z3644,(R (R Z7413 u28 28) u92 92),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3986,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z906 84),(R Z4931 u78 78),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u46 Z1939 46),(R Z5610 u106 106),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R Z2927 u116 116),(R Z6376 u99 99),(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u7 Z303 7),Z4340,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u7 Z1141 7),(R (R Z5016 u78 78) u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z5725 u102 102),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨(R u126 Z3208 126),(R Z6604 u99 99),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4614,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1379,(R Z5330 u106 106),Z1379,Z1379⟩,⟨Z2454,Z5809,Z2454,Z2454⟩,⟨Z3472,(R (R Z7072 u28 28) u92 92),Z3472,Z3472⟩⟩,⟨⟨(R u46 Z661 46),Z4804,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R Z1658 u92 92),Z5494,(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨(R (R Z2691 u20 20) u36 36),(R (R Z6062 u28 28) u92 92),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,⟨Z3708,(R (R Z7528 u28 28) u92 92),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4060 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1002 84),(R (R Z4955 u78 78) u102 102),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u71 Z2018 71),(R (R Z5654 u36 36) u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2956 121),(R Z6444 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4396,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1206,(R Z5044 u78 78),Z1206,Z1206⟩,⟨(R Z2266 u36 36),(R Z5750 u102 102),(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3321,(R Z6676 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R Z541 u79 79),Z4686,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1484,(R Z5377 u106 106),Z1484,Z1484⟩,⟨Z2507,Z5832,Z2507,Z2507⟩,⟨Z3546,(R (R Z7136 u28 28) u92 92),Z3546,Z3546⟩⟩,⟨⟨Z764,Z4836,Z764,Z764⟩,⟨(R Z1736 u36 36),Z5518,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2769,(R Z6162 u116 116),Z2769,Z2769⟩,⟨Z3776,(R (R Z7596 u28 28) u92 92),Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z141,(R Z4099 u78 78),Z141,Z141⟩,⟨Z1058,(R (R Z4981 u78 78) u106 106),Z1058,Z1058⟩,⟨(R Z2077 u102 102),(R Z5673 u36 36),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u57 Z3029 57),(R Z6508 u99 99),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4456,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1244 57),Z5227,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2346 u110 110),(R Z5771 u106 106),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3357,(R (R (R Z6844 u28 28) u92 92) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4739 u36 36) u78 78),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1553,Z5423,Z1553,Z1553⟩,⟨Z2576,Z5866,Z2576,Z2576⟩,⟨Z3593,Z7298,Z3593,Z3593⟩⟩,⟨⟨(R (R Z807 u78 78) u79 79),(R Z4864 u106 106),(R (R Z807 u78 78) u79 79),(R (R Z807 u78 78) u79 79)⟩,⟨Z1857,(R Z5548 u106 106),Z1857,Z1857⟩,⟨Z2834,(R Z6228 u116 116),Z2834,Z2834⟩,⟨Z3824,(R (R (R Z7734 u28 28) u92 92) u99 99),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3868,(R (R Z7767 u28 28) u92 92),(R u1 Z18 1)⟩,⟨(R Z885 u20 20),Z4896,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1918 u102 102),(R (R Z5588 u36 36) u106 106),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2884,(R Z6324 u99 99),Z2884,Z2884⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4272 u102 102),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1116,(R (R Z5004 u78 78) u102 102),Z1116,Z1116⟩,⟨Z2151,(R (R Z5710 u102 102) u106 106),Z2151,Z2151⟩,⟨(R (R (R Z3123 u92 92) u108 108) u116 116),(R (R (R Z6562 u28 28) u92 92) u116 116),(R (R (R Z3123 u92 92) u108 108) u116 116),(R (R (R Z3123 u92 92) u108 108) u116 116)⟩⟩,⟨⟨Z450,(R Z4556 u106 106),Z450,Z450⟩,⟨Z1322,Z5287,Z1322,Z1322⟩,⟨Z2425,Z5794,Z2425,Z2425⟩,⟨Z3427,(R (R Z6993 u28 28) u92 92),Z3427,Z3427⟩⟩,⟨⟨Z623,(R Z4787 u36 36),Z623,Z623⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5464 u106 106),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2657,Z6018,Z2657,Z2657⟩,⟨Z3651,(R (R Z7450 u28 28) u92 92),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z35,(R Z4006 u102 102),Z35,Z35⟩,⟨Z935,(R (R Z4942 u78 78) u106 106),Z935,Z935⟩,⟨(R u7 Z1984 7),(R (R Z5616 u106 106) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2939 57),Z6392,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4356,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z5020 u78 78) u106 106) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2241 u99 99),(R (R Z5731 u102 102) u127 127),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6632 u99 99),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4630,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R Z1389 u92 92),(R Z5360 u36 36),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2459,(R Z5816 u127 127),Z2459,Z2459⟩,⟨Z3498,(R Z7093 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u46 Z670 46),Z4810,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u1 Z1668 1),Z5500,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6080,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3727,(R (R Z7562 u108 108) u116 116),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4072 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4963 u78 78),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z2030,(R (R Z5658 u36 36) u102 102),Z2030,Z2030⟩,⟨(R u121 Z2960 121),(R (R Z6456 u28 28) u92 92),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4412,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1220 84),(R Z5048 u78 78),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u46 Z2297 46),(R Z5755 u106 106),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3326,Z6688,Z3326,Z3326⟩⟩,⟨⟨Z546,Z4702,Z546,Z546⟩,⟨Z1495,(R (R Z5381 u106 106) u127 127),Z1495,Z1495⟩,⟨(R u121 Z2535 121),Z5841,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3551,(R Z7167 u108 108),Z3551,Z3551⟩⟩,⟨⟨Z777,(R Z4842 u36 36),Z777,Z777⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z5522 u36 36) u106 106),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u126 Z2803 126),Z6172,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3784,(R Z7641 u116 116),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4112 u78 78),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z1073 u87 87),(R Z4985 u78 78),(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨(R Z2082 u102 102),(R Z5678 u36 36),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u121 Z3046 121),Z6524,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4470 u36 36) u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1268 121),Z5244,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5776 u106 106),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3375,Z6855,Z3375,Z3375⟩⟩,⟨⟨Z583,(R Z4743 u78 78),Z583,Z583⟩,⟨Z1560,Z5427,Z1560,Z1560⟩,⟨Z2596,(R Z5871 u127 127),Z2596,Z2596⟩,⟨Z3611,Z7334,Z3611,Z3611⟩⟩,⟨⟨(R u1 Z814 1),Z4868,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1868 u99 99) u108 108) u116 116),Z5556,(R (R (R Z1868 u99 99) u108 108) u116 116),(R (R (R Z1868 u99 99) u108 108) u116 116)⟩,⟨Z2840,Z6248,Z2840,Z2840⟩,⟨Z3828,(R (R (R Z7739 u28 28) u92 92) u116 116),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3882,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z894 84),(R Z4902 u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1922 u102 102),(R (R Z5597 u36 36) u127 127),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z6344 u116 116),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z269,Z4306,Z269,Z269⟩,⟨Z1125,(R (R Z5008 u78 78) u102 102),Z1125,Z1125⟩,⟨Z2194,(R (R Z5714 u102 102) u106 106),Z2194,Z2194⟩,⟨(R u126 Z3195 126),Z6572,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z456,(R Z4571 u106 106),Z456,Z456⟩,⟨(R Z1338 u92 92),Z5305,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2429,Z5799,Z2429,Z2429⟩,⟨Z3443,(R (R Z6998 u28 28) u92 92),Z3443,Z3443⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4793,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1640,(R Z5469 u106 106),Z1640,Z1640⟩,⟨(R (R Z2663 u99 99) u116 116),Z6032,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3670,Z7460,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4018,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z942 u20 20),(R Z4946 u78 78),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1992 7),Z5629,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6410 u28 28) u92 92),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z319 71),Z4369,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1186,(R Z5026 u78 78),Z1186,Z1186⟩,⟨Z2248,(R Z5736 u102 102),Z2248,Z2248⟩,⟨(R u126 Z3302 126),(R Z6644 u99 99),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z515,Z4644,Z515,Z515⟩,⟨Z1393,(R Z5366 u102 102),Z1393,Z1393⟩,⟨Z2472,Z5820,Z2472,Z2472⟩,⟨Z3517,(R (R Z7118 u28 28) u92 92),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z714 7),(R Z4816 u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1695 65),(R Z5508 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2751,Z6108,Z2751,Z2751⟩,⟨Z3750,(R (R Z7588 u28 28) u92 92),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4081 u78 78) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1023,(R (R Z4969 u78 78) u106 106),Z1023,Z1023⟩,⟨(R Z2055 u36 36),(R (R Z5663 u36 36) u106 106),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z2964 121),Z6476,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4426 u102 102),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1225 84),(R (R Z5055 u78 78) u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u46 Z2304 46),(R Z5759 u106 106),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3335,(R Z6704 u116 116),Z3335,Z3335⟩⟩,⟨⟨Z551,Z4722,Z551,Z551⟩,⟨Z1499,Z5405,Z1499,Z1499⟩,⟨(R u121 Z2544 121),(R Z5851 u127 127),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3568,(R (R Z7192 u28 28) u92 92),Z3568,Z3568⟩⟩,⟨⟨Z783,(R Z4850 u102 102),Z783,Z783⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5537 u102 102),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u126 Z2816 126),Z6192,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3801,(R (R Z7683 u108 108) u116 116),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4120 u78 78) u127 127),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1077,(R (R (R Z4991 u36 36) u78 78) u102 102),Z1077,Z1077⟩,⟨(R u57 Z2097 57),(R (R Z5686 u36 36) u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3059 121),(R (R Z6536 u28 28) u92 92),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4504 u36 36),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1276 121),(R Z5260 u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z5780 u106 106),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3382,Z6923,Z3382,Z3382⟩⟩,⟨⟨(R (R Z596 u92 92) u108 108),(R Z4748 u78 78),(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨Z1568,Z5435,Z1568,Z1568⟩,⟨(R Z2610 u116 116),Z5972,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3615,(R (R (R Z7360 u28 28) u92 92) u116 116),Z3615,Z3615⟩⟩,⟨⟨(R u65 Z840 65),Z4872,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1873,Z5562,Z1873,Z1873⟩,⟨Z2850,(R Z6268 u99 99),Z2850,Z2850⟩,⟨Z3835,(R (R (R (R Z7750 u28 28) u92 92) u99 99) u108 108),Z3835,Z3835⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3859,(R (R (R Z7759 u28 28) u92 92) u108 108),(R u1 Z5 1)⟩,⟨(R u65 Z854 65),Z4884,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1888,Z5577,Z1888,Z1888⟩,⟨(R Z2872 u127 127),Z6292,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4224,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z4996 u36 36) u78 78),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 Z2125 121),(R Z5696 u36 36),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z6548 u28 28) u92 92),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4524 u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1296,(R Z5272 u106 106),Z1296,Z1296⟩,⟨Z2402,(R Z5786 u106 106),Z2402,Z2402⟩,⟨Z3390,(R (R Z6961 u28 28) u92 92),Z3390,Z3390⟩⟩,⟨⟨Z603,Z4775,Z603,Z603⟩,⟨(R (R Z1600 u79 79) u87 87),(R (R Z5454 u102 102) u106 106),(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,⟨Z2620,(R (R Z5990 u28 28) u92 92),Z2620,Z2620⟩,⟨Z3635,(R Z7384 u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3974 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z903 84),(R (R Z4926 u78 78) u102 102),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1931,(R (R Z5607 u102 102) u127 127),Z1931,Z1931⟩,⟨Z2924,(R (R Z6362 u28 28) u92 92),Z2924,Z2924⟩⟩,⟨⟨(R Z296 u102 102),(R Z4326 u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u7 Z1135 7),(R (R Z5013 u78 78) u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2213,(R Z5722 u102 102),Z2213,Z2213⟩,⟨(R u126 Z3203 126),Z6592,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z469,Z4602,Z469,Z469⟩,⟨(R Z1363 u28 28),(R Z5312 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2451 u79 79) u127 127),Z5805,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3469,(R (R Z7058 u28 28) u92 92),Z3469,Z3469⟩⟩,⟨⟨(R u46 Z656 46),Z4799,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R Z1655 u92 92),Z5479,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2671,Z6052,Z2671,Z2671⟩,⟨Z3694,(R Z7520 u116 116),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4046 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z969 u87 87),(R Z4952 u78 78),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u71 Z2007 71),(R Z5649 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2953 121),Z6432,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z334,Z4389,Z334,Z334⟩,⟨Z1202,(R Z5040 u78 78),Z1202,Z1202⟩,⟨Z2258,(R Z5744 u102 102),Z2258,Z2258⟩,⟨Z3318,Z6664,Z3318,Z3318⟩⟩,⟨⟨Z529,(R Z4672 u127 127),Z529,Z529⟩,⟨Z1475,(R Z5373 u106 106),Z1475,Z1475⟩,⟨(R (R Z2503 u108 108) u110 110),Z5829,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3530,(R (R (R Z7133 u28 28) u92 92) u108 108),Z3530,Z3530⟩⟩,⟨⟨(R u7 Z723 7),(R Z4828 u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1729,Z5515,Z1729,Z1729⟩,⟨Z2764,(R (R Z6132 u28 28) u92 92),Z2764,Z2764⟩,⟨Z3757,(R (R (R Z7593 u28 28) u92 92) u108 108),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4092 u78 78),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1047,(R (R Z4978 u78 78) u127 127),Z1047,Z1047⟩,⟨Z2074,(R (R Z5669 u36 36) u106 106),Z2074,Z2074⟩,⟨(R u57 Z3020 57),(R (R Z6494 u28 28) u92 92),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4441,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1235,Z5222,Z1235,Z1235⟩,⟨(R Z2342 u110 110),(R (R Z5767 u106 106) u127 127),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3352,(R (R Z6783 u28 28) u92 92),Z3352,Z3352⟩⟩,⟨⟨Z561,(R Z4736 u78 78),Z561,Z561⟩,⟨(R u126 Z1541 126),(R Z5420 u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2556,Z5863,Z2556,Z2556⟩,⟨Z3579,(R Z7258 u99 99),Z3579,Z3579⟩⟩,⟨⟨Z804,(R Z4861 u106 106),Z804,Z804⟩,⟨(R Z1789 u36 36),(R Z5543 u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2830,Z6212,Z2830,Z2830⟩,⟨Z3818,(R (R (R Z7695 u28 28) u92 92) u116 116),Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3863,(R (R (R (R Z7764 u28 28) u92 92) u108 108) u116 116),(R u1 Z15 1)⟩,⟨Z873,Z4891,Z873,Z873⟩,⟨Z1908,(R Z5583 u127 127),Z1908,Z1908⟩,⟨(R (R Z2876 u87 87) u127 127),(R (R Z6310 u28 28) u92 92),(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4246,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1107,(R (R (R Z5001 u36 36) u78 78) u127 127),Z1107,Z1107⟩,⟨(R u46 Z2143 46),(R Z5705 u36 36),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R (R Z3119 u92 92) u116 116),(R (R (R Z6556 u28 28) u92 92) u108 108),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨Z440,(R Z4546 u102 102),Z440,Z440⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5276 u106 106) u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2418,Z5791,Z2418,Z2418⟩,⟨Z3422,(R Z6988 u108 108),Z3422,Z3422⟩⟩,⟨⟨Z618,Z4782,Z618,Z618⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),(R Z5460 u102 102),(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,⟨Z2634,Z6008,Z2634,Z2634⟩,⟨Z3645,Z7418,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3988,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z910,(R Z4935 u78 78),Z910,Z910⟩,⟨(R u46 Z1942 46),(R Z5611 u106 106),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z2928,Z6380,Z2928,Z2928⟩⟩,⟨⟨(R u7 Z304 7),Z4344,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1143 7),(R (R Z5017 u78 78) u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2237 u99 99) u108 108),(R Z5726 u102 102),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z6616 u108 108),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R (R Z489 u78 78) u106 106),(R Z4618 u127 127),(R (R Z489 u78 78) u106 106),(R (R Z489 u78 78) u106 106)⟩,⟨Z1384,(R Z5340 u36 36),Z1384,Z1384⟩,⟨(R u46 Z2455 46),(R Z5810 u127 127),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3475,Z7073,Z3475,Z3475⟩⟩,⟨⟨Z663,Z4806,Z663,Z663⟩,⟨Z1659,Z5496,Z1659,Z1659⟩,⟨(R (R Z2692 u20 20) u36 36),(R (R Z6064 u28 28) u92 92),(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩,⟨Z3716,(R (R (R Z7529 u28 28) u92 92) u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4064 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1008 84),(R (R Z4956 u78 78) u106 106),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2019 71),(R (R Z5655 u36 36) u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2957 121),Z6448,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4404,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1207 u20 20),(R Z5045 u78 78),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2267 u36 36),(R (R Z5752 u102 102) u127 127),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3322,Z6678,Z3322,Z3322⟩⟩,⟨⟨Z543,Z4687,Z543,Z543⟩,⟨Z1485,(R Z5378 u106 106),Z1485,Z1485⟩,⟨(R u57 Z2509 57),(R Z5834 u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3547,(R Z7141 u108 108),Z3547,Z3547⟩⟩,⟨⟨Z770,(R Z4837 u127 127),Z770,Z770⟩,⟨(R Z1738 u36 36),Z5519,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2770,(R Z6164 u116 116),Z2770,Z2770⟩,⟨Z3778,Z7604,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4104 u78 78),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1067,(R Z4982 u78 78),Z1067,Z1067⟩,⟨(R Z2078 u102 102),(R Z5674 u36 36),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u57 Z3030 57),Z6512,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4457,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1245 57),Z5230,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5772 u106 106),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3359,(R (R Z6845 u28 28) u92 92),Z3359,Z3359⟩⟩,⟨⟨Z573,(R (R Z4740 u78 78) u102 102),Z573,Z573⟩,⟨Z1554,Z5424,Z1554,Z1554⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z5867 u127 127),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3606,(R Z7305 u116 116),Z3606,Z3606⟩⟩,⟨⟨(R (R Z808 u78 78) u79 79),(R Z4865 u106 106),(R (R Z808 u78 78) u79 79),(R (R Z808 u78 78) u79 79)⟩,⟨(R (R (R Z1865 u99 99) u108 108) u116 116),(R (R Z5550 u106 106) u127 127),(R (R (R Z1865 u99 99) u108 108) u116 116),(R (R (R Z1865 u99 99) u108 108) u116 116)⟩,⟨Z2836,Z6232,Z2836,Z2836⟩,⟨Z3825,(R (R Z7735 u28 28) u92 92),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R (R (R Z7768 u28 28) u92 92) u116 116),(R u65 Z19 65)⟩,⟨(R Z887 u20 20),(R Z4897 u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1919 u102 102),(R Z5589 u36 36),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2885,Z6328,Z2885,Z2885⟩⟩,⟨⟨Z247,(R Z4274 u106 106),Z247,Z247⟩,⟨Z1118,(R (R Z5005 u78 78) u102 102),Z1118,Z1118⟩,⟨(R u46 Z2154 46),(R (R Z5711 u102 102) u106 106),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R (R Z6564 u28 28) u92 92) u116 116),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z452,(R Z4560 u106 106),Z452,Z452⟩,⟨Z1331,Z5296,Z1331,Z1331⟩,⟨Z2426,(R Z5795 u127 127),Z2426,Z2426⟩,⟨Z3430,(R (R Z6995 u28 28) u92 92),Z3430,Z3430⟩⟩,⟨⟨Z625,(R Z4789 u106 106),Z625,Z625⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5465 u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2660 u99 99) u116 116),Z6020,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3661,(R (R (R Z7451 u28 28) u92 92) u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4010 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z938 u20 20),(R Z4943 u78 78),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1986 7),Z5618,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2941 57),Z6400,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4360,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1149 7),(R Z5021 u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2243,(R Z5732 u102 102),Z2243,Z2243⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6636 u99 99),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z493,Z4632,Z493,Z493⟩,⟨(R Z1390 u92 92),(R Z5361 u36 36),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2461,Z5817,Z2461,Z2461⟩,⟨Z3500,(R (R Z7097 u28 28) u92 92),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z707 7),Z4811,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1672 1),(R Z5502 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6084,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3729,(R (R Z7568 u28 28) u92 92),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4077 u78 78) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R Z4965 u78 78) u127 127),(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨Z2044,(R (R Z5660 u36 36) u102 102),Z2044,Z2044⟩,⟨(R u121 Z2961 121),Z6460,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4416,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1221 84),(R Z5049 u78 78),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u46 Z2299 46),(R Z5756 u106 106),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3327,(R (R Z6694 u108 108) u116 116),Z3327,Z3327⟩⟩,⟨⟨Z547,Z4704,Z547,Z547⟩,⟨Z1496,Z5384,Z1496,Z1496⟩,⟨(R u121 Z2538 121),(R Z5842 u127 127),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3563,(R (R Z7168 u108 108) u116 116),Z3563,Z3563⟩⟩,⟨⟨Z779,(R Z4847 u36 36),Z779,Z779⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5524 u36 36),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u126 Z2807 126),Z6176,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3789,(R (R (R Z7648 u28 28) u92 92) u108 108),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4114 u78 78),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1074,(R Z4986 u78 78),Z1074,Z1074⟩,⟨(R u57 Z2086 57),(R (R Z5679 u36 36) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3047 121),(R Z6528 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4474 u36 36) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1270 121),(R (R Z5248 u36 36) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z5777 u106 106),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3376,(R (R Z6891 u28 28) u92 92),Z3376,Z3376⟩⟩,⟨⟨(R Z593 u92 92),(R Z4745 u78 78),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1562,Z5429,Z1562,Z1562⟩,⟨Z2605,(R Z5872 u127 127),Z2605,Z2605⟩,⟨Z3612,(R Z7339 u108 108),Z3612,Z3612⟩⟩,⟨⟨(R u1 Z817 1),Z4869,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1869 u99 99) u108 108) u116 116),Z5559,(R (R (R Z1869 u99 99) u108 108) u116 116),(R (R (R Z1869 u99 99) u108 108) u116 116)⟩,⟨Z2843,Z6252,Z2843,Z2843⟩,⟨Z3829,(R (R Z7740 u28 28) u92 92),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3883,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z897,(R Z4903 u127 127),Z897,Z897⟩,⟨Z1923,(R (R Z5598 u102 102) u106 106),Z1923,Z1923⟩,⟨(R (R Z2900 u54 54) u64 64),Z6348,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z270,Z4308,Z270,Z270⟩,⟨Z1126,(R (R Z5009 u78 78) u102 102),Z1126,Z1126⟩,⟨Z2196,(R (R Z5715 u102 102) u106 106),Z2196,Z2196⟩,⟨(R u126 Z3197 126),(R Z6576 u99 99),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z459,(R Z4572 u106 106),Z459,Z459⟩,⟨Z1339,(R Z5306 u127 127),Z1339,Z1339⟩,⟨Z2432,Z5800,Z2432,Z2432⟩,⟨Z3445,(R (R (R Z6999 u28 28) u92 92) u116 116),Z3445,Z3445⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4794,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1646,(R Z5470 u106 106),Z1646,Z1646⟩,⟨(R (R Z2664 u99 99) u116 116),Z6036,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3689,(R (R Z7491 u28 28) u92 92),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4026,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z943,(R Z4947 u78 78),Z943,Z943⟩,⟨(R u7 Z1993 7),(R Z5631 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2949 121),(R (R Z6412 u28 28) u92 92),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4372,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1191,(R (R Z5035 u78 78) u127 127),Z1191,Z1191⟩,⟨Z2249,(R (R Z5737 u102 102) u127 127),Z2249,Z2249⟩,⟨(R u126 Z3303 126),(R (R Z6648 u99 99) u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z517,(R Z4646 u127 127),Z517,Z517⟩,⟨Z1447,(R Z5367 u102 102),Z1447,Z1447⟩,⟨Z2489,Z5821,Z2489,Z2489⟩,⟨Z3519,(R Z7126 u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z716 7),Z4817,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1703 65),(R Z5510 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2755,Z6112,Z2755,Z2755⟩,⟨Z3752,(R (R Z7589 u28 28) u92 92),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4082 u78 78) u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1032,(R Z4971 u78 78),Z1032,Z1032⟩,⟨Z2061,(R (R Z5664 u36 36) u106 106),Z2061,Z2061⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6480 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4430 u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1226 84),(R (R Z5056 u78 78) u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2310,(R (R Z5760 u106 106) u127 127),Z2310,Z2310⟩,⟨Z3337,Z6708,Z3337,Z3337⟩⟩,⟨⟨Z553,Z4723,Z553,Z553⟩,⟨(R u126 Z1530 126),Z5406,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u121 Z2547 121),(R Z5852 u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3570,(R (R Z7217 u28 28) u92 92),Z3570,Z3570⟩⟩,⟨⟨Z784,(R Z4854 u102 102),Z784,Z784⟩,⟨Z1779,(R Z5538 u102 102),Z1779,Z1779⟩,⟨(R Z2821 u102 102),(R (R Z6194 u28 28) u92 92),(R Z2821 u102 102),(R Z2821 u102 102)⟩,⟨Z3803,(R (R Z7688 u28 28) u92 92),Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z185,Z4200,Z185,Z185⟩,⟨Z1079,(R (R (R Z4992 u36 36) u78 78) u106 106),Z1079,Z1079⟩,⟨(R u57 Z2099 57),(R Z5691 u36 36),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3060 121),(R (R Z6538 u28 28) u92 92),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4513 u102 102) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1277 121),(R Z5266 u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z5781 u106 106),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3384,(R (R Z6936 u28 28) u92 92),Z3384,Z3384⟩⟩,⟨⟨(R (R Z597 u92 92) u108 108),(R Z4749 u78 78),(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨Z1574,Z5437,Z1574,Z1574⟩,⟨Z2611,Z5976,Z2611,Z2611⟩,⟨Z3616,Z7364,Z3616,Z3616⟩⟩,⟨⟨(R u65 Z843 65),Z4873,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1874,Z5563,Z1874,Z1874⟩,⟨Z2852,Z6272,Z2852,Z2852⟩,⟨Z3837,(R (R (R (R Z7752 u28 28) u92 92) u99 99) u116 116),Z3837,Z3837⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3860,(R (R Z7760 u28 28) u92 92),(R u1 Z6 1)⟩,⟨(R u65 Z856 65),Z4887,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1893,Z5578,Z1893,Z1893⟩,⟨(R (R Z2873 u87 87) u127 127),Z6300,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4236,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z4997 u36 36) u78 78),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 Z2126 121),(R Z5698 u36 36),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z6550 u28 28) u92 92),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4526 u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5273 u106 106),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2404,(R (R Z5787 u106 106) u127 127),Z2404,Z2404⟩,⟨Z3413,(R Z6978 u108 108),Z3413,Z3413⟩⟩,⟨⟨Z606,Z4778,Z606,Z606⟩,⟨(R (R Z1602 u79 79) u127 127),(R Z5455 u102 102),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨Z2623,(R (R Z5992 u28 28) u92 92),Z2623,Z2623⟩,⟨Z3641,(R (R Z7393 u108 108) u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3976 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z904 84),(R (R Z4927 u78 78) u106 106),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u46 Z1935 46),(R Z5608 u106 106),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R Z2925 u116 116),(R (R Z6364 u28 28) u92 92),(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R Z4330 u106 106),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u7 Z1137 7),(R (R Z5014 u78 78) u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2228,(R Z5723 u102 102),Z2228,Z2228⟩,⟨(R u126 Z3204 126),(R Z6596 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z480,Z4604,Z480,Z480⟩,⟨(R Z1364 u28 28),Z5313,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z5806 u127 127),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3470,Z7059,Z3470,Z3470⟩⟩,⟨⟨Z657,Z4800,Z657,Z657⟩,⟨Z1656,Z5483,Z1656,Z1656⟩,⟨Z2677,Z6056,Z2677,Z2677⟩,⟨Z3696,(R (R Z7522 u28 28) u92 92),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4056 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z997 84),(R Z4953 u78 78),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u71 Z2012 71),(R Z5652 u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2954 121),(R Z6436 u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4390,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1203 u20 20),(R (R Z5041 u78 78) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2261,(R Z5745 u102 102),Z2261,Z2261⟩,⟨Z3319,(R Z6668 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z535,Z4674,Z535,Z535⟩,⟨Z1479,(R Z5374 u106 106),Z1479,Z1479⟩,⟨(R Z2504 u110 110),Z5830,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3534,(R (R Z7134 u28 28) u92 92),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z725 7),Z4829,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1734 u36 36),Z5516,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2766,(R Z6142 u99 99),Z2766,Z2766⟩,⟨Z3763,(R (R Z7594 u28 28) u92 92),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4096 u78 78),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1049,(R (R Z4979 u36 36) u78 78),Z1049,Z1049⟩,⟨Z2075,(R (R Z5670 u36 36) u106 106),Z2075,Z2075⟩,⟨(R u57 Z3021 57),(R (R Z6496 u28 28) u92 92),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4443,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1239 57),(R Z5224 u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2344 u110 110),(R Z5768 u106 106),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3353,(R (R Z6808 u28 28) u92 92),Z3353,Z3353⟩⟩,⟨⟨Z564,(R Z4737 u78 78),Z564,Z564⟩,⟨(R u126 Z1544 126),(R Z5421 u106 106),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2560,Z5864,Z2560,Z2560⟩,⟨Z3589,(R Z7263 u116 116),Z3589,Z3589⟩⟩,⟨⟨(R (R Z805 u78 78) u79 79),(R Z4862 u106 106),(R (R Z805 u78 78) u79 79),(R (R Z805 u78 78) u79 79)⟩,⟨(R Z1790 u36 36),(R Z5545 u106 106),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2832,Z6216,Z2832,Z2832⟩,⟨Z3821,(R (R Z7728 u108 108) u116 116),Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3864,(R (R (R Z7765 u28 28) u92 92) u108 108),(R u1 Z16 1)⟩,⟨Z882,Z4892,Z882,Z882⟩,⟨Z1911,(R Z5585 u127 127),Z1911,Z1911⟩,⟨(R (R Z2877 u87 87) u127 127),(R (R Z6312 u28 28) u92 92),(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4248,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1108,(R (R (R Z5002 u78 78) u102 102) u106 106),Z1108,Z1108⟩,⟨(R u46 Z2147 46),(R (R Z5708 u102 102) u106 106),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R (R Z3120 u92 92) u108 108),(R (R Z6558 u28 28) u92 92),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨Z443,(R Z4548 u102 102),Z443,Z443⟩,⟨Z1319,Z5278,Z1319,Z1319⟩,⟨Z2420,Z5792,Z2420,Z2420⟩,⟨Z3424,(R Z6990 u116 116),Z3424,Z3424⟩⟩,⟨⟨Z620,(R Z4783 u127 127),Z620,Z620⟩,⟨Z1606,(R Z5461 u102 102),Z1606,Z1606⟩,⟨Z2635,Z6012,Z2635,Z2635⟩,⟨Z3647,(R (R Z7444 u28 28) u92 92),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3990,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z915,(R (R Z4940 u36 36) u78 78),Z915,Z915⟩,⟨Z1977,(R Z5614 u106 106),Z1977,Z1977⟩,⟨(R Z2929 u116 116),Z6384,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u7 Z306 7),Z4346,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1145 7),(R (R Z5018 u78 78) u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2239 u99 99) u108 108),(R Z5729 u102 102),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3231,(R Z6624 u116 116),Z3231,Z3231⟩⟩,⟨⟨(R Z490 u106 106),(R Z4620 u127 127),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1386,(R (R Z5353 u36 36) u106 106),Z1386,Z1386⟩,⟨(R u46 Z2456 46),Z5814,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3489,(R Z7080 u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u46 Z665 46),Z4808,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u1 Z1663 1),(R Z5498 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2719,Z6068,Z2719,Z2719⟩,⟨Z3722,(R (R Z7530 u28 28) u92 92),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4065 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z4959 u78 78),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u71 Z2023 71),(R (R Z5656 u36 36) u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2958 121),Z6452,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4405,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1208 u20 20),(R (R Z5046 u78 78) u127 127),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R Z2268 u36 36),(R Z5753 u106 106),(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨Z3323,Z6680,Z3323,Z3323⟩⟩,⟨⟨(R Z544 u79 79),Z4688,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1487,(R Z5379 u106 106),Z1487,Z1487⟩,⟨(R u57 Z2512 57),(R Z5836 u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3548,(R Z7143 u116 116),Z3548,Z3548⟩⟩,⟨⟨Z771,(R (R Z4839 u36 36) u106 106),Z771,Z771⟩,⟨Z1741,(R Z5520 u127 127),Z1741,Z1741⟩,⟨Z2771,Z6166,Z2771,Z2771⟩,⟨Z3780,(R (R Z7628 u108 108) u116 116),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4108 u78 78),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1070 u87 87),(R Z4983 u78 78),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R Z2079 u102 102),(R Z5676 u36 36),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u57 Z3031 57),Z6516,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z386,Z4460,Z386,Z386⟩,⟨(R u57 Z1248 57),(R Z5236 u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R (R Z5773 u106 106) u127 127),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3372,(R (R (R Z6846 u28 28) u92 92) u116 116),Z3372,Z3372⟩⟩,⟨⟨Z574,(R (R Z4741 u78 78) u106 106),Z574,Z574⟩,⟨Z1557,Z5425,Z1557,Z1557⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z5868 u127 127),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3609,(R (R Z7322 u28 28) u92 92),Z3609,Z3609⟩⟩,⟨⟨(R Z809 u79 79),(R Z4866 u106 106),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨(R (R Z1866 u99 99) u108 108),Z5551,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨Z2837,Z6236,Z2837,Z2837⟩,⟨Z3826,(R (R (R Z7737 u28 28) u92 92) u108 108),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3880,(R (R Z7792 u108 108) u116 116),(R u65 Z20 65)⟩,⟨(R u84 Z891 84),(R Z4900 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1920 u102 102),(R Z5590 u36 36),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2888,Z6332,Z2888,Z2888⟩⟩,⟨⟨Z267,(R Z4276 u106 106),Z267,Z267⟩,⟨Z1123,(R (R Z5006 u78 78) u102 102),Z1123,Z1123⟩,⟨(R Z2160 u58 58),(R (R Z5712 u102 102) u106 106),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z6566 u28 28) u92 92),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z453,(R Z4562 u106 106),Z453,Z453⟩,⟨(R Z1336 u92 92),Z5303,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2427,Z5796,Z2427,Z2427⟩,⟨Z3437,(R (R Z6996 u28 28) u92 92),Z3437,Z3437⟩⟩,⟨⟨Z644,Z4790,Z644,Z644⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5466 u106 106),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2661 u116 116),(R Z6024 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3663,(R (R Z7452 u28 28) u92 92),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4012 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z940 u20 20),(R Z4944 u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1987 7),Z5623,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2946 57),Z6404,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4362,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1182,(R Z5022 u78 78),Z1182,Z1182⟩,⟨Z2245,(R Z5733 u102 102),Z2245,Z2245⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z6640 u99 99) u108 108),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z503,Z4636,Z503,Z503⟩,⟨(R Z1391 u92 92),(R (R Z5362 u36 36) u127 127),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2463,Z5818,Z2463,Z2463⟩,⟨Z3501,(R (R Z7108 u28 28) u92 92),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z710 7),(R Z4812 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1692 65),(R Z5505 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6092,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3732,(R (R Z7578 u28 28) u92 92),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4079 u78 78) u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),(R Z4966 u78 78),(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨(R Z2052 u36 36),(R (R Z5661 u36 36) u102 102),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z2962 121),(R Z6468 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4420 u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1223,(R (R Z5050 u78 78) u127 127),Z1223,Z1223⟩,⟨(R u46 Z2300 46),(R Z5757 u106 106),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3328,(R (R Z6696 u108 108) u116 116),Z3328,Z3328⟩⟩,⟨⟨Z548,Z4716,Z548,Z548⟩,⟨Z1497,Z5387,Z1497,Z1497⟩,⟨(R u121 Z2541 121),Z5845,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3564,(R Z7169 u108 108),Z3564,Z3564⟩⟩,⟨⟨Z780,(R (R Z4848 u36 36) u127 127),Z780,Z780⟩,⟨(R Z1761 u102 102),(R (R Z5532 u102 102) u106 106),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u126 Z2809 126),Z6184,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3794,(R (R (R Z7650 u28 28) u92 92) u116 116),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4116 u78 78),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1075 u87 87),(R Z4988 u78 78),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u57 Z2089 57),(R Z5682 u36 36),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3048 121),Z6532,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4476 u36 36) u106 106),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1271 121),(R Z5253 u36 36),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R (R Z5778 u106 106) u127 127),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3378,Z6892,Z3378,Z3378⟩⟩,⟨⟨(R Z594 u108 108),(R Z4746 u78 78),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1563,(R Z5432 u102 102),Z1563,Z1563⟩,⟨(R Z2607 u116 116),Z5956,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3613,(R (R Z7353 u28 28) u92 92),Z3613,Z3613⟩⟩,⟨⟨(R u1 Z823 1),Z4870,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1870 u108 108) u116 116),Z5560,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z2848,(R (R Z6256 u28 28) u92 92),Z2848,Z2848⟩,⟨Z3830,(R (R Z7742 u28 28) u92 92),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3884,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z899,(R Z4921 u78 78),Z899,Z899⟩,⟨Z1925,(R Z5600 u102 102),Z1925,Z1925⟩,⟨(R (R Z2902 u54 54) u64 64),Z6352,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z271,Z4314,Z271,Z271⟩,⟨Z1127,(R (R Z5010 u78 78) u102 102),Z1127,Z1127⟩,⟨Z2198,(R (R (R Z5716 u102 102) u106 106) u127 127),Z2198,Z2198⟩,⟨(R u126 Z3199 126),Z6580,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z461,(R (R Z4586 u106 106) u127 127),Z461,Z461⟩,⟨(R Z1340 u92 92),Z5307,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2438,(R Z5801 u127 127),Z2438,Z2438⟩,⟨Z3446,(R Z7005 u108 108),Z3446,Z3446⟩⟩,⟨⟨(R Z651 u79 79),Z4796,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1652,(R Z5471 u106 106),Z1652,Z1652⟩,⟨(R Z2665 u99 99),Z6040,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3690,(R Z7508 u108 108),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4030,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z945 84),(R Z4949 u78 78),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1995 7),(R Z5637 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2950 121),Z6416,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4376 u36 36),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1196,(R Z5036 u78 78),Z1196,Z1196⟩,⟨Z2252,(R Z5738 u102 102),Z2252,Z2252⟩,⟨(R u126 Z3304 126),(R Z6652 u99 99),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z518,(R Z4648 u127 127),Z518,Z518⟩,⟨Z1461,(R Z5368 u102 102),Z1461,Z1461⟩,⟨Z2500,(R Z5822 u127 127),Z2500,Z2500⟩,⟨Z3521,(R (R Z7128 u28 28) u92 92),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z719 7),Z4818,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1704 65),(R Z5511 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2757,Z6120,Z2757,Z2757⟩,⟨Z3753,(R (R (R Z7590 u28 28) u92 92) u99 99),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4083 u78 78) u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1038,(R Z4972 u78 78),Z1038,Z1038⟩,⟨Z2062,(R (R Z5665 u36 36) u106 106),Z2062,Z2062⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6484,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4432 u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1227 84),(R Z5198 u106 106),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2332,(R Z5761 u106 106),Z2332,Z2332⟩,⟨Z3339,(R Z6712 u116 116),Z3339,Z3339⟩⟩,⟨⟨Z555,Z4724,Z555,Z555⟩,⟨(R u126 Z1533 126),Z5409,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u121 Z2548 121),(R Z5856 u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3572,(R (R Z7248 u28 28) u92 92),Z3572,Z3572⟩⟩,⟨⟨Z801,(R Z4856 u102 102),Z801,Z801⟩,⟨Z1782,(R Z5539 u102 102),Z1782,Z1782⟩,⟨Z2825,(R (R Z6196 u28 28) u92 92),Z2825,Z2825⟩,⟨Z3805,(R (R Z7692 u28 28) u92 92),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4212 u102 102),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1082,(R (R Z4993 u36 36) u78 78),Z1082,Z1082⟩,⟨Z2105,(R (R Z5692 u36 36) u127 127),Z2105,Z2105⟩,⟨Z3071,(R (R (R Z6542 u28 28) u92 92) u99 99),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4514 u102 102) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),(R (R Z5267 u102 102) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R (R Z5782 u106 106) u127 127),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3385,Z6937,Z3385,Z3385⟩⟩,⟨⟨(R (R Z598 u92 92) u108 108),(R (R Z4750 u78 78) u127 127),(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,⟨Z1578,Z5438,Z1578,Z1578⟩,⟨(R Z2612 u116 116),Z5980,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3619,(R Z7366 u108 108),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z845 65),Z4874,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1876,Z5564,Z1876,Z1876⟩,⟨Z2854,Z6276,Z2854,Z2854⟩,⟨Z3841,(R (R (R Z7753 u28 28) u92 92) u99 99),Z3841,Z3841⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3861,(R (R (R Z7761 u28 28) u92 92) u116 116),(R u1 Z7 1)⟩,⟨Z859,(R Z4888 u127 127),Z859,Z859⟩,⟨Z1894,(R Z5580 u127 127),Z1894,Z1894⟩,⟨(R Z2874 u87 87),Z6304,(R Z2874 u87 87),(R Z2874 u87 87)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4240,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1103,(R (R Z4999 u36 36) u78 78),Z1103,Z1103⟩,⟨(R u121 Z2128 121),(R Z5699 u36 36),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z6552 u28 28) u92 92),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4535 u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5274 u106 106),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2407,Z5789,Z2407,Z2407⟩,⟨Z3415,(R Z6980 u116 116),Z3415,Z3415⟩⟩,⟨⟨Z609,Z4779,Z609,Z609⟩,⟨(R (R (R Z1603 u79 79) u87 87) u127 127),(R Z5456 u102 102),(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127)⟩,⟨Z2629,Z5996,Z2629,Z2629⟩,⟨Z3642,(R Z7394 u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3982,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z905 84),(R Z4929 u78 78),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1937,(R Z5609 u106 106),Z1937,Z1937⟩,⟨(R Z2926 u116 116),Z6368,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4334,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u7 Z1139 7),(R (R Z5015 u78 78) u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2234,(R (R Z5724 u102 102) u127 127),Z2234,Z2234⟩,⟨(R u126 Z3206 126),Z6600,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z487 u78 78),Z4610,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1365 u28 28),(R Z5328 u36 36),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2453 u79 79) u127 127),Z5808,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3471,(R Z7066 u116 116),Z3471,Z3471⟩⟩,⟨⟨(R u46 Z659 46),(R Z4803 u106 106),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R Z1657 u92 92),(R Z5487 u127 127),(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨(R (R Z2689 u20 20) u36 36),Z6060,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,⟨Z3703,(R (R (R Z7527 u28 28) u92 92) u108 108),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4058 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z999 84),(R (R Z4954 u36 36) u78 78),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u71 Z2013 71),(R (R (R Z5653 u36 36) u102 102) u106 106),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2955 121),Z6440,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4392,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1205 u20 20),(R Z5042 u78 78),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2264 u36 36),(R (R Z5746 u102 102) u127 127),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3320,Z6672,Z3320,Z3320⟩⟩,⟨⟨(R Z540 u79 79),Z4682,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1481,(R Z5376 u106 106),Z1481,Z1481⟩,⟨(R (R Z2506 u108 108) u110 110),(R Z5831 u127 127),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3545,(R (R (R Z7135 u28 28) u92 92) u116 116),Z3545,Z3545⟩⟩,⟨⟨Z758,Z4835,Z758,Z758⟩,⟨(R Z1735 u36 36),Z5517,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2767,Z6152,Z2767,Z2767⟩,⟨Z3775,(R (R (R Z7595 u28 28) u92 92) u116 116),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4097 u78 78),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1056,(R (R Z4980 u78 78) u102 102),Z1056,Z1056⟩,⟨Z2076,(R (R (R Z5671 u36 36) u106 106) u127 127),Z2076,Z2076⟩,⟨(R u57 Z3022 57),Z6500,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4444,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1242 57),(R Z5225 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2345 u110 110),(R Z5769 u106 106),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3355,(R (R Z6839 u28 28) u92 92),Z3355,Z3355⟩⟩,⟨⟨(R Z569 u28 28),(R Z4738 u78 78),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1547 u78 78),Z5422,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2564,(R Z5865 u127 127),Z2564,Z2564⟩,⟨Z3591,(R (R Z7297 u28 28) u92 92),Z3591,Z3591⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4863 u106 106),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1791,(R Z5546 u106 106),Z1791,Z1791⟩,⟨Z2833,Z6224,Z2833,Z2833⟩,⟨Z3823,(R (R Z7733 u28 28) u92 92),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3866,(R (R (R Z7766 u28 28) u92 92) u116 116),(R u1 Z17 1)⟩,⟨Z884,Z4895,Z884,Z884⟩,⟨Z1914,(R Z5586 u127 127),Z1914,Z1914⟩,⟨Z2878,Z6316,Z2878,Z2878⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4252 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1114,(R (R Z5003 u78 78) u102 102),Z1114,Z1114⟩,⟨(R u46 Z2149 46),(R (R Z5709 u102 102) u106 106),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R (R (R Z3121 u92 92) u108 108) u116 116),(R (R Z6560 u28 28) u92 92),(R (R (R Z3121 u92 92) u108 108) u116 116),(R (R (R Z3121 u92 92) u108 108) u116 116)⟩⟩,⟨⟨Z446,(R Z4554 u106 106),Z446,Z446⟩,⟨Z1320,Z5283,Z1320,Z1320⟩,⟨Z2423,Z5793,Z2423,Z2423⟩,⟨Z3425,(R (R Z6992 u28 28) u92 92),Z3425,Z3425⟩⟩,⟨⟨Z621,Z4785,Z621,Z621⟩,⟨Z1614,(R (R Z5463 u102 102) u127 127),Z1614,Z1614⟩,⟨Z2652,(R Z6016 u108 108),Z2652,Z2652⟩,⟨Z3649,(R (R (R Z7449 u28 28) u92 92) u108 108),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3997,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z917,(R (R Z4941 u78 78) u102 102),Z917,Z917⟩,⟨(R u7 Z1981 7),(R Z5615 u106 106),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2930 u116 116),Z6390,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u7 Z314 7),Z4350,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1146 7),(R (R Z5019 u78 78) u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2240 u99 99) u108 108),(R Z5730 u102 102),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6628,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4624,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R Z1388 u92 92),(R Z5354 u36 36),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u46 Z2458 46),(R Z5815 u127 127),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3491,(R (R Z7085 u28 28) u92 92),Z3491,Z3491⟩⟩,⟨⟨(R u46 Z667 46),Z4809,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u1 Z1666 1),Z5499,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2735,(R Z6076 u99 99),Z2735,Z2735⟩,⟨Z3725,Z7538,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4068 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),(R Z4961 u78 78),(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨(R Z2024 u99 99),(R (R Z5657 u36 36) u102 102),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u121 Z2959 121),(R (R Z6454 u28 28) u92 92),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4408,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1219 84),(R Z5047 u78 78),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2295,(R Z5754 u106 106),Z2295,Z2295⟩,⟨Z3325,(R Z6684 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R Z545 u79 79),Z4698,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1490,(R Z5380 u106 106),Z1490,Z1490⟩,⟨(R u57 Z2518 57),(R Z5837 u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3550,(R Z7165 u116 116),Z3550,Z3550⟩⟩,⟨⟨Z774,(R Z4840 u36 36),Z774,Z774⟩,⟨Z1754,(R (R Z5521 u36 36) u102 102),Z1754,Z1754⟩,⟨(R u126 Z2800 126),Z6168,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3783,(R Z7639 u108 108),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4109 u78 78),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1072 u87 87),(R Z4984 u78 78),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R Z2080 u102 102),(R Z5677 u36 36),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u57 Z3032 57),(R Z6520 u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z387,(R Z4468 u127 127),Z387,Z387⟩,⟨(R u121 Z1265 121),(R Z5237 u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5774 u106 106),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3373,(R (R Z6847 u28 28) u92 92),Z3373,Z3373⟩⟩,⟨⟨Z577,(R Z4742 u78 78),Z577,Z577⟩,⟨Z1558,Z5426,Z1558,Z1558⟩,⟨(R (R Z2585 u54 54) u58 58),Z5869,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3610,(R (R Z7333 u28 28) u92 92),Z3610,Z3610⟩⟩,⟨⟨Z811,(R (R Z4867 u106 106) u127 127),Z811,Z811⟩,⟨(R (R Z1867 u99 99) u116 116),Z5553,(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨Z2838,Z6244,Z2838,Z2838⟩,⟨Z3827,(R (R Z7738 u28 28) u92 92),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,Z7795,(R u65 Z21 65)⟩,⟨(R u84 Z892 84),Z4901,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1921 u102 102),(R Z5591 u36 36),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2897,Z6340,Z2897,Z2897⟩⟩,⟨⟨Z268,Z4284,Z268,Z268⟩,⟨Z1124,(R (R Z5007 u78 78) u102 102),Z1124,Z1124⟩,⟨Z2189,(R (R Z5713 u102 102) u106 106),Z2189,Z2189⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z6568 u28 28) u92 92),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z454,(R Z4564 u106 106),Z454,Z454⟩,⟨(R Z1337 u92 92),Z5304,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2428,Z5797,Z2428,Z2428⟩,⟨Z3441,(R (R (R Z6997 u28 28) u92 92) u108 108),Z3441,Z3441⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4791,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1634,(R Z5468 u106 106),Z1634,Z1634⟩,⟨(R (R Z2662 u99 99) u116 116),Z6028,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3665,(R Z7457 u108 108),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4014,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z941 u20 20),(R Z4945 u78 78),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u7 Z1990 7),Z5627,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2947 57),Z6408,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4368 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1184,(R Z5023 u78 78),Z1184,Z1184⟩,⟨Z2246,(R Z5735 u102 102),Z2246,Z2246⟩,⟨(R u126 Z3301 126),(R Z6642 u99 99),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z514,Z4640,Z514,Z514⟩,⟨(R Z1392 u92 92),(R (R Z5363 u102 102) u106 106),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u46 Z2467 46),Z5819,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3505,(R Z7116 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z713 7),Z4813,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1694 65),(R Z5507 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2746,Z6100,Z2746,Z2746⟩,⟨Z3742,Z7587,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4080 u78 78) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R Z4968 u78 78) u102 102),(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨(R Z2053 u36 36),(R (R (R Z5662 u36 36) u102 102) u127 127),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z2963 121),Z6472,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4421 u36 36),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1224,(R Z5054 u78 78),Z1224,Z1224⟩,⟨(R u46 Z2302 46),(R Z5758 u106 106),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3333,(R Z6700 u108 108),Z3333,Z3333⟩⟩,⟨⟨Z550,(R Z4720 u127 127),Z550,Z550⟩,⟨Z1498,Z5403,Z1498,Z1498⟩,⟨(R u121 Z2542 121),(R Z5846 u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3566,(R Z7172 u116 116),Z3566,Z3566⟩⟩,⟨⟨Z782,(R (R Z4849 u102 102) u106 106),Z782,Z782⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5534 u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u126 Z2813 126),Z6188,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3799,Z7659,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4118 u78 78) u127 127),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1076,(R (R Z4990 u78 78) u127 127),Z1076,Z1076⟩,⟨(R u57 Z2095 57),(R Z5684 u36 36),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3058 121),(R (R Z6534 u28 28) u92 92),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4480 u36 36),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1274 121),(R (R Z5258 u102 102) u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5779 u106 106),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3380,(R (R Z6922 u28 28) u92 92),Z3380,Z3380⟩⟩,⟨⟨(R (R Z595 u92 92) u108 108),(R Z4747 u78 78),(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,⟨Z1566,(R Z5433 u106 106),Z1566,Z1566⟩,⟨(R Z2608 u116 116),Z5968,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3614,(R (R (R Z7358 u28 28) u92 92) u108 108),Z3614,Z3614⟩⟩,⟨⟨(R u1 Z825 1),Z4871,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1871,Z5561,Z1871,Z1871⟩,⟨Z2849,Z6260,Z2849,Z2849⟩,⟨Z3833,(R (R Z7743 u28 28) u92 92),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3885,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z901 84),(R Z4922 u78 78),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u46 Z1926 46),(R Z5601 u102 102),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2914,Z6356,Z2914,Z2914⟩⟩,⟨⟨(R Z294 u78 78),Z4316,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1128,(R (R (R Z5011 u78 78) u102 102) u127 127),Z1128,Z1128⟩,⟨Z2207,(R Z5717 u102 102),Z2207,Z2207⟩,⟨(R u126 Z3200 126),Z6584,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z462,(R (R Z4588 u106 106) u127 127),Z462,Z462⟩,⟨Z1341,Z5310,Z1341,Z1341⟩,⟨(R Z2449 u79 79),Z5802,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3447,(R (R Z7032 u108 108) u116 116),Z3447,Z3447⟩⟩,⟨⟨Z653,Z4797,Z653,Z653⟩,⟨(R Z1653 u92 92),(R (R Z5472 u106 106) u127 127),(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨Z2667,Z6044,Z2667,Z2667⟩,⟨Z3691,(R Z7510 u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4038,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z947 84),(R Z4950 u78 78),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1996 7),(R Z5642 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2951 121),(R Z6424 u99 99),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4377 u102 102),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1197,(R Z5037 u78 78),Z1197,Z1197⟩,⟨Z2254,(R Z5740 u102 102),Z2254,Z2254⟩,⟨(R u126 Z3305 126),Z6656,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z519,Z4660,Z519,Z519⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5369 u102 102),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z5827 u127 127),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3524,(R (R (R Z7130 u28 28) u92 92) u99 99),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z720 7),Z4824,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1712,Z5513,Z1712,Z1712⟩,⟨Z2758,Z6124,Z2758,Z2758⟩,⟨Z3754,(R (R Z7591 u28 28) u92 92),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4084 u78 78) u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1044,(R Z4973 u78 78),Z1044,Z1044⟩,⟨Z2064,(R (R Z5666 u36 36) u106 106),Z2064,Z2064⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6488 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4434,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1228,(R Z5212 u106 106),Z1228,Z1228⟩,⟨Z2336,(R Z5762 u106 106),Z2336,Z2336⟩,⟨Z3341,(R (R Z6738 u28 28) u92 92),Z3341,Z3341⟩⟩,⟨⟨Z557,(R Z4732 u127 127),Z557,Z557⟩,⟨(R u126 Z1535 126),Z5410,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2550 121),(R Z5861 u127 127),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3574,(R (R (R Z7253 u28 28) u92 92) u108 108),Z3574,Z3574⟩⟩,⟨⟨Z802,(R Z4859 u106 106),Z802,Z802⟩,⟨(R Z1787 u36 36),(R (R Z5541 u102 102) u127 127),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2826,Z6200,Z2826,Z2826⟩,⟨Z3806,(R (R (R Z7693 u28 28) u92 92) u108 108),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4213 u106 106),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1088,(R (R Z4994 u36 36) u78 78),Z1088,Z1088⟩,⟨(R u121 Z2121 121),(R Z5693 u36 36),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3079,(R (R (R Z6544 u28 28) u92 92) u99 99),Z3079,Z3079⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4515 u102 102) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1280 121),(R Z5268 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u46 Z2370 46),(R Z5783 u106 106),(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3386,(R Z6955 u108 108),Z3386,Z3386⟩⟩,⟨⟨Z599,Z4768,Z599,Z599⟩,⟨Z1579,Z5439,Z1579,Z1579⟩,⟨Z2613,Z5984,Z2613,Z2613⟩,⟨Z3620,Z7367,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z847 65),(R Z4875 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1879,(R Z5565 u127 127),Z1879,Z1879⟩,⟨Z2857,Z6284,Z2857,Z2857⟩,⟨Z3854,(R (R Z7754 u28 28) u92 92),Z3854,Z3854⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32256 ok32256)
